/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Gated
import Canon.Lemmas.Skein.PieceGluing
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Perm.CycleReversal
import Mathlib.Logic.Equiv.Bool

/-!
# Closing up a collared relative link of the cylinder by the outer strips

A relative framed link of the cylinder whose rectangles are radial collars near their ends is
closed up by the outer strips to a gated family of bands.

The pieces that are glued are the annuli of the link and `n` *long strips*: the `l`-th outer
strip together with the halves of the two rectangles that end at its two framed points, each
half run from the lateral surface to the middle of its rectangle.  Two long strips meet at the
middle of a rectangle, where both are the same rectangle.  A direction is chosen for every closed
chain of long strips, and the chains are glued by
`Skein.exists_isBandFamily_of_pieces_of_windows`.

## Main results

* `Skein.RelKauffmanCylinder.Closing.exists_isArms`: the rectangles as smooth maps of the plane,
  read from either end, indexed by the framed points.
* `Skein.RelKauffmanCylinder.Closing.exists_isLongStrips`: the long strips.
* `Skein.RelKauffmanCylinder.Closing.exists_directions`: one direction for each closed chain.
* `Skein.RelKauffmanCylinder.Closing.exists_isBandFamily_of_longStrips`: the glued family.
* `Skein.RelKauffmanCylinder.exists_isGated_of_collars`: the gated family.
-/

open scoped Manifold ContDiff

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

namespace Closing

/-! ### Affine changes of the parameters of a strip -/

section Reparam

/-- The strip `S` run through by an affine change `x ↦ a + w x` of the lengthwise parameter, with
the width coordinate multiplied by `e`. -/
def reparam {V : Type*} (S : ℝ × ℝ → V) (a w e : ℝ) (p : ℝ × ℝ) : V :=
  S (a + w * p.1, e * p.2)

/-- The value of a reparametrised strip. -/
theorem reparam_apply {V : Type*} (S : ℝ × ℝ → V) (a w e x t : ℝ) :
    reparam S a w e (x, t) = S (a + w * x, e * t) :=
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A reparametrised smooth strip is smooth. -/
theorem contDiff_reparam {S : ℝ × ℝ → V} (hS : ContDiff ℝ ∞ S) (a w e : ℝ) :
    ContDiff ℝ ∞ (reparam S a w e) :=
  hS.comp (by fun_prop)

/-- A reparametrised strip is immersed wherever the strip is. -/
theorem injective_fderiv_reparam {S : ℝ × ℝ → V} {a w e : ℝ} (hw : w ≠ 0) (he : e ≠ 0)
    {q : ℝ × ℝ} (hS : DifferentiableAt ℝ S (a + w * q.1, e * q.2))
    (h : Injective (fderiv ℝ S (a + w * q.1, e * q.2))) :
    Injective (fderiv ℝ (reparam S a w e) q) := by
  have hA : HasFDerivAt (fun p : ℝ × ℝ => ((a + w * p.1, e * p.2) : ℝ × ℝ))
      ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasFDerivAt_fst.const_mul w).const_add a).prodMk (hasFDerivAt_snd.const_mul e)
  have hc : HasFDerivAt (reparam S a w e)
      ((fderiv ℝ S (a + w * q.1, e * q.2)).comp
        ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    hS.hasFDerivAt.comp q hA
  rw [hc.fderiv]
  intro u v huv
  have h1 := h huv
  simp only [ContinuousLinearMap.coe_prod, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_fst, ContinuousLinearMap.coe_snd, LinearMap.prod_apply,
    LinearMap.coe_smul, LinearMap.coe_fst, LinearMap.coe_snd, Function.prod_apply, Pi.smul_apply,
    smul_eq_mul, Prod.mk.injEq] at h1
  exact Prod.ext (mul_left_cancel₀ hw h1.1) (mul_left_cancel₀ he h1.2)

/-- Two maps of the plane which are differentiable at a point of a closed rectangle and agree on
the rectangle have the same derivative there. -/
theorem fderiv_eq_of_eqOn_rect {f g : ℝ × ℝ → V} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc c d) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (h : EqOn f g (Icc a b ×ˢ Icc c d)) :
    fderiv ℝ f p = fderiv ℝ g p := by
  have hu : UniqueDiffWithinAt ℝ (Icc a b ×ˢ Icc c d) p :=
    ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hcd)) p hp
  rw [← hf.fderivWithin hu, ← hg.fderivWithin hu]
  exact fderivWithin_congr h (h hp)

end Reparam


/-! ### The collars -/

/-- The radial collars lie in the plane at mid-height. -/
theorem collar_apply_two (θ w r t : ℝ) : collar θ w r t 2 = 1 / 2 := by
  simp [collar]

/-! ### The arms of the rectangles -/

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ}

/-- The maps `arm i`, indexed by the framed points, are the *arms* of the rectangles `a`: smooth
maps of the plane such that `arm i` restricted to `[0, 1] × [-1, 1]` is the rectangle which has
an end at the framed point `i`, run through from that end, with the width coordinate of the
framed point; `μ i` is the framed point at the other end of that rectangle.  Near its framed
point an arm is the radial collar, from the radius `1` at `u = 0` to the radius `1/2` at
`u = 1/4`, and for `u` in `[1/4, 3/4]` it lies over the disc of radius `1/2`, at heights between
`1/4` and `3/4`. -/
structure IsArms (θ : Fin (2 * n) → ℝ) (w : ℝ) (a : Fin n → ℝ × ℝ → E3)
    (arm : Fin (2 * n) → ℝ × ℝ → E3) (μ : Equiv.Perm (Fin (2 * n))) : Prop where
  /-- The arms are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (arm i)
  /-- The two ends of a rectangle are different framed points. -/
  mate_ne : ∀ i, μ i ≠ i
  /-- The other end of the other end is the end. -/
  mate_mate : ∀ i, μ (μ i) = i
  /-- The arm of the other end is the arm run through backwards and turned over. -/
  mate : ∀ i u t, arm (μ i) (u, t) = arm i (1 - u, -t)
  /-- Near its framed point an arm is the radial collar. -/
  eq_collar : ∀ i u t, 0 ≤ u → u ≤ 1 / 4 → |t| ≤ 1 →
    arm i (u, t) = collar (θ i) w (1 - 2 * u) t
  /-- The middle half of an arm lies over the disc of radius `1/2`. -/
  middle : ∀ i u t, 1 / 4 ≤ u → u ≤ 3 / 4 → |t| ≤ 1 →
    arm i (u, t) 0 ^ 2 + arm i (u, t) 1 ^ 2 ≤ 1 / 4 ∧ |arm i (u, t) 2 - 1 / 2| ≤ 1 / 4
  /-- The arms are immersed. -/
  injective_fderiv : ∀ i u t, 0 ≤ u → u ≤ 1 → |t| ≤ 1 → Injective (fderiv ℝ (arm i) (u, t))
  /-- Two arms meet only if they are equal or the two arms of one rectangle. -/
  inj : ∀ i i' u u' t t', 0 ≤ u → u ≤ 1 → 0 ≤ u' → u' ≤ 1 → |t| ≤ 1 → |t'| ≤ 1 →
    arm i (u, t) = arm i' (u', t') → (i = i' ∧ u = u' ∧ t = t') ∨ (i' = μ i ∧ u' = 1 - u)
  /-- The arms lie on the rectangles. -/
  mem_arcSet : ∀ i u t, 0 ≤ u → u ≤ 1 → |t| ≤ 1 → arm i (u, t) ∈ arcSet a
  /-- The first halves of the arms sweep out the rectangles. -/
  exists_of_mem_arcSet : ∀ x ∈ arcSet a, ∃ i u t, 0 ≤ u ∧ u ≤ 1 / 2 ∧ |t| ≤ 1 ∧ arm i (u, t) = x

/-- **The arms of a collared link.**  The rectangles of a relative link of the cylinder which are
radial collars near their ends have arms: each rectangle is extended to a smooth map of the
plane, and read from either end. -/
theorem exists_isArms {m' : ℕ} {b : Fin m' → ℝ × ℝ → E3} {a : Fin n → ℝ × ℝ → E3}
    (hba : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (hends : ∀ j, ∃ i i', (∀ s t, 0 ≤ s → s ≤ 1 / 4 → |t| ≤ 1 →
        a j (s, t) = collar (θ i) w (1 - 2 * s) (-t)) ∧
      ∀ s t, 3 / 4 ≤ s → s ≤ 1 → |t| ≤ 1 → a j (s, t) = collar (θ i') w (2 * s - 1) t)
    (hmid : ∀ j s t, 1 / 4 ≤ s → s ≤ 3 / 4 → |t| ≤ 1 →
      a j (s, t) 0 ^ 2 + a j (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |a j (s, t) 2 - 1 / 2| ≤ 1 / 4) :
    ∃ (arm : Fin (2 * n) → ℝ × ℝ → E3) (μ : Equiv.Perm (Fin (2 * n))), IsArms θ w a arm μ := by
  classical
  obtain ⟨-, -, hsm, himm, hinj, -, -, -, -⟩ := hba
  -- smooth extensions of the rectangles to the plane
  have hext : ∀ j, ∃ g : ℝ × ℝ → E3, ContDiff ℝ ∞ g ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g q = a j q := fun j =>
    SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn (a j)
      (contMDiffOn_iff_contDiffOn.1 (hsm j))
  choose g hg hga using hext
  choose iS iE hS hE using hends
  have hgimm : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Injective (fderiv ℝ (g j) q) := by
    intro j q hq
    have h1 := himm j q hq
    rw [mfderivWithin_eq_fderivWithin] at h1
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) q hq
    have h2 : fderiv ℝ (g j) q = fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q := by
      rw [← (((hg j).differentiable (by simp)) q).fderivWithin hu]
      exact fderivWithin_congr (hga j) (hga j q hq)
    rw [h2]
    exact h1
  -- the ends of the rectangles and the framed points
  let ends : Fin n × Bool → Fin (2 * n) := fun d => if d.2 then iE d.1 else iS d.1
  have hendsT : ∀ j, ends (j, true) = iE j := fun j => rfl
  have hendsF : ∀ j, ends (j, false) = iS j := fun j => rfl
  have hends_inj : Injective ends := by
    have hpt : ∀ d : Fin n × Bool,
        a d.1 (if d.2 then 1 else 0, 0) = collar (θ (ends d)) w 1 0 := by
      rintro ⟨j, _ | _⟩
      · have := hS j 0 0 le_rfl (by norm_num) (by simp)
        simpa [hendsF] using this
      · have := hE j 1 0 (by norm_num) le_rfl (by simp)
        rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at this
        simpa [hendsT] using this
    intro d d' hdd
    have h1 : a d.1 (if d.2 then 1 else 0, 0) = a d'.1 (if d'.2 then 1 else 0, 0) := by
      rw [hpt d, hpt d', hdd]
    have hmem : ∀ β : Bool, ((if β then 1 else 0, 0) : ℝ × ℝ) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      rintro (_ | _) <;> simp
    obtain ⟨h2, h3⟩ := hinj d.1 d'.1 _ (hmem d.2) _ (hmem d'.2) h1
    have h4 : d.2 = d'.2 := by
      have h5 := congrArg Prod.fst h3
      rcases d with ⟨j, _ | _⟩ <;> rcases d' with ⟨j', _ | _⟩ <;> simp at h5 ⊢
    exact Prod.ext h2 h4
  have hends_bij : Bijective ends :=
    (Fintype.bijective_iff_injective_and_card ends).2 ⟨hends_inj, by simp [mul_comm]⟩
  let e : Fin n × Bool ≃ Fin (2 * n) := Equiv.ofBijective ends hends_bij
  have heT : ∀ j, e (j, true) = iE j := fun j => rfl
  have heF : ∀ j, e (j, false) = iS j := fun j => rfl
  -- the arms, indexed by the ends of the rectangles
  let armE : Fin n × Bool → ℝ × ℝ → E3 := fun d =>
    if d.2 then reparam (g d.1) 1 (-1) 1 else reparam (g d.1) 0 1 (-1)
  have harmT : ∀ j u t, armE (j, true) (u, t) = g j (1 - u, t) := by
    intro j u t
    show g j (1 + -1 * u, 1 * t) = g j (1 - u, t)
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg]
  have harmF : ∀ j u t, armE (j, false) (u, t) = g j (u, -t) := by
    intro j u t
    show g j (0 + 1 * u, -1 * t) = g j (u, -t)
    rw [one_mul, zero_add, neg_one_mul]
  have haT : ∀ j u t, 0 ≤ u → u ≤ 1 → |t| ≤ 1 → armE (j, true) (u, t) = a j (1 - u, t) := by
    intro j u t hu0 hu1 ht
    rw [harmT]
    exact hga j _ ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩
  have haF : ∀ j u t, 0 ≤ u → u ≤ 1 → |t| ≤ 1 → armE (j, false) (u, t) = a j (u, -t) := by
    intro j u t hu0 hu1 ht
    rw [harmF]
    exact hga j _ ⟨⟨hu0, hu1⟩, abs_le.1 (by rwa [abs_neg])⟩
  let μ : Equiv.Perm (Fin (2 * n)) :=
    (e.symm.trans ((Equiv.refl (Fin n)).prodCongr Equiv.boolNot)).trans e
  have hμ : ∀ d : Fin n × Bool, μ (e d) = e (d.1, !d.2) := by
    intro d
    show e (Prod.map id Equiv.boolNot (e.symm (e d))) = e (d.1, !d.2)
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨fun i => armE (e.symm i), μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro i
    obtain ⟨⟨j, _ | _⟩, rfl⟩ := e.surjective i
    · simp only [Equiv.symm_apply_apply]
      exact contDiff_reparam (hg j) _ _ _
    · simp only [Equiv.symm_apply_apply]
      exact contDiff_reparam (hg j) _ _ _
  · -- the other end is another framed point
    intro i
    obtain ⟨d, rfl⟩ := e.surjective i
    rw [hμ]
    intro h
    have := congrArg Prod.snd (e.injective h)
    simp at this
  · intro i
    obtain ⟨d, rfl⟩ := e.surjective i
    rw [hμ, hμ]
    simp
  · -- the arm of the other end
    intro i u t
    obtain ⟨⟨j, _ | _⟩, rfl⟩ := e.surjective i
    · simp only [hμ, Equiv.symm_apply_apply, Bool.not_false, harmT, harmF, neg_neg]
    · simp only [hμ, Equiv.symm_apply_apply, Bool.not_true, harmT, harmF, sub_sub_cancel]
  · -- the collars
    intro i u t hu0 hu1 ht
    obtain ⟨⟨j, _ | _⟩, rfl⟩ := e.surjective i
    · simp only [Equiv.symm_apply_apply]
      rw [haF j u t hu0 (by linarith) ht, hS j u (-t) hu0 hu1 (by rwa [abs_neg]), neg_neg, heF]
    · simp only [Equiv.symm_apply_apply]
      rw [haT j u t hu0 (by linarith) ht, hE j (1 - u) t (by linarith) (by linarith) ht, heT]
      congr 1
      ring
  · -- the middle
    intro i u t hu0 hu1 ht
    obtain ⟨⟨j, _ | _⟩, rfl⟩ := e.surjective i
    · simp only [Equiv.symm_apply_apply]
      rw [haF j u t (by linarith) (by linarith) ht]
      exact hmid j u (-t) hu0 hu1 (by rwa [abs_neg])
    · simp only [Equiv.symm_apply_apply]
      rw [haT j u t (by linarith) (by linarith) ht]
      exact hmid j (1 - u) t (by linarith) (by linarith) ht
  · -- immersion
    intro i u t hu0 hu1 ht
    obtain ⟨⟨j, _ | _⟩, rfl⟩ := e.surjective i
    · simp only [Equiv.symm_apply_apply]
      refine injective_fderiv_reparam (S := g j) (a := 0) (w := 1) (e := -1) one_ne_zero
        (by norm_num) (((hg j).differentiable (by simp)) _) (hgimm j _ ?_)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith [abs_le.1 ht]
    · simp only [Equiv.symm_apply_apply]
      refine injective_fderiv_reparam (S := g j) (a := 1) (w := -1) (e := 1) (by norm_num)
        one_ne_zero (((hg j).differentiable (by simp)) _) (hgimm j _ ?_)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> linarith [abs_le.1 ht]
  · -- injectivity
    intro i i' u u' t t' hu0 hu1 hu0' hu1' ht ht' h
    obtain ⟨⟨j, β⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨j', β'⟩, rfl⟩ := e.surjective i'
    simp only [Equiv.symm_apply_apply] at h
    have ht2 := abs_le.1 ht
    have ht2' := abs_le.1 ht'
    rcases β with _ | _ <;> rcases β' with _ | _
    · rw [haF j u t hu0 hu1 ht, haF j' u' t' hu0' hu1' ht'] at h
      obtain ⟨rfl, h2⟩ := hinj j j' _ ⟨⟨hu0, hu1⟩, by constructor <;> linarith⟩ _
        ⟨⟨hu0', hu1'⟩, by constructor <;> linarith⟩ h
      rw [Prod.mk.injEq] at h2
      exact Or.inl ⟨rfl, h2.1, neg_injective h2.2⟩
    · rw [haF j u t hu0 hu1 ht, haT j' u' t' hu0' hu1' ht'] at h
      obtain ⟨rfl, h2⟩ := hinj j j' _ ⟨⟨hu0, hu1⟩, by constructor <;> linarith⟩ _
        ⟨⟨by linarith, by linarith⟩, ⟨ht2'.1, ht2'.2⟩⟩ h
      rw [Prod.mk.injEq] at h2
      exact Or.inr ⟨(hμ (j, false)).symm, by linarith [h2.1]⟩
    · rw [haT j u t hu0 hu1 ht, haF j' u' t' hu0' hu1' ht'] at h
      obtain ⟨rfl, h2⟩ := hinj j j' _ ⟨⟨by linarith, by linarith⟩, ⟨ht2.1, ht2.2⟩⟩ _
        ⟨⟨hu0', hu1'⟩, by constructor <;> linarith⟩ h
      rw [Prod.mk.injEq] at h2
      exact Or.inr ⟨(hμ (j, true)).symm, by linarith [h2.1]⟩
    · rw [haT j u t hu0 hu1 ht, haT j' u' t' hu0' hu1' ht'] at h
      obtain ⟨rfl, h2⟩ := hinj j j' _ ⟨⟨by linarith, by linarith⟩, ⟨ht2.1, ht2.2⟩⟩ _
        ⟨⟨by linarith, by linarith⟩, ⟨ht2'.1, ht2'.2⟩⟩ h
      rw [Prod.mk.injEq] at h2
      exact Or.inl ⟨rfl, by linarith [h2.1], h2.2⟩
  · -- the arms lie on the rectangles
    intro i u t hu0 hu1 ht
    obtain ⟨⟨j, _ | _⟩, rfl⟩ := e.surjective i
    · simp only [Equiv.symm_apply_apply]
      exact ⟨j, u, -t, hu0, hu1, by rwa [abs_neg], (haF j u t hu0 hu1 ht).symm⟩
    · simp only [Equiv.symm_apply_apply]
      exact ⟨j, 1 - u, t, by linarith, by linarith, ht, (haT j u t hu0 hu1 ht).symm⟩
  · -- the halves of the arms sweep out the rectangles
    rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
    rcases le_total s (1 / 2) with hs | hs
    · refine ⟨e (j, false), s, -t, hs0, hs, by rwa [abs_neg], ?_⟩
      simp only [Equiv.symm_apply_apply]
      rw [haF j s (-t) hs0 hs1 (by rwa [abs_neg]), neg_neg]
    · refine ⟨e (j, true), 1 - s, t, by linarith, by linarith, ht, ?_⟩
      simp only [Equiv.symm_apply_apply]
      rw [haT j (1 - s) t (by linarith) (by linarith) ht, sub_sub_cancel]


/-! ### The long strips -/

/-- The maps `L l` are the *long strips* of the outer strips `σ` and the arms `arm`: smooth maps
of the plane such that, on the closed strip, `L l` is the outer strip `σ l` for the strip
parameter `x` in `[-1/4, 5/4]`, the arm of the framed point `gateA l`, run through outwards at
half speed, for `x` in `[-5/4, 1/4]`, and the arm of the framed point `gateB l`, run through
inwards at half speed and turned over, for `x` in `[3/4, 9/4]`. -/
structure IsLongStrips (σ : Fin n → ℝ × ℝ → E3) (arm : Fin (2 * n) → ℝ × ℝ → E3)
    (L : Fin n → ℝ × ℝ → E3) : Prop where
  /-- The long strips are smooth. -/
  contDiff : ∀ l, ContDiff ℝ ∞ (L l)
  /-- Before the strip comes the arm of its first framed point. -/
  left : ∀ l x t, -(5 / 4) ≤ x → x ≤ 1 / 4 → |t| ≤ 1 →
    L l (x, t) = reparam (arm (gateA l)) (1 / 8) (-(1 / 2)) 1 (x, t)
  /-- In the middle is the strip. -/
  mid : ∀ l x t, -(1 / 4) ≤ x → x ≤ 5 / 4 → |t| ≤ 1 → L l (x, t) = σ l (x, t)
  /-- After the strip comes the arm of its second framed point. -/
  right : ∀ l x t, 3 / 4 ≤ x → x ≤ 9 / 4 → |t| ≤ 1 →
    L l (x, t) = reparam (arm (gateB l)) (-(3 / 8)) (1 / 2) (-1) (x, t)

variable {σ : Fin n → ℝ × ℝ → E3} {a : Fin n → ℝ × ℝ → E3} {arm : Fin (2 * n) → ℝ × ℝ → E3}
  {μ : Equiv.Perm (Fin (2 * n))}

/-- Near its first framed point an outer strip is the arm of that framed point. -/
theorem eq_reparam_gateA (hσ : IsOuterStrips θ w σ) (harm : IsArms θ w a arm μ)
    (l : Fin n) {x t : ℝ} (hx0 : -(1 / 4) ≤ x) (hx1 : x ≤ 1 / 4) (ht : |t| ≤ 1) :
    σ l (x, t) = reparam (arm (gateA l)) (1 / 8) (-(1 / 2)) 1 (x, t) := by
  rw [reparam_apply, harm.eq_collar _ _ _ (by linarith) (by linarith) (by rwa [one_mul]),
    hσ.start l x t hx1, one_mul]
  congr 1
  ring

/-- Near its second framed point an outer strip is the arm of that framed point. -/
theorem eq_reparam_gateB (hσ : IsOuterStrips θ w σ) (harm : IsArms θ w a arm μ)
    (l : Fin n) {x t : ℝ} (hx0 : 3 / 4 ≤ x) (hx1 : x ≤ 5 / 4) (ht : |t| ≤ 1) :
    σ l (x, t) = reparam (arm (gateB l)) (-(3 / 8)) (1 / 2) (-1) (x, t) := by
  rw [reparam_apply, harm.eq_collar _ _ _ (by linarith) (by linarith)
    (by rwa [neg_one_mul, abs_neg]), hσ.finish l x t hx0, neg_one_mul]
  congr 1
  ring

/-- **The long strips exist**: the outer strip and the two arms, which agree on the collars, are
blended by a partition of unity in the strip parameter. -/
theorem exists_isLongStrips (hσ : IsOuterStrips θ w σ) (harm : IsArms θ w a arm μ) :
    ∃ L : Fin n → ℝ × ℝ → E3, IsLongStrips σ arm L := by
  have hA1 : ∀ x : ℝ, x ≤ -(1 / 4) → Real.smoothTransition (-4 * x) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hA0 : ∀ x : ℝ, 0 ≤ x → Real.smoothTransition (-4 * x) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hB1 : ∀ x : ℝ, 5 / 4 ≤ x → Real.smoothTransition (4 * (x - 1)) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hB0 : ∀ x : ℝ, x ≤ 1 → Real.smoothTransition (4 * (x - 1)) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨fun l p => Real.smoothTransition (-4 * p.1) •
      reparam (arm (gateA l)) (1 / 8) (-(1 / 2)) 1 p +
    Real.smoothTransition (4 * (p.1 - 1)) • reparam (arm (gateB l)) (-(3 / 8)) (1 / 2) (-1) p +
    (1 - Real.smoothTransition (-4 * p.1) - Real.smoothTransition (4 * (p.1 - 1))) • σ l p,
    fun l => ?_, fun l x t hx0 hx1 ht => ?_, fun l x t hx0 hx1 ht => ?_,
    fun l x t hx0 hx1 ht => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (-4 * p.1) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (4 * (p.1 - 1)) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact ((h1.smul (contDiff_reparam (harm.contDiff _) _ _ _)).add
      (h2.smul (contDiff_reparam (harm.contDiff _) _ _ _))).add
      (((contDiff_const.sub h1).sub h2).smul (hσ.contDiff l))
  · -- before the strip
    show Real.smoothTransition (-4 * x) • reparam (arm (gateA l)) (1 / 8) (-(1 / 2)) 1 (x, t) +
      Real.smoothTransition (4 * (x - 1)) • reparam (arm (gateB l)) (-(3 / 8)) (1 / 2) (-1) (x, t) +
      (1 - Real.smoothTransition (-4 * x) - Real.smoothTransition (4 * (x - 1))) • σ l (x, t) = _
    rw [hB0 x (by linarith)]
    rcases le_total x (-(1 / 4)) with hx | hx
    · rw [hA1 x hx]
      simp
    · rw [eq_reparam_gateA hσ harm l hx hx1 ht, zero_smul, add_zero, sub_zero, ← add_smul,
        add_sub_cancel, one_smul]
  · -- the strip
    show Real.smoothTransition (-4 * x) • reparam (arm (gateA l)) (1 / 8) (-(1 / 2)) 1 (x, t) +
      Real.smoothTransition (4 * (x - 1)) • reparam (arm (gateB l)) (-(3 / 8)) (1 / 2) (-1) (x, t) +
      (1 - Real.smoothTransition (-4 * x) - Real.smoothTransition (4 * (x - 1))) • σ l (x, t) = _
    rcases le_total x 0 with hx | hx
    · rw [hB0 x (by linarith), ← eq_reparam_gateA hσ harm l hx0 (by linarith) ht, zero_smul,
        add_zero, sub_zero, ← add_smul, add_sub_cancel, one_smul]
    · rw [hA0 x hx]
      rcases le_total x 1 with hx' | hx'
      · rw [hB0 x hx']
        simp
      · rw [← eq_reparam_gateB hσ harm l (by linarith) hx1 ht, zero_smul, zero_add, sub_zero,
          ← add_smul, add_sub_cancel, one_smul]
  · -- after the strip
    show Real.smoothTransition (-4 * x) • reparam (arm (gateA l)) (1 / 8) (-(1 / 2)) 1 (x, t) +
      Real.smoothTransition (4 * (x - 1)) • reparam (arm (gateB l)) (-(3 / 8)) (1 / 2) (-1) (x, t) +
      (1 - Real.smoothTransition (-4 * x) - Real.smoothTransition (4 * (x - 1))) • σ l (x, t) = _
    rw [hA0 x (by linarith)]
    rcases le_total x (5 / 4) with hx | hx
    · rw [eq_reparam_gateB hσ harm l hx0 hx ht, zero_smul, zero_add, sub_zero, ← add_smul,
        add_sub_cancel, one_smul]
    · rw [hB1 x hx]
      simp

/-- The long strips are immersed, from the middle of the rectangle before the strip to the middle
of the rectangle after it. -/
theorem IsLongStrips.injective_fderiv {L : Fin n → ℝ × ℝ → E3} (hL : IsLongStrips σ arm L)
    (hσ : IsOuterStrips θ w σ) (harm : IsArms θ w a arm μ) (l : Fin n) {x t : ℝ}
    (hx0 : -(3 / 4) ≤ x) (hx1 : x ≤ 7 / 4) (ht : |t| ≤ 1) :
    Injective (fderiv ℝ (L l) (x, t)) := by
  have hd : DifferentiableAt ℝ (L l) (x, t) := (hL.contDiff l).differentiable (by simp) _
  have ht2 := abs_le.1 ht
  rcases le_total x 0 with hx | hx
  · rw [fderiv_eq_of_eqOn_rect (a := -(5 / 4)) (b := 1 / 4) (c := -1) (d := 1) (by norm_num)
      (by norm_num) (p := (x, t)) ⟨⟨by linarith, by linarith⟩, ht2⟩ hd
      ((contDiff_reparam (harm.contDiff _) _ _ _).differentiable (by simp) _)
      (fun q hq => hL.left l q.1 q.2 hq.1.1 hq.1.2 (abs_le.2 hq.2))]
    refine injective_fderiv_reparam (by norm_num) one_ne_zero
      ((harm.contDiff _).differentiable (by simp) _)
      (harm.injective_fderiv _ _ _ ?_ ?_ ?_)
    · dsimp only
      linarith
    · dsimp only
      linarith
    · dsimp only
      rwa [one_mul]
  rcases le_total x 1 with hx' | hx'
  · rw [fderiv_eq_of_eqOn_rect (a := -(1 / 4)) (b := 5 / 4) (c := -1) (d := 1) (by norm_num)
      (by norm_num) (p := (x, t)) ⟨⟨by linarith, by linarith⟩, ht2⟩ hd
      ((hσ.contDiff l).differentiable (by simp) _)
      (fun q hq => hL.mid l q.1 q.2 hq.1.1 hq.1.2 (abs_le.2 hq.2))]
    exact hσ.injective_fderiv l x t hx hx' ht
  · rw [fderiv_eq_of_eqOn_rect (a := 3 / 4) (b := 9 / 4) (c := -1) (d := 1) (by norm_num)
      (by norm_num) (p := (x, t)) ⟨⟨by linarith, by linarith⟩, ht2⟩ hd
      ((contDiff_reparam (harm.contDiff _) _ _ _).differentiable (by simp) _)
      (fun q hq => hL.right l q.1 q.2 hq.1.1 hq.1.2 (abs_le.2 hq.2))]
    refine injective_fderiv_reparam (by norm_num) (by norm_num)
      ((harm.contDiff _).differentiable (by simp) _)
      (harm.injective_fderiv _ _ _ ?_ ?_ ?_)
    · dsimp only
      linarith
    · dsimp only
      linarith
    · dsimp only
      rwa [neg_one_mul, abs_neg]


/-! ### Directed long strips -/

/-- The framed point through which the long strip `d.1`, run through in the direction `d.2`
(`true`: the direction of the outer strip), leaves the cylinder: the arm of this framed point is
the beginning of the directed long strip. -/
def startPt (d : Fin n × Bool) : Fin (2 * n) :=
  if d.2 then gateA d.1 else gateB d.1

/-- Different directed long strips begin with the arms of different framed points. -/
theorem startPt_injective : Injective (startPt (n := n)) := by
  rintro ⟨l, _ | _⟩ ⟨l', _ | _⟩ h <;>
    simp only [startPt, gateA, gateB, Fin.mk.injEq, Bool.false_eq_true, if_false, if_true] at h
  · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl

/-- Every framed point is the first framed point of exactly one directed long strip. -/
theorem startPt_bijective : Bijective (startPt (n := n)) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨startPt_injective, by simp [mul_comm]⟩

/-- The strip parameter at which a directed long strip begins. -/
def dirStart (d : Fin n × Bool) : ℝ :=
  if d.2 then -(3 / 4) else 7 / 4

/-- The sign of the direction of a directed long strip. -/
def dirSign (d : Fin n × Bool) : ℝ :=
  if d.2 then 1 else -1

/-- The sign of a direction has square `1`. -/
theorem dirSign_mul_self (d : Fin n × Bool) : dirSign d * dirSign d = 1 := by
  rcases d with ⟨l, _ | _⟩ <;> simp [dirSign]

/-- The sign of a direction has absolute value `1`. -/
theorem abs_dirSign (d : Fin n × Bool) : |dirSign d| = 1 := by
  rcases d with ⟨l, _ | _⟩ <;> simp [dirSign]

/-- The directed long strip `d`: the long strip `d.1`, run through in the direction `d.2` at unit
speed, from the middle of a rectangle at the parameter `0` to the middle of a rectangle at the
parameter `5/2`; against the direction of the outer strip the width coordinate is reversed
too. -/
def piece (L : Fin n → ℝ × ℝ → E3) (d : Fin n × Bool) : ℝ × ℝ → E3 :=
  reparam (L d.1) (dirStart d) (dirSign d) (dirSign d)

variable {L : Fin n → ℝ × ℝ → E3}

/-- The directed long strips are smooth. -/
theorem IsLongStrips.contDiff_piece (hL : IsLongStrips σ arm L) (d : Fin n × Bool) :
    ContDiff ℝ ∞ (piece L d) :=
  contDiff_reparam (hL.contDiff _) _ _ _

/-- A directed long strip begins with the arm of its first framed point, run through outwards
from the middle of the rectangle. -/
theorem IsLongStrips.piece_start (hL : IsLongStrips σ arm L) (d : Fin n × Bool) {x t : ℝ}
    (hx0 : -(1 / 2) ≤ x) (hx1 : x ≤ 1) (ht : |t| ≤ 1) :
    piece L d (x, t) = arm (startPt d) ((1 - x) / 2, t) := by
  rcases d with ⟨l, _ | _⟩
  · simp only [piece, dirStart, dirSign, startPt, Bool.false_eq_true, if_false, reparam_apply]
    rw [hL.right l _ _ (by linarith) (by linarith) (by rwa [neg_one_mul, abs_neg]),
      reparam_apply]
    congr 1
    rw [Prod.mk.injEq]
    constructor <;> ring
  · simp only [piece, dirStart, dirSign, startPt, if_true, reparam_apply]
    rw [hL.left l _ _ (by linarith) (by linarith) (by rwa [one_mul]), reparam_apply]
    congr 1
    rw [Prod.mk.injEq]
    constructor <;> ring

/-- A directed long strip ends with the arm of its second framed point, run through inwards to
the middle of the rectangle and turned over. -/
theorem IsLongStrips.piece_end (hL : IsLongStrips σ arm L) (d : Fin n × Bool) {x t : ℝ}
    (hx0 : 3 / 2 ≤ x) (hx1 : x ≤ 3) (ht : |t| ≤ 1) :
    piece L d (x, t) = arm (startPt (d.1, !d.2)) ((x - 3 / 2) / 2, -t) := by
  rcases d with ⟨l, _ | _⟩
  · simp only [piece, dirStart, dirSign, startPt, Bool.false_eq_true, if_false, reparam_apply,
      Bool.not_false, if_true]
    rw [hL.left l _ _ (by linarith) (by linarith) (by rwa [neg_one_mul, abs_neg]),
      reparam_apply]
    congr 1
    rw [Prod.mk.injEq]
    constructor <;> ring
  · simp only [piece, dirStart, dirSign, startPt, if_true, reparam_apply, Bool.not_true,
      Bool.false_eq_true, if_false]
    rw [hL.right l _ _ (by linarith) (by linarith) (by rwa [one_mul]), reparam_apply]
    congr 1
    rw [Prod.mk.injEq]
    constructor <;> ring

/-- In the middle a directed long strip is the outer strip, run through in its direction. -/
theorem IsLongStrips.piece_mid (hL : IsLongStrips σ arm L) (d : Fin n × Bool) {x t : ℝ}
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 2) (ht : |t| ≤ 1) :
    piece L d (x, t) = σ d.1 (dirStart d + dirSign d * x, dirSign d * t) := by
  rw [piece, reparam_apply]
  refine hL.mid _ _ _ ?_ ?_ (by rw [abs_mul, abs_dirSign, one_mul]; exact ht)
  · rcases d with ⟨l, _ | _⟩ <;> simp only [dirStart, dirSign, Bool.false_eq_true, if_false,
      if_true] <;> linarith
  · rcases d with ⟨l, _ | _⟩ <;> simp only [dirStart, dirSign, Bool.false_eq_true, if_false,
      if_true] <;> linarith

/-- For the parameters strictly between `1` and `3/2` the strip parameter of a directed long
strip lies strictly between `1/4` and `3/4`, where the outer strip is outside the cylinder. -/
theorem dirStart_add_mem_Ioo (d : Fin n × Bool) {x : ℝ} (hx0 : 1 < x) (hx1 : x < 3 / 2) :
    1 / 4 < dirStart d + dirSign d * x ∧ dirStart d + dirSign d * x < 3 / 4 := by
  rcases d with ⟨l, _ | _⟩ <;> simp only [dirStart, dirSign, Bool.false_eq_true, if_false,
    if_true] <;> constructor <;> linarith

/-- The directed long strips are immersed. -/
theorem IsLongStrips.injective_fderiv_piece (hL : IsLongStrips σ arm L)
    (hσ : IsOuterStrips θ w σ) (harm : IsArms θ w a arm μ) (d : Fin n × Bool) {x t : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 5 / 2) (ht : |t| ≤ 1) :
    Injective (fderiv ℝ (piece L d) (x, t)) := by
  have hne : dirSign d ≠ 0 := by
    intro h
    have := dirSign_mul_self d
    rw [h, mul_zero] at this
    exact zero_ne_one this
  refine injective_fderiv_reparam hne hne ((hL.contDiff _).differentiable (by simp) _)
    (hL.injective_fderiv hσ harm _ ?_ ?_ (by rw [abs_mul, abs_dirSign, one_mul]; exact ht))
  · rcases d with ⟨l, _ | _⟩ <;> simp only [dirStart, dirSign, Bool.false_eq_true, if_false,
      if_true] <;> linarith
  · rcases d with ⟨l, _ | _⟩ <;> simp only [dirStart, dirSign, Bool.false_eq_true, if_false,
      if_true] <;> linarith

/-- **One direction for each closed chain of long strips.**  Let `μ` be the involution of the
framed points that exchanges the two ends of every rectangle.  The directed long strip that
follows the directed long strip `d` is the one beginning at the framed point `μ i`, where `i` is
the framed point at which `d` ends; this is a permutation `S` of the directed long strips, and
there is a set of directed long strips, stable under `S`, which contains every long strip in
exactly one direction. -/
theorem exists_directions (μ : Equiv.Perm (Fin (2 * n))) (hμ1 : ∀ i, μ i ≠ i)
    (hμ2 : ∀ i, μ (μ i) = i) :
    ∃ (S : Equiv.Perm (Fin n × Bool)) (P : Set (Fin n × Bool)),
      (∀ d, startPt (S d) = μ (startPt (d.1, !d.2))) ∧ (∀ d, S d ∈ P ↔ d ∈ P) ∧
      ∀ d : Fin n × Bool, (d.1, !d.2) ∈ P ↔ d ∉ P := by
  let eS : Fin n × Bool ≃ Fin (2 * n) := Equiv.ofBijective startPt startPt_bijective
  let S : Equiv.Perm (Fin n × Bool) :=
    ((((Equiv.refl (Fin n)).prodCongr Equiv.boolNot).trans eS).trans μ).trans eS.symm
  have hS : ∀ d, startPt (S d) = μ (startPt (d.1, !d.2)) := by
    intro d
    show eS (eS.symm (μ (eS (Prod.map id Equiv.boolNot d)))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hconj : ∀ d : Fin n × Bool, (((S ((S d).1, !(S d).2)).1, !(S ((S d).1, !(S d).2)).2) :
      Fin n × Bool) = d := by
    intro d
    have h1 : S ((S d).1, !(S d).2) = (d.1, !d.2) := by
      apply startPt_injective
      rw [hS]
      simp only [Bool.not_not, Prod.mk.eta]
      rw [hS, hμ2]
    rw [h1]
    simp
  have hfix : ∀ d : Fin n × Bool, ((d.1, !d.2) : Fin n × Bool) ≠ d := by
    intro d h
    have := congrArg Prod.snd h
    simp at this
  have hodd : ∀ d : Fin n × Bool, ((d.1, !d.2) : Fin n × Bool) ≠ S d := by
    intro d h
    have h1 := hS d
    rw [← h] at h1
    exact hμ1 _ h1.symm
  obtain ⟨P, hP1, hP2⟩ := Equiv.Perm.exists_section_of_reversal S
    (fun d : Fin n × Bool => (d.1, !d.2)) (fun d => by simp) hconj hfix hodd
  exact ⟨S, P, hS, hP1, hP2⟩


/-! ### The closed family -/

/-- **The closed family of a collared link.**  The annuli of a relative link of the cylinder and
its long strips, each in the direction chosen for its closed chain, are swept out by a family of
bands of which every long strip, in its chosen direction, is a lengthwise full-width piece. -/
theorem exists_isBandFamily_of_longStrips {m' : ℕ} {b : Fin m' → ℝ × ℝ → E3}
    (hσ : IsOuterStrips θ w σ) (hba : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (harm : IsArms θ w a arm μ) (hL : IsLongStrips σ arm L) :
    ∃ (k : ℕ) (Ψ : Fin k → ℝ × ℝ → E3), IsBandFamily 𝓘(ℝ, E3) Ψ ∧
      (∀ x ∈ bandSet Ψ, x ∈ bandSet b ∨ ∃ (d : Fin n × Bool) (y t : ℝ),
        0 ≤ y ∧ y ≤ 5 / 2 ∧ |t| ≤ 1 ∧ piece L d (y, t) = x) ∧
      bandSet b ∪ arcSet a ⊆ bandSet Ψ ∧
      ∀ l, ∃ (d : Fin n × Bool) (i : Fin k) (c v : ℝ), d.1 = l ∧ 0 < v ∧
        ∀ x t, 0 ≤ x → x ≤ 5 / 2 → |t| ≤ 1 → Ψ i (c + v * x, t) = piece L d (x, t) := by
  classical
  obtain ⟨hb, hbint, -, -, -, hdisj, haN, -, -⟩ := hba
  obtain ⟨hbsm, hbper, hbimm, hbinj⟩ := isBandFamily_iff_fderiv.1 hb
  obtain ⟨S, P, hS, hPS, hPflip⟩ := exists_directions μ harm.mate_ne harm.mate_mate
  -- where the points of the pieces lie
  have harc_cyl : ∀ x ∈ arcSet a, x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact (haN j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1.1
  have hb_cyl : ∀ i s t, |t| ≤ 1 → b i (s, t) 0 ^ 2 + b i (s, t) 1 ^ 2 ≤ 1 := fun i s t ht =>
    (interior_subset (hbint i s t ht)).1
  have hb_arc : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ arcSet a := by
    rintro i s t ht ⟨j, s', t', hs0, hs1, ht', h⟩
    exact hdisj i j s t ht (s', t') ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩ h.symm
  have hA : ∀ (d : Fin n × Bool) (x t : ℝ), 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
      piece L d (x, t) = arm (startPt d) ((1 - x) / 2, t) := fun d x t hx0 hx1 ht =>
    hL.piece_start d (by linarith) hx1 ht
  have hB : ∀ (d : Fin n × Bool) (x t : ℝ), 3 / 2 ≤ x → x ≤ 5 / 2 → |t| ≤ 1 →
      piece L d (x, t) = arm (startPt (d.1, !d.2)) ((x - 3 / 2) / 2, -t) := fun d x t hx0 hx1 ht =>
    hL.piece_end d hx0 (by linarith) ht
  have hM : ∀ (d : Fin n × Bool) (x t : ℝ), 1 < x → x < 3 / 2 → |t| ≤ 1 →
      1 < piece L d (x, t) 0 ^ 2 + piece L d (x, t) 1 ^ 2 := by
    intro d x t hx0 hx1 ht
    rw [hL.piece_mid d (by linarith) (by linarith) ht]
    exact hσ.outside _ _ _ (dirStart_add_mem_Ioo d hx0 hx1).1 (dirStart_add_mem_Ioo d hx0 hx1).2
      (by rw [abs_mul, abs_dirSign, one_mul]; exact ht)
  have hAarc : ∀ (d : Fin n × Bool) (x t : ℝ), 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
      piece L d (x, t) ∈ arcSet a := by
    intro d x t hx0 hx1 ht
    rw [hA d x t hx0 hx1 ht]
    exact harm.mem_arcSet _ _ _ (by linarith) (by linarith) ht
  have hBarc : ∀ (d : Fin n × Bool) (x t : ℝ), 3 / 2 ≤ x → x ≤ 5 / 2 → |t| ≤ 1 →
      piece L d (x, t) ∈ arcSet a := by
    intro d x t hx0 hx1 ht
    rw [hB d x t hx0 hx1 ht]
    exact harm.mem_arcSet _ _ _ (by linarith) (by linarith) (by rwa [abs_neg])
  have hzone : ∀ (d : Fin n × Bool) (x t : ℝ), 0 ≤ x → x ≤ 5 / 2 → |t| ≤ 1 →
      piece L d (x, t) ∈ arcSet a ∨ 1 < piece L d (x, t) 0 ^ 2 + piece L d (x, t) 1 ^ 2 := by
    intro d x t hx0 hx1 ht
    rcases le_or_gt x 1 with h1 | h1
    · exact Or.inl (hAarc d x t hx0 h1 ht)
    rcases lt_or_ge x (3 / 2) with h2 | h2
    · exact Or.inr (hM d x t h1 h2 ht)
    · exact Or.inl (hBarc d x t h2 hx1 ht)
  -- the chosen directions
  have hK1 : ∀ d d' : Fin n × Bool, d ∈ P → d' ∈ P → d.1 = d'.1 → d = d' := by
    rintro ⟨l, β⟩ ⟨l', β'⟩ hd hd' h
    obtain rfl : l = l' := h
    by_cases hβ : β = β'
    · rw [hβ]
    · exfalso
      have h1 : β' = !β := by
        rcases β with _ | _ <;> rcases β' with _ | _ <;> simp at hβ ⊢
      rw [h1] at hd'
      exact (hPflip (l, β)).1 hd' hd
  have hK2 : ∀ d d' : Fin n × Bool, d ∈ P → d' ∈ P → startPt d' ≠ μ (startPt d) := by
    intro d d' hd hd' h
    have h1 := hS (d.1, !d.2)
    simp only [Bool.not_not, Prod.mk.eta] at h1
    rw [← h] at h1
    have h2 := startPt_injective h1
    have h3 : ((d.1, !d.2) : Fin n × Bool) ∈ P := by
      rw [← hPS, h2]
      exact hd'
    exact (hPflip d).1 h3 hd
  have hK3 : ∀ d d' : Fin n × Bool, d ∈ P → d' ∈ P → startPt d ≠ startPt (d'.1, !d'.2) := by
    intro d d' hd hd' h
    have h1 := startPt_injective h
    rw [h1] at hd
    exact (hPflip d').1 hd hd'
  -- the pieces
  let R : Fin m' ⊕ {d : Fin n × Bool // d ∈ P} → ℝ × ℝ → E3 :=
    Sum.elim b (fun d => piece L d.1)
  let ℓ : Fin m' ⊕ {d : Fin n × Bool // d ∈ P} → ℝ := Sum.elim (fun _ => 1) (fun _ => 5 / 2)
  let ν : Equiv.Perm (Fin m' ⊕ {d : Fin n × Bool // d ∈ P}) :=
    Equiv.sumCongr (Equiv.refl _) (S.subtypePerm hPS)
  have hR : ∀ p, ContDiff ℝ ∞ (R p) := by
    rintro (i | d)
    · exact hbsm i
    · exact hL.contDiff_piece d.1
  have hℓ : ∀ p, 0 < ℓ p := by
    rintro (i | d)
    · exact one_pos
    · show (0 : ℝ) < 5 / 2
      norm_num
  have hjoin : ∀ p x t, |x| < 1 / 2 → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t) := by
    rintro (i | ⟨d, hd⟩) x t hx ht
    · show b i (x, t) = b i (1 + x, t)
      rw [add_comm, hbper]
    · show piece L (S d) (x, t) = piece L d (5 / 2 + x, t)
      have hx2 := abs_lt.1 hx
      rw [hL.piece_start (S d) (by linarith) (by linarith) ht,
        hL.piece_end d (by linarith) (by linarith) ht, hS d, harm.mate]
      congr 1
      rw [Prod.mk.injEq]
      constructor <;> ring
  have himm : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → Injective (fderiv ℝ (R p) (x, t)) := by
    rintro (i | ⟨d, hd⟩) x t hx0 hx1 ht
    · exact hbimm i x t ht
    · exact hL.injective_fderiv_piece hσ harm d hx0 hx1 ht
  have hinj : ∀ p q x y t t', 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → |t| ≤ 1 → |t'| ≤ 1 →
      R p (x, t) = R q (y, t') → p = q ∧ x = y ∧ t = t' := by
    rintro (i | ⟨d, hd⟩) (i' | ⟨d', hd'⟩) x y t t' hx0 hx1 hy0 hy1 ht ht' h
    · -- two annuli
      have hx1' : x < 1 := hx1
      have hy1' : y < 1 := hy1
      obtain ⟨rfl, rfl, k, hk⟩ := hbinj i i' x t y t' ht ht' h
      have h1 : ((k : ℤ) : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < k := by linarith
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      obtain rfl : k = 0 := by omega
      exact ⟨rfl, by simpa using hk.symm, rfl⟩
    · -- an annulus and a long strip
      exfalso
      have hy1' : y < 5 / 2 := hy1
      have h' : b i (x, t) = piece L d' (y, t') := h
      rcases hzone d' y t' hy0 hy1'.le ht' with h1 | h1
      · rw [← h'] at h1
        exact hb_arc i x t ht h1
      · rw [← h'] at h1
        linarith [hb_cyl i x t ht]
    · -- a long strip and an annulus
      exfalso
      have hx1' : x < 5 / 2 := hx1
      have h' : piece L d (x, t) = b i' (y, t') := h
      rcases hzone d x t hx0 hx1'.le ht with h1 | h1
      · rw [h'] at h1
        exact hb_arc i' y t' ht' h1
      · rw [h'] at h1
        linarith [hb_cyl i' y t' ht']
    · -- two long strips
      have hx1' : x < 5 / 2 := hx1
      have hy1' : y < 5 / 2 := hy1
      have h' : piece L d (x, t) = piece L d' (y, t') := h
      have hgoal : d = d' ∧ x = y ∧ t = t' →
          (Sum.inr ⟨d, hd⟩ : Fin m' ⊕ {d : Fin n × Bool // d ∈ P}) = Sum.inr ⟨d', hd'⟩ ∧
            x = y ∧ t = t' := by
        rintro ⟨rfl, h2, h3⟩
        exact ⟨rfl, h2, h3⟩
      apply hgoal
      have hout : ∀ (e e' : Fin n × Bool) (x y t t' : ℝ), 0 ≤ x → x ≤ 5 / 2 → |t| ≤ 1 →
          1 < y → y < 3 / 2 → |t'| ≤ 1 → (x ≤ 1 ∨ 3 / 2 ≤ x) →
          piece L e (x, t) ≠ piece L e' (y, t') := by
        intro e e' x y t t' hx0 hx1 ht hy0 hy1 ht' hx h
        have h1 := hM e' y t' hy0 hy1 ht'
        rw [← h] at h1
        have h2 : piece L e (x, t) ∈ arcSet a := by
          rcases hx with hx | hx
          · exact hAarc e x t hx0 hx ht
          · exact hBarc e x t hx hx1 ht
        linarith [harc_cyl _ h2]
      rcases le_or_gt x 1 with hxA | hxA
      · -- the first arm of the first strip
        rcases le_or_gt y 1 with hyA | hyA
        · rw [hA d x t hx0 hxA ht, hA d' y t' hy0 hyA ht'] at h'
          rcases harm.inj _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
            ht ht' h' with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
          · exact ⟨startPt_injective h1, by linarith, h3⟩
          · exact absurd h1 (hK2 d d' hd hd')
        rcases lt_or_ge y (3 / 2) with hyM | hyB
        · exact absurd h' (hout d d' x y t t' hx0 hx1'.le ht hyA hyM ht' (Or.inl hxA))
        · rw [hA d x t hx0 hxA ht, hB d' y t' hyB hy1'.le ht'] at h'
          rcases harm.inj _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
            ht (by rwa [abs_neg]) h' with ⟨h1, -, -⟩ | ⟨-, h2⟩
          · exact absurd h1 (hK3 d d' hd hd')
          · exfalso
            linarith
      rcases lt_or_ge x (3 / 2) with hxM | hxB
      · -- the outer part of the first strip
        rcases le_or_gt y 1 with hyA | hyA
        · exact absurd h'.symm (hout d' d y x t' t hy0 hy1'.le ht' hxA hxM ht (Or.inl hyA))
        rcases lt_or_ge y (3 / 2) with hyM | hyB
        · rw [hL.piece_mid d (by linarith) (by linarith) ht,
            hL.piece_mid d' (by linarith) (by linarith) ht'] at h'
          have hX := dirStart_add_mem_Ioo d hxA hxM
          have hY := dirStart_add_mem_Ioo d' hyA hyM
          obtain ⟨h1, h2, h3⟩ := hσ.inj _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
            (by linarith) (by rw [abs_mul, abs_dirSign, one_mul]; exact ht)
            (by rw [abs_mul, abs_dirSign, one_mul]; exact ht') h'
          obtain rfl := hK1 d d' hd hd' h1
          have hne : dirSign d ≠ 0 := by
            intro h0
            have := dirSign_mul_self d
            rw [h0, mul_zero] at this
            exact zero_ne_one this
          exact ⟨rfl, mul_left_cancel₀ hne (add_left_cancel h2), mul_left_cancel₀ hne h3⟩
        · exact absurd h'.symm (hout d' d y x t' t hy0 hy1'.le ht' hxA hxM ht (Or.inr hyB))
      · -- the second arm of the first strip
        rcases le_or_gt y 1 with hyA | hyA
        · rw [hB d x t hxB hx1'.le ht, hA d' y t' hy0 hyA ht'] at h'
          rcases harm.inj _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
            (by rwa [abs_neg]) ht' h' with ⟨h1, -, -⟩ | ⟨-, h2⟩
          · exact absurd h1.symm (hK3 d' d hd' hd)
          · exfalso
            linarith
        rcases lt_or_ge y (3 / 2) with hyM | hyB
        · exact absurd h' (hout d d' x y t t' hx0 hx1'.le ht hyA hyM ht' (Or.inr hxB))
        · rw [hB d x t hxB hx1'.le ht, hB d' y t' hyB hy1'.le ht'] at h'
          rcases harm.inj _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
            (by rwa [abs_neg]) (by rwa [abs_neg]) h' with ⟨h1, h2, h3⟩ | ⟨-, h2⟩
          · have h4 := startPt_injective h1
            rw [Prod.mk.injEq] at h4
            exact ⟨Prod.ext h4.1 (Bool.not_injective h4.2), by linarith, neg_injective h3⟩
          · exfalso
            linarith
  obtain ⟨k, Ψ, hΨ, hset, -, -, -, hwin⟩ :=
    exists_isBandFamily_of_pieces_of_windows R ℓ ν (ρ := 1 / 2) (by norm_num) hR hℓ hjoin himm hinj
  refine ⟨k, Ψ, hΨ, ?_, ?_, ?_⟩
  · -- every point of the family lies on a piece
    intro x hx
    rw [hset] at hx
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    obtain ⟨⟨y, t⟩, ⟨⟨hy0, hy1⟩, ht⟩, rfl⟩ := hp
    rcases p with i | ⟨d, hd⟩
    · exact Or.inl ⟨i, y, t, abs_le.2 ht, rfl⟩
    · exact Or.inr ⟨d, y, t, hy0, hy1, abs_le.2 ht, rfl⟩
  · -- the link lies on the family
    rw [hset]
    rintro x (⟨i, s, t, ht, rfl⟩ | hx)
    · refine mem_iUnion.2 ⟨Sum.inl i, (Int.fract s, t),
        ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩
      show b i (Int.fract s, t) = b i (s, t)
      have := hb.apply_add_int i (Int.fract s) t ⌊s⌋
      rw [Int.fract_add_floor] at this
      exact this.symm
    · obtain ⟨i, u, t, hu0, hu1, ht, rfl⟩ := harm.exists_of_mem_arcSet x hx
      obtain ⟨d, rfl⟩ := startPt_bijective.2 i
      by_cases hd : d ∈ P
      · have h1 : (0 : ℝ) ≤ 1 - 2 * u := by linarith
        have h2 : 1 - 2 * u ≤ (5 / 2 : ℝ) := by linarith
        refine mem_iUnion.2 ⟨Sum.inr ⟨d, hd⟩, (1 - 2 * u, t), ⟨⟨h1, h2⟩, abs_le.1 ht⟩, ?_⟩
        show piece L d (1 - 2 * u, t) = _
        rw [hA d _ t (by linarith) (by linarith) ht]
        congr 1
        rw [Prod.mk.injEq]
        constructor <;> ring
      · have hd' : ((d.1, !d.2) : Fin n × Bool) ∈ P := (hPflip d).2 hd
        have h1 : (0 : ℝ) ≤ 3 / 2 + 2 * u := by linarith
        have h2 : 3 / 2 + 2 * u ≤ (5 / 2 : ℝ) := by linarith
        refine mem_iUnion.2 ⟨Sum.inr ⟨(d.1, !d.2), hd'⟩, (3 / 2 + 2 * u, -t),
          ⟨⟨h1, h2⟩, abs_le.1 (by rwa [abs_neg])⟩, ?_⟩
        show piece L (d.1, !d.2) (3 / 2 + 2 * u, -t) = _
        rw [hB (d.1, !d.2) _ (-t) (by linarith) (by linarith) (by rwa [abs_neg])]
        simp only [Bool.not_not, Prod.mk.eta, neg_neg]
        congr 1
        rw [Prod.mk.injEq]
        constructor <;> ring
  · -- every long strip is a window
    intro l
    by_cases hl : ((l, true) : Fin n × Bool) ∈ P
    · obtain ⟨i, c, v, hv, hw⟩ := hwin (Sum.inr ⟨(l, true), hl⟩)
      exact ⟨(l, true), i, c, v, rfl, hv, hw⟩
    · have hl' : ((l, false) : Fin n × Bool) ∈ P := (hPflip (l, true)).2 hl
      obtain ⟨i, c, v, hv, hw⟩ := hwin (Sum.inr ⟨(l, false), hl'⟩)
      exact ⟨(l, false), i, c, v, rfl, hv, hw⟩


end Closing

open Closing

/-! ### The gated family -/

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}
  {a : Fin n → ℝ × ℝ → E3}

/-- **Closing up a collared link.**  A relative link of the cylinder whose rectangles are radial
collars near their ends, with everything else over the disc of radius `1/2` at heights between
`1/4` and `3/4`, is the cut of a gated family of bands, in which the strips continue as exact
radial collars down to the radius `1/2` and everything else lies over the disc of radius `1/2`,
at heights between `1/4` and `3/4`. -/
theorem exists_isGated_of_collars (hσ : IsOuterStrips θ w σ) {m' : ℕ}
    {b : Fin m' → ℝ × ℝ → E3} (hba : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) b a)
    (hends : ∀ j, ∃ i i', (∀ s t, 0 ≤ s → s ≤ 1 / 4 → |t| ≤ 1 →
        a j (s, t) = collar (θ i) w (1 - 2 * s) (-t)) ∧
      ∀ s t, 3 / 4 ≤ s → s ≤ 1 → |t| ≤ 1 → a j (s, t) = collar (θ i') w (2 * s - 1) t)
    (hmid : ∀ j s t, 1 / 4 ≤ s → s ≤ 3 / 4 → |t| ≤ 1 →
      a j (s, t) 0 ^ 2 + a j (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |a j (s, t) 2 - 1 / 2| ≤ 1 / 4)
    (hann : ∀ i s t, |t| ≤ 1 →
      b i (s, t) 0 ^ 2 + b i (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |b i (s, t) 2 - 1 / 2| ≤ 1 / 4) :
    ∃ (k : ℕ) (Ψ : Fin k → ℝ × ℝ → E3) (iW : Fin n → Fin k) (tW cW eW : Fin n → ℝ),
      IsGated σ Ψ iW tW cW eW ∧ bandSet Ψ ∩ cyl = bandSet b ∪ arcSet a ∧
      (∀ l x t, -(1 / 4) ≤ x → x ≤ 5 / 4 → |t| ≤ 1 →
        Ψ (iW l) (tW l + cW l * x, eW l * t) = σ l (x, t)) ∧
      ∀ i s t, |t| ≤ 1 → ¬ InWindow iW tW cW (-(1 / 4)) (5 / 4) i s →
        Ψ i (s, t) 0 ^ 2 + Ψ i (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |Ψ i (s, t) 2 - 1 / 2| ≤ 1 / 4 := by
  obtain ⟨arm, μ, harm⟩ := exists_isArms hba hends hmid
  obtain ⟨L, hL⟩ := exists_isLongStrips hσ harm
  obtain ⟨k, Ψ, hΨ, hcover, hsub, hwin⟩ := exists_isBandFamily_of_longStrips hσ hba harm hL
  have hΨinj := (isBandFamily_iff_fderiv.1 hΨ).2.2.2
  have hdabs : ∀ (d : Fin n × Bool) (t : ℝ), |t| ≤ 1 → |dirSign d * t| ≤ 1 := fun d t ht => by
    rw [abs_mul, abs_dirSign, one_mul]
    exact ht
  -- the window data: the outer strip inside its long strip
  have hdata : ∀ l, ∃ (i : Fin k) (tw cw ew : ℝ), 0 < cw * ew ∧ |ew| = 1 ∧
      ∀ x t, -(1 / 4) ≤ x → x ≤ 5 / 4 → |t| ≤ 1 → Ψ i (tw + cw * x, ew * t) = σ l (x, t) := by
    intro l
    obtain ⟨d, i, c, v, rfl, hv, hw⟩ := hwin l
    refine ⟨i, c - v * dirSign d * dirStart d, v * dirSign d, dirSign d, ?_, abs_dirSign d, ?_⟩
    · rw [mul_assoc, dirSign_mul_self, mul_one]
      exact hv
    · intro x t hx0 hx1 ht
      have hxp : 1 / 2 ≤ dirSign d * (x - dirStart d) ∧ dirSign d * (x - dirStart d) ≤ 2 := by
        rcases d with ⟨l, _ | _⟩ <;> simp only [dirStart, dirSign, Bool.false_eq_true, if_false,
          if_true] <;> constructor <;> linarith
      have h1 := hw (dirSign d * (x - dirStart d)) (dirSign d * t) (by linarith) (by linarith)
        (hdabs d t ht)
      rw [hL.piece_mid d hxp.1 hxp.2 (hdabs d t ht)] at h1
      have e1 : dirStart d + dirSign d * (dirSign d * (x - dirStart d)) = x := by
        rw [← mul_assoc, dirSign_mul_self]
        ring
      have e2 : dirSign d * (dirSign d * t) = t := by
        rw [← mul_assoc, dirSign_mul_self, one_mul]
      rw [e1, e2] at h1
      rw [← h1]
      congr 1
      rw [Prod.mk.injEq]
      exact ⟨by ring, rfl⟩
  choose iW tW cW eW hsign hE hext using hdata
  have hEsq : ∀ l, eW l * eW l = 1 := fun l => by
    rw [← abs_mul_abs_self, hE l, one_mul]
  -- the points of the extended windows
  have hwinpt : ∀ (i : Fin k) (s t : ℝ), |t| ≤ 1 → ∀ (l : Fin n) (m : ℤ) (x : ℝ), iW l = i →
      -(1 / 4) ≤ x → x ≤ 5 / 4 → s = tW l + cW l * x + m → Ψ i (s, t) = σ l (x, eW l * t) := by
    intro i s t ht l m x hi hx0 hx1 hs
    have h1 := hext l x (eW l * t) hx0 hx1 (by rw [abs_mul, hE l, one_mul]; exact ht)
    rw [← mul_assoc, hEsq, one_mul] at h1
    rw [← h1, ← hi, hs, hΨ.apply_add_int]
  -- everything else lies over the disc of radius `1/2`
  have hinner : ∀ i s t, |t| ≤ 1 → ¬ InWindow iW tW cW (-(1 / 4)) (5 / 4) i s →
      Ψ i (s, t) 0 ^ 2 + Ψ i (s, t) 1 ^ 2 ≤ 1 / 4 ∧ |Ψ i (s, t) 2 - 1 / 2| ≤ 1 / 4 := by
    intro i s t ht hnw
    rcases hcover _ ⟨i, s, t, ht, rfl⟩ with ⟨i', s', t', ht', h⟩ | ⟨d, y, t', hy0, hy1, ht', h⟩
    · rw [← h]
      exact hann i' s' t' ht'
    · rcases lt_or_ge y (1 / 2) with hy | hy
      · rw [← h, hL.piece_start d (by linarith) (by linarith) ht']
        exact harm.middle _ _ _ (by linarith) (by linarith) ht'
      rcases le_or_gt y 2 with hy' | hy'
      · exfalso
        apply hnw
        rw [hL.piece_mid d hy hy' ht'] at h
        have hXr : -(1 / 4) ≤ dirStart d + dirSign d * y ∧ dirStart d + dirSign d * y ≤ 5 / 4 := by
          rcases d with ⟨l, _ | _⟩ <;> simp only [dirStart, dirSign, Bool.false_eq_true, if_false,
            if_true] <;> constructor <;> linarith
        have h2 := hext d.1 _ (dirSign d * t') hXr.1 hXr.2 (hdabs d t' ht')
        rw [← h2] at h
        obtain ⟨hi, -, m, hm⟩ := hΨinj _ _ _ _ _ _
          (by rw [abs_mul, hE, one_mul]; exact hdabs d t' ht') ht h
        exact ⟨d.1, m, _, hi, hXr.1, hXr.2, hm⟩
      · rw [← h, hL.piece_end d (by linarith) (by linarith) ht']
        exact harm.middle _ _ _ (by linarith) (by linarith) (by rwa [abs_neg])
  -- the cut
  have hcut : bandSet Ψ ∩ cyl = bandSet b ∪ arcSet a := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxc⟩
      rcases hcover x hx with h | ⟨d, y, t, hy0, hy1, ht, rfl⟩
      · exact Or.inl h
      · right
        rcases le_or_gt y 1 with h1 | h1
        · rw [hL.piece_start d (by linarith) h1 ht]
          exact harm.mem_arcSet _ _ _ (by linarith) (by linarith) ht
        rcases lt_or_ge y (3 / 2) with h2 | h2
        · exfalso
          rw [hL.piece_mid d (by linarith) (by linarith) ht] at hxc
          have := hσ.outside d.1 _ _ (dirStart_add_mem_Ioo d h1 h2).1
            (dirStart_add_mem_Ioo d h1 h2).2 (hdabs d t ht)
          linarith [hxc.1]
        · rw [hL.piece_end d h2 (by linarith) ht]
          exact harm.mem_arcSet _ _ _ (by linarith) (by linarith) (by rwa [abs_neg])
    · intro x hx
      refine ⟨hsub hx, ?_⟩
      rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
      · exact interior_subset (hba.2.1 i s t ht)
      · exact (hba.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).1
  refine ⟨k, Ψ, iW, tW, cW, eW, ⟨hΨ, fun l => ⟨hsign l, hE l⟩, ?_, ?_, ?_, ?_, ?_⟩, hcut, hext,
    hinner⟩
  · -- the windows
    exact fun l x t hx0 hx1 ht => hext l x t (by linarith) (by linarith) ht
  · -- the collar pieces
    intro l x hx
    refine ⟨1, one_pos, le_rfl, fun t ht => ?_⟩
    rw [one_mul]
    rcases hx with hx | hx
    · exact hext l x t (by linarith [hx.1]) (by linarith [hx.2]) ht
    · exact hext l x t (by linarith [hx.1]) (by linarith [hx.2]) ht
  · -- the transit pieces
    intro l x hx
    have h1 : Ψ (iW l) (tW l + cW l * x, eW l * 0) = σ l (x, 0) := by
      rcases hx with hx | hx
      · exact hext l x 0 (by linarith [hx.1]) (by linarith [hx.2]) (by simp)
      · exact hext l x 0 (by linarith [hx.1]) (by linarith [hx.2]) (by simp)
    rw [mul_zero] at h1
    rw [h1]
  · -- outside the windows the bands lie in the arena
    intro i s t ht hnw
    by_cases hw : InWindow iW tW cW (-(1 / 4)) (5 / 4) i s
    · obtain ⟨l, m, x, hi, hx0, hx1, hs⟩ := hw
      have hx : x < 0 ∨ 1 < x := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hnw ⟨l, m, x, hi, hcon.1, hcon.2, hs⟩
      rw [hwinpt i s t ht l m x hi hx0 hx1 hs]
      rcases hx with hx | hx
      · rw [hσ.start l x _ (by linarith)]
        refine ⟨?_, ?_⟩
        · rw [collar_sq_add_sq]
          exact sq_lt_sq' (by linarith) (by linarith)
        · rw [collar_apply_two]
          norm_num
      · rw [hσ.finish l x _ (by linarith)]
        refine ⟨?_, ?_⟩
        · rw [collar_sq_add_sq]
          exact sq_lt_sq' (by linarith) (by linarith)
        · rw [collar_apply_two]
          norm_num
    · obtain ⟨h1, h2⟩ := hinner i s t ht hw
      exact ⟨lt_of_le_of_lt h1 (by norm_num), lt_of_le_of_lt h2 (by norm_num)⟩
  · -- outside the extended windows the cores lie over the disc of radius `5/8`
    intro i s hnw
    by_cases hw : InWindow iW tW cW (-(1 / 4)) (5 / 4) i s
    · obtain ⟨l, m, x, hi, hx0, hx1, hs⟩ := hw
      have hx : x < -(1 / 8) ∨ 9 / 8 < x := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hnw ⟨l, m, x, hi, hcon.1, hcon.2, hs⟩
      rw [hwinpt i s 0 (by simp) l m x hi hx0 hx1 hs]
      rcases hx with hx | hx
      · rw [hσ.start l x _ (by linarith), collar_sq_add_sq]
        exact sq_lt_sq' (by linarith) (by linarith)
      · rw [hσ.finish l x _ (by linarith), collar_sq_add_sq]
        exact sq_lt_sq' (by linarith) (by linarith)
    · exact lt_of_le_of_lt (hinner i s 0 (by simp) hw).1 (by norm_num)

end RelKauffmanCylinder

end Skein
