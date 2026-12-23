/-
The fibrations of flat 3-manifolds by the lines parallel to one axis.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Fibration
import Canon.Lemmas.Manifold3.SeifertFibred.MatchedTubes
import Canon.Lemmas.Manifold3.SeifertFibred.Projection
import Canon.Lemmas.Manifold3.SeifertFibred.Transport

/-!
# Fibrations by axis lines

A map `P` of `ℂ × ℝ` onto a manifold is an axis covering when it is a local homeomorphism whose
point inverses are the orbits of finitely many motions `(a, t) ↦ (σ a + c, ε t + d)` followed by
integral translations, and the only motions with a fixed point of the base are integral translations
and half screws: `σ = -id`, `ε = 1` and `d` half integral.  The lines `a × ℝ` are then the fibres of
a Seifert fibration with multiplicity two over the fixed points and one elsewhere.

## Main results

* `Manifold3.IsAxisCovering.exists_seifertFibration`: the fibration.
* `Manifold3.IsAxisCovering.hasInvariants_neg`: if the motions commute with conjugation of the base,
  the fibration has the same invariants for both orientations.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Metric Real
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Manifold3

/-- Both coordinates are integers. -/
def IsGrid (z : ℂ) : Prop := (∃ m : ℤ, z.re = m) ∧ ∃ n : ℤ, z.im = n

namespace IsGrid

variable {z w : ℂ}

theorem add (h : IsGrid z) (h' : IsGrid w) : IsGrid (z + w) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := h'
  exact ⟨⟨a + a', by simp [ha, ha']⟩, ⟨b + b', by simp [hb, hb']⟩⟩

theorem neg (h : IsGrid z) : IsGrid (-z) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  exact ⟨⟨-a, by simp [ha]⟩, ⟨-b, by simp [hb]⟩⟩

theorem conjugate (h : IsGrid z) : IsGrid (conj z) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  exact ⟨⟨a, by simpa using ha⟩, ⟨-b, by simp [hb]⟩⟩

theorem eq_zero (h : IsGrid z) (hz : ‖z‖ < 1) : z = 0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have h0 : ∀ n : ℤ, |(n : ℝ)| < 1 → (n : ℝ) = 0 := fun n hn => by
    have : |n| < 1 := by exact_mod_cast hn
    simpa using Int.abs_lt_one_iff.1 this
  refine Complex.ext ?_ ?_
  · rw [Complex.zero_re, ha]
    exact h0 a (ha ▸ (Complex.abs_re_le_norm z).trans_lt hz)
  · rw [Complex.zero_im, hb]
    exact h0 b (hb ▸ (Complex.abs_im_le_norm z).trans_lt hz)

theorem isClosed : IsClosed {z : ℂ | IsGrid z} := by
  have h := Int.isClosedEmbedding_coe_real.isClosed_range
  convert (h.preimage Complex.continuous_re).inter (h.preimage Complex.continuous_im) using 1
  ext z
  simp [IsGrid, eq_comm]

end IsGrid

/-- A periodic map of `ℂ × ℝ` on the open solid torus. -/
def circleDescend {M : Type*} (F : ℂ × ℝ → M) (T : ℝ) (x : ℂ × Circle) : M :=
  F (x.1, T / (2 * π) * (x.2 : ℂ).arg)

theorem circleDescend_exp {M : Type*} {F : ℂ × ℝ → M} {T : ℝ} (hT : T ≠ 0)
    (hF : ∀ z s, ∀ n : ℤ, F (z, s + n * T) = F (z, s)) (z : ℂ) (s : ℝ) :
    circleDescend F T (z, Circle.exp (2 * π / T * s)) = F (z, s) := by
  set w := Circle.exp (2 * π / T * s) with hw
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((Circle.exp_arg w).trans hw)
  show F (z, T / (2 * π) * (w : ℂ).arg) = _
  rw [hn, show T / (2 * π) * (2 * π / T * s + n * (2 * π)) = s + n * T by field_simp, hF]

theorem isLocalHomeomorph_circleDescend {M : Type*} [TopologicalSpace M] {F : ℂ × ℝ → M} {T : ℝ}
    (hT : T ≠ 0) (hloc : IsLocalHomeomorph F)
    (hF : ∀ z s, ∀ n : ℤ, F (z, s + n * T) = F (z, s)) :
    IsLocalHomeomorph (circleDescend F T) := by
  let E : ℂ × ℝ → ℂ × Circle := Prod.map id fun s => Circle.exp (2 * π / T * s)
  have hk : (2 * π / T) ≠ 0 := by positivity
  have hE : IsLocalHomeomorph E := by
    have h1 : IsLocalHomeomorph fun s : ℝ => Circle.exp (2 * π / T * s) :=
      isLocalHomeomorph_circleExp.comp (Homeomorph.mulLeft₀ _ hk).isLocalHomeomorph
    intro x
    obtain ⟨e, hxe, he⟩ := h1 x.2
    exact ⟨(OpenPartialHomeomorph.refl ℂ).prod e, ⟨mem_univ _, hxe⟩, funext fun y => by
      simp [E, he, Prod.map]⟩
  have hcomp : circleDescend F T ∘ E = F := funext fun x => circleDescend_exp hT hF x.1 x.2
  refine IsLocalHomeomorph.mk _ fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, E x = y := by
    obtain ⟨u, hu⟩ := Circle.exp_surjective y.2
    exact ⟨(y.1, u / (2 * π / T)), Prod.ext rfl (by simp [E, mul_div_cancel₀ _ hk, hu])⟩
  obtain ⟨e, hxe, he⟩ := hE x
  obtain ⟨f, hxf, hf⟩ := hloc x
  refine ⟨e.symm.trans f, ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by rw [OpenPartialHomeomorph.symm_source, he]; exact e.map_source hxe,
      by rw [mem_preimage, he, e.left_inv hxe]; exact hxf⟩
  · rw [OpenPartialHomeomorph.trans_source] at hz
    rw [OpenPartialHomeomorph.trans_apply]
    conv_lhs => rw [← e.right_inv hz.1, ← he]
    rw [← hf]
    exact congrFun hcomp _

/-- The map `P` is the covering by the motions `(a, t) ↦ (σ a + c, ε t + d)`. -/
structure IsAxisCovering {M ι : Type*} [TopologicalSpace M] (P : ℂ × ℝ → M)
    (σ : ι → ℂ ≃ₗᵢ[ℝ] ℂ) (c : ι → ℂ) (ε d : ι → ℝ) : Prop where
  /-- A local homeomorphism. -/
  isLocalHomeomorph : IsLocalHomeomorph P
  /-- Onto the manifold. -/
  surjective : Function.Surjective P
  /-- The point inverses. -/
  eq_iff : ∀ a t a' t', P (a, t) = P (a', t') ↔
    ∃ i, IsGrid (a' - σ i a - c i) ∧ ∃ n : ℤ, t' = ε i * t + d i + n
  /-- The motions with a fixed point in the base. -/
  fixed : ∀ i a, IsGrid (a - σ i a - c i) →
    ((∀ z, σ i z = z) ∧ ε i = 1 ∧ ∃ n : ℤ, d i = n) ∨
      ((∀ z, σ i z = -z) ∧ ε i = 1 ∧ ∃ n : ℤ, d i = n + 1 / 2)

namespace IsAxisCovering

variable {M ι : Type*} [TopologicalSpace M] {P : ℂ × ℝ → M} {σ : ι → ℂ ≃ₗᵢ[ℝ] ℂ} {c : ι → ℂ}
  {ε d : ι → ℝ} (h : IsAxisCovering P σ c ε d)
include h

theorem periodic (a m : ℂ) (t : ℝ) (hm : IsGrid m) (n : ℤ) : P (a + m, t + n) = P (a, t) := by
  obtain ⟨i, hi, k, hk⟩ := (h.eq_iff a t a t).1 rfl
  refine ((h.eq_iff a t (a + m) (t + n)).2 ⟨i, ?_, n + k, ?_⟩).symm
  · rw [show a + m - σ i a - c i = a - σ i a - c i + m by ring]
    exact hi.add hm
  · rcases h.fixed i a hi with ⟨-, he, e, hd⟩ | ⟨-, he, e, hd⟩ <;> rw [he, one_mul] at hk ⊢
    · push_cast
      linarith
    · have h2 : (2 * (e + k) + 1 : ℤ) = 0 := by
        exact_mod_cast (show (2 * ((e : ℝ) + k) + 1 : ℝ) = 0 by linarith)
      omega

theorem periodic_snd (z : ℂ) (s : ℝ) (n : ℤ) : P (z, s + n * 1) = P (z, s) := by
  simpa using h.periodic z 0 s ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ n

omit h in
/-- The points of the base over the fibre through a point. -/
def shadow (P : ℂ × ℝ → M) (x : M) : Set ℂ := {a | ∃ t, P (a, t) = x}

theorem shadow_apply (a : ℂ) (t : ℝ) :
    shadow P (P (a, t)) = {a' | ∃ i, IsGrid (a' - σ i a - c i)} := by
  ext a'
  constructor
  · rintro ⟨t', ht'⟩
    obtain ⟨i, hi, -⟩ := (h.eq_iff _ _ _ _).1 ht'.symm
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨ε i * t + d i, ((h.eq_iff _ _ _ _).2 ⟨i, hi, 0, by simp⟩).symm⟩

theorem shadow_eq_iff {a a' : ℂ} {t t' : ℝ} :
    shadow P (P (a, t)) = shadow P (P (a', t')) ↔ ∃ i, IsGrid (a' - σ i a - c i) := by
  constructor
  · intro he
    have hmem : a' ∈ shadow P (P (a, t)) := he ▸ ⟨t', rfl⟩
    rwa [h.shadow_apply] at hmem
  · intro hi
    obtain ⟨t'', ht''⟩ : a' ∈ shadow P (P (a, t)) := by rwa [h.shadow_apply]
    rw [← ht'', h.shadow_apply, h.shadow_apply]

omit [TopologicalSpace M] h in
/-- Near a point of the base only the motions that fix it relate points. -/
theorem exists_radius [Finite ι] (a₀ : ℂ) : ∃ r > 0, ∀ v ∈ ball a₀ r, ∀ v' ∈ ball a₀ r, ∀ i,
    IsGrid (v' - σ i v - c i) → IsGrid (a₀ - σ i a₀ - c i) ∧ v' - a₀ = σ i (v - a₀) := by
  have hev : ∀ i, ∀ᶠ u in 𝓝 (0 : ℂ),
      IsGrid (a₀ - σ i a₀ - c i + u) → IsGrid (a₀ - σ i a₀ - c i) ∧ u = 0 := by
    intro i
    by_cases hw : IsGrid (a₀ - σ i a₀ - c i)
    · filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with u hu hgu
      refine ⟨hw, IsGrid.eq_zero ?_ (mem_ball_zero_iff.1 hu)⟩
      have := hgu.add hw.neg
      rwa [add_neg_cancel_comm] at this
    · have hopen : IsOpen {z : ℂ | ¬IsGrid z} := IsGrid.isClosed.isOpen_compl
      have hc : Continuous fun u : ℂ => a₀ - σ i a₀ - c i + u := by fun_prop
      filter_upwards [(hopen.preimage hc).mem_nhds (show ¬IsGrid (_ + 0) by rwa [add_zero])]
        with u hu hgu
      exact absurd hgu hu
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
  refine ⟨r / 2, half_pos hr, fun v hv v' hv' i hi => ?_⟩
  rw [mem_ball, dist_eq_norm] at hv hv'
  have hu : dist (v' - a₀ - σ i (v - a₀)) 0 < r := by
    rw [dist_zero_right]
    calc ‖v' - a₀ - σ i (v - a₀)‖ ≤ ‖v' - a₀‖ + ‖σ i (v - a₀)‖ := norm_sub_le _ _
      _ < r := by rw [(σ i).norm_map]; linarith
  obtain ⟨h1, h2⟩ := hrs hu i (by
    rw [map_sub, show a₀ - σ i a₀ - c i + (v' - a₀ - (σ i v - σ i a₀)) = v' - σ i v - c i by ring]
    exact hi)
  exact ⟨h1, sub_eq_zero.1 h2⟩

/-- A regular tube around a point of the base without half screws. -/
theorem exists_regularTube [Finite ι] {a₀ : ℂ}
    (hfree : ∀ i, IsGrid (a₀ - σ i a₀ - c i) → ¬∀ z, σ i z = -z) :
    ∃ φ j, IsTubeOver (shadow P) 0 1 φ j ∧ j 0 = shadow P (P (a₀, 0)) := by
  obtain ⟨r, hr, hloc⟩ := exists_radius (σ := σ) (c := c) a₀
  have hD := isOpenEmbedding_discMap a₀ hr
  let F : ℂ × ℝ → M := fun x => P (discMap a₀ r x.1, x.2)
  have hFloc : IsLocalHomeomorph F :=
    h.isLocalHomeomorph.comp (hD.prodMap IsOpenEmbedding.id).isLocalHomeomorph
  have hFper : ∀ z s, ∀ n : ℤ, F (z, s + n * 1) = F (z, s) := fun z s n => h.periodic_snd _ s n
  have hrel : ∀ z z' i, IsGrid (discMap a₀ r z' - σ i (discMap a₀ r z) - c i) →
      z' = z ∧ ε i = 1 ∧ ∃ n : ℤ, d i = n := fun z z' i hi => by
    obtain ⟨hfix, he⟩ := hloc _ (discMap_mem_ball a₀ hr z) _ (discMap_mem_ball a₀ hr z') i hi
    rcases h.fixed i a₀ hfix with ⟨hσ, hε⟩ | ⟨hσ, -⟩
    · rw [hσ] at he
      exact ⟨hD.injective (sub_left_inj.1 he), hε⟩
    · exact absurd hσ (hfree i hfix)
  refine ⟨circleDescend F 1, fun z => shadow P (P (discMap a₀ r z, 0)),
    ⟨IsLocalHomeomorph.isOpenEmbedding_of_injective
      (isLocalHomeomorph_circleDescend one_ne_zero hFloc hFper) ?_,
      isCoprime_zero_left.mpr (by simp), one_ne_zero, fun z z' hz => ?_, fun x => ?_,
      fun x z hx => ?_⟩, by simp [discMap_zero]⟩
  · rintro ⟨z, w⟩ ⟨z', w'⟩ he
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    obtain ⟨s', rfl⟩ := Circle.exp_surjective w'
    rw [show s = 2 * π / 1 * (s / (2 * π)) by field_simp,
      show s' = 2 * π / 1 * (s' / (2 * π)) by field_simp,
      circleDescend_exp one_ne_zero hFper, circleDescend_exp one_ne_zero hFper] at he
    obtain ⟨i, hi, n, hn⟩ := (h.eq_iff _ _ _ _).1 he
    obtain ⟨rfl, hε, k, hk⟩ := hrel _ _ i hi
    rw [hε, hk, one_mul] at hn
    refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-(k + n), ?_⟩)
    field_simp at hn
    push_cast
    linarith
  · obtain ⟨i, hi⟩ := h.shadow_eq_iff.1 hz
    exact (hrel _ _ i hi).1.symm
  · show shadow P (P (_, _)) = _
    simp only [tubeProj, h.shadow_apply, pow_one, neg_zero, zpow_zero, Circle.coe_one, mul_one]
  · obtain ⟨t, ht⟩ : discMap a₀ r z ∈ shadow P x := hx ▸ ⟨0, rfl⟩
    refine ⟨(z, Circle.exp (2 * π / 1 * t)), ?_⟩
    rw [circleDescend_exp one_ne_zero hFper]
    exact ht

/-- A tube of multiplicity two around a fixed point of a half screw. -/
theorem exists_exceptionalTube [Finite ι] {a₀ : ℂ} {i₁ : ι}
    (hfix : IsGrid (a₀ - σ i₁ a₀ - c i₁)) (hneg : ∀ z, σ i₁ z = -z) :
    ∃ φ j, IsTubeOver (shadow P) 1 2 φ j ∧ j 0 = shadow P (P (a₀, 0)) := by
  obtain ⟨hε₁, k₁, hk₁⟩ : ε i₁ = 1 ∧ ∃ n : ℤ, d i₁ = n + 1 / 2 := by
    rcases h.fixed i₁ a₀ hfix with ⟨hid, -⟩ | ⟨-, hε, hd⟩
    · have := (hneg 1).symm.trans (hid 1)
      norm_num at this
    · exact ⟨hε, hd⟩
  obtain ⟨r, hr, hloc⟩ := exists_radius (σ := σ) (c := c) a₀
  set D : ℂ → ℂ := discMap 0 r with hDdef
  have hD := isOpenEmbedding_discMap 0 hr
  have hDneg : ∀ X, D (-X) = -D X := fun X => by simp [D, discMap]
  have hmem : ∀ X, a₀ + D X ∈ ball a₀ r := fun X => by
    have hXr := discMap_mem_ball 0 hr X
    rw [mem_ball, dist_zero_right] at hXr
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hXr
  have hflip : ∀ X s, ∀ n : ℤ, P (a₀ + D (-X), s + 1 / 2 + n) = P (a₀ + D X, s) := fun X s n => by
    refine ((h.eq_iff _ _ _ _).2 ⟨i₁, ?_, n - k₁, ?_⟩).symm
    · rw [map_add, hneg (D X), hDneg,
        show a₀ + -D X - (σ i₁ a₀ + -D X) - c i₁ = a₀ - σ i₁ a₀ - c i₁ by ring]
      exact hfix
    · rw [hε₁, hk₁]
      push_cast
      ring
  have hrel : ∀ X X' i, IsGrid (a₀ + D X' - σ i (a₀ + D X) - c i) →
      (X' = X ∧ ε i = 1 ∧ ∃ n : ℤ, d i = n) ∨
        (X' = -X ∧ ε i = 1 ∧ ∃ n : ℤ, d i = n + 1 / 2) := fun X X' i hi => by
    obtain ⟨hfix', he⟩ := hloc _ (hmem X) _ (hmem X') i hi
    rw [add_sub_cancel_left, add_sub_cancel_left] at he
    rcases h.fixed i a₀ hfix' with ⟨hσ, hε⟩ | ⟨hσ, hε⟩
    · rw [hσ] at he
      exact Or.inl ⟨hD.injective he, hε⟩
    · rw [hσ, ← hDneg] at he
      exact Or.inr ⟨hD.injective he, hε⟩
  let twist : ℂ × ℝ → ℂ := fun x => ((Circle.exp (-(2 * π * x.2)) : Circle) : ℂ) * x.1
  let F : ℂ × ℝ → M := fun x => P (a₀ + D (twist x), x.2)
  let G : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun x => (twist x, x.2)
      invFun := fun x => (((Circle.exp (2 * π * x.2) : Circle) : ℂ) * x.1, x.2)
      left_inv := fun x => Prod.ext (by simp [twist]) rfl
      right_inv := fun x => Prod.ext (by simp [twist]) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hFloc : IsLocalHomeomorph F :=
    h.isLocalHomeomorph.comp ((((Homeomorph.addLeft a₀).isOpenEmbedding.comp hD).prodMap
      IsOpenEmbedding.id).comp G.isOpenEmbedding).isLocalHomeomorph
  have htwist : ∀ z s, twist (z, s + 1 / 2) = -twist (z, s) := fun z s => by
    simp only [twist]
    rw [show -(2 * π * (s + 1 / 2)) = -(2 * π * s) + -π by ring, Circle.exp_add, Circle.coe_mul,
      show ((Circle.exp (-π) : Circle) : ℂ) = -1 by simp [Circle.coe_exp]]
    ring
  have hstep : ∀ z s, F (z, s + 1 / 2) = F (z, s) := fun z s => by
    show P (a₀ + D (twist (z, s + 1 / 2)), s + 1 / 2) = _
    rw [htwist, ← add_zero (s + 1 / 2)]
    exact (congrArg (fun e : ℝ => P (a₀ + D (-twist (z, s)), s + 1 / 2 + e)) Int.cast_zero.symm).trans
      (hflip (twist (z, s)) s 0)
  have hFper : ∀ z s, ∀ n : ℤ, F (z, s + n * (1 / 2)) = F (z, s) := fun z s n =>
    (Function.Periodic.int_mul (f := fun u => F (z, u)) (c := 1 / 2) (hstep z) n) s
  have hsq : ∀ X X' : ℂ, X' ^ 2 = X ^ 2 → shadow P (P (a₀ + D X', 0)) = shadow P (P (a₀ + D X, 0)) :=
    fun X X' hXX => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hXX with rfl | rfl
      · rfl
      · refine h.shadow_eq_iff.2 ⟨i₁, ?_⟩
        rw [map_add, hneg (D (-X)), hDneg, neg_neg,
          show a₀ + D X - (σ i₁ a₀ + D X) - c i₁ = a₀ - σ i₁ a₀ - c i₁ by ring]
        exact hfix
  let root : ℂ → ℂ := fun v => v ^ (((2 : ℕ) : ℂ)⁻¹)
  have hroot : ∀ v, root v ^ 2 = v := fun v => Complex.cpow_nat_inv_pow v two_ne_zero
  have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  refine ⟨circleDescend F (1 / 2), fun v => shadow P (P (a₀ + D (root v), 0)),
    ⟨IsLocalHomeomorph.isOpenEmbedding_of_injective
      (isLocalHomeomorph_circleDescend h12 hFloc hFper) ?_,
      isCoprime_one_left, two_ne_zero, fun v v' hv => ?_, fun x => ?_,
      fun x v hx => ?_⟩, ?_⟩
  · rintro ⟨z, w⟩ ⟨z', w'⟩ he
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp (2 * π / (1 / 2) * s) = w := by
      obtain ⟨u, hu⟩ := Circle.exp_surjective w
      exact ⟨u / (4 * π), by rw [← hu]; congr 1; field_simp; ring⟩
    obtain ⟨s', rfl⟩ : ∃ s, Circle.exp (2 * π / (1 / 2) * s) = w' := by
      obtain ⟨u, hu⟩ := Circle.exp_surjective w'
      exact ⟨u / (4 * π), by rw [← hu]; congr 1; field_simp; ring⟩
    rw [circleDescend_exp h12 hFper, circleDescend_exp h12 hFper] at he
    obtain ⟨i, hi, n, hn⟩ := (h.eq_iff _ _ _ _).1 he
    dsimp only at hn
    rcases hrel _ _ i hi with ⟨hX, hε, k, hk⟩ | ⟨hX, hε, k, hk⟩
    · rw [hε, hk, one_mul] at hn
      have hw : Circle.exp (2 * π / (1 / 2) * s') = Circle.exp (2 * π / (1 / 2) * s) :=
        Circle.exp_eq_exp.2 ⟨2 * (k + n), by rw [hn]; push_cast; ring⟩
      have he' : Circle.exp (-(2 * π * s')) = Circle.exp (-(2 * π * s)) :=
        Circle.exp_eq_exp.2 ⟨-(k + n), by rw [hn]; push_cast; ring⟩
      simp only [twist, he'] at hX
      exact Prod.ext (mul_left_cancel₀ (Circle.coe_ne_zero _) hX.symm) hw.symm
    · rw [hε, hk, one_mul] at hn
      have hw : Circle.exp (2 * π / (1 / 2) * s') = Circle.exp (2 * π / (1 / 2) * s) :=
        Circle.exp_eq_exp.2 ⟨2 * (k + n) + 1, by rw [hn]; push_cast; ring⟩
      have he' : Circle.exp (-(2 * π * s')) = Circle.exp (-(2 * π * (s + 1 / 2))) :=
        Circle.exp_eq_exp.2 ⟨-(k + n), by rw [hn]; push_cast; ring⟩
      rw [← htwist] at hX
      simp only [twist, he'] at hX
      exact Prod.ext (mul_left_cancel₀ (Circle.coe_ne_zero _) hX.symm) hw.symm
  · obtain ⟨i, hi⟩ := h.shadow_eq_iff.1 hv
    rw [← hroot v, ← hroot v']
    rcases hrel _ _ i hi with ⟨hX, -⟩ | ⟨hX, -⟩
    · rw [hX]
    · rw [hX, neg_sq]
  · obtain ⟨z, w⟩ := x
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp (2 * π / (1 / 2) * s) = w := by
      obtain ⟨u, hu⟩ := Circle.exp_surjective w
      exact ⟨u / (4 * π), by rw [← hu]; congr 1; field_simp; ring⟩
    rw [circleDescend_exp h12 hFper]
    refine (show shadow P (P (a₀ + D (twist (z, s)), s)) =
      shadow P (P (a₀ + D (twist (z, s)), 0)) by rw [h.shadow_apply, h.shadow_apply]).trans
      (hsq _ _ ?_)
    rw [hroot]
    simp only [twist, tubeProj, zpow_neg_one, ← Circle.exp_neg]
    rw [mul_pow, ← Circle.coe_pow, sq (Circle.exp (-(2 * π * s))), ← Circle.exp_add, mul_comm]
    congr 3
    ring
  · obtain ⟨t, ht⟩ : a₀ + D (root v) ∈ shadow P x := hx ▸ ⟨0, rfl⟩
    refine ⟨(((Circle.exp (2 * π * t) : Circle) : ℂ) * root v,
      Circle.exp (2 * π / (1 / 2) * t)), ?_⟩
    rw [circleDescend_exp h12 hFper]
    show P (a₀ + D (twist _), t) = x
    simpa [twist, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add] using ht
  · simp [root, D, discMap_zero]

/-- **The fibration by axis lines.** -/
theorem exists_seifertFibration [Finite ι] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ S : SeifertFibration M,
      (∀ a t a' t', S.fibres (P (a, t)) (P (a', t')) ↔ ∃ i, IsGrid (a' - σ i a - c i)) ∧
      (∀ a t, S.fibreMk (P (a, t)) ∉ S.regularPart ↔
        ∃ i, IsGrid (a - σ i a - c i) ∧ ∀ z, σ i z = -z) ∧
      ∀ b ∉ S.regularPart, ∃ (p : ℤ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
        S.IsTubeChart p 2 φ j ∧ j 0 = b := by
  have hzero : ∀ a t, shadow P (P (a, t)) = shadow P (P (a, 0)) := fun a t => by
    rw [h.shadow_apply, h.shadow_apply]
  have hloc : ∀ x : M, ∃ (k : ℤ) (n : ℕ) (φ : ℂ × Circle → M) (j : ℂ → Set ℂ),
      IsTubeOver (shadow P) k n φ j ∧ shadow P x = j 0 := by
    intro x
    obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
    by_cases hs : ∃ i, IsGrid (a - σ i a - c i) ∧ ∀ z, σ i z = -z
    · obtain ⟨i, hi, hneg⟩ := hs
      obtain ⟨φ, j, hφ, hj⟩ := h.exists_exceptionalTube hi hneg
      exact ⟨_, _, φ, j, hφ, (hzero a t).trans hj.symm⟩
    · push Not at hs
      obtain ⟨φ, j, hφ, hj⟩ := h.exists_regularTube fun i hi hneg => by
        obtain ⟨z, hz⟩ := hs i hi
        exact hz (hneg z)
      exact ⟨_, _, φ, j, hφ, (hzero a t).trans hj.symm⟩
  let S := SeifertFibration.ofLocalModels
    (SeifertBlocks.isOrientableManifold_of_orientation o) (Setoid.ker (shadow P)) fun x => by
      obtain ⟨k, n, φ, j, hφ, hx⟩ := hloc x
      exact hφ.exists_nhds hx
  have hS : S.fibres = Setoid.ker (shadow P) := rfl
  have hchart : ∀ {k : ℤ} {n : ℕ} {φ : ℂ × Circle → M} {j : ℂ → Set ℂ},
      IsTubeOver (shadow P) k n φ j → ∀ a t, shadow P (P (a, t)) = j 0 →
      ∃ j', S.IsTubeChart k n φ j' ∧ j' 0 = S.fibreMk (P (a, t)) := by
    intro k n φ j hφ a t hx
    obtain ⟨j', hj', hj'φ, -⟩ := (hφ.isTube hS).exists_chart
    refine ⟨j', ⟨hφ.isTube hS, hj', hj'φ⟩, ?_⟩
    have h0 : tubeProj k n ((0, 1) : ℂ × Circle) = 0 := (tubeProj_eq_zero_iff hφ.ne_zero).2 rfl
    rw [← h0, hj'φ, S.fibreMk_eq_iff]
    show shadow P (φ (0, 1)) = shadow P (P (a, t))
    rw [hx, hφ.apply_eq, h0]
  have hexc : ∀ a t, (∃ i, IsGrid (a - σ i a - c i) ∧ ∀ z, σ i z = -z) →
      ∃ (p : ℤ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
        S.IsTubeChart p 2 φ j ∧ j 0 = S.fibreMk (P (a, t)) := by
    rintro a t ⟨i, hi, hneg⟩
    obtain ⟨φ, j, hφ, hj⟩ := h.exists_exceptionalTube hi hneg
    obtain ⟨j', hj'⟩ := hchart hφ a t ((hzero a t).trans hj.symm)
    exact ⟨1, φ, j', hj'⟩
  refine ⟨S, fun a t a' t' => h.shadow_eq_iff, fun a t => ⟨fun hreg => ?_, fun hs hreg => ?_⟩,
    fun b hb => ?_⟩
  · by_contra hs
    push Not at hs
    obtain ⟨φ, j, hφ, hj⟩ := h.exists_regularTube fun i hi hneg => by
      obtain ⟨z, hz⟩ := hs i hi
      exact hz (hneg z)
    obtain ⟨j', hj', hj'0⟩ := hchart hφ a t ((hzero a t).trans hj.symm)
    refine hreg ?_
    rw [← hj'0, show (0 : ℂ) = tubeProj 0 1 ((0, 1) : ℂ × Circle) by simp [tubeProj],
      hj'.fibreMk_eq]
    exact hj'.isTube.mem_regularPart _
  · obtain ⟨p, φ, j, hj, hj0⟩ := hexc a t hs
    obtain ⟨ψ, k, hk, hk0, -⟩ := S.exists_isRegularDisc hreg (univ_mem (f := 𝓝 _))
    have := hj.multiplicity_eq ⟨hk.isTube, hk.isOpenEmbedding,
      fun x => by simp [tubeProj, hk.fibreMk_eq]⟩ (hj0.trans hk0.symm)
    omega
  · obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
    refine hexc a t ?_
    by_contra hs
    push Not at hs
    obtain ⟨φ, j, hφ, hj⟩ := h.exists_regularTube fun i hi hneg => by
      obtain ⟨z, hz⟩ := hs i hi
      exact hz (hneg z)
    obtain ⟨j', hj', hj'0⟩ := hchart hφ a t ((hzero a t).trans hj.symm)
    refine hb ?_
    rw [← hj'0, show (0 : ℂ) = tubeProj 0 1 ((0, 1) : ℂ × Circle) by simp [tubeProj],
      hj'.fibreMk_eq]
    exact hj'.isTube.mem_regularPart _

/-- **Reflection of the base.** If the motions commute with conjugation, the invariants are the
same for both orientations. -/
theorem hasInvariants_neg [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
    (hS : ∀ a t a' t', S.fibres (P (a, t)) (P (a', t')) ↔ ∃ i, IsGrid (a' - σ i a - c i))
    (hσ : ∀ i z, σ i (conj z) = conj (σ i z)) (hc : ∀ i, IsGrid (conj (c i) - c i))
    {I : SeifertSymbol} (hI : S.HasInvariants o I) : S.HasInvariants (-o) I := by
  have hgrid : ∀ a a' i, IsGrid (a' - σ i a - c i) → IsGrid (conj a' - σ i (conj a) - c i) := by
    intro a a' i hi
    rw [hσ, show conj a' - conj (σ i a) - c i = conj (a' - σ i a - c i) + (conj (c i) - c i) by
      simp only [map_sub]; ring]
    exact hi.conjugate.add (hc i)
  choose g hg using h.surjective
  let f : M → M := fun x => P (conj (g x).1, (g x).2)
  have hf : ∀ a t, f (P (a, t)) = P (conj a, t) := fun a t => by
    obtain ⟨i, hi, hn⟩ := (h.eq_iff a t _ _).1 (hg (P (a, t))).symm
    exact ((h.eq_iff _ _ _ _).2 ⟨i, hgrid _ _ i hi, hn⟩).symm
  have hq : IsQuotientMap P := h.isLocalHomeomorph.isOpenMap.isQuotientMap
    h.isLocalHomeomorph.continuous h.surjective
  have hfc : Continuous f := hq.continuous_iff.2 <| by
    refine Continuous.congr ?_ fun x => (hf x.1 x.2).symm
    exact h.isLocalHomeomorph.continuous.comp (by fun_prop)
  have hinv : Function.Involutive f := fun x => by
    obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
    show f (f (P (a, t))) = P (a, t)
    rw [hf a t, hf (conj a) t, Complex.conj_conj]
  let e : M ≃ₜ M :=
    { toEquiv := hinv.toPerm
      continuous_toFun := hfc
      continuous_invFun := hfc }
  have hfib : ∀ x y, S.fibres x y ↔ S.fibres (e x) (e y) := by
    have hhalf : ∀ x y, S.fibres x y → S.fibres (e x) (e y) := fun x y hxy => by
      obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
      obtain ⟨⟨a', t'⟩, rfl⟩ := h.surjective y
      obtain ⟨i, hi⟩ := (hS a t a' t').1 hxy
      show S.fibres (f _) (f _)
      rw [hf, hf]
      exact (hS _ _ _ _).2 ⟨i, hgrid _ _ i hi⟩
    exact fun x y => ⟨hhalf x y, fun hxy => by
      have := hhalf _ _ hxy
      rwa [show e (e x) = x from hinv x, show e (e y) = y from hinv y] at this⟩
  refine hI.of_homeomorph e hfib ?_
  let Φ : ℂ × Circle → M := circleDescend P 1
  have hΦ : IsLocalHomeomorph Φ :=
    isLocalHomeomorph_circleDescend one_ne_zero h.isLocalHomeomorph h.periodic_snd
  have hΦs : Function.Surjective Φ := fun x => by
    obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
    exact ⟨(a, Circle.exp (2 * π / 1 * t)), circleDescend_exp one_ne_zero h.periodic_snd a t⟩
  have hΦc : ∀ b, e (Φ b) = Φ (conjTorus b) := fun b => hf _ _
  have hinj : ∀ b, ∃ W : Set (ℂ × Circle), IsOpen W ∧ b ∈ W ∧ InjOn Φ W := fun b => by
    obtain ⟨u, hu, he⟩ := hΦ b
    exact ⟨u.source, u.open_source, hu, fun x hx y hy hxy => u.injOn hx hy (by rwa [he] at hxy)⟩
  have hconst : ∀ o' : Manifold.Orientation (𝓡 3) M,
      IsOpen {b | IsPositiveAt o' Φ b} := fun o' => isOpen_iff_mem_nhds.2 fun b hb => by
    obtain ⟨W, hW, hbW, hi⟩ := hinj b
    exact eventually_isPositiveAt hW hΦ.continuous.continuousOn hi hbW hb
  have hdich : ∀ (o' : Manifold.Orientation (𝓡 3) M) b,
      IsPositiveAt (-o') Φ b ↔ ¬IsPositiveAt o' Φ b := fun o' b => by
    obtain ⟨W, hW, hbW, hi⟩ := hinj b
    exact isPositiveAt_neg_iff_not hW hΦ.continuous.continuousOn hi hbW
  have hclopen : IsClopen {b | IsPositiveAt o Φ b} := ⟨⟨by
    convert hconst (-o) using 1
    ext b
    simp [hdich]⟩, hconst o⟩
  -- a parametrisation that is positive everywhere and is carried to its conjugate
  obtain ⟨Z, hZ, hZc, hψ⟩ : ∃ Z : ℂ × Circle ≃ₜ ℂ × Circle,
      Function.Surjective (Φ ∘ Z) ∧ (∀ b, Z (conjTorus b) = conjTorus (Z b)) ∧
        ∀ b, IsPositiveAt o (Φ ∘ Z) b := by
    rcases isClopen_iff.1 hclopen with h0 | h1
    · let C : ℂ × Circle ≃ₜ ℂ × Circle :=
        Complex.conjCLE.toHomeomorph.prodCongr (Homeomorph.refl Circle)
      refine ⟨C, hΦs.comp C.surjective, fun b => rfl, fun b => ?_⟩
      have hneg : IsPositiveAt (-o) Φ (C b) := (hdich o _).2 fun hp => by
        have : C b ∈ {b | IsPositiveAt o Φ b} := hp
        rw [h0] at this
        exact this
      have := isPositiveAt_neg_iff_conj.1 hneg
      rwa [show conjTorus (C b) = b from Prod.ext (Complex.conj_conj _) rfl] at this
    · exact ⟨Homeomorph.refl _, hΦs, fun b => rfl, fun b => by
        show b ∈ {b | IsPositiveAt o Φ b}
        rw [h1]
        exact mem_univ b⟩
  refine homeomorphPreserves_of_isPositiveAt fun x => ?_
  obtain ⟨b, rfl⟩ := hZ x
  obtain ⟨W, hW, hbW, hi⟩ := hinj (Z b)
  refine ⟨Φ ∘ Z, Z ⁻¹' W, b, hW.preimage Z.continuous, hbW,
    (hΦ.continuous.comp Z.continuous).continuousOn,
    fun y hy y' hy' hyy => Z.injective (hi hy hy' hyy), rfl, hψ b, ?_⟩
  have he : e ∘ (Φ ∘ Z) = (Φ ∘ Z) ∘ conjTorus := funext fun y => by
    simp only [Function.comp_apply, hΦc, hZc]
  rw [he, isPositiveAt_neg_iff_conj,
    show ((Φ ∘ Z) ∘ conjTorus) ∘ conjTorus = Φ ∘ Z from funext fun y => by simp [conjTorus]]
  exact hψ _

end IsAxisCovering

end Manifold3
