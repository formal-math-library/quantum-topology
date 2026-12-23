/-
An ambient isotopy carries colourings along.
-/
import Canon.Lemmas.SurfaceKnot.CleanDisc
import Canon.Lemmas.SurfaceKnot.Transfer
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Colourings along an ambient isotopy

The meridian rule is kept along a continuous path of clean discs, so it is carried by an ambient
isotopy: the colourings of any two members of a family correspond bijectively.

## Main definitions

* `SurfaceKnot.Family.RuleAt`: the meridian rule at one disc.
* `SurfaceKnot.Family.Ambient.colouringEquiv`: colourings of two times correspond.

## Main results

* `SurfaceKnot.Family.Ambient.ruleAt_of_path`: the rule is kept along a path of clean discs.
-/

noncomputable section

open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

/-- The two halves of a leg that is a concatenation stay off the surface. -/
theorem IsLeg.trans_parts {S : Set E4} {R : ℝ} {p c q : E4} {α : Path p c} {β : Path c q}
    (h : IsLeg S R (α.trans β).toContinuousMap) :
    p ∈ S ∧ R < lastCoord q ∧ (∀ s, s ≠ 0 → α s ∉ S) ∧ ∀ s, β s ∉ S := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun s hs => ?_, fun s => ?_⟩
  · have h' := h.2.2 ⟨(s : ℝ) / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ fun h0 =>
      hs (Subtype.ext (by have := congrArg Subtype.val h0; simpa using this))
    change (α.trans β) _ ∉ S at h'
    rw [Path.trans_apply, dif_pos (by show (s : ℝ) / 2 ≤ 1 / 2; linarith [s.2.2])] at h'
    convert h' using 3
    apply Subtype.ext
    simp
    ring
  · rcases eq_or_ne s 0 with rfl | hs
    · have h' := h.2.2 ⟨1 / 2, by norm_num, by norm_num⟩ fun h0 => by
        simpa using congrArg Subtype.val h0
      change (α.trans β) _ ∉ S at h'
      rw [Path.trans_apply, dif_pos le_rfl] at h'
      convert h' using 1
      rw [show (⟨2 * (1 / 2 : ℝ), _⟩ : I) = 1 from Subtype.ext (by simp), α.target, β.source]
    · have h' := h.2.2 ⟨((s : ℝ) + 1) / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ fun h0 => by
        have := congrArg Subtype.val h0
        simp at this
        linarith [s.2.1]
      have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)
      change (α.trans β) _ ∉ S at h'
      rw [Path.trans_apply, dif_neg (by show ¬ ((s : ℝ) + 1) / 2 ≤ 1 / 2; linarith)] at h'
      convert h' using 3
      apply Subtype.ext
      simp
      ring

/-- A concatenation of a leg start and a path off the surface to a high point is a leg. -/
theorem IsLeg.of_parts {S : Set E4} {R : ℝ} {p c q : E4} {α : Path p c} {β : Path c q}
    (hp : p ∈ S) (hq : R < lastCoord q) (hα : ∀ s, s ≠ 0 → α s ∉ S) (hβ : ∀ s, β s ∉ S) :
    IsLeg S R (α.trans β).toContinuousMap := by
  refine ⟨by simpa using hp, by simpa using hq, fun s hs => ?_⟩
  show (α.trans β) s ∉ S
  rw [Path.trans_apply]
  split_ifs with h
  · refine hα _ fun h0 => hs (Subtype.ext ?_)
    have := congrArg Subtype.val h0
    simp at this ⊢
    exact this
  · exact hβ _

theorem circleLoop_apply (c u v : E4) (ε : ℝ) (s : I) : circleLoop c u v ε s =
    c + ε • (Real.cos (2 * Real.pi * s) • u + Real.sin (2 * Real.pi * s) • v) := rfl

/-- A continuous family of circles. -/
theorem continuous_circleLoop {c u v : I → E4} {ε : I → ℝ} (hc : Continuous c) (hu : Continuous u)
    (hv : Continuous v) (hε : Continuous ε) :
    Continuous fun z : I × I => c z.1 + ε z.1 •
      (Real.cos (2 * Real.pi * z.2) • u z.1 + Real.sin (2 * Real.pi * z.2) • v z.1) := by
  have h3 : Continuous fun z : I × I => Real.cos (2 * Real.pi * z.2) := by fun_prop
  have h4 : Continuous fun z : I × I => Real.sin (2 * Real.pi * z.2) := by fun_prop
  exact (hc.comp continuous_fst).add ((hε.comp continuous_fst).smul
    ((h3.smul (hu.comp continuous_fst)).add (h4.smul (hv.comp continuous_fst))))

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A)

/-- The meridian rule of a function of legs at one disc. -/
def RuleAt {t R : ℝ} {X : Type*} [Quandle X] (K : Leg (e.surface t) R → X) (a : M) (u : E4)
    (ε : ℝ) : Prop :=
  ∀ ⦃p q : E4⦄ (α : Path p (e.toFun t a + ε • u)) (β : Path (e.toFun t a + ε • u) q)
    (h₁ : IsLeg (e.surface t) R (α.trans β).toContinuousMap)
    (h₂ : IsLeg (e.surface t) R (α.trans ((e.meridian t a u ε).trans β)).toContinuousMap)
    (h₃ : IsLeg (e.surface t) R
      ((Path.segment (e.toFun t a) (e.toFun t a + ε • u)).trans β).toContinuousMap),
    K ⟨_, h₂⟩ = K ⟨_, h₃⟩ ◃ K ⟨_, h₁⟩

variable {e}

/-- A clean disc contains the meridian off the surface. -/
theorem IsClean.meridian_notMem {t : ℝ} {a : M} {u : E4} {ε : ℝ} (h : e.IsClean t a u ε) (s : I) :
    e.meridian t a u ε s ∉ e.surface t := by
  rw [meridian, circleLoop_apply]
  rw [smul_add, smul_smul, smul_smul]
  refine h.2 _ _ ?_ ?_
  · nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ)), mul_pos h.1 h.1]
  · nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * (s : ℝ))]

/-- The radius of a clean disc leaves the surface at once. -/
theorem IsClean.segment_notMem {t : ℝ} {a : M} {u : E4} {ε : ℝ} (h : e.IsClean t a u ε) {s : I}
    (hs : s ≠ 0) : Path.segment (e.toFun t a) (e.toFun t a + ε • u) s ∉ e.surface t := by
  have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)
  have := h.2 ((s : ℝ) * ε) 0 (by have := mul_pos hs' h.1; positivity) (by
    have : ((s : ℝ) * ε) ≤ ε := mul_le_of_le_one_left h.1.le s.2.2
    nlinarith [mul_pos hs' h.1, h.1])
  simpa [Path.segment, AffineMap.lineMap_apply_module', smul_smul, add_comm] using this

variable (e) in
/-- A continuous family of meridians. -/
theorem continuous_meridian_family {a : M} {τ : I → ℝ} {u : I → E4} {ε : I → ℝ}
    (hτ : Continuous τ) (hu : Continuous u) (hε : Continuous ε) :
    Continuous fun z : I × I => e.meridian (τ z.1) a (u z.1) (ε z.1) z.2 := by
  have h := continuous_circleLoop (c := fun r => e.toFun (τ r) a)
    (e.continuous_uncurry.comp (hτ.prodMk continuous_const)) hu
    ((e.continuous_meridianPartner a).comp (hτ.prodMk hu)) hε
  simp only [meridian, circleLoop_apply]
  exact h

namespace Ambient

variable (H : e.Ambient) {J : Set ℝ} {R : ℝ} (hJ : Convex ℝ J) (hR : e.IsBelow J R)
  {X : Type*} [Quandle X]

/-- The meridian rule is kept along a continuous path of clean discs. -/
theorem ruleAt_of_path {τ₀ τ₁ : ℝ} (h₀ : τ₀ ∈ J) (h₁ : τ₁ ∈ J) {a : M} {u₀ u₁ : E4} {ε₀ ε₁ : ℝ}
    (τ : ℝ → ℝ) (u : ℝ → E4) (ε : ℝ → ℝ) (hτ : Continuous τ) (hu : Continuous u)
    (hε : Continuous ε) (hτ0 : τ 0 = τ₀) (hτ1 : τ 1 = τ₁) (hu0 : u 0 = u₀) (hu1 : u 1 = u₁)
    (hε0 : ε 0 = ε₀) (hε1 : ε 1 = ε₁)
    (hmem : ∀ r ∈ Icc (0 : ℝ) 1, τ r ∈ J ∧ e.IsClean (τ r) a (u r) (ε r))
    (K : Leg (e.surface τ₀) R → X) (hK : ∀ γ γ', Joined γ γ' → K γ = K γ')
    (hrule : e.RuleAt K a u₀ ε₀) :
    e.RuleAt (fun γ => K (H.transfer hJ hR h₁ h₀ γ)) a u₁ ε₁ := by
  subst hτ0 hτ1 hu0 hu1 hε0 hε1
  intro p q α β g₁ g₂ g₃
  obtain ⟨hp, hq, hα, hβ⟩ := g₁.trans_parts
  -- the centre and the start point of the disc
  have hcc : Continuous fun r => e.toFun (τ r) a :=
    e.continuous_uncurry.comp (hτ.prodMk continuous_const)
  set c : ℝ → E4 := fun r => e.toFun (τ r) a + ε r • u r with hc
  have hcC : Continuous c := hcc.add (hε.smul hu)
  have hcoff : ∀ r ∈ Icc (0 : ℝ) 1, c r ∉ e.surface (τ r) := fun r hr => by
    have h := (hmem r hr).2
    simpa [hc] using h.2 (ε r) 0 (by have := h.1; positivity) (by simp)
  -- the intermediate time in the two moved halves
  let lA : ℝ → I → ℝ := fun r s => 1 + (r - 1) * (clamp (2 * (s : ℝ) - 1) : ℝ)
  have hlA : Continuous fun z : I × I => lA z.1 z.2 := by fun_prop
  let lB : ℝ → I → ℝ := fun r s => 1 + (r - 1) * (1 - (clamp (3 * (s : ℝ)) : ℝ))
  let lC : ℝ → I → ℝ := fun r s => lB r s + (r - 1) * (clamp (3 * (s : ℝ) - 2) : ℝ)
  have hlB : Continuous fun z : I × I => lB z.1 z.2 := by fun_prop
  have hlC : Continuous fun z : I × I => lC z.1 z.2 := by fun_prop
  -- the moved first half
  let αf : I → I → E4 := fun r s =>
    H.move (τ (lA r s)) (τ r) (α (clamp (2 * (s : ℝ))) + (c (lA r s) - c 1))
  have hαc : Continuous fun z : I × I => αf z.1 z.2 :=
    H.continuous_move' (hτ.comp hlA) (hτ.comp (continuous_subtype_val.comp continuous_fst))
      ((α.continuous.comp (by fun_prop)).add ((hcC.comp hlA).sub continuous_const))
  have hα1 : ∀ r : I, αf r 1 = c r := fun r => by
    have e1 : lA r 1 = r := by simp [lA, clamp_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num)]
    simp [αf, e1, hc, clamp_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
  let αP : ∀ r : I, Path (αf r 0) (c r) := fun r =>
    { toFun := αf r
      continuous_toFun := hαc.comp (Continuous.prodMk_right r)
      source' := rfl
      target' := hα1 r }
  have hmove : ∀ (r : I) (l : ℝ), c l ∉ e.surface (τ l) →
      H.move (τ l) (τ r) (c l) ∉ e.surface (τ r) :=
    fun r l h => fun hm => h ((H.move_mem_surface_iff _ _ _).1 hm)
  have hlAI : ∀ (r : I) (s : I), lA r s ∈ Icc (0 : ℝ) 1 := fun r s => by
    have h1 := r.2.1
    have h2 := r.2.2
    have h3 := (clamp (2 * (s : ℝ) - 1)).2.1
    have h4 := (clamp (2 * (s : ℝ) - 1)).2.2
    constructor <;> simp only [lA] <;> nlinarith
  have hαoff : ∀ r : I, ∀ s, s ≠ 0 → αP r s ∉ e.surface (τ r) := fun r s hs => by
    show αf r s ∉ _
    rcases le_or_gt (2 * (s : ℝ)) 1 with h | h
    · have e1 : lA r s = 1 := by simp [lA, clamp_of_le_zero (show 2 * (s : ℝ) - 1 ≤ 0 by linarith)]
      simp only [αf, e1, sub_self, add_zero]
      intro hm
      exact hα _ (clamp_ne_zero (by
        have := lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)
        linarith)) ((H.move_mem_surface_iff _ _ _).1 hm)
    · have := hmove r (lA r s) (hcoff _ (hlAI r s))
      simpa [αf, hc, clamp_of_one_le h.le] using this
  -- the moved second half
  let βf : I → I → E4 := fun r s =>
    H.move (τ (lC r s)) (τ r) (β (clamp (3 * (s : ℝ) - 1)) + (c (lB r s) - c 1))
  have hβc : Continuous fun z : I × I => βf z.1 z.2 :=
    H.continuous_move' (hτ.comp hlC) (hτ.comp (continuous_subtype_val.comp continuous_fst))
      ((β.continuous.comp (by fun_prop)).add ((hcC.comp hlB).sub continuous_const))
  have hβ0 : ∀ r : I, βf r 0 = c r := fun r => by
    have e1 : lB r 0 = r := by simp [lB, clamp_of_le_zero]
    have e2 : lC r 0 = r := by
      simp [lC, e1, clamp_of_le_zero (show (-2 : ℝ) ≤ 0 by norm_num)]
    simp [βf, e1, e2, hc, clamp_of_le_zero (show (-1 : ℝ) ≤ 0 by norm_num)]
  let βP : ∀ r : I, Path (c r) (βf r 1) := fun r =>
    { toFun := βf r
      continuous_toFun := hβc.comp (Continuous.prodMk_right r)
      source' := hβ0 r
      target' := rfl }
  have hlCI : ∀ (r : I) (s : I), 1 ≤ 3 * (s : ℝ) → lC r s ∈ Icc (0 : ℝ) 1 := fun r s hs => by
    have h1 := r.2.1
    have h2 := r.2.2
    have h3 := (clamp (3 * (s : ℝ) - 2)).2.1
    have h4 := (clamp (3 * (s : ℝ) - 2)).2.2
    constructor <;> simp only [lC, lB, clamp_of_one_le hs, Icc.coe_one] <;> nlinarith
  have hβoff : ∀ r : I, ∀ s, βP r s ∉ e.surface (τ r) := fun r s => by
    show βf r s ∉ _
    intro hm
    rw [H.move_mem_surface_iff] at hm
    rcases le_or_gt (3 * (s : ℝ)) 1 with h | h
    · have e2 : lC r s = lB r s := by
        simp [lC, clamp_of_le_zero (show 3 * (s : ℝ) - 2 ≤ 0 by linarith)]
      rw [e2, clamp_of_le_zero (show 3 * (s : ℝ) - 1 ≤ 0 by linarith), β.source] at hm
      refine hcoff (lB r s) ?_ ?_
      · have h1 := r.2.1
        have h2 := r.2.2
        have h3 := (clamp (3 * (s : ℝ))).2.1
        have h4 := (clamp (3 * (s : ℝ))).2.2
        constructor <;> simp only [lB] <;> nlinarith
      · simpa [hc, add_comm, add_left_comm, add_sub_cancel] using hm
    · have e1 : lB r s = 1 := by simp [lB, clamp_of_one_le h.le]
      rw [e1, sub_self, add_zero] at hm
      rcases le_or_gt (3 * (s : ℝ)) 2 with h' | h'
      · rw [show lC r s = 1 by
          simp [lC, e1, clamp_of_le_zero (show 3 * (s : ℝ) - 2 ≤ 0 by linarith)]] at hm
        exact hβ _ hm
      · rw [clamp_of_one_le (show 1 ≤ 3 * (s : ℝ) - 1 by linarith), β.target] at hm
        exact hR.notMem_surface (hmem _ (hlCI r s h.le)).1 hq hm
  have hαs : ∀ r : I, αf r 0 ∈ e.surface (τ r) := fun r => by
    have e1 : lA r 0 = 1 := by simp [lA, clamp_of_le_zero]
    simp only [αf, e1, sub_self, add_zero, Icc.coe_zero, mul_zero, clamp_of_le_zero le_rfl,
      α.source]
    exact (H.move_mem_surface_iff _ _ _).2 hp
  have hβq : ∀ r : I, R < lastCoord (βf r 1) := fun r => by
    have e1 : lB r 1 = 1 := by simp [lB, clamp_of_one_le (show (1 : ℝ) ≤ 3 by norm_num)]
    have e2 : lC r 1 = r := by
      simp [lC, e1, clamp_of_one_le (show (1 : ℝ) ≤ 3 - 2 by norm_num)]
    simp only [βf, e1, e2, sub_self, add_zero, Icc.coe_one, mul_one,
      clamp_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num), β.target, H.move_self]
    exact hq
  have hclean : ∀ r : I, e.IsClean (τ r) a (u r) (ε r) := fun r => (hmem r r.2).2
  let mer : ∀ r : I, Path (c r) (c r) := fun r => e.meridian (τ r) a (u r) (ε r)
  let seg : ∀ r : I, Path (e.toFun (τ r) a) (c r) := fun r => Path.segment _ _
  have l₁ : ∀ r : I, IsLeg (e.surface (τ r)) R ((αP r).trans (βP r)).toContinuousMap :=
    fun r => IsLeg.of_parts (hαs r) (hβq r) (hαoff r) (hβoff r)
  have l₂ : ∀ r : I, IsLeg (e.surface (τ r)) R
      ((αP r).trans ((mer r).trans (βP r))).toContinuousMap := fun r =>
    IsLeg.of_parts (hαs r) (hβq r) (hαoff r) fun s => by
      rw [Path.trans_apply]; split_ifs
      exacts [(hclean r).meridian_notMem _, hβoff r _]
  have l₃ : ∀ r : I, IsLeg (e.surface (τ r)) R ((seg r).trans (βP r)).toContinuousMap := fun r =>
    IsLeg.of_parts ⟨a, rfl⟩ (hβq r) (fun s hs => (hclean r).segment_notMem hs) (hβoff r)
  -- the three families are continuous
  have cα : Continuous ↿αP := hαc
  have cβ : Continuous ↿βP := hβc
  have cval : Continuous fun z : I × I => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have cmer : Continuous ↿mer :=
    e.continuous_meridian_family (hτ.comp continuous_subtype_val)
      (hu.comp continuous_subtype_val) (hε.comp continuous_subtype_val)
  have cseg : Continuous ↿seg := by
    show Continuous fun z : I × I => AffineMap.lineMap (e.toFun (τ z.1) a) (c z.1) (z.2 : ℝ)
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (hcc.comp cval)).add ((continuous_subtype_val.comp continuous_snd).smul (hcC.comp cval))
  have c₁ := Path.trans_continuous_family αP cα βP cβ
  have c₂ := Path.trans_continuous_family αP cα (fun r => (mer r).trans (βP r))
    (Path.trans_continuous_family mer cmer βP cβ)
  have c₃ := Path.trans_continuous_family seg cseg βP cβ
  -- at the end the families are reparametrised originals
  let αm : I → I → E4 := fun μ s => α (clamp ((2 - (μ : ℝ)) * (s : ℝ)))
  let βm : I → I → E4 := fun μ s => β (clamp ((3 - 2 * (μ : ℝ)) * (s : ℝ) - (1 - (μ : ℝ))))
  have αm0 : ∀ μ, αm μ 0 = p := fun μ => by simp [αm, clamp_of_le_zero]
  have αm1 : ∀ μ : I, αm μ 1 = c 1 := fun μ => by
    simp [αm, clamp_of_one_le (show (1 : ℝ) ≤ 2 - μ by linarith [μ.2.2]), hc]
  have βm0 : ∀ μ : I, βm μ 0 = c 1 := fun μ => by
    simp [βm, clamp_of_le_zero (show (μ : ℝ) - 1 ≤ 0 by linarith [μ.2.2]), hc]
  have βm1 : ∀ μ : I, βm μ 1 = q := fun μ => by
    simp [βm, clamp_of_one_le (show (1 : ℝ) ≤ 3 - 2 * μ - (1 - μ) by linarith [μ.2.2])]
  let αM : ∀ μ : I, Path p (c 1) := fun μ =>
    { toFun := αm μ, continuous_toFun := α.continuous.comp (by fun_prop),
      source' := αm0 μ, target' := αm1 μ }
  let βM : ∀ μ : I, Path (c 1) q := fun μ =>
    { toFun := βm μ, continuous_toFun := β.continuous.comp (by fun_prop),
      source' := βm0 μ, target' := βm1 μ }
  have cαM : Continuous ↿αM := α.continuous.comp (by fun_prop)
  have cβM : Continuous ↿βM := β.continuous.comp (by fun_prop)
  have hαM : ∀ μ : I, ∀ s, s ≠ 0 → αM μ s ∉ e.surface (τ 1) := fun μ s hs =>
    hα _ (clamp_ne_zero (mul_pos (by linarith [μ.2.2])
      (lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm))))
  have hβM : ∀ μ : I, ∀ s, βM μ s ∉ e.surface (τ 1) := fun μ s => hβ _
  have hc1 : e.IsClean (τ 1) a (u 1) (ε 1) := (hmem 1 (by simp)).2
  -- identification of the ends
  have eα : ∀ s, αP 1 s = αM 0 s := fun s => by
    show αf 1 s = αm 0 s
    simp [αf, αm, lA]
  have eβ : ∀ s, βP 1 s = βM 0 s := fun s => by
    show βf 1 s = βm 0 s
    simp [βf, βm, lB, lC]
  have eα' : ∀ s, αM 1 s = α s := fun s => by
    show αm 1 s = α s
    simp only [αm, Icc.coe_one]
    congr 1
    apply Subtype.ext
    rw [coe_clamp]
    norm_num [s.2.1, s.2.2]
  have eβ' : ∀ s, βM 1 s = β s := fun s => by
    show βm 1 s = β s
    simp only [βm, Icc.coe_one]
    congr 1
    apply Subtype.ext
    rw [coe_clamp]
    norm_num [s.2.1, s.2.2]
  -- each original leg moved to the start is the start of its family
  have key : ∀ (L : I → C(I, E4)) (hL : Continuous L)
      (hleg : ∀ r : I, IsLeg (e.surface (τ r)) R (L r))
      (N : I → C(I, E4)) (hN : Continuous N) (hNleg : ∀ μ : I, IsLeg (e.surface (τ 1)) R (N μ))
      (g : C(I, E4)) (hg : IsLeg (e.surface (τ 1)) R g) (h0 : ∀ s, L 1 s = N 0 s)
      (h1 : ∀ s, N 1 s = g s),
      K (H.transfer hJ hR h₁ h₀ ⟨g, hg⟩) = K ⟨L 0, by simpa using hleg 0⟩ := by
    intro L hL hleg N hN hNleg g hg h0 h1
    have hj : Joined (⟨g, hg⟩ : Leg (e.surface (τ 1)) R) ⟨L 1, by simpa using hleg 1⟩ :=
      Joined.symm (Joined.trans ⟨{
        toFun := fun μ => ⟨N μ, hNleg μ⟩
        continuous_toFun := hN.subtype_mk _
        source' := Subtype.ext (ContinuousMap.ext fun s => (h0 s).symm)
        target' := Subtype.ext (ContinuousMap.ext fun s => h1 s) }⟩ (Joined.refl _))
    rw [hK _ _ (H.joined_transfer hJ hR h₁ h₀ hj)]
    exact hK _ _ (H.joined_transfer_of_family_of_eq hJ hR h₁ h₀ (fun r : I => τ (1 - (r : ℝ)))
      (hτ.comp (by fun_prop)) (fun r => (hmem _ ⟨by linarith [r.2.2], by linarith [r.2.1]⟩).1)
      (by simp) (by simp) (fun r => L (σ r)) (hL.comp unitInterval.continuous_symm)
      (fun r => by simpa using hleg (σ r)) _ _ (by simp) (by simp))
  have cmk : ∀ {P Q : I → E4} (γ : ∀ r, Path (P r) (Q r)), Continuous ↿γ →
      Continuous fun r => (γ r).toContinuousMap := fun γ hγ =>
    (⟨_, hγ⟩ : C(I × I, E4)).curry.continuous
  have q1 := key (fun r => ((αP r).trans (βP r)).toContinuousMap) (cmk _ c₁) l₁
    (fun μ => ((αM μ).trans (βM μ)).toContinuousMap)
    (cmk _ (Path.trans_continuous_family αM cαM βM cβM))
    (fun μ => IsLeg.of_parts hp hq (hαM μ) (hβM μ)) _ g₁
    (fun s => by simp only [Path.coe_toContinuousMap, Path.trans_apply, eα, eβ])
    (fun s => by simp only [Path.coe_toContinuousMap, Path.trans_apply, eα', eβ'])
  have q2 := key (fun r => ((αP r).trans ((mer r).trans (βP r))).toContinuousMap) (cmk _ c₂) l₂
    (fun μ => ((αM μ).trans ((mer 1).trans (βM μ))).toContinuousMap)
    (cmk _ (Path.trans_continuous_family αM cαM (fun μ => (mer 1).trans (βM μ))
      (Path.trans_continuous_family (fun _ => mer 1) ((mer 1).continuous.comp continuous_snd)
        βM cβM)))
    (fun μ => IsLeg.of_parts hp hq (hαM μ) fun s => by
      rw [Path.trans_apply]; split_ifs
      exacts [hc1.meridian_notMem _, hβM μ _]) _ g₂
    (fun s => by simp only [Path.coe_toContinuousMap, Path.trans_apply, eα, eβ])
    (fun s => by simp only [Path.coe_toContinuousMap, Path.trans_apply, eα', eβ']; rfl)
  have q3 := key (fun r => ((seg r).trans (βP r)).toContinuousMap) (cmk _ c₃) l₃
    (fun μ => ((seg 1).trans (βM μ)).toContinuousMap)
    (cmk _ (Path.trans_continuous_family (fun _ => seg 1)
      ((seg 1).continuous.comp continuous_snd) βM cβM))
    (fun μ => IsLeg.of_parts ⟨a, rfl⟩ hq (fun s hs => hc1.segment_notMem hs) (hβM μ)) _ g₃
    (fun s => by simp only [Path.coe_toContinuousMap, Path.trans_apply, eβ])
    (fun s => by simp only [Path.coe_toContinuousMap, Path.trans_apply, eβ']; rfl)
  show K _ = K _ ◃ K _
  rw [q1, q2, q3]
  exact hrule (αP 0) (βP 0) _ _ _

/-- The meridian rule for all small discs. -/
def _root_.SurfaceKnot.Family.EventualRule {t R : ℝ} (e : Family A)
    (K : Leg (e.surface t) R → X) (a : M) (u : E4) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), e.RuleAt K a u ε

variable [CompactSpace M] [T2Space M]

/-- The validity of the rule does not change near a given time and vector. -/
theorem eventually_eventualRule_iff {t₀ : ℝ} (h₀ : t₀ ∈ J) (K : Leg (e.surface t₀) R → X)
    (hK : ∀ γ γ', Joined γ γ' → K γ = K γ') {a : M} {t : ℝ} {u : E4}
    (hu : e.IsTransverse t a u) :
    ∀ᶠ p : (ℝ × E4) × (ℝ × E4) in 𝓝 ((t, u), (t, u)), ∀ (h : p.1.1 ∈ J) (h' : p.2.1 ∈ J),
      e.EventualRule (fun γ => K (H.transfer hJ hR h h₀ γ)) a p.1.2 →
        e.EventualRule (fun γ => K (H.transfer hJ hR h' h₀ γ)) a p.2.2 := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (e.eventually_isClean hu)
  obtain ⟨U, hUmem, hUconv, hUsub⟩ : ∃ U ∈ 𝓝 (t, u), Convex ℝ U ∧ ∀ x ∈ U, P x := by
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 hP
    exact ⟨Metric.ball (t, u) r, Metric.ball_mem_nhds _ hr, convex_ball _ _, fun x hx => hr' hx⟩
  obtain ⟨ε₁, hε₁, hεQ⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 hQ
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hUmem hUmem] with p hp h h' hrule
  obtain ⟨δ, hδ, hδ'⟩ := (hrule.and (Ioc_mem_nhdsGT hε₁)).exists
  filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
  set L := fun γ => K (H.transfer hJ hR h h₀ γ)
  have hL : ∀ γ γ', Joined γ γ' → L γ = L γ' := fun γ γ' hj =>
    hK _ _ (H.joined_transfer hJ hR h h₀ hj)
  set w : ℝ → ℝ := fun r => max 0 (min 1 r)
  have hw : Continuous w := by fun_prop
  have hwI : ∀ r, w r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmemU : ∀ r, (1 - w r) • p.1 + w r • p.2 ∈ U := fun r =>
    hUconv hp.1 hp.2 (by linarith [(hwI r).2]) (hwI r).1 (by ring)
  have hJw : ∀ r, (1 - w r) * p.1.1 + w r * p.2.1 ∈ J := fun r => by
    have := hJ h h' (a := 1 - w r) (b := w r) (by linarith [(hwI r).2]) (hwI r).1 (by ring)
    simpa using this
  have hεI : ∀ r, (1 - w r) * δ + w r * ε ∈ Ioc 0 ε₁ := fun r => by
    have := (convex_Ioc (0 : ℝ) ε₁) hδ' hε (a := 1 - w r) (b := w r)
      (by linarith [(hwI r).2]) (hwI r).1 (by ring)
    simpa using this
  have key := H.ruleAt_of_path hJ hR h h' (a := a) (u₀ := p.1.2) (u₁ := p.2.2) (ε₀ := δ) (ε₁ := ε)
    (fun r => (1 - w r) * p.1.1 + w r * p.2.1) (fun r => (1 - w r) • p.1.2 + w r • p.2.2)
    (fun r => (1 - w r) * δ + w r * ε) (by fun_prop) (by fun_prop) (by fun_prop)
    (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w]) (by simp [w])
    (fun r _ => ⟨hJw r, by
      have h1 := hPQ (hUsub _ (hmemU r)) (hεQ (hεI r))
      simpa using h1⟩) L hL hδ
  intro p' q' α β g₁ g₂ g₃
  have hkey := key α β g₁ g₂ g₃
  have hc := fun γ => hK _ _ (H.joined_transfer_transfer hJ hR h' h h₀ γ)
  exact (hc _).symm.trans (hkey.trans (congrArg₂ Shelf.act (hc _) (hc _)))

omit [CompactSpace M] [T2Space M] in
/-- The vectors transverse to the surface at a point form a connected set. -/
theorem isPreconnected_isTransverse (t : ℝ) (a : M) :
    IsPreconnected {u | e.IsTransverse t a u} := by
  set T := ![A.tangent (e.toFun t) a 0, A.tangent (e.toFun t) a 1]
  have hT : LinearIndependent ℝ T := by
    convert e.immersion t a using 1
    funext i
    fin_cases i <;> rfl
  have hset : {u | e.IsTransverse t a u} = (Submodule.span ℝ (range T) : Set E4)ᶜ := by
    ext u
    have h : ![A.tangent (e.toFun t) a 0, A.tangent (e.toFun t) a 1, u] = Fin.snoc T u := by
      funext i
      fin_cases i <;> rfl
    simp only [mem_ofPred_eq, mem_compl_iff, SetLike.mem_coe, IsTransverse, h,
      linearIndependent_finSnoc, hT, true_and]
  rw [hset]
  refine (isConnected_compl_of_one_lt_codim ?_).isPreconnected
  rw [← Module.finrank_eq_rank]
  have h1 := (Submodule.span ℝ (range T)).finrank_quotient_add_finrank
  rw [finrank_span_eq_card hT, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
  rw [show Module.finrank ℝ (E4 ⧸ Submodule.span ℝ (range T)) = 2 by omega]
  norm_num

/-- A colouring moved to another time satisfies the meridian rule. -/
theorem eventualRule_transfer {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J)
    (K : e.Colouring t₀ R X) {a : M} {u : E4} (hu : e.IsTransverse t₁ a u) :
    e.EventualRule (fun γ => K.toFun (H.transfer hJ hR h₁ h₀ γ)) a u := by
  let V : J → E4 → Prop := fun τ v =>
    e.EventualRule (fun γ => K.toFun (H.transfer hJ hR τ.2 h₀ γ)) a v
  have hloc : ∀ (τ : J) v, e.IsTransverse τ a v →
      ∀ᶠ p : (ℝ × E4) × (ℝ × E4) in 𝓝 (((τ : ℝ), v), ((τ : ℝ), v)),
        ∀ (h : p.1.1 ∈ J) (h' : p.2.1 ∈ J), V ⟨_, h⟩ p.1.2 → V ⟨_, h'⟩ p.2.2 :=
    fun τ v hv => H.eventually_eventualRule_iff hJ hR h₀ K.toFun K.joined hv
  -- at one time all vectors agree
  have hfix : ∀ (τ : J) v v', e.IsTransverse τ a v → e.IsTransverse τ a v' →
      V τ v → V τ v' := by
    intro τ v v' hv hv'
    refine (isPreconnected_isTransverse (e := e) (τ : ℝ) a).induction₂' (fun x y => V τ x → V τ y)
      (fun x hx => ?_) (fun x y z _ _ _ f g => g ∘ f) hv hv'
    have hd : ∀ᶠ y in 𝓝[{u | e.IsTransverse τ a u}] x, (V τ x → V τ y) ∧ (V τ y → V τ x) := by
      have h := hloc τ x hx
      have c1 : Tendsto (fun y : E4 => (((τ : ℝ), x), ((τ : ℝ), y))) (𝓝 x)
          (𝓝 (((τ : ℝ), x), ((τ : ℝ), x))) := Continuous.tendsto (by fun_prop) x
      have c2 : Tendsto (fun y : E4 => (((τ : ℝ), y), ((τ : ℝ), x))) (𝓝 x)
          (𝓝 (((τ : ℝ), x), ((τ : ℝ), x))) := Continuous.tendsto (by fun_prop) x
      exact nhdsWithin_le_nhds (((c1.eventually h).and (c2.eventually h)).mono fun y hy =>
        ⟨hy.1 τ.2 τ.2, hy.2 τ.2 τ.2⟩)
    exact hd
  -- along the times the validity for all vectors is constant
  have hex : ∀ τ : ℝ, ∃ v, e.IsTransverse τ a v := fun τ => by
    have hT := e.immersion τ a
    obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span ℝ (range (A.tangent (e.toFun τ) a)) := by
      by_contra! hcon
      have h1 := finrank_span_eq_card hT
      rw [show Submodule.span ℝ (range (A.tangent (e.toFun τ) a)) = ⊤ from
        Submodule.eq_top_iff'.2 hcon, finrank_top, finrank_euclideanSpace_fin] at h1
      simp at h1
    refine ⟨v, ?_⟩
    have := linearIndependent_finSnoc.2 ⟨hT, hv⟩
    unfold IsTransverse
    convert this using 1 <;> try rfl
    funext i
    fin_cases i <;> rfl
  let W : J → Prop := fun τ => ∀ v, e.IsTransverse τ a v → V τ v
  have hW : W ⟨t₀, h₀⟩ := fun v hv => by
    filter_upwards [K.meridian_rule a v hv] with ε hε p q α β g₁ g₂ g₃
    have hc := fun γ => K.joined _ _ (H.joined_transfer_self hJ hR h₀ γ)
    exact (hc _).trans ((hε α β g₁ g₂ g₃).trans (congrArg₂ Shelf.act (hc _).symm (hc _).symm))
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJ.isPreconnected
  have hall : W ⟨t₁, h₁⟩ := by
    refine (isPreconnected_univ (α := J)).induction₂' (fun x y => W x → W y) (fun x _ => ?_)
      (fun x y z _ _ _ f g => g ∘ f) (mem_univ _) (mem_univ _) hW
    obtain ⟨v, hv⟩ := hex x
    have h := hloc x v hv
    have c1 : Tendsto (fun y : J => (((x : ℝ), v), ((y : ℝ), v))) (𝓝 x)
        (𝓝 (((x : ℝ), v), ((x : ℝ), v))) := Continuous.tendsto (by fun_prop) x
    have c2 : Tendsto (fun y : J => (((y : ℝ), v), ((x : ℝ), v))) (𝓝 x)
        (𝓝 (((x : ℝ), v), ((x : ℝ), v))) := Continuous.tendsto (by fun_prop) x
    have c3 : ∀ᶠ y : J in 𝓝 x, e.IsTransverse y a v :=
      (Continuous.tendsto (f := fun y : J => ((y : ℝ), v)) (by fun_prop) x).eventually
        (e.eventually_isTransverse hv)
    rw [nhdsWithin_univ]
    filter_upwards [c1.eventually h, c2.eventually h, c3] with y h1 h2 h3
    exact ⟨fun hx w hw => hfix y v w h3 hw (h1 x.2 y.2 (hx v hv)),
      fun hy w hw => hfix x v w hv hw (h2 y.2 x.2 (hy v h3))⟩
  exact hall u hu

/-- A colouring moved to another time. -/
def moveColouring {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) (K : e.Colouring t₀ R X) :
    e.Colouring t₁ R X where
  toFun γ := K.toFun (H.transfer hJ hR h₁ h₀ γ)
  joined γ γ' h := K.joined _ _ (H.joined_transfer hJ hR h₁ h₀ h)
  meridian_rule _ _ hu := H.eventualRule_transfer hJ hR h₀ h₁ K hu

/-- Colourings of two times correspond. -/
def colouringEquiv {t₀ t₁ : ℝ} (h₀ : t₀ ∈ J) (h₁ : t₁ ∈ J) :
    e.Colouring t₀ R X ≃ e.Colouring t₁ R X where
  toFun := H.moveColouring hJ hR h₀ h₁
  invFun := H.moveColouring hJ hR h₁ h₀
  left_inv K := Colouring.ext (funext fun γ =>
    (K.joined _ _ ((H.joined_transfer_transfer hJ hR h₀ h₁ h₀ γ).trans
      (H.joined_transfer_self hJ hR h₀ γ))))
  right_inv K := Colouring.ext (funext fun γ =>
    (K.joined _ _ ((H.joined_transfer_transfer hJ hR h₁ h₀ h₁ γ).trans
      (H.joined_transfer_self hJ hR h₁ γ))))

end Ambient

end Family

end SurfaceKnot
