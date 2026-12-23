/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Layering
import Canon.Lemmas.Skein.RelKauffman.BaseHeights
import Canon.Lemmas.Skein.RelKauffman.BaseCores
import Canon.Lemmas.Skein.RelKauffman.BaseBands
import Canon.Lemmas.Skein.RelKauffman.StandardIsotopy
import Canon.Lemmas.Skein.RelKauffman.StandardTwist
import Canon.Lemmas.Skein.RelKauffman.BaseClass

/-!
# Layered gated families: the base of the induction

A gated family whose crossings agree with a layering has a cut whose class, in the quotient of
the relative Kauffman skein module by the relations removing a trivial component, is a multiple
of the class of one of finitely many standard links of rectangles, one for each matching of the
framed points.

The cut is moved in four steps, through gated families: the heights of the cores become the
heights of the layering (the crossings agree, so the cores stay embedded); the cores between the
extended windows are moved horizontally onto the cores of the standard bands (the heights of one
arc are strictly monotone and the arcs lie in disjoint slabs, so the cores stay embedded); the
bands are turned about their cores onto the standard bands, up to full twists; finally the bands
without window, which lie in a box below everything else, and the full twists are removed by
the relations.

## Main results

* `Skein.RelKauffmanCylinder.exists_isLayering`: layerings exist.
* `Skein.RelKauffmanCylinder.exists_standard_tangles`: the standard tangles and the base.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### Full twists -/

/-- The standard link of rectangles of a matching with the twist angles `γ`, as a relative link
of the cylinder. -/
def modelLink (hθ : IsStdAngles θ w) (m : Matching n) {γ : Fin (2 * n) → ℝ → ℝ}
    (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g)) :
    Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w) :=
  ⟨arcSet (modelArcs θ w m γ), isRelLink_arcSet (isRelLinkParam_modelArcs hθ m hγ)⟩

/-- The twist angle with `k` full twists that vanishes up to `τ = 9/16`: it is constant where
one more full turn is made. -/
def lateTwist (θa θb : ℝ) (k : ℤ) (τ : ℝ) : ℝ :=
  (θb - θa + Real.pi + 2 * Real.pi * k) * Real.smoothTransition (16 * τ - 9)

/-- The late twist angle vanishes up to `9/16`. -/
theorem lateTwist_of_le {θa θb : ℝ} {k : ℤ} {τ : ℝ} (h : τ ≤ 9 / 16) :
    lateTwist θa θb k τ = 0 := by
  rw [lateTwist, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The late twist angle has its end value from `5/8` on. -/
theorem lateTwist_of_ge {θa θb : ℝ} {k : ℤ} {τ : ℝ} (h : 5 / 8 ≤ τ) :
    lateTwist θa θb k τ = θb - θa + Real.pi + 2 * Real.pi * k := by
  rw [lateTwist, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The late twist angles are twist angles. -/
theorem isTwistAngle_lateTwist (θa θb : ℝ) (k : ℤ) : IsTwistAngle θa θb (lateTwist θa θb k) := by
  refine ⟨?_, fun τ hτ => lateTwist_of_le (by linarith), k, fun τ hτ => lateTwist_of_ge hτ⟩
  unfold lateTwist
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The standard twist angles of a system of numbers of full twists are twist angles. -/
theorem isTwistAngle_canonTwists (θ : Fin (2 * n) → ℝ) (m : Matching n)
    (k : Fin (2 * n) → ℤ) :
    ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (canonTwist (θ g) (θ (m.1 g)) (k g)) :=
  fun _ _ => isTwistAngle_canonTwist _ _ _

section Module

variable {R : Type*} [CommRing R] (a x : Rˣ)

/-- Standard links of rectangles whose twist angles end at the same values have the same
class. -/
theorem qmk_modelLink_congr (hθ : IsStdAngles θ w) (m : Matching n)
    {γ γ' : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g))
    (hγ' : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ' g))
    (hend : ∀ g, g < m.1 g → ∀ τ, 5 / 8 ≤ τ → γ g τ = γ' g τ) :
    qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (modelLink hθ m hγ) =
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (modelLink hθ m hγ') :=
  qmk_eq_of_relIsotopic _ a x
    (Relation.EqvGen.rel _ _ (relIsotopic_modelArcs hθ m hγ hγ' hend))

/-- One more full twist of one standard rectangle multiplies the class by `a`. -/
theorem qmk_modelLink_canonTwist_succ (hθ : IsStdAngles θ w) (m : Matching n)
    (k : Fin (2 * n) → ℤ) {g₀ : Fin (2 * n)} (hg₀ : g₀ < m.1 g₀) :
    qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        (modelLink hθ m (isTwistAngle_canonTwists θ m (Function.update k g₀ (k g₀ + 1)))) =
      (a : R) • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        (modelLink hθ m (isTwistAngle_canonTwists θ m k)) := by
  have hF : ∀ g, g < m.1 g →
      IsTwistAngle (θ g) (θ (m.1 g)) (lateTwist (θ g) (θ (m.1 g)) (k g)) :=
    fun g _ => isTwistAngle_lateTwist _ _ _
  have h0 : ∀ τ : ℝ, τ ≤ 3 / 8 → twistAngle (64 * (τ - 1 / 2)) = 0 := fun τ hτ => by
    rw [twistAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have h1 : ∀ τ : ℝ, 5 / 8 ≤ τ → twistAngle (64 * (τ - 1 / 2)) = 2 * Real.pi := fun τ hτ => by
    rw [twistAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hc : ∀ (g : Fin (2 * n)) (j : ℤ) (τ : ℝ), 5 / 8 ≤ τ →
      canonTwist (θ g) (θ (m.1 g)) j τ = θ (m.1 g) - θ g + Real.pi + 2 * Real.pi * j :=
    fun g j τ hτ => by
      rw [canonTwist, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hU : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g))
      (Function.update (fun g => lateTwist (θ g) (θ (m.1 g)) (k g)) g₀
        (fun τ => lateTwist (θ g₀) (θ (m.1 g₀)) (k g₀) τ + twistAngle (64 * (τ - 1 / 2))) g) := by
    intro g hg
    by_cases h : g = g₀
    · subst h
      rw [Function.update_self]
      refine ⟨(isTwistAngle_lateTwist _ _ _).1.add
        (StripSurgery.contDiff_twistAngle.comp (by fun_prop)), fun τ hτ => ?_, k g + 1,
        fun τ hτ => ?_⟩
      · beta_reduce
        rw [lateTwist_of_le (by linarith), h0 τ hτ, add_zero]
      · beta_reduce
        rw [lateTwist_of_ge hτ, h1 τ hτ]
        push_cast
        ring
    · rw [Function.update_of_ne h]
      exact hF g hg
  have hT2 : Directed.IsRelFramingTwist (Manifold.Orientation.euclidean 3) cyl (stdPts θ w)
      (modelLink hθ m hF).1 (modelLink hθ m hU).1 :=
    isRelFramingTwist_modelArcs hθ m hF hg₀ ⟨0, fun τ hτ => lateTwist_of_le hτ.2⟩
  have e1 : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        (modelLink hθ m (isTwistAngle_canonTwists θ m (Function.update k g₀ (k g₀ + 1)))) =
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (modelLink hθ m hU) := by
    refine qmk_modelLink_congr a x hθ m _ hU fun g hg τ hτ => ?_
    by_cases h : g = g₀
    · subst h
      rw [Function.update_self, Function.update_self, hc g _ τ hτ, lateTwist_of_ge hτ, h1 τ hτ]
      push_cast
      ring
    · rw [Function.update_of_ne h, Function.update_of_ne h, hc g _ τ hτ, lateTwist_of_ge hτ]
  have e2 : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (modelLink hθ m hF) =
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        (modelLink hθ m (isTwistAngle_canonTwists θ m k)) :=
    qmk_modelLink_congr a x hθ m hF _ fun g hg τ hτ => by
      rw [lateTwist_of_ge hτ, hc g _ τ hτ]
  rw [e1, qmk_framingTwist (Manifold.Orientation.euclidean 3) a x hT2, e2]

/-- Changing the number of full twists of one standard rectangle changes the class by a power
of `a`. -/
theorem exists_zpow_smul_modelLink_update (hθ : IsStdAngles θ w) (m : Matching n)
    (k : Fin (2 * n) → ℤ) (g₀ : Fin (2 * n)) (d : ℤ) :
    ∃ z : ℤ, qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        (modelLink hθ m (isTwistAngle_canonTwists θ m (Function.update k g₀ (k g₀ + d)))) =
      ((a ^ z : Rˣ) : R) • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        (modelLink hθ m (isTwistAngle_canonTwists θ m k)) := by
  by_cases hg₀ : g₀ < m.1 g₀
  · induction d using Int.induction_on with
    | zero =>
      refine ⟨0, ?_⟩
      rw [zpow_zero, Units.val_one, one_smul]
      exact qmk_modelLink_congr a x hθ m _ _ fun g hg τ hτ => by
        rw [add_zero, Function.update_eq_self]
    | succ d ih =>
      obtain ⟨z, hz⟩ := ih
      have hfun : Function.update (Function.update k g₀ (k g₀ + d)) g₀
          (Function.update k g₀ (k g₀ + d) g₀ + 1) = Function.update k g₀ (k g₀ + (d + 1)) := by
        rw [Function.update_idem, Function.update_self, add_assoc]
      have h := qmk_modelLink_canonTwist_succ a x hθ m (Function.update k g₀ (k g₀ + d)) hg₀
      rw [hfun, hz, smul_smul] at h
      exact ⟨z + 1, by rw [h, zpow_add_one, Units.val_mul, mul_comm (a : R)]⟩
    | pred d ih =>
      obtain ⟨z, hz⟩ := ih
      have hfun : Function.update (Function.update k g₀ (k g₀ + (-(d : ℤ) - 1))) g₀
          (Function.update k g₀ (k g₀ + (-(d : ℤ) - 1)) g₀ + 1) =
          Function.update k g₀ (k g₀ + -(d : ℤ)) := by
        rw [Function.update_idem, Function.update_self]
        congr 1
        ring
      have h := qmk_modelLink_canonTwist_succ a x hθ m
        (Function.update k g₀ (k g₀ + (-(d : ℤ) - 1))) hg₀
      rw [hfun, hz] at h
      refine ⟨z - 1, ?_⟩
      have h' := congrArg (fun v => ((a⁻¹ : Rˣ) : R) • v) h
      simp only [smul_smul, Units.inv_mul, one_smul] at h'
      rw [← h', zpow_sub_one, Units.val_mul, mul_comm ((a⁻¹ : Rˣ) : R)]
  · refine ⟨0, ?_⟩
    rw [zpow_zero, Units.val_one, one_smul]
    exact qmk_modelLink_congr a x hθ m _ _ fun g hg τ hτ => by
      rw [Function.update_of_ne fun h : g = g₀ => hg₀ (h ▸ hg)]

/-- The class of the standard link with any numbers of full twists is a power of `a` times
the class of the standard link without full twists. -/
theorem exists_zpow_smul_modelLink_canonTwist (hθ : IsStdAngles θ w) (m : Matching n)
    (k : Fin (2 * n) → ℤ) :
    ∃ z : ℤ, qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        (modelLink hθ m (isTwistAngle_canonTwists θ m k)) =
      ((a ^ z : Rˣ) : R) • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        (modelLink hθ m (isTwistAngle_canonTwists θ m 0)) := by
  classical
  have P : ∀ (s : Finset (Fin (2 * n))) (k : Fin (2 * n) → ℤ), (∀ g, g ∉ s → k g = 0) →
      ∃ z : ℤ, qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          (modelLink hθ m (isTwistAngle_canonTwists θ m k)) =
        ((a ^ z : Rˣ) : R) • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          (modelLink hθ m (isTwistAngle_canonTwists θ m 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro k hk
      have hk0 : k = 0 := funext fun g => hk g (Finset.notMem_empty g)
      subst hk0
      exact ⟨0, by rw [zpow_zero, Units.val_one, one_smul]⟩
    | insert g₀ s hg₀ ih =>
      intro k hk
      obtain ⟨z₁, h₁⟩ := ih (Function.update k g₀ 0) fun g hg => by
        by_cases h : g = g₀
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]
          exact hk g fun hmem => (Finset.mem_insert.1 hmem).elim h hg
      obtain ⟨z₂, h₂⟩ :=
        exists_zpow_smul_modelLink_update a x hθ m (Function.update k g₀ 0) g₀ (k g₀)
      have hfun : Function.update (Function.update k g₀ 0) g₀
          (Function.update k g₀ 0 g₀ + k g₀) = k := by
        rw [Function.update_idem, Function.update_self, zero_add, Function.update_eq_self]
      rw [hfun] at h₂
      exact ⟨z₂ + z₁, by rw [h₂, h₁, smul_smul, zpow_add, Units.val_mul]⟩
  exact P Finset.univ k fun g hg => absurd (Finset.mem_univ g) hg

/-- **Full twists cost powers of `a`.**  The classes of the standard links of rectangles of
one matching with any two systems of twist angles differ by a power of `a`. -/
theorem exists_zpow_smul_modelArcs (hθ : IsStdAngles θ w) (m : Matching n)
    {γ γ' : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g))
    (hγ' : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ' g)) :
    ∃ z : ℤ, qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        ⟨arcSet (modelArcs θ w m γ), isRelLink_arcSet (isRelLinkParam_modelArcs hθ m hγ)⟩ =
      ((a ^ z : Rˣ) : R) • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        ⟨arcSet (modelArcs θ w m γ'), isRelLink_arcSet (isRelLinkParam_modelArcs hθ m hγ')⟩ := by
  classical
  have key : ∀ {δ : Fin (2 * n) → ℝ → ℝ}
      (hδ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (δ g)),
      ∃ z : ℤ, qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (modelLink hθ m hδ) =
        ((a ^ z : Rˣ) : R) • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          (modelLink hθ m (isTwistAngle_canonTwists θ m 0)) := by
    intro δ hδ
    obtain ⟨z, hz⟩ := exists_zpow_smul_modelLink_canonTwist a x hθ m
      fun g => if h : g < m.1 g then (hδ g h).2.2.choose else 0
    refine ⟨z, ?_⟩
    rw [← hz]
    refine qmk_modelLink_congr a x hθ m hδ _ fun g hg τ hτ => ?_
    rw [canonTwist, Real.smoothTransition.one_of_one_le (by linarith), mul_one, dif_pos hg]
    exact (hδ g hg).2.2.choose_spec τ hτ
  obtain ⟨z, hz⟩ := key hγ
  obtain ⟨z', hz'⟩ := key hγ'
  refine ⟨z - z', ?_⟩
  change qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (modelLink hθ m hγ) =
    ((a ^ (z - z') : Rˣ) : R) •
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (modelLink hθ m hγ')
  rw [hz, hz', smul_smul, ← Units.val_mul, ← zpow_add, sub_add_cancel]

end Module

/-- **The standard tangles, and the base of the induction.**  There is one relative link
`T m` for each matching, made of `n` rectangles joined as the matching says, such that the
class of the cut of every gated family whose crossings agree with a layering is a multiple of
the class of one of them, in the quotient by the relations removing a trivial component. -/
theorem exists_standard_tangles (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    {R : Type*} [CommRing R] (a x : Rˣ) :
    ∃ T : Matching n → Directed.RelLink 𝓘(ℝ, E3) cyl (stdPts θ w),
      (∀ m, IsMatched (stdPts θ w) m.1 (T m).1) ∧
      ∀ (k : ℕ) (Ψ : Fin k → ℝ × ℝ → E3) (iW : Fin n → Fin k) (tW cW eW : Fin n → ℝ)
        (hg : IsGated σ Ψ iW tW cW eW) (D : PlaneDiagram k)
        (_ : D.IsProjectionOf (coreLink Ψ hg.band)) (H : Fin k → ℝ → ℝ)
        (_ : IsLayering iW tW cW H)
        (_ : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
          (D.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi)))),
        ∃ (m : Matching n) (r : R),
          qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
              ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩ =
            r • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x (T m) := by
  have h0 : ∀ m : Matching n, ∀ g, g < m.1 g →
      IsTwistAngle (θ g) (θ (m.1 g)) (canonTwist (θ g) (θ (m.1 g)) 0) :=
    fun m g _ => isTwistAngle_canonTwist _ _ 0
  refine ⟨fun m => ⟨arcSet (modelArcs θ w m fun g => canonTwist (θ g) (θ (m.1 g)) 0),
    isRelLink_arcSet (isRelLinkParam_modelArcs hθ m (h0 m))⟩,
    fun m => isMatched_modelArcs hθ m (h0 m), ?_⟩
  intro k Ψ iW tW cW eW hg D hD H hH hcr
  obtain ⟨Ψ₁, hg₁, e₁, hz₁, hb₁⟩ := exists_isGated_heights hθ hσ hg hD hH hcr
  obtain ⟨Ψ₃, hg₃, e₃, hz₃, hb₃, hc₃⟩ := exists_isGated_canonCore hθ hσ hg₁ hH hz₁ hb₁
  obtain ⟨Ψ₄, hg₄, e₄, hb₄, hf₄⟩ := exists_isGated_canonForm hθ hσ hg₃ hH hz₃ hb₃ hc₃
  obtain ⟨m, γ, hγ, r, hr⟩ := exists_smul_of_isCanonForm a x hθ hσ hg₄ hH hb₄ hf₄
  obtain ⟨z, hz⟩ := exists_zpow_smul_modelArcs a x hθ m hγ (h0 m)
  refine ⟨m, r * ((a ^ z : Rˣ) : R), ?_⟩
  have hcl : hg.cutClass hσ = hg₄.cutClass hσ := e₁.trans (e₃.trans e₄)
  have hq : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩ =
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
        ⟨bandSet Ψ₄ ∩ cyl, hg₄.isRelLink hσ⟩ :=
    congrArg (fun c : Directed.RelLinkClass 𝓘(ℝ, E3) cyl (stdPts θ w) =>
      (Directed.RelKauffmanSkeinModule.trivialComponentRelations
        (Manifold.Orientation.euclidean 3) cyl
        (stdPts θ w) R a x).mkQ
        ((Submodule.span R (Directed.relKauffmanRelators (Manifold.Orientation.euclidean 3) cyl
          (stdPts θ w) R a x)).mkQ (Finsupp.single c (1 : R)))) hcl
  rw [hq, hr, hz, smul_smul]

end RelKauffmanCylinder

end Skein
