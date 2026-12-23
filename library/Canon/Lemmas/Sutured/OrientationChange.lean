/-
Signed Floer homology under a change of the orientations of the generators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Sutured.Floer

/-!
# Changing the orientations at the generators

Two coherent systems of orientations that differ, on the classes from `x` to `y`, by the sign
`f x * f y` of a function `f` on the generators give conjugate differentials, by the automorphism
that multiplies every generator `x` by `f x`; so their homologies are isomorphic.  Equivalent
systems differ in this way, which is the algebraic half of their giving the same sutured Floer
homology.

## Main definitions

* `FloerAnalysis.Orientation.DiffersAtGenerators o o' f`: the two systems differ by `f`.

## Main results

* `FloerAnalysis.Orientation.DiffersAtGenerators.signedCount_eq`: the signed counts.
* `FloerAnalysis.Orientation.DiffersAtGenerators.nonempty_signedHomology_equiv`: the homology.
* `Sutured.SurfaceFloerData.nonempty_homology_equiv_of_differsAtGenerators`: the same for the
  complex of a balanced diagram.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

/-- An automorphism that carries one endomorphism to another carries the cycles modulo the
boundaries of the one to those of the other. -/
theorem nonempty_cyclesQuotient_equiv {R C : Type*} [Ring R] [AddCommGroup C] [Module R C]
    (δ δ' : C →ₗ[R] C) (e : C ≃ₗ[R] C) (h : ∀ c, e (δ c) = δ' (e c)) :
    Nonempty ((↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ)) ≃ₗ[R]
      (↥(LinearMap.ker δ') ⧸ (LinearMap.range δ').submoduleOf (LinearMap.ker δ'))) := by
  have hk : Submodule.map (e : C →ₗ[R] C) (LinearMap.ker δ) = LinearMap.ker δ' := by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext c
    have h' := h (e.symm c)
    rw [e.apply_symm_apply] at h'
    simp [← h']
  refine ⟨Submodule.Quotient.equiv _ _ (e.ofSubmodules _ _ hk) ?_⟩
  ext ⟨c, hc⟩
  simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨z, hz⟩, ⟨w, hw⟩, hzc⟩
    have hec : e z = c := congrArg Subtype.val hzc
    refine ⟨e w, ?_⟩
    rw [← h w, hw]
    exact hec
  · rintro ⟨w, hw⟩
    have hz : δ (e.symm c) = 0 := e.injective (by
      rw [h, e.apply_symm_apply, map_zero]
      exact hc)
    refine ⟨⟨e.symm c, hz⟩, ⟨e.symm w, e.injective ?_⟩, Subtype.ext (e.apply_symm_apply c)⟩
    rw [h, e.apply_symm_apply, hw, e.apply_symm_apply]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- The systems `o` and `o'` differ by the signs `f` of the generators: on a class from `x` to `y`
the second is `f x * f y` times the first, for every path in `𝒥` and every framing. -/
def DiffersAtGenerators (o o' : CoherentOrientation 𝒥 Tα Tβ) (f : ↥(Tα ∩ Tβ) → ℤˣ) : Prop :=
  ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d),
    J ∈ 𝒥 → r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      o'.sign φ J r b = (f x * f y : ℤˣ) * o.sign φ J r b

namespace DiffersAtGenerators

variable {o o' : CoherentOrientation 𝒥 Tα Tβ} {f : ↥(Tα ∩ Tβ) → ℤˣ}

/-- A system differs from itself by the constant sign one. -/
protected theorem refl (o : CoherentOrientation 𝒥 Tα Tβ) :
    DiffersAtGenerators o o fun _ => 1 := fun _ _ _ _ _ _ _ _ _ => by simp

/-- The relation is symmetric: signs are their own inverses. -/
protected theorem symm (h : DiffersAtGenerators o o' f) : DiffersAtGenerators o' o f :=
  fun x y φ J r b hJ hr hb => by
    rw [h φ J r b hJ hr hb, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_mul]

/-- The relation composes. -/
protected theorem trans {o'' : CoherentOrientation 𝒥 Tα Tβ} {g : ↥(Tα ∩ Tβ) → ℤˣ}
    (h : DiffersAtGenerators o o' f) (h' : DiffersAtGenerators o' o'' g) :
    DiffersAtGenerators o o'' fun x => f x * g x := fun x y φ J r b hJ hr hb => by
  rw [h' φ J r b hJ hr hb, h φ J r b hJ hr hb, ← mul_assoc, ← Units.val_mul,
    mul_mul_mul_comm (g x), mul_comm (g x), mul_comm (g y)]

/-- A sign of a disk for the first system gives one for the second. -/
theorem hasDiskSign (h : DiffersAtGenerators o o' f) {x y : ↥(Tα ∩ Tβ)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(Metric.closedBall (0 : ℂ) 1, X)} {ε : ℤ} (hε : o.HasDiskSign J φ O ε) :
    o'.HasDiskSign J φ O ((f x * f y : ℤˣ) * ε) := by
  obtain ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩ := hε
  exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, h φ J r b hJ hr.1 hb⟩

/-- The signs of the orbits of disks differ by the same factor. -/
theorem diskSign_eq (h : DiffersAtGenerators o o' f) {x y : ↥(Tα ∩ Tβ)}
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (φ : WhitneyClass Tα Tβ (x : X) y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    o'.diskSign J φ O = (f x * f y : ℤˣ) * o.diskSign J φ O := by
  by_cases hε : ∃ ε, o.HasDiskSign J φ O ε
  · obtain ⟨ε, hε⟩ := hε
    rw [FloerAnalysis.Orientation.diskSign_eq o hε,
      FloerAnalysis.Orientation.diskSign_eq o' (h.hasDiskSign hε)]
  · have h' : ∀ ε, ¬ o'.HasDiskSign J φ O ε := fun ε hε' => hε ⟨_, h.symm.hasDiskSign hε'⟩
    push Not at hε
    simp [CoherentOrientation.diskSign, hε, h']

open Classical in
/-- The signed counts differ by the same factor. -/
theorem signedCount_eq (h : DiffersAtGenerators o o' f)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : ↥(Tα ∩ Tβ))
    (P : WhitneyClass Tα Tβ (x : X) y → Prop) :
    o'.signedCount J x y P = (f x * f y : ℤˣ) * o.signedCount J x y P := by
  have hd := h.diskSign_eq (x := x) (y := y) J
  rcases Int.units_eq_one_or (f x * f y) with e | e <;>
    simp only [e, Units.val_one, Units.val_neg, one_mul, neg_mul] at hd ⊢
  · simp only [CoherentOrientation.signedCount, hd]
  · simp only [CoherentOrientation.signedCount, hd, finsum_neg_distrib]
    rw [← finsum_neg_distrib]
    exact finsum_congr fun φ => by split_ifs <;> simp

/-- The differentials are conjugate, so the homologies are isomorphic. -/
theorem nonempty_signedHomology_equiv (h : DiffersAtGenerators o o' f)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (G : Set ↥(Tα ∩ Tβ)) :
    Nonempty (o.signedHomology J P G ≃ₗ[ℤ] o'.signedHomology J P G) := by
  let L : (↥G →₀ ℤ) →ₗ[ℤ] (↥G →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun x : ↥G => Finsupp.single x (f x : ℤ)
  have hL : ∀ (x : ↥G) (a : ℤ), L (Finsupp.single x a) = Finsupp.single x (a * (f x : ℤ)) := by
    intro x a
    simp [L]
  have hinv : L ∘ₗ L = LinearMap.id := Finsupp.lhom_ext fun x a => by
    rw [LinearMap.comp_apply, hL, hL, mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, mul_one, LinearMap.id_apply]
  let e : (↥G →₀ ℤ) ≃ₗ[ℤ] (↥G →₀ ℤ) := LinearEquiv.ofLinearMap L L hinv hinv
  refine nonempty_cyclesQuotient_equiv _ _ e fun c => ?_
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, map_add, map_add, hc, hc']
  | single x a =>
    have he : e (Finsupp.single x a) = Finsupp.single x (a * (f x : ℤ)) := hL x a
    rw [he]
    simp only [CoherentOrientation.signedDifferential, Finsupp.linearCombination_single,
      map_smul, mul_smul]
    refine congrArg (a • ·) ?_
    have hsum : e (∑ᶠ y : ↥G, Finsupp.single y (o.signedCount J x y (P x y))) =
        ∑ᶠ y : ↥G, e (Finsupp.single y (o.signedCount J x y (P x y))) :=
      e.toAddEquiv.map_finsum _
    rw [hsum, smul_finsum]
    refine finsum_congr fun y => ?_
    rw [show e (Finsupp.single y (o.signedCount J x y (P x y))) = _ from hL y _,
      Finsupp.smul_single, h.signedCount_eq, smul_eq_mul, ← mul_assoc, Units.val_mul,
      ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul, mul_comm]

end DiffersAtGenerators

end FloerAnalysis.Orientation

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- Two systems of orientations of a balanced diagram that differ at the generators give
isomorphic homology, for every path and every set of generators. -/
theorem SurfaceFloerData.nonempty_homology_equiv_of_differsAtGenerators
    (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) {or or' : T.Orientations}
    {f : D.Generator → ℤˣ}
    (h : FloerAnalysis.Orientation.DiffersAtGenerators or or' f) (J : T.Path)
    (G : Set D.Generator) : Nonempty (T.homology J or G ≃+ T.homology J or' G) :=
  (h.nonempty_signedHomology_equiv J.1 D.IsCounted G).map LinearEquiv.toAddEquiv

end Sutured
