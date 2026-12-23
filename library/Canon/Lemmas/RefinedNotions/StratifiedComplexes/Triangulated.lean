import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Complexes
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Constituents
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.InverseImage
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.LocallyConstant
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

/-!
# `D_{T,L}` is a triangulated subcategory

Over a noetherian ring the `(T, L)`-constructible sheaves are closed under kernels, cokernels and
extensions. So the complexes with `(T, L)`-constructible cohomology are a triangulated subcategory
of the derived category, with an induced t-structure.

## Main results

* `RefinedNotions.StratifiedComplexes.isConstructible_kernel`,
  `RefinedNotions.StratifiedComplexes.isConstructible_cokernel`,
  `RefinedNotions.StratifiedComplexes.isConstructible_extension`
* `RefinedNotions.StratifiedComplexes.isTriangulated_stratifiedConstructibleComplexes`
* `RefinedNotions.StratifiedComplexes.hasInducedTStructure_stratifiedConstructibleComplexes`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ZeroObject

namespace RefinedNotions.StratifiedComplexes

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X S : Scheme.{u}} {s : X ⟶ S}
  {T : Scheme.EtaleConstructibilityPair R s} {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}

/-- Iterated extensions of the sheaves `L` on a stratum are locally constant. -/
theorem isLocallyConstantFinite_of_isIteratedExtension {t : T.ι}
    {G : Sheaf (T.stratum t).smallEtaleTopology (ModuleCat.{u} R)}
    (hG : ObjectProperty.IsIteratedExtension (fun G => ∃ l, Nonempty (G ≅ T.sheaf t l)) G) :
    G.IsLocallyConstantFinite := by
  induction hG with
  | zero h => exact isLocallyConstantFinite_of_isZero h
  | extension S hS _ h₃ ih =>
    obtain ⟨l, ⟨e⟩⟩ := h₃
    exact isLocallyConstantFinite_extension hS ih
      (isLocallyConstantFinite_of_iso e (T.isLocallyConstant t l))

/-- A sheaf is `(T, L)`-constructible exactly when its inverse images on the strata are iterated
extensions of the sheaves `L`. -/
theorem isConstructible_iff_isIteratedExtension : T.IsConstructible F ↔
    ∀ t, ObjectProperty.IsIteratedExtension (fun G => ∃ l, Nonempty (G ≅ T.sheaf t l))
      ((pull R (T.incl t)).obj F) :=
  (isConstructible_iff R).trans (forall_congr' fun _ =>
    ⟨fun h => h.2, fun h => ⟨isLocallyConstantFinite_of_isIteratedExtension h, h⟩⟩)

/-- The kernel of a map of `(T, L)`-constructible sheaves is `(T, L)`-constructible. -/
theorem isConstructible_kernel (f : F ⟶ G) (hF : T.IsConstructible F) (hG : T.IsConstructible G) :
    T.IsConstructible (kernel f) := by
  rw [isConstructible_iff] at hF hG ⊢
  intro t
  have e := PreservesKernel.iso (pull R (T.incl t)) f
  have h := isLocallyConstantFinite_kernel ((pull R (T.incl t)).map f) (hF t).1 (hG t).1
  exact ⟨isLocallyConstantFinite_of_iso e h, isIteratedExtension_of_iso e.symm
    (isIteratedExtension_of_mono (hL := T.isLocallyConstant t)
      (fun _ _ f => isLocallyConstantFinite_kernel f)
      (fun _ _ f => isLocallyConstantFinite_cokernel f)
      (T.simple t) (hF t).2 h (kernel.ι _))⟩

/-- The cokernel of a map of `(T, L)`-constructible sheaves is `(T, L)`-constructible. -/
theorem isConstructible_cokernel (f : F ⟶ G) (hF : T.IsConstructible F)
    (hG : T.IsConstructible G) : T.IsConstructible (cokernel f) := by
  rw [isConstructible_iff] at hF hG ⊢
  intro t
  have e := PreservesCokernel.iso (pull R (T.incl t)) f
  have h := isLocallyConstantFinite_cokernel ((pull R (T.incl t)).map f) (hF t).1 (hG t).1
  exact ⟨isLocallyConstantFinite_of_iso e h, isIteratedExtension_of_iso e.symm
    (isIteratedExtension_of_epi (hL := T.isLocallyConstant t)
      (fun _ _ f => isLocallyConstantFinite_kernel f)
      (fun _ _ f => isLocallyConstantFinite_cokernel f) (T.simple t)
      (fun _ => isLocallyConstantFinite_of_isIteratedExtension) (hG t).2 h (cokernel.π _))⟩

/-- An extension of `(T, L)`-constructible sheaves is `(T, L)`-constructible. -/
theorem isConstructible_extension {S : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))}
    (hS : S.ShortExact) (h₁ : T.IsConstructible S.X₁) (h₃ : T.IsConstructible S.X₃) :
    T.IsConstructible S.X₂ :=
  isConstructible_iff_isIteratedExtension.2 fun t =>
    isIteratedExtension_of_shortExact (isConstructible_iff_isIteratedExtension.1 h₃ t)
      (hS.map_of_exact (pull R (T.incl t))) (isConstructible_iff_isIteratedExtension.1 h₁ t)
      (Iso.refl _)

/-- The middle term of an exact sequence of five sheaves is `(T, L)`-constructible if the others
are. -/
theorem isConstructible_of_exact {A B E D D' : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}
    {a : A ⟶ B} {b : B ⟶ E} {c : E ⟶ D} {d : D ⟶ D'} {w₁ : a ≫ b = 0} {w₂ : b ≫ c = 0}
    {w₃ : c ≫ d = 0} (h₁ : (ShortComplex.mk a b w₁).Exact) (h₂ : (ShortComplex.mk b c w₂).Exact)
    (h₃ : (ShortComplex.mk c d w₃).Exact) (hA : T.IsConstructible A) (hB : T.IsConstructible B)
    (hD : T.IsConstructible D) (hD' : T.IsConstructible D') : T.IsConstructible E :=
  have : ObjectProperty.IsClosedUnderIsomorphisms
    fun F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R) => T.IsConstructible F :=
      ⟨fun e h => isConstructible_of_iso e.symm h⟩
  prop_of_exact (P := fun F => T.IsConstructible F) (fun _ _ f => isConstructible_kernel f)
    (fun _ _ f => isConstructible_cokernel f) (fun _ hS => isConstructible_extension hS) h₁ h₂ h₃
    hA hB hD hD'

variable [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R))]

/-- `D_{T,L}` is a triangulated subcategory of the derived category. -/
instance isTriangulated_stratifiedConstructibleComplexes :
    (Scheme.stratifiedConstructibleComplexes T).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, ObjectProperty.prop_zero _, fun i =>
    isConstructible_of_isZero T ((DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _))⟩
  toIsTriangulatedClosed₂ := .mk' fun Δ hΔ h₁ h₃ =>
    ⟨ObjectProperty.ext_of_isTriangulatedClosed₂ _ Δ hΔ h₁.1 h₃.1, fun i =>
      isConstructible_of_exact (DerivedCategory.HomologySequence.exact₁ Δ hΔ (i - 1) i)
        (DerivedCategory.HomologySequence.exact₂ Δ hΔ i)
        (DerivedCategory.HomologySequence.exact₃ Δ hΔ i (i + 1))
        (h₃.2 (i - 1)) (h₁.2 i) (h₃.2 i) (h₁.2 (i + 1))⟩

/-- The truncations of the complexes of `D_{T,L}` lie in `D_{T,L}`. -/
instance hasInducedTStructure_stratifiedConstructibleComplexes :
    (Scheme.stratifiedConstructibleComplexes T).HasInducedTStructure
      DerivedCategory.TStructure.t where
  exists_triangle_zero_one K hK := by
    obtain ⟨A, B, hA, hB, f, g, h, hΔ, hA', hB'⟩ :=
      ObjectProperty.HasInducedTStructure.exists_triangle_zero_one
        (t := DerivedCategory.TStructure.t) K hK.1
    rw [ObjectProperty.isoClosure_eq_self] at hA' hB'
    have : A.IsLE 0 := hA
    have : B.IsGE 1 := hB
    have hA₀ : Scheme.stratifiedConstructibleComplexes T A := ⟨hA', fun i => by
      by_cases hi : 0 < i
      · exact isConstructible_of_isZero T (DerivedCategory.isZero_of_isLE A 0 i hi)
      exact isConstructible_of_exact (DerivedCategory.HomologySequence.exact₃ _ hΔ (i - 1) i)
        (DerivedCategory.HomologySequence.exact₁ _ hΔ (i - 1) i)
        (DerivedCategory.HomologySequence.exact₂ _ hΔ i) (hK.2 (i - 1))
        (isConstructible_of_isZero T (DerivedCategory.isZero_of_isGE B 1 _ (by lia))) (hK.2 i)
        (isConstructible_of_isZero T (DerivedCategory.isZero_of_isGE B 1 _ (by lia)))⟩
    exact ⟨A, B, hA, hB, f, g, h, hΔ, ObjectProperty.le_isoClosure _ _ hA₀,
      ObjectProperty.le_isoClosure _ _ (ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hΔ hA₀ hK)⟩

end RefinedNotions.StratifiedComplexes
