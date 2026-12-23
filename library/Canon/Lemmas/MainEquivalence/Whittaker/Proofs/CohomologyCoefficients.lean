import Canon.Lemmas.MainEquivalence.TStructure.HomologicalCohomology
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.ExactCoefficient

/-!
# Coefficients of the cohomology of eigenobjects

Let `V` be an endofunctor of half-twisted crystals such that the coefficients at some changed bundle
are exact, also after `V`. Then the coefficients that vanish with these do not see the difference
between `V` of the cohomology of a crystal and the cohomology of its image under `V`. If a crystal
`N` is a summand of `V N`, then a coefficient of its cohomology that is not zero gives one of the
image under `V`.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.not_isZero_homology_of_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor Triangulated

namespace SatakeTheory.MainEquivalence.RegluedRoot

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {C : DiscCover X} {P : OffPoint (hopfGroup k H) C} [Algebra.Smooth k P.algebra]
  {R : CommAlgCat.{u} k} {f : P.algebra ⟶ R} {g : C.meet.obj (.op R) ⟶ hopfGroup k H}
  {c : RegluedRoot L P f g} [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] {ψ : R}
  {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))} {a : ℤ}
  {V : StableHomotopy (isStableCategory_halfTwisted L) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} [V.CommShift ℤ] [V.IsTriangulated]

/-- **Coefficients of the cohomology** of crystals that are summands of their images under `V`. -/
theorem not_isZero_homology_of_iso
    (hc : IsTExact t DerivedCategory.TStructure.t (c.coefficient ψ ⋙ shiftFunctor _ a))
    (hV : IsTExact t DerivedCategory.TStructure.t (V ⋙ c.coefficient ψ ⋙ shiftFunctor _ a))
    {w : (squareRootGerbe L).obj} [Algebra.Smooth k ((squareRootGerbe L).p.obj w)] {S : Type u}
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] {f' : S →ₐ[k] (squareRootGerbe L).p.obj w}
    {ψ' : (squareRootGerbe L).p.obj w}
    {A A' : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    (i : ofHalfTwisted L ⋙ Joint.coefficient w f' ψ' ≅ A)
    (h₀ : ∀ T, IsZero ((c.coefficient ψ).obj T) → IsZero (A.obj T)) {d d' : ℤ}
    (e : ∀ T, Nonempty ((A.obj (V.obj T))⟦d⟧ ≅ (A'.obj T)⟦d'⟧))
    {N : StableHomotopy (isStableCategory_halfTwisted L)} (ρ : Retract N (V.obj N)) {j m : ℤ}
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor _ m).obj
      (A.obj ((t.truncGELE j j).obj N)))) :
    ¬ IsZero ((DerivedCategory.homologyFunctor _ (m + (d' - d))).obj
      (A'.obj ((t.truncGELE j j).obj N))) := by
  obtain ⟨K, _, hK⟩ := Joint.exists_isHomological_coefficient c.point (f ≫ c.hom.map).hom
    (c.hom.map.hom ψ)
  obtain ⟨G, _, hG⟩ := Joint.exists_isHomological_coefficient w f' ψ'
  have hK' (F) (m : ℤ) : IsZero ((ofHalfTwisted L ⋙ K).obj (F⟦m⟧)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ m).obj ((c.coefficient ψ).obj F)) :=
    (K.mapIso (((ofHalfTwisted L).commShiftIso m).app F)).isZero_iff.trans (hK _ m)
  let B := ofHalfTwisted L ⋙ shiftFunctor _ m ⋙ G
  have := isHomological_shift G m
  have hB (T) : IsZero (B.obj T) ↔ IsZero ((DerivedCategory.homologyFunctor _ m).obj (A.obj T)) :=
    (hG ((ofHalfTwisted L).obj T) m).trans
      ((DerivedCategory.homologyFunctor _ m).mapIso (i.app T)).isZero_iff
  have h₁ := isLE_isGE_coefficient (V := 𝟭 _) (c := c) (ψ := ψ) ⟨hc.isLE, hc.isGE⟩
  have h₂ := isLE_isGE_coefficient hV
  obtain ⟨u⟩ := nonempty_iso_truncGELE_of_isHomological (t := t) (H := ofHalfTwisted L ⋙ K) (a := a)
    (V := V)
    (fun F n m hF h => (hK' F m).2 (by
      have : ((c.coefficient ψ).obj F).IsLE (n + a) := (h₁ F n).1 hF
      exact DerivedCategory.isZero_of_isLE _ (n + a) m h))
    (fun F n m hF h => (hK' F m).2 (by
      have : ((c.coefficient ψ).obj F).IsGE (n + a) := (h₁ F n).2 hF
      exact DerivedCategory.isZero_of_isGE _ (n + a) m h))
    (fun F n m hF h => (hK' _ m).2 (by
      have := (h₂ F n).1 hF
      exact DerivedCategory.isZero_of_isLE _ (n + a) m h))
    (fun F n m hF h => (hK' _ m).2 (by
      have := (h₂ F n).2 hF
      exact DerivedCategory.isZero_of_isGE _ (n + a) m h)) B
    (fun T hT => (hB T).2 ((DerivedCategory.homologyFunctor _ m).map_isZero (h₀ T
      (DerivedCategory.isZero_of_homology fun m => (hK' _ m).1 (hT m))))) N j
  let M := (t.truncGELE j j).obj N
  have h₃ : ¬ IsZero (B.obj (V.obj M)) := fun h' => h ((hB _).1
    (.of_mono (ρ.map ((t.truncGELE j j) ⋙ B)).i (h'.of_iso u.symm)))
  rw [hB] at h₃
  obtain ⟨e⟩ := e M
  refine fun h' => h₃ (h'.of_iso ?_)
  exact ((DerivedCategory.homologyFunctor _ 0).shiftIso d (m - d) m (by lia)).symm.app
      (A.obj (V.obj M)) ≪≫ (DerivedCategory.homologyFunctor _ (m - d)).mapIso e ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso d' (m - d) (m + (d' - d)) (by lia)).app
      (A'.obj M)

end SatakeTheory.MainEquivalence.RegluedRoot

end
