import Canon.Lemmas.MainEquivalence.Doubled.Proofs.WeightZero
import Canon.Lemmas.MainEquivalence.Doubled.UnipotentTransformations
import Canon.Lemmas.MainEquivalence.Doubled.ValueExchange

/-!
# The exchange of values at local systems

Let `M` be a subgroup of `G` with two homomorphisms to a group `G'` that have a common section, and
`s` an automorphism of `M` that exchanges them and is conjugation by an element `w` of `G`.  If `w`
is conjugate to a value of a central one-parameter group of `M`, by an element that commutes with
the section, then the values at the local systems of `G'` that come from the first homomorphism are
those that come from the second one.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_toDirectImage_eq`: the exchange of values.
-/

universe u

open CategoryTheory Limits Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement HopfAlgebra PositiveGradedBialgebra
  _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  {L : Over (animatedAlgebras k) ⥤ Prestack k} {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _}
  (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A)) (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]
  {H A B : Type u} [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] {ι : H →ₐc[k] B} {s : B →ₐc[k] B} {δ : B →ₐc[k] A}
  {w g : H →ₐ[k] k} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {q₁ q₂ : A →ₐc[k] B}

include hη

/-- **The exchange of values.**  Let `V` be a homological functor on the sheaves on the local
systems of `G` for which colours of weights other than zero of `M` have no values.  Then the values
at the inverse images of `N` along both homomorphisms have the same images at the direct image. -/
theorem exists_map_toDirectImage_eq (x : point k ⟶ schemeDeRham X) (hζ : IsCentralCocharacter ζ)
    (p : AddMonoidAlgebra k ℤ →ₐ[k] k)
    (hz : (BialgHom.id k B).comp (pointConjugationHom (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ))) =
      BialgHom.id k B)
    (hs : ι.comp (pointConjugationHom w) = s.comp ι)
    (hw : (p.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ)).comp
      ((ι.comp (pointConjugationHom g) : H →ₐc[k] B) : H →ₐ[k] B) = w)
    (hg : (δ.comp ι).comp (pointConjugationHom g) = δ.comp ι) (hδ : δ.comp s = δ)
    (h₁ : systemMap X L δ ≫ systemMap X L q₁ = 𝟙 _) (h₂ : systemMap X L δ ≫ systemMap X L q₂ = 𝟙 _)
    (h₁₂ : s.comp q₁ = q₂) (h₂₁ : s.comp q₂ = q₁)
    (hgen : ∀ N : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L B))),
      ObjectProperty.localizingClosure.{u} (fun E => ∃ d, IsWeightColour X
        (η.app (classifyingPoints k B)) ζ d E) N)
    {R : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L B))) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L H)))}
    (a : inverseImage (systemMap X L ι) ⊣ R)
    {T : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L A))) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L B)))}
    (b : inverseImage (systemMap X L δ) ⊣ T)
    (V : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L H))) ⥤
      ModuleCat.{u + 1} k) [(R ⋙ V).IsHomological]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) (R ⋙ V)]
    (hW : ∀ d ≠ 0, ∀ E, IsWeightColour X (η.app (classifyingPoints k B)) ζ d E →
      ∀ j : ℤ, IsZero (V.obj (R.obj (E⟦j⟧))))
    (N : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L A))))
    (v : V.obj (R.obj ((inverseImage (systemMap X L q₁)).obj N))) :
    ∃ v' : V.obj (R.obj ((inverseImage (systemMap X L q₂)).obj N)),
      V.map (R.map (toDirectImage (Φ := qcohHo) b h₂ N)) v' =
        V.map (R.map (toDirectImage (Φ := qcohHo) b h₁ N)) v := by
  obtain ⟨α, hα, key⟩ := exists_systemExchange hη X hs hz hw hg hδ a b
  let C := StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L B)))
  let α' : 𝟭 C ⟶ 𝟭 C := α
  have hα₁ {E : C} (hE : IsWeightColour X (η.app (classifyingPoints k B)) ζ 0 E) (j : ℤ) :
      α'.app (E⟦j⟧) = 𝟙 (E⟦j⟧) :=
    (hE.isConstant hη X x hζ p hz j).app_eq_id ((localSystemsMap_map_comp X
      (ι₀_classifyingHomotopy _ hz)).trans (localSystemsMap_map_id X _)) (hα _)
  have hu := Triangulated.maxGenEigenspace_eq_top (V := R ⋙ V) (α := α') (hgen (T.obj N)) (by
    rintro E ⟨d, hE⟩ j
    obtain rfl | hd := eq_or_ne d 0
    exacts [.inl (hα₁ hE j), .inr (hW d hd E hE j)])
  obtain ⟨g', hg'⟩ := key N
  exact exists_map_eq_of_exchange V g'
    (hg' _ _ h₁ h₂ (localSystemsMap_map_comp X
      ((classifyingPointsMap_comp q₁ s).trans (congrArg classifyingPointsMap h₁₂))))
    (hg' _ _ h₂ h₁ (localSystemsMap_map_comp X
      ((classifyingPointsMap_comp q₂ s).trans (congrArg classifyingPointsMap h₂₁)))) hu v

end SatakeTheory.MainEquivalence

end
