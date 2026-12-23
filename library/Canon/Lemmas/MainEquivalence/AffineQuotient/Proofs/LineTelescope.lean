import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitLabels
import Canon.Lemmas.MainEquivalence.Doubled.CharacterLines
import Canon.Lemmas.MainEquivalence.Doubled.OrbitWithLine
import Canon.Lemmas.MainEquivalence.Doubled.RetractionMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UniversalLabels
import Canon.Lemmas.MainEquivalence.Reducible.ScalarRepresentations

/-!
# Functions on the kernel of a character

A group acts on a line through a character.  The points that are not zero are an open orbit, whose
stabiliser is the kernel of the character.  So functions on local systems with values in the kernel
are a telescope of labels, all of which are lines.

## Main results

* `MainEquivalence.exists_labelTelescope_of_iso`: telescopes for isomorphic labels.
* `MainEquivalence.IsOpenOrbit.exists_lineTelescope`,
  `MainEquivalence.IsOpenOrbit.exists_lineTelescope_of_iso`: the telescope.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat HopfAlgebra FDComod LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.DerivedFoundations SatakeTheory.Tori BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

namespace MainEquivalence

/-- Lines whose product is the unit object have functions with the product `1`. -/
theorem exists_functionMul_eq_η {𝒟 𝒱 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒱]
    [MonoidalCategory 𝒱] (R : 𝒟 ⥤ 𝒱) [R.Monoidal] {J l : 𝒟} (i : 𝟙_ 𝒟 ≅ l ⊗ J)
    (ξ : R.obj J ⟶ 𝟙_ 𝒱) [IsIso ξ] (ρ : R.obj l ≅ 𝟙_ 𝒱) :
    ∃ (ρ' : R.obj l ⟶ 𝟙_ 𝒱) (_ : IsIso ρ') (q : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J 1),
      R.map q ≫ functionMul R ρ' (functionPower R ξ 1) = η R := by
  have hη : IsIso (η R) := (Functor.Monoidal.εIso R).isIso_inv
  have hmul {Z Z' : 𝒟} (a : R.obj Z ⟶ 𝟙_ 𝒱) (a' : R.obj Z' ⟶ 𝟙_ 𝒱) (_ : IsIso a) (_ : IsIso a') :
      IsIso (functionMul R a a') := by
    unfold functionMul
    infer_instance
  have h₁ : IsIso (functionPower R ξ 1) :=
    functionPower_eq_functionMul (F := R) (a := ξ) 0 ▸ hmul ξ _ inferInstance
      (functionPower_zero (F := R) (a := ξ) ▸ hη)
  have := hmul ρ.hom _ inferInstance h₁
  let q : 𝟙_ 𝒟 ≅ l ⊗ tensorPow J 1 := i ≪≫ whiskerLeftIso l (ρ_ J).symm
  let t := R.map q.hom ≫ functionMul R ρ.hom (functionPower R ξ 1)
  have : IsIso t := IsIso.comp_isIso
  refine ⟨ρ.hom ≫ inv t ≫ η R, inferInstance, q.hom, ?_⟩
  rw [functionMul_comp_left, ← Category.assoc]
  exact IsIso.hom_inv_id_assoc t _

section Isomorphic

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B S : Prestack k} {g : S ⟶ localSystems X B}
  {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {Ψ₀ Ψ : 𝒟 ⥤ sheafColours B} [Ψ₀.Monoidal]
  [Ψ.Monoidal] (θ : Ψ₀ ≅ Ψ) [NatTrans.IsMonoidal θ.hom] {J l : 𝒟}
  {C A : sheafColours (localSystems X B)}

/-- Telescopes of values in isomorphic labels. -/
theorem exists_labelTelescope_of_iso
    {η₁ : (colourPullback (universalMap X B)).obj (Ψ.obj J) ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X B)))]
    {T₀ : LabelTelescope.{u} (Ψ := Ψ₀ ⋙ colourPullback (evaluationAt x B)) (J := J)
      (insertSheaf x ((colourPullback (universalMap X B)).map (θ.hom.app J) ≫ η₁))
        (ofSheafColours _) ((ofSheafColours _).obj A)}
    {β : (colourPullback g).obj A ⟶ 𝟙_ _}
    {φ₀ : ((Ψ₀ ⋙ colourPullback (evaluationAt x B)) ⋙ colourPullback g).obj l ⟶ 𝟙_ _}
    {γ : (colourPullback g).obj C ⟶ 𝟙_ _} (h : T₀.HasValues (colourPullback g) β φ₀ γ) :
    ∃ (T : LabelTelescope.{u} (Ψ := Ψ ⋙ colourPullback (evaluationAt x B)) (J := J)
        (insertSheaf x η₁) (ofSheafColours _) ((ofSheafColours _).obj A))
      (φ : ((Ψ ⋙ colourPullback (evaluationAt x B)) ⋙ colourPullback g).obj l ⟶ 𝟙_ _),
      T.HasValues (colourPullback g) β φ γ := by
  have h𝒯 (m : ℕ) (hm : m ≠ 0)
      (M : StableHomotopy (isStableCategory_qcoh (localSystems X B))) : IsIso (m • 𝟙 M) :=
    @isIso_nsmul_id k _ _ _ (inferInstanceAs (Preadditive (StableHomotopy
      (isStableCategory_qcoh (localSystems X B))))) m hm M
  let θ' := Functor.isoWhiskerRight θ (colourPullback (evaluationAt x B))
  have : NatTrans.IsMonoidal θ'.hom := inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerRight θ.hom (colourPullback (evaluationAt x B))))
  have h₂ : (colourPullback g).map (θ'.hom.app l) ≫ (colourPullback g).map (θ'.inv.app l) ≫ φ₀ =
      φ₀ := by
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact Category.id_comp φ₀
  obtain ⟨T, hT⟩ := T₀.exists_of_iso θ' h𝒯 (insertSheaf_map_comp x _ η₁).symm h h₂
  exact ⟨T, _, hT⟩

end Isomorphic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {B BP : Prestack k} {H P : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [CommRing P] [HopfAlgebra k P] [Algebra.FiniteType k P] [ConnectedSpace (PrimeSpectrum P)]
  {η₀ : classifyingPoints k H ⟶ B.obj} {ηP : classifyingPoints k P ⟶ BP.obj} {π : H →ₐc[k] P}
  {d : BP ⟶ B} {c : AffineCoaction k H (MvPolynomial Unit k)}
  {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] (K : 𝒟 ⥤ FDComod.{u, u} k H) [K.Monoidal] {J l : 𝒟}

/-- **Functions on the kernel of a character** are a telescope of lines. -/
theorem IsOpenOrbit.exists_lineTelescope (hH : HopfAlgebra.IsReductive k H)
    (hP : HopfAlgebra.IsReductive k P) (hη : IsClassifyingStack k H η₀)
    (hηP : IsClassifyingStack k P ηP) (hd : IsInducedClassifyingMap π ηP η₀ d)
    {G : _} (hG : IsRealisation η₀ G)
    -- the character
    (hv : IsOpenOrbit c (MvPolynomial.aeval 1) π (Ideal.span {.X ()})) {y : H}
    (hy : IsGroupLikeElem k y) (hc : c.coact (.X ()) = antipode k y ⊗ₜ .X ())
    (hJ : ∀ m : K.obj J, (K.obj J).coact m = m ⊗ₜ y) (hJ₁ : Module.finrank k (K.obj J) = 1)
    (hl : ∀ m : K.obj l, (K.obj l).coact m = m ⊗ₜ antipode k y)
    (hl₁ : Module.finrank k (K.obj l) = 1) (i : 𝟙_ 𝒟 ≅ l ⊗ J)
    -- the integral of the line
    {C : sheafColours (localSystems X B)}
    {η₁ : (colourPullback (universalMap X B)).obj ((K ⋙ hG.sheaves).obj J) ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη₁ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η₁)
    -- the functions on the local systems
    {A : sheafColours (localSystems X B)} {β : (colourPullback (localSystemsMap X d)).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X d) β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X B)))] :
    ∃ (T : LabelTelescope.{u} (Ψ := (K ⋙ hG.sheaves) ⋙ colourPullback (evaluationAt x B)) (J := J)
        (insertSheaf x η₁) (ofSheafColours _) ((ofSheafColours _).obj A))
      (φ : (((K ⋙ hG.sheaves) ⋙ colourPullback (evaluationAt x B)) ⋙
        colourPullback (localSystemsMap X d)).obj l ⟶ 𝟙_ _)
      (γ : (colourPullback (localSystemsMap X d)).obj C ⟶ 𝟙_ _),
      T.HasValues (colourPullback (localSystemsMap X d)) β φ γ := by
  have hπ : π y = 1 := hv.map_eq_one hy hc
  have hπ' : π (antipode k y) = 1 := by
    have h := congrArg π hy.mul_antipode_cancel
    rwa [map_mul, hπ, one_mul, map_one] at h
  let R := K ⋙ corestrict π.toCoalgHom
  obtain ⟨G', hG'⟩ := exists_isRealisation hηP
  obtain ⟨e, _⟩ := IsRealisation.exists_sheaves_iso hd hG hG'
  -- the value at the point
  let f : K.obj J ≃ₗ[k] k := .ofFinrankEq _ _ (hJ₁.trans (Module.finrank_self k).symm)
  let ξ : R.obj J ≅ 𝟙_ _ := isoOfLinearEquiv (M := R.obj J) (N := 𝟙_ _) f
    (LinearMap.ext fun m => (unitObj_coact_apply (f m)).trans (Eq.symm
      ((congrArg (f.toLinearMap.rTensor P) (coact_corestrict_of_coact π hJ m)).trans
        (congrArg (f m ⊗ₜ[k] ·) hπ))))
  obtain ⟨ρ⟩ : Nonempty (R.obj l ≅ 𝟙_ _) :=
    nonempty_iso_of_coact hl₁ (Module.finrank_self k) (fun m =>
      (coact_corestrict_of_coact π hl m).trans (congrArg (m ⊗ₜ[k] ·) hπ')) fun _ => rfl
  obtain ⟨ρ', _, q, hq⟩ := exists_functionMul_eq_η R i ξ.hom ρ
  let b : Module.Basis Unit k (K.obj J) := (Module.Basis.singleton Unit k).map f.symm
  have hb (p : Unit) : f (b p) = MvPolynomial.aeval (R := k) (1 : Unit → k) (.X p) := by
    simp [b]
  have hs (ξ' : R.obj J ⟶ 𝟙_ _) :
      ∃ s : K.obj J ⟶ K.obj J, (corestrict π.toCoalgHom).map s ≫ ξ.hom = ξ' := by
    let a : k := Hom.toLinearMap ξ' (b ())
    refine ⟨ofHom (a • LinearMap.id) ?_, hom_ext (b.ext fun p => ?_)⟩
    · rw [LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.comp_smul, LinearMap.smul_comp]
      rfl
    · change f (a • b p) = a
      rw [map_smul, hb, MvPolynomial.aeval_X, Pi.one_apply, smul_eq_mul, mul_one]
  obtain ⟨T, γ, -, hT⟩ := hv.exists_labelTelescope_of_vector x K (b := b) (w := fun _ _ => y)
    (fun p => (hJ _).trans (Fintype.sum_unique fun q => b q ⊗ₜ[k] y).symm)
    (fun p => hc.trans (Fintype.sum_unique fun q => antipode k y ⊗ₜ[k] MvPolynomial.X q).symm)
    (ξ := ξ.hom) hb hs hH hP hη hηP hd hG hG' e (r := .X ()) (by simp) hy.antipode hc
    (nonempty_iso_of_coact hl₁ (Module.finrank_self k) hl fun _ => rfl) hq hη₁ hβ
  exact ⟨T, _, γ, hT⟩

/-- Functions on the kernel of a character are a telescope of lines, for isomorphic labels. -/
theorem IsOpenOrbit.exists_lineTelescope_of_iso (hH : HopfAlgebra.IsReductive k H)
    (hP : HopfAlgebra.IsReductive k P) (hη : IsClassifyingStack k H η₀)
    (hηP : IsClassifyingStack k P ηP) (hd : IsInducedClassifyingMap π ηP η₀ d) {G : _}
    (hG : IsRealisation η₀ G)
    {Ψ : 𝒟 ⥤ sheafColours B} [Ψ.Monoidal] (θ : K ⋙ hG.sheaves ≅ Ψ) [NatTrans.IsMonoidal θ.hom]
    (hv : IsOpenOrbit c (MvPolynomial.aeval 1) π (Ideal.span {.X ()})) {y : H}
    (hy : IsGroupLikeElem k y) (hc : c.coact (.X ()) = antipode k y ⊗ₜ .X ())
    (hJ : ∀ m : K.obj J, (K.obj J).coact m = m ⊗ₜ y) (hJ₁ : Module.finrank k (K.obj J) = 1)
    (hl : ∀ m : K.obj l, (K.obj l).coact m = m ⊗ₜ antipode k y)
    (hl₁ : Module.finrank k (K.obj l) = 1) (i : 𝟙_ 𝒟 ≅ l ⊗ J)
    {C : sheafColours (localSystems X B)} {η₁ : (colourPullback (universalMap X B)).obj (Ψ.obj J) ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη₁ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η₁)
    {A : sheafColours (localSystems X B)} {β : (colourPullback (localSystemsMap X d)).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X d) β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X B)))] :
    Nonempty (LabelTelescope.{u} (Ψ := Ψ ⋙ colourPullback (evaluationAt x B)) (J := J)
      (insertSheaf x η₁) (ofSheafColours _) ((ofSheafColours _).obj A)) := by
  obtain ⟨T₀, φ, γ, hT₀⟩ := hv.exists_lineTelescope x K hH hP hη hηP hd hG hy hc hJ hJ₁ hl hl₁ i
    (η₁ := (colourPullback (universalMap X B)).map (θ.hom.app J) ≫ η₁)
    (fun N => by
      simp only [Category.assoc]
      exact (asIso ((colourPullback (universalMap X B)).map
        (θ.hom.app J))).symm.homFromEquiv.bijective.comp (hη₁ N)) hβ
  obtain ⟨T, -⟩ := exists_labelTelescope_of_iso θ hT₀
  exact ⟨T⟩

end MainEquivalence

end
