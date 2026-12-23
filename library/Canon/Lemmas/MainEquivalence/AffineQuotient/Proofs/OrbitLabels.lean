import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.DenseOrbitPart
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Existence
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitLinearFunctions
import Canon.Lemmas.MainEquivalence.AffineQuotient.SemiInvariantVectors
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.LabelledOpenPart
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.IsomorphicLabels

/-!
# Functions on an open orbit as a telescope of labels

A reductive group acts on a representation with an open orbit, whose stabiliser is reductive and
whose complement has one equation.  Local systems with values in the stabiliser are local systems of
the group with a section of the representation that lies in the orbit.  So the functions on them are
a telescope of products of labels, which are representations of the group.

## Main results

* `MainEquivalence.map_comp_functionMul_eq_id`: vectors with the value `1`.
* `MainEquivalence.IsOpenOrbit.exists_labelTelescope_of_vector`: the telescope, for labels that map
  to representations, and a vector.
* `MainEquivalence.IsOpenOrbit.exists_labelTelescope`: the telescope.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat HopfAlgebra FDComod LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  SatakeTheory.DerivedFoundations SatakeTheory.Tori BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

namespace MainEquivalence

section Values

variable {𝒟 𝒱 𝒲 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒱] [MonoidalCategory 𝒱]
  [Category* 𝒲] [MonoidalCategory 𝒲] {A : 𝒟 ⥤ 𝒲} [A.Monoidal] {R : 𝒟 ⥤ 𝒱} [R.Monoidal] {Ψ : 𝒱 ⥤ 𝒲}
  [Ψ.Monoidal] (e : A ⟶ R ⋙ Ψ) [NatTrans.IsMonoidal e] {l J : 𝒟}

/-- Vectors with the value `1`, after a monoidal functor. -/
theorem map_comp_functionMul_eq_id {ρ : R.obj l ⟶ 𝟙_ 𝒱} {ξ : R.obj J ⟶ 𝟙_ 𝒱} {n : ℕ}
    {q : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n} (h : R.map q ≫ functionMul R ρ (functionPower R ξ n) = η R) :
    ε A ≫ A.map q ≫ functionMul A (e.app l ≫ Ψ.map ρ ≫ η Ψ)
      (functionPower A (e.app J ≫ Ψ.map ξ ≫ η Ψ) n) = 𝟙 _ := by
  have h₁ : functionMul (R ⋙ Ψ) (Ψ.map ρ ≫ η Ψ) (functionPower (R ⋙ Ψ) (Ψ.map ξ ≫ η Ψ) n) =
      Ψ.map (functionMul R ρ (functionPower R ξ n)) ≫ η Ψ := by
    rw [functionPower_comp, ← vectorMul_eq_functionMul, ← vectorMul_comp, ← map_vectorMul,
      vectorMul_eq_functionMul]
  have h₂ : ε A ≫ e.app _ = ε (R ⋙ Ψ) := NatTrans.IsMonoidal.unit
  have h₃ := e.naturality q
  rw [app_comp_functionPower, ← vectorMul_eq_functionMul, ← app_comp_vectorMul,
    vectorMul_eq_functionMul, reassoc_of% h₃, reassoc_of% h₂, h₁]
  change ε (R ⋙ Ψ) ≫ Ψ.map (R.map q) ≫ Ψ.map _ ≫ η Ψ = _
  rw [← Ψ.map_comp_assoc, h]
  exact Functor.Monoidal.ε_η (R ⋙ Ψ)

/-- Vectors with the value `1`, for isomorphic functors. -/
theorem map_comp_functionMul_of_natTrans {R' : 𝒟 ⥤ 𝒱} [R'.Monoidal] (θ : R' ⟶ R)
    [NatTrans.IsMonoidal θ] {ρ : R.obj l ⟶ 𝟙_ 𝒱} {ξ : R.obj J ⟶ 𝟙_ 𝒱} {n : ℕ}
    {q : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n} (h : R.map q ≫ functionMul R ρ (functionPower R ξ n) = η R)
    {ρ' : R'.obj l ⟶ 𝟙_ 𝒱} (hρ : θ.app l ≫ ρ = ρ') {ξ' : R'.obj J ⟶ 𝟙_ 𝒱}
    (hξ : θ.app J ≫ ξ = ξ') : R'.map q ≫ functionMul R' ρ' (functionPower R' ξ' n) = η R' := by
  have h₁ := θ.naturality q
  have h₂ : ε R' ≫ θ.app _ = ε R := NatTrans.IsMonoidal.unit
  rw [← hρ, ← hξ, app_comp_functionPower, ← vectorMul_eq_functionMul, ← app_comp_vectorMul,
    vectorMul_eq_functionMul, reassoc_of% h₁, h, ← cancel_epi (ε R'), reassoc_of% h₂]
  simp

end Values

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {B BP : Prestack k} {H P : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [CommRing P] [HopfAlgebra k P] [Algebra.FiniteType k P] [ConnectedSpace (PrimeSpectrum P)]
  {η₀ : classifyingPoints k H ⟶ B.obj} {ηP : classifyingPoints k P ⟶ BP.obj} {π : H →ₐc[k] P}
  {d : BP ⟶ B} {I : Type} [Fintype I] {c : AffineCoaction k H (MvPolynomial I k)}
  {v : MvPolynomial I k →ₐ[k] k}

section Labels

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] (K : 𝒟 ⥤ FDComod.{u, u} k H) [K.Monoidal]
  {J l : 𝒟} {b : Module.Basis I k (K.obj J)} {w : I → I → H}
  (hb : ∀ p, (K.obj J).coact (b p) = ∑ q, b q ⊗ₜ w q p)
  (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
  {ξ : (K ⋙ corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _}
  (hξ : ∀ p, (Hom.toLinearMap ξ (b p) : k) = v (.X p))
  (hJ : ∀ ξ' : (K ⋙ corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _,
    ∃ s : K.obj J ⟶ K.obj J, (corestrict π.toCoalgHom).map s ≫ ξ = ξ')

include hb hc hξ hJ

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap in
/-- **Functions on an open orbit of a representation** are a telescope of products with integrals of
linear functions, for labels that map to representations. -/
theorem IsOpenOrbit.exists_labelTelescope_of_vector (hH : HopfAlgebra.IsReductive k H)
    (hP : HopfAlgebra.IsReductive k P) (hη : IsClassifyingStack k H η₀)
    (hηP : IsClassifyingStack k P ηP) (hd : IsInducedClassifyingMap π ηP η₀ d)
    {G : _} (hG : IsRealisation η₀ G) {G' : _} (hG' : IsRealisation ηP G')
    (e : hG.sheaves ⋙ colourPullback d ≅ corestrict π.toCoalgHom ⋙ hG'.sheaves)
    [NatTrans.IsMonoidal e.hom]
    -- the orbit
    {r : MvPolynomial I k} (hr : v r ≠ 0) (hv : IsOpenOrbit c v π (Ideal.span {r})) {χ : H}
    (hχ : IsGroupLikeElem k χ) (hχ' : c.coact r = χ ⊗ₜ r)
    (hl : Nonempty (K.obj l ≅ characterComodule χ hχ))
    {ρ : (K ⋙ corestrict π.toCoalgHom).obj l ⟶ 𝟙_ _} [IsIso ρ] {n : ℕ}
    {q : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n}
    (hq : (K ⋙ corestrict π.toCoalgHom).map q ≫
      functionMul _ ρ (functionPower (K ⋙ corestrict π.toCoalgHom) ξ n) = η _)
    -- the integral of the linear functions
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
      (γ : (colourPullback (localSystemsMap X d)).obj C ⟶ 𝟙_ _),
      (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map η₁ ≫
          restrictFunctions (prod.map_fst (localSystemsMap X d) (𝟙 (schemeDeRham X))).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X d).symm
          (e.hom.app (K.obj J) ≫ hG'.sheaves.map ξ ≫ η hG'.sheaves) ∧
      T.HasValues (colourPullback (localSystemsMap X d)) β (l := l)
        (restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm
          (e.hom.app (K.obj l) ≫ hG'.sheaves.map ρ ≫ η hG'.sheaves)) γ := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k P := hP.1
  obtain ⟨Z, f, ζ, h⟩ := exists_isAffineQuotient hη c
  obtain ⟨ν, hν⟩ := hP.exists_isNormalizedIntegral
  obtain ⟨K', S, hS, t, hK, hSK, ht, htf, hga, hdense, hline⟩ :=
    hv.exists_densePart (hm := hm) hH hη hηP hχ hχ' hν hd h
  have hgf : (t ≫ subprestackMap Z hS) ≫ f = d := (Category.assoc _ _ _).trans htf
  have hr₀ : Ideal.span {r} ≠ ⊥ := fun h₀ => hr (by rw [Ideal.span_singleton_eq_bot.1 h₀, map_zero])
  have hinj {V : FDComod.{u, u} k H} {E : ColoursQCoh hm B}
      (hE : IsRepresentationClass η₀ (degreeZero V) (toSkeleton E))
      (κ κ' : 𝟙_ (ColoursQCoh hm Z) ⟶ (pullbackColourMap hm f).obj E)
      (hκ : (pullbackColourMap hm (t ≫ subprestackMap Z hS)).map κ =
        (pullbackColourMap hm (t ≫ subprestackMap Z hS)).map κ') : κ = κ' :=
    sub_eq_zero.1 (hdense hE (κ - κ') (by rw [Functor.map_sub, hκ, sub_self]))
  obtain ⟨α, a, hα, ⟨ha⟩, hα'⟩ := h.exists_linearFunctions hb hc hξ hJ
    (hv.injective_orbitMap hr₀) hv.comp_orbitMap hH hη hG hG' e hgf hinj
  -- sections of the line that split on the orbit are not zero
  obtain ⟨s, -⟩ := exists_isTrivialTorsorPoint k P (isEquivalence_toAnimated k) ηP
  have hκ (κ : 𝟙_ (ColoursQCoh hm Z) ⟶ (pullbackColourMap hm f).obj (hG.sheaves.obj (K.obj l)))
      (h₁ : IsIso ((pullbackColourMap hm (t ≫ subprestackMap Z hS)).map κ)) : κ ≠ 0 := fun h₀ => by
    let F := pullbackColourMap hm (t ≫ subprestackMap Z hS) ⋙ pullbackColourMap hm s
    have : IsIso (F.map κ) := Functor.map_isIso (pullbackColourMap hm s) _
    exact id_tensorUnit_ne_zero ((IsZero.iff_id_eq_zero _).1 ((IsZero.of_mono_eq_zero (F.map κ)
      (by rw [h₀, Functor.map_zero])).of_iso (Functor.Monoidal.εIso F)))
  have hl' : toSkeleton (hG.sheaves.obj (K.obj l)) =
      toSkeleton (hG.sheaves.obj (characterComodule χ hχ)) :=
    Quotient.sound (hl.map hG.sheaves.mapIso)
  let e' : (K ⋙ hG.sheaves) ⋙ colourPullback d ⟶
      (K ⋙ corestrict π.toCoalgHom) ⋙ hG'.sheaves :=
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft K e.hom ≫ (Functor.associator _ _ _).inv
  have he' (D : 𝒟) : e'.app D = e.hom.app (K.obj D) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have hq' := map_comp_functionMul_eq_id e' hq
  rw [he', he'] at hq'
  exact exists_labelTelescope_integral x hH hη h.leftFibrations_points (h.isAffineMorphism hη)
    h.isUniversalMapTo.2.1 (Ψ := K ⋙ hG.sheaves) ⟨fun i : ULift.{u} I => a i.down,
      ⟨Cofan.isColimitEquivOfEquiv Equiv.ulift _ ha⟩, hα'.reindex Equiv.ulift⟩ hK hS hSK ht rfl hga
    hgf (mem_bundleClasses_of_isRepresentationClass hη (hG.isRepresentationClass_sheaves _))
    (fun κ h₁ => hline (hl' ▸ hG.isRepresentationClass_sheaves _) κ (hκ κ h₁)) hα q
    hq' hη₁ hβ

end Labels

section Representations

variable {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}
  (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
  (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
  {ξ : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _} (hξ : ∀ p, (Hom.toLinearMap ξ (b p) : k) = v (.X p))
  (hJ : ∀ ξ' : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _,
    ∃ s : J ⟶ J, (corestrict π.toCoalgHom).map s ≫ ξ = ξ')

include hb hc hξ hJ

/-- **Functions on an open orbit of a representation** are a telescope of products with integrals of
linear functions. -/
theorem IsOpenOrbit.exists_labelTelescope (hH : HopfAlgebra.IsReductive k H)
    (hP : HopfAlgebra.IsReductive k P) (hη : IsClassifyingStack k H η₀)
    (hηP : IsClassifyingStack k P ηP) (hd : IsInducedClassifyingMap π ηP η₀ d)
    {G : _} (hG : IsRealisation η₀ G) {G' : _} (hG' : IsRealisation ηP G')
    (e : hG.sheaves ⋙ colourPullback d ≅ corestrict π.toCoalgHom ⋙ hG'.sheaves)
    [NatTrans.IsMonoidal e.hom]
    -- the orbit
    {r : MvPolynomial I k} {n : ℕ} (hr : r.IsHomogeneous n) (hr₁ : v r = 1)
    (hv : IsOpenOrbit c v π (Ideal.span {r})) {χ : H} (hχ : IsGroupLikeElem k χ)
    (hχ' : c.coact r = χ ⊗ₜ r)
    (ρ : (corestrict π.toCoalgHom).obj (characterComodule χ hχ) ⟶ 𝟙_ _) [IsIso ρ]
    -- the integral of the linear functions
    {C : sheafColours (localSystems X B)}
    {η₁ : (colourPullback (universalMap X B)).obj (hG.sheaves.obj J) ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη₁ : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η₁)
    -- the functions on the local systems
    {A : sheafColours (localSystems X B)} {β : (colourPullback (localSystemsMap X d)).obj A ⟶ 𝟙_ _}
    (hβ : IsDirectImage (localSystemsMap X d) β)
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X B)))] :
    ∃ (T : LabelTelescope.{u} (Ψ := hG.sheaves ⋙ colourPullback (evaluationAt x B)) (J := J)
        (insertSheaf x η₁) (ofSheafColours _) ((ofSheafColours _).obj A))
      (γ : (colourPullback (localSystemsMap X d)).obj C ⟶ 𝟙_ _),
      (colourPullback (prod.map (localSystemsMap X d) (𝟙 _))).map η₁ ≫
          restrictFunctions (prod.map_fst (localSystemsMap X d) (𝟙 (schemeDeRham X))).symm γ =
        restrictFunctions (prodMap_localSystemsMap_universal X d).symm
          (e.hom.app J ≫ hG'.sheaves.map ξ ≫ η hG'.sheaves) ∧
      T.HasValues (colourPullback (localSystemsMap X d)) β (l := characterComodule χ hχ)
        (restrictFunctions (localSystemsMap_comp_evaluationAt x d).symm
          (e.hom.app _ ≫ hG'.sheaves.map ρ ≫ η hG'.sheaves)) γ := by
  obtain ⟨q, hq⟩ := exists_hom_tensorPow_of_isHomogeneous hb hc hξ hr hH.isActSemisimple hr₁ hχ'
    (one_mul χ) (L₁ := 𝟙_ _) (L₂ := characterComodule χ hχ) (fun y => rfl) (fun y => rfl) (η _) ρ
  obtain ⟨T₀, γ, hγ, hT₀⟩ := hv.exists_labelTelescope_of_vector x (𝟭 _) (J := J)
    (l := characterComodule χ hχ) (ξ := ξ) (ρ := ρ) (η₁ := η₁) hb hc hξ hJ hH hP hη hηP hd
    hG hG' e (hr₁.trans_ne one_ne_zero) hχ hχ' ⟨Iso.refl _⟩ (map_comp_functionMul_of_natTrans
      (Functor.leftUnitor _).hom hq (Category.id_comp _) (Category.id_comp _)) hη₁ hβ
  have h𝒯 (m : ℕ) (hm : m ≠ 0) (M : StableHomotopy (isStableCategory_qcoh (localSystems X B))) :
      IsIso (m • 𝟙 M) :=
    @isIso_nsmul_id k _ _ _ (inferInstanceAs (Preadditive (StableHomotopy
      (isStableCategory_qcoh (localSystems X B))))) m hm M
  let θ := Functor.isoWhiskerRight (Functor.leftUnitor hG.sheaves)
    (colourPullback (evaluationAt x B))
  have hθ (V : FDComod.{u, u} k H) : θ.hom.app V = 𝟙 _ :=
    (colourPullback (evaluationAt x B)).map_id _
  have : NatTrans.IsMonoidal θ.hom := inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight
    (Functor.leftUnitor hG.sheaves).hom (colourPullback (evaluationAt x B))))
  obtain ⟨T, hT⟩ := T₀.exists_of_iso θ h𝒯 ((congrArg (· ≫ _) (hθ J)).trans (Category.id_comp _)) hT₀
    ((congrArg (fun t => (colourPullback _).map t ≫ _) (hθ _)).trans
      ((congrArg (· ≫ _) ((colourPullback _).map_id _)).trans (Category.id_comp _)))
  exact ⟨T, γ, hγ, hT⟩

end Representations

end MainEquivalence

end
