import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameFunctions
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameTransport
import Canon.Lemmas.MainEquivalence.Groups.Proofs.StandardRepresentations
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FunctionImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.IntegralExists
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairingSums
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.RestrictedIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MovedImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UniversalTelescope
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordColours

/-!
# The functions on frames as a telescope

Let `M` be a closed subgroup of a general linear group `L`, and `σ` a family of local systems with
group `M` over an affine scheme.  The frames of a local system `E` with group `M` are the
isomorphisms of the vector bundles of `E` and of `σ`.  The functions on frames are a telescope of
products of labels with integrals of the values of `E` and `σ`, and multiplication by a function on
frames moves labels.

## Main results

* `SatakeTheory.MainEquivalence.exists_labelTelescope`: the telescope.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial InfinityCat DerivedGeometry
  DerivedGeometry.Prestack Limits LanglandsStatement LanglandsSpectral MonoidalCategory

namespace SatakeTheory.MainEquivalence

section Images

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} (f : Y ⟶ Z)

/-- **Direct images between perfect Artin stacks.** -/
theorem exists_isDirectImage_of_isPerfectArtinStack (hY : IsPerfectArtinStack Y)
    (hZ : IsPerfectArtinStack Z) (R : sheafColours Y) :
    ∃ (A : sheafColours Z) (β : (colourPullback f).obj A ⟶ R), IsDirectImage f β := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, ⟨adj⟩⟩ := IsCompactlyGenerated.exists_adjunction
    (K := ⟨QCoh Z, (isStableCategory_qcoh Z).quasicategory⟩)
    (L := ⟨QCoh Y, (isStableCategory_qcoh Y).quasicategory⟩) hZ.2.1 hY.2.1
    ⟨underlyingPullback f⟩ (preservesSmallColimits_underlyingPullback_field f)
  exact ⟨_, _, isDirectImage_counit (colourAdjunction (hm := isCoCartesianFamily_moduleFamilyProj k)
    adj.homotopyCategoryAdjunction) R⟩

/-- Inverse images, from the monoidal homotopy category to the triangulated one. -/
theorem nonempty_ofSheafColours_comp_inverseImage :
    Nonempty (ofSheafColours Z ⋙ inverseImage f ≅ colourPullback f ⋙ ofSheafColours Y) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have h (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  have := h Y
  have := h Z
  let h : CatCommSq (toSheafColours Z).asEquivalence.functor (inverseImage f) (colourPullback f)
    (toSheafColours Y).asEquivalence.functor := ⟨(Tori.hoToColoursSquare hm f).symm⟩
  exact ⟨(CatCommSq.hInv (toSheafColours Z).asEquivalence _ _
    (toSheafColours Y).asEquivalence h).iso⟩

end Images

attribute [local instance] DivisionRing.toRatAlgebra additiveColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X) {n : ℕ} {B C₀ : Type u}
  [CommRing B] [HopfAlgebra k B] [CommRing C₀] [HopfAlgebra k C₀] {u : Fin n → Fin n → C₀}
  {φ : C₀ →ₐc[k] B} {BM BL : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj}
  {ηL : classifyingPoints k C₀ ⟶ BL.obj}

/-- **The functions on frames** are a telescope of products, and multiplication by a function moves
labels. -/
theorem exists_labelTelescope [Algebra.FiniteType k B] [ConnectedSpace (PrimeSpectrum B)]
    (hB : HopfAlgebra.IsReductive k B) (hu : _root_.MainEquivalence.IsGeneralLinear (k := k) u)
    (hφ : Function.Surjective φ) (hηL : IsClassifyingStack k C₀ ηL)
    (hηM : IsClassifyingStack k B ηM) {v : BM ⟶ BL} (hv : IsInducedClassifyingMap φ ηM ηL v)
    -- a family of local systems over an affine scheme
    {S : Prestack k} (σ : S ⟶ localSystems X BM) {s : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hs : IsStronglyInitial s)
    [HasCoproducts.{u}
      (StableHomotopy (isStableCategory_qcoh (Prestack.prod (localSystems X BM) S)))]
    -- the representation and its dual
    {W W' : FDComod k B} (b : Module.Basis (Fin n) k W)
    (hb : ∀ i j, FDComod.coeff W b i j = φ (u i j))
    (p : ExactPairing W W') {G : _} (hG : IsRealisation ηM G)
    {C : sheafColours (prod (localSystems X BM) S)}
    {η : (colourPullback (familyValue (prod.fst _ _))).obj (hG.sheaves.obj W) ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (hG.sheaves.obj W') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η)
    -- the functions
    {ρ : fibreProduct (localSystemsMap X v) (σ ≫ localSystemsMap X v) ⟶ prod (localSystems X BM) S}
    (hρ : ρ = Prestack.prod.lift (fibreProduct.fst _ _) (fibreProduct.snd _ _)) {R : _}
    (a : inverseImage ρ ⊣ R) :
    ∃ T : LabelTelescope.{u} (insertLabel x η) (ofSheafColours _)
        (R.obj (CoarseFunctor.unitObject _)),
      ∀ f, T.MovesLabels (R.map f) := by
  have := hu.finiteType
  have := hu.connectedSpace
  have hC := hu.isReductive
  have : Algebra.Smooth k C₀ := hC.1
  have hL := isPerfectArtinStack_localSystems hC hηL (X := X)
  obtain ⟨V, V', D, D', c₀, d, _, _, hc₀, hd, ⟨i⟩, ⟨i'⟩⟩ :=
    exists_standardRepresentations hu φ b hb p
  -- pairs of local systems
  obtain ⟨w, hw, hw'⟩ := exists_localSystemsPair X
    (prod.fst (localSystems X BM) S ≫ localSystemsMap X v)
    (prod.snd (localSystems X BM) S ≫ σ ≫ localSystemsMap X v)
  -- the telescope for pairs of vector bundles
  obtain ⟨G₀, hG₀⟩ := exists_isRealisation hηL
  obtain ⟨C₁, η₁, hη₁⟩ := exists_isUniversalArrowTo_prodFst X
    ((colourPullback (familyValue (localSystemsMap X (prod.fst BL BL)))).obj (hG₀.sheaves.obj V) ⊗
      (colourPullback (familyValue (localSystemsMap X (prod.snd BL BL)))).obj (hG₀.sheaves.obj V'))
  obtain ⟨A, β, hβ⟩ := exists_isDirectImage_of_isPerfectArtinStack
    (localSystemsMap X (prod.lift (𝟙 BL) (𝟙 BL))) hL
    (isPerfectArtinStack_of_iso (localSystemsProdIso X BL BL).symm (isPerfectArtinStack_prod hL hL))
    (𝟙_ _)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X (prod BL BL)))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  obtain ⟨T₀, γ, hγ, hT₀⟩ := exists_universalTelescope x hu hηL hG₀ (W' := V') (D' := D') c₀ hc₀ d
    hd hη₁ hβ
  -- the labels
  obtain ⟨e, he⟩ := hG₀.exists_sheaves_iso hv hG
  obtain ⟨_, θ, hθ, hθ'⟩ := exists_labelFunctor_iso hG₀ hG (x := x) (σ := σ) e he hw hw'
  obtain ⟨j, c, hj⟩ := exists_integral_iso hG₀ hG e hw hw' hη₁ i i' hη (hθ' _ _)
  -- the frames
  obtain ⟨Θ, hΘ, hΘβ, hΘ₂, hΘ₁⟩ := exists_frameTransport (σ := σ) (v := v) hL.1.2.1 hw hw' hβ hρ
  obtain ⟨i₀, hi₀⟩ := hΘβ.exists_iso_obj_unitObject a
  -- the telescope
  obtain ⟨q⟩ := nonempty_ofSheafColours_comp_inverseImage w
  have hadd {Y Z : Prestack k} (f : Y ⟶ Z) := additive_colourPullback f
  have := additive_ofSheafColours (prod (localSystems X BM) S)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (localSystems X (prod BL BL)))
    (hD := isStableCategory_qcoh (prod (localSystems X BM) S))
    (preservesSmallColimits_underlyingPullback_field w)
  have hcol (J : Type u) : PreservesColimitsOfShape (Discrete J) (inverseImage w) :=
    preservesCoproducts_hoFunctor_underlyingPullback w J
  have : HasColimitsOfShape (Discrete ℕ)
      (StableHomotopy (isStableCategory_qcoh (localSystems X (prod BL BL)))) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (Equiv.ulift.{u}))
  have : PreservesColimitsOfShape (Discrete ℕ) (inverseImage w) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.ulift.{u})) _
  obtain ⟨T, hT⟩ := hT₀.exists_movesLabels q (fun m hm M => @isIso_nsmul_id k _ _ _ (_) m hm M) hj Θ
    (fun N => (hΘβ N).1) i₀
  refine ⟨T, fun f => ?_⟩
  obtain ⟨f', g, hg, hgf⟩ := hi₀ f
  obtain ⟨U, U', _, κ, hκ⟩ := exists_frameFunction_eq hC hB hφ hηL hηM hv x hs hG₀ hG hθ' hρ
    hΘ hΘ₂ hΘ₁ f'
  rw [show R.map f = i₀.inv ≫ (ofSheafColours _).map g ≫ i₀.hom by rw [hgf, Iso.inv_hom_id_assoc]]
  refine hT f' g hg ⟨(U, U'), _, κ, ?_, hκ⟩
  have := hG₀.additive_sheaves
  rw [hγ]
  exact pairingFunction_mem_closure x hG₀.sheaves diagonal_fst diagonal_snd
    (id_mem_closure_of_isGeneralLinear hu c₀ hc₀ d hd U)

end SatakeTheory.MainEquivalence
