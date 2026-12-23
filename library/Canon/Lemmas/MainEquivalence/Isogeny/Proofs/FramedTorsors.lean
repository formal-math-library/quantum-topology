import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.QuasiSmoothFromBundleChart
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Proofs.BundleChart
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.FramedPoints
import Canon.Lemmas.MainEquivalence.Isogeny.FiniteTorsors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ClopenPoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.EtalePoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorsorFrames
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorsorSystems
import Canon.Lemmas.MainEquivalence.Isogeny.SeparatedImages

/-!
# Torsors of a finite diagonalisable group with a frame at a point

Let `A` be a finite abelian group, and `Γ` the diagonalisable group with character group `A`, over
an algebraically closed field of characteristic zero.  There are finitely many `Γ`-torsors on a
curve, and the frames of each of them at a given point are isomorphic.  So the stack of the torsors
with a frame at a point `x` consists of finitely many open and closed points, and its functions are
given by their values.  By base change this describes the pullback, along the evaluation at `x`, of
the functions on `Γ`.

## Main results

* `SatakeTheory.MainEquivalence.exists_bijective_clopenPoints`: functions on finitely many points.
* `SatakeTheory.MainEquivalence.exists_framedTorsors`: the regular representation at `x` is the sum of
  the point sheaves of the torsors.
-/

universe u

noncomputable section

open CategoryTheory Limits MonoidalCategory SSet AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- **Functions on finitely many points**: if the points of a stack are `n` open and closed points,
a function is given by its values. -/
theorem exists_bijective_clopenPoints {F : Prestack k} (hF : IsArtinStack F)
    (hl : IsLocallyAlmostOfFiniteType F) {n : ℕ} {t : Fin n → (point k ⟶ F)}
    (ht : ∀ j, IsAffineMorphismWith F.proj
      {e | Function.Surjective (animatedAlgebras.piZeroMap e) ∧
        (IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
          animatedAlgebras.IsEtale e)} (Hom.points (t j)))
    (h : ∀ y : point k ⟶ F, ∃! j, AreNaturallyEquivalentOver F.proj y.hom.left (t j).hom.left) :
    ∃ c : ∀ j, (inverseImage (t j)).obj (hoObj (structureSheaf F)) ⟶
        hoObj (structureSheaf (point k)),
      ∀ V, Function.Bijective fun (a : V ⟶ hoObj (structureSheaf F)) j =>
        (inverseImage (t j)).map a ≫ c j := by
  have hN (j) : ∃ (N : StableHomotopy (isStableCategory_qcoh F))
      (w : (inverseImage (t j)).obj N ⟶ hoObj (structureSheaf (point k))),
        ∀ V, Function.Bijective fun a : V ⟶ N => (inverseImage (t j)).map a ≫ w := by
    obtain ⟨R, a, -⟩ := exists_adjunction_of_isAffineMorphism (g := t j) fun y =>
      ((ht j).exists_initial y).imp fun _ h => h.1
    let a' : inverseImage (t j) ⊣ R := a
    refine ⟨R.obj (hoObj (structureSheaf (point k))), a'.counit.app _, fun V => ?_⟩
    exact (a'.homEquiv V _).symm.bijective
  choose N w hw using hN
  let c (j) : (inverseImage (t j)).obj (hoObj (structureSheaf F)) ≅
      hoObj (structureSheaf (point k)) := eqToIso (sheafPullback_unitSheaf (t j))
  have (j : Fin n) : IsIso (c j).hom := (c j).isIso_hom
  have h₁ := fun j => isIso_and_isZero_of_clopen (ht j) (hw j)
  have (j : Fin n) : IsIso (w j) := (h₁ j).1
  choose _ _ using fun j => StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh F) (hD := isStableCategory_qcoh (point k))
      (preservesSmallColimits_underlyingPullback_field (t j))
  have : HasFiniteBiproducts (StableHomotopy (isStableCategory_qcoh F)) := inferInstance
  refine ⟨fun j => (c j).hom, Functor.bijective_map_comp_of_separated
    (fun j => inverseImage (t j)) hw (fun i j hij => (h₁ j).2 (t i) fun e => hij ?_)
      (fun V hV => isZero_of_etalePoints hF hl (fun j => { ht j with
        exists_initial := fun y => ((ht j).exists_initial y).imp fun _ h => ⟨h.1, h.2.2⟩ })
        (fun y => (h y).exists) hV) fun j => (c j).hom⟩
  obtain ⟨l, -, hl⟩ := h (t i)
  have := F.property.innerFibration
  exact (hl j e).trans (hl i (InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)).symm

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {A : Type u}
  [AddCommGroup A] [Finite A] {BA : Prestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k A) ⟶ BA.obj}

variable (X) in
/-- **Local systems of a finite diagonalisable group** form an Artin stack locally almost of finite
type. -/
theorem isArtinStack_localSystems_diagonalisable
    (hη : IsClassifyingStack k (AddMonoidAlgebra k A) η) :
    IsArtinStack (localSystems X BA) ∧ IsLocallyAlmostOfFiniteType (localSystems X BA) := by
  have : Algebra.Smooth k (AddMonoidAlgebra k A) := HopfAlgebra.smooth_of_charZero
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_addMonoidAlgebra (k := k) (A := A)
  obtain ⟨R, _, _, _, P, hP, hfields⟩ := exists_bundleChart_of_closedSubgroup X
    (BialgHom.id k (AddMonoidAlgebra k A)) Function.surjective_id hμ
  have h := (localSystems_presentation_of_bundleChart P hη hP hfields).1
  exact ⟨h.isArtinStack, h.isQuasiSmoothStack.2.1⟩

/-- **Torsors with a frame**: the torsors of a finite diagonalisable group with a frame at `x` are
`n` points. -/
theorem exists_framedTorsors (hη : IsClassifyingStack k (AddMonoidAlgebra k A) η) {n : ℕ}
    {ξ : Fin n → SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A)) X}
    (hξ : ∀ E : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k A)) X, ∃! i, Nonempty (E.Hom (ξ i)))
    (x : point k ⟶ schemeDeRham X) {u : point k ⟶ BA}
    {R₀ : StableHomotopy (isStableCategory_qcoh BA)}
    {w₀ : (inverseImage u).obj R₀ ⟶ hoObj (structureSheaf (point k))}
    (hw₀ : ∀ V, Function.Bijective fun a : V ⟶ R₀ => (inverseImage u).map a ≫ w₀) :
    ∃ (s : Fin n → (point k ⟶ localSystems X BA))
      (w : ∀ j, (inverseImage (s j)).obj ((inverseImage (evaluationAt x BA)).obj R₀) ⟶
        hoObj (structureSheaf (point k))),
      (∀ y : point k ⟶ localSystems X BA, ∃ j, AreNaturallyEquivalentOver
        (localSystems X BA).proj y.hom.left (s j).hom.left) ∧
      ∀ V, Function.Bijective fun (a : V ⟶ (inverseImage (evaluationAt x BA)).obj R₀) j =>
        (inverseImage (s j)).map a ≫ w j := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k (AddMonoidAlgebra k A) := HopfAlgebra.smooth_of_charZero
  let r := evaluationAt x BA
  have hq := leftFibrations.isCoCartesianFibration (localSystems X BA).property
  obtain ⟨hY, hl⟩ := isArtinStack_localSystems_diagonalisable X hη
  have hB := isPerfectArtinStack_of_isClassifyingStack hη
  -- the framed torsors
  obtain ⟨s, hs⟩ := exists_localSystems_torsors (X := X) hη hξ
  let e : fibreProduct r u ⟶ fibreProduct r u := 𝟙 _
  have hE : InfinityCat.IsEquivalence e.hom.left := by
    have := quasicategory_of_leftFibrations (fibreProduct r u).property
    exact InfinityCat.isEquivalence_of_isIso (𝟙 (fibreProduct r u).obj.left)
  choose t ht using fun j => exists_lift_fibre hE (areNaturallyEquivalentOver_classifying_sections
    (isEquivalence_toAnimated k) hη (s j ≫ r).hom u.hom)
  simp only [e, Category.id_comp] at ht
  -- they are all framed torsors, and open and closed
  have h (y : point k ⟶ fibreProduct r u) : ∃! j, AreNaturallyEquivalentOver
      (fibreProduct r u).proj y.hom.left (t j).hom.left := by
    obtain ⟨j, hj, hj'⟩ := hs (y ≫ fibreProduct.fst r u)
    refine ⟨j, areNaturallyEquivalentOver_framedTorsor hη x
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq hj
        (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq (ht j))), fun i hi => hj' i ?_⟩
    exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq
      (InfinityCat.areNaturallyEquivalentOver_comp_overHom (localSystems X BA).property
        (fibreProduct.fst r u).hom hi) (ht i)
  obtain ⟨c, hc⟩ := exists_bijective_clopenPoints
    (isArtinStack_fibreProduct r u hY (isPerfectArtinStack_pointPrestack k).1 hB.1)
    (isLocallyAlmostOfFiniteType_fibreProduct r u hl isLocallyAlmostOfFiniteType_point
      (isLocallyAlmostOfFiniteType_of_isPostnikovLocal (exists_classifyingData hη).2.1
        (fun m => injectiveOnShift_classifyingStack hη (by positivity))
        fun _ hd => isWeakEquivalence_start_classifyingStack hη hd))
    (fun j => isAffineMorphismWith_framedTorsor hη x (t j)) h
  -- base change
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have hb : IsAffineMorphism (Hom.points u) := (isAffineMorphism_pathReplacement_iff u).1
    (isAffineMorphism_pathReplacement_proj_point hB.1.2.1 u)
  obtain ⟨i₀⟩ := nonempty_toColours_unitObject_iso hm (point k)
  obtain ⟨i₁⟩ := nonempty_toColours_unitObject_iso hm (fibreProduct r u)
  obtain ⟨α, hα⟩ := (exists_couniversal_iff (toColoursPull hm u) (Iso.refl _) i₀).1 ⟨w₀, hw₀⟩
  obtain ⟨v, hv⟩ := (exists_couniversal_iff (toColoursPull hm _)
    ((toColoursPull hm r).app R₀ ≪≫ (ρ_ _).symm) (i₁ ≪≫ Functor.Monoidal.εIso _)).2
      (exists_couniversal_fibreProduct hb hα r (𝟙_ _))
  have hst (j) : inverseImage (t j ≫ fibreProduct.fst r u) =
      inverseImage (fibreProduct.fst r u) ⋙ inverseImage (t j) :=
    (congrArg (StableHomotopy.map _ _) (Prestack.underlyingPullback_comp _ _)).trans
      (StableHomotopy.map_comp _ _)
  obtain ⟨w, hw⟩ := Functor.exists_bijective_map_comp (fun j => eqToIso (hst j)) hv hc
  refine ⟨fun j => t j ≫ fibreProduct.fst r u, w, fun y => ?_, hw⟩
  obtain ⟨j, hj, -⟩ := hs y
  exact ⟨j, InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq hj
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq (ht j))⟩

end SatakeTheory.MainEquivalence
