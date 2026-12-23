import Canon.Lemmas.DerivedGeometry.MappingPrestack.RelativeDescent
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictSections
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.UnitLoci
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Descent of relative sections

Sections over a family of an affine left fibration descend along basic covers.  So they are affine
over a point of the base when they are affine over the localisations of its algebra at functions
with a combination equal to one.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.relativeSections.restricts_relativeSections`: descent to parts.
* `LanglandsSpectral.relativeSections.hasBasicDescent_pullback`: descent along basic covers.
* `LanglandsSpectral.relativeSections.exists_isStronglyInitial_of_localisations`: affineness.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral.relativeSections

variable {K Γ Y P : SSet.{u}} {z : Γ ⟶ K} {g : Γ ⟶ Y} {p : P ⟶ Y}

/-- The values of a cylinder of families of sections at constant triples are natural. -/
theorem constTriple_value_comp {T T' : Over K} (k : T' ⟶ T) {A : SSet.{u}}
    (f : cylinderOver T A ⟶ relativeSections z g p)
    (y : cylinderOver T' A ⟶ relativeSections z g p)
    (hy : value (T := cylinderOver T' A) y = arrowTriplesMap (k.left ▷ A)
      ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ A ≫ ·) (Over.w k))) z ≫
        value (T := cylinderOver T A) f) :
    (constTriple T'.hom z ▷ A) ≫ cylinderTriple T'.hom z A ≫
        value (T := cylinderOver T' A) y =
      (pairsMap k.left (Over.w k) z ▷ A) ≫ (constTriple T.hom z ▷ A) ≫
        cylinderTriple T.hom z A ≫ value (T := cylinderOver T A) f := by
  have h₁ := cylinderTriple_naturality k.left (Over.w k) z A
  have h₂ := congrArg (· ▷ A) (constTriple_naturality k.left (Over.w k) z)
  simp only [comp_whiskerRight] at h₂
  rw [hy, reassoc_of% h₁, reassoc_of% h₂]

/-- The map out of `T ×_K Γ` of a family of sections is natural in `T`. -/
theorem precomp_lifts {T T' : Over K} (k : T' ⟶ T) :
    mapOver.precomp k.left (Over.w k) (relativeSections z g p).hom ≫ lifts z g p T' =
      lifts z g p T ≫ mapOver.precomp (pairsMap k.left (Over.w k) z)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (pullback.lift_snd _ _ _))) p := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  refine (lifts_app_val T' _).trans (Eq.trans ?_ (congrArg (pairsMap k.left (Over.w k) z ▷ _ ≫ ·)
    (lifts_app_val T x)).symm)
  let A := SSet.stdSimplex.obj n.unop
  let k' : cylinderOver T' A ⟶ cylinderOver T A := Over.homMk (k.left ▷ A)
    ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ A ≫ ·) (Over.w k)))
  have e : endsPushforward.cylinderHom ((mapOver.precomp k.left (Over.w k)
      (relativeSections z g p).hom).app n x) = k' ≫ endsPushforward.cylinderHom x :=
    Over.OverMorphism.ext rfl
  exact constTriple_value_comp k _ _ ((congrArg value e).trans (value_naturality k' _))

open LeftLocalization HomotopicalAlgebra SSet.modelCategoryQuillen

/-- **Descent of sections.**  Families of sections descend from a left fibration `T` to a part `R`
when maps out of `T ×_K Γ` descend to `R ×_K Γ`. -/
theorem restricts_relativeSections [SSet.Quasicategory K] (hp : SSet.leftFibrations p) {T : Over K}
    (hT : SSet.leftFibrations T.hom) (R : T.left.Subcomplex)
    (hR : SSet.leftFibrations (R.ι ≫ T.hom))
    (h : Restricts (subι (pullback.snd T.hom z ≫ g) (R.preimage (pullback.fst T.hom z)))
      (Over.mk p)) :
    Restricts (subι T.hom R) (relativeSections z g p) := by
  let RE := R.preimage (pullback.fst T.hom z)
  have sqR := isPullback_pairsMap_ι (T := T) (Q := Over.mk z) R
  have sqR' := isPullback_fromPreimage (pullback.fst T.hom z) R
  let φ : pullback (R.ι ≫ T.hom) z ≅ (RE : SSet.{u}) := sqR.isoIsPullback _ _ sqR'
  have hφ : φ.hom ≫ RE.ι = pairsMap R.ι (rfl : R.ι ≫ T.hom = _) z :=
    sqR.isoIsPullback_hom_fst _ _ sqR'
  have hg : pairsMap R.ι (rfl : R.ι ≫ T.hom = _) z ≫ pullback.snd T.hom z ≫ g =
      pullback.snd (R.ι ≫ T.hom) z ≫ g :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (pullback.lift_snd _ _ _))
  have hpairs : Restricts (Over.homMk (pairsMap R.ι (rfl : R.ι ≫ T.hom = _) z) hg :
      Over.mk (pullback.snd (R.ι ≫ T.hom) z ≫ g) ⟶ Over.mk (pullback.snd T.hom z ≫ g))
        (Over.mk p) := by
    refine Restricts.of_arrowIso ?_ h
    refine Arrow.isoMk (Over.isoMk φ.symm ?_) (Iso.refl _) ?_
    · change φ.inv ≫ pullback.snd _ _ ≫ g = RE.ι ≫ pullback.snd T.hom z ≫ g
      rw [Iso.inv_comp_eq, reassoc_of% hφ, hg]
    · ext1
      change φ.inv ≫ pairsMap R.ι (rfl : R.ι ≫ T.hom = _) z = RE.ι ≫ 𝟙 _
      rw [Category.comp_id, Iso.inv_comp_eq, hφ]
  have hw : HigherCat.IsWeakEquivalence
      (mapOver.precomp (pairsMap R.ι (rfl : R.ι ≫ T.hom = _) z) hg p) :=
    CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦
      hpairs i (MorphismProperty.monomorphisms.infer_property i)
  have : Fibration (restr (subι T.hom R) (relativeSections z g p)) :=
    (leftFibrations_hom hp).fibration_precomp R.ι rfl
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (p := restr (subι T.hom R) (relativeSections z g p)) ?_
  refine ((isHomotopyEquivalence_lifts (T := sub T.hom R) z g hR
    hp).isWeakEquivalence).of_comp_right ?_
  refine (precomp_lifts (g := g) (p := p) (subι T.hom R)).symm ▸ ?_
  exact ((isHomotopyEquivalence_lifts z g hT hp).isWeakEquivalence).comp hw

end LanglandsSpectral.relativeSections

namespace LanglandsSpectral.relativeSections

open LeftLocalization DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory)

variable {k : Type u} [CommRing k] {B K L Γ Y P : SSet.{u + 1}} [Quasicategory B]
  {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : K ⟶ B} {z : Γ ⟶ K} {g : Γ ⟶ Y} {p : P ⟶ Y}

/-- **Families of sections of an affine left fibration descend** along basic covers, over every
affine of the base. -/
theorem hasBasicDescent_pullback (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s))
    (hq : leftFibrations q) (hz : leftFibrations z) (hp : leftFibrations p)
    (ha : IsAffineMorphism (pullback.snd p g)) {σ : L ⟶ K} (hσ : leftFibrations σ) {l₀ : L _⦋0⦌}
    (hl₀ : IsStronglyInitial l₀) :
    HasBasicDescent π (pullback.snd (relativeSections z g p).hom σ ≫ σ ≫ q) := by
  have : Quasicategory K := quasicategory_of_leftFibrations hq
  have : Quasicategory Γ := quasicategory_of_leftFibrations hz
  have hM : leftFibrations (relativeSections z g p).hom := leftFibrations_hom hp
  have hσq : leftFibrations (σ ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hq
  intro s n f hf
  refine Restricts.of_lifts (W := Over.mk (σ ≫ q))
    (Over.homMk (pullback.snd (relativeSections z g p).hom σ) rfl)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hM)
    (hasBasicDescent_of_isStronglyInitial hrep hσq hl₀ s n f hf) fun b => ?_
  have hb : (b.left ≫ σ) ≫ q = sliceEnd s := (Category.assoc _ _ _).trans (Over.w b)
  obtain ⟨c, -, -, hc⟩ := exists_isStronglyInitial_slice π s
  have key := restricts_of_leftFibrations (leftFibrations_sliceEnd s) hc hq (b.left ≫ σ) hb hM
    (U := unitArrows π f) (mem_unitArrows_of_edge π) fun {L'} l hl j hj => by
      let V := j.app _ ⁻¹' unitArrows π f
      have hV : leftFibrations ((fullSubcomplex L' V).ι ≫ l) :=
        MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
          (leftFibrations_fullSubcomplex_ι _ fun e ha => mem_unitArrows_of_edge π (e.map j) ha) hl
      refine restricts_relativeSections hp (T := Over.mk l) hl (fullSubcomplex L' V) hV ?_
      let t : pullback l z ⟶ slice s := pullback.fst l z ≫ j
      have ht : t ≫ sliceEnd s = pullback.snd l z ≫ z ≫ q := by
        rw [Category.assoc, hj, ← Category.assoc, pullback.condition, Category.assoc]
      have hτ : leftFibrations (pullback.snd l z) :=
        MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hl
      have htl : leftFibrations (t ≫ sliceEnd s) := by
        rw [ht]
        exact MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ
          (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hz hq)
      let r : Fin n → ∀ e, pointRing π (t ≫ sliceEnd s) e := fun i e =>
        (edgeMap π (sliceEdge (t.app _ e))).hom (f i)
      have hr : ∀ i, IsNaturalElement π (t ≫ sliceEnd s) (r i) := fun i {x y} e =>
        congrArg (fun φ => φ.hom (f i)) (edgeMap_sliceEdge_comp π (e.map t))
      have h := restricts_unitLocus_of_isAffineMorphism hrep htl hr
        (fun e => span_range_map (edgeMap π (sliceEdge (t.app _ e))).hom.toRingHom hf) hτ
        (W := Over.mk (pullback.snd p g))
        (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hp) ha
      have e : (fullSubcomplex L' V).preimage (pullback.fst l z) = fullSubcomplex (pullback l z)
          {e | ∃ i, e ∈ unitLocus π (t ≫ sliceEnd s) (r i)} :=
        (preimage_fullSubcomplex_eq (pullback.fst l z) (𝟙 _) fun _ => Iff.rfl).trans
          (Subfunctor.ext rfl)
      refine Restricts.of_arrowIso ?_ ((restricts_over_pullback_iff (W := Over.mk p) _).1 h)
      rw [← e]
      exact Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp)) (Over.isoMk (Iso.refl _) (by simp))
        (by ext1; simp)
  refine (restricts_over_pullback_iff (W := relativeSections z g p) _).2
    (Restricts.of_arrowIso ?_ key)
  exact Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp)) (Over.isoMk (Iso.refl _) (by simp))
    (by ext1; simp)

/-- **Affineness of families of sections is local**: they are affine over a point of the base when
they are over its localisations at functions with a combination equal to one. -/
theorem exists_isStronglyInitial_of_localisations (hπ : HasLocalisations π)
    (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) (hglue : HasGluedAlgebras π)
    (hq : leftFibrations q) (hz : leftFibrations z) (hp : leftFibrations p)
    (ha : IsAffineMorphism (pullback.snd p g)) (y : K _⦋0⦌) {n : ℕ}
    (r c : Fin (n + 1) → pointRing π q y) (hrc : ∑ j, c j * r j = 1)
    (hloc : ∀ (j) (y' : K _⦋0⦌) (e : SSet.Edge y y'), IsLocalisationAt π (e.map q) (r j) →
      ∃ v : (pointFibreProduct (relativeSections z g p).hom y' : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial v) :
    ∃ v : (pointFibreProduct (relativeSections z g p).hom y : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial v := by
  have : Quasicategory K := quasicategory_of_leftFibrations hq
  let φ := (relativeSections z g p).hom
  have hφ : leftFibrations φ := leftFibrations_hom hp
  have hφq : leftFibrations (φ ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hφ hq
  have : Quasicategory (relativeSections z g p).left := quasicategory_of_leftFibrations hφq
  let σ := altSlice.forget (SSet.const y : Δ[0] ⟶ K)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hd : HasBasicDescent π (pointFibreProduct.toBase φ y q) := fun s m f hf => by
    let i := (isPullback_fibreProduct φ σ).isoPullback
    refine Restricts.of_trivialFibration (W := Over.mk (pullback.snd φ σ ≫ σ ≫ q))
      (Over.homMk i.hom ?_) ?_ ?_ (hasBasicDescent_pullback hrep hq hz hp ha hσ
        (HomInitial.isStronglyInitial_identity y) s m f hf)
    · change i.hom ≫ pullback.snd φ σ ≫ σ ≫ q = pointFibreProduct.toBase φ y q
      rw [IsPullback.isoPullback_hom_snd_assoc]
      rfl
    · exact MorphismProperty.rlp_of_isIso _ i.hom
    · exact MorphismProperty.rlp_of_isIso _ i.hom
  refine exists_isStronglyInitial_of_loci hπ hrep hglue n (pointFibreProduct.toBase φ y q)
    (pointFibreProduct.leftFibrations_toBase hφq) hd
    (fun j => pointFibreProduct.pointValue φ y q (r j))
    (fun j => pointFibreProduct.pointValue φ y q (c j))
    (fun j => pointFibreProduct.isNaturalElement_pointValue _)
    (fun j => pointFibreProduct.isNaturalElement_pointValue _) (fun x => ?_) fun j => ?_
  · have h := congrArg (pointMap π q (slicePointEdge x.1.2)).hom hrc
    rw [map_sum, map_one] at h
    simp only [map_mul] at h
    exact h
  -- the locus of one function is the base change to a localisation
  obtain ⟨b, e, he⟩ := hπ (q.app _ y) (r j)
  obtain ⟨e₁, he₁, hde⟩ := hq.exists_lift_edge y e.edge e.src_eq
  let l : SSet.Edge y (K.δ 0 e₁) := SSet.Edge.mk e₁ he₁ rfl
  have hl : IsLocalisationAt π (l.map q) (r j) := by
    obtain rfl : b = q.app _ (K.δ 0 e₁) := by
      rw [← e.tgt_eq, ← hde]
      exact (SSet.δ_naturality_apply q 0 e₁).symm
    rwa [show l.map q = e from SSet.Edge.ext hde]
  obtain ⟨v, hv⟩ := hloc j _ l hl
  obtain ⟨w, hw, -, hwi, -⟩ := pointFibreProduct.exists_isStronglyInitial_locus hq l hl hv
  exact ⟨_, hwi⟩

end LanglandsSpectral.relativeSections

end
