import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.PointLocus

/-!
# Descent to the loci of functions

Let `r` be functions on a prestack over a base of algebras that generate the unit ideal at every
point.  Maps into a left fibration with descent along basic covers descend to the loci of
invertibility of the `r`.  The same holds for maps into an affine left fibration over any base, and
descent along a lift of an affine to a prestack may be tested on left fibrations.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Ch. 2, §1.

## Main results

* `DerivedGeometry.restricts_iUnion_unitLocus`: descent to the loci of functions.
* `DerivedGeometry.restricts_unitLocus_of_isAffineMorphism`: into affine left fibrations.
* `InfinityCat.LeftLocalization.restricts_of_leftFibrations`: descent along a lift.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization DerivedGeometry
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B X Y : SSet.{u + 1}} [Quasicategory B]
  {π : B ⟶ nerve (CommAlgCat.{u} k)}

/-- **Descent to the loci of functions that generate the unit ideal.** -/
theorem restricts_iUnion_unitLocus {q : Y ⟶ B} (hq : leftFibrations q)
    (hdesc : HasBasicDescent π q) {p : X ⟶ B} (hp : leftFibrations p) {n : ℕ}
    {r : Fin n → ∀ x, pointRing π p x} (hr : ∀ i, IsNaturalElement π p (r i))
    (hspan : ∀ x, Ideal.span (Set.range fun i => r i x) = ⊤) :
    Restricts (subι p (fullSubcomplex X {x | ∃ i, x ∈ unitLocus π p (r i)})) (Over.mk q) := by
  refine restricts_of_slices hp _ hq fun x ↦ ?_
  let f : Fin n → pointRing π (𝟙 B) (p.app _ x) := fun i => r i x
  refine ⟨fullSubcomplex _ (unitArrows π f), preimage_fullSubcomplex_eq _ _ fun c ↦ ?_,
    hdesc _ _ f (hspan x)⟩
  refine exists_congr fun i => ?_
  refine (isUnit_edgeMap_congr π _ ((sliceEdge c).map p) (map_sliceEdge_edge p x c).symm _).trans ?_
  change IsUnit ((pointMap π p (sliceEdge c)).hom (r i x)) ↔ IsUnit (r i _)
  rw [hr i (sliceEdge c)]

/-- **Maps into an affine left fibration descend** to the loci of functions that generate the unit
ideal. -/
theorem restricts_unitLocus_of_isAffineMorphism [Quasicategory Y]
    (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) {p : X ⟶ B} (hp : leftFibrations p)
    {n : ℕ} {r : Fin n → ∀ x, pointRing π p x} (hr : ∀ i, IsNaturalElement π p (r i))
    (hspan : ∀ x, Ideal.span (Set.range fun i => r i x) = ⊤) {τ : X ⟶ Y} (hτ : leftFibrations τ)
    {W : Over Y} (hW : leftFibrations W.hom) (ha : IsAffineMorphism W.hom) :
    Restricts (subι τ (fullSubcomplex X {x | ∃ i, x ∈ unitLocus π p (r i)})) W := by
  have : Quasicategory X := quasicategory_of_leftFibrations hp
  let R := fullSubcomplex X {x | ∃ i, x ∈ unitLocus π p (r i)}
  have hW' : leftFibrations (pullback.snd W.hom τ) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hW
  have key := restricts_ι_of_points (W := Over.mk (pullback.snd W.hom τ)) R hW' fun x ↦ by
    refine (restricts_subInclusion_top_iff (sliceEnd x) (R.preimage (sliceEnd x))).2 ?_
    obtain ⟨l, -, -, hl⟩ := exists_isStronglyInitial_slice (p ≫ π) x
    have hσ : leftFibrations (sliceEnd x) := leftFibrations_sliceEnd x
    have hσp : leftFibrations (sliceEnd x ≫ p) :=
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hp
    obtain ⟨w, hw⟩ := (ha.of_isPullback (IsPullback.of_hasPullback W.hom τ)
      hτ).exists_isStronglyInitial_pullback hσ hl
    have hw' := (isStronglyInitial_app_iff_of_isIso (pullbackSymmetry _ _).hom w).2 hw
    let m := pullback.snd (pullback.snd W.hom τ) (sliceEnd x)
    have hm : leftFibrations m :=
      MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hW'
    have hmp : leftFibrations (m ≫ sliceEnd x ≫ p) :=
      MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hm hσp
    let r' : Fin n → ∀ l, pointRing π (sliceEnd x ≫ p) l := fun i l => r i ((sliceEnd x).app _ l)
    have hr' : ∀ i, IsNaturalElement π (sliceEnd x ≫ p) (r' i) :=
      fun i {_ _} e => hr i (e.map (sliceEnd x))
    have e : R.preimage (sliceEnd x) =
        fullSubcomplex (slice x) {l | ∃ i, l ∈ unitLocus π (sliceEnd x ≫ p) (r' i)} :=
      (preimage_fullSubcomplex_eq (sliceEnd x) (𝟙 _) fun _ => Iff.rfl).trans (Subfunctor.ext rfl)
    rw [e]
    have h := Restricts.lift (W := Over.mk (m ≫ sliceEnd x ≫ p)) (M := Over.mk (sliceEnd x ≫ p))
      hmp hσp (Over.homMk m) hm
      (restricts_iUnion_unitLocus hmp (hasBasicDescent_of_isStronglyInitial hrep hmp hw') hσp hr'
        fun _ => hspan _)
      (restricts_iUnion_unitLocus hσp (hasBasicDescent_of_isStronglyInitial hrep hσp hl) hσp hr'
        fun _ => hspan _) (𝟙 _)
    refine Restricts.of_arrowIso ?_
      ((restricts_over_pullback_iff (W := Over.mk (pullback.snd W.hom τ)) _).1 h)
    exact Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp)) (Over.isoMk (Iso.refl _) (by simp))
      (by ext1; simp)
  refine Restricts.of_arrowIso ?_ ((restricts_over_pullback_iff (W := W) _).1 key)
  exact Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp [R])) (Over.isoMk (Iso.refl _) (by simp))
    (by ext1; simp [R])

end DerivedGeometry

namespace InfinityCat.LeftLocalization

open HomotopicalAlgebra SSet.modelCategoryQuillen

variable {B : SSet.{u}}

/-- **Preimages of sieves under an equivalence** inherit descent. -/
theorem restricts_preimage_of_isEquivalence [Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) {L L' : SSet.{u}} {F : L' ⟶ L} (hF : InfinityCat.IsEquivalence F)
    (p : L ⟶ B) {P : Set (L _⦋0⦌)} (hP : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P)
    (h : Restricts (subι p (fullSubcomplex L P)) W) :
    Restricts (subι (F ≫ p) (fullSubcomplex L' (F.app _ ⁻¹' P))) W := by
  obtain ⟨-, _, -⟩ := id hF
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have hF' := IsEquivalence.fullMap (P := F.app _ ⁻¹' P) (Q := P) hF rfl fun a b g hg hb ↦ by
    obtain ⟨I⟩ := (isInvertibleEdge_iff_edge g).1 hg
    exact hP (I.ofEq (hom' := g) rfl).inv hb
  have hσ := (SSet.isEquivalence_iff_isWeakEquivalence _).1 (hF.precomp (rfl : F ≫ p = _) hW)
  have hσ' := (SSet.isEquivalence_iff_isWeakEquivalence _).1
    (hF'.precomp (g := (fullSubcomplex L P).ι ≫ p)
      (show _ = (fullSubcomplex L' (F.app _ ⁻¹' P)).ι ≫ F ≫ p from rfl) hW)
  have : Fibration (restr (subι (F ≫ p) (fullSubcomplex L' (F.app _ ⁻¹' P))) W) :=
    hW.fibration_precomp _ rfl
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (p := restr (subι (F ≫ p) (fullSubcomplex L' (F.app _ ⁻¹' P))) W) ?_
  refine HigherCat.IsWeakEquivalence.of_comp_left hσ ?_
  have hh : HigherCat.IsWeakEquivalence (restr (subι p (fullSubcomplex L P)) W) :=
    CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
      h a (MorphismProperty.monomorphisms.infer_property a)
  refine Eq.mpr (congrArg HigherCat.IsWeakEquivalence ?_) (hh.comp hσ')
  simp only [SSet.ArrowRetraction.precomp_comp]
  apply precomp_congr
  rfl

end InfinityCat.LeftLocalization

namespace InfinityCat.LeftLocalization

variable {B E K : SSet.{u}} [Quasicategory B]

/-- **Descent along a lift.**  Let `b` be a lift to `K` of a left fibration `E` over `B` with an
initial point.  Maps into a left fibration over `K` descend from `b` to a sieve when they do from
left fibrations over `K` with a map to `E` over `B`. -/
theorem restricts_of_leftFibrations {p : E ⟶ B} (hp : leftFibrations p) {e₀ : E _⦋0⦌}
    (he₀ : IsStronglyInitial e₀) {q : K ⟶ B} (hq : leftFibrations q) (b : E ⟶ K) (hb : b ≫ q = p)
    {W : Over K} (hW : leftFibrations W.hom) {U : Set (E _⦋0⦌)}
    (hU : ∀ {a a' : E _⦋0⦌}, SSet.Edge a a' → a ∈ U → a' ∈ U)
    (h : ∀ {L : SSet.{u}} (l : L ⟶ K), leftFibrations l → ∀ j : L ⟶ E, j ≫ p = l ≫ q →
      Restricts (subι l (fullSubcomplex L (j.app _ ⁻¹' U))) W) :
    Restricts (subι b (fullSubcomplex E U)) W := by
  have : Quasicategory K := quasicategory_of_leftFibrations hq
  obtain ⟨c, hc, hcy⟩ := exists_slice_vertex (b.app _ e₀)
  let l := altSlice.forget (SSet.const (b.app _ e₀) : Δ[0] ⟶ K)
  have hl : leftFibrations l := altSlice.leftFibrations_forget _
  have hlq : leftFibrations (l ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hl hq
  obtain ⟨i, hi, hic⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hl b he₀ c hcy
  have hpe : p.app _ e₀ = (l ≫ q).app _ c := by
    rw [NatTrans.comp_app_apply, hcy, ← NatTrans.comp_app_apply, hb]
  obtain ⟨j, hj, hjc⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hp (l ≫ q) hc e₀ hpe
  have hie : InfinityCat.IsEquivalence i :=
    SSet.leftFibrations.isEquivalence_of_isStronglyInitial hp hlq i
      (by rw [← Category.assoc, hi, hb]) he₀ (hic.symm ▸ hc)
  have hij : (i ≫ j) ≫ p = p := by rw [Category.assoc, hj, ← Category.assoc, hi, hb]
  have hije : (i ≫ j).app _ e₀ = e₀ := (congrArg (j.app _) hic).trans hjc
  obtain ⟨H, h₀, h₁, -⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hp he₀ (𝟙 E)
    (i ≫ j) (by rw [hij, Category.id_comp]) hije.symm
  obtain ⟨H', h₀', h₁', -⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial hp he₀
    (i ≫ j) (𝟙 E) (by rw [hij, Category.id_comp]) hije
  have hUU : i.app _ ⁻¹' (j.app _ ⁻¹' U) = U := Set.ext fun a =>
    ⟨fun ha => hU ((InfinityCat.homotopyEdge H' a).ofEq (congrArg (fun f => f.app _ a) h₀')
      (congrArg (fun f => f.app _ a) h₁')) ha,
    fun ha => hU ((InfinityCat.homotopyEdge H a).ofEq (congrArg (fun f => f.app _ a) h₀)
      (congrArg (fun f => f.app _ a) h₁)) ha⟩
  have key := restricts_preimage_of_isEquivalence hW hie l (P := j.app _ ⁻¹' U)
    (fun e ha => hU (e.map j) ha) (h l hl j hj)
  rwa [hUU, hi] at key

end InfinityCat.LeftLocalization

end
