import Canon.Lemmas.MainEquivalence.DegreeParts.SpreadMap
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ClassifyingPairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DistinctSums

/-!
# Weights over tuples of distinct points

A map `f : W ⟶ W'` gives maps of the prestacks of `W`-valued functions near tuples of distinct
points.  For the projection `V × T ⟶ V` this map is a product with a power of `T`, so sheaves split
into the weights of `T`, one at each of the points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `MainEquivalence.distinctSpreadMap X f κ`: the map over the tuples of distinct points.
* `MainEquivalence.isPointwiseEquivalence_distinctSpread_prod`: the product with a power of `T`.
* `MainEquivalence.hasWeightsAlong_distinctSpreadMap`: the weights.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor AlgebraicGeometry
open Limits (pullback pullback.fst pullback.snd pullback.lift pullback.lift_fst pullback.lift_snd
  pullback.condition pullback.hom_ext Fan IsLimit productIsProduct)

noncomputable section

open InfinityCat.mappingFibration in
/-- The values of a map followed by a map of targets. -/
theorem InfinityCat.mappingFibration.comp_evalMap {S : SSet.{u}} {N W V : Over S} (f : W ⟶ V)
    {r : pullback (mappingFibration N W).hom N.hom ⟶ pullback (mappingFibration N V).hom N.hom}
    (h₁ : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (postcomp N f).left)
    (h₂ : r ≫ pullback.snd _ _ = pullback.snd _ _) : r ≫ evalMap N V = evalMap N W ≫ f.left := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  have e₁ : pairLeft (r.app n p) = (postcomp N f).left.app n (pairLeft p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) p
  have e₂ : pairRight (r.app n p) = pairRight p :=
    congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) p)
  refine (evalSimplex_congr e₁ e₂ (h := pairRight_hom (r.app n p)) (h' := pairRight_hom p)).trans ?_
  exact SSet.yonedaEquiv_comp (pullback.lift (𝟙 _) (pairRight p)
    ((pairRight_hom p).trans (Category.id_comp _).symm).symm ≫
      constantTriple N (pairLeft p).base ≫ (pairLeft p).map.left) f.left

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {V T W W' : Prestack k}

/-- The map of a map of targets over the tuples of distinct points. -/
def distinctSpreadMap (f : W ⟶ W') (κ : Type u) : distinctSpread X W κ ⟶ distinctSpread X W' κ :=
  subprestack.map (subprestack.preimage_closed distinctPoints_closed (spreadProj X W' κ))
    (spreadMap X f κ) (subprestack.preimage_closed distinctPoints_closed (spreadProj X W κ))
    fun x hx => by
      have h := congrArg (fun g : spreadPrestack X W κ ⟶ tuplesDeRham X κ =>
        (Hom.points g).app (op (SimplexCategory.mk 0)) x) (spreadMap_proj X f κ)
      exact Eq.mpr (congrArg (· ∈ distinctPoints X κ) h) hx

theorem distinctSpreadMap_inclusion (f : W ⟶ W') (κ : Type u) :
    distinctSpreadMap X f κ ≫ distinctSpreadInclusion X W' κ =
      distinctSpreadInclusion X W κ ≫ spreadMap X f κ :=
  subprestack.map_ι _ _ _ _

theorem distinctSpreadMap_proj (f : W ⟶ W') (κ : Type u) :
    distinctSpreadMap X f κ ≫ distinctSpreadProj X W' κ = distinctSpreadProj X W κ := by
  have h (W : Prestack k) := subprestack.map_ι distinctPoints_closed (spreadProj X W κ)
    (subprestack.preimage_closed distinctPoints_closed (spreadProj X W κ)) fun _ h => h
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((cancel_mono
    (InfinityCat.fullSubcomplex (tuplesDeRham X κ).points (distinctPoints X κ)).ι).1 ?_))
  refine congrArg Hom.points (?_ : (distinctSpreadMap X f κ ≫ distinctSpreadProj X W' κ) ≫
    distinctInclusion X κ = distinctSpreadProj X W κ ≫ distinctInclusion X κ)
  rw [Category.assoc, h, ← Category.assoc, distinctSpreadMap_inclusion, Category.assoc,
    spreadMap_proj, h]

/-- The value at an entry of the tuple, followed by a map of targets. -/
theorem spreadMap_entryValue (f : W ⟶ W') {κ : Type u} (i : κ) :
    spreadMap X f κ ≫ entryValue X W' i = entryValue X W i ≫ f := by
  let F := (Over.pullback (tuplesDeRham X κ).proj).map f.hom
  let P := InfinityCat.mappingFibration.postcomp (incidenceDeRham X κ) F
  let r : pullback _ (incidenceDeRham X κ).hom ⟶ pullback _ (incidenceDeRham X κ).hom :=
    pullback.lift (pullback.fst _ _ ≫ P.left) (pullback.snd _ _) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Over.w P)).trans pullback.condition))
  have hr := InfinityCat.mappingFibration.comp_evalMap F (r := r) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)
  have h : P.left ≫ entryPair X W' i = entryPair X W i ≫ r := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.comp_id _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Over.w P)).trans (Eq.symm ?_))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _))
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ?_))
  refine Eq.trans (congrArg (entryPair X W i ≫ ·) ?_) (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans ?_)
  refine (Category.assoc _ _ _).trans
    (Eq.trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)) (Category.assoc _ _ _).symm)

/-- Maps into a product followed by a map into a product on the second factor. -/
theorem prodLift_prodMap {Y P D A U : Prestack k} (a : Y ⟶ P) (d : Y ⟶ D) (q : D ⟶ A) (r : D ⟶ U) :
    prod.lift a d ≫ prod.map (𝟙 P) (prod.lift q r) =
      prod.lift a (prod.lift (d ≫ q) (d ≫ r)) := by
  have h : d ≫ prod.lift q r = prod.lift (d ≫ q) (d ≫ r) := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, prod.lift_fst])
    (by rw [Category.assoc, prod.lift_snd, prod.lift_snd])
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.comp_id,
      prod.lift_fst]
  · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, prod.lift_snd, h]

/-- The product with a pointwise equivalence is one. -/
theorem isPointwiseEquivalence_prodMap_right {A B : Prestack k} (D : Prestack k) {e : A ⟶ B}
    (he : IsPointwiseEquivalence e) : IsPointwiseEquivalence (prod.map (𝟙 D) e) := by
  have h : prod.map (𝟙 D) e = (prodSwap D A).hom ≫ prod.map e (𝟙 D) ≫ (prodSwap B D).hom := by
    refine prod.hom_ext ?_ ?_ <;> rw [Category.assoc, Category.assoc, prodSwap, prodSwap]
    · rw [prod.lift_fst, prod.map_snd, prod.map_fst, ← Category.assoc, prod.lift_snd]
    · rw [prod.lift_snd, prod.map_snd, prod.map_fst, ← Category.assoc, prod.lift_fst]
  rw [h]
  exact (isPointwiseEquivalence_of_isIso _).comp
    ((he.prodMap D).comp (isPointwiseEquivalence_of_isIso _))

/-- A product of two powers is a power of the product. -/
theorem exists_isLimit_prod {κ : Type u} {A B : Prestack k} {a : κ → (A ⟶ T)} {b : κ → (B ⟶ V)}
    (hA : IsLimit (Fan.mk A a)) (hB : IsLimit (Fan.mk B b)) : Nonempty (IsLimit
      (Fan.mk (prod A B) fun i => prod.lift (prod.snd A B ≫ b i) (prod.fst A B ≫ a i))) := by
  refine ⟨Fan.IsLimit.mk _ (fun s => prod.lift
    (hA.lift (Fan.mk _ fun i => s.proj i ≫ prod.snd V T))
    (hB.lift (Fan.mk _ fun i => s.proj i ≫ prod.fst V T))) (fun s i => ?_) fun s m hm => ?_⟩
  · refine prod.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.lift_fst _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (prod.lift_snd _ _)).trans ?_)
      exact hB.fac _ ⟨i⟩
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prod.lift_snd _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (prod.lift_fst _ _)).trans ?_)
      exact hA.fac _ ⟨i⟩
  · refine prod.hom_ext ((hA.uniq (Fan.mk _ fun i => s.proj i ≫ prod.snd V T) _ ?_).trans
      (prod.lift_fst _ _).symm) ((hB.uniq (Fan.mk _ fun i => s.proj i ≫ prod.fst V T) _ ?_).trans
        (prod.lift_snd _ _).symm)
    · rintro ⟨i⟩
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ _) (hm i)))
      exact (congrArg (m ≫ ·) (prod.lift_snd _ _).symm).trans (Category.assoc _ _ _).symm
    · rintro ⟨i⟩
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ _) (hm i)))
      exact (congrArg (m ≫ ·) (prod.lift_fst _ _).symm).trans (Category.assoc _ _ _).symm

variable [CharZero k] [IsSeparated X.hom] (hV : IsDerivedStack V.obj) (hT : IsDerivedStack T.obj)
  {κ : Type u}

include hV hT in
/-- **Over the tuples of distinct points** `(V × T)_{X^κ}` is the product of `V_{X^κ}` with a power
of `T`. -/
theorem isPointwiseEquivalence_distinctSpread_prod [Finite κ] {P : Prestack k} {p : κ → (P ⟶ T)}
    (hP : IsLimit (Fan.mk P p)) : IsPointwiseEquivalence (prod.lift
      (hP.lift (Fan.mk _ fun i => distinctSpreadInclusion X (prod V T) κ ≫
        entryValue X (prod V T) i ≫ prod.snd V T)) (distinctSpreadMap X (prod.fst V T) κ)) := by
  have := hasFiniteProducts_prestack k
  have hQ := productIsProduct fun _ : κ => V
  obtain ⟨hB⟩ := exists_isLimit_prod hP hQ
  refine (isPointwiseEquivalence_prodMap_right P
    (isPointwiseEquivalence_distinctSpread (X := X) hV hQ)).of_comp_right ?_
  refine Eq.mpr (congrArg IsPointwiseEquivalence ((prodLift_prodMap _ _ _ _).trans ?_))
    (isPointwiseEquivalence_distinctSpread (X := X)
      (LanglandsTheory.isDerivedStack_baseProd hV hT) hB).lift_assoc
  have h (i : κ) := hB.fac (Fan.mk _ fun i => distinctSpreadInclusion X (prod V T) κ ≫
    entryValue X (prod V T) i) ⟨i⟩
  refine congrArg₂ prod.lift (hP.hom_ext fun ⟨i⟩ => ?_) (congrArg₂ prod.lift
    (hQ.hom_ext fun ⟨i⟩ => ?_) (distinctSpreadMap_proj X _ κ))
  · refine (hP.fac _ ⟨i⟩).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.snd V T) (h i)).symm.trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (prod.lift_snd _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hQ.fac _ ⟨i⟩)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ entryValue X V i)
      (distinctSpreadMap_inclusion X (prod.fst V T) κ)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (spreadMap_entryValue X (prod.fst V T) i)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.fst V T) (h i)).symm.trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (prod.lift_fst _ _)

include hV hT in
/-- **Over the tuples of distinct points** sheaves on `(V × T)_{X^κ}` split into weights along the
projection to `V_{X^κ}`, if they do on products with `T`. -/
theorem hasWeightsAlong_distinctSpreadMap {L : Type*} {c : L → SheafClasses T}
    (hc : HasWeights T c) (κ : Type u) [Fintype κ] :
    HasWeightsAlong (distinctSpreadMap X (prod.fst V T) κ) fun l : κ → L =>
      pullbackClass (distinctSpreadInclusion X (prod V T) κ)
        (spreadClass X fun i => pullbackClass (prod.snd V T) (c (l i))) := by
  have := hasFiniteProducts_prestack k
  have hP := productIsProduct fun _ : κ => T
  refine (hc.pi κ hP _ _ (isPointwiseEquivalence_distinctSpread_prod X hV hT hP)).reindex
    (Equiv.refl _) fun l => ?_
  rw [spreadClass, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass]
  refine congrArg (pullbackClass · _) ?_
  exact (Category.assoc _ _ _).trans (hP.fac (Fan.mk _ fun i => distinctSpreadInclusion X _ κ ≫
    entryValue X (prod V T) i ≫ prod.snd V T) ⟨i⟩).symm

end MainEquivalence
