import Canon.Lemmas.PointedMorita.Proofs.DisjointCubes
import Canon.Lemmas.PointedMorita.Proofs.FactorizationSegal

/-!
# Constructible factorization algebras on several copies of Euclidean space

A tuple of constructible factorization algebras on `ℝⁿ`, `n ≥ 1`, comes from a constructible
factorization algebra on the disjoint union of several copies of `ℝⁿ`.  The tuple defines an algebra
on the families of open subsets of the union.  The copies are disjoint cubes in `ℝⁿ`, so this
algebra gives one on the boxes in `ℝⁿ`, which extends to a factorization algebra on `ℝⁿ`; the part
of the latter in the cubes is the required factorization algebra.

## Main results

* `FactorizationHomology.IsCopies.exists_of_unionMaps`: algebras on the copies come from one on
  their union.
* `FactorizationHomology.Stratification.exists_isConstructible_images`: constructible factorization
  algebras on the copies come from one on their union.
* `FactorizationHomology.isEquivalence_factorizationCategories_of_colimits`: the infinity-category
  of constructible factorization algebras on several copies of `ℝⁿ` is a product.
-/

universe u

open CategoryTheory HigherCat SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace InfinityCat
open Checks.FactorizationUnions (isCoCartesianEdge_app_of_unions)
open InfinityCat.Rectification (partMap)

noncomputable section

namespace FactorizationHomology

/-- Equivalent maps invert the same edges. -/
theorem isInvertibleEdge_app_iff_of_equivalent {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g) (x : X _⦋1⦌) :
    IsInvertibleEdge (Edge.mk' (f.app _ x)) ↔ IsInvertibleEdge (Edge.mk' (g.app _ x)) := by
  have key := isInvertibleEdge_map_iff_of_areNaturallyEquivalent h (Edge.mk' x)
  constructor
  · refine fun h => isInvertibleEdge_of_edge_eq ?_ (key.1 (isInvertibleEdge_of_edge_eq ?_ h))
    all_goals rfl
  · refine fun h => isInvertibleEdge_of_edge_eq ?_ (key.2 (isInvertibleEdge_of_edge_eq ?_ h))
    all_goals rfl

section

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {r : ℕ} {V : SSet.{u}}
  {q : V ⟶ nerve FinPtd.{u}}

/-- A map over `N(Fin_*)` that turns disjoint unions into tensor products is a map of operads. -/
theorem isOperadMap_of_mem_unionMaps {A : nerve (OpenFam X) ⟶ V}
    (h : A ≫ q = nerveMap (OpenFam.index X)) (hA : A ∈ unionMaps q) :
    IsOperadMap (OpenFam.proj X) q A := by
  refine ⟨h, fun e he => ⟨?_, ?_⟩⟩
  · exact (congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom
      (NatTrans.congr_app h (op ⦋1⦌)) e)).mpr he.1
  · obtain ⟨U, W, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine hA f fun b x hx => ?_
    obtain ⟨a, ha, -⟩ := he.1 b
    exact ⟨a, ha, OpenFam.mem_eq_of_isInertEdgeOver he ha ▸ hx⟩

/-- **Algebras on the copies come from one on their union.** -/
theorem IsCopies.exists_of_unionMaps {e : Fin r → Z → X} {c : Fin r → Opens Z →o Opens X}
    {s : Fin r → Opens X →o Opens Z} (h : IsCopies e c s) [hq : IsSymmetricMonoidal q]
    {B : Fin r → (nerve (OpenFam Z) ⟶ V)} (hB : ∀ i, B i ≫ q = nerveMap (OpenFam.index Z))
    (hu : ∀ i, B i ∈ unionMaps q) :
    ∃ A : nerve (OpenFam X) ⟶ V, A ≫ q = nerveMap (OpenFam.index X) ∧ A ∈ unionMaps q ∧
      ∀ i, AreNaturallyEquivalentOver q (nerveMap (images h i) ≫ A) (B i) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  let K : SSet.{u} := nerve (Discrete PUnit.{u + 1})
  let k : K _⦋0⦌ := ComposableArrows.mk₀ ⟨⟨⟩⟩
  obtain ⟨A, hA, e⟩ := h.exists_of_images (K := K) (B := fun i => fst _ K ≫ B i) fun i =>
    keepsUnions_iff.2 ⟨by rw [Category.assoc, hB], fun k => by
      rw [lift_fst_assoc, Category.id_comp]
      exact hu i⟩
  refine ⟨lift (𝟙 _) (SSet.const k) ≫ A, ?_, (keepsUnions_iff.1 hA).2 k, fun i => ?_⟩
  · rw [Category.assoc, hA.comp_eq, lift_fst_assoc, Category.id_comp]
  · have h' := (e i).precomp_of_quasicategory (lift (𝟙 _) (SSet.const k))
    rwa [lift_fst_assoc, Category.id_comp, lift_whiskerRight_assoc, Category.id_comp] at h'

end

namespace Stratification

variable {n m r : ℕ}

/-- The restriction to the families of open subsets of the copy `i`. -/
def toCopies (n : ℕ) {r : ℕ} (i : Fin r) :
    nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ nerve (OpenFam (Copies.{u} n r)) :=
  nerveMap (OpenFam.mapOpens (copies {i}) (isPreimageMap_copies {i}).disjoint)

theorem toCopies_images (i : Fin r) (X : Stratification n m) :
    toCopies.{u} n (0 : Fin 1) ≫ nerveMap ((isCopies r X).images i) = toCopies n i := by
  refine nerveMap_mapOpens_congr (P := (preimage (SegalGamma.segalMorphism r i) (𝟙 X)).comp
    (copies {(0 : Fin 1)})) (OrderHom.ext _ _ (funext fun U => ?_)) (fun U V h =>
      disjoint_preimage _ _ _ _ ((isPreimageMap_copies {0}).disjoint U V h)) _
  refine Opens.ext (Set.ext fun p => ((isCopies r X).mem_image (i := i)).trans ?_)
  exact ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨rfl, hq.2⟩,
    fun hp => ⟨(0, p.2), ⟨rfl, hp.2⟩, Prod.ext hp.1.symm rfl⟩⟩

/-- The families of open subsets of one copy are those of `ℝⁿ`. -/
theorem exists_comp_toCopies (n : ℕ) : ∃ w : nerve (OpenFam (Copies.{u} n (1 : ℕ))) ⟶ _,
    w ≫ toCopies n (0 : Fin 1) = 𝟙 _ := by
  let P : Opens (Copies.{u} n (1 : ℕ)) →o Opens (ULift.{u} (Fin n → ℝ)) :=
    OrderHomClass.toOrderHom (Opens.comap ⟨fun x => ((0 : Fin 1), x), Continuous.prodMk_right _⟩)
  have hP (U V : Opens (Copies.{u} n (1 : ℕ))) (h : Disjoint (U : Set (Copies.{u} n (1 : ℕ))) V) :
      Disjoint (P U : Set (ULift.{u} (Fin n → ℝ))) (P V) := Disjoint.preimage (Prod.mk 0) h
  refine ⟨nerveMap (OpenFam.mapOpens P hP), nerveMap_mapOpens_congr (P := (copies {0}).comp P)
    (Q := OrderHom.id) (OrderHom.ext _ _ (funext fun U => ?_)) (fun U V h =>
      (isPreimageMap_copies {0}).disjoint _ _ (hP U V h)) fun _ _ h => h⟩
  ext ⟨i, x⟩
  obtain rfl := Subsingleton.elim i (0 : Fin 1)
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

variable {X : Stratification n m} {𝒯 : Set (Set (Fin n))}
  {C : SymmetricMonoidalInfinityCategory.{u + 1}} (hC : IsGood C.proj)
  (hn : 1 ≤ n) {A : nerve (OpenFam (Copies.{u + 1} n r)) ⟶ C.total} {i : Fin r}
  {B : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total} (hB : IsFactorizationAlgebra C B)
  (e : AreNaturallyEquivalentOver C.proj (toCopies n i ≫ A) B)

include hC hB e

/-- An algebra on the copies that is constructible on the copy `i`, read in the cubes, inverts the
inclusions of basic boxes that meet the cube `i` and contain the same marks. -/
theorem isInvertibleEdge_inCubes {k : ℕ} {Y : Stratification n k}
    (hY : ∀ i : Fin r, ∀ d, (2 * i : ℝ) ∈ Y.marks d ∧ (2 * i + 1 : ℝ) ∈ Y.marks d)
    (hX : ∀ i : Fin r, ∀ d, ∀ t ∈ X.marks d, slab i t ∈ Y.marks d)
    (hBX : ∀ (U W : Opens (ULift.{u + 1} (Fin n → ℝ))) (h : U ≤ W), IsOpenBox U → IsOpenBox W →
      X.MeetSameFlats 𝒯 U W → IsInvertibleEdge (Edge.mk' (B.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))))
    {b c : RnBox n} (hc : c ∈ Y.basicBoxes) (h : b.openSet ≤ c.openSet)
    (hbc : ∀ T, c.Meets Y.marks T → b.Meets Y.marks T) {x : Fin n → ℝ} (hx : x ∈ cubePart i c) :
    IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((inCubes hn).monotone h)))))) := by
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  have h' := le_of_openSet_le h
  have hcut := cubePart_mono i h'
  have key : ∀ {V V' W W' : Opens (Copies.{u + 1} n r)} (_ : V = V') (_ : W = W') (h : V ≤ W)
      (h' : V' ≤ W'), ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h)) =
        ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h')) := by
    rintro _ _ _ _ rfl rfl _ _
    rfl
  obtain ⟨p, hp, hpc⟩ := exists_mem_cubePart hY hX hc h' hbc hx
  refine isInvertibleEdge_of_edge_eq (congrArg (A.app _) (key (inCubes_eq hY hn
    (RnBox.IsBasic.of_le hc h') hp).symm (inCubes_eq hY hn hc hx).symm _ _))
      ((isInvertibleEdge_restrict_iff {i} ((BoxesIn.liftOpens.{u + 1} n).monotone hcut)).1
        ((isInvertibleEdge_app_iff_of_equivalent e.areNaturallyEquivalent _).2 ?_))
  refine isInvertibleEdge_of_isWeakEquivalence_level hC X.isBoxBasis_basicBoxes
    (X.meetsOnce_of_mem_basicBoxes 𝒯) hB (fun b _ c hc hbc hm => hBX _ _ hbc (isOpenBox_openSet b)
      (isOpenBox_openSet c) (meetSameFlats_openSet hc hbc hm)) hcut ?_
  exact (cubeScaling hp fun d t ht hti => hpc d t ht
    (Ioo_subset_of_le h' d hti)).isWeakEquivalence_level X.isBoxBasis_basicBoxes
      (X.meetsOnce_of_mem_basicBoxes 𝒯) (cubeScaling (hcut hp) hpc) hcut (cubePart i b).isOpen
        (cubePart i c).isOpen

/-- A factorization algebra on `ℝⁿ` that agrees on boxes with an algebra in the cubes agrees with it
on the copies on which the latter is constructible. -/
theorem areNaturallyEquivalentOver_toCopies
    (hBX : ∀ (U W : Opens (ULift.{u + 1} (Fin n → ℝ))) (h : U ≤ W), IsOpenBox U → IsOpenBox W →
      X.MeetSameFlats 𝒯 U W → IsInvertibleEdge (Edge.mk' (B.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))))
    {L : Set (RnBox n)} (hL : IsBoxBasis L)
    {F : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total} (hF : IsFactorizationAlgebra C F)
    (eF : AreNaturallyEquivalentOver C.proj (boxPartι L ≫ F)
      (boxPartι L ≫ nerveMap (OpenFam.mapOpens (inCubes hn) (disjoint_inCubes hn)) ≫ A)) :
    AreNaturallyEquivalentOver C.proj
      (toCopies n i ≫ nerveMap (OpenFam.mapOpens (cubes hn) (isPreimageMap_cubes hn).disjoint) ≫ F)
        B := by
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  let P := toCopies.{u + 1} n i ≫
    nerveMap (OpenFam.mapOpens (cubes (r := r) hn) (isPreimageMap_cubes hn).disjoint)
  let L' := X.basicBoxes ∩ {b | cubeBox i b ∈ L}
  have hP : ∀ v, IsBoxVertex L' v → IsBoxVertex L (P.app _ v) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨⟨⟨s.obj.card, fun a => cubeBox i (s.obj.box a)⟩, fun a => (s.property a).2⟩,
      ComposableArrows.ext₀ (congrArg (OpenFam.mk s.obj.card) (funext fun a => ?_))⟩
    exact cubes_copies hn i _
  have h : P ≫ nerveMap (OpenFam.mapOpens (inCubes hn) (disjoint_inCubes hn)) = toCopies n i :=
    nerveMap_mapOpens_congr (P := (inCubes hn).comp ((cubes (r := r) hn).comp (copies {i})))
      (OrderHom.ext _ _ (funext fun _ => inCubes_cubes hn _)) (fun U V h => disjoint_inCubes hn _ _
        ((isPreimageMap_cubes hn).disjoint _ _ ((isPreimageMap_copies {i}).disjoint U V h))) _
  have h₁ := eF.precomp_of_quasicategory (partMap P hP)
  have h₂ := e.precomp_of_quasicategory (boxPartι L')
  refine (areNaturallyEquivalentOver_of_boxPartι (Iso.refl _) hC
    (X.isBoxBasis_basicBoxes.inter (isBoxBasis_cubeBox hL i))
    (fun b hb => X.meetsOnce_of_mem_basicBoxes 𝒯 b hb.1) hB
    ((hF.comp_mapOpens (isPreimageMap_cubes hn)).comp_mapOpens (isPreimageMap_copies {i}))
    (fun U V f hf => X.isCoCartesianEdge_of_constructible 𝒯 hB.1 hBX
      (U := ⟨U.obj, fun a => (U.property a).1⟩) (V := ⟨V.obj, fun a => (V.property a).1⟩)
      (ObjectProperty.homMk f.hom) hf) ?_).symm_of_nerve
  rw [← h] at h₂
  exact (h₁.trans_of_nerve h₂).symm_of_nerve

omit hB e in
include hn in
/-- **Constructible factorization algebras on the copies come from one on their union.** -/
theorem exists_isConstructible_images
    {B : Fin r → (nerve (OpenFam (Copies.{u + 1} n (1 : ℕ))) ⟶ C.total)}
    (hB : ∀ i, X.IsConstructible 𝒯 C (B i)) : ∃ A, X.IsConstructible 𝒯 C A ∧
      ∀ i, AreNaturallyEquivalentOver C.proj (nerveMap ((isCopies r X).images i) ≫ A) (B i) := by
  have : IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  obtain ⟨A, hA, hAu, eA⟩ := (isCopies r X).exists_of_unionMaps (q := C.proj)
    (fun i => (hB i).1.1.1) fun i _ _ f hf => isCoCartesianEdge_app_of_unions (hB i).1 f hf
  have hB' (i : Fin r) : IsFactorizationAlgebra C (toCopies n (0 : Fin 1) ≫ B i) :=
    (hB i).1.comp_mapOpens (isPreimageMap_copies {0})
  have e (i : Fin r) : AreNaturallyEquivalentOver C.proj (toCopies n i ≫ A)
      (toCopies n (0 : Fin 1) ≫ B i) := by
    rw [← toCopies_images i X, Category.assoc]
    exact (eA i).precomp_of_quasicategory _
  let S : Finset ℝ := Finset.univ.biUnion fun i : Fin r =>
    {2 * (i : ℝ), 2 * (i : ℝ) + 1} ∪ Finset.univ.biUnion fun d => (X.marks d).image (slab i)
  obtain ⟨Y, hYS⟩ := exists_forall_marks_eq n S
  have hY (i : Fin r) (d : Fin n) : (2 * i : ℝ) ∈ Y.marks d ∧ (2 * i + 1 : ℝ) ∈ Y.marks d := by
    rw [hYS]
    constructor <;> exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, by simp⟩
  have hX (i : Fin r) (d : Fin n) (t : ℝ) (ht : t ∈ X.marks d) : slab i t ∈ Y.marks d := by
    rw [hYS]
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨d, Finset.mem_univ d, Finset.mem_image_of_mem _ ht⟩)⟩
  have hA' := OpenFam.isOperadMap_mapOpens (inCubes hn) (disjoint_inCubes hn)
    (isOperadMap_of_mem_unionMaps hA hAu)
  obtain ⟨F, hF, -, eF⟩ := exists_factorizationAlgebra_of_boxBasis (Iso.refl _) hC
    Y.isBoxBasis_basicBoxes (Y.meetsOnce_of_mem_basicBoxes Set.univ)
    (boxPartι _ ≫ nerveMap (OpenFam.mapOpens (inCubes hn) (disjoint_inCubes hn)) ≫ A)
    (by rw [Category.assoc, hA'.1]; rfl)
    (fun U V f hf => (hA'.2 _ (isInertEdgeOver_selectionEdge f hf)).2)
    fun U V f hf => isCoCartesianEdge_selectionEdge_of_reindexing hA' f hf.1 fun a b hab => by
      have h : (U.obj.box a).openSet ≤ (V.obj.box b).openSet :=
        ((BoxTuple.toOpens.{u + 1} _).map f).2.1 a b hab
      have e₁ := congrArg (A.app (op ⦋1⦌)) (InfinityCat.nerveMap_app_mk₁
        (OpenFam.mapOpens (inCubes hn) (disjoint_inCubes hn)) (OpenFam.single.map (homOfLE h)))
      refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) e₁.symm ?_
      by_cases hi : ∃ i : Fin r, (cubePart i (V.obj.box b) : Set (Fin n → ℝ)).Nonempty
      · obtain ⟨i, x, hx⟩ := hi
        refine isInvertibleEdge_inCubes (𝒯 := 𝒯) hC hn (hB' i) (e i) hY hX
          (fun U W h hU hW hUW => ?_) (V.property b) h (fun T => hf.2 a b hab T trivial) hx
        exact (isInvertibleEdge_restrict_iff {0} h).2 ((hB i).2 {0} U W h hU hW hUW)
      · have he : inCubes (r := r) hn (V.obj.box b).openSet ≤ inCubes hn (U.obj.box a).openSet :=
          fun p hp => absurd ⟨p.1, _, hp⟩ hi
        have : IsIso (homOfLE ((inCubes (r := r) hn).monotone h)) :=
          ⟨homOfLE he, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
        refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_edgeMk_of_isIso
          (OpenFam.single.map (homOfLE ((inCubes (r := r) hn).monotone h)))).map A)
        rfl
  have hF' := hF.comp_mapOpens (isPreimageMap_cubes (r := r) hn)
  have hBX (i : Fin r) (U W : Opens (ULift.{u + 1} (Fin n → ℝ))) (h : U ≤ W) (hU : IsOpenBox U)
      (hW : IsOpenBox W) (hUW : X.MeetSameFlats 𝒯 U W) :=
    (isInvertibleEdge_restrict_iff {0} h).2 ((hB i).2 {0} U W h hU hW hUW)
  have eF' (i : Fin r) := areNaturallyEquivalentOver_toCopies hC hn (hB' i) (e i) (hBX i)
    Y.isBoxBasis_basicBoxes hF eF
  refine ⟨_, ⟨hF', fun a U W h hU hW hUW => isInvertibleEdge_copies hF' h a fun i _ =>
    (isInvertibleEdge_restrict_iff {i} h).1 ((isInvertibleEdge_app_iff_of_equivalent
      (eF' i).areNaturallyEquivalent _).2 ((isInvertibleEdge_restrict_iff {0} h).2
        ((hB i).2 {0} U W h hU hW hUW)))⟩, fun i => ?_⟩
  obtain ⟨w, hw⟩ := exists_comp_toCopies.{u + 1} n
  have h := (eF' i).precomp_of_quasicategory w
  rwa [← toCopies_images i X, Category.assoc, ← Category.assoc w, ← Category.assoc w, hw,
    Category.id_comp, Category.id_comp] at h

end Stratification

open Stratification

/-- **The infinity-category of constructible factorization algebras on several copies of `ℝⁿ`** is
the product of those on the copies, if `n ≥ 1` and the tensor product keeps colimits. -/
theorem isEquivalence_factorizationCategories_of_colimits {n m : ℕ}
    {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u + 1}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u + 1}}
    (hn : 1 ≤ n) (𝒯 : Set (Set (Fin n))) (hπ : ∀ l, IsSymmetricMonoidal (π.app l))
    (hC : IsGood (π.app (op (zeroIndex m))))
    (hdeg : ∀ l e, IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e)) (r : ℕ)
    (X : Stratification n m) :
    IsEquivalence (Limits.Pi.lift fun i : Fin r =>
      (factorizationCategories π 𝒯 (hπ _)).map (X := ((r : ℕ), X)) (Y := ((1 : ℕ), X))
        (SegalGamma.segalMorphism r i, 𝟙 X)) :=
  isEquivalence_factorizationCategories 𝒯 hπ hdeg r X fun _ hB =>
    exists_isConstructible_images (C := ⟨_, _, hπ _⟩) hC hn hB

end FactorizationHomology
