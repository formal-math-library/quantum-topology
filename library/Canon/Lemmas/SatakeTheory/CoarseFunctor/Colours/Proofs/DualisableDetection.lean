import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ProductDetection
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctCharacters
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Generation

/-!
# Dualisable sheaves detect sheaves on the spread prestack

Let `B` be a perfect stack, as the classifying stack of a reductive group.  Sheaves `V i` on `B`,
one for each entry, give a sheaf `O(V)` on `B_{X^ι}`: the product of the pullbacks along the values
at the entries.  A sheaf on `B_{X^ι}` without maps from `O(V) ⊗ p^* N`, for `V` in a family of
dualisable sheaves that detects zero on `B` and `N` a sheaf on the tuples of points, is zero.  Over
tuples of distinct points `B_{X^ι}` is a product with a power of `B`, and on a diagonal the sheaves
at the entries that come together are multiplied.

## Main definitions

* `SatakeTheory.CoarseFunctor.spreadClass X v`: the class of `O(V)`;
* `SatakeTheory.CoarseFunctor.spreadFunctor X v`: the functor `N ↦ O(V) ⊗ p^* N`.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_of_spreadFunctor`: detection.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsStatement LanglandsSpectral LanglandsTheory.Kashiwara SatakeTheory.Tori SSet

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- The class on `B_{X^ι}` of a family of classes on `B`: the product of their pullbacks along the
values at the entries. -/
def spreadClass (v : ι → SheafClasses B) : SheafClasses (spreadPrestack X B ι) :=
  ∏ i, pullbackClass (entryValue X B i) (v i)

/-- **Restriction of the class of a family to a diagonal.** -/
theorem pullbackClass_spreadDiagonal_spreadClass [DecidableEq κ] (φ : ι → κ)
    (v : ι → SheafClasses B) :
    pullbackClass (spreadDiagonal X B φ) (spreadClass X v) =
      spreadClass X fun c => ∏ i with φ i = c, v i := by
  simp only [spreadClass, map_prod]
  rw [← Finset.prod_fiberwise _ φ]
  refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun i hi => ?_
  obtain rfl := (Finset.mem_filter.1 hi).2
  exact (pullbackClass_pullbackClass _ _ _).trans
    (congrArg (pullbackClass · _) (spreadDiagonal_entryValue X B φ i))

/-- The functor `N ↦ O(V) ⊗ p^* N` from sheaves on the tuples of points. -/
abbrev spreadFunctor (v : ι → SheafClasses B) :
    qcohHo.obj (op (tuplesDeRham X ι)) ⥤ qcohHo.obj (op (spreadPrestack X B ι)) :=
  sheafPullback (spreadProj X B ι) ⋙ tensorClass (spreadClass X v)

/-- The functor `N ↦ O(V) ⊗ p^* N` over the tuples of distinct points. -/
abbrev distinctFunctor (v : ι → SheafClasses B) :
    qcohHo.obj (op (distinctTuples X ι)) ⥤ qcohHo.obj (op (distinctSpread X B ι)) :=
  sheafPullback (distinctSpreadProj X B ι) ⋙
    tensorClass (pullbackClass (distinctSpreadInclusion X B ι) (spreadClass X v))

omit [Fintype ι] in
/-- Tensoring with a class sends zero to zero. -/
theorem isZero_tensorClass {Y : Prestack k} (c : SheafClasses Y) {Z : qcohHo.obj (op Y)}
    (hZ : IsZero Z) : IsZero ((tensorClass c).obj Z) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (isStableCategory_qcoh Y).quasicategory
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨o, rfl⟩ := Quotient.exists_rep c
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
  have h := isZero_obj_of_isEquivalence (toSheafColours Y) hZ
  have h' : IsZero ((tensorRight o).obj ((toSheafColours Y).obj Z)) :=
    (RK1.isZero_tensor_qcoh (isCoCartesianFamily_moduleFamilyProj k) o h).of_iso (β_ _ _)
  exact IsZero.of_full_of_faithful_of_isZero (toSheafColours Y) _ (h'.of_iso (i.app Z).symm)

section Loci

variable {W : ClassicalPrestack k} {S O : Set W.obj} {U P : Prestack k} {p : U ⟶ P}
  {t : P ⟶ deRham W} (h : CutOut W S O)

include h in
/-- A sheaf supported on a locus stays so after pullback and tensoring. -/
theorem acyclicOver_twist (c : SheafClasses U) {N : qcohHo.obj (op P)} (hN : AcyclicOver t O N) :
    AcyclicOver (p ≫ t) O ((sheafPullback p ⋙ tensorClass c).obj N) := by
  have hA := subprestack.preimage_closed h.deRhamSet_open_closed t
  have hA' := subprestack.preimage_closed h.deRhamSet_open_closed (p ≫ t)
  refine (isZero_sheafPullback_subprestackMap_iff hA' _).1 ?_
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (subprestack.map_ι hA p hA' fun _ hx => hx).symm c
  have h₀ : IsZero ((sheafPullback (subprestackMap P hA)).obj N) :=
    (isZero_sheafPullback_subprestackMap_iff hA N).2 hN
  have h₁ := isZero_sheafPullback (subprestack.map hA p hA' fun _ hx => hx) h₀
  have h₂ := isZero_tensorClass (pullbackClass (subprestackMap U hA') c) h₁
  exact (θ.app N).isZero_iff.2 h₂

end Loci

/-- Families on the classes of an equivalence relation are products over the classes. -/
theorem exists_prod_class {M L J : Type*} [CommMonoid M] [Fintype J] {c : L → M} {l₀ : L}
    (h₀ : c l₀ = 1) (r : Setoid J) [DecidableEq (Quotient r)] (l' : Quotient r → L) :
    ∃ l : J → L, (fun b => ∏ i with Quotient.mk r i = b, c (l i)) = c ∘ l' := by
  classical
  refine ⟨fun i => if (Quotient.mk r i).out = i then l' (Quotient.mk r i) else l₀,
    funext fun b => ?_⟩
  refine (Finset.prod_eq_single_of_mem b.out (by simp) fun i hi hne => ?_).trans ?_
  · obtain rfl := (Finset.mem_filter.1 hi).2
    simpa [hne.symm] using h₀
  · simp

variable {L : Type*} {c : L → SheafClasses B} {l₀ : L}

/-- **Restriction to a diagonal** of a sheaf without maps from families is zero when sheaves on the
prestack of the classes are detected by families. -/
theorem isZero_restrictTo_of_spreadFunctor [IsProper X.hom] (h₀ : c l₀ = 1) (r : Setoid ι)
    [Fintype (Quotient r)] {Z : qcohHo.obj (op (spreadPrestack X B ι))}
    (hZ : ∀ (l : ι → L) N, Subsingleton ((spreadFunctor X (c ∘ l)).obj N ⟶ Z))
    (h : ∀ Z' : qcohHo.obj (op (spreadPrestack X B (Quotient r))),
      (∀ (l : Quotient r → L) N, Subsingleton ((spreadFunctor X (c ∘ l)).obj N ⟶ Z')) → IsZero Z') :
    IsZero ((restrictTo (spreadProj X B ι ≫ tuplesToPower X ι) (cutOut_constantOn r)).obj Z) := by
  classical
  obtain ⟨E, hE, e⟩ := exists_sheafPullback_spreadDiagonal_eq (X := X) B r
  obtain ⟨E', hE', e'⟩ := exists_sheafPullback_tuplesDiagonal_eq (X := X) r
  refine IsZero.of_full_of_faithful_of_isZero E _ ?_
  have hΔ := congrArg (fun F : _ ⥤ _ => F.obj Z) e
  refine hΔ ▸ h _ fun l' N' => ?_
  obtain ⟨l, hl⟩ := exists_prod_class h₀ r l'
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_acyclicOver_restrictTo_iso (tuplesToPower X ι)
    (cutOut_constantOn r) (E'.objPreimage N')
  have iN : (sheafPullback (tuplesDiagonal X (Quotient.mk r : ι → Quotient r))).obj N ≅ N' :=
    eqToIso (congrArg (fun F : _ ⥤ _ => F.obj N) e') ≪≫ E'.mapIso i ≪≫ E'.objObjPreimageIso N'
  have hs := ((acyclicOver_twist (p := spreadProj X B ι) (cutOut_constantOn r)
    (spreadClass X (c ∘ l)) hN).subsingleton_restrictTo_iff (cutOut_constantOn r)).2 (hZ l N)
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (show spreadDiagonal X B (Quotient.mk r : ι → Quotient r) ≫ spreadProj X B ι =
      spreadProj X B (Quotient r) ≫ tuplesDiagonal X (Quotient.mk r) from
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext
          (isPullback_spreadDiagonal X B Quotient.mk_surjective).w))
    (spreadClass X (c ∘ l))
  have hc : pullbackClass (spreadDiagonal X B (Quotient.mk r)) (spreadClass X (c ∘ l)) =
      spreadClass X (c ∘ l') :=
    (pullbackClass_spreadDiagonal_spreadClass X (Quotient.mk r) (c ∘ l)).trans
      (congrArg (spreadClass X) hl)
  have hF : ∀ F : _ ⥤ qcohHo.obj (op (spreadPrestack X B (Quotient r))),
      F = restrictTo (spreadProj X B ι ≫ tuplesToPower X ι) (cutOut_constantOn r) ⋙ E →
        Subsingleton (F.obj ((spreadFunctor X (c ∘ l)).obj N) ⟶ F.obj Z) := by
    rintro _ rfl
    exact (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm.subsingleton
  have hN' := hF _ e
  let ψ : (spreadFunctor X (c ∘ l')).obj N' ≅ (sheafPullback (spreadDiagonal X B
      (Quotient.mk r : ι → Quotient r))).obj ((spreadFunctor X (c ∘ l)).obj N) :=
    (spreadFunctor X (c ∘ l')).mapIso iN.symm ≪≫ eqToIso (congrArg (fun c => (tensorClass c).obj
      ((sheafPullback (spreadProj X B (Quotient r))).obj _)) hc).symm ≪≫ (θ.app N).symm
  exact ψ.homFromEquiv.subsingleton

/-- Over the tuples of distinct points, the families are restrictions. -/
theorem exists_distinctFunctor_iso [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (v : ι → SheafClasses B) (N : qcohHo.obj (op (distinctTuples X ι))) :
    ∃ N', Nonempty ((distinctFunctor X v).obj N ≅
      (sheafPullback (distinctSpreadInclusion X B ι)).obj ((spreadFunctor X v).obj N')) := by
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_subprestackMap (Y := tuplesDeRham X ι)
    distinctPoints_closed (isAffineMorphism_dgPointsMap_distinctInclusion X ι)
  have := @Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _ adj hR hR'
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (subprestack.map_ι distinctPoints_closed (spreadProj X B ι)
      (subprestack.preimage_closed distinctPoints_closed (spreadProj X B ι)) fun _ h => h).symm
    (spreadClass X v)
  exact ⟨_, ⟨(distinctFunctor X v).mapIso (asIso (adj.counit.app N)).symm ≪≫ (θ.app _).symm⟩⟩

/-- **Families detect sheaves on the spread prestack** when they do over the tuples of distinct
points of every finite set. -/
theorem isZero_of_distinctFunctor [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (h₀ : c l₀ = 1)
    (hD : ∀ (K : Type u) [Fintype K] (G : qcohHo.obj (op (distinctSpread X B K))),
      (∀ (l : K → L) N, Subsingleton ((distinctFunctor X (c ∘ l)).obj N ⟶ G)) → IsZero G)
    {Z : qcohHo.obj (op (spreadPrestack X B ι))}
    (hZ : ∀ (l : ι → L) N, Subsingleton ((spreadFunctor X (c ∘ l)).obj N ⟶ Z)) : IsZero Z := by
  induction h : Fintype.card ι using Nat.strong_induction_on generalizing ι with | h n ih => ?_
  have hS : ∀ r : Setoid ι, ⊥ < r → IsZero ((restrictTo (spreadProj X B ι ≫ tuplesToPower X ι)
      (cutOut_constantOn r)).obj Z) := fun r hr => by
    have := Fintype.ofFinite (Quotient r)
    refine isZero_restrictTo_of_spreadFunctor X h₀ r hZ fun Z' hZ' => ih _ ?_ hZ' rfl
    exact h ▸ Fintype.card_lt_of_surjective_not_injective _ Quotient.mk_surjective fun hinj =>
      hr.not_ge fun _ _ hij => hinj (Quotient.sound hij)
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage (spreadProj X B ι)
  have h₁ := @isIso_unit_of_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj hR hR' _ _ Z
    fun K f hK => eq_zero_of_isZero_distinct X hψ hS hK f
  have h₂ : IsZero ((sheafPullback (distinctSpreadInclusion X B ι)).obj Z) := hD ι _ fun l N => by
    obtain ⟨N', ⟨e⟩⟩ := exists_distinctFunctor_iso X (c ∘ l) N
    exact (e.homFromEquiv.trans ((adj.homEquiv _ _).trans
      (asIso (adj.unit.app Z)).homToEquiv.symm)).subsingleton_congr.2 (hZ l N')
  exact (IsZero.iff_id_eq_zero Z).2 ((asIso (adj.unit.app Z)).homToEquiv.injective
    ((adj.homEquiv _ _).symm.injective (h₂.eq_of_src _ _)))

/-- **Dualisable sheaves detect sheaves on the spread prestack**: if they detect zero on a perfect
stack `B`, a sheaf on `B_{X^ι}` without maps from `O(V) ⊗ p^* N` for families `V` of them is
zero. -/
theorem isZero_of_spreadFunctor [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (hB : IsPerfectArtinStack B) (hB' : IsDerivedStack B.obj) {x : L → sheafColours B}
    (hx : ∀ l, ∃ A, Nonempty (ExactPairing (x l) A))
    (hdet : ∀ W, (∀ l, Subsingleton (x l ⟶ W)) → IsZero W) (h₀ : toSkeleton (x l₀) = 1)
    {Z : qcohHo.obj (op (spreadPrestack X B ι))}
    (hZ : ∀ (l : ι → L) N, Subsingleton
      ((spreadFunctor X fun i => toSkeleton (x (l i))).obj N ⟶ Z)) : IsZero Z := by
  refine isZero_of_distinctFunctor X (c := fun l => toSkeleton (x l)) h₀ (fun K _ G hG => ?_) hZ
  have := hasFiniteProducts_prestack k
  have hP := productIsProduct fun _ : K => B
  obtain ⟨o, ho⟩ := exists_toSkeleton_eq fun l : K → L =>
    pullbackClass (distinctSpreadInclusion X B K) (spreadClass X fun i => toSkeleton (x (l i)))
  refine (detectZero_sheafPullback (detectZero_power hB hx hdet K hP
    (isPointwiseEquivalence_distinctSpread (X := X) hB' hP) (o := o) fun l => ?_) ho).isZero G hG
  rw [ho, spreadClass, map_prod]
  refine Finset.prod_congr rfl fun i _ => (pullbackClass_pullbackClass _ _ _).trans ?_
  exact congrArg (pullbackClass · _) (hP.fac (Fan.mk _ fun i =>
    distinctSpreadInclusion X B K ≫ entryValue X B i) ⟨i⟩).symm

end SatakeTheory.CoarseFunctor

end
