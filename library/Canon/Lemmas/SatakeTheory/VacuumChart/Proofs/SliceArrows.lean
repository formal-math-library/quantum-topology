import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RankOneArrows
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalCohomology
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalQuotient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.Retract
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.ClosedRestriction
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceOperators

/-!
# Arrows on a slice

Let the Koszul complexes of the operators of a slice on the cohomology of a complex over the
differential operators be exact in all degrees but one, or let the complex have cohomology in one
degree only. Then the arrows of one degree from a module of rank one to the restriction of the
complex to the slice vanish exactly if the Koszul complex of one cohomology module is exact in one
degree.

## Main results

* `SatakeTheory.CoarseFunctor.eq_zero_of_isExactAt`
* `SatakeTheory.CoarseFunctor.forall_eq_zero_iff_isExactAt`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals DerivedCategory
open PointModels (inverseImageComplexes)
open SatakeTheory.CoarseFunctor.Detect (sumObj sumι sumπ sumDiff sumMap)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)

namespace SatakeTheory.CoarseFunctor

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
  {c : CoordinateSystem k R (Fin n)}

/-- The sum of the images of coordinates is the product with the ideal which they generate. -/
theorem mem_imageSum_sliceEnd_iff {s : Set (Fin n)} {a : Fin n → k}
    {M : ModuleCat.{u} (differentialOperators k R)} {t : Finset (Fin n)} (ht : ∀ i ∈ t, i ∉ s)
    (x : M) : x ∈ Koszul.imageSum (sliceEnd c s a M) t ↔
      x ∈ (Ideal.span (c.coord '' t) • ⊤ : Submodule R M) := by
  have h {i : Fin n} (hi : i ∈ t) (x : M) : sliceEnd c s a M i x = c.coord i • x := by
    refine (congrArg (· • x) (sliceOperator_of_notMem (c := c) (a := a) (ht i hi))).trans ?_
    exact mulOperator_smul M _ x
  rw [Koszul.mem_imageSum_iff]
  constructor
  · rintro ⟨b, rfl⟩
    refine sum_mem fun i hi => ?_
    rw [h hi]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_image_of_mem _ hi)) trivial
  · intro hx
    rw [← Koszul.mem_imageSum_iff]
    refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) fun y z hy hz => add_mem hy hz
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' R).1 hr
    refine Koszul.mem_imageSum_iff.2 ⟨fun i => b i • y, ?_⟩
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h hi, smul_smul, smul_eq_mul, mul_comm]

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  [Algebra.Smooth k R] {P : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}

/-- Total complexes on the inverse image of a complex and on the inverse image of its direct sum. -/
theorem isTotallyExactAt_inverseImage_iff {m : ℕ} (v : Fin m → differentialOperators k A)
    (s : Finset (Fin m)) (q : ℤ) :
    Koszul.IsTotallyExactAt (Koszul.sumDelta ((inverseImageComplexes k R A).obj P))
        (Koszul.sumOp _ v) (Koszul.sumProj _) s q ↔
      Koszul.IsTotallyExactAt
        ((inverseImage k R A).map (sumDiff P)).hom.toAddMonoidHom.toIntLinearMap
        (fun i => Module.toModuleEnd ℤ ((inverseImage k R A).obj (sumObj P)) (v i))
        (fun j =>
          ((inverseImage k R A).map (sumπ P j ≫ sumι P j)).hom.toAddMonoidHom.toIntLinearMap)
        s q := by
  refine Koszul.isTotallyExactAt_iff_of_bijective
    (g := (sumMap (inverseImage k R A) P).hom.toAddMonoidHom.toIntLinearMap)
    (Detect.bijective_sumMap_inverseImage k A P) (fun i _ => LinearMap.ext fun x => ?_)
    (LinearMap.ext fun x => ?_) (fun j => LinearMap.ext fun x => ?_) q
  · exact (map_smul (sumMap (inverseImage k R A) P).hom (v i) x).symm
  · exact congr($((Detect.sumDiff_sumMap (inverseImage k R A) P).symm) x)
  · have h1 : sumMap (inverseImage k R A) P ≫ (inverseImage k R A).map (sumπ P j ≫ sumι P j) =
        (sumπ _ j ≫ sumι _ j) ≫ sumMap (inverseImage k R A) P := by
      rw [Functor.map_comp, ← Category.assoc, Detect.sumMap_map_sumπ, Category.assoc,
        Detect.sumι_sumMap]
      rfl
    exact congr($h1 x)

variable [CharZero k] {m : ℕ} {σ : Fin m ↪o Fin n} {c' : CoordinateSystem k A (Fin m)}

/-- **The total complexes of a complex of projective modules and of its restriction to a slice.** -/
theorem isTotallyExactAt_slice_iff (h : Function.Surjective (algebraMap R A))
    (hker : RingHom.ker (algebraMap R A) = Ideal.span (c.coord '' (Set.range σ)ᶜ))
    (hc' : ∀ i, c'.coord i = algebraMap R A (c.coord (σ i))) (hP : ∀ j, Projective (P.X j))
    (a : Fin n → k) {q q' : ℤ} (hq : q + m = q' + n) :
    Koszul.IsTotallyExactAt (Koszul.sumDelta P) (Koszul.sumOp P (sliceOperator c (Set.range σ) a))
        (Koszul.sumProj P) Finset.univ q ↔
      Koszul.IsTotallyExactAt (Koszul.sumDelta ((inverseImageComplexes k R A).obj P))
        (Koszul.sumOp _ (sliceOperator c' Set.univ (a ∘ σ))) (Koszul.sumProj _) Finset.univ q' := by
  classical
  let S : Finset (Fin n) := (Finset.univ.map σ.toEmbedding)ᶜ
  have hS {i : Fin n} : i ∈ S ↔ i ∉ Set.range σ := by simp [S]
  have hS' : (S : Set (Fin n)) = (Set.range σ)ᶜ := Set.ext fun i => hS
  have h0 (l : Fin n) (hl : l ∉ Set.range σ) : IsScalarTower.toAlgHom k R A (c.coord l) = 0 :=
    hker.ge (Ideal.subset_span (Set.mem_image_of_mem _ hl))
  let N := (inverseImage k R A).obj (sumObj P)
  let v' := sliceOperator c' Set.univ (a ∘ σ)
  let f' : Fin n → Module.End ℤ N := Function.extend σ (fun i => Module.toModuleEnd ℤ N (v' i)) 0
  have hf' : f' ∘ σ = fun i => Module.toModuleEnd ℤ N (v' i) := Function.extend_comp σ.injective _ _
  have hPj (j : ℤ) : Module.Projective (differentialOperators k R) (P.X j) :=
    (IsProjective.iff_projective _).2 (hP j)
  have : Projective (sumObj P) := (IsProjective.iff_projective _).1 inferInstance
  have h1 := Koszul.isTotallyExactAt_compl_iff (s := S) (f' := f')
    (g := (inverseImageUnit A (sumObj P)).toIntLinearMap)
    (δ' := ((inverseImage k R A).map (sumDiff P)).hom.toAddMonoidHom.toIntLinearMap)
    (π' := fun j =>
      ((inverseImage k R A).map (sumπ P j ≫ sumι P j)).hom.toAddMonoidHom.toIntLinearMap)
    (Koszul.isGrading_sumProj P (sliceOperator c (Set.range σ) a))
    (fun i j => (commute_sliceOperator _ a i j).map (Module.toModuleEnd ℤ (sumObj P)))
    (Koszul.sumDelta_comp_sumDelta P) (Koszul.commute_sumDelta_sumOp P _)
    (fun i hi t ht hit x hx => by
      have ht' (i) (hi : i ∈ t) : i ∉ Set.range σ := hS.1 (ht hi)
      rw [mem_imageSum_sliceEnd_iff ht'] at hx ⊢
      refine mem_smul_top_of_mulOperator_coord_smul_mem c (s := t) hit ?_
      rwa [← sliceOperator_of_notMem (a := a) (hS.1 hi)])
    (inverseImageUnit_surjective _ h) (Submodule.ext fun x => by
      refine (Algebra.one_tmul_eq_zero_iff_of_surjective h x).trans ?_
      rw [mem_imageSum_sliceEnd_iff fun i => hS.1, hker, hS']
      rfl)
    (fun j hj => by
      obtain ⟨i, rfl⟩ := not_not.1 fun h => hj (hS.2 h)
      refine (congrArg (· ∘ₗ _) (congrFun hf' i)).trans (LinearMap.ext fun x => ?_)
      exact smul_inverseImageUnit _ (sliceOperator_comp (σ := σ.toEmbedding) h0 hc'
        (fun i => iff_of_true (Set.mem_range_self i) trivial) (fun i => rfl) i) x) rfl
    (fun j => rfl) q'
  have hq' : q = q' + S.card := by
    have h2 : m ≤ n := by simpa using Fintype.card_le_of_injective σ σ.injective
    have h3 : S.card = n - m := by simp [S, Finset.card_compl]
    omega
  rw [hq', isTotallyExactAt_inverseImage_iff, ← hf', ← Koszul.isTotallyExactAt_map_iff,
    ← compl_compl (Finset.univ.map σ.toEmbedding)]
  exact h1

variable (c) {A : Type u} [CommRing A] [Algebra k A] {c' : CoordinateSystem k A (Fin m)}
  {f : R →ₐ[k] A} [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Arrows

variable (hf : Function.Surjective f)
  (hker : RingHom.ker f = Ideal.span (c.coord '' (Set.range σ)ᶜ))
  (hc' : ∀ i, c'.coord i = f (c.coord (σ i)))
  {E : ModuleCat.{u} (differentialOperators k A)} {g : E}
  (hg : ∀ x : E, ∃! r : A, mulOperator (k := k) r • g = x) {a : Fin n → k}
  (ha : ∀ i, c'.derivOperator i • g = algebraMap k (differentialOperators k A) (a (σ i)) • g)
  {L : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}

include hf hker hc' hg ha

/-- Arrows from a module of rank one to the restriction to a slice and the total complexes of a
resolution. -/
private theorem exists_forall_eq_zero_iff_isTotallyExactAt :
    ∃ P : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ,
      (∀ (q : ℤ) (p : ℕ), Koszul.IsExactAt (sliceEnd c (Set.range σ) a (P.homology q))
        Finset.univ p ↔ Koszul.IsExactAt (sliceEnd c (Set.range σ) a ((homologyFunctor
          (ModuleCat.{u} (differentialOperators k R)) q).obj L)) Finset.univ p) ∧
      ∀ {j q : ℤ}, q + m = j + n →
        ((∀ φ : (singleFunctor _ 0).obj E ⟶ ((derivedPullback f).obj L)⟦j⟧, φ = 0) ↔
          Koszul.IsTotallyExactAt (Koszul.sumDelta P) (Koszul.sumOp P
            (sliceOperator c (Set.range σ) a)) (Koszul.sumProj P) Finset.univ q) := by
  obtain ⟨P, hP, e₁, e₂, -⟩ := exists_projective_derivedPullback f L
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let b (q : ℤ) : P.homology q ≅ (homologyFunctor _ q).obj L :=
    ((homologyFunctorFactors _ q).app P).symm ≪≫ (homologyFunctor _ q).mapIso e₁
  refine ⟨P, fun q => Koszul.isExactAt_iff_of_bijective
    (g := (b q).toLinearEquiv.toLinearMap.toAddMonoidHom.toIntLinearMap)
    (b q).toLinearEquiv.bijective
    (fun i _ => LinearMap.ext fun x => ((b q).toLinearEquiv.map_smul _ x).symm), fun {j q} hq => ?_⟩
  have hk (x : k) : c'.differentialFrame.coeff (algebraMap k A x) = algebraMap k _ x :=
    mulOperator.commutes x
  have h1 := c'.differentialFrame.forall_eq_zero_iff_isTotallyExactAt hg
    (a := fun i => algebraMap k A (a (σ i))) (fun i => (ha i).trans (by rw [hk]))
    ((inverseImageComplexes k R A).obj P) j
  have h2 : (fun i => c'.differentialFrame.op i - c'.differentialFrame.coeff
      (algebraMap k A (a (σ i)))) = sliceOperator c' Set.univ (a ∘ σ) :=
    funext fun i => (congrArg (c'.derivOperator i - ·) (hk _)).trans
      (sliceOperator_of_mem (c := c') (a := a ∘ σ) (Set.mem_univ i)).symm
  rw [h2, ← isTotallyExactAt_slice_iff hf hker hc' hP a hq] at h1
  rw [← h1]
  let e := (shiftFunctor _ j).mapIso e₂
  exact ⟨fun h φ => (cancel_mono e.hom).1 ((h _).trans Limits.zero_comp.symm),
    fun h φ => (cancel_mono e.inv).1 ((h _).trans Limits.zero_comp.symm)⟩

/-- **No arrows of one degree from a module of rank one to the restriction to a slice**, if the
Koszul complexes of the cohomology are exact in all bidegrees of this total degree. -/
theorem eq_zero_of_isExactAt {j q : ℤ} (hp : ∀ p : ℕ, Koszul.IsExactAt (sliceEnd c (Set.range σ) a
      ((homologyFunctor (ModuleCat.{u} (differentialOperators k R)) (q - p)).obj L)) Finset.univ p)
    (hq : q + m = j + n) (φ : (singleFunctor _ 0).obj E ⟶ ((derivedPullback f).obj L)⟦j⟧) :
    φ = 0 := by
  obtain ⟨P, hb, h⟩ := exists_forall_eq_zero_iff_isTotallyExactAt c hf hker hc' hg ha (L := L)
  exact (h hq).2 (Koszul.isTotallyExactAt_of_isExactAt_homology P (commute_sliceOperator _ a)
    fun p => (hb _ p).2 (hp p)) φ

/-- **Arrows of one degree from a module of rank one to the restriction to a slice.** -/
theorem forall_eq_zero_iff_isExactAt {p₀ : ℕ} {j q : ℤ}
    (hp : ∀ q' ≠ q, ∀ p ≠ p₀, Koszul.IsExactAt (sliceEnd c (Set.range σ) a
      ((homologyFunctor (ModuleCat.{u} (differentialOperators k R)) q').obj L)) Finset.univ p)
    (hq : q + p₀ + m = j + n) :
    (∀ φ : (singleFunctor _ 0).obj E ⟶ ((derivedPullback f).obj L)⟦j⟧, φ = 0) ↔
      Koszul.IsExactAt (sliceEnd c (Set.range σ) a ((homologyFunctor
        (ModuleCat.{u} (differentialOperators k R)) q).obj L)) Finset.univ p₀ := by
  obtain ⟨P, hb, h⟩ := exists_forall_eq_zero_iff_isTotallyExactAt c hf hker hc' hg ha (L := L)
  have hq' : q + p₀ - p₀ = q := add_sub_cancel_right _ _
  rw [h hq, Koszul.isTotallyExactAt_iff_isExactAt_homology P (commute_sliceOperator _ a) (q + p₀)
    fun q' hq'' p hp' => (hb q' p).2 (hp q' (hq' ▸ hq'') p hp'), hb, hq']

end Arrows

end SatakeTheory.CoarseFunctor

end
