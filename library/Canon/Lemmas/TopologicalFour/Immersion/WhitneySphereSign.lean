/-
The sign of the double point of the Whitney sphere.
-/
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.TopologicalFour.Immersion.HalfSpaceModels

/-!
# The sign of the double point of the Whitney sphere

The sign of a meeting is positive when positive bases of the two tangent spaces give together a
positive basis of the target.  At the double point of the Whitney sphere in the half-space, with
the standard orientations, this gives the sign `1`, in either order of the two poles.

* `Manifold.intersectionSign_eq_one_of_det_pos`: the sign of a meeting from positive bases.
* `TopologicalFour.HalfSpaceModels.intersectionSign_whitneySphere`: all the signs of the Whitney
  sphere with itself.
-/

open scoped Manifold
open Module

noncomputable section

namespace TopologicalFour

section Bases

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N} {f : A → N} {g : B → N} {a : A} {b : B}

/-- The sign of a meeting is `1` when the images of positive bases of the two tangent spaces,
first the first, have positive determinant in a positive basis of the target. -/
theorem intersectionSign_eq_one_of_det_pos
    (bA : Basis (Fin (finrank ℝ EA)) ℝ EA) (bB : Basis (Fin (finrank ℝ EB)) ℝ EB)
    (bN : Basis (Fin (finrank ℝ EN)) ℝ EN) (hd : finrank ℝ (EA × EB) = finrank ℝ EN)
    (hA : bA.orientation = (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a))
    (hB : bB.orientation = (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b))
    (hN : bN.orientation =
      (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a)))
    (hfg : f a = g b)
    (hdet : 0 < bN.det fun k => Manifold.sumDeriv IA IB IN f g a b
      ((bA.prod bB).reindex (_root_.Orientation.finSumFinrankEquiv ℝ EA EB) (Fin.cast hd.symm k))) :
    Manifold.intersectionSign oA oB oN f g a b = 1 := by
  classical
  set S := Manifold.sumDeriv IA IB IN f g a b with hS
  set P := (bA.prod bB).reindex (_root_.Orientation.finSumFinrankEquiv ℝ EA EB) with hP
  have hu := bN.is_basis_iff_det (v := fun k => S (P (Fin.cast hd.symm k)))
  obtain ⟨hli, hsp⟩ := hu.2 (Ne.isUnit (ne_of_gt hdet))
  have hsurj : Function.Surjective S := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact LinearMap.mem_range_self S _
  have hbij : Function.Bijective S :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hsurj, hsurj⟩
  unfold Manifold.intersectionSign
  rw [dif_pos ⟨hfg, hbij⟩]
  refine if_pos ?_
  change _root_.Orientation.congr (LinearEquiv.ofBijective S hbij)
    (_root_.Orientation.prod (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
      (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) = _
  rw [← hA, ← hB, ← hN, _root_.Orientation.prod_basis_orientation, ← hP,
    _root_.Orientation.congr_basis_orientation, eq_comm, Basis.orientation_eq_iff_det_pos]
  refine lt_of_lt_of_eq hdet ?_
  congr 1
  funext k
  simp [Fin.cast]

end Bases

namespace HalfSpaceModels

attribute [local instance] fact_finrank

/-- The standard orientation of the half-space. -/
def halfSpaceOrientation : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4) :=
  Manifold.Orientation.ofModel (𝓡∂ 4)
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).orientation

/-- A positive basis of the tangent plane at a pole, given by two horizontal vectors. -/
theorem exists_basis_at_pole (s : Sphere) (v : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (hv : LinearIndependent ℝ v)
    (hs : ∀ j, inner ℝ (s : EuclideanSpace ℝ (Fin 3)) (v j) = 0)
    (hpos : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (Fin.cons (s : EuclideanSpace ℝ (Fin 3)) v)) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b.orientation = (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) from
        (Manifold.sphereOrientation 2).toFun s) ∧
      ∀ j : Fin 2, inclusionDeriv s (b (finCongr finrank_euclideanSpace_fin.symm j)) = v j := by
  obtain ⟨b, hb⟩ := Manifold.exists_basis_tangentSpace_sphere 2 s v hv hs
  refine ⟨b, (Manifold.basis_orientation_eq_sphereOrientation_iff 2 s b).2 ?_, hb⟩
  convert hpos using 3
  funext j
  exact hb j

/-- The sum of the differentials of the Whitney sphere at a meeting. -/
theorem sumDeriv_whitneySphere (s t : Sphere) (u v : EuclideanSpace ℝ (Fin 2)) :
    Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) whitneySphere whitneySphere s t (u, v) =
      whitneyDeriv s (inclusionDeriv s u) + whitneyDeriv t (inclusionDeriv t v) := by
  rw [Manifold.sumDeriv_apply, (hasMFDerivAt_whitneySphere s).mfderiv,
    (hasMFDerivAt_whitneySphere t).mfderiv]
  rfl

/-- The image of a vector of the first tangent plane. -/
theorem sumDeriv_prod_inl (s t : Sphere) {ι κ : Type*} (b : Basis ι ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : Basis κ ℝ (EuclideanSpace ℝ (Fin 2))) (i : ι) :
    Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) whitneySphere whitneySphere s t
        ((b.prod c) (Sum.inl i)) = whitneyDeriv s (inclusionDeriv s (b i)) := by
  rw [show (b.prod c) (Sum.inl i) = (b i, 0) from Prod.ext (Basis.prod_apply_inl_fst _ _ _)
    (Basis.prod_apply_inl_snd _ _ _), sumDeriv_whitneySphere, map_zero, map_zero, add_zero]

/-- The image of a vector of the second tangent plane. -/
theorem sumDeriv_prod_inr (s t : Sphere) {ι κ : Type*} (b : Basis ι ℝ (EuclideanSpace ℝ (Fin 2)))
    (c : Basis κ ℝ (EuclideanSpace ℝ (Fin 2))) (i : κ) :
    Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) whitneySphere whitneySphere s t
        ((b.prod c) (Sum.inr i)) = whitneyDeriv t (inclusionDeriv t (c i)) := by
  rw [show (b.prod c) (Sum.inr i) = (0, c i) from Prod.ext (Basis.prod_apply_inr_fst _ _ _)
    (Basis.prod_apply_inr_snd _ _ _), sumDeriv_whitneySphere, map_zero, map_zero, zero_add]

/-- The pole with its two horizontal vectors in positive order. -/
theorem exists_basis_northPole :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b.orientation = (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) from
        (Manifold.sphereOrientation 2).toFun northPole) ∧
      inclusionDeriv northPole (b (finCongr finrank_euclideanSpace_fin.symm 0)) = !₂[1, 0, 0] ∧
      inclusionDeriv northPole (b (finCongr finrank_euclideanSpace_fin.symm 1)) = !₂[0, 1, 0] := by
  have hv : LinearIndependent ℝ
      (![!₂[1, 0, 0], !₂[0, 1, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    exact ⟨by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h,
      by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h⟩
  obtain ⟨b, hb, hb'⟩ := exists_basis_at_pole northPole _ hv
    (fun j => by fin_cases j <;> simp [northPole, PiLp.inner_apply, Fin.sum_univ_three])
    (by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, northPole])
  exact ⟨b, hb, by simpa using hb' 0, by simpa using hb' 1⟩

/-- The other pole with its two horizontal vectors in positive order. -/
theorem exists_basis_southPole :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b.orientation = (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) from
        (Manifold.sphereOrientation 2).toFun southPole) ∧
      inclusionDeriv southPole (b (finCongr finrank_euclideanSpace_fin.symm 0)) = !₂[0, 1, 0] ∧
      inclusionDeriv southPole (b (finCongr finrank_euclideanSpace_fin.symm 1)) = !₂[1, 0, 0] := by
  have hv : LinearIndependent ℝ
      (![!₂[0, 1, 0], !₂[1, 0, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    exact ⟨by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h,
      by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h⟩
  obtain ⟨b, hb, hb'⟩ := exists_basis_at_pole southPole _ hv
    (fun j => by fin_cases j <;> simp [southPole, PiLp.inner_apply, Fin.sum_univ_three])
    (by
      rw [Basis.det_apply, Matrix.det_fin_three]
      simp [Basis.toMatrix_apply, southPole])
  exact ⟨b, hb, by simpa using hb' 0, by simpa using hb' 1⟩

/-- A determinant in the standard basis of four-space, indexed by the dimension. -/
theorem det_reindex_basisFun {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Fin 4 ≃ ι)
    (w : ι → EuclideanSpace ℝ (Fin 4)) :
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.reindex e).det w =
      Matrix.det (Matrix.of fun i j => w (e j) i) := by
  rw [Basis.det_reindex, Basis.det_apply]
  congr 1

theorem finSumFinrankEquiv_symm_cast
    (hd : finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (j : Fin 4) :
    (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).symm
        (Fin.cast hd (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm j)) =
      ![Sum.inl (finCongr finrank_euclideanSpace_fin.symm 0),
        Sum.inl (finCongr finrank_euclideanSpace_fin.symm 1),
        Sum.inr (finCongr finrank_euclideanSpace_fin.symm 0),
        Sum.inr (finCongr finrank_euclideanSpace_fin.symm 1)] j := by
  rw [Equiv.symm_apply_eq]
  fin_cases j <;> ext <;> simp [_root_.Orientation.finSumFinrankEquiv]

/-- **The double point is positive**, in either order of the poles. -/
theorem intersectionSign_whitneySphere_poles :
    Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        halfSpaceOrientation whitneySphere whitneySphere northPole southPole = 1 ∧
      Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        halfSpaceOrientation whitneySphere whitneySphere southPole northPole = 1 := by
  obtain ⟨bN, hN, hN0, hN1⟩ := exists_basis_northPole
  obtain ⟨bS, hS, hS0, hS1⟩ := exists_basis_southPole
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  constructor
  · refine intersectionSign_eq_one_of_det_pos bN bS _ hd hN hS rfl
      ((whitneySphere_eq_iff _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_
    rw [det_reindex_basisFun]
    have hcol : ∀ j : Fin 4, Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) whitneySphere whitneySphere
        northPole southPole (((bN.prod bS).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _))
          (Fin.cast hd.symm (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm j))) =
        ![!₂[1, 1, 0, 0], !₂[0, 0, 1, 1], !₂[0, 0, 1, -1], !₂[1, -1, 0, 0]] j := by
      intro j
      rw [Basis.reindex_apply, finSumFinrankEquiv_symm_cast]
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, sumDeriv_prod_inl,
          sumDeriv_prod_inr, hN0, hN1, hS0, hS1] <;>
        (ext i; fin_cases i <;> simp [whitneyDeriv_apply, northPole, southPole])
    simp only [hcol]
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    norm_num
  · refine intersectionSign_eq_one_of_det_pos bS bN _ hd hS hN rfl
      ((whitneySphere_eq_iff _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))) ?_
    rw [det_reindex_basisFun]
    have hcol : ∀ j : Fin 4, Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) whitneySphere whitneySphere
        southPole northPole (((bS.prod bN).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _))
          (Fin.cast hd.symm (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm j))) =
        ![!₂[0, 0, 1, -1], !₂[1, -1, 0, 0], !₂[1, 1, 0, 0], !₂[0, 0, 1, 1]] j := by
      intro j
      rw [Basis.reindex_apply, finSumFinrankEquiv_symm_cast]
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, sumDeriv_prod_inl,
          sumDeriv_prod_inr, hS0, hS1, hN0, hN1] <;>
        (ext i; fin_cases i <;> simp [whitneyDeriv_apply, northPole, southPole])
    simp only [hcol]
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]

/-- At equal points the sheets are not transverse, so the sign is `0`. -/
theorem intersectionSign_whitneySphere_self (s : Sphere) :
    Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
      halfSpaceOrientation whitneySphere whitneySphere s s = 0 := by
  refine Manifold.intersectionSign_of_not_bijective fun h => ?_
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have h1 : ((u, -u) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 0 := by
    refine h.1 ?_
    rw [map_zero, sumDeriv_whitneySphere]
    simp
  simpa [u] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    p.1 0) h1

/-- All the signs of the Whitney sphere with itself: `1` at the two ordered pairs of poles and
`0` elsewhere. -/
theorem intersectionSign_whitneySphere (p : Sphere × Sphere) [Decidable (p = (northPole, southPole))]
    [Decidable (p = (southPole, northPole))] :
    Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        halfSpaceOrientation whitneySphere whitneySphere p.1 p.2 =
      if p = (northPole, southPole) then 1 else if p = (southPole, northPole) then 1 else 0 := by
  obtain ⟨s, t⟩ := p
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1
    exact intersectionSign_whitneySphere_poles.1
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h2
    exact intersectionSign_whitneySphere_poles.2
  · by_cases he : whitneySphere s = whitneySphere t
    · rcases (whitneySphere_eq_iff s t).1 he with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact intersectionSign_whitneySphere_self s
      · exact absurd rfl h1
      · exact absurd rfl h2
    · exact Manifold.intersectionSign_of_ne he

/-- The signs over the ordered pairs of different points add up to `2`. -/
theorem finsum_intersectionSign_whitneySphere :
    (∑ᶠ p : {p : Sphere × Sphere // p.1 ≠ p.2},
      Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        halfSpaceOrientation whitneySphere whitneySphere p.1.1 p.1.2) = 2 := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s :=
    {⟨(northPole, southPole), northPole_ne_southPole⟩,
      ⟨(southPole, northPole), northPole_ne_southPole.symm⟩}) fun p hp => ?_]
  · rw [Finset.sum_pair fun h => northPole_ne_southPole
        (congrArg Prod.fst (congrArg Subtype.val h)),
      intersectionSign_whitneySphere_poles.1, intersectionSign_whitneySphere_poles.2]
    rfl
  · simp only [Function.mem_support] at hp
    rw [intersectionSign_whitneySphere] at hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff]
    split_ifs at hp with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd rfl hp

end HalfSpaceModels

end TopologicalFour
