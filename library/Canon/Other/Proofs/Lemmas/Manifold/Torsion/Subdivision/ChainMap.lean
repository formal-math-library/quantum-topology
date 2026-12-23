import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LiftCongr
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.Lifts
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.LocalComplex

/-!
# The chain map from a complex to its subdivision over the covering

When the lifted new cells lie in the lifted old cells carrying them, an old lifted cell is
congruent to the integral combination of the new lifted cells in it, and the differential of the
subdivision is given by the incidence numbers inside each old cell and otherwise moves to cells
with carriers of lower dimension.
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}

namespace MaximalAbelianCover

/-- The boundary of a lifted cell lies over the skeleton below. -/
theorem d_toChain_simplex_mem (P : MaximalAbelianCover X x) {n : ℕ} {a : Cell X n}
    (L : CellLift P n a) :
    (singularChainComplex P.Total).d n (n - 1) (SingularSimplex.toChain L.simplex) ∈
      chainsWithin (P.skeletonPreimage n) (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    show singularBoundary _ n _ ∈ _
    rw [← ContinuousMap.comp_id L.simplex, ← pushChain_toChain, ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin _ ?_ (singularBoundary_id_mem_simplexFrontier n)
    rintro t ⟨i, hi⟩
    show P.proj (L.map (simplexToCube (n + 1) t)) ∈
      (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X)
    rw [L.proj_map]
    exact cellMap_mem_skeletonLT_of_norm_eq _ (norm_simplexToCube_of_eq_zero t hi)

end MaximalAbelianCover

namespace CellularSubdivision

open MaximalAbelianCover

variable (X' : CellularSubdivision X)
  {P : MaximalAbelianCover X x} (K : CellularChainComplex P)
  (K' : CellularChainComplex (X'.cover P))

/-- The cellular complex of the subdivision over the group ring of the complex. -/
def newComplex : BasedChainComplex (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :=
  K'.complex

/-- The dimension of the carrier of an indexed new cell. -/
def level (i : ℕ) (l : Fin (K'.complex.rank i)) : ℕ :=
  (X'.carrier ⟨i, K'.order i l⟩).1

open Classical in
/-- The incidence numbers of the oriented new cells within the old cells. -/
def localMatrix (i : ℕ) :
    Matrix (Fin (K'.complex.rank i)) (Fin (K'.complex.rank (i + 1))) ℤ :=
  Matrix.of fun l j =>
    if X'.carrier ⟨i, K'.order i l⟩ = X'.carrier ⟨i + 1, K'.order (i + 1) j⟩ then
      (K'.orientation i l : ℤ) * (K'.orientation (i + 1) j : ℤ) *
        cellIncidence (K'.order (i + 1) j) (K'.order i l)
    else 0

/-- The coefficients of the oriented old cells among the oriented new cells. -/
def transferMatrix (i : ℕ) :
    Matrix (Fin ((X'.newComplex K').rank i)) (Fin (K.complex.rank i)) ℤ :=
  Matrix.of fun l k =>
    (K'.orientation i l : ℤ) * (K.orientation i k : ℤ) * X'.coeff (K.order i k) (K'.order i l)

/-- The range of a lifted old cell, as a subset of the covering of the subdivision. -/
def oldRange (a : Σ n, Cell X n) : Set (X'.cover P).Total :=
  liftRange (X := X) (P := P) K a

/-- The new lifted cells lie in the old lifted cells that carry them. -/
def IsCarried : Prop :=
  ∀ i j, range (K'.lift i j).map ⊆ X'.oldRange K (X'.carrier ⟨i, K'.order i j⟩)

variable {K K'} (hK : X'.IsCarried K K')

include hK in
/-- A translated centre of a new cell in an old lifted cell is the untranslated centre of a cell
carried by it, or its carrier has lower dimension. -/
theorem eq_one_of_center_mem {i : ℕ} {l : Fin (K'.complex.rank i)} {a : Σ n, Cell X n}
    {h : Abelianization (FundamentalGroup X'.Space (X'.point x))}
    (hmem : h • (K'.lift i l).center ∈ X'.oldRange K a) (hl : a.1 ≤ X'.level K' i l) :
    X'.carrier ⟨i, K'.order i l⟩ = a ∧ h = 1 := by
  obtain ⟨n, a⟩ := a
  obtain ⟨k, rfl⟩ := (K.order n).surjective a
  have hk : (K.order n).symm (K.order n k) = k := Equiv.symm_apply_apply _ _
  change _ ∈ range (K.lift n ((K.order n).symm (K.order n k))).map at hmem
  rw [hk] at hmem
  have hproj : P.proj (show P.Total from h • (K'.lift i l).center) = X'.center ⟨i, K'.order i l⟩ :=
    ((X'.cover P).isQuotientCoveringMap.map_smul h).trans ((K'.lift i l).proj_map _)
  obtain ⟨v, hv⟩ := hmem
  have hcv : cellMap n (K.order n k) v = X'.center ⟨i, K'.order i l⟩ :=
    ((K.lift n k).proj_map v).symm.trans ((congrArg P.proj hv).trans hproj)
  have hvlt : ‖(v : Fin n → ℝ)‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 v.2).lt_of_ne fun he => ?_
    have hlow := (X'.carrier_lt_iff (b := ⟨i, K'.order i l⟩)
      (cellCenter_mem_openCell (X := X'.Space) _)).2
        (show X'.center ⟨i, K'.order i l⟩ ∈ _ from hcv ▸ cellMap_mem_skeletonLT_of_norm_eq _ he)
    exact hl.not_gt hlow
  have hopen : X'.center ⟨i, K'.order i l⟩ ∈ RelCWComplex.openCell n (K.order n k) :=
    ⟨v, mem_ball_zero_iff.2 hvlt, hcv⟩
  have hcar : X'.carrier ⟨i, K'.order i l⟩ = ⟨n, K.order n k⟩ :=
    X'.carrier_eq (cellCenter_mem_openCell (X := X'.Space) _) hopen
  refine ⟨hcar, ?_⟩
  have hy : (show P.Total from (K'.lift i l).center) ∈ range (K.lift n k).map := by
    have h0 := hK i l ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩
    rw [hcar] at h0
    change _ ∈ range (K.lift n ((K.order n).symm (K.order n k))).map at h0
    rwa [hk] at h0
  exact (K.lift n k).eq_one_of_smul_mem hy ⟨v, hv⟩
    ((congrArg (· ∈ _) ((K'.lift i l).proj_map _)).mpr hopen)

include hK in
/-- Coefficients of a chain in an old lifted cell, on cells of at least its dimension, are integers
that vanish off the cells it carries. -/
theorem coeff_of_liftCongr {i : ℕ} {a : Σ n, Cell X n}
    {z : (singularChainsOver ℤ (X'.cover P).Total).X i}
    (hz : z ∈ chainsSupportedIn ℤ i (X'.oldRange K a))
    {c : Fin (K'.complex.rank i) →
      MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space (X'.point x)))}
    (h : (X'.cover P).LiftCongr (∑ l, (X'.cover P).cellChain (K'.lift i l) (c l)) z)
    {l : Fin (K'.complex.rank i)} (hl : a.1 ≤ X'.level K' i l) :
    (X'.carrier ⟨i, K'.order i l⟩ ≠ a → c l = 0) ∧
      c l = MonoidAlgebra.single 1
        (MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X'.Space (X'.point x))) 1 (c l)) := by
  obtain ⟨w, hw, hd⟩ := h
  have h0 : ∀ g, (c l).coeff g ≠ 0 → X'.carrier ⟨i, K'.order i l⟩ = a ∧ g = 1 := fun g hg => by
    by_contra hn
    exact hg (coeff_eq_zero_of_sum_cellChain_sub (X'.cover P) (K'.order i).injective (K'.lift i) c
      hz hw hd fun hmem => hn (X'.eq_one_of_center_mem hK hmem hl))
  refine ⟨fun hne => MonoidAlgebra.ext (Finsupp.ext fun g => ?_), ?_⟩
  · rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hg
    exact hne (h0 g hg).1
  · have e : c l = MonoidAlgebra.single 1 ((c l).coeff 1) :=
      MonoidAlgebra.ext (Finsupp.ext fun g => by
      rw [MonoidAlgebra.coeff_single]
      by_cases hg : g = 1
      · subst hg; simp
      · rw [Finsupp.single_eq_of_ne hg]
        by_contra hne
        exact hg (h0 g hne).2)
    rw [e, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

include hK in
/-- Off lower carriers the differential of the subdivision is given by the local incidences. -/
theorem differential_eq_localMatrix (i : ℕ) (l : Fin (K'.complex.rank i))
    (j : Fin (K'.complex.rank (i + 1))) (hlj : X'.level K' (i + 1) j ≤ X'.level K' i l) :
    (X'.newComplex K').differential i l j = X'.localMatrix K' i l j := by
  have hsup : simplexChain ℤ (K'.lift (i + 1) j).simplex ∈ chainsSupportedIn ℤ (i + 1)
      (X'.oldRange K (X'.carrier ⟨i + 1, K'.order (i + 1) j⟩)) :=
    SingularChainsOver.simplexChain_mem fun y ⟨t, ht⟩ => hK (i + 1) j ⟨_, ht⟩
  have hz : ((singularChainsOver ℤ (X'.cover P).Total).d (i + 1) i).hom
      ((K'.orientation (i + 1) j : ℤ) • simplexChain ℤ (K'.lift (i + 1) j).simplex) ∈
        chainsSupportedIn ℤ i (X'.oldRange K (X'.carrier ⟨i + 1, K'.order (i + 1) j⟩)) :=
    mem_chainsSupportedIn_of_mem_chainsWithin (X'.cover P)
      (singularBoundary_mem_chainsWithin (toIntChain_mem (zsmul_mem hsup _)))
  obtain ⟨h1, h2⟩ := X'.coeff_of_liftCongr hK hz (K'.liftCongr_differential i j).symm (l := l) hlj
  have ho := Int.units_mul_self (K'.orientation i l)
  have hcl : (K'.orientation i l : ℤ) • (K'.orientation i l : ℤ) • K'.complex.differential i l j =
      K'.complex.differential i l j := by
    rw [smul_smul, ← Units.val_mul, ho, Units.val_one, one_smul]
  show K'.complex.differential i l j = ((X'.localMatrix K' i l j : ℤ) :
    MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space (X'.point x))))
  rw [localMatrix, Matrix.of_apply]
  split_ifs with hc
  · rw [← hcl, h2, map_zsmul, K'.lift_differential, MonoidAlgebra.intCast_def, smul_eq_mul]
    simp only [MonoidAlgebra.smul_single, smul_eq_mul]
    congr 1
    rw [← mul_assoc, ← Units.val_mul, ho, Units.val_one, one_mul]
    exact Int.cast_id.symm
  · rw [← hcl, h1 hc, smul_zero, Int.cast_zero]

include hK in
/-- An old lifted cell is congruent to the combination of its coefficients on new lifted cells. -/
theorem liftCongr_simplex (i : ℕ) (k : Fin (K.complex.rank i)) :
    (X'.cover P).LiftCongr
      (show (singularChainsOver ℤ (X'.cover P).Total).X i from simplexChain ℤ (K.lift i k).simplex)
      (∑ l, (X'.cover P).cellChain (K'.lift i l)
        (X'.coeff (K.order i k) (K'.order i l) :
          MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space (X'.point x))))) := by
  classical
  set z : (singularChainsOver ℤ (X'.cover P).Total).X i := simplexChain ℤ (K.lift i k).simplex
  have hsub : ∀ m, P.skeletonPreimage m ⊆ (X'.cover P).skeletonPreimage m := fun m y hy =>
    X'.skeleton_subset m hy
  have hzr : z ∈ chainsSupportedIn ℤ i
      (X'.oldRange K ⟨i, K.order i k⟩) :=
    SingularChainsOver.simplexChain_mem fun y ⟨t, ht⟩ => by
      show _ ∈ range (K.lift i ((K.order i).symm (K.order i k))).map
      rw [Equiv.symm_apply_apply]
      exact ⟨_, ht⟩
  obtain ⟨c, w, hw, hd⟩ := exists_sub_sum_cellChain_mem (X'.cover P) (K'.order i).surjective
    (K'.lift i) (z := z)
    (chainsWithin_mono (hsub (i + 1)) (toChain_mem_chainsOf (by
      rintro y ⟨t, ht⟩
      exact range_cellLift_subset P (K.lift i k) ⟨_, ht⟩)))
    (chainsWithin_mono (hsub i) (d_toChain_simplex_mem P (K.lift i k)))
  have hcongr : (X'.cover P).LiftCongr z
      (∑ l, (X'.cover P).cellChain (K'.lift i l) (c l)) := ⟨w, hw, hd⟩
  have hint : ∀ l, c l = MonoidAlgebra.single 1
      (MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X'.Space (X'.point x))) 1 (c l)) :=
    fun l => (X'.coeff_of_liftCongr hK hzr hcongr.symm
      (X'.dim_le_carrier ⟨i, K'.order i l⟩)).2
  have := finite_cell (X := X'.Space) i
  let := Fintype.ofFinite (Cell X'.Space i)
  set ε := MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X'.Space (X'.point x))) 1
  have hpush := hcongr.cellCongr
  rw [map_sum] at hpush
  simp only [pushProj_cellChain] at hpush
  let v : Cell X'.Space i → ℤ := fun b => ε (c ((K'.order i).symm b))
  have hv : ∑ l, ε (c l) • SingularSimplex.toChain
      ((cellMap i (K'.order i l)).comp (simplexToCube i)) = cellSum v := by
    rw [cellSum, finsum_eq_sum_of_fintype, ← (K'.order i).sum_comp]
    simp [v]
  rw [hv, show (X'.cover P).pushProj i z = X'.oldCellChain (K.order i k) from
    (congrArg _ (toIntChain_simplexChain _)).trans ((pushChain_toChain _ _).trans
      (congrArg _ (ContinuousMap.ext fun t => (K.lift i k).proj_map _)))] at hpush
  have e := ((X'.cellCongr_coeff (K.order i k)).symm.trans hpush).eq
  have hc : c = fun l => (X'.coeff (K.order i k) (K'.order i l) :
      MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space (X'.point x)))) := funext fun l => by
    rw [hint l, e]
    simp [v, MonoidAlgebra.intCast_def]
  rw [hc] at hcongr
  exact hcongr

/-- A congruence over the old skeleta is one over the new skeleta. -/
theorem liftCongr_of_old {i : ℕ} {z z' : (singularChainsOver ℤ P.Total).X i}
    (h : P.LiftCongr z z') : (X'.cover P).LiftCongr
      (show (singularChainsOver ℤ (X'.cover P).Total).X i from z)
      (show (singularChainsOver ℤ (X'.cover P).Total).X i from z') := by
  obtain ⟨w, hw, hd⟩ := h
  have hsub : ∀ m, P.skeletonPreimage m ⊆ (X'.cover P).skeletonPreimage m :=
    fun m _ hy => X'.skeleton_subset m hy
  exact ⟨w,
    Submodule.span_mono (image_mono fun _ (hσ : range _ ⊆ _) => hσ.trans (hsub (i + 1))) hw,
    Submodule.span_mono (image_mono fun _ (hσ : range _ ⊆ _) => hσ.trans (hsub i)) hd⟩

include hK in
/-- The transfer matrices form a chain map. -/
theorem differential_mul_transferMatrix (i : ℕ) :
    (X'.newComplex K').differential i *
        (X'.transferMatrix K K' (i + 1)).map
          (Int.cast : ℤ → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) =
      (X'.transferMatrix K K' i).map (Int.cast) * K.complex.differential i := by
  classical
  ext1 l j
  let G' := Abelianization (FundamentalGroup X'.Space (X'.point x))
  let cf : ∀ n, Fin (K.complex.rank n) → Fin (K'.complex.rank n) → MonoidAlgebra ℤ G' :=
    fun n k m => (X'.coeff (K.order n k) (K'.order n m) : MonoidAlgebra ℤ G')
  let D : ∀ k, MonoidAlgebra ℤ G' := fun k => K.complex.differential i k j
  -- through the new cells
  have h1 : (X'.cover P).LiftCongr
      ((((singularChainsOver ℤ (X'.cover P).Total).d (i + 1) i).hom
        (show (singularChainsOver ℤ (X'.cover P).Total).X (i + 1) from
          simplexChain ℤ (K.lift (i + 1) j).simplex)))
      (∑ m, (X'.cover P).cellChain (K'.lift i m) (∑ q, cf (i + 1) j q *
        (((K'.orientation (i + 1) q : ℤ) * (K'.orientation i m : ℤ)) •
          K'.complex.differential i m q))) := by
    refine (X'.liftCongr_simplex hK (i + 1) j).boundary.trans ?_
    rw [map_sum]
    have hq : ∀ q, (X'.cover P).LiftCongr
        (((singularChainsOver ℤ (X'.cover P).Total).d (i + 1) i).hom
          ((X'.cover P).cellChain (K'.lift (i + 1) q) (cf (i + 1) j q)))
        (∑ m, (X'.cover P).cellChain (K'.lift i m) (cf (i + 1) j q *
          (((K'.orientation (i + 1) q : ℤ) * (K'.orientation i m : ℤ)) •
            K'.complex.differential i m q))) := fun q => by
      have hd := (K'.liftCongr_differential i q).zsmul
        (X'.coeff (K.order (i + 1) j) (K'.order (i + 1) q) * (K'.orientation (i + 1) q : ℤ))
      convert hd using 1
      · rw [← map_zsmul, smul_smul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          mul_one]
        congr 1
        show (X'.cover P).cellChain _ ((X'.coeff _ _ : ℤ) : MonoidAlgebra ℤ G') = _
        rw [← zsmul_one]
        exact (map_zsmul (cellChainHom (X'.cover P) _) _ _).trans
          (congrArg _ (cellChain_one (X'.cover P) _))
      · rw [show ∀ (a : ℤ) (g : Fin (K'.complex.rank i) →
            (singularChainsOver ℤ (X'.cover P).Total).X i), a • ∑ m, g m = ∑ m, a • g m from
          fun a g => map_sum (zsmulAddGroupHom a) g _]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Eq.trans ?_ (map_zsmul (cellChainHom (X'.cover P) (K'.lift i m)) _ _)
        congr 1
        simp only [cf, ← zsmul_eq_mul, smul_smul, mul_assoc]
    convert LiftCongr.sum Finset.univ fun q _ => hq q using 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => map_sum (cellChainHom (X'.cover P) (K'.lift i m)) _ _
  -- through the old cells
  have h2 : (X'.cover P).LiftCongr
      ((((singularChainsOver ℤ (X'.cover P).Total).d (i + 1) i).hom
        (show (singularChainsOver ℤ (X'.cover P).Total).X (i + 1) from
          simplexChain ℤ (K.lift (i + 1) j).simplex)))
      (∑ m, (X'.cover P).cellChain (K'.lift i m) (∑ k,
        (((K.orientation (i + 1) j : ℤ) * (K.orientation i k : ℤ)) • D k) * cf i k m)) := by
    have hold := (K.liftCongr_differential i j).zsmul (K.orientation (i + 1) j : ℤ)
    rw [← map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul,
      show ∀ (a : ℤ) (g : Fin (K.complex.rank i) →
          (singularChainsOver ℤ P.Total).X i), a • ∑ m, g m = ∑ m, a • g m from
        fun a g => map_sum (zsmulAddGroupHom a) g _] at hold
    refine (X'.liftCongr_of_old hold).trans ?_
    have hk : ∀ k, (X'.cover P).LiftCongr
        ((X'.cover P).translateChain
          (show (singularChainsOver ℤ (X'.cover P).Total).X i from
            simplexChain ℤ (K.lift i k).simplex)
          (((K.orientation (i + 1) j : ℤ) * (K.orientation i k : ℤ)) • D k))
        (∑ m, (X'.cover P).cellChain (K'.lift i m)
          ((((K.orientation (i + 1) j : ℤ) * (K.orientation i k : ℤ)) • D k) * cf i k m)) :=
      fun k => liftCongr_translateChain (X'.cover P) (K'.lift i) (X'.liftCongr_simplex hK i k) _
    refine (congrArg₂ (X'.cover P).LiftCongr ?_ ?_).mpr (LiftCongr.sum Finset.univ fun k _ => hk k)
    · refine Finset.sum_congr rfl fun k _ => ?_
      refine ((map_zsmul (cellChainHom P (K.lift i k)) _ _).symm.trans ?_)
      show P.cellChain _ _ = _
      rw [smul_smul]
      exact (P.translateChain_simplex (K.lift i k) _).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => map_sum (cellChainHom (X'.cover P) (K'.lift i m)) _ _
  have e := congrFun ((h1.symm.trans h2).eq (K'.order i).injective (K'.lift i)) l
  show ∑ q, (K'.complex.differential i l q : MonoidAlgebra ℤ G') *
      (((K'.orientation (i + 1) q : ℤ) * (K.orientation (i + 1) j : ℤ) *
        X'.coeff (K.order (i + 1) j) (K'.order (i + 1) q) : ℤ) : MonoidAlgebra ℤ G') =
    ∑ k, (((K'.orientation i l : ℤ) * (K.orientation i k : ℤ) *
      X'.coeff (K.order i k) (K'.order i l) : ℤ) : MonoidAlgebra ℤ G') * D k
  have hu : ((K'.orientation i l : ℤ) : MonoidAlgebra ℤ G') * ((K'.orientation i l : ℤ) : MonoidAlgebra ℤ G') = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hv : ((K.orientation (i + 1) j : ℤ) : MonoidAlgebra ℤ G') * ((K.orientation (i + 1) j : ℤ) : MonoidAlgebra ℤ G') = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine Eq.trans ?_
    ((congrArg (((K'.orientation i l : ℤ) : MonoidAlgebra ℤ G') * ((K.orientation (i + 1) j : ℤ) : MonoidAlgebra ℤ G') * ·) e).trans ?_)
  · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (Finset.mul_sum _ _ _).symm
    simp only [cf, zsmul_eq_mul, Int.cast_mul]
    linear_combination (-(K'.complex.differential i l q *
      ((K'.orientation (i + 1) q : ℤ) : MonoidAlgebra ℤ G') * ((K.orientation (i + 1) j : ℤ) : MonoidAlgebra ℤ G') *
      ((X'.coeff (K.order (i + 1) j) (K'.order (i + 1) q) : ℤ) : MonoidAlgebra ℤ G'))) * hu
  · refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    simp only [cf, zsmul_eq_mul, Int.cast_mul]
    linear_combination
      (((K'.orientation i l : ℤ) : MonoidAlgebra ℤ G') * ((K.orientation i k : ℤ) : MonoidAlgebra ℤ G') *
      ((X'.coeff (K.order i k) (K'.order i l) : ℤ) : MonoidAlgebra ℤ G') * D k) * hv

end CellularSubdivision

end Canon
