import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex

/-!
# The local degree of the radial simplex of a cube

No non-zero multiple of the radial parametrisation of the cube by the simplex is null away from
the centre. The affine simplex around the centre has this property by induction on the dimension:
its boundary, restricted to a neighbourhood of the open ray through one face, projects radially to
the affine simplex of one dimension less. The same induction shows that it is no proper multiple
of a cycle modulo the chains missing the centre.
-/

noncomputable section

open Metric Set

namespace Canon

/-- The affine simplex of `Fin n → ℝ` with barycentre at the origin. -/
def offsetSimplex (n : ℕ) : SingularSimplex (Fin n → ℝ) n :=
  ⟨simplexOffset n, continuous_pi fun j ↦
    ((continuous_apply j.succ).comp continuous_subtype_val).sub continuous_const⟩

@[simp] theorem offsetSimplex_apply (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin n) :
    offsetSimplex n t j = t.1 j.succ - ((n : ℝ) + 1)⁻¹ :=
  rfl

/-- The affine simplex meets the diagonal half line away from the centre only in its first face. -/
theorem eq_zero_of_offsetSimplex_eq_const {n : ℕ} {t : stdSimplex ℝ (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : t.1 i = 0) {u : ℝ} (hu : 0 ≤ u) (h : ∀ j, offsetSimplex n t j = u) :
    i = 0 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have := h j
    rw [offsetSimplex_apply, hi] at this
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith

theorem offsetSimplex_ne_zero {n : ℕ} {t : stdSimplex ℝ (Fin (n + 1))} {i : Fin (n + 1)}
    (hi : t.1 i = 0) : offsetSimplex n t ≠ 0 := fun h ↦ by
  obtain rfl := eq_zero_of_offsetSimplex_eq_const hi le_rfl fun j ↦ congrFun h j
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_succ] at hs
  have hj : ∀ j : Fin n, t j.succ = ((n : ℝ) + 1)⁻¹ := fun j ↦ sub_eq_zero.1 (congrFun h j)
  simp only [hj, show t 0 = 0 from hi, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  rw [mul_inv_eq_iff_eq_mul₀ (by positivity)] at hs
  linarith

/-- The open diagonal half line in the punctured space. -/
def diagonalRay (n : ℕ) : Set ↥({0}ᶜ : Set (Fin (n + 1) → ℝ)) :=
  {y | (∀ j, (y : Fin (n + 1) → ℝ) j = (y : Fin (n + 1) → ℝ) 0) ∧
    0 ≤ (y : Fin (n + 1) → ℝ) 0}

theorem isClosed_diagonalRay (n : ℕ) : IsClosed (diagonalRay n) := by
  have hc : ∀ j, Continuous fun y : ↥({0}ᶜ : Set (Fin (n + 1) → ℝ)) ↦
      (y : Fin (n + 1) → ℝ) j := fun j ↦ (continuous_apply j).comp continuous_subtype_val
  rw [show diagonalRay n = (⋂ j, {y : ↥({0}ᶜ : Set (Fin (n + 1) → ℝ)) |
      (y : Fin (n + 1) → ℝ) j = (y : Fin (n + 1) → ℝ) 0}) ∩
    {y | 0 ≤ (y : Fin (n + 1) → ℝ) 0} by ext y; simp [diagonalRay]]
  exact (isClosed_iInter fun j ↦ isClosed_eq (hc j) (hc 0)).inter
    (isClosed_le continuous_const (hc 0))

/-- The open half space on the side of the first face. -/
def faceHalfSpace (n : ℕ) : Set ↥({0}ᶜ : Set (Fin (n + 1) → ℝ)) :=
  {y | 0 < ∑ j, (y : Fin (n + 1) → ℝ) j}

theorem diagonalRay_subset_faceHalfSpace (n : ℕ) : diagonalRay n ⊆ faceHalfSpace n := by
  rintro ⟨y, hy⟩ ⟨h, h0⟩
  show 0 < ∑ j, y j
  have hne : y 0 ≠ 0 := fun e ↦ hy (funext fun j ↦ (h j).trans e)
  change ∀ j, y j = y 0 at h
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 0 < y 0 := lt_of_le_of_ne h0 hne.symm
  positivity

/-- The radial projection of the half space to the plane of the first face, in the coordinates of
the affine simplex of one dimension less. -/
def radialProjection (n : ℕ) : C(faceHalfSpace n, Fin n → ℝ) :=
  ⟨fun y k ↦ ((y : ↥({0}ᶜ : Set (Fin (n + 1) → ℝ))) : Fin (n + 1) → ℝ) k.succ *
      (((n : ℝ) + 2)⁻¹ / ∑ j, ((y : ↥({0}ᶜ : Set (Fin (n + 1) → ℝ))) : Fin (n + 1) → ℝ) j) +
        (((n : ℝ) + 2)⁻¹ - ((n : ℝ) + 1)⁻¹), by
    have hc : ∀ j, Continuous fun y : faceHalfSpace n ↦
        ((y : ↥({0}ᶜ : Set (Fin (n + 1) → ℝ))) : Fin (n + 1) → ℝ) j := fun j ↦
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact continuous_pi fun k ↦ ((hc k.succ).mul (continuous_const.div
      (continuous_finsetSum _ fun j _ ↦ hc j) fun y ↦ ne_of_gt y.2)).add continuous_const⟩

theorem radialProjection_mapsTo (n : ℕ) :
    MapsTo (radialProjection n) (((↑) : faceHalfSpace n → _) ⁻¹' diagonalRay n)ᶜ
      ({0}ᶜ : Set (Fin n → ℝ)) := by
  rintro ⟨⟨y, hy⟩, hpos : 0 < ∑ j, y j⟩ hyA h
  refine hyA (show (∀ j, y j = y 0) ∧ 0 ≤ y 0 from ?_)
  have hk : ∀ k : Fin n, y k.succ = (∑ j, y j) / ((n : ℝ) + 1) := fun k ↦ by
    have := congrFun h k
    simp only [radialProjection, ContinuousMap.coe_mk, Pi.zero_apply] at this
    field_simp at this ⊢
    linear_combination this
  have h0 : y 0 = (∑ j, y j) / ((n : ℝ) + 1) := by
    have hs := Fin.sum_univ_succ (f := y)
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    field_simp at hs ⊢
    linear_combination -hs
  exact ⟨fun j ↦ by cases j using Fin.cases <;> simp [hk, h0], h0 ▸ by positivity⟩

/-- A face of the affine simplex in the punctured space. -/
def puncturedFace (n : ℕ) (i : Fin (n + 2)) :
    SingularSimplex ↥({0}ᶜ : Set (Fin (n + 1) → ℝ)) n :=
  ⟨fun t ↦ ⟨(offsetSimplex (n + 1)).face i t,
      offsetSimplex_ne_zero (i := i) (by
        show stdSimplex.map i.succAbove t i = 0
        simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne])⟩,
    ((offsetSimplex (n + 1)).face i).continuous.subtype_mk _⟩

theorem puncturedFace_zero_apply (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    (puncturedFace n 0 t : Fin (n + 1) → ℝ) j = t.1 j - ((n : ℝ) + 2)⁻¹ := by
  show stdSimplex.map (Fin.succAbove 0) t j.succ - _ = t.1 j - _
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.filter_eq', add_assoc]
  norm_num
  rfl

theorem sum_puncturedFace_zero (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) :
    ∑ j, (puncturedFace n 0 t : Fin (n + 1) → ℝ) j = ((n : ℝ) + 2)⁻¹ := by
  simp only [puncturedFace_zero_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, t.2.2]
  field_simp
  push_cast
  ring

/-- If a multiple of the affine simplex differs from `p` times a cycle by a chain null away from
its barycentre, then `p` divides the multiplier. -/
theorem dvd_of_isNullAway_offsetSimplex_sub : ∀ (n : ℕ) (m p : ℤ)
    (z : singularChains (Fin n → ℝ) n), IsCycleAway {0} z →
    IsNullAway {0} (m • (offsetSimplex n).toChain - p • z) → p ∣ m
  | 0, m, p, c, _, h => by
    obtain ⟨a, ha⟩ := (h.mono (A := (univ : Set (Fin 0 → ℝ))) fun y _ ↦
      mem_singleton_iff.2 (Subsingleton.elim y 0)).exists_eq_boundary
    have := congrArg (chainAugmentation _) ha
    rw [chainAugmentation_boundary, map_sub, map_zsmul, map_zsmul, chainAugmentation_toChain]
      at this
    exact ⟨chainAugmentation _ c, by simpa [sub_eq_zero] using this.symm⟩
  | n + 1, m, p, c, hc, h => by
    obtain ⟨a, ha⟩ := h
    obtain ⟨r, hr⟩ := exists_pushChain_eq ha
    let z : singularChains ↥({0}ᶜ : Set (Fin (n + 1) → ℝ)) n :=
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • m • (puncturedFace n i).toChain
    obtain ⟨w, hw⟩ := exists_pushChain_eq (isCycleAway_succ.1 hc)
    have hwc : IsCycleAway (diagonalRay n) w := by
      cases n with
      | zero => exact isCycleAway_zero _
      | succ n =>
        rw [isCycleAway_succ, show singularBoundary _ n w = 0 from
          pushChain_subtypeInclusion_injective _ (by
            rw [pushChain_singularBoundary, hw, singularBoundary_boundary, map_zero])]
        exact zero_mem _
    have hz : singularBoundary _ n r = z - p • w := by
      refine pushChain_subtypeInclusion_injective _ ?_
      rw [pushChain_singularBoundary, hr, map_sub, singularBoundary_boundary, sub_zero, map_sub,
        map_sub, map_zsmul, map_zsmul, map_zsmul, hw, singularBoundary_toChain, map_sum]
      congr 1
      refine (map_sum (zsmulAddGroupHom (α := singularChains (Fin (n + 1) → ℝ) n) m) _ _).trans
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [zsmulAddGroupHom_apply, map_zsmul, map_zsmul, pushChain_toChain, smul_comm]
      rfl
    have hrest : ∀ i : Fin (n + 1), (-1 : ℤ) ^ (i.succ : ℕ) • m • (puncturedFace n i.succ).toChain ∈
        chainsWithin (diagonalRay n)ᶜ n := fun i ↦ by
      refine zsmul_mem (zsmul_mem (toChain_mem_chainsOf ?_) _) _
      rintro _ ⟨t, rfl⟩ ⟨hc, hu⟩
      refine Fin.succ_ne_zero i (eq_zero_of_offsetSimplex_eq_const
        (t := stdSimplex.map i.succ.succAbove t) ?_ hu hc)
      show stdSimplex.map i.succ.succAbove t i.succ = 0
      simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
    have h0 : IsNullAway (diagonalRay n) (m • (puncturedFace n 0).toChain - p • w) := by
      have h1 : IsNullAway (diagonalRay n) (z - p • w) := hz ▸ isNullAway_boundary r
      have h2 := h1.sub (isNullAway_of_mem (sum_mem fun i (_ : i ∈ Finset.univ) ↦ hrest i))
      have e : z = m • (puncturedFace n 0).toChain +
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i.succ : ℕ) • m • (puncturedFace n i.succ).toChain := by
        simp [z, Fin.sum_univ_succ]
      rwa [e, sub_right_comm, add_sub_cancel_right] at h2
    have hopen : IsOpen (faceHalfSpace n) :=
      isOpen_lt continuous_const (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).comp continuous_subtype_val)
    have hf : ∀ t, puncturedFace n 0 t ∈ faceHalfSpace n := fun t ↦ by
      show 0 < ∑ j, (puncturedFace n 0 t : Fin (n + 1) → ℝ) j
      rw [sum_puncturedFace_zero]
      positivity
    let f : SingularSimplex (faceHalfSpace n) n :=
      ⟨fun t ↦ ⟨puncturedFace n 0 t, hf t⟩, (puncturedFace n 0).continuous.subtype_mk hf⟩
    have hfc : IsCycleAway (((↑) : faceHalfSpace n → _) ⁻¹' diagonalRay n) f.toChain := by
      cases n with
      | zero => exact isCycleAway_zero _
      | succ n =>
        rw [isCycleAway_succ, ← ContinuousMap.comp_id f, ← pushChain_toChain,
          ← pushChain_singularBoundary]
        refine pushChain_mem_chainsWithin f ?_ (singularBoundary_id_mem_simplexFrontier n)
        rintro s ⟨k, hk⟩ ⟨he, -⟩
        have hsum := sum_puncturedFace_zero (n + 1) s
        have hek := he k
        simp only [f, ContinuousMap.coe_mk] at he hek
        rw [Finset.sum_congr rfl fun j _ ↦ (he j).trans hek.symm, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        rw [puncturedFace_zero_apply, show s.1 k = 0 from hk] at hsum
        push_cast at hsum
        field_simp at hsum
        nlinarith
    have hsub : diagonalRay n ⊆ interior (faceHalfSpace n) :=
      hopen.interior_eq.symm ▸ diagonalRay_subset_faceHalfSpace n
    obtain ⟨w', hw', hww'⟩ := exists_pushChain_isNullAway_sub (U := faceHalfSpace n)
      (isClosed_diagonalRay n) hsub hwc
    have h3 := (IsNullAway.of_pushChain (U := faceHalfSpace n) (isClosed_diagonalRay n) hsub
      ((hfc.zsmul m).sub (hw'.zsmul p)) (by
        have := h0.add (hww'.zsmul p)
        rw [zsmul_sub, sub_add_sub_cancel] at this
        rw [map_sub, map_zsmul, map_zsmul, pushChain_toChain]
        exact this)).pushChain (radialProjection n) (radialProjection_mapsTo n)
    have e : (radialProjection n).comp f = offsetSimplex n := by
      refine ContinuousMap.ext fun t ↦ funext fun k ↦ ?_
      show (puncturedFace n 0 t : Fin (n + 1) → ℝ) k.succ *
          (((n : ℝ) + 2)⁻¹ / ∑ j, (puncturedFace n 0 t : Fin (n + 1) → ℝ) j) + _ = _
      rw [sum_puncturedFace_zero, puncturedFace_zero_apply, div_self (by positivity), mul_one,
        offsetSimplex_apply]
      ring
    rw [map_sub, map_zsmul, map_zsmul, pushChain_toChain, e] at h3
    exact dvd_of_isNullAway_offsetSimplex_sub n m p _
      (hw'.pushChain (radialProjection n) (radialProjection_mapsTo n)) h3

/-- No non-zero multiple of the affine simplex is null away from its barycentre. -/
theorem eq_zero_of_isNullAway_offsetSimplex (n : ℕ) (m : ℤ)
    (h : IsNullAway {0} (m • (offsetSimplex n).toChain)) : m = 0 :=
  zero_dvd_iff.1 (dvd_of_isNullAway_offsetSimplex_sub n m 0 0
    (by simp [IsCycleAway, zero_mem]) (by simpa using h))

/-- Half of the radial simplex of the cube, in the open cube. -/
def shrunkCubeSimplex (n : ℕ) : SingularSimplex (ball (0 : Fin n → ℝ) 1) n :=
  ⟨fun t ↦ ⟨(2⁻¹ : ℝ) • (simplexToCube n t : Fin n → ℝ), by
      rw [mem_ball_zero_iff, norm_smul]
      have := mem_closedBall_zero_iff.1 (simplexToCube n t).2
      norm_num
      linarith⟩,
    Continuous.subtype_mk (Continuous.const_smul (g := fun t ↦ (simplexToCube n t : Fin n → ℝ))
      (continuous_subtype_val.comp (simplexToCube n).continuous) (2⁻¹ : ℝ)) _⟩

theorem simplexToCube_ne_zero {n : ℕ} {t : stdSimplex ℝ (Fin (n + 1))}
    (ht : t ∈ simplexFrontier n) : (simplexToCube n t : Fin n → ℝ) ≠ 0 := fun h ↦ by
  obtain ⟨k, hk⟩ := ht
  simpa [h] using norm_simplexToCube_of_eq_zero t hk

/-- The boundary of the shrunk simplex misses the centre. -/
theorem isCycleAway_shrunkCubeSimplex (n : ℕ) :
    IsCycleAway {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin n → ℝ) 1)}
      (shrunkCubeSimplex n).toChain := by
  cases n with
  | zero => exact isCycleAway_zero _
  | succ n =>
    rw [isCycleAway_succ, ← ContinuousMap.comp_id (shrunkCubeSimplex (n + 1)),
      ← pushChain_toChain, ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin (shrunkCubeSimplex (n + 1)) (A := simplexFrontier (n + 1))
      ?_ (singularBoundary_id_mem_simplexFrontier n)
    intro t ht h
    exact smul_ne_zero (inv_ne_zero (two_ne_zero' ℝ)) (simplexToCube_ne_zero ht)
      (congrArg Subtype.val (mem_singleton_iff.1 h))

/-- The radial simplex and its half agree away from the centre. -/
theorem isNullAway_sub_shrunkCubeSimplex (n : ℕ) :
    IsNullAway {(⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : Fin n → ℝ) 1)}
      (SingularSimplex.toChain (simplexToCube n) - pushChain
        (⟨Set.inclusion ball_subset_closedBall, continuous_inclusion ball_subset_closedBall⟩ :
          C(ball (0 : Fin n → ℝ) 1, closedBall (0 : Fin n → ℝ) 1)) n
          (shrunkCubeSimplex n).toChain) := by
  rw [pushChain_toChain]
  cases n with
  | zero =>
    refine isNullAway_of_mem ?_
    rw [sub_eq_zero.2 (congrArg SingularSimplex.toChain
      (ContinuousMap.ext fun t ↦ Subtype.ext (Subsingleton.elim _ _)))]
    exact zero_mem _
  | succ n =>
    have : ContractibleSpace (closedBall (0 : Fin (n + 1) → ℝ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    refine isNullAway_sub_of_homotopy
      ⟨fun q ↦ ⟨((1 + (q.1 : ℝ)) / 2) • (simplexToCube (n + 1) q.2 : Fin (n + 1) → ℝ), ?_⟩,
        ?_⟩ (fun t ↦ Subtype.ext ?_) (fun t ↦ Subtype.ext ?_) fun s t ht h ↦ ?_
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [q.1.2.1])]
      exact mul_le_one₀ (by linarith [q.1.2.2]) (norm_nonneg _)
        (mem_closedBall_zero_iff.1 (simplexToCube (n + 1) q.2).2)
    · exact Continuous.subtype_mk (((continuous_const.add
        (continuous_subtype_val.comp continuous_fst)).div_const 2).smul
          (continuous_subtype_val.comp ((simplexToCube (n + 1)).continuous.comp
            continuous_snd))) _
    · simp [shrunkCubeSimplex]
    · simp
    · have h' := congrArg Subtype.val h
      simp only [ContinuousMap.coe_mk, smul_eq_zero] at h'
      exact h'.elim (fun e ↦ by linarith [s.2.1]) (simplexToCube_ne_zero ht)

/-- The shrunk simplex pushed to the space agrees with the affine one away from the centre. -/
theorem isNullAway_shrunkCubeSimplex_sub_offsetSimplex (n : ℕ) :
    IsNullAway {0} (pushChain (subtypeInclusion (ball (0 : Fin n → ℝ) 1)) n
      (shrunkCubeSimplex n).toChain - (offsetSimplex n).toChain) := by
  rw [pushChain_toChain]
  cases n with
  | zero =>
    refine isNullAway_of_mem ?_
    rw [sub_eq_zero.2 (congrArg SingularSimplex.toChain
      (ContinuousMap.ext fun t ↦ Subsingleton.elim _ _))]
    exact zero_mem _
  | succ n =>
    let c : unitInterval → stdSimplex ℝ (Fin (n + 2)) → ℝ := fun s t ↦
      (1 - (s : ℝ)) + (s : ℝ) * (2⁻¹ * (simplexGauge (n + 1) t / ‖simplexOffset (n + 1) t‖))
    refine isNullAway_sub_of_homotopy
      ⟨fun q ↦ (1 - (q.1 : ℝ)) • offsetSimplex (n + 1) q.2 +
        (q.1 : ℝ) • ((2⁻¹ : ℝ) • (simplexToCube (n + 1) q.2 : Fin (n + 1) → ℝ)), ?_⟩
      (fun t ↦ ?_) (fun t ↦ ?_) fun s t ht h ↦ ?_
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((offsetSimplex (n + 1)).continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (Continuous.const_smul
            (g := fun q : unitInterval × stdSimplex ℝ (Fin (n + 2)) ↦
              (simplexToCube (n + 1) q.2 : Fin (n + 1) → ℝ))
            (continuous_subtype_val.comp ((simplexToCube (n + 1)).continuous.comp
              continuous_snd)) (2⁻¹ : ℝ)))
    · simp
    · simp [shrunkCubeSimplex, subtypeInclusion]
    · obtain ⟨k, hk⟩ := ht
      have hne : offsetSimplex (n + 1) t ≠ 0 := offsetSimplex_ne_zero hk
      have hsc : c s t • offsetSimplex (n + 1) t = 0 := by
        rw [← h]
        show c s t • simplexOffset (n + 1) t = (1 - (s : ℝ)) • simplexOffset (n + 1) t +
          (s : ℝ) • ((2⁻¹ : ℝ) • ((simplexGauge (n + 1) t / ‖simplexOffset (n + 1) t‖) •
            simplexOffset (n + 1) t))
        rw [smul_smul, smul_smul, ← add_smul]
        exact congrArg (· • _) (by simp only [c]; ring)
      have hcube : (0 : ℝ) < simplexGauge (n + 1) t / ‖simplexOffset (n + 1) t‖ :=
        lt_of_le_of_ne (div_nonneg (simplexGauge_nonneg _ _) (norm_nonneg _)) fun e ↦
          simplexToCube_ne_zero (n := n + 1) ⟨k, hk⟩ (by
            show (simplexGauge (n + 1) t / ‖simplexOffset (n + 1) t‖) •
              simplexOffset (n + 1) t = 0
            rw [← e, zero_smul])
      refine (smul_ne_zero ?_ hne) hsc
      show (1 - (s : ℝ)) + (s : ℝ) * _ ≠ 0
      rcases s.2.1.eq_or_lt with h' | h'
      · simp [← h']
      · have := sub_nonneg.2 s.2.2
        positivity

/-- No non-zero multiple of the shrunk simplex is null away from the centre in the open cube. -/
theorem eq_zero_of_isNullAway_shrunkCubeSimplex (n : ℕ) (m : ℤ)
    (h : IsNullAway {(⟨0, mem_ball_self one_pos⟩ : ball (0 : Fin n → ℝ) 1)}
      (m • (shrunkCubeSimplex n).toChain)) : m = 0 := by
  refine eq_zero_of_isNullAway_offsetSimplex n m ?_
  have h1 := h.pushChain (subtypeInclusion _) (B := ({0} : Set (Fin n → ℝ)))
    fun y hy hy' ↦ hy (mem_singleton_iff.2 (Subtype.ext (mem_singleton_iff.1 hy')))
  rw [map_zsmul] at h1
  have h2 := h1.sub ((isNullAway_shrunkCubeSimplex_sub_offsetSimplex n).zsmul m)
  rwa [zsmul_sub, sub_sub_cancel] at h2

end Canon

end
