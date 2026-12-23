import Canon.Other.Proofs.Lemmas.Manifold.PL.EulerSum
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Operations on relatively open convex sets

A relatively open convex set stays so, with the same dimension, when it meets an open convex set
or is mapped injectively by an affine map; its cells for the signs of linear forms are relatively
open convex too.
-/

open Set Module Topology

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {C O : Set E}

/-- From a point of a relatively open convex set a small step along its span stays in it and in a
given open set around the point. -/
theorem IsRelOpenConvex.exists_add_smul_mem_inter (hC : IsRelOpenConvex C) {x u : E}
    (hx : x ∈ C ∩ O) (hO : IsOpen O) (hu : u ∈ vectorSpan ℝ C) :
    ∃ e > (0 : ℝ), x + e • u ∈ C ∩ O := by
  obtain ⟨e, he, hmem, -⟩ := hC.exists_add_smul_mem hx.1 hu
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), x + d • u ∈ O :=
    eventually_nhdsWithin_of_eventually_nhds
      ((show Continuous fun d : ℝ ↦ x + d • u by fun_prop).tendsto 0
        (hO.mem_nhds (by simpa using hx.2)))
  obtain ⟨d, hdO, hd, hde⟩ :=
    (hev.and (Ioo_mem_nhdsGT he)).exists
  refine ⟨d, hd, ?_, hdO⟩
  have := hC.convex.add_smul_mem hx.1 hmem (t := d / e)
    ⟨(div_pos hd he).le, (div_le_one he).2 hde.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ he.ne'] at this

/-- An open convex set cuts a relatively open convex set in one. -/
theorem IsRelOpenConvex.inter_isOpen (hC : IsRelOpenConvex C) (hO : IsOpen O)
    (hOc : Convex ℝ O) : IsRelOpenConvex (C ∩ O) :=
  ⟨hC.convex.inter hOc, fun _ hx _ hy ↦
    hC.exists_add_smul_mem_inter hx hO (vsub_mem_vectorSpan ℝ hx.1 hy.1)⟩

/-- An open set cuts a relatively open convex set in a set of the same dimension, unless they are
disjoint. -/
theorem IsRelOpenConvex.vectorSpan_inter_isOpen (hC : IsRelOpenConvex C) (hO : IsOpen O)
    (hne : (C ∩ O).Nonempty) : vectorSpan ℝ (C ∩ O) = vectorSpan ℝ C := by
  refine le_antisymm (vectorSpan_mono ℝ inter_subset_left) fun u hu ↦ ?_
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, he, hmem⟩ := hC.exists_add_smul_mem_inter hx hO hu
  have := vsub_mem_vectorSpan ℝ hmem hx
  rw [vsub_eq_sub, add_sub_cancel_left] at this
  simpa [smul_smul, inv_mul_cancel₀ he.ne'] using Submodule.smul_mem _ e⁻¹ this

/-- The affine image of a relatively open convex set is one. -/
theorem IsRelOpenConvex.image (hC : IsRelOpenConvex C) (g : E →ᴬ[ℝ] F) :
    IsRelOpenConvex (g '' C) := by
  refine ⟨hC.convex.affine_image (g : E →ᵃ[ℝ] F), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨e, he, hmem⟩ := hC.exists_extend x hx y hy
  refine ⟨e, he, _, hmem, ?_⟩
  have h : ∀ z, g z = g.contLinear z + g 0 := congrFun g.decomp
  rw [h x, h y, h (x + e • (x - y))]
  simp [map_add, map_sub, smul_sub]
  abel

/-- An affine map injective on a relatively open convex set keeps its dimension. -/
theorem IsRelOpenConvex.finrank_vectorSpan_image [FiniteDimensional ℝ E] (hC : IsRelOpenConvex C)
    (g : E →ᴬ[ℝ] F) (hg : InjOn g C) :
    finrank ℝ (vectorSpan ℝ (g '' C)) = finrank ℝ (vectorSpan ℝ C) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [image_empty, vectorSpan_empty, vectorSpan_empty, finrank_bot, finrank_bot]
  have hmap : vectorSpan ℝ (g '' C) = (vectorSpan ℝ C).map g.contLinear.toLinearMap :=
    (AffineMap.map_vectorSpan (f := (g : E →ᵃ[ℝ] F))).symm
  rw [hmap]
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    (g.contLinear.toLinearMap.submoduleMap (vectorSpan ℝ C))
    ⟨fun a b hab ↦ ?_, LinearMap.submoduleMap_surjective _ _⟩)).symm
  obtain ⟨e, he, hmem, -⟩ := hC.exists_add_smul_mem hx (sub_mem a.2 b.2)
  have h : ∀ z, g z = g.contLinear z + g 0 := congrFun g.decomp
  have hab' : g.contLinear (a : E) = g.contLinear (b : E) := congrArg Subtype.val hab
  have heq := hg hmem hx (by rw [h (x + e • _), h x]; simp [map_sub]; exact .inr (sub_eq_zero.2 hab'))
  rw [add_eq_left, smul_eq_zero, or_iff_right he.ne', sub_eq_zero] at heq
  exact Subtype.ext heq

/-- The points with given signs of finitely many linear forms, seen from a base point, cut a
relatively open convex set in one. -/
theorem IsRelOpenConvex.inter_signs (hC : IsRelOpenConvex C) (Φ : Finset (E →L[ℝ] ℝ)) (v : E)
    (σ : (E →L[ℝ] ℝ) → SignType) :
    IsRelOpenConvex (C ∩ {y | ∀ φ ∈ Φ, SignType.sign (φ (y - v)) = σ φ}) := by
  classical
  induction Φ using Finset.induction_on with
  | empty => simpa using hC
  | @insert φ Φ _ ih =>
    have heq : C ∩ {y | ∀ ψ ∈ insert φ Φ, SignType.sign (ψ (y - v)) = σ ψ} =
        (C ∩ {y | ∀ ψ ∈ Φ, SignType.sign (ψ (y - v)) = σ ψ}) ∩
          {y | SignType.sign (φ (y - v)) = σ φ} := by
      ext y
      simp
      tauto
    rw [heq]
    rcases SignType.trichotomy (σ φ) with hσ | hσ | hσ <;> rw [hσ]
    · have : {y | SignType.sign (φ (y - v)) = -1} = {y | φ y < φ v} := by
        ext y
        simp
        exact sign_eq_neg_one_iff.trans sub_neg
      rw [this]
      exact ih.inter_isOpen (isOpen_lt φ.continuous continuous_const)
        (convex_halfSpace_lt φ.isLinear _)
    · have : {y | SignType.sign (φ (y - v)) = 0} = {y | φ.toLinearMap y = φ v} := by
        ext y
        simp [sub_eq_zero]
      rw [this]
      exact ih.inter_level _ _
    · have : {y | SignType.sign (φ (y - v)) = 1} = {y | φ v < φ y} := by
        ext y
        simp
        exact sign_eq_one_iff.trans sub_pos
      rw [this]
      exact ih.inter_isOpen (isOpen_lt continuous_const φ.continuous)
        (convex_halfSpace_gt φ.isLinear _)

/-- An open nonempty set spans every direction. -/
theorem vectorSpan_eq_top_of_isOpen (hO : IsOpen O) (hne : O.Nonempty) :
    vectorSpan ℝ O = ⊤ := by
  rw [← direction_affineSpan, hO.affineSpan_eq_top hne, AffineSubspace.direction_top]

/-- An open convex set is relatively open convex. -/
theorem isRelOpenConvex_of_isOpen (hO : IsOpen O) (hOc : Convex ℝ O) : IsRelOpenConvex O := by
  refine ⟨hOc, fun x hx y _ ↦ ?_⟩
  obtain ⟨e, he, hmem⟩ := Metric.isOpen_iff.1
    (hO.preimage (show Continuous fun e : ℝ ↦ x + e • (x - y) by fun_prop)) 0
      (show (0 : ℝ) ∈ (fun e : ℝ ↦ x + e • (x - y)) ⁻¹' O by simpa using hx)
  exact ⟨e / 2, half_pos he, hmem (by simp [abs_of_pos he]; linarith)⟩

/-- The points with given signs of finitely many linear forms, indexed by the forms. -/
theorem IsRelOpenConvex.inter_signs_subtype (hC : IsRelOpenConvex C) (Φ : Finset (E →L[ℝ] ℝ))
    (v : E) (σ : Φ → SignType) :
    IsRelOpenConvex (C ∩ {y | ∀ φ : Φ, SignType.sign (φ.1 (y - v)) = σ φ}) := by
  classical
  have := hC.inter_signs Φ v fun φ ↦ if hφ : φ ∈ Φ then σ ⟨φ, hφ⟩ else 0
  convert this using 2
  ext y
  refine ⟨fun h φ hφ ↦ ?_, fun h φ ↦ ?_⟩
  · rw [dif_pos hφ]
    exact h ⟨φ, hφ⟩
  · simpa using h φ φ.2

open Classical in
/-- The sign cells of finitely many linear forms on a bounded relatively open convex set have the
Euler sum of the set. -/
theorem IsRelOpenConvex.euler_sum_signs [FiniteDimensional ℝ E] (hC : IsRelOpenConvex C)
    (hne : C.Nonempty) (hb : Bornology.IsBounded C) (Φ : Finset (E →L[ℝ] ℝ)) (v : E) :
    ∑ σ ∈ (Finset.univ : Finset (Φ → SignType)).filter
        (fun σ ↦ (C ∩ {y | ∀ φ : Φ, SignType.sign (φ.1 (y - v)) = σ φ}).Nonempty),
      (-1 : ℤ) ^ finrank ℝ
        (vectorSpan ℝ (C ∩ {y | ∀ φ : Φ, SignType.sign (φ.1 (y - v)) = σ φ})) =
      (-1) ^ finrank ℝ (vectorSpan ℝ C) := by
  refine (euler_sum_eq_of_partition _ {()} _ (fun _ : Unit ↦ C)
    (fun σ hσ ↦ ⟨hC.inter_signs_subtype Φ v σ, (Finset.mem_filter.1 hσ).2,
      hb.subset inter_subset_left⟩) (fun _ _ ↦ ⟨hC, hne, hb⟩) ?_ ?_ ?_).trans ?_
  · intro σ _ τ _ hστ
    exact Set.disjoint_left.2 fun y hyσ hyτ ↦
      hστ (funext fun φ ↦ (hyσ.2 φ).symm.trans (hyτ.2 φ))
  · simp
  · refine subset_antisymm (iUnion₂_subset fun _ _ _ hy ↦ mem_iUnion₂.2 ⟨(), by simp, hy.1⟩) ?_
    refine iUnion₂_subset fun _ _ y hy ↦ ?_
    exact mem_iUnion₂.2 ⟨fun φ ↦ SignType.sign (φ.1 (y - v)),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, fun _ ↦ rfl⟩, hy, fun _ ↦ rfl⟩
  · simp

open Classical in
/-- Bounded relatively open convex cells which tile the part of a small cube in a half-space have
Euler sum zero if the cube is centred on the hyperplane and `(-1)ⁿ` if it avoids it. -/
theorem euler_sum_halfBall {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (D : ι → Set (Fin n → ℝ))
    (hD : ∀ i ∈ s, IsRelOpenConvex (D i) ∧ (D i).Nonempty ∧ Bornology.IsBounded (D i))
    (hdisj : (s : Set ι).PairwiseDisjoint D) {p : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p 0)
    (hδp : 0 < p 0 → δ ≤ p 0) (h : ⋃ i ∈ s, D i = Metric.ball p δ ∩ {y | 0 ≤ y 0}) :
    ∑ i ∈ s, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ (D i)) = if p 0 = 0 then 0 else (-1) ^ n := by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hball : IsRelOpenConvex (Metric.ball p δ) :=
    isRelOpenConvex_of_isOpen Metric.isOpen_ball (convex_ball _ _)
  let Q : Bool → Set (Fin n → ℝ) := fun b ↦
    Metric.ball p δ ∩ if b then {y | 0 < φ y} else {y | φ y = 0}
  let J : Finset Bool := if p 0 = 0 then Finset.univ else {true}
  have hopen : IsOpen {y : Fin n → ℝ | 0 < φ y} :=
    isOpen_lt continuous_const φ.continuous_of_finiteDimensional
  have hQ : ∀ j ∈ J, IsRelOpenConvex (Q j) ∧ (Q j).Nonempty ∧ Bornology.IsBounded (Q j) := by
    rintro (_ | _) hj
    · refine ⟨by simpa [Q] using hball.inter_level φ 0, ?_,
        Metric.isBounded_ball.subset inter_subset_left⟩
      have h0 : p 0 = 0 := by by_contra h; simp [J, h] at hj
      exact ⟨p, Metric.mem_ball_self hδ, h0⟩
    · refine ⟨by simpa [Q] using hball.inter_isOpen hopen (convex_halfSpace_gt φ.isLinear 0), ?_,
        Metric.isBounded_ball.subset inter_subset_left⟩
      refine ⟨p + Pi.single 0 (δ / 2), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ)]
        linarith
      · simp [φ]
        linarith
  rw [euler_sum_eq_of_partition s J D Q hD hQ hdisj ?_ ?_]
  rotate_left
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun y ha hb ↦ ?_
    cases a <;> cases b <;> simp_all [Q]
  · rw [h]
    refine subset_antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun b _ y hy ↦ ⟨hy.1, ?_⟩)
    · rcases (show 0 ≤ y 0 from hy.2).eq_or_lt with h0 | h0
      · have hp0 : p 0 = 0 := by
          by_contra hne
          have hlt := lt_of_le_of_ne hp (Ne.symm hne)
          have hd := (dist_le_pi_dist y p 0).trans_lt hy.1
          rw [Real.dist_eq, ← h0, zero_sub, abs_neg, abs_of_pos hlt] at hd
          linarith [hδp hlt]
        exact mem_iUnion₂.2 ⟨false, by simp [J, hp0], hy.1, h0.symm⟩
      · exact mem_iUnion₂.2 ⟨true, by simp [J]; split_ifs <;> simp, hy.1, h0⟩
    · cases b
      · exact (show φ y = 0 from hy.2).ge
      · exact le_of_lt (show 0 < φ y from hy.2)
  have htrue : finrank ℝ (vectorSpan ℝ (Q true)) = n := by
    rw [vectorSpan_eq_top_of_isOpen (by simpa [Q] using Metric.isOpen_ball.inter hopen)
      (hQ true (by simp [J]; split_ifs <;> simp)).2.1, finrank_top, finrank_fin_fun]
  simp only [J]
  split_ifs with h0
  · have hfalse : finrank ℝ (vectorSpan ℝ (Q false)) + 1 = n := by
      have hQf : Q false = Metric.ball p δ ∩ {y | φ y = 0} := by simp [Q]
      rw [hQf, hball.vectorSpan_inter_level φ ⟨p, Metric.mem_ball_self hδ, h0⟩,
        vectorSpan_eq_top_of_isOpen Metric.isOpen_ball ⟨p, Metric.mem_ball_self hδ⟩,
        finrank_inf_ker_add_one ⊤ φ fun hle ↦ by simpa [φ] using hle (x := fun _ ↦ 1) trivial,
        finrank_top, finrank_fin_fun]
    rw [Fintype.sum_bool, htrue,
      show (-1 : ℤ) ^ n = (-1) ^ (finrank ℝ (vectorSpan ℝ (Q false)) + 1) by rw [hfalse], pow_succ]
    ring
  · rw [Finset.sum_singleton, htrue]

end Canon
