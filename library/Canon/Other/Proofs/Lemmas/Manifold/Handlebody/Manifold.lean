import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Handlebodies are manifolds with boundary

Near each point the standard handlebody looks like a solid cylinder: around an inner boundary
circle an inversion exchanges the outside and the inside of the circle.
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A partial homeomorphism that carries the set `s` to the set `t` on its source restricts to
one between them. -/
def restrictSets {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (s : Set X) (t : Set Y) [Nonempty s] [Nonempty t]
    (h : ∀ x ∈ e.source, x ∈ s ↔ e x ∈ t) : OpenPartialHomeomorph s t where
  toFun x := by classical exact if hx : e x ∈ t then ⟨e x, hx⟩ else Classical.arbitrary t
  invFun y := by classical exact if hy : e.symm y ∈ s then ⟨_, hy⟩ else Classical.arbitrary s
  source := Subtype.val ⁻¹' e.source
  target := Subtype.val ⁻¹' e.target
  map_source' x hx := by simp [(h x hx).1 x.2, e.map_source hx]
  map_target' y hy := by
    have : e.symm y ∈ s := (h _ (e.map_target hy)).2 (by rw [e.right_inv hy]; exact y.2)
    simp [this, e.map_target hy]
  left_inv' x hx := by simp [(h x hx).1 x.2, e.left_inv hx, x.2]
  right_inv' y hy := by
    have : e.symm y ∈ s := (h _ (e.map_target hy)).2 (by rw [e.right_inv hy]; exact y.2)
    simp [this, e.right_inv hy, y.2]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [IsEmbedding.subtypeVal.continuousOn_iff]
    refine (e.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx).congr
      fun x hx => ?_
    simp [(h x hx).1 x.2]
  continuousOn_invFun := by
    rw [IsEmbedding.subtypeVal.continuousOn_iff]
    refine (e.symm.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy).congr
      fun y hy => ?_
    have : e.symm y ∈ s := (h _ (e.map_target hy)).2 (by rw [e.right_inv hy]; exact y.2)
    simp [this]

/-- The inversion in the unit circle about `c`, followed by a conjugation. -/
def inversionChart (c : ℂ) : OpenPartialHomeomorph ℂ ℂ where
  toFun w := (w - c)⁻¹
  invFun v := v⁻¹ + c
  source := {c}ᶜ
  target := {0}ᶜ
  map_source' w hw := by simpa [sub_eq_zero] using hw
  map_target' v hv := by simpa using hv
  left_inv' w _ := by simp
  right_inv' v _ := by simp
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := (continuous_id.sub continuous_const).continuousOn.inv₀ fun w hw =>
    sub_ne_zero.2 hw
  continuousOn_invFun := (continuousOn_id.inv₀ fun v hv => hv).add continuousOn_const

/-- Near each of its points the disc with holes looks like a closed disc. -/
theorem exists_chart_discWithHoles {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (r : ℝ), 0 < r ∧ z ∈ e.source ∧
      ∀ w ∈ e.source, w ∈ discWithHoles g ↔ e w ∈ closedBall (0 : ℂ) r := by
  obtain ⟨hzR, hzh⟩ := hz
  set c : Fin g → ℂ := fun i => 3 * ((i : ℂ) + 1) with hc
  set R : ℝ := 3 * g + 2 with hR
  simp only [mem_iUnion, not_exists, mem_ball, not_lt] at hzh
  rw [mem_closedBall_zero_iff] at hzR
  have hcn : ∀ i : Fin g, c i = ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) := fun i => by simp [c]
  by_cases hj : ∃ j, dist z (c j) = 1
  · obtain ⟨j, hj⟩ := hj
    set V : Set ℂ := ball 0 R ∩ ⋂ (i) (_ : i ≠ j), (closedBall (c i) 1)ᶜ
    have hV : IsOpen V := isOpen_ball.inter
      (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isClosed_closedBall.isOpen_compl)
    have hzV : z ∈ V := by
      refine ⟨mem_ball_zero_iff.2 ?_, mem_iInter₂.2 fun i hi => ?_⟩
      · have hcj : ‖c j‖ = 3 * ((j : ℕ) + 1) := by
          rw [hcn, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.2
        have := norm_le_norm_add_norm_sub' z (c j)
        rw [← dist_eq_norm, hj] at this
        linarith
      · have h3 : 3 ≤ dist (c i) (c j) := by
          rw [hcn, hcn, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rcases Fin.lt_or_lt_of_ne hi with h | h
          · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
            rw [abs_of_nonneg (by linarith)]
            linarith
        have := dist_triangle (c i) z (c j)
        rw [dist_comm (c i) z] at this
        simp only [mem_compl_iff, mem_closedBall, not_le]
        linarith
    have hzc : z ≠ c j := fun h => by simp [h] at hj
    refine ⟨(inversionChart (c j)).restrOpen V hV, 1, one_pos, ⟨hzc, hzV⟩, ?_⟩
    rintro w ⟨hwc, hwV⟩
    have hwn : 0 < ‖w - c j‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
    change w ∈ discWithHoles g ↔ (w - c j)⁻¹ ∈ closedBall (0 : ℂ) 1
    rw [mem_closedBall_zero_iff, norm_inv, inv_le_one₀ hwn, ← dist_eq_norm]
    refine ⟨fun h => not_lt.1 fun h' => h.2 (mem_iUnion.2 ⟨j, mem_ball.2 h'⟩), fun h => ?_⟩
    refine ⟨ball_subset_closedBall hwV.1, fun h' => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    by_cases hij : i = j
    · subst hij
      exact absurd (mem_ball.1 hi) h.not_gt
    · exact mem_iInter₂.1 hwV.2 i hij (ball_subset_closedBall hi)
  · simp only [not_exists] at hj
    have hW : IsOpen (⋂ i, (closedBall (c i) 1)ᶜ) :=
      isOpen_iInter_of_finite fun _ => isClosed_closedBall.isOpen_compl
    refine ⟨(OpenPartialHomeomorph.refl ℂ).restrOpen _ hW, R, by positivity,
      ⟨mem_univ _, mem_iInter.2 fun i => ?_⟩, ?_⟩
    · simpa using lt_of_le_of_ne (hzh i) (Ne.symm (hj i))
    · rintro w ⟨-, hw⟩
      refine ⟨fun h => h.1, fun h => ⟨h, fun h' => ?_⟩⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact mem_iInter.1 hw i (ball_subset_closedBall hi)

/-- A solid cylinder is a manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_solidCylinder {r : ℝ} (hr : 0 < r) :
    IsTopologicalManifoldWithBoundary 3 (closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) := by
  have hd : Module.finrank ℝ (ℂ × ℝ) = 3 := by simp
  obtain ⟨L⟩ : Nonempty ((ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (hd.trans finrank_euclideanSpace_fin.symm)⟩
  set C := closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1 with hC
  set T : Set (EuclideanSpace ℝ (Fin 3)) := L '' C with hT
  have hcl : IsClosed T :=
    (((isCompact_closedBall _ _).prod isCompact_Icc).image L.continuous).isClosed
  have hint : (interior T).Nonempty := by
    have : L '' interior C ⊆ interior T := L.toHomeomorph.isOpenMap.image_interior_subset C
    refine Nonempty.mono this (Nonempty.image _ ?_)
    rw [hC, interior_prod_eq, interior_closedBall _ hr.ne', interior_Icc]
    exact (nonempty_ball.2 hr).prod (nonempty_Ioo.2 zero_lt_one)
  have hb : Bornology.IsBounded T :=
    (((isCompact_closedBall _ _).prod isCompact_Icc).image L.continuous).isBounded
  have hcC : Convex ℝ C := Convex.prod (convex_closedBall (0 : ℂ) r) (convex_Icc (0 : ℝ) 1)
  have hconv : Convex ℝ T := hcC.is_linear_image ⟨L.map_add, fun a x => L.map_smul a x⟩
  exact (isTopologicalManifoldWithBoundary_of_convex hconv hcl hint hb).of_homeomorph
    (L.toHomeomorph.image C).symm

/-- The standard handlebody is a manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_standardHandlebody (g : ℕ) :
    IsTopologicalManifoldWithBoundary 3 (standardHandlebody g) := by
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  obtain ⟨e, r, hr, hpe, he⟩ := exists_chart_discWithHoles p.2.1
  have : Nonempty (standardHandlebody g) := ⟨p⟩
  have : Nonempty (closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1 : Set (ℂ × ℝ)) :=
    ⟨⟨(0, 0), mem_closedBall_self hr.le, le_rfl, zero_le_one⟩⟩
  let E := restrictSets (e.prod (OpenPartialHomeomorph.refl ℝ)) (standardHandlebody g)
    (closedBall (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1)
    fun x hx => and_congr (he x.1 hx.1) Iff.rfl
  have hE : p ∈ E.source := ⟨hpe, mem_univ _⟩
  obtain ⟨d, hd⟩ := (isTopologicalManifoldWithBoundary_solidCylinder hr).exists_chart (E p)
  exact ⟨E.trans d, hE, hd⟩

/-- A handlebody is a manifold with boundary. -/
theorem IsHandlebody.isTopologicalManifoldWithBoundary {g : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsHandlebody g X) : IsTopologicalManifoldWithBoundary 3 X :=
  let ⟨e⟩ := h
  (isTopologicalManifoldWithBoundary_standardHandlebody g).of_homeomorph e.symm

end Canon

end
