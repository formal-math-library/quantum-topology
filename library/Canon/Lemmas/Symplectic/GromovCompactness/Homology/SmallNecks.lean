/-
The necks of trees of bubbles have small images.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.LimitClass
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.DataMaps

/-!
# Small necks

A bubble comes with the statement that outside a multiple of its scale and inside a fixed square
about its point the maps are near the value of the outer limit.  Read in the parameters of a
component and of its parent this says that the common part of two small balls about the ends of an
edge goes near the value at the node, as the additivity of classes asks.

## Main results

* `Symplectic.GromovCompactness.IsBubbleNode.exists_small_neck`: one edge.
* `Symplectic.GromovCompactness.PointTrees.exists_small_neck`: every edge of joined trees.
* `Symplectic.GromovCompactness.RootTrees.exists_small_neck`: every edge of the datum of a limit.
-/

open Filter Topology Set Metric Matrix JHolomorphic
open scoped Manifold ContDiff

noncomputable section

namespace Symplectic.GromovCompactness

/-- Carried by a transformation, the points near a finite point are those of a neighbourhood. -/
theorem exists_nodeBall_planePoint (C : GL (Fin 2) ℂ) (a : ℝ × ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ ε' ∈ Ioc 0 ε, ∀ y : OnePoint ℂ,
      y ∈ nodeBall (C⁻¹ • planePoint a) ε' → ∃ x, C • y = planePoint x ∧ dist x a < η := by
  have hopen : IsOpen (planePoint '' ball a η) :=
    (OnePoint.isOpenEmbedding_coe.comp
      Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding).isOpenMap _ isOpen_ball
  have hU : {y : OnePoint ℂ | C • y ∈ planePoint '' ball a η} ∈ 𝓝 (C⁻¹ • planePoint a) :=
    (hopen.preimage (OnePoint.continuous_gl_smul C)).mem_nhds
      (by rw [mem_preimage, smul_inv_smul]; exact mem_image_of_mem _ (mem_ball_self hη))
  obtain ⟨ε, hε, h⟩ := exists_nodeBall_subset _ hU
  exact ⟨ε, hε, fun ε' hε' y hy =>
    let ⟨x, hx, hxy⟩ := h ε' hε' hy
    ⟨x, hxy.symm, hx⟩⟩

/-- Carried by a transformation, the points near infinity are far in the plane. -/
theorem exists_nodeBall_infty (C : GL (Fin 2) ℂ) (R : ℝ) :
    ∃ ε > (0 : ℝ), ∀ ε' ∈ Ioc 0 ε, ∀ y : OnePoint ℂ,
      y ∈ nodeBall (C⁻¹ • (OnePoint.infty : OnePoint ℂ)) ε' →
        ∀ x, C • y = planePoint x → R < ‖x‖ := by
  have hcpt : IsCompact (planePoint '' closedBall (0 : ℝ × ℝ) R) :=
    (isCompact_closedBall _ _).image
      (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
  have hU : {y : OnePoint ℂ | C • y ∉ planePoint '' closedBall (0 : ℝ × ℝ) R} ∈
      𝓝 (C⁻¹ • (OnePoint.infty : OnePoint ℂ)) :=
    (hcpt.isClosed.isOpen_compl.preimage (OnePoint.continuous_gl_smul C)).mem_nhds (by
      rw [mem_preimage, smul_inv_smul]
      exact fun ⟨x, _, hx⟩ => OnePoint.coe_ne_infty _ hx)
  obtain ⟨ε, hε, h⟩ := exists_nodeBall_subset _ hU
  refine ⟨ε, hε, fun ε' hε' y hy x hx => not_le.1 fun hle => h ε' hε' hy ?_⟩
  exact ⟨x, mem_closedBall_zero_iff.2 hle, hx.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ħ : ℝ}

/-- **The neck of one edge.**  The bubble is seen by the maps read at the point `a` of a parent
whose frame is `b k`, `s k`; `C` and `D` are the charts of parent and child. -/
theorem IsBubbleNode.exists_small_neck {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {q : X} {m : ℝ}
    {p : ℕ → ℝ × ℝ} {δ : ℕ → ℝ} {f : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}
    (h : IsBubbleNode L e Ω J₀ ħ S v q m p δ f B mass) (hS : IsCurveSide S) (he : IsInducing e)
    {u : ℕ → ℂ → X} {g : ℕ → GL (Fin 2) ℂ} (hg : ∀ k, IsDiscAutomorphism (g k))
    {b : ℕ → ℝ × ℝ} {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) {a : ℝ × ℝ}
    (hv : ∀ k x, v k x = reparametrise (u k) (g k)
      (cayleyGL • planePoint (affineMap (affineMap (b k) (s k) a) (s k) x)))
    (hedge : S = halfPlane → ∀ k, (affineMap (b k) (s k) a).1 = 0)
    {ψ₀ ψ₁ : ℕ → GL (Fin 2) ℂ} {C D : GL (Fin 2) ℂ}
    (h₀ : ∀ k (y : OnePoint ℂ), ψ₀ k • y = g k • cayleyGL • planeFrame (b k) (s k) • C • y)
    (h₁ : ∀ k (y : OnePoint ℂ), ψ₁ k • y = g k • cayleyGL • planeFrame (affineMap (b k) (s k) a) (s k) •
      planeFrame (p k) (δ k) • D • y)
    {U : Set X} (hU : U ∈ 𝓝 q) :
    ∃ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) 1,
      (ψ₀ k)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (C⁻¹ • planePoint a) ε →
        (ψ₁ k)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D⁻¹ • (OnePoint.infty : OnePoint ℂ)) ε →
          u k z ∈ U := by
  rw [he.nhds_eq_comap, mem_comap] at hU
  obtain ⟨U', hU', hUsub⟩ := hU
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU'
  obtain ⟨R, ε₁, hε₁, hneck⟩ := h.neck (η / 2) (half_pos hη)
  obtain ⟨ε₂, hε₂, hnear⟩ := exists_nodeBall_planePoint C a (half_pos hε₁)
  obtain ⟨ε₃, hε₃, hfar⟩ := exists_nodeBall_infty D R
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, ?_⟩
  have hp0 : ∀ᶠ k in atTop, ‖p k‖ < ε₁ / 2 := by
    simpa using h.tendsto_centre.norm.eventually (gt_mem_nhds (by simpa using half_pos hε₁))
  filter_upwards [hneck, hp0] with k hk hpk z hz hz₀ hz₁
  obtain ⟨ξ, hξ, hξa⟩ := hnear _ ⟨lt_min hε₂ hε₃, min_le_left _ _⟩ _ hz₀
  set x := ξ - a with hx
  set c := affineMap (b k) (s k) a with hc
  have hpt : affineMap c (s k) x = affineMap (b k) (s k) ξ := by
    simp [hc, hx, affineMap_apply, smul_sub]
  have hzP : (z : OnePoint ℂ) = g k • cayleyGL • planePoint (affineMap c (s k) x) := by
    rw [hpt, ← planeFrame_smul_planePoint (hs k).ne', ← hξ, ← h₀ k, smul_inv_smul]
  -- the same point in the coordinate of the child
  have hζ : D • ((ψ₁ k)⁻¹ • (z : OnePoint ℂ)) = planePoint ((δ k)⁻¹ • (x - p k)) := by
    have hx' : affineMap (p k) (δ k) ((δ k)⁻¹ • (x - p k)) = x := by
      rw [affineMap_apply, smul_inv_smul₀ (h.scale_pos k).ne', add_sub_cancel]
    have e1 := h₁ k ((ψ₁ k)⁻¹ • (z : OnePoint ℂ))
    rw [smul_inv_smul] at e1
    replace e1 := hzP.symm.trans e1
    rw [smul_left_cancel_iff, smul_left_cancel_iff,
      ← planeFrame_smul_planePoint (hs k).ne', smul_left_cancel_iff] at e1
    rw [← smul_left_cancel_iff (planeFrame (p k) (δ k)),
      planeFrame_smul_planePoint (h.scale_pos k).ne', hx', ← e1]
  have hbig := hfar _ ⟨lt_min hε₂ hε₃, min_le_right _ _⟩ _ hz₁ _ hζ
  have hlow : R * δ k ≤ dist x (p k) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (h.scale_pos k).le),
      inv_mul_eq_div, lt_div_iff₀ (h.scale_pos k)] at hbig
    exact hbig.le.trans_eq (dist_eq_norm _ _).symm
  have hhigh : dist x (p k) ≤ ε₁ := by
    have h1 : ‖x‖ < ε₁ / 2 := by rwa [hx, ← dist_eq_norm]
    rw [dist_eq_norm]
    linarith [norm_sub_le x (p k)]
  have hxS : x ∈ S := by
    rcases hS with rfl | rfl
    · trivial
    · rw [← affineMap_mem_halfPlane_iff (hedge rfl k) (hs k)]
      have hmem : cayleyGL • planePoint (affineMap c (s k) x) ∈ closedDisc := by
        rw [← isDiscAutomorphism_iff.1 (hg k), ← hzP]
        exact coe_mem_closedDisc.2 (mem_closedBall_zero_iff.1 hz)
      rw [cayleyGL_smul_mem_closedDisc, planePoint, coe_mem_halfSphere] at hmem
      exact mem_halfPlane_iff_re.2 hmem
  have hd := hk x hxS hlow hhigh
  rw [hv k x, reparametrise, ← hzP, OnePoint.elim_some] at hd
  exact hUsub (hηU (mem_ball.2 (hd.trans_lt (half_lt_self hη))))

variable {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

/-- **Every edge of joined trees has a small neck.** -/
theorem PointTrees.exists_small_neck (T : PointTrees L e Ω J₀ ħ v w B mass)
    (he : IsInducing e) {u : ℕ → ℂ → X} {g : ℕ → GL (Fin 2) ℂ}
    (hg : ∀ k, IsDiscAutomorphism (g k))
    (hv : ∀ k x, v k x = reparametrise (u k) (g k) (cayleyGL • planePoint x)) (q : X)
    (hB : (B : Set (ℝ × ℝ)) ⊆ halfPlane) (c : (T.data q hB).vertex) (hc : c ≠ (T.data q hB).root)
    {U : Set X} (hU : U ∈ 𝓝 ((T.data q hB).comp c ((T.data q hB).up c))) :
    ∃ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) 1,
      (T.param g ((T.data q hB).parent c) k)⁻¹ • (z : OnePoint ℂ) ∈
          nodeBall ((T.data q hB).down c) ε →
        (T.param g c k)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall ((T.data q hB).up c) ε → u k z ∈ U := by
  rcases c with _ | ⟨z₀, i⟩
  · exact absurd rfl hc
  change U ∈ 𝓝 ((T z₀).component i ((T z₀).upNode i)) at hU
  rw [(T z₀).component_upNode] at hU
  have hone : ∀ y : OnePoint ℂ, planeFrame 0 1 • y = y := fun y => by
    induction y using OnePoint.rec with
    | infty => rw [planeFrame_eq one_ne_zero, affineGL_smul_infty]
    | coe a => simp [planeFrame_eq one_ne_zero]
  have hside : ∀ y, sideChart ((T z₀).side i) • (y : OnePoint ℂ) =
      (sideChart ((T z₀).side i))⁻¹ • y := fun y => (sideChart_inv_smul _ y).symm
  rcases eq_or_ne i (T z₀).root with rfl | hi
  · rw [(T z₀).value_root] at hU
    obtain ⟨ε, hε, hev⟩ := (T z₀).node_root.exists_small_neck ((T z₀).isCurveSide _) he (u := u) hg
      (b := fun _ => 0) (s := fun _ => 1) (fun _ => one_pos) (a := (z₀ : ℝ × ℝ))
      (fun k x => by rw [Function.comp_apply, hv]; simp [affineMap_apply])
      (fun hS k => by
        simpa [affineMap_apply] using
          nodeSide_eq_halfPlane_iff.1 ((T z₀).side_root.symm.trans hS))
      (ψ₀ := T.param g none) (ψ₁ := T.param g (some ⟨z₀, (T z₀).root⟩)) (C := cayleyGL)
      (D := sideChart ((T z₀).side (T z₀).root))
      (fun k y => by rw [hone, cayleyGL_smul_smul]; rfl)
      (fun k y => by
        simp only [param, Option.elim_some, BubbleTree.param, mul_smul, (T z₀).centre_root,
          (T z₀).scale_root]
        simp [affineMap_apply])
      hU
    have e0 : (T.data q hB).down (some ⟨z₀, (T z₀).root⟩) = cayleyGL⁻¹ • planePoint z₀.1 :=
      (T.downNode_root z₀).trans (cayleyGL_inv_smul _).symm
    have e1 : (T.data q hB).parent (some ⟨z₀, (T z₀).root⟩) = none := T.parentFn_root z₀
    have e2 : (T.data q hB).up (some ⟨z₀, (T z₀).root⟩) =
        (sideChart ((T z₀).side (T z₀).root))⁻¹ • OnePoint.infty := hside _
    rw [e0, e1, e2]
    exact ⟨ε, hε, hev⟩
  · set j := (T z₀).parentFn i with hj
    have hpar := (T z₀).parent_eq_some hi
    rw [(T z₀).value_eq hpar] at hU
    obtain ⟨ε, hε, hev⟩ := ((T z₀).node i j hpar).exists_small_neck ((T z₀).isCurveSide i) he (u := u) hg
      (b := fun k => affineMap (z₀ : ℝ × ℝ) 1 ((T z₀).centre j k)) (s := (T z₀).scale j)
      (fun k => (T z₀).scale_pos j k) (a := (T z₀).attach i)
      (fun k x => by
        simp only [Function.comp_apply, hv, affineMap_apply, one_smul, add_assoc, smul_add])
      (fun hS k => by
        obtain ⟨hjS, ha⟩ := (T z₀).side_parent_eq_halfPlane hpar hS
        obtain ⟨hz, hcj⟩ := (T z₀).centre_fst_eq_zero j hjS
        simp [affineMap_apply, hcj k, ha, nodeSide_eq_halfPlane_iff.1 hz])
      (ψ₀ := T.param g (some ⟨z₀, j⟩)) (ψ₁ := T.param g (some ⟨z₀, i⟩))
      (C := sideChart ((T z₀).side j)) (D := sideChart ((T z₀).side i))
      (fun k y => by
        simp only [param, Option.elim_some, BubbleTree.param, mul_smul]
        rw [← mul_smul (planeFrame (z₀ : ℝ × ℝ) 1),
          planeFrame_mul one_ne_zero ((T z₀).scale_pos j k).ne', one_mul])
      (fun k y => by
        simp only [param, Option.elim_some, BubbleTree.param, mul_smul]
        rw [← mul_smul (planeFrame (z₀ : ℝ × ℝ) 1),
          planeFrame_mul one_ne_zero ((T z₀).scale_pos i k).ne', one_mul,
          ← mul_smul (planeFrame (affineMap (affineMap _ _ _) _ _) _),
          planeFrame_mul ((T z₀).scale_pos j k).ne' ((T z₀).rel_pos_and_mem i k).1.ne',
          (T z₀).centre_eq i j hpar k, (T z₀).scale_eq i j hpar k]
        congr 3
        simp [affineMap_apply, smul_add, add_assoc])
      hU
    have e0 : (T.data q hB).down (some ⟨z₀, i⟩) =
        (sideChart ((T z₀).side j))⁻¹ • planePoint ((T z₀).attach i) :=
      (T.downNode_some hi).trans (sideChart_inv_smul _ _).symm
    have e1 : (T.data q hB).parent (some ⟨z₀, i⟩) = some ⟨z₀, j⟩ := T.parentFn_some hi
    have e2 : (T.data q hB).up (some ⟨z₀, i⟩) =
        (sideChart ((T z₀).side i))⁻¹ • OnePoint.infty := hside _
    rw [e0, e1, e2]
    exact ⟨ε, hε, hev⟩

/-- **Every edge of the datum of a limit has a small neck**, in the parameters of its join. -/
theorem RootTrees.exists_small_neck
    {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {F : ℕ → OnePoint ℂ → X} {E₀ : ℕ → ℝ} (D : RootTrees L e Ω (J none) ħ F E₀)
    (he : IsInducing e) {u : ℕ → ℂ → X} {g : ℕ → GL (Fin 2) ℂ}
    (hg : ∀ k, IsDiscAutomorphism (g k))
    (hFu : ∀ k x, F k x = reparametrise (u k) (g k * cayleyGL) x) :
    ∀ c, c ≠ D.joined.root → ∀ U ∈ 𝓝 (D.joined.comp c (D.joined.up c)),
      ∃ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) 1,
        (D.pointTrees.param g (D.joined.parent c) k)⁻¹ • (z : OnePoint ℂ) ∈
            nodeBall (D.joined.down c) ε →
          (D.pointTrees.param g c k)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.joined.up c) ε →
            u k z ∈ U := fun c hc _ hU =>
  D.pointTrees.exists_small_neck he hg (fun k x => by
    simp only [halfReading, one_smul, hFu, reparametrise, mul_smul])
    (D.limitInv 0) D.isRootLimit.subset c hc hU

end Symplectic.GromovCompactness
