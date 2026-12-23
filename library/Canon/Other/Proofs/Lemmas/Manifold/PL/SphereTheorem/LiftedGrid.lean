import Canon.Other.Proofs.Lemmas.Manifold.PL.SimplicialApproximation
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Outside
import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Grid
import Canon.Other.Proofs.Lemmas.Topology.SquareHomotopy

/-!
# Simplicial squares in a covering of a polyhedron

The lifted simplices give a map to the covering from the weights on its points. A square over the
polyhedron is, through maps constant on the boundary, homotopic to one given in this way by values
at the points of a fine grid, each triangle of the grid going to a lifted simplex.
-/

open Set Topology Geometry Filter Canon.PiTwo
open scoped Manifold Classical Topology.Homotopy

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] {p : X → M}
  {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)

include h

/-- The lifts of the simplices together give a map from the weights on the points of the covering
which is linear on each lifted simplex. -/
theorem exists_weightMap [Nonempty X] : ∃ φ : (X → ℝ) → X, ∀ s ∈ K.faces, ∀ σ : E → X,
    IsSimplexLift p ρ s σ → ∀ w ∈ cell (s.image σ), φ w = σ (∑ x ∈ s, w (σ x) • x) := by
  refine ⟨fun w ↦ if hw : ∃ q : Finset E × (E → X), q.1 ∈ K.faces ∧ IsSimplexLift p ρ q.1 q.2 ∧
      w ∈ cell (q.1.image q.2) then hw.choose.2 (∑ x ∈ hw.choose.1, w (hw.choose.2 x) • x)
      else Classical.arbitrary X, fun s hs σ hσ w hw ↦ ?_⟩
  have hex : ∃ q : Finset E × (E → X), q.1 ∈ K.faces ∧ IsSimplexLift p ρ q.1 q.2 ∧
      w ∈ cell (q.1.image q.2) := ⟨(s, σ), hs, hσ, hw⟩
  simp only [dif_pos hex]
  obtain ⟨ht, hτ, hw'⟩ := hex.choose_spec
  revert ht hτ hw'
  generalize hex.choose.1 = t
  generalize hex.choose.2 = τ
  intro ht hτ hw'
  set s' := s.filter fun x ↦ w (σ x) ≠ 0 with hs'
  set t' := t.filter fun x ↦ w (τ x) ≠ 0 with ht'
  have himage : ∀ (r : Finset E) (υ : E → X), w ∈ cell (r.image υ) →
      ∀ v, v ∈ (r.filter fun x ↦ w (υ x) ≠ 0).image υ ↔ w v ≠ 0 := by
    intro r υ hr v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 hx).2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (by_contra fun hn ↦ hv (hr.2.1 v hn) :
        v ∈ r.image υ)
      exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hv⟩, rfl⟩
  have hb : s'.image σ = t'.image τ :=
    Finset.ext fun v ↦ (himage s σ hw v).trans (himage t τ hw' v).symm
  obtain ⟨x₀, hx₀⟩ : s'.Nonempty := by
    by_contra hne
    have := hw.2.2
    rw [Finset.sum_image fun a ha b hb hab ↦ by
      rw [← h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ ha), hab,
        h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ hb)],
      Finset.sum_eq_zero fun x hx ↦ by_contra fun hx' ↦ hne ⟨x, Finset.mem_filter.2 ⟨hx, hx'⟩⟩]
      at this
    exact zero_ne_one this
  have hs'f : s' ∈ K.faces := K.down_closed hs (Finset.filter_subset _ _) ⟨x₀, hx₀⟩
  have ht'ne : t'.Nonempty := Finset.image_nonempty.1 (hb ▸ Finset.Nonempty.image ⟨x₀, hx₀⟩ σ)
  have ht'f : t' ∈ K.faces := K.down_closed ht (Finset.filter_subset _ _) ht'ne
  have hσ' := hσ.mono (Finset.filter_subset (fun x ↦ w (σ x) ≠ 0) s)
  have hτ' := hτ.mono (Finset.filter_subset (fun x ↦ w (τ x) ≠ 0) t)
  have heq : s' = t' := by
    rw [← h.image_coord (h.subset hs'f) hσ', hb, h.image_coord (h.subset ht'f) hτ']
  have hagree : EqOn σ τ (convexHull ℝ (s' : Set E)) := by
    obtain ⟨x', hx', he⟩ := Finset.mem_image.1 (hb ▸ Finset.mem_image_of_mem σ hx₀)
    have hx'₀ : x' = x₀ := by
      rw [← h.coord_lift (h.subset ht) hτ (subset_convexHull ℝ _ (Finset.mem_filter.1 hx').1), he,
        h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ (Finset.mem_filter.1 hx₀).1)]
    subst hx'₀
    exact h.eqOn_lift hσ' (heq ▸ hτ') (subset_convexHull ℝ _ hx₀) he.symm
  have hsum : ∀ (r : Finset E) (υ : E → X),
      ∑ x ∈ r.filter (fun x ↦ w (υ x) ≠ 0), w (υ x) • x = ∑ x ∈ r, w (υ x) • x := fun r υ ↦
    Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' ↦ by
      rw [not_not.1 fun hne ↦ hx' (Finset.mem_filter.2 ⟨hx, hne⟩), zero_smul]
  have hsum1 : ∑ x ∈ s', w (σ x) = 1 := by
    have h1 := hw.2.2
    rw [Finset.sum_image fun a ha b hb hab ↦ by
      rw [← h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ ha), hab,
        h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ hb)]] at h1
    rw [← h1, hs', Finset.sum_filter_ne_zero]
  have hpt : ∑ x ∈ t', w (τ x) • x = ∑ x ∈ s', w (σ x) • x := by
    rw [← heq]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hagree (subset_convexHull ℝ _ hx)]
  rw [← hsum t τ, ← hsum s σ, ← ht', ← hs', hpt]
  exact (hagree ((convex_convexHull ℝ _).sum_mem (fun x _ ↦ hw.1 _) hsum1
    fun x hx ↦ subset_convexHull ℝ _ hx)).symm

/-- Such a map is continuous on each lifted simplex. -/
theorem continuousOn_weightMap {φ : (X → ℝ) → X} (hφ : ∀ s ∈ K.faces, ∀ σ : E → X,
      IsSimplexLift p ρ s σ → ∀ w ∈ cell (s.image σ), φ w = σ (∑ x ∈ s, w (σ x) • x))
    {a : Finset X} (ha : a ∈ liftedFaces p K ρ) : ContinuousOn φ (cell a) := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  refine (hσ.1.comp (Continuous.continuousOn (by fun_prop)) fun w hw ↦ ?_).congr (hφ s hs σ hσ)
  refine (convex_convexHull ℝ _).sum_mem (fun x _ ↦ hw.1 _) ?_
    fun x hx ↦ subset_convexHull ℝ _ hx
  rw [← hw.2.2, Finset.sum_image fun a ha b hb hab ↦ by
    rw [← h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ ha), hab,
      h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ hb)]]

variable [FiniteDimensional ℝ E]

/-- A square over the polyhedron is, through maps constant on the boundary, homotopic to a
simplicial one on a grid, whose vertices are off the outside when the simplices at the square
avoid the boundary of the polyhedron. -/
theorem exists_gridApproximation {φ : (X → ℝ) → X} (hφ : ∀ s ∈ K.faces, ∀ σ : E → X,
      IsSimplexLift p ρ s σ → ∀ w ∈ cell (s.image σ), φ w = σ (∑ x ∈ s, w (σ x) • x))
    {C : Set M} (hC : C ⊆ ρ '' K.space)
    (hCs : ∀ s ∈ K.faces, (ρ '' convexHull ℝ (s : Set E) ∩ C).Nonempty →
      Disjoint (convexHull ℝ (s : Set E)) (plBoundary 3 K.space))
    {z : X} (u : Ω^ (Fin 2) X z) (hu : ∀ y, p (u y) ∈ C) :
    ∃ (n : ℕ) (g : GridVertex n → X) (v₀ x₀ : X) (F : Ω^ (Fin 2) X x₀),
      0 < n ∧ φ (Pi.single v₀ 1) = x₀ ∧ (∀ b, IsBorder b → g b = v₀) ∧
      (∀ t, Finset.univ.image (g ∘ gridCorner t) ∈ liftedFaces p K ρ) ∧
      (∀ b, p (g b) ∉ outside K ρ) ∧ (∀ y, F y = φ (gridMap g y)) ∧
      (GenLoop.Homotopic F GenLoop.const → GenLoop.Homotopic u GenLoop.const) := by
  -- first the square is made constant near the boundary
  let r : unitInterval → (Fin 2 → unitInterval) → Fin 2 → unitInterval := fun t y i ↦
    projIcc 0 1 zero_le_one ((1 + (t : ℝ)) * y i - t / 2)
  have hr : Continuous fun q : unitInterval × (Fin 2 → unitInterval) ↦ r q.1 q.2 := by fun_prop
  have hr₀ : ∀ y, r 0 y = y := fun y ↦ funext fun i ↦ by simp [r]
  have hr₁ : ∀ t y, y ∈ Cube.boundary (Fin 2) → r t y ∈ Cube.boundary (Fin 2) := by
    rintro t y ⟨i, hi | hi⟩
    · exact ⟨i, .inl (projIcc_of_le_left _ (by simp [hi]; linarith [t.2.1]))⟩
    · exact ⟨i, .inr (projIcc_of_right_le _ (by simp [hi]; linarith [t.2.1]))⟩
  let u₁ : Ω^ (Fin 2) X z :=
    ⟨⟨fun y ↦ u (r 1 y), by fun_prop⟩, fun y hy ↦ u.2 _ (hr₁ 1 y hy)⟩
  have hu₁ : GenLoop.Homotopic u u₁ :=
    ⟨{ toFun := fun q ↦ u (r q.1 q.2)
       continuous_toFun := (map_continuous u).comp hr
       map_zero_left := fun y ↦ congrArg u (hr₀ y)
       map_one_left := fun y ↦ rfl
       prop' := fun t y hy ↦ (u.2 _ (hr₁ t y hy)).trans (u.2 y hy).symm }⟩
  have hband : ∀ x b, b ∈ Cube.boundary (Fin 2) → dist x b < 1 / 4 → u₁ x = z := by
    rintro x b ⟨i, hi⟩ hd
    refine u.2 _ ⟨i, ?_⟩
    have hdi := (dist_le_pi_dist x b i).trans_lt hd
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hdi
    rcases hi with hi | hi <;> rw [hi] at hdi
    · exact .inl (projIcc_of_le_left _ (by simp at hdi ⊢; linarith))
    · exact .inr (projIcc_of_right_le _ (by simp at hdi ⊢; linarith))
  have hu₁C : ∀ y, p (u₁ y) ∈ C := fun y ↦ hu _
  choose s hs σ hσ c hc hcu using fun y ↦ h.exists_lift_through (hC (hu₁C y))
  have hch : ∀ y, c y ∈ convexHull ℝ (s y : Set E) := fun y ↦ openFace_subset_convexHull _ (hc y)
  have hceq : ∀ y, c y = coord (p (u₁ y)) := fun y ↦ by
    rw [← hcu y, h.coord_lift (h.subset (hs y)) (hσ y) (hch y)]
  have hcc : Continuous c := by
    rw [show c = fun y ↦ coord (p (u₁ y)) from funext hceq]
    exact h.continuous_coord.comp (h.isCoveringMap.continuous.comp (map_continuous u₁))
  let L : (Fin 2 → unitInterval) → Finset X := fun y ↦ (s y).image (σ y)
  have hL : ∀ y, L y ∈ liftedFaces p K ρ := fun y ↦ ⟨_, hs y, _, hσ y, rfl⟩
  have hLnear : ∀ y, ∀ᶠ x in 𝓝 y, L y ⊆ L x := by
    intro y
    obtain ⟨W, hW, hWl⟩ := h.exists_nhds_lift_through (hs y) (hσ y) (hc y)
    have hW' : ∀ᶠ x in 𝓝 y, u₁ x ∈ W :=
      (map_continuous u₁).continuousAt.eventually_mem (by rw [← hcu y]; exact hW)
    filter_upwards [hW'] with x hx
    obtain ⟨t, ht, -, τ, hτ, -, hsub, a, ha, hau⟩ := hWl _ hx (hC (hu₁C x))
    exact hsub.trans (h.carrier_unique ht (hs x) hτ (hσ x) ha (hc x) (hau.trans (hcu x).symm)).le
  -- a vertex for each point, the same at the boundary
  obtain ⟨δ₀, hδ₀, ω₀, hω₀⟩ := exists_forall_mem_face h.finite_K
    (isCompact_univ (X := Fin 2 → unitInterval)) hcc.continuousOn
    fun y _ ↦ K.convexHull_subset_space (hs y) (hch y)
  let o : Fin 2 → unitInterval := fun _ ↦ 0
  have ho : o ∈ Cube.boundary (Fin 2) := ⟨0, .inl rfl⟩
  obtain ⟨e₀, he₀⟩ := K.nonempty_of_mem_faces (hs o)
  let ω : (Fin 2 → unitInterval) → E := fun v ↦ if v ∈ Cube.boundary (Fin 2) then e₀ else ω₀ v
  let δ : ℝ := min δ₀ (1 / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hω : ∀ v x, dist x v < δ → ω v ∈ s x := by
    intro v x hd
    simp only [ω]
    split_ifs with hv
    · have hzx : u₁ x = u₁ o := by
        rw [hband x v hv (hd.trans_le (min_le_right _ _))]
        exact (u₁.2 o ho).symm
      rwa [face_eq_of_mem_openFace (hs x) (hs o) (hc x) (by rw [hceq x, hzx, ← hceq o]; exact hc o)]
    · exact hω₀ v (mem_univ v) x (mem_univ x) (hd.trans_le (min_le_left _ _)) _ (hs x) (hc x)
  let ℓ : (Fin 2 → unitInterval) → X := fun v ↦ σ v (ω v)
  have hℓ : ∀ v x, dist x v < δ → ℓ v ∈ L x := by
    intro v x hd
    let γ : unitInterval → Fin 2 → unitInterval := fun a i ↦
      ⟨(v i : ℝ) + a * ((x i : ℝ) - v i), by
        constructor <;> nlinarith [(v i).2.1, (v i).2.2, (x i).2.1, (x i).2.2, a.2.1, a.2.2]⟩
    have hγc : Continuous γ := by fun_prop
    have hγd : ∀ a, dist (γ a) v < δ := fun a ↦ lt_of_le_of_lt
      ((dist_pi_le_iff dist_nonneg).2 fun i ↦ by
        refine le_trans ?_ (dist_le_pi_dist x v i)
        simp only [Subtype.dist_eq, Real.dist_eq, γ, add_sub_cancel_left, abs_mul,
          abs_of_nonneg a.2.1]
        exact mul_le_of_le_one_left (abs_nonneg _) a.2.2) hd
    let e : unitInterval → X := fun a ↦ σ (γ a) (ω v)
    have hmem : ∀ a, e a ∈ L (γ a) := fun a ↦ Finset.mem_image_of_mem _ (hω v _ (hγd a))
    have hπ : ∀ a, coord (p (e a)) = ω v := fun a ↦
      h.coord_lift (h.subset (hs _)) (hσ _) (subset_convexHull ℝ _ (hω v _ (hγd a)))
    have hloc : IsLocallyConstant e := (IsLocallyConstant.iff_eventually_eq e).2 fun a ↦ by
      filter_upwards [(hγc.tendsto a).eventually (hLnear (γ a))] with b hb
      exact h.injOn_coord (hL (γ b)) (hmem b) (hb (hmem a)) ((hπ b).trans (hπ a).symm)
    have h01 : e 0 = e 1 := hloc.apply_eq_of_preconnectedSpace 0 1
    have e0 : γ 0 = v := funext fun i ↦ Subtype.ext (by simp [γ])
    have e1 : γ 1 = x := funext fun i ↦ Subtype.ext (by simp [γ])
    show σ v (ω v) ∈ L x
    rw [show σ v (ω v) = e 0 by simp only [e, e0], h01, ← e1]
    exact hmem 1
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn₀ : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn' : 0 < n := by exact_mod_cast hn₀
  have hmesh : 1 / (n : ℝ) < δ := (one_div_lt hn₀ hδ).2 hn
  let g : GridVertex n → X := fun b ↦ ℓ (gridPoint b)
  have hnear : ∀ {t : GridTriangle n} {y : Fin 2 → unitInterval}, y ∈ gridRegion t →
      ∀ k, g (gridCorner t k) ∈ L y := by
    intro t y hy k
    refine hℓ _ _ (lt_of_le_of_lt ?_ hmesh)
    obtain ⟨a₀, a₁, b₀, b₁, -⟩ := hy
    simp only [cellX, cellY] at a₀ a₁ b₀ b₁
    refine (dist_pi_le_iff (by positivity)).2 fun i ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, le_div_iff₀ hn₀]
    calc |(y i : ℝ) - (gridPoint (gridCorner t k) i : ℝ)| * n
        = |n * (y i : ℝ) - ((![(gridCorner t k).1, (gridCorner t k).2] i : Fin (n + 1)) : ℕ)| := by
          rw [← abs_of_pos hn₀, ← abs_mul, abs_of_pos hn₀]
          simp only [gridPoint]
          rw [sub_mul, div_mul_cancel₀ _ hn₀.ne', mul_comm]
      _ ≤ 1 := by
          rw [abs_le]
          obtain ⟨⟨i', j'⟩, up⟩ := t
          cases up <;> fin_cases k <;> fin_cases i <;> simp [gridCorner] <;>
            (constructor <;> push_cast at * <;> linarith)
  have hsub : ∀ {t : GridTriangle n} {y : Fin 2 → unitInterval}, y ∈ gridRegion t →
      Finset.univ.image (g ∘ gridCorner t) ⊆ L y := fun hy ↦
    Finset.image_subset_iff.2 fun k _ ↦ hnear hy k
  have hfaces : ∀ t, Finset.univ.image (g ∘ gridCorner t) ∈ liftedFaces p K ρ := by
    intro t
    have hy : gridPoint (gridCorner t 0) ∈ gridRegion t := by
      obtain ⟨⟨i', j'⟩, up⟩ := t
      cases up <;>
        simp [gridRegion, gridPoint, gridCorner, cellX, cellY, mul_div_cancel₀ _ hn₀.ne']
    exact down_closed (hL _) (hsub hy) (Finset.univ_nonempty.image _)
  have hgcell : ∀ y, gridMap g y ∈ cell (L y) := by
    intro y
    obtain ⟨t, ht⟩ := exists_mem_gridRegion hn' y
    obtain ⟨w₀, w₁, w₂⟩ := gridMap_mem_cell (g := g) ht
    exact ⟨w₀, fun v hv ↦ w₁ v fun hv' ↦ hv (hsub ht hv'), by
      rw [← w₂]; exact (Finset.sum_subset (hsub ht) fun v _ hv ↦ w₁ v hv).symm⟩
  let d : (Fin 2 → unitInterval) → E := fun y ↦ ∑ x ∈ s y, gridMap g y (σ y x) • x
  have hinj : ∀ y, InjOn (σ y) (s y) := fun y a ha b hb hab ↦ by
    rw [← h.coord_lift (h.subset (hs y)) (hσ y) (subset_convexHull ℝ _ ha), hab,
      h.coord_lift (h.subset (hs y)) (hσ y) (subset_convexHull ℝ _ hb)]
  have hdh : ∀ y, d y ∈ convexHull ℝ (s y : Set E) := fun y ↦
    (convex_convexHull ℝ _).sum_mem (fun x _ ↦ (hgcell y).1 _)
      (by rw [← (hgcell y).2.2, Finset.sum_image (hinj y)]) fun x hx ↦ subset_convexHull ℝ _ hx
  have hdG : ∀ y, d y = ∑ b, gridWeight b y • coord (p (g b)) := by
    intro y
    have h1 : ∑ v ∈ L y, gridMap g y v • coord (p v) = d y := by
      rw [Finset.sum_image (hinj y)]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [h.coord_lift (h.subset (hs y)) (hσ y) (subset_convexHull ℝ _ hx)]
    rw [← h1, Finset.sum_subset (s₂ := L y ∪ Finset.univ.image g) Finset.subset_union_left
      fun v _ hv ↦ by rw [(hgcell y).2.1 v hv, zero_smul]]
    simp only [gridMap, pushWeights, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_union_right _
      (Finset.mem_image_of_mem g (Finset.mem_univ b)))]
  have hdc : Continuous d := by
    rw [show d = fun y ↦ ∑ b, gridWeight b y • coord (p (g b)) from funext hdG]
    refine continuous_finsetSum _ fun b _ ↦ Continuous.smul ?_ continuous_const
    unfold gridWeight
    fun_prop
  -- the straight homotopy is lifted
  have hseg : ∀ (a : unitInterval) y, AffineMap.lineMap (c y) (d y)
    (a : ℝ) ∈ convexHull ℝ (s y : Set E) :=
    fun a y ↦ (convex_convexHull ℝ _).lineMap_mem (hch y) (hdh y) a.2
  have hmaps : ∀ q : unitInterval × (Fin 2 → unitInterval), AffineMap.lineMap (c q.2) (d q.2)
    (q.1 : ℝ) ∈ K₂.space :=
    fun q ↦ K₂.convexHull_subset_space (h.subset (hs q.2)) (hseg q.1 q.2)
  let H₀ : C(unitInterval × (Fin 2 → unitInterval), M) :=
    ⟨fun q ↦ ρ (AffineMap.lineMap (c q.2) (d q.2) (q.1 : ℝ)),
    h.isPLMapOn.1.comp_continuous (by simp only [AffineMap.lineMap_apply_module]; fun_prop) hmaps⟩
  have hH₀ : ∀ y, H₀ (0, y) = p (u₁.1 y) := fun y ↦ by
    show ρ (AffineMap.lineMap (c y) (d y) ((0 : unitInterval) : ℝ)) = p (u₁ y)
    rw [Icc.coe_zero, AffineMap.lineMap_apply_zero, ← hcu y, (hσ y).2 _ (hch y)]
  let H := h.isCoveringMap.liftHomotopy H₀ u₁.1 hH₀
  have hH : (fun q : unitInterval × (Fin 2 →
    unitInterval) ↦ σ q.2 (AffineMap.lineMap (c q.2) (d q.2) (q.1 : ℝ))) = H := by
    refine (h.isCoveringMap.eq_liftHomotopy_iff hH₀ _).2 ⟨fun y ↦ ?_, funext fun q ↦
      (hσ q.2).2 _ (hseg q.1 q.2), fun y ↦ ?_⟩
    · exact (hσ y).1.comp_continuous (by simp only [AffineMap.lineMap_apply_module]; fun_prop)
        fun a ↦ hseg a y
    · show σ y (AffineMap.lineMap (c y) (d y) ((0 : unitInterval) : ℝ)) = u₁ y
      rw [Icc.coe_zero, AffineMap.lineMap_apply_zero, hcu y]
  have hgb : ∀ b : GridVertex n, IsBorder b → gridPoint b ∈ Cube.boundary (Fin 2) := by
    rintro ⟨i, j⟩ (e | e | e | e) <;> simp only at e <;> subst e
    exacts [⟨0, .inl (Subtype.ext (by simp [gridPoint]))⟩,
      ⟨0, .inr (Subtype.ext (by simp [gridPoint, hn₀.ne']))⟩,
      ⟨1, .inl (Subtype.ext (by simp [gridPoint]))⟩,
      ⟨1, .inr (Subtype.ext (by simp [gridPoint, hn₀.ne']))⟩]
  let v₀ : X := ℓ o
  have hℓb : ∀ y v, y ∈ Cube.boundary (Fin 2) → v ∈ Cube.boundary (Fin 2) →
      L y = L v ∧ ℓ y = ℓ v := by
    intro y v hy hv
    have hu' : u₁ y = u₁ v := (u₁.2 y hy).trans (u₁.2 v hv).symm
    have hL' : L y = L v := h.carrier_unique (hs y) (hs v) (hσ y) (hσ v) (hc y) (hc v)
      ((hcu y).trans (hu'.trans (hcu v).symm))
    refine ⟨hL', h.injOn_coord (hL y) (hℓ y y (by simpa using hδ))
      (hL' ▸ hℓ v v (by simpa using hδ)) ?_⟩
    show coord (p (σ y (ω y))) = coord (p (σ v (ω v)))
    rw [h.coord_lift (h.subset (hs y)) (hσ y)
        (subset_convexHull ℝ _ (hω y y (by simpa using hδ))),
      h.coord_lift (h.subset (hs v)) (hσ v)
        (subset_convexHull ℝ _ (hω v v (by simpa using hδ)))]
    simp only [ω, hy, hv, if_true]
  have hgv₀ : ∀ b : GridVertex n, IsBorder b → g b = v₀ := fun b hb ↦ (hℓb _ o (hgb b hb) ho).2
  have hgout : ∀ b : GridVertex n, p (g b) ∉ outside K ρ := by
    intro b hb
    set v := gridPoint b
    have hωv : ω v ∈ s v := hω v v (by simpa using hδ)
    refine hb ?_
    show p (σ v (ω v)) ∈ _
    rw [(hσ v).2 _ (subset_convexHull ℝ _ hωv)]
    refine mem_image_of_mem ρ ⟨K.convexHull_subset_space (hs v) (subset_convexHull ℝ _ hωv), ?_⟩
    refine disjoint_left.1 (hCs _ (hs v) ⟨p (u₁ v), ⟨c v, hch v, ?_⟩, hu₁C v⟩)
      (subset_convexHull ℝ _ hωv)
    rw [← hcu v, (hσ v).2 _ (hch v)]
  have hborder : ∀ y ∈ Cube.boundary (Fin 2), gridMap g y = Pi.single v₀ 1 := by
    intro y hy
    obtain ⟨t, ht⟩ := exists_mem_gridRegion hn' y
    have hzero : ∀ v, v ≠ v₀ → gridMap g y v = 0 := by
      intro v hv
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hgb'
      swap
      · rfl
      refine max_eq_left (sub_nonpos.2 ?_)
      by_contra hlt
      rw [not_le, max_lt_iff, max_lt_iff] at hlt
      obtain ⟨⟨h₀, h₁⟩, -⟩ := hlt
      apply hv
      rw [← hgb']
      refine hgv₀ b ?_
      rw [abs_lt] at h₀ h₁
      obtain ⟨i, hi⟩ := hy
      have hlo : ∀ k : Fin (n + 1), (k : ℝ) < 1 → k = 0 := fun k hk ↦
        Fin.ext (by have : (k : ℕ) < 1 := (by exact_mod_cast hk); simpa using this)
      have hhi : ∀ k : Fin (n + 1), (n : ℝ) - k < 1 → k = Fin.last n := fun k hk ↦ by
        have : (n : ℝ) < (k : ℕ) + 1 := by linarith
        have h' : n < (k : ℕ) + 1 := by exact_mod_cast this
        exact Fin.ext (by have := k.2; simp only [Fin.val_last]; omega)
      fin_cases i <;> rcases hi with hi | hi <;>
        simp only [Fin.zero_eta, Fin.mk_one] at hi <;>
        simp only [hi, Icc.coe_zero, Icc.coe_one, mul_zero, mul_one] at h₀ h₁
      · exact .inl (hlo _ (by linarith))
      · exact .inr (.inl (hhi _ (by linarith)))
      · exact .inr (.inr (.inl (hlo _ (by linarith))))
      · exact .inr (.inr (.inr (hhi _ (by linarith))))
    funext v
    rcases eq_or_ne v v₀ with rfl | hv
    · obtain ⟨-, w₁, w₂⟩ := gridMap_mem_cell (g := g) ht
      rw [Pi.single_eq_same, ← w₂, Finset.sum_eq_single v₀ (fun v _ hv ↦ hzero v hv) (w₁ v₀)]
    · rw [Pi.single_eq_of_ne hv, hzero v hv]
  have hend : ∀ y, φ (gridMap g y) = H (1, y) := fun y ↦ by
    rw [hφ _ (hs y) _ (hσ y) _ (hgcell y), ← congrFun hH (1, y)]
    simp only [Icc.coe_one, AffineMap.lineMap_apply_one, d]
  let F : Ω^ (Fin 2) X (φ (Pi.single v₀ 1)) := ⟨⟨fun y ↦ φ (gridMap g y), by
    rw [show (fun y ↦ φ (gridMap g y)) = fun y ↦ H (1, y) from funext hend]; fun_prop⟩,
    fun y hy ↦ congrArg φ (hborder y hy)⟩
  refine ⟨n, g, v₀, _, F, hn', rfl, hgv₀, hfaces, hgout, fun y ↦ rfl, fun hF ↦ hu₁.trans ?_⟩
  refine homotopic_const_of_homotopic_moving u₁ F
    { toContinuousMap := H
      map_zero_left := fun y ↦ h.isCoveringMap.liftHomotopy_zero H₀ u₁.1 hH₀ y
      map_one_left := fun y ↦ (hend y).symm } (fun a y hy y' hy' ↦ ?_) hF
  show H (a, y) = H (a, y')
  obtain ⟨hL', -⟩ := hℓb y y' hy hy'
  have hzy : u₁ y = u₁ y' := (u₁.2 y hy).trans (u₁.2 y' hy').symm
  have hcy : c y = c y' := by rw [hceq, hceq, hzy]
  have hdy : d y = d y' := by
    have hsum : ∀ x, d x = ∑ v ∈ L x, gridMap g x v • coord (p v) := fun x ↦ by
      rw [Finset.sum_image (hinj x)]
      exact Finset.sum_congr rfl fun w hw ↦ by
        rw [h.coord_lift (h.subset (hs x)) (hσ x) (subset_convexHull ℝ _ hw)]
    rw [hsum, hsum, hL', hborder y hy, hborder y' hy']
  have hss : s y = s y' := face_eq_of_mem_openFace (hs y) (hs y') (hc y) (hcy ▸ hc y')
  rw [← congrFun hH (a, y), ← congrFun hH (a, y')]
  simp only
  rw [hcy, hdy]
  exact h.eqOn_lift (hσ y) (hss ▸ hσ y') (hch y) (by
    conv_rhs => rw [hcy]
    rw [hcu y, hcu y', hzy]) (hss ▸ hseg a y')

end IsCoveredPolyhedron

end Canon.SphereTheorem
