import Canon.Other.Proofs.Lemmas.Manifold.GroupIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Existence
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# A push depends only on the loop class

Diffeomorphisms of a compact connected manifold, up to isotopies that hold the image of a base
point, form a covering space of the manifold: near a point the transports given by moving points
in a chart trivialise it. A smooth family of diffeomorphisms lifts the track of the base point, so
the ends of two pushes along homotopic loops are isotopic relative to the point.
-/

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff

namespace Canon.PointPush

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A chart around `center` in which nearby points are moved by diffeomorphisms that depend
smoothly on the displacement. -/
structure Mover (center : M) where
  /-- The embedded copy of the vector space. -/
  emb : E → M
  /-- The size of the ball of points that are moved. -/
  radius : ℝ
  /-- The move by a displacement. -/
  move : E → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
  radius_pos : 0 < radius
  emb_zero : emb 0 = center
  contMDiff_emb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ emb
  isOpenEmbedding_emb : IsOpenEmbedding emb
  bijective_emb : ∀ q, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) emb q)
  contMDiff_move : ∀ c : ℝ → E, ContDiff ℝ ∞ c →
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun z : ℝ × M => move (c z.1) z.2
  move_apply : ∀ a ∈ Metric.ball (0 : E) radius, move a (emb 0) = emb a

omit [CompactSpace M] in
/-- Every point has such a chart. -/
theorem nonempty_mover (x : M) : Nonempty (Mover (E := E) x) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (chartAt E x).open_target _ (mem_chart_target E x)
  let e := (OpenPartialHomeomorph.univBall (chartAt E x x) r).trans (chartAt E x).symm
  have hbs : ∀ q, OpenPartialHomeomorph.univBall (chartAt E x x) r q ∈ (chartAt E x).target :=
    fun q => hball (by
      rw [← OpenPartialHomeomorph.univBall_target (chartAt E x x) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp))
  have hes : e.source = univ := eq_univ_of_forall fun q => ⟨by simp, hbs q⟩
  have hdiff : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) := by
    refine OpenPartialHomeomorph.MDifferentiable.trans ⟨?_, ?_⟩
      (mdifferentiable_chart x).symm
    · exact (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.mdifferentiable
        (by simp) |>.mdifferentiableOn
    · rw [OpenPartialHomeomorph.univBall_target _ hr]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞)) |>.contMDiffOn
        |>.mdifferentiableOn (by simp)
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e :=
    contMDiffOn_chart_symm.comp_contMDiff
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff hbs
  have hemb : IsOpenEmbedding e := e.isOpenEmbedding hes
  have hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q) :=
    fun q => hdiff.mfderiv_bijective (by simp [hes])
  let g : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((g.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support
    (g.hasCompactSupport.fderiv ℝ)
  let δ : ℝ := 1 / (4 * (|C| + 1))
  have hδ : 0 < δ := by positivity
  let b : ContDiffBump (0 : E) := ⟨δ, 2 * δ, hδ, by linarith⟩
  let h : E → E := fun c => b c • c
  have hh : ∀ c, ‖h c‖ ≤ 2 * δ := fun c => by
    show ‖b c • c‖ ≤ 2 * δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    by_cases hc : 2 * δ ≤ ‖c‖
    · rw [b.zero_of_le_dist (x := c) (by rwa [dist_zero_right]), zero_mul]
      positivity
    · nlinarith [b.le_one (x := c), b.nonneg (x := c), norm_nonneg c]
  let X : E → E → E := fun c q => g q • h c
  have hX : ∀ c, ContDiff ℝ ∞ (X c) := fun c => g.contDiff.smul contDiff_const
  have hsmall : ∀ c q, ‖fderiv ℝ (X c) q‖₊ ≤ 1 / 2 := fun c q => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const
      (g.contDiffAt (n := ⊤) |>.differentiableAt
      (by simp)), ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ g q‖ * ‖h c‖ ≤ (|C| + 1) * (2 * δ) :=
          mul_le_mul ((hC q).trans (by linarith [le_abs_self C])) (hh c) (norm_nonneg _)
            (by positivity)
      _ = ((1 / 2 : NNReal) : ℝ) := by simp only [δ]; push_cast; field_simp; ring
  choose T U hT hU hUT hTU hT0 hT1 hfix using fun c => exists_isotopy_of_small (hX c) (hsmall c)
  have hX0 : ∀ c q, q ∉ Metric.closedBall (0 : E) 2 → X c q = 0 := fun c q hq => by
    simp [X, g.zero_of_le_dist (x := q) (le_of_lt (not_le.1 (show ¬dist q 0 ≤ g.rOut from hq)))]
  have hcpt := isCompact_closedBall (0 : E) 2
  have hTC : ∀ c q, q ∉ Metric.closedBall (0 : E) 2 → T c 1 q = q := fun c q hq =>
    hfix c 1 q (hX0 c q hq)
  have hUC : ∀ c q, q ∉ Metric.closedBall (0 : E) 2 → U c 1 q = q := fun c q hq => by
    conv_lhs => rw [← hTC c q hq, hUT]
  have hext : ∀ {S R : E → E} (w : M), (∀ q, S (R q) = q) →
      extendById e S (extendById e R w) = w := fun {S R} w hSR => by
    by_cases hw : w ∈ range e
    · obtain ⟨q, rfl⟩ := hw
      rw [extendById_apply hemb.injective, extendById_apply hemb.injective, hSR]
    · simp only [extendById, extend_apply' _ _ _ hw, id]
  have hone : ∀ {S : ℝ → E → E}, ContDiff ℝ ∞ (uncurry S) →
      ContDiff ℝ ∞ fun p : ℝ × E => S 1 p.2 := fun hS =>
        hS.comp (contDiff_const.prodMk contDiff_snd)
  let move : E → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := fun c =>
    { toFun := extendById e (T c 1)
      invFun := extendById e (U c 1)
      left_inv := fun w => hext w (hUT c 1)
      right_inv := fun w => hext w (hTU c 1)
      contMDiff_toFun := (contMDiff_extendById hφ hemb hbij (g := fun _ => T c 1) (hone (hT c))
        hcpt (fun _ => hTC c)).comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)
      contMDiff_invFun := (contMDiff_extendById hφ hemb hbij (g := fun _ => U c 1) (hone (hU c))
        hcpt (fun _ => hUC c)).comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id) }
  refine ⟨⟨e, min δ 1, move, lt_min hδ one_pos, by simp [e], hφ, hemb, hbij, fun c hc => ?_,
    fun a ha => ?_⟩⟩
  · refine contMDiff_extendById hφ hemb hbij (g := fun s => T (c s) 1) ?_ hcpt fun s => hTC (c s)
    simp only [hT1]
    exact contDiff_snd.add ((g.contDiff.comp contDiff_snd).smul
      ((b.contDiff.comp (hc.comp contDiff_fst)).smul (hc.comp contDiff_fst)))
  · rw [mem_ball_zero_iff] at ha
    show extendById e (T a 1) (e 0) = e a
    rw [extendById_apply hemb.injective, hT1]
    show e (0 + g 0 • (b a • a)) = e a
    rw [g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le), b.one_of_mem_closedBall
      (mem_closedBall_zero_iff.2 (ha.le.trans (min_le_left _ _))), one_smul, one_smul, zero_add]

variable (x₀ : M)

/-- Two diffeomorphisms are joined by a smooth family that holds the image of the base point. -/
def Rel (φ ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Prop :=
  ∃ Θ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun z : ℝ × M => Θ z.1 z.2) ∧
      (∀ t, Θ t x₀ = φ x₀) ∧ Θ 0 = φ ∧ Θ 1 = ψ

variable {x₀} {φ ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Every diffeomorphism is joined to itself. -/
theorem Rel.refl (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Rel x₀ φ φ :=
  ⟨fun _ => φ, φ.contMDiff.comp contMDiff_snd, fun _ => rfl, rfl, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Joined diffeomorphisms agree at the base point. -/
theorem Rel.apply_eq (h : Rel x₀ φ ψ) : ψ x₀ = φ x₀ := by
  obtain ⟨Θ, -, hx, -, h1⟩ := h
  rw [← h1, hx]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Being joined is symmetric. -/
theorem Rel.symm (h : Rel x₀ φ ψ) : Rel x₀ ψ φ := by
  obtain ⟨Θ, hΘ, hx, h0, h1⟩ := h
  refine ⟨fun t => Θ (1 - t),
    hΘ.comp ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contMDiff.comp
    contMDiff_fst).prodMk contMDiff_snd), fun t => ?_, by simpa, by simpa⟩
  rw [hx, ← h1, hx]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Being joined is transitive. -/
theorem Rel.trans (h : Rel x₀ φ ψ) (h' : Rel x₀ ψ χ) : Rel x₀ φ χ := by
  obtain ⟨Θ, hΘ, hx, h0, h1⟩ := h
  obtain ⟨Ξ, hΞ, kx, k0, k1⟩ := h'
  refine ⟨fun t => ((Ξ t).trans ψ.symm).trans (Θ t), hΘ.comp (contMDiff_fst.prodMk
    (ψ.symm.contMDiff.comp hΞ)), fun t => ?_, ?_, ?_⟩
  · show Θ t (ψ.symm (Ξ t x₀)) = φ x₀
    rw [kx, ψ.symm_apply_apply, hx]
  · ext w
    show Θ 0 (ψ.symm (Ξ 0 w)) = φ w
    rw [k0, ψ.symm_apply_apply, h0]
  · ext w
    show Θ 1 (ψ.symm (Ξ 1 w)) = χ w
    rw [h1, ψ.apply_symm_apply, k1]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Composing afterwards with one diffeomorphism keeps diffeomorphisms joined. -/
theorem Rel.comp_left (h : Rel x₀ φ ψ) (D : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    Rel x₀ (φ.trans D) (ψ.trans D) := by
  obtain ⟨Θ, hΘ, hx, h0, h1⟩ := h
  refine ⟨fun t => (Θ t).trans D, D.contMDiff.comp hΘ, fun t => ?_, congrArg (·.trans D) h0,
    congrArg (·.trans D) h1⟩
  show D (Θ t x₀) = D (φ x₀)
  rw [hx]

variable (x₀)

/-- The diffeomorphisms that fix the base point, up to isotopy holding it. -/
def fibreSetoid : Setoid {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M // φ x₀ = x₀} where
  r φ ψ := Rel x₀ φ.1 ψ.1
  iseqv := ⟨fun φ => Rel.refl φ.1, Rel.symm, Rel.trans⟩

/-- The fibre of the covering. -/
abbrev Fibre : Type _ := Quotient (fibreSetoid (E := E) x₀)

instance : TopologicalSpace (Fibre (E := E) x₀) := ⊥
instance : DiscreteTopology (Fibre (E := E) x₀) := ⟨rfl⟩

variable [PreconnectedSpace M]

/-- A chart at a point. -/
def mover (c : M) : Mover (E := E) c := (nonempty_mover c).some

omit [CompactSpace M] in
/-- A diffeomorphism carrying the base point to a given point. -/
theorem exists_carrier (c : M) : ∃ φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, φ x₀ = c := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : Nonempty M := ⟨x₀⟩
  have : ConnectedSpace M := ⟨inferInstance⟩
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨Φ, -, -, -, q, hq, -⟩ := isCarried (E := E) (PathConnectedSpace.somePath x₀ c)
  exact ⟨Φ 1, by simpa using (hq 1).symm.trans q.target⟩

/-- The chosen diffeomorphism carrying the base point to a given point. -/
def carrier (c : M) : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M := (exists_carrier x₀ c).choose

omit [CompactSpace M] in
/-- The chosen diffeomorphism carries the base point. -/
theorem carrier_apply (c : M) : carrier (E := E) x₀ c x₀ = c := (exists_carrier x₀ c).choose_spec

/-- The open set trivialised at `c`. -/
def domain (c : M) : Set M := (mover (E := E) c).emb '' Metric.ball 0 (mover (E := E) c).radius

/-- The coordinate of a point in the chart at `c`. -/
def coord (c y : M) : E := invFun (mover (E := E) c).emb y

/-- Over the chart at `c`, a diffeomorphism carrying the base point to `y`. -/
def transport (c y : M) : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
  (carrier x₀ c).trans ((mover c).move (coord c y))

omit [CompactSpace M] in
/-- A transport carries the base point to its point. -/
theorem transport_apply {c y : M} (hy : y ∈ domain (E := E) c) :
    transport (E := E) x₀ c y x₀ = y := by
  obtain ⟨a, ha, rfl⟩ := hy
  show (mover c).move (coord c ((mover c).emb a)) (carrier x₀ c x₀) = _
  rw [carrier_apply, coord, leftInverse_invFun (mover c).isOpenEmbedding_emb.injective a]
  conv_lhs => arg 2; rw [← (mover (E := E) c).emb_zero]
  exact (mover c).move_apply a ha

omit [CompactSpace M] in
/-- Along a smooth curve in a chart the transports form a smooth family. -/
theorem contMDiff_transport (c : M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ)
    (hmem : ∀ s, γ s ∈ domain (E := E) c) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      fun z : ℝ × M => transport (E := E) x₀ c (γ z.1) z.2 := by
  have hc : ContDiff ℝ ∞ fun s => coord (E := E) c (γ s) := by
    refine contMDiff_iff_contDiff.1 fun s => ?_
    obtain ⟨a, -, ha⟩ := hmem s
    have h := contMDiffAt_invFun (mover c).contMDiff_emb (mover c).isOpenEmbedding_emb
      ((mover c).bijective_emb a)
    rw [ha] at h
    exact h.comp s (hγ s)
  exact ((mover c).contMDiff_move _ hc).comp
    (contMDiff_fst.prodMk ((carrier x₀ c).contMDiff.comp contMDiff_snd))

/-- A point of the fibre from a diffeomorphism that carries the base point to `y`. -/
def fibreOf (c : M) {y : M} (hy : y ∈ domain (E := E) c) (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hφ : φ x₀ = y) : Fibre (E := E) x₀ :=
  Quotient.mk _ ⟨φ.trans (transport x₀ c y).symm, by
    show (transport x₀ c y).symm (φ x₀) = x₀
    rw [hφ]
    exact (congrArg (transport (E := E) x₀ c y).symm (transport_apply x₀ hy).symm).trans
      ((transport (E := E) x₀ c y).symm_apply_apply x₀)⟩

/-- The change of coordinates over a point of two charts. -/
def change (i j y : M) (k : Fibre (E := E) x₀) : Fibre (E := E) x₀ :=
  open scoped Classical in
  if h : y ∈ domain (E := E) i ∩ domain (E := E) j then
    Quotient.lift (fun φ : {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M // φ x₀ = x₀} =>
      fibreOf (E := E) x₀ j h.2 (φ.1.trans (transport (E := E) x₀ i y)) (by
      show transport x₀ i y (φ.1 x₀) = y
      rw [φ.2, transport_apply x₀ h.1]))
      (fun φ ψ hr => Quotient.sound ((Rel.comp_left hr _).comp_left _)) k
  else k

omit [CompactSpace M] in
/-- The value of a change of coordinates on a class. -/
theorem change_mk {i j y : M} (hi : y ∈ domain (E := E) i) (hj : y ∈ domain (E := E) j)
    (φ : {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M // φ x₀ = x₀}) :
    change x₀ i j y (Quotient.mk _ φ) = fibreOf x₀ j hj (φ.1.trans (transport x₀ i y)) (by
      show transport x₀ i y (φ.1 x₀) = y
      rw [φ.2, transport_apply x₀ hi]) := by
  rw [change]
  split_ifs with h
  · rfl
  · exact absurd ⟨hi, hj⟩ h

omit [CompactSpace M] in
/-- Points of the fibre read off in another chart. -/
theorem change_fibreOf {i j y : M} (hi : y ∈ domain (E := E) i) (hj : y ∈ domain (E := E) j)
    (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hφ : φ x₀ = y) :
    change x₀ i j y (fibreOf x₀ i hi φ hφ) = fibreOf x₀ j hj φ hφ := by
  rw [fibreOf, change_mk x₀ hi hj]
  refine congrArg (Quotient.mk _) (Subtype.ext (Diffeomorph.ext fun w => ?_))
  show (transport x₀ j y).symm (transport x₀ i y ((transport x₀ i y).symm (φ w))) = _
  rw [Diffeomorph.apply_symm_apply]
  rfl

omit [CompactSpace M] [PreconnectedSpace M] in
/-- The trivialised sets are open. -/
theorem isOpen_domain (c : M) : IsOpen (domain (E := E) c) :=
  (mover c).isOpenEmbedding_emb.isOpenMap _ Metric.isOpen_ball

omit [CompactSpace M] [PreconnectedSpace M] in
/-- A point lies in its own trivialised set. -/
theorem mem_domain (c : M) : c ∈ domain (E := E) c :=
  ⟨0, Metric.mem_ball_self (mover c).radius_pos, (mover c).emb_zero⟩

/-- A smooth family of diffeomorphisms whose track stays in a chart reads constantly in it. -/
theorem fibreOf_family (c : M) (Φ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun z : ℝ × M => Φ z.1 z.2)
    (hmem : ∀ s, Φ s x₀ ∈ domain (E := E) c) :
    fibreOf x₀ c (hmem 0) (Φ 0) rfl = fibreOf x₀ c (hmem 1) (Φ 1) rfl := by
  refine Quotient.sound ⟨fun s => (Φ s).trans (transport x₀ c (Φ s x₀)).symm, ?_, fun s => ?_,
    rfl, rfl⟩
  · have hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ fun s => Φ s x₀ :=
      hΦ.comp (contMDiff_id.prodMk contMDiff_const)
    exact (contMDiff_symm_family (fun s => transport x₀ c (Φ s x₀))
      (contMDiff_transport x₀ c hγ hmem)).comp
      (contMDiff_fst.prodMk hΦ)
  · show (transport x₀ c (Φ s x₀)).symm (Φ s x₀) = (transport x₀ c (Φ 0 x₀)).symm (Φ 0 x₀)
    have h : ∀ u, (transport x₀ c (Φ u x₀)).symm (Φ u x₀) = x₀ := fun u => by
      conv_lhs => arg 2; rw [← transport_apply x₀ (hmem u)]
      exact Diffeomorph.symm_apply_apply _ _
    rw [h, h]

/-- The changes of coordinates are locally constant. -/
theorem eventually_change_eq {i j y₀ : M} (hi : y₀ ∈ domain (E := E) i)
    (hj : y₀ ∈ domain (E := E) j) (k : Fibre (E := E) x₀) :
    ∀ᶠ y in 𝓝 y₀, change x₀ i j y k = change x₀ i j y₀ k := by
  obtain ⟨a₀, ha₀, rfl⟩ := hi
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1
    ((((isOpen_domain (E := E) i).inter (isOpen_domain (E := E) j))).preimage
      (mover i).contMDiff_emb.continuous) a₀ ⟨⟨a₀, ha₀, rfl⟩, hj⟩
  filter_upwards [((mover i).isOpenEmbedding_emb.isOpenMap _ Metric.isOpen_ball).mem_nhds
    ⟨a₀, Metric.mem_ball_self hη, rfl⟩] with y hy
  obtain ⟨a, ha, rfl⟩ := hy
  let γ : ℝ → M := fun s => (mover i).emb (a₀ + Real.smoothTransition s • (a - a₀))
  have hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ := (mover i).contMDiff_emb.comp
    (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)).contMDiff
  have hmem : ∀ s, γ s ∈ domain (E := E) i ∩ domain (E := E) j := fun s => hsub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg s)]
    rw [Metric.mem_ball, dist_eq_norm] at ha
    nlinarith [Real.smoothTransition.le_one s, norm_nonneg (a - a₀)])
  induction k using Quotient.inductionOn with
  | h φ =>
    have h0 : γ 0 = (mover i).emb a₀ := by simp [γ, Real.smoothTransition.zero]
    have h1 : γ 1 = (mover i).emb a := by simp [γ, Real.smoothTransition.one]
    rw [← h0, ← h1, change_mk x₀ (hmem 0).1 (hmem 0).2, change_mk x₀ (hmem 1).1 (hmem 1).2]
    let Φ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := fun s => φ.1.trans (transport x₀ i (γ s))
    have hx : ∀ s, Φ s x₀ = γ s := fun s => by
      show transport x₀ i (γ s) (φ.1 x₀) = γ s
      rw [φ.2, transport_apply x₀ (hmem s).1]
    have h := fibreOf_family x₀ j Φ ((contMDiff_transport x₀ i hγ fun s => (hmem s).1).comp
      (contMDiff_fst.prodMk (φ.1.contMDiff.comp contMDiff_snd)))
      fun s => (hx s).symm ▸ (hmem s).2
    simp only [fibreOf, hx] at h ⊢
    exact h.symm

/-- The covering of the manifold by diffeomorphisms up to isotopies holding the base point. -/
def core : FiberBundleCore M M (Fibre (E := E) x₀) where
  baseSet := domain (E := E)
  isOpen_baseSet := isOpen_domain
  indexAt := id
  mem_baseSet_at := mem_domain
  coordChange := change x₀
  coordChange_self i y hy k := by
    induction k using Quotient.inductionOn with
    | h φ =>
      rw [change_mk x₀ hy hy]
      refine congrArg (Quotient.mk _) (Subtype.ext (Diffeomorph.ext fun w => ?_))
      exact (transport (E := E) x₀ i y).symm_apply_apply _
  continuousOn_coordChange i j := by
    rintro ⟨y, k⟩ ⟨⟨hi, hj⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := change x₀ i j y k)).congr ?_
    rw [Filter.EventuallyEq, nhds_prod_eq, nhds_discrete (Fibre (E := E) x₀), Filter.prod_pure,
      Filter.eventually_map]
    exact (eventually_change_eq x₀ hi hj k).mono fun z hz => hz.symm
  coordChange_comp i j l y hy k := by
    induction k using Quotient.inductionOn with
    | h φ =>
      rw [change_mk x₀ hy.1.1 hy.1.2, change_mk x₀ hy.1.1 hy.2, change_fibreOf x₀ hy.1.2 hy.2]

/-- The covering is a covering map. -/
theorem isCoveringMap_core : IsCoveringMap (core (E := E) x₀).proj :=
  IsCoveringMap.mk _ (fun _ => Fibre (E := E) x₀) (fun y => (core x₀).localTriv y)
    fun y => mem_domain y

/-- The lift of the track of the base point under a family. -/
def lift (Φ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)) (t : unitInterval) :
    (core (E := E) x₀).TotalSpace :=
  ⟨Φ t x₀, fibreOf x₀ (Φ t x₀) (mem_domain (Φ t x₀)) (Φ t) rfl⟩

/-- The lift of a smooth family is continuous. -/
theorem continuous_lift (Φ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun z : ℝ × M => Φ z.1 z.2) :
    Continuous (lift x₀ Φ) := by
  have htr : Continuous fun t : ℝ => Φ t x₀ :=
    hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  set c := Φ t₀ x₀ with hc
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 ((isOpen_domain (E := E) c).preimage htr) t₀
    (mem_domain c)
  refine (((core x₀).localTriv c).continuousAt_of_comp_left
    (htr.comp continuous_subtype_val).continuousAt (mem_domain c) ?_)
  refine ContinuousAt.prodMk (htr.comp continuous_subtype_val).continuousAt
    ((continuousAt_const (y := fibreOf x₀ c (mem_domain c) (Φ t₀) rfl)).congr ?_)
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (t₀ : ℝ) hη)] with t ht
  let u : ℝ → ℝ := fun s => t₀ + Real.smoothTransition s * ((t : ℝ) - t₀)
  have hu : ∀ s, Φ (u s) x₀ ∈ domain (E := E) c := fun s => hsub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg s)]
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at ht
    nlinarith [Real.smoothTransition.le_one s, abs_nonneg ((t : ℝ) - t₀)])
  have h := fibreOf_family x₀ c (fun s => Φ (u s)) (hΦ.comp
    (((contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)) hu
  simp only [u, Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, one_mul,
    add_zero, add_sub_cancel] at h
  exact h.trans (change_fibreOf x₀ (mem_domain _) (hsub ht) (Φ t) rfl).symm

/-- Families from the identity whose tracks of the base point are homotopic loops end in
diffeomorphisms joined by an isotopy holding the point. -/
theorem rel_of_homotopic (Φ Ψ : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun z : ℝ × M => Φ z.1 z.2)
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun z : ℝ × M => Ψ z.1 z.2)
    (hΦ0 : ∀ w, Φ 0 w = w) (hΨ0 : ∀ w, Ψ 0 w = w) {p q : Path x₀ x₀}
    (hp : ∀ t : unitInterval, p t = Φ t x₀) (hq : ∀ t : unitInterval, q t = Ψ t x₀)
    (h : p.Homotopic q) : Rel x₀ (Φ 1) (Ψ 1) := by
  have cov := isCoveringMap_core (E := E) x₀
  have e0 : Φ 0 = Ψ 0 := Diffeomorph.ext fun w => (hΦ0 w).trans (hΨ0 w).symm
  have hl : lift x₀ Ψ 0 = lift x₀ Φ 0 := congrArg
    (fun F : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M => (⟨F x₀, fibreOf x₀ (F x₀) (mem_domain (F x₀)) F rfl⟩ :
      (core (E := E) x₀).TotalSpace)) e0.symm
  have hs : p.toContinuousMap 0 = (core x₀).proj (lift x₀ Φ 0) := hp 0
  have hs' : q.toContinuousMap 0 = (core x₀).proj (lift x₀ Φ 0) := by
    rw [← hl]; exact hq 0
  have k₁ : lift x₀ Φ = cov.liftPath p.toContinuousMap _ hs :=
    (cov.eq_liftPath_iff _).2 ⟨continuous_lift x₀ Φ hΦ, funext fun t => (hp t).symm, rfl⟩
  have k₂ : lift x₀ Ψ = cov.liftPath q.toContinuousMap _ hs' :=
    (cov.eq_liftPath_iff _).2 ⟨continuous_lift x₀ Ψ hΨ, funext fun t => (hq t).symm, hl⟩
  have e := cov.liftPath_apply_one_eq_of_homotopicRel h _ hs hs'
  rw [← k₁, ← k₂] at e
  simp only [lift, Icc.coe_one] at e
  have hx : Φ 1 x₀ = x₀ := by simpa using (hp 1).symm.trans p.target
  have hy : Ψ 1 x₀ = x₀ := by simpa using (hq 1).symm.trans q.target
  obtain ⟨-, e'⟩ := TotalSpace.mk.injEq _ _ _ _ ▸ e
  have e'' : fibreOf x₀ x₀ (mem_domain x₀) (Φ 1) hx =
      fibreOf x₀ x₀ (mem_domain x₀) (Ψ 1) hy := by
    simp only [hx, hy] at e'
    exact eq_of_heq e'
  have r := (Quotient.exact e'').comp_left (transport x₀ x₀ x₀)
  convert r using 1 <;> exact Diffeomorph.ext fun w =>
    ((transport (E := E) x₀ x₀ x₀).apply_symm_apply _).symm

/-- Two pushes of a point along one class give one mapping class. -/
theorem isSmoothlyIsotopicToId_symm_comp {γ : FundamentalGroup M x₀}
    (hφ : IsPointPush x₀ γ φ) (hψ : IsPointPush x₀ γ ψ) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, E) {x₀} (φ.symm ∘ ψ) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, -, p, hp, hpγ⟩ := hφ
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, -, q, hq, hqγ⟩ := hψ
  obtain ⟨Θ, hΘ, hx, h0, h1⟩ := rel_of_homotopic x₀ Φ Ψ hΦ hΨ hΦ0 hΨ0 hp hq
    (Path.Homotopic.Quotient.exact (hpγ.trans hqγ.symm))
  refine ⟨fun z => φ.symm (Θ z.1 z.2), fun z => (Θ z.1).symm (φ z.2), φ.symm.contMDiff.comp hΘ,
    (contMDiff_symm_family Θ hΘ).comp (contMDiff_fst.prodMk (φ.contMDiff.comp contMDiff_snd)),
    fun t w => by simp, fun t w => by simp, fun t w hw => ?_, fun w => ?_, fun w => ?_⟩
  · rw [mem_singleton_iff] at hw
    show φ.symm (Θ t w) = w
    rw [hw, hx, hΦ1, Diffeomorph.symm_apply_apply]
  · show φ.symm (Θ 0 w) = w
    rw [h0, hΦ1, Diffeomorph.symm_apply_apply]
  · show φ.symm (Θ 1 w) = φ.symm (ψ w)
    rw [h1, hΨ1]

end Canon.PointPush

end
