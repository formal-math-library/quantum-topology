/-
The link of the singularity as an oriented three-manifold.
-/
import Canon.Lemmas.Manifold3.EightResolution.Punctured
import Canon.Lemmas.Manifold3.EightResolution.EndParam
import Canon.Lemmas.Manifold.LocalDiffeomorphSlice
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The link

The link is the level `ρ = 1` of the resolution.  It is parametrised by four open pieces of
`ℝ³`: the central piece, with the coordinates `t` and the argument of `s`, and a tube around the
axis of each arm, with the coordinates `a` and the argument of `b`; a point of a piece is moved
to the level along the flow.  The flow lines make the resolution outside the spheres into a
product of the link with a line, and the orientation of the link is the one that, behind the flow
direction, gives the complex orientation.

## Main definitions and results

* `Manifold3.EightResolution.Resolution`: a last stage.
* `Manifold3.EightResolution.Resolution.Link`, with its atlas and
  `Resolution.linkOrientation`.
* `Manifold3.EightResolution.Resolution.collar`: `(u, x) ↦ Θ (-u) x`, with
  `Resolution.isLocalDiffeomorphAt_collar` and `Resolution.reverses_collar`.
-/

open Set Topology Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- A stage whose arms have the lengths of `E₈`. -/
structure Resolution where
  /-- The stage. -/
  stage : Stage
  m_eq : stage.m = bound

namespace Resolution

variable (T : Resolution)

/-- The link: the level `ρ = 1`. -/
abbrev Link : Type := {x : T.stage.carrier // T.stage.rho x = 1}

/-- The link is compact. -/
instance : CompactSpace T.Link :=
  isCompact_iff_compactSpace.1 ((Stage.isCompact_sublevel T.m_eq).of_isClosed_subset
    (isClosed_eq T.stage.continuous_rho continuous_const) fun _ hx => le_of_eq hx)

/-- The link is connected. -/
instance : ConnectedSpace T.Link :=
  isConnected_iff_connectedSpace.1 (Stage.isConnected_level T.m_eq)

/-- The first angle of a piece. -/
def pieceStart : Option (Fin 3) → ℝ
  | none => 0
  | some i => 10 * ((i : ℕ) + 1)

/-- The plane coordinates allowed in a piece. -/
def pieceDomain : Option (Fin 3) → Set ℂ
  | none => {c | c ≠ 0 ∧ c ≠ 1}
  | some _ => {c | ‖c‖ < 1 / 2}

/-- A point lies in the piece `k`. -/
def InPiece (k : Option (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  v 2 ∈ Ioo (pieceStart k) (pieceStart k + 7) ∧ planeCoord v ∈ pieceDomain k

/-- The pieces are open. -/
theorem isOpen_inPiece (k : Option (Fin 3)) : IsOpen {v | InPiece k v} := by
  have h : IsOpen (pieceDomain k) := by
    cases k with
    | none =>
      have e : pieceDomain none = ({0, 1} : Set ℂ)ᶜ := by ext c; simp [pieceDomain]
      rw [e]
      exact (Set.toFinite _).isClosed.isOpen_compl
    | some i => exact isOpen_lt continuous_norm continuous_const
  exact (isOpen_Ioo.preimage (by fun_prop)).inter (h.preimage planeCoord.continuous)

/-- The pieces are disjoint. -/
theorem eq_of_inPiece {k k' : Option (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} (h : InPiece k v)
    (h' : InPiece k' v) : k = k' := by
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  obtain ⟨⟨h3, h4⟩, -⟩ := h'
  rcases k with _ | i <;> rcases k' with _ | i' <;> simp only [pieceStart] at h1 h2 h3 h4
  · rfl
  · have : (0 : ℝ) ≤ ((i' : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · congr 1
    ext
    have a1 : ((i : ℕ) : ℝ) < (i' : ℕ) + 1 := by linarith
    have a2 : ((i' : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
    norm_cast at a1 a2
    omega

/-- The parameter space of the link. -/
def slab : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨⋃ k, {v | InPiece k v}, isOpen_iUnion isOpen_inPiece⟩

/-- The piece of a point. -/
def pieceIndex (z : slab) : Option (Fin 3) := Classical.choose (mem_iUnion.1 z.2)

/-- A point lies in its piece. -/
theorem inPiece_pieceIndex (z : slab) : InPiece (pieceIndex z) z :=
  Classical.choose_spec (mem_iUnion.1 z.2)

/-- The piece is locally constant. -/
theorem eventually_pieceIndex_eq (z : slab) : ∀ᶠ w in 𝓝 z, pieceIndex w = pieceIndex z := by
  filter_upwards [((isOpen_inPiece (pieceIndex z)).preimage continuous_subtype_val).mem_nhds
    (inPiece_pieceIndex z)] with w hw
  exact eq_of_inPiece (inPiece_pieceIndex w) hw

/-- The flow coordinates of a piece. -/
def piece : Option (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) → T.stage.carrier
  | none, p => T.stage.freePoint ((endParam 0 p).2, (endParam 0 p).1 + 0)
  | some i, p => T.stage.arm i (endParam (T.stage.m i) p)

/-- The flow translates the flow coordinate. -/
theorem flow_piece (k : Option (Fin 3)) (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    T.stage.flow u (T.piece k (0, v)) = T.piece k (u, v) := by
  cases k with
  | none =>
    refine (T.stage.flow_free u
      ((endParam 0 (0, v)).2, (endParam 0 (0, v)).1 + 0)).trans ?_
    refine congrArg (fun q => T.stage.sphere none (Ruled.inr q)) ?_
    rw [← scale_endParam 0 u v]
    simp [scale]
  | some i =>
    simp only [piece, T.stage.flow_arm, scale_endParam]

/-- The flow coordinates are smooth. -/
theorem contMDiff_piece (k : Option (Fin 3)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ (T.piece k) := by
  cases k with
  | none =>
    exact (T.stage.isLocalDiffeomorph_sphere none).contMDiff.comp
      ((Manifold.OpenGluing.contMDiff_inr isSmooth_ruledGluing).comp
        ((swapShift 0).contMDiff.comp (contMDiff_planeParam 0)))
  | some i => exact (T.stage.isLocalDiffeomorph_arm i).contMDiff.comp (contMDiff_planeParam _)

/-- The flow coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_piece (k : Option (Fin 3)) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ (T.piece k) := fun p => by
  cases k with
  | none =>
    exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_endParam 0 p)
      (IsLocalDiffeomorphAt.comp _ _ ((swapShift 0).isLocalDiffeomorph _)
        (IsLocalDiffeomorphAt.comp _ _
          (Manifold.OpenGluing.isLocalDiffeomorphAt_inr isSmooth_ruledGluing _)
          (T.stage.isLocalDiffeomorph_sphere none _)))
  | some i =>
    exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_endParam _ p)
      (T.stage.isLocalDiffeomorph_arm i _)

/-- The flow coordinates preserve orientation. -/
theorem preserves_piece (k : Option (Fin 3)) :
    (Manifold.lineOrientation.prod sectionOrientation).Preserves T.stage.orientation
      (T.piece k) := fun p => by
  cases k with
  | none =>
    have h1 : (Manifold.lineOrientation.prod sectionOrientation).PreservesAt Plane.orientation
        (swapShift 0 ∘ planeParam 0) p :=
      Manifold.Orientation.PreservesAt.comp (preserves_swapShift 0 _) (preserves_endParam 0 p)
        (((swapShift 0).contMDiff _).mdifferentiableAt (by simp))
        ((contMDiff_planeParam 0 p).mdifferentiableAt (by simp))
    have h2 : (Manifold.lineOrientation.prod sectionOrientation).PreservesAt Ruled.orientation
        (ruledGluing.inr ∘ swapShift 0 ∘ planeParam 0) p :=
      Manifold.Orientation.PreservesAt.comp (Ruled.preserves_inr _) h1
        ((Manifold.OpenGluing.contMDiff_inr isSmooth_ruledGluing _).mdifferentiableAt (by simp))
        (((swapShift 0).contMDiff.comp (contMDiff_planeParam 0)).mdifferentiableAt (by simp))
    exact Manifold.Orientation.PreservesAt.comp (T.stage.preserves_sphere none _) h2
      ((T.stage.isLocalDiffeomorph_sphere none _).contMDiffAt.mdifferentiableAt (by simp))
      (((Manifold.OpenGluing.contMDiff_inr isSmooth_ruledGluing).comp
        ((swapShift 0).contMDiff.comp (contMDiff_planeParam 0))).mdifferentiableAt (by simp))
  | some i =>
    exact Manifold.Orientation.PreservesAt.comp (g := fun q => T.stage.arm i (Plane.coe q))
      (T.stage.preserves_arm i _) (preserves_endParam _ p)
      ((T.stage.isLocalDiffeomorph_arm i _).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_planeParam _ p).mdifferentiableAt (by simp))

/-- On a piece `ρ` is positive. -/
theorem rho_piece_pos {k : Option (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} (h : InPiece k v) :
    0 < T.stage.rho (T.piece k (0, v)) := by
  cases k with
  | none =>
    refine T.stage.rho_freePoint_pos
      (p := ((endParam 0 (0, v)).2, (endParam 0 (0, v)).1 + 0))
      ⟨Complex.exp_ne_zero _, ?_, ?_⟩
    · simpa [endParam, pieceDomain] using h.2.1
    · simpa [endParam, pieceDomain] using h.2.2
  | some i =>
    refine Stage.rho_arm_pos T.m_eq i (a := (endParam (T.stage.m i) (0, v)).1)
      (b := (endParam (T.stage.m i) (0, v)).2) (Complex.exp_ne_zero _) ?_
    have hc : ‖planeCoord v‖ < 1 / 2 := h.2
    have hb : ‖(endParam (T.stage.m i) (0, v)).2‖ = 1 := by
      simp [endParam, logCoord_apply, Complex.norm_exp]
    have ha : (endParam (T.stage.m i) (0, v)).1 = planeCoord v := by simp [endParam]
    rw [transverse, norm_mul, norm_pow, norm_pow, hb, one_pow, mul_one, ha]
    calc ‖planeCoord v‖ ^ (T.stage.m i + 1) ≤ ‖planeCoord v‖ :=
          pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
      _ < 1 / 2 := hc

/-- The parametrisation of the link. -/
def param (z : slab) : T.Link :=
  ⟨T.stage.project (T.piece (pieceIndex z) (0, z)),
    T.stage.rho_project (T.rho_piece_pos (inPiece_pieceIndex z))⟩

/-- Moving the parametrised points along the flow. -/
def flowParam (p : ℝ × slab) : T.stage.carrier := T.stage.flow p.1 (T.param p.2).1

/-- The time to the level, on a piece. -/
def pieceTime (k : Option (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  T.stage.levelTime (T.piece k (0, v))

/-- The time to the level is smooth near a point of the piece. -/
theorem eventually_contDiffAt_pieceTime {k : Option (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    (h : InPiece k v) : ∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ (T.pieceTime k) w := by
  filter_upwards [(isOpen_inPiece k).mem_nhds h] with w hw
  have h1 : ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ (fun w => T.piece k ((0 : ℝ), w)) w :=
    ((T.contMDiff_piece k).comp (contMDiff_const.prodMk contMDiff_id)) w
  have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => -Real.log r / 60)
      (T.stage.rho (T.piece k (0, w))) :=
    ((Real.contDiffAt_log.2 (T.rho_piece_pos hw).ne').neg).div_const 60
  have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (T.pieceTime k) w :=
    (h2.contMDiffAt.comp _ (T.stage.contMDiff_rho _)).comp w h1
  exact h3.contDiffAt

/-- Near a point, moving the parametrised points is a shifted piece. -/
theorem flowParam_eventuallyEq (p : ℝ × slab) :
    T.flowParam =ᶠ[𝓝 p] (T.piece (pieceIndex p.2) ∘ shear (T.pieceTime (pieceIndex p.2))) ∘
      Prod.map id Subtype.val := by
  filter_upwards [continuousAt_snd.eventually (eventually_pieceIndex_eq p.2)] with q hq
  simp only [flowParam, param, comp_apply, Prod.map, id, hq, shear, pieceTime, Stage.project]
  rw [← T.stage.flow_add, T.flow_piece]

/-- The orientation of the parameter space. -/
def slabOrientation : Manifold.Orientation (𝓡 3) slab :=
  sectionOrientation.comap Subtype.val
    ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) slab).contMDiff.of_le (by simp))
    fun z => ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) slab z).bijective_mfderiv
      (by simp))

/-- Moving the parametrised points is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flowParam :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ T.flowParam := fun p => by
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (T.flowParam_eventuallyEq p).symm
  refine IsLocalDiffeomorphAt.comp (𝓡∂ 4) T.stage.carrier
    (f := (Prod.map id Subtype.val : ℝ × slab → ℝ × EuclideanSpace ℝ (Fin 3)))
    (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (g := T.piece (pieceIndex p.2) ∘
      shear (T.pieceTime (pieceIndex p.2))) ?_ ?_
  · exact (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      (Manifold.isLocalDiffeomorph_subtype_val slab) p
  · exact IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_shear (T.eventually_contDiffAt_pieceTime (inPiece_pieceIndex p.2)))
      (T.isLocalDiffeomorph_piece _ _)

/-- Moving the parametrised points preserves orientation. -/
theorem preserves_flowParam :
    (Manifold.lineOrientation.prod slabOrientation).Preserves T.stage.orientation
      T.flowParam := fun p => by
  have hh := T.eventually_contDiffAt_pieceTime (inPiece_pieceIndex p.2)
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : slab → _) p.2 :=
    (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) slab p.2).contMDiffAt.mdifferentiableAt
      (by simp)
  have h1 : (Manifold.lineOrientation.prod sectionOrientation).PreservesAt T.stage.orientation
      (T.piece (pieceIndex p.2) ∘ shear (T.pieceTime (pieceIndex p.2)))
      (Prod.map id Subtype.val p) :=
    Manifold.Orientation.PreservesAt.comp (T.preserves_piece _ _)
      (preservesAt_shear hh.self_of_nhds)
      ((T.contMDiff_piece _ _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_shear hh).contMDiffAt.mdifferentiableAt (by simp))
  have h2 : (Manifold.lineOrientation.prod slabOrientation).PreservesAt
      (Manifold.lineOrientation.prod sectionOrientation) (Prod.map id Subtype.val) p :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
      (Manifold.Orientation.preserves_comap sectionOrientation Subtype.val _ _ p.2) mdifferentiableAt_id hval
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
    (T.flowParam_eventuallyEq p).symm
  exact Manifold.Orientation.PreservesAt.comp h1 h2
    ((IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_shear hh)
      (T.isLocalDiffeomorph_piece _ _)).contMDiffAt.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap hval)

/-- The parametrised points are the moved points at time `0`. -/
theorem flowParam_zero (z : slab) : T.flowParam (0, z) = (T.param z).1 := T.stage.flow_zero _

/-- A moved parametrised point determines the time. -/
theorem eq_zero_of_flowParam_eq {p : ℝ × slab} {x : T.Link} (h : T.flowParam p = x.1) :
    p.1 = 0 ∧ T.param p.2 = x := by
  have h' := congrArg T.stage.rho h
  rw [flowParam, Stage.rho_flow, (T.param p.2).2, x.2, mul_one, Real.exp_eq_one_iff] at h'
  have hu : p.1 = 0 := (mul_eq_zero.1 h').resolve_left (by norm_num)
  rw [flowParam, hu, T.stage.flow_zero] at h
  exact ⟨hu, Subtype.ext h⟩

/-- The parametrisation is continuous. -/
theorem continuous_param : Continuous T.param := by
  refine continuous_induced_rng.2 ?_
  exact ((T.isLocalDiffeomorph_flowParam).contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id)).congr fun z => T.flowParam_zero z

/-- The local inverse of moving, at a point at time `0`, as a map to the parameter space. -/
def section' (z : slab) (x : T.stage.carrier) : slab :=
  ((T.isLocalDiffeomorph_flowParam (0, z)).localInverse x).2

/-- The local inverse is smooth. -/
theorem contMDiffAt_section (z : slab) :
    ContMDiffAt (𝓡∂ 4) (𝓡 3) ∞ (T.section' z) (T.param z).1 := by
  rw [← flowParam_zero]
  exact contMDiffAt_snd.comp _
    (T.isLocalDiffeomorph_flowParam (0, z)).localInverse_contMDiffAt

/-- The local inverse inverts the parametrisation. -/
theorem eventually_section_param (z : slab) :
    ∀ᶠ w in 𝓝 z, T.section' z (T.param w).1 = w := by
  have h := (T.isLocalDiffeomorph_flowParam (0, z)).localInverse_eventuallyEq_left
  filter_upwards [(Continuous.prodMk continuous_const continuous_id :
    Continuous fun w : slab => ((0 : ℝ), w)).continuousAt.eventually h] with w hw
  rw [section', ← T.flowParam_zero w]
  exact congrArg Prod.snd hw

/-- The parametrisation inverts the local inverse. -/
theorem eventually_param_section (z : slab) :
    ∀ᶠ x : T.Link in 𝓝 (T.param z), T.param (T.section' z x.1) = x := by
  have h := (T.isLocalDiffeomorph_flowParam (0, z)).localInverse_eventuallyEq_right
  rw [flowParam_zero] at h
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with x hx
  exact (T.eq_zero_of_flowParam_eq hx).2

/-- The parametrisation is a local homeomorphism. -/
theorem isLocalHomeomorph_param : IsLocalHomeomorph T.param := by
  have hopen : IsOpenMap T.param := by
    refine isOpenMap_iff_nhds_le.2 fun z s hs => ?_
    have h1 : ContinuousAt (fun x : T.Link => T.section' z x.1) (T.param z) :=
      (T.contMDiffAt_section z).continuousAt.comp continuous_subtype_val.continuousAt
    have h2 : Tendsto (fun x : T.Link => T.section' z x.1) (𝓝 (T.param z)) (𝓝 z) := by
      have h3 := h1.tendsto
      rwa [(T.eventually_section_param z).self_of_nhds] at h3
    filter_upwards [h2.eventually hs, T.eventually_param_section z] with x hx hx'
    rw [← hx']
    exact hx
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun z => ?_
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (T.eventually_section_param z)
  exact ⟨U, hUo.mem_nhds hzU, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (T.continuous_param.comp continuous_subtype_val)
    (fun w w' h => Subtype.ext (by
      rw [← hU w.1 w.2, ← hU w'.1 w'.2]
      exact congrArg (fun x : T.Link => T.section' z x.1) h))
    (hopen.comp hUo.isOpenMap_subtype_val)⟩

/-- An angle in `(0, 7)` with the same cosine and sine. -/
theorem exists_angle (w : ℂ) (hw : ‖w‖ = 1) (a : ℝ) :
    ∃ θ ∈ Ioo a (a + 7), Complex.exp (θ * Complex.I) = w := by
  obtain ⟨φ, hφ⟩ := Complex.norm_eq_one_iff w |>.1 hw
  refine ⟨toIocMod Real.two_pi_pos a φ, ⟨(toIocMod_mem_Ioc _ _ _).1, ?_⟩, ?_⟩
  · have h := (toIocMod_mem_Ioc Real.two_pi_pos a φ).2
    linarith [Real.pi_lt_d2]
  · rw [← hφ, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-toIocDiv Real.two_pi_pos a φ, ?_⟩
    rw [toIocMod]
    push_cast [zsmul_eq_mul]
    ring

/-- Every point of the link is parametrised. -/
theorem surjective_param : Surjective T.param := by
  intro x
  have key : ∀ (k : Option (Fin 3)) (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)), InPiece k v →
      x.1 = T.piece k (u, v) → ∃ z, T.param z = x := by
    intro k u v hv hx
    refine ⟨⟨v, mem_iUnion.2 ⟨k, hv⟩⟩, Subtype.ext ?_⟩
    have hk : pieceIndex ⟨v, mem_iUnion.2 ⟨k, hv⟩⟩ = k :=
      eq_of_inPiece (inPiece_pieceIndex _) hv
    change T.stage.project (T.piece (pieceIndex _) (0, v)) = x.1
    rw [hk, ← T.stage.project_flow u (T.rho_piece_pos hv), T.flow_piece, ← hx,
      T.stage.project_of_rho_eq_one x.2]
  have hpos : 0 < T.stage.rho x.1 := by rw [x.2]; exact one_pos
  rcases (Stage.rho_pos_iff T.m_eq).1 hpos with ⟨p, hp, hx⟩ | ⟨i, b, hb, hx⟩
  · obtain ⟨θ, hθ, he⟩ := exists_angle (p.1 / ‖p.1‖)
      (by simp [hp.1]) (pieceStart none)
    refine key none (Real.log ‖p.1‖) (sectionPoint p.2 θ) ⟨by simpa using hθ, ?_⟩ ?_
    · rw [planeCoord_sectionPoint]
      exact ⟨hp.2.1, hp.2.2⟩
    · rw [hx]
      refine congrArg (fun q => T.stage.sphere none (Ruled.inr q)) ?_
      have hn : (‖p.1‖ : ℂ) ≠ 0 := by simpa using hp.1
      refine Prod.ext ?_ ?_
      · simp [endParam, logCoord_apply, Complex.exp_add, he,
          ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hp.1)]
        field_simp
      · simp [endParam]
  · obtain ⟨θ, hθ, he⟩ := exists_angle (b / ‖b‖) (by simp [hb]) (pieceStart (some i))
    refine key (some i) (Real.log ‖b‖ / ((T.stage.m i : ℝ) + 1)) (sectionPoint 0 θ)
      ⟨by simpa using hθ, by simp [pieceDomain]⟩ ?_
    rw [hx]
    refine congrArg (T.stage.arm i) ?_
    have hn : (‖b‖ : ℂ) ≠ 0 := by simpa using hb
    have hm : ((T.stage.m i : ℝ) + 1) * (Real.log ‖b‖ / ((T.stage.m i : ℝ) + 1)) =
        Real.log ‖b‖ := mul_div_cancel₀ _ (by positivity)
    refine Prod.ext ?_ ?_
    · simp [endParam]
    · simp only [endParam, logCoord_apply, sectionPoint_two, hm,
        Complex.exp_add, he, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hb)]
      field_simp

/-- The change of parameters is a local diffeomorphism that preserves orientation. -/
theorem exists_transition {x y : slab} (h : T.param x = T.param y) :
    ∃ φ : slab → slab, φ x = y ∧ (∀ᶠ z in 𝓝 x, T.param (φ z) = T.param z) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x ∧ slabOrientation.PreservesAt slabOrientation φ x := by
  set φ : slab → slab := fun z => T.section' y (T.param z).1 with hφ
  have hsm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x := by
    have h1 : ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ (fun z : slab => (T.param z).1) x :=
      ((T.isLocalDiffeomorph_flowParam.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)) x).congr_of_eventuallyEq
          (Eventually.of_forall fun z => (T.flowParam_zero z).symm)
    exact ContMDiffAt.comp (g := T.section' y) x (by rw [h]; exact T.contMDiffAt_section y) h1
  have hx : φ x = y := by
    simp only [hφ, h]
    exact (T.eventually_section_param y).self_of_nhds
  have hq : ∀ᶠ z in 𝓝 x, T.param (φ z) = T.param z :=
    T.continuous_param.continuousAt.eventually (by rw [h]; exact T.eventually_param_section y)
  -- beside the identity of the time it is a change of flow coordinates
  have hG : ∀ᶠ p : ℝ × slab in 𝓝 (0, x), T.flowParam (Prod.map id φ p) = T.flowParam p := by
    filter_upwards [continuousAt_snd.eventually hq] with p hp
    simp only [flowParam, Prod.map, id, hp]
  have hl := T.isLocalDiffeomorph_flowParam (0, y)
  have hxy : T.flowParam (0, x) = T.flowParam (0, y) := by rw [flowParam_zero, flowParam_zero, h]
  have hcont : ContinuousAt (Prod.map id φ : ℝ × slab → ℝ × slab) ((0 : ℝ), x) :=
    continuousAt_id.prodMap hsm.continuousAt
  have hψ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id φ : ℝ × slab → ℝ × slab) ((0 : ℝ), x) := by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (g := hl.localInverse) _ _ (T.isLocalDiffeomorph_flowParam (0, x))
        (by rw [hxy]; exact hl.localInverse_isLocalDiffeomorphAt)) ?_
    have h1 : ∀ᶠ p : ℝ × slab in 𝓝 ((0 : ℝ), y), hl.localInverse (T.flowParam p) = p :=
      hl.localInverse_eventuallyEq_left
    have h2 : Tendsto (Prod.map id φ : ℝ × slab → ℝ × slab) (𝓝 ((0 : ℝ), x))
        (𝓝 ((0 : ℝ), y)) := by
      have := hcont.tendsto
      simpa [hx] using this
    filter_upwards [hG, h2.eventually h1] with p hp hp'
    rw [comp_apply, ← hp, hp']
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x :=
    Manifold.isLocalDiffeomorphAt_of_prodMap_id hψ
  have hψo : (Manifold.lineOrientation.prod slabOrientation).PreservesAt
      (Manifold.lineOrientation.prod slabOrientation) (Prod.map id φ) ((0 : ℝ), x) := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := T.flowParam)
      (T.preserves_flowParam _) ?_
      ((T.isLocalDiffeomorph_flowParam _).contMDiffAt.mdifferentiableAt (by simp))
      (hψ.contMDiffAt.mdifferentiableAt (by simp))
    exact (T.preserves_flowParam _).congr_of_eventuallyEq (hG.mono fun p hp => hp.symm)
  refine ⟨φ, hx, hq, hsm, ?_⟩
  rcases Manifold.Orientation.preservesAt_or_neg slabOrientation slabOrientation
    (hloc.bijective_mfderiv (by simp)) with ho | ho
  · exact ho
  · have h' := Manifold.Orientation.PreservesAt.prodMap (p := ((0 : ℝ), x)) (f := id)
      (Manifold.Orientation.preservesAt_id Manifold.lineOrientation _) ho mdifferentiableAt_id
      (hsm.mdifferentiableAt (by simp))
    rw [Manifold.Orientation.prod_neg] at h'
    exact absurd h' hψo.not_neg

/-- The changes of parameters are smooth. -/
theorem hasContMDiffTransitions_param :
    Manifold.HasContMDiffTransitions (𝓡 3) ∞ T.param := fun _ _ h => by
  obtain ⟨φ, h1, h2, h3, -⟩ := T.exists_transition h
  exact ⟨φ, h3, h1, h2⟩

/-- The atlas of the link. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) T.Link :=
  T.isLocalHomeomorph_param.chartedSpace T.surjective_param

/-- The link is a smooth manifold. -/
instance : IsManifold (𝓡 3) ∞ T.Link :=
  Manifold.isManifold_chartedSpace T.isLocalHomeomorph_param T.surjective_param
    T.hasContMDiffTransitions_param

/-- The parametrisation is a local diffeomorphism. -/
theorem isLocalDiffeomorph_param : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ T.param :=
  Manifold.isLocalDiffeomorph_chartedSpace T.isLocalHomeomorph_param T.surjective_param
    T.hasContMDiffTransitions_param

/-- The link has an orientation for which the parametrisation is positive. -/
theorem exists_linkOrientation :
    ∃ o : Manifold.Orientation (𝓡 3) T.Link, slabOrientation.Preserves o T.param := by
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (n := ∞) (by simp) slabOrientation T.isLocalDiffeomorph_param T.surjective_param
    fun x y h => by
      obtain ⟨φ, h1, h2, h3, h4⟩ := T.exists_transition h
      exact ⟨φ, h1, h2, h3.mdifferentiableAt (by simp), h4⟩
  exact ⟨o, ho⟩

/-- The orientation of the link. -/
def linkOrientation : Manifold.Orientation (𝓡 3) T.Link := Classical.choose T.exists_linkOrientation

/-- The parametrisation preserves orientation. -/
theorem preserves_param : slabOrientation.Preserves T.linkOrientation T.param :=
  Classical.choose_spec T.exists_linkOrientation

/-- The collar of the link: the flow backwards. -/
def collar (p : ℝ × T.Link) : T.stage.carrier := T.stage.flow (-p.1) p.2.1

/-- The function `ρ` on the collar. -/
theorem rho_collar (p : ℝ × T.Link) :
    T.stage.rho (T.collar p) = Real.exp (60 * -p.1) := by
  rw [collar, Stage.rho_flow, p.2.2, mul_one]

/-- The collar is injective. -/
theorem injective_collar : Injective T.collar := by
  rintro ⟨u, x⟩ ⟨u', x'⟩ h
  have h1 := congrArg T.stage.rho h
  rw [rho_collar, rho_collar, Real.exp_eq_exp] at h1
  have hu : u = u' := by
    change (60 : ℝ) * -u = 60 * -u' at h1
    linarith
  subst hu
  refine Prod.ext rfl (Subtype.ext ?_)
  have h2 := congrArg (T.stage.flow u) h
  simpa [collar, ← T.stage.flow_add, T.stage.flow_zero] using h2

/-- The collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ T.collar := by
  rintro ⟨u, x⟩
  obtain ⟨z, rfl⟩ := T.surjective_param x
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (j := Prod.map id T.param)
    (w := (u, z)) ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      T.isLocalDiffeomorph_param (u, z)) ?_
  have hneg : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => -t :=
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp (f := Prod.map (fun t : ℝ => -t) id) _ _
    (hneg.prodMap (Diffeomorph.refl (𝓡 3) slab ∞).isLocalDiffeomorph (u, z))
    (T.isLocalDiffeomorph_flowParam (-u, z))

/-- The collar reverses orientation. -/
theorem reverses_collar :
    (Manifold.lineOrientation.prod T.linkOrientation).Preserves (-T.stage.orientation)
      T.collar := by
  rintro ⟨u, x⟩
  obtain ⟨z, rfl⟩ := T.surjective_param x
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id _).neg
  have hnd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.map (fun t : ℝ => -t) id : ℝ × slab → ℝ × slab) (u, z) :=
    hneg.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id
  have h1 : (Manifold.lineOrientation.prod slabOrientation).PreservesAt
      (-(Manifold.lineOrientation.prod slabOrientation))
      (Prod.map (fun t : ℝ => -t) id) (u, z) := by
    rw [← Manifold.Orientation.neg_prod]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hneg (by norm_num) _)
      (Manifold.Orientation.preservesAt_id _ _) hneg.differentiableAt.mdifferentiableAt
      mdifferentiableAt_id
  have h2 : (Manifold.lineOrientation.prod slabOrientation).PreservesAt (-T.stage.orientation)
      (T.flowParam ∘ Prod.map (fun t : ℝ => -t) id) (u, z) :=
    Manifold.Orientation.PreservesAt.comp (T.preserves_flowParam (-u, z)).neg h1
      ((T.isLocalDiffeomorph_flowParam _).contMDiffAt.mdifferentiableAt (by simp)) hnd
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id T.param) (w := (u, z))
    (Manifold.Orientation.PreservesAt.prodMap (p := (u, z))
      (Manifold.Orientation.preservesAt_id _ _) (T.preserves_param z) mdifferentiableAt_id
      ((T.isLocalDiffeomorph_param z).contMDiffAt.mdifferentiableAt (by simp)))
    h2 ((T.isLocalDiffeomorph_collar _).contMDiffAt.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap
      ((T.isLocalDiffeomorph_param z).contMDiffAt.mdifferentiableAt (by simp)))

end Resolution

end EightResolution

end Manifold3
