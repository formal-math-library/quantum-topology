/-
Members of a family of covers on the collars and on the models.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.CoverFamily
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve

/-!
# A family of covers on collars and models

The values of a family of covers on the core are holomorphic in the parameters and in any
coordinate, so its readings on the collars are holomorphic near the circles of radius `3 / 2`.
At each parameter the member is a holomorphic function on every model, and its reading on a collar
is that function seen through the gluing.

## Main definitions

* `CoverDiscs.collarSet`, `CoverDiscs.modelValue`.

## Main results

* `CoverDiscs.IsCoverFamily.differentiableOn_collarValue`,
  `CoverDiscs.IsCoverFamily.differentiableOn_modelValue`.
* `CoverDiscs.coreValue_eq_modelValue`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {V : Type}

/-- The pairs of a parameter in `O` and a number read in the collar at a cut. -/
def collarSet (O : Set (Param F.crit C.nodes n × V)) (s : Cut F.crit C.nodes) :
    Set ((Param F.crit C.nodes n × V) × ℂ) :=
  {a | a.1 ∈ O ∧ ‖a.1.1‖ < 1 / 8 ∧ 1 < ‖a.2‖ ∧
    1 < ‖fromPiece a.1.1 s a.2‖ ∧ ‖fromPiece a.1.1 s a.2‖ < 2}

open scoped Classical in
/-- The function `G q` on a model, read in the plane: `0` off the model. -/
def modelValue (G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ)
    (q : Param F.crit C.nodes n × V) (p : Cut F.crit C.nodes) (u : ℂ) : ℂ :=
  if h : ‖q.1‖ < 1 / 8 ∧ u ∈ pieceDom q.1 p then
    G q h.1 (F.ofPiece q.1 h.1 ⟨_, shift_add_mem h.2⟩) else 0

/-- On the circle of radius `3 / 2` the numbers read in a collar are away from its ends. -/
theorem norm_fromPiece_bounds {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    (s : Cut F.crit C.nodes) {u : ℂ} (hu : ‖u‖ = 3 / 2) :
    1 < ‖fromPiece w s u‖ ∧ ‖fromPiece w s u‖ < 2 := by
  rcases s with j | ⟨k, b⟩
  · have hd := Param.norm_crit_lt hw j
    have hlt : ‖w.1 j‖ < ‖u‖ ^ 2 := by rw [hu]; linarith
    have h : ‖fromPiece w (.inl j : Cut F.crit C.nodes) u‖ ^ 2 = ‖u ^ 2 + w.1 j‖ := by
      rw [← norm_pow]
      exact congrArg _ (critRoot_sq hlt)
    have h1 := norm_add_le (u ^ 2) (w.1 j)
    have h2 := norm_sub_norm_le (u ^ 2) (-w.1 j)
    rw [norm_neg, sub_neg_eq_add] at h2
    rw [norm_pow, hu] at h1 h2
    constructor <;> nlinarith [norm_nonneg (fromPiece w (.inl j : Cut F.crit C.nodes) u)]
  · obtain ⟨hd, ht⟩ := Param.norm_node_lt hw k
    have h1 : ‖(w.2.1 k).2 / u + (w.2.1 k).1‖ ≤ 1 / 12 + 1 / 8 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ hd.le)
      rw [norm_div, hu, div_le_iff₀ (by norm_num)]
      linarith
    have h2 := norm_sub_norm_le u (-((w.2.1 k).2 / u + (w.2.1 k).1))
    have h3 := norm_add_le u ((w.2.1 k).2 / u + (w.2.1 k).1)
    rw [norm_neg, sub_neg_eq_add, ← add_assoc, hu] at h2
    rw [← add_assoc, hu] at h3
    constructor <;> simp only [fromPiece] <;> linarith

/-- The circle of radius `3 / 2` is read in the collar. -/
theorem mem_collarSet {O : Set (Param F.crit C.nodes n × V)} {q : Param F.crit C.nodes n × V}
    (hq : q ∈ O) (hw : ‖q.1‖ < 1 / 8) (s : Cut F.crit C.nodes) {u : ℂ} (hu : ‖u‖ = 3 / 2) :
    (q, u) ∈ F.collarSet O s :=
  ⟨hq, hw, by rw [hu]; norm_num, F.norm_fromPiece_bounds hw s hu⟩

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The numbers read in a collar vary holomorphically with the parameter and the variable. -/
theorem analyticAt_fromPiece_fst (s : Cut F.crit C.nodes)
    {a : (Param F.crit C.nodes n × V) × ℂ} (hw : ‖a.1.1‖ < 1 / 8) (hu : 1 < ‖a.2‖) :
    AnalyticAt ℂ (fun a : (Param F.crit C.nodes n × V) × ℂ => fromPiece a.1.1 s a.2) a := by
  have hfst : AnalyticAt ℂ (fun b : Param F.crit C.nodes n × V => b.1) a.1 := analyticAt_fst
  rcases s with j | ⟨k, b⟩
  · refine (analyticAt_critRoot ?_).comp₂ (analyticAt_crit_fst (z := a.2) hfst j) analyticAt_snd
    nlinarith [Param.norm_crit_lt hw j]
  · have hk := analyticAt_node_fst (z := a.2) hfst k
    have h₁ : AnalyticAt ℂ (fun p : (Param F.crit C.nodes n × V) × ℂ => (p.1.1.2.1 k).1) a :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hk
    have h₂ : AnalyticAt ℂ (fun p : (Param F.crit C.nodes n × V) × ℂ => (p.1.1.2.1 k).2) a :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hk
    exact (analyticAt_snd.add (h₂.div analyticAt_snd fun h => by
      rw [show a.2 = 0 from h, norm_zero] at hu
      linarith)).add h₁

variable {F} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} {pole : P → V → C.carrier}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)}

/-- A point of a disc is no pole. -/
theorem IsCoverFamily.pole_ne (hG : F.IsCoverFamily f P r pole G O)
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) (p : P) {s : Cut F.crit C.nodes ⊕ Fin n}
    {z : ℂ} (hz : ‖z‖ ≤ 2) : pole p q.2 ≠ (F.coord s).symm z := fun h =>
  hG.pole_notMem q hq p s ⟨z, mem_closedBall_zero_iff.2 hz, h.symm⟩

/-- The moved poles are in the core. -/
theorem IsCoverFamily.pole_mem_core (hG : F.IsCoverFamily f P r pole G O)
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) (p : P) : pole p q.2 ∈ F.core := by
  by_contra h
  obtain ⟨s, z, hz, he⟩ := mem_iUnion.1 (not_not.1 h)
  exact hG.pole_ne hq p ((mem_closedBall_zero_iff.1 hz).trans one_le_two) he.symm

/-- The values on the core are holomorphic in the parameters and in any coordinate. -/
theorem IsCoverFamily.differentiableAt_coreValue (hG : F.IsCoverFamily f P r pole G O)
    {e : OpenPartialHomeomorph C.carrier ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier)
    {z : ℂ} (hz : z ∈ e.target) {q : Param F.crit C.nodes n × V} (hq : q ∈ O)
    (hcore : e.symm z ∈ F.core) (hpole : ∀ p, pole p q.2 ≠ e.symm z) :
    DifferentiableAt ℂ (fun a : (Param F.crit C.nodes n × V) × ℂ =>
      F.coreValue G a.1 (e.symm a.2)) (q, z) := by
  set c := chartAt ℂ (e.symm z)
  have hτ : DifferentiableAt ℂ (c ∘ e.symm) z :=
    mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _)
      (mem_chart_source ℂ _)).comp z (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn
        (n := ω) (by simp) z hz).mdifferentiableAt (e.open_target.mem_nhds hz)))
  have h := hG.differentiableAt q hq _ hcore hpole
  refine (h.comp (f := fun a : (Param F.crit C.nodes n × V) × ℂ => (a.1, c (e.symm a.2))) (q, z)
    (differentiableAt_fst.prodMk (hτ.comp (f := fun a : (Param F.crit C.nodes n × V) × ℂ => a.2)
      (q, z) differentiableAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((e.continuousAt_symm hz).preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source ℂ _)))]
    with a ha
  simp only [comp_apply]
  rw [c.left_inv ha]

/-- The set read in a collar is open. -/
theorem IsCoverFamily.isOpen_collarSet (hG : F.IsCoverFamily f P r pole G O)
    (s : Cut F.crit C.nodes) : IsOpen (F.collarSet O s) := by
  have hS : IsOpen {a : (Param F.crit C.nodes n × V) × ℂ |
      a.1 ∈ O ∧ ‖a.1.1‖ < 1 / 8 ∧ 1 < ‖a.2‖} :=
    (hG.isOpen.preimage continuous_fst).inter
      ((isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const).inter
        (isOpen_lt continuous_const continuous_snd.norm))
  have hc : ContinuousOn (fun a : (Param F.crit C.nodes n × V) × ℂ => ‖fromPiece a.1.1 s a.2‖)
      {a | a.1 ∈ O ∧ ‖a.1.1‖ < 1 / 8 ∧ 1 < ‖a.2‖} := fun a ha =>
    (F.analyticAt_fromPiece_fst s ha.2.1 ha.2.2).continuousAt.norm.continuousWithinAt
  refine Eq.subst ?_ (hc.isOpen_inter_preimage hS (isOpen_Ioo (a := 1) (b := 2)))
  ext a
  simp only [collarSet, mem_inter_iff, mem_preimage, mem_Ioo, mem_ofPred_eq]
  tauto

/-- The readings on a collar are holomorphic in all variables. -/
theorem IsCoverFamily.differentiableOn_collarValue (hG : F.IsCoverFamily f P r pole G O)
    (s : Cut F.crit C.nodes) :
    DifferentiableOn ℂ (fun a : (Param F.crit C.nodes n × V) × ℂ =>
      F.collarValue (F.coreValue G) s a.1 a.2) (F.collarSet O s) := by
  rintro ⟨q, u⟩ ⟨hq, hw, hu, h₁, h₂⟩
  exact ((hG.differentiableAt_coreValue (F.coord_mem (.inl s))
    (F.closedBall_subset _ (mem_closedBall_zero_iff.2 h₂.le)) hq
    ((F.symm_mem_core_iff h₂.le).2 fun _ => h₁) fun p => hG.pole_ne hq p h₂.le).comp
      (f := fun a : (Param F.crit C.nodes n × V) × ℂ => (a.1, fromPiece a.1.1 s a.2)) (q, u)
      (differentiableAt_fst.prodMk
        (F.analyticAt_fromPiece_fst s hw hu).differentiableAt)).differentiableWithinAt

omit [NormedSpace ℂ V] [NormedAddCommGroup V] in
/-- The value on a model at the point of the glued surface that it is. -/
theorem modelValue_eq {q : Param F.crit C.nodes n × V} (hw : ‖q.1‖ < 1 / 8)
    {p : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ pieceDom q.1 p) :
    F.modelValue G q p u = G q hw (F.ofPiece q.1 hw ⟨_, shift_add_mem hu⟩) := by
  rw [modelValue, dif_pos ⟨hw, hu⟩]

/-- A point of a model outside radius `1` is the point of the core to which it is glued. -/
theorem exists_ofCore_eq {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    {p : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ pieceDom w p) (h₁ : 1 < pieceRadius w p u) :
    ∃ h : (F.coord (.inl (fromSide w p u))).symm (fromPiece w p u) ∈ F.core,
      F.ofCore w hw ⟨_, h⟩ = F.ofPiece w hw ⟨_, shift_add_mem hu⟩ := by
  obtain ⟨e₁, e₂, e₃⟩ := to_fromPiece hw hu.1 h₁
  have hn₁ : 1 < ‖fromPiece w p u‖ := h₁.trans_eq e₃.symm
  have hn₂ : ‖fromPiece w p u‖ < 2 := e₃.trans_lt hu.2
  have hx := F.symm_mem_collar (s := fromSide w p u) hn₁ hn₂
  refine ⟨F.collar_subset_core _ hx, (F.ofCore_eq_ofPiece w hw).2 ⟨⟨_, hx⟩, Subtype.ext ?_⟩⟩
  rw [F.gluingMap_eq w hw hx, (F.coord_symm hn₂.le).2, e₁, e₂]

omit [NormedSpace ℂ V] [NormedAddCommGroup V] in
/-- The reading on the core of a point of a model in an annulus is the value on the model. -/
theorem coreValue_eq_modelValue {q : Param F.crit C.nodes n × V} (hw : ‖q.1‖ < 1 / 8)
    {p : Cut F.crit C.nodes} {u : ℂ} (hu : u ∈ pieceDom q.1 p) (h₁ : 1 < pieceRadius q.1 p u) :
    F.coreValue G q ((F.coord (.inl (fromSide q.1 p u))).symm (fromPiece q.1 p u)) =
      F.modelValue G q p u := by
  obtain ⟨h, he⟩ := exists_ofCore_eq hw hu h₁
  rw [coreValue, dif_pos ⟨hw, h⟩, modelValue_eq hw hu, he]

/-- A member is holomorphic at the points of the models. -/
theorem IsCoverFamily.mdifferentiableAt_ofPiece (hG : F.IsCoverFamily f P r pole G O)
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) (hw : ‖q.1‖ < 1 / 8) (y : F.pieces q.1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G q hw) (F.ofPiece q.1 hw y) := by
  have := F.t2Space_carrier q.1 hw
  have hpol := hG.mem_polar q hq hw (hG.pole_mem_core hq)
  set pt := fun p => F.ofCore q.1 hw ⟨pole p q.2, hG.pole_mem_core hq p⟩
  have hmem : F.ofPiece q.1 hw y ∈ (range pt)ᶜ := by
    rintro ⟨p, hp⟩
    obtain ⟨⟨s, hs⟩, -⟩ := (F.ofCore_eq_ofPiece q.1 hw).1 hp
    obtain ⟨z, hz, he⟩ := hs
    exact hG.pole_ne hq p (mem_ball_zero_iff.1 hz.1).le he.symm
  exact hpol.1.mdifferentiableAt
    ((finite_range pt).isClosed.isOpen_compl.mem_nhds hmem)

/-- **A member is holomorphic on every model.** -/
theorem IsCoverFamily.differentiableOn_modelValue (hG : F.IsCoverFamily f P r pole G O)
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) (p : Cut F.crit C.nodes) :
    DifferentiableOn ℂ (F.modelValue G q p) (pieceDom q.1 p) := by
  intro u hu
  have hw := hG.norm_lt q hq
  let _ := F.riemannSurface_carrier q.1 hw
  refine DifferentiableAt.differentiableWithinAt ?_
  set y : F.pieces q.1 := ⟨_, shift_add_mem hu⟩
  have hv : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : F.pieces q.1 → ℂ) y :=
    Manifold.isLocalDiffeomorph_subtype_val (F.pieces q.1) y
  set gp : ℂ → ℂ := fun x => F.modelValue G q p (x - F.shift p)
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G q hw ∘ F.ofPiece q.1 hw) y :=
    (hG.mdifferentiableAt_ofPiece hq hw y).comp y
      (((F.isLocalDiffeomorph_ofCore_ofPiece q.1 hw).2 y).contMDiffAt.mdifferentiableAt (by simp))
  have hev : gp ∘ Subtype.val =ᶠ[𝓝 y] G q hw ∘ F.ofPiece q.1 hw := by
    have hsub : ContinuousAt (fun z : F.pieces q.1 => (z : ℂ) - F.shift p) y := by fun_prop
    filter_upwards [hsub.preimage_mem_nhds ((isOpen_pieceDom q.1 p).mem_nhds
      (show (y : ℂ) - F.shift p ∈ pieceDom q.1 p by simpa [y] using hu))] with z hz
    show F.modelValue G q p _ = G q hw _
    rw [modelValue_eq hw hz]
    exact congrArg (G q hw ∘ F.ofPiece q.1 hw) (Subtype.ext (add_sub_cancel _ _))
  have h := mdifferentiableAt_iff_differentiableAt.1
    (mdifferentiableAt_of_comp (h := gp) hv (hd.congr_of_eventuallyEq hev))
  have h' := h.comp (f := fun x => F.shift p + x) u (by fun_prop)
  simpa [gp, comp_def] using h'

omit [NormedSpace ℂ V] [NormedAddCommGroup V] in
/-- On the circle of radius `3 / 2` the reading on the collar of a cut is the value on its model. -/
theorem collarValue_eventuallyEq {q : Param F.crit C.nodes n × V} (hw : ‖q.1‖ < 1 / 8)
    {p : Cut F.crit C.nodes} (hp : ∀ k b, p = .inr (k, b) → b = false ∨ (q.1.2.1 k).2 = 0)
    {u : ℂ} (hu : ‖u‖ = 3 / 2) :
    F.collarValue (F.coreValue G) p q =ᶠ[𝓝 u] F.modelValue G q p := by
  have hroom : u ∈ pieceRoom q.1 p := by
    rcases p with j | ⟨k, b⟩
    · trivial
    · rcases hp k b rfl with h | h
      · exact Or.inr ⟨fun h0 => by rw [h0, norm_zero] at hu; norm_num at hu, h⟩
      · exact Or.inl h
  have hrad : 1 < pieceRadius q.1 p u ∧ pieceRadius q.1 p u < 2 := by
    have h := F.norm_fromPiece_bounds hw p hu
    rcases p with j | ⟨k, b⟩
    · have hlt : ‖q.1.1 j‖ < ‖u‖ ^ 2 := by
        rw [hu]
        linarith [Param.norm_crit_lt hw j]
      simpa [pieceRadius, ← critRoot_sq hlt, norm_pow, fromPiece] using h
    · exact h
  have hdom : u ∈ pieceDom q.1 p := ⟨hroom, hrad.2⟩
  have hcont : ContinuousAt (pieceRadius q.1 p) u :=
    (continuousAt_pieceRadius (w := fun _ : ℂ => q.1) (b := 0) analyticAt_const
      (Eventually.of_forall fun _ _ => Iff.rfl) p hroom).comp
      (f := fun v : ℂ => ((0 : ℂ), v)) (x := u) (by fun_prop)
  filter_upwards [(isOpen_pieceDom q.1 p).mem_nhds hdom,
    hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hrad.1),
    continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds
      (show (1 : ℝ) < ‖u‖ by rw [hu]; norm_num))] with v hv hv1 hv2
  have hv2 : 1 < ‖v‖ := hv2
  have hside : fromSide q.1 p v = p := by
    rcases p with j | ⟨k, b⟩
    · rfl
    · simp only [fromSide]
      split_ifs with ht
      · rfl
      · obtain rfl : b = false := (hp k b rfl).resolve_right ht
        have : ¬‖v‖ ^ 2 < ‖(q.1.2.1 k).2‖ := by
          nlinarith [(Param.norm_node_lt hw k).2]
        simp [this]
  have := coreValue_eq_modelValue (G := G) hw hv hv1
  rwa [hside] at this

end StableMappingClass.Moduli.CoverDiscs
