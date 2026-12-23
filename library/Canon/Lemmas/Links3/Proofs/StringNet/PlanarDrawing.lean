import Canon.Lemmas.Links3.Proofs.StringNet.RayOrder
import Canon.Lemmas.Links3.StringNet.DiscGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarColour

/-!
# Planar graphs in a disc: two versions that agree

The proofs on string nets use drawings of graphs in the disc with continuous edges, the cyclic words
of the half-edges at the vertices and the word of the half-edges that leave the circle. A drawing is
an embedded graph when the properties `Canon.StringNet.PlanarWords.Drawing.IsDisc` hold. Officially
a graph in the disc has piecewise linear edges, and the cyclic orders are determined by the graph.

## Main results

* `Published3.Links.PlanarDrawing.isDisc_iff`: a drawing with piecewise linear edges is an embedded
  graph exactly when its vertices and edges form an official graph, its words list the half-edges in
  the official orders, and its angles are those of the ends on the circle.
* `Published3.Links.PlanarDrawing.exists_isDisc`: every official graph with its orders is such a
  drawing.
-/

open Set Filter Topology Metric
open Canon Canon.StringNet.PlanarWords
open scoped Real Manifold unitInterval

namespace Published3.Links.PlanarDrawing

variable {κ ι : Type*} {D : Drawing κ ι}

/-- The half-edges of a drawing are the oriented edges of an official graph with the same edges. -/
theorem orientedPath_eq_germ {edge : κ → C(I, ℂ)} (he : ∀ e (t : I), edge e t = D.edge e t)
    (a : κ × Bool) (t : I) : orientedPath edge a t = D.germ a t := by
  obtain ⟨e, _ | _⟩ := a
  · exact (he e (σ t))
  · exact he e t

/-- Real numbers increasing within one turn are angles in positive cyclic order. -/
theorem triplewise_coe_angle {l : List ℝ} (h : l.Pairwise (· < ·))
    (h' : ∀ a ∈ l, ∀ b ∈ l, a < b + 2 * π) :
    (l.map fun a : ℝ => (a : Real.Angle)).Triplewise sbtw := by
  rw [List.triplewise_iff_getElem]
  intro i j k hij hjk hk
  rw [List.length_map] at hk
  simp only [List.getElem_map]
  exact sbtw_coe_angle (List.pairwise_iff_getElem.1 h i j _ (hjk.trans hk) hij)
    (List.pairwise_iff_getElem.1 h j k _ hk hjk) (h' _ (List.getElem_mem _) _ (List.getElem_mem _))

/-- Different half-edges from the circle leave it at different points. -/
theorem eq_of_exp_angle_eq (h : D.IsDisc) {a b : κ × Bool} (ha : a ∈ D.rim) (hb : b ∈ D.rim)
    (e : Complex.exp (D.angle a * Complex.I) = Complex.exp (D.angle b * Complex.I)) : a = b := by
  by_contra hab
  have : Std.Symm fun a b : κ × Bool => D.angle a ≠ D.angle b := ⟨fun _ _ h => h.symm⟩
  have h1 : D.angle a ≠ D.angle b :=
    List.Pairwise.forall (h.rim_sorted.imp fun h => h.ne') ha hb hab
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hk' : D.angle a = D.angle b + k * (2 * π) := by simpa using congrArg Complex.im hk
  have h2 : (k : ℝ) < 1 := by
    by_contra h2
    nlinarith [Real.pi_pos, not_lt.1 h2, h.rim_turn a ha b hb]
  have h3 : (-1 : ℝ) < k := by
    by_contra h3
    nlinarith [Real.pi_pos, not_lt.1 h3, h.rim_turn b hb a ha]
  have h4 : k < 1 := by exact_mod_cast h2
  have h5 : -1 < k := by exact_mod_cast h3
  obtain rfl : k = 0 := by omega
  exact h1 (by simpa using hk')

/-- A half-edge ends at a vertex or at its point on the circle. -/
theorem germ_one (h : D.IsDisc) (a : κ × Bool) : (∃ v, D.germ a 1 = D.vertex v) ∨
    TangleEnd.flip a ∈ D.rim ∧
      D.germ a 1 = Complex.exp (D.angle (TangleEnd.flip a) * Complex.I) := by
  have e : D.germ (TangleEnd.flip a) 0 = D.germ a 1 := by rw [Drawing.germ_flip, sub_zero]
  rw [← e]
  exact (Drawing.germ_start h _).imp (fun ⟨v, _, hv⟩ => ⟨v, hv⟩) id

/-- The edges of a drawing as continuous paths. -/
def edgePath (h : D.IsDisc) (e : κ) : C(I, ℂ) :=
  ⟨(Icc (0 : ℝ) 1).domRestrict (D.edge e),
    continuousOn_iff_continuous_domRestrict.1 (h.continuousOn e)⟩

/-- An edge of a drawing meets itself at most at its two ends. -/
theorem isSimplePath_edgePath (h : D.IsDisc) (e : κ) : IsSimplePath (edgePath h e) := by
  intro s t hst he
  by_contra hor
  refine (Drawing.isArc_germ h (e, true)).ne s t s.2.1 hst t.2.2 ?_ he
  exact (not_and_or.1 hor).imp unitInterval.pos_iff_ne_zero.2 unitInterval.lt_one_iff_ne_one.2

/-- An edge of a drawing ends at a vertex, or at a point of the circle where no other edge ends. -/
theorem edgePath_end (h : D.IsDisc) (a : κ × Bool) :
    (∃ v, orientedPath (edgePath h) a 1 = D.vertex v) ∨ ‖orientedPath (edgePath h) a 1‖ = 1 ∧
      ∀ b, orientedPath (edgePath h) b 1 = orientedPath (edgePath h) a 1 → b = a := by
  have hg : ∀ a : κ × Bool, orientedPath (edgePath h) a 1 = D.germ a 1 := fun a =>
    orientedPath_eq_germ (fun _ _ => rfl) a 1
  simp only [hg]
  refine (germ_one h a).imp id fun ⟨ha, e⟩ => ⟨?_, fun b hb => ?_⟩
  · rw [e, Complex.norm_exp_ofReal_mul_I]
  · rcases germ_one h b with ⟨v, hv⟩ | ⟨hb', e'⟩
    · have h1 := h.vertex_mem v
      rw [← hv, hb, e, Complex.norm_exp_ofReal_mul_I] at h1
      exact absurd h1 (lt_irrefl _)
    · have h1 := eq_of_exp_angle_eq h hb' ha (by rw [← e', hb, e])
      rw [← TangleEnd.flip_flip b, h1, TangleEnd.flip_flip]

variable [Finite κ] [Finite ι]

/-- The official graph of a drawing with piecewise linear edges. -/
def discGraph (h : D.IsDisc)
    (hD : ∀ e, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc (0 : ℝ) 1).domRestrict (D.edge e))) :
    DiscGraph ι κ where
  vertex := D.vertex
  edge := edgePath h
  vertex_injective := h.vertex_injective
  norm_vertex_lt_one := h.vertex_mem
  isPLMap_edge := hD
  isSimplePath_edge := isSimplePath_edgePath h
  norm_edge_lt_one e _ h0 h1 := (h.edge_mem e _ ⟨unitInterval.pos_iff_ne_zero.2 h0,
    unitInterval.lt_one_iff_ne_one.2 h1⟩).1
  edge_ne_vertex e _ h0 h1 v hv := (h.edge_mem e _ ⟨unitInterval.pos_iff_ne_zero.2 h0,
    unitInterval.lt_one_iff_ne_one.2 h1⟩).2 ⟨v, hv.symm⟩
  edge_ne_edge e _ h0 h1 _ he s hs := Drawing.interior_not_other h (e, true) he
    ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩ s.2 hs.symm
  edge_end := edgePath_end h

/-- The words of a drawing at its vertices are the official orders. -/
theorem isEdgeOrder_discGraph (h : D.IsDisc)
    (hD : ∀ e, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc (0 : ℝ) 1).domRestrict (D.edge e))) (v : ι) :
    (discGraph h hD).IsEdgeOrder v (D.word v) := by
  have hg : ∀ (a : κ × Bool) (t : I), orientedPath (discGraph h hD).edge a t = D.germ a t :=
    orientedPath_eq_germ fun _ _ => rfl
  refine ⟨h.nodup_word v, fun a => ?_, ?_⟩
  · rw [hg]
    refine ⟨h.germ_word v a, fun e => ?_⟩
    rcases Drawing.germ_start h a with ⟨w, hw, e'⟩ | ⟨-, e'⟩
    · exact h.vertex_injective (e'.symm.trans e) ▸ hw
    · have h1 := h.vertex_mem v
      rw [show D.vertex v = _ from e.symm.trans e', Complex.norm_exp_ofReal_mul_I] at h1
      exact absurd h1 (lt_irrefl _)
  obtain ⟨x, f, δ, hδ, hx, hc, hi, ho, h0, -, hlegs⟩ := h.star v
  choose δ' hδ' u hu0 hu using (discGraph h hD).exists_segment
  have hu' : ∀ a ∈ D.word v, ∀ t : I, (t : ℝ) ≤ δ' a → D.germ a t = D.vertex v + t * u a :=
    fun a ha t ht => by
      have h1 := hu a t ht
      rw [hg, hg, Complex.real_smul] at h1
      rw [h1, ← h.germ_word v a ha]
      rfl
  -- the directions of the edges are in the order of the rays
  obtain ⟨α, hα, hα', hαu⟩ := RayOrder.exists_lift_of_rays (u := fun i => u ((D.word v).get i))
    hx hδ hc hi (ho 0 (mem_ball_self hδ)) (fun i => hu0 _) fun i => by
      obtain ⟨ε, hε, φ, hφ0, hφm, hφc, hφ, he⟩ := hlegs i
      have h1 : ∀ᶠ s in 𝓝[Icc 0 ε] 0, φ s < δ' ((D.word v).get i) :=
        (hφc 0 (left_mem_Icc.2 hε.le)).eventually_lt_const (by rw [hφ0]; exact hδ' _)
      obtain ⟨ε', h2, hε'⟩ := ((h1.filter_mono ((nhdsWithin_Ioc_eq_nhdsGT hε).symm.le.trans
        (nhdsWithin_mono _ Ioc_subset_Icc_self))).and (Ioc_mem_nhdsGT hε)).exists
      have h3 : Icc 0 ε' ⊆ Icc 0 ε := Icc_subset_Icc_right hε'.2
      refine ⟨ε', hε'.1, φ, hφ0, hφm.mono h3, hφc.mono h3, fun s hs => ?_⟩
      rw [← he s (h3 hs), h0]
      exact hu' _ (List.get_mem _ _) ⟨φ s, hφ (h3 hs)⟩
        ((hφm.monotoneOn (h3 hs) ⟨hε'.1.le, hε'.2⟩ hs.2).trans h2.le)
  have h1 : ∀ᶠ t : I in 𝓝[>] 0, ∀ a, (t : ℝ) ≤ δ' a :=
    eventually_all.2 fun a => mem_nhdsWithin_of_mem_nhds
      ((continuous_subtype_val.tendsto (0 : I)).eventually_le_const (hδ' a))
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  have harg : ∀ i : Fin (D.word v).length,
      ((orientedPath (discGraph h hD).edge ((D.word v).get i) t - D.vertex v).arg : Real.Angle) =
        α i := fun i => by
    rw [hg, hu' _ (List.get_mem _ _) t (ht _), add_sub_cancel_left,
      Complex.arg_real_mul _ (show (0 : ℝ) < t from ht0), hαu]
  rw [List.triplewise_iff_getElem]
  intro i j k hij hjk hk
  rw [List.length_map] at hk
  simp only [List.getElem_map]
  have h2 := sbtw_coe_angle (hα (Fin.mk_lt_mk (hx := hij.trans (hjk.trans hk)) (hy := hjk.trans hk)
    |>.2 hij)) (hα (Fin.mk_lt_mk (hy := hk) |>.2 hjk)) (hα' _ _)
  rwa [← harg, ← harg, ← harg] at h2

/-- The word of a drawing on the circle, reversed, is the official order of the legs. -/
theorem isLegOrder_discGraph (h : D.IsDisc)
    (hD : ∀ e, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc (0 : ℝ) 1).domRestrict (D.edge e))) :
    (discGraph h hD).IsLegOrder (D.rim.map TangleEnd.flip).reverse := by
  have hg : ∀ a : κ × Bool, orientedPath (discGraph h hD).edge a 1 = D.germ a 1 := fun a =>
    orientedPath_eq_germ (fun _ _ => rfl) a 1
  have hmem : ∀ a : κ × Bool,
      a ∈ (D.rim.map TangleEnd.flip).reverse ↔ TangleEnd.flip a ∈ D.rim := fun a => by
    rw [List.mem_reverse, List.mem_map]
    exact ⟨fun ⟨b, hb, e⟩ => by rwa [← e, TangleEnd.flip_flip],
      fun ha => ⟨_, ha, TangleEnd.flip_flip a⟩⟩
  refine ⟨List.nodup_reverse.2 (List.Nodup.map (fun a b e => ?_)
    (h.rim_sorted.imp fun h e => h.ne (congrArg D.angle e).symm)), fun a => ?_, ?_⟩
  · rw [← TangleEnd.flip_flip a, e, TangleEnd.flip_flip]
  · rw [hmem, hg]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · have e := h.germ_rim _ ha
      rw [Drawing.germ_flip, sub_zero] at e
      rw [e, Complex.norm_exp_ofReal_mul_I]
    · rcases germ_one h a with ⟨v, hv⟩ | ⟨ha', -⟩
      exacts [absurd (hv ▸ ha) (h.vertex_mem v).ne, ha']
  · have h1 : ((D.rim.map TangleEnd.flip).reverse.map fun a =>
        ((orientedPath (discGraph h hD).edge a 1).arg : Real.Angle)) =
          (D.rim.map D.angle).reverse.map fun x : ℝ => (x : Real.Angle) := by
      rw [List.map_reverse, List.map_reverse, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [Function.comp_apply, hg, Drawing.germ_flip, sub_self, h.germ_rim a ha,
        Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod, Function.comp_apply]
    rw [h1]
    refine triplewise_coe_angle (List.pairwise_reverse.2 (List.pairwise_map.2 h.rim_sorted)) ?_
    simp only [List.mem_reverse, List.mem_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact h.rim_turn a ha b hb

section OfGraph

variable {Γ : DiscGraph ι κ}

/-- The first halves of two different oriented edges do not meet away from their ends. -/
theorem eq_of_orientedPath_eq {a b : κ × Bool} {s t : I} (hs : 0 < s) (hs' : (s : ℝ) < 1 / 2)
    (ht : 0 < t) (ht' : (t : ℝ) < 1 / 2) (h : orientedPath Γ.edge a s = orientedPath Γ.edge b t) :
    a = b := by
  by_contra hab
  by_cases he : a.1 = b.1
  · have hb : b.2 = !a.2 := Bool.eq_not.2 fun h => hab (Prod.ext he h.symm)
    have h1 : orientedPath Γ.edge b t = orientedPath Γ.edge a (σ t) := by
      rw [orientedPath, orientedPath, hb, ← he]
      cases a.2 <;> simp
    have h2 : s < σ t := Subtype.mk_lt_mk.2 (by
      change (s : ℝ) < 1 - t
      linarith)
    exact hs.ne' (Γ.orientedPath_simple a h2 (h.trans h1)).1
  · have ht1 : t ≠ 1 := fun h => by norm_num [h] at ht'
    refine Γ.edge_ne_edge b.1 (if b.2 then t else σ t) ?_ ?_ a.1 he _ h.symm
    · split_ifs
      exacts [ht.ne', by simpa [unitInterval.symm_eq_zero] using ht1]
    · split_ifs
      exacts [ht1, by simpa [unitInterval.symm_eq_one] using ht.ne']

/-- Two edges that leave a vertex in the same direction are the same. -/
theorem eq_of_arg_eq {a b : κ × Bool} {v : ℂ} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') {u u' : ℂ}
    (hu : u ≠ 0) (hu' : u' ≠ 0)
    (ha : ∀ t : I, (t : ℝ) ≤ δ → orientedPath Γ.edge a t = v + (t : ℝ) • u)
    (hb : ∀ t : I, (t : ℝ) ≤ δ' → orientedPath Γ.edge b t = v + (t : ℝ) • u')
    (h : u.arg = u'.arg) : a = b := by
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, 0 < c ∧ c • u = u' := by
    have e := (Complex.arg_eq_arg_iff hu hu').1 h
    exact ⟨‖u'‖ / ‖u‖, div_pos (norm_pos_iff.2 hu') (norm_pos_iff.2 hu), by
      rw [Complex.real_smul, Complex.ofReal_div]; exact e⟩
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r ≤ δ' ∧ r < 1 / 2) ∧ c * r ≤ δ ∧ c * r < 1 / 2 := by
    have h2 : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((h3.eventually_le_const hδ').and (h3.eventually_lt_const one_half_pos)).and
      ((h2.eventually_le_const hδ).and (h2.eventually_lt_const one_half_pos))
  obtain ⟨r, ⟨⟨h2, h3⟩, h4, h5⟩, hr⟩ := (h1.and self_mem_nhdsWithin).exists
  have hr : 0 < r := hr
  refine eq_of_orientedPath_eq (Γ := Γ) (s := ⟨c * r, (mul_pos hc hr).le, by linarith⟩)
    (t := ⟨r, hr.le, by linarith⟩) (mul_pos hc hr) h5 hr h3 ?_
  rw [ha _ h4, hb _ h2, smul_smul]
  exact congrArg (fun r : ℝ => v + r • u) (mul_comm c r)

/-- Near a vertex a graph consists of the straight segments of the edges at the vertex. -/
theorem eventually_exists_segment (v : ι) {δ : κ × Bool → ℝ} (hδ : ∀ a, 0 < δ a)
    {u : κ × Bool → ℂ} (hu : ∀ a, ∀ t : I, (t : ℝ) ≤ δ a →
      orientedPath Γ.edge a t = orientedPath Γ.edge a 0 + (t : ℝ) • u a) :
    ∀ᶠ w in 𝓝 (Γ.vertex v), ((∃ v', Γ.vertex v' = w) ∨ ∃ e t, Γ.edge e t = w) →
      w = Γ.vertex v ∨ ∃ a, orientedPath Γ.edge a 0 = Γ.vertex v ∧
        ∃ t : ℝ, 0 ≤ t ∧ w = Γ.vertex v + t * u a := by
  have h1 : ∀ᶠ w in 𝓝 (Γ.vertex v), ∀ v', Γ.vertex v' = w → w = Γ.vertex v :=
    eventually_all.2 fun v' => by
      by_cases h : Γ.vertex v' = Γ.vertex v
      · exact .of_forall fun w e => e.symm.trans h
      · filter_upwards [isOpen_ne.mem_nhds (Ne.symm h)] with w hw e
        exact absurd e.symm hw
  have h2 : ∀ᶠ w in 𝓝 (Γ.vertex v), ∀ e, ∀ t ∈ (univ : Set I), Γ.edge e t = w →
      ∃ a, orientedPath Γ.edge a 0 = Γ.vertex v ∧ ∃ t : ℝ, 0 ≤ t ∧ w = Γ.vertex v + t * u a :=
    eventually_all.2 fun e => isCompact_univ.eventually_forall_of_forall_eventually fun t₀ _ => by
      by_cases h : Γ.edge e t₀ = Γ.vertex v
      · -- an end of the edge at the vertex
        obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then t₀ else σ t₀) = 0 := by
          by_contra hcon
          push Not at hcon
          exact Γ.edge_ne_vertex e t₀ (by simpa using hcon true)
            (by simpa [unitInterval.symm_eq_zero] using hcon false) v h
        have hinv : ∀ t : I, orientedPath Γ.edge (e, b) (if b then t else σ t) = Γ.edge e t :=
          fun t => by cases b <;> simp [orientedPath]
        have h0 : orientedPath Γ.edge (e, b) 0 = Γ.vertex v := by rw [← hb, hinv, h]
        have hc : Continuous fun z : ℂ × I => ((if b then z.2 else σ z.2 : I) : ℝ) := by
          cases b
          · exact continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_snd)
          · exact continuous_subtype_val.comp continuous_snd
        filter_upwards [(hc.tendsto (Γ.vertex v, t₀)).eventually_le_const
          (show ((if b then t₀ else σ t₀ : I) : ℝ) < δ (e, b) by rw [hb]; exact hδ _)] with z hz e'
        refine ⟨(e, b), h0, _, (if b then z.2 else σ z.2 : I).2.1, ?_⟩
        rw [← e', ← hinv, hu _ _ hz, h0, Complex.real_smul]
      · have hc : Continuous fun z : ℂ × I => Γ.edge e z.2 - z.1 := by fun_prop
        filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.2 h)] with z hz e'
        exact absurd (sub_eq_zero.2 e') hz
  filter_upwards [h1, h2] with w h1 h2
  rintro (⟨v', e⟩ | ⟨e, t, he⟩)
  exacts [.inl (h1 v' e), .inr (h2 e t trivial he)]

/-- Around a vertex the edges of an official graph are straight in an orientation-preserving
chart. -/
theorem exists_chart (v : ι) {l : List (κ × Bool)} (hl : Γ.IsEdgeOrder v l) :
    ∃ x : Fin l.length → ℝ, ∃ h : ℂ → ℂ, ∃ δ : ℝ, 0 < δ ∧ StrictMono x ∧
      Continuous h ∧ Function.Injective h ∧ (∀ z, IsPlaneOrientationPreservingAt h z) ∧
      h 0 = Γ.vertex v ∧
      (∀ z ∈ ball (0 : ℂ) δ, z ≠ 0 → ((∃ v', Γ.vertex v' = h z) ∨ ∃ e t, Γ.edge e t = h z) →
        ∃ i, ∃ s : ℝ, 0 ≤ s ∧ z = s * ⟨x i, -1⟩) ∧
      ∀ i, ∃ c > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ s : ℝ, 0 ≤ s → ∀ t : I, (t : ℝ) = c * s → (t : ℝ) ≤ ε →
        orientedPath Γ.edge (l.get i) t = h (s * ⟨x i, -1⟩) := by
  choose δ hδ u hu0 hu using Γ.exists_segment
  have hstart : ∀ i, orientedPath Γ.edge (l.get i) 0 = Γ.vertex v := fun i =>
    (hl.2.1 _).1 (List.get_mem _ _)
  have hx : StrictMono fun i : Fin l.length => (i : ℝ) := fun i j h => Nat.cast_lt.2 h
  -- the directions of the edges are in counterclockwise order
  obtain ⟨α, hα, hα', hαu⟩ := RayOrder.exists_lift
    (θ := fun i => ((u (l.get i)).arg : Real.Angle)) (fun i j e =>
      List.nodup_iff_injective_get.1 hl.1 (eq_of_arg_eq (v := Γ.vertex v) (hδ _) (hδ _) (hu0 _)
        (hu0 _) (fun t ht => by rw [hu _ _ ht, hstart]) (fun t ht => by rw [hu _ _ ht, hstart])
        (Complex.arg_coe_angle_eq_iff.1 e))) (by
    have h1 : ∀ᶠ t : I in 𝓝[>] 0, ∀ a, (t : ℝ) ≤ δ a :=
      eventually_all.2 fun a => mem_nhdsWithin_of_mem_nhds
        ((continuous_subtype_val.tendsto (0 : I)).eventually_le_const (hδ a))
    have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    obtain ⟨t, ⟨h2, h3⟩, ht⟩ := ((hl.2.2.and h1).and self_mem_nhdsWithin).exists
    have harg : ∀ i, ((orientedPath Γ.edge (l.get i) t - Γ.vertex v).arg : Real.Angle) =
        (u (l.get i)).arg := fun i => by
      rw [hu _ _ (h3 _), hstart, add_sub_cancel_left, Complex.real_smul,
        Complex.arg_real_mul _ (show (0 : ℝ) < t from ht)]
    intro i j k hij hjk
    rw [← harg, ← harg, ← harg]
    simpa using List.triplewise_iff_getElem.1 h2 i j k hij hjk (by simp))
  obtain ⟨h, hc, hi, ho, h0, hs⟩ :=
    RayOrder.exists_chart hx (fun i => hu0 (l.get i)) hα hα' hαu (Γ.vertex v)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hc.tendsto' 0 _ h0).eventually (eventually_exists_segment v hδ hu))
  have hN : ∀ i : Fin l.length, 0 < √(1 + (i : ℝ) ^ 2) / ‖u (l.get i)‖ := fun i =>
    div_pos (Real.sqrt_pos.2 (by positivity)) (norm_pos_iff.2 (hu0 _))
  refine ⟨_, h, r, hr, hx, hc, hi, ho, h0, fun z hz hz0 hmem => ?_, fun i =>
    ⟨_, hN i, δ (l.get i), hδ _, fun s hs' t ht ht' => ?_⟩⟩
  · rcases hball z hz hmem with e | ⟨a, ha, t, ht, e⟩
    · exact absurd (hi (e.trans h0.symm)) hz0
    · obtain ⟨i, rfl⟩ := List.get_of_mem ((hl.2.1 a).2 ha)
      refine ⟨i, t / (√(1 + (i : ℝ) ^ 2) / ‖u (l.get i)‖), div_nonneg ht (hN i).le, hi ?_⟩
      rw [hs i _ (div_nonneg ht (hN i).le), div_mul_cancel₀ _ (hN i).ne', e]
  · rw [hs i s hs', hu _ _ ht', hstart, Complex.real_smul, ht, mul_comm s]

/-- A drawing with the vertices and edges of an official graph, and its orders, is an embedded
graph. -/
theorem isDisc_of_discGraph (hv : Γ.vertex = D.vertex) (he : ∀ e (t : I), Γ.edge e t = D.edge e t)
    (hw : ∀ v, Γ.IsEdgeOrder v (D.word v))
    (hl : Γ.IsLegOrder (D.rim.map TangleEnd.flip).reverse)
    (h0 : ∀ a ∈ D.rim, D.germ a 0 = Complex.exp (D.angle a * Complex.I))
    (h1 : D.rim.Pairwise fun a b => D.angle b < D.angle a)
    (h2 : ∀ a ∈ D.rim, ∀ b ∈ D.rim, D.angle a < D.angle b + 2 * π) : D.IsDisc where
  vertex_injective := hv ▸ Γ.vertex_injective
  vertex_mem := hv ▸ Γ.norm_vertex_lt_one
  continuousOn e := continuousOn_iff_continuous_domRestrict.2 ((Γ.edge e).continuous.congr (he e))
  edge_injOn e t ht t' ht' h := by
    have h3 : Γ.edge e ⟨t, Ioo_subset_Icc_self ht⟩ = Γ.edge e ⟨t', Ioo_subset_Icc_self ht'⟩ :=
      (he e _).trans (h.trans (he e ⟨t', Ioo_subset_Icc_self ht'⟩).symm)
    rcases lt_trichotomy t t' with hlt | e' | hlt
    · exact absurd (congrArg Subtype.val
        (Γ.isSimplePath_edge e _ _ (Subtype.mk_lt_mk.2 hlt) h3).1) ht.1.ne'
    · exact e'
    · exact absurd (congrArg Subtype.val
        (Γ.isSimplePath_edge e _ _ (Subtype.mk_lt_mk.2 hlt) h3.symm).1) ht'.1.ne'
  edge_disjoint e e' hee t ht t' ht' := by
    have h3 := Γ.edge_ne_edge e ⟨t, Ioo_subset_Icc_self ht⟩
      (fun h => ht.1.ne' (congrArg Subtype.val h)) (fun h => ht.2.ne (congrArg Subtype.val h)) e'
      hee.symm ⟨t', Ioo_subset_Icc_self ht'⟩
    rwa [he, he] at h3
  edge_mem e t ht := by
    have h3 : (⟨t, Ioo_subset_Icc_self ht⟩ : I) ≠ 0 := fun h => ht.1.ne' (congrArg Subtype.val h)
    have h4 : (⟨t, Ioo_subset_Icc_self ht⟩ : I) ≠ 1 := fun h => ht.2.ne (congrArg Subtype.val h)
    have h5 := Γ.norm_edge_lt_one e _ h3 h4
    have h6 := Γ.edge_ne_vertex e _ h3 h4
    rw [he] at h5
    exact ⟨h5, fun ⟨v, e'⟩ => h6 v (by rw [he, hv, e'])⟩
  nodup_word v := (hw v).1
  mem a := by
    have h3 : orientedPath Γ.edge (TangleEnd.flip a) 1 = orientedPath Γ.edge a 0 := by
      obtain ⟨e, _ | _⟩ := a <;> simp [orientedPath, TangleEnd.flip]
    rcases Γ.edge_end (TangleEnd.flip a) with ⟨v, e⟩ | ⟨e, -⟩
    · exact .inr ⟨v, ((hw v).2.1 a).2 (h3.symm.trans e)⟩
    · obtain ⟨b, hb, e'⟩ := List.mem_map.1 (List.mem_reverse.1 ((hl.2.1 _).2 e))
      rw [← TangleEnd.flip_flip a, ← e', TangleEnd.flip_flip]
      exact .inl hb
  germ_word v a ha := by
    have h3 := ((hw v).2.1 a).1 ha
    rwa [orientedPath_eq_germ he, hv] at h3
  germ_rim := h0
  rim_sorted := h1
  rim_turn := h2
  star v := by
    obtain ⟨x, h, δ, hδ, hx, hc, hi, ho, h3, h4, h5⟩ := exists_chart v (hw v)
    refine ⟨x, h, δ, hδ, hx, hc.continuousOn, hi.injOn, fun z _ => ho z, h3.trans (congrFun hv v),
      fun z hz hz0 hmem => h4 z hz hz0 ?_, fun i => ?_⟩
    · rcases hmem with ⟨v', e⟩ | hmem
      · exact .inl ⟨v', (congrFun hv v').trans e⟩
      · obtain ⟨e, t, ht, e'⟩ := mem_iUnion.1 hmem
        exact .inr ⟨e, ⟨t, ht⟩, (he e _).trans e'⟩
    · obtain ⟨c, hc, ε, hε, h6⟩ := h5 i
      have h7 : ∀ s ∈ Icc (0 : ℝ) (min ε 1 / c), c * s ∈ Icc 0 (min ε 1) := fun s hs =>
        ⟨mul_nonneg hc.le hs.1, by rw [mul_comm]; exact (le_div_iff₀ hc).1 hs.2⟩
      refine ⟨min ε 1 / c, div_pos (lt_min hε one_pos) hc, fun s => c * s, mul_zero c,
        (strictMono_mul_left_of_pos hc).strictMonoOn _, (continuous_const_mul c).continuousOn,
        fun s hs => ⟨(h7 s hs).1, (h7 s hs).2.trans (min_le_right _ _)⟩, fun s hs => ?_⟩
      rw [← h6 s hs.1 ⟨c * s, (h7 s hs).1, (h7 s hs).2.trans (min_le_right _ _)⟩ rfl
        ((h7 s hs).2.trans (min_le_left _ _)), orientedPath_eq_germ he]

end OfGraph

/-- **Embedded drawings are official graphs.** A drawing with piecewise linear edges is an embedded
graph exactly when its vertices and edges form an official graph, its words list the half-edges in
the official orders, and its angles are those of the ends on the circle, taken within one turn. -/
theorem isDisc_iff
    (hD : ∀ e, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc (0 : ℝ) 1).domRestrict (D.edge e))) :
    D.IsDisc ↔
      (∃ Γ : DiscGraph ι κ, Γ.vertex = D.vertex ∧ (∀ e (t : I), Γ.edge e t = D.edge e t) ∧
        (∀ v, Γ.IsEdgeOrder v (D.word v)) ∧ Γ.IsLegOrder (D.rim.map TangleEnd.flip).reverse) ∧
      (∀ a ∈ D.rim, D.germ a 0 = Complex.exp (D.angle a * Complex.I)) ∧
      (D.rim.Pairwise fun a b => D.angle b < D.angle a) ∧
      ∀ a ∈ D.rim, ∀ b ∈ D.rim, D.angle a < D.angle b + 2 * π :=
  ⟨fun h => ⟨⟨discGraph h hD, rfl, fun _ _ => rfl, isEdgeOrder_discGraph h hD,
    isLegOrder_discGraph h hD⟩, h.germ_rim, h.rim_sorted, h.rim_turn⟩,
    fun ⟨⟨_, hv, he, hw, hl⟩, h0, h1, h2⟩ => isDisc_of_discGraph hv he hw hl h0 h1 h2⟩

/-- **Official graphs are embedded drawings.** Every official graph, with the orders of its edges at
the vertices and of its legs, is an embedded drawing with the same vertices, edges and orders. -/
theorem exists_isDisc (Γ : DiscGraph ι κ) {word : ι → List (κ × Bool)} {legs : List (κ × Bool)}
    (hw : ∀ v, Γ.IsEdgeOrder v (word v)) (hl : Γ.IsLegOrder legs) :
    ∃ D : Drawing κ ι, D.IsDisc ∧ D.vertex = Γ.vertex ∧ (∀ e (t : I), D.edge e t = Γ.edge e t) ∧
      D.word = word ∧ D.rim = (legs.map TangleEnd.flip).reverse := by
  have hn := List.nodup_iff_injective_get.1 hl.1
  have h1 : ∀ i, ‖orientedPath Γ.edge (legs.get i) 1‖ = 1 := fun i =>
    (hl.2.1 _).1 (List.get_mem _ _)
  -- angles of the ends that increase within one turn
  obtain ⟨α, hα, hα', hαl⟩ := RayOrder.exists_lift
    (θ := fun i => ((orientedPath Γ.edge (legs.get i) 1).arg : Real.Angle)) (fun i j e => by
      have h2 := Complex.ext_norm_arg ((h1 i).trans (h1 j).symm) (Complex.arg_coe_angle_eq_iff.1 e)
      rcases Γ.edge_end (legs.get j) with ⟨v, hv⟩ | ⟨-, h3⟩
      exacts [absurd (hv ▸ h1 j) (Γ.norm_vertex_lt_one v).ne, hn (h3 _ h2)])
    fun i j k hij hjk => by
      simpa using List.triplewise_iff_getElem.1 hl.2.2 i j k hij hjk (by simp)
  let D : Drawing κ ι := {
    edge := fun e t => Γ.edge e (projIcc 0 1 zero_le_one t)
    vertex := Γ.vertex
    word := word
    rim := (legs.map TangleEnd.flip).reverse
    angle := fun a => Function.extend legs.get α 0 (TangleEnd.flip a) }
  have he : ∀ e (t : I), Γ.edge e t = D.edge e t := fun e t => by simp [D]
  have hangle : ∀ i, D.angle (TangleEnd.flip (legs.get i)) = α i := fun i => by
    simp only [D, TangleEnd.flip_flip]
    exact hn.extend_apply α 0 i
  have hrim : ∀ a ∈ D.rim, ∃ i, a = TangleEnd.flip (legs.get i) := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
    obtain ⟨i, rfl⟩ := List.get_of_mem hb
    exact ⟨i, rfl⟩
  refine ⟨D, isDisc_of_discGraph (Γ := Γ) rfl he hw ?_ (fun a ha => ?_) ?_ fun a ha b hb => ?_, rfl,
    fun e t => (he e t).symm, rfl, rfl⟩
  · have h2 : (D.rim.map TangleEnd.flip).reverse = legs := by
      simp [D, List.map_reverse, Function.comp_def]
    rwa [h2]
  · obtain ⟨i, rfl⟩ := hrim a ha
    rw [Drawing.germ_flip, sub_zero, ← Icc.coe_one, ← orientedPath_eq_germ he, hangle]
    refine Complex.ext_norm_arg ((h1 i).trans (Complex.norm_exp_ofReal_mul_I _).symm)
      (Complex.arg_coe_angle_eq_iff.1 ?_)
    rw [Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod, hαl]
  · refine List.pairwise_reverse.2 (List.pairwise_map.2 (List.pairwise_iff_get.2 fun i j hij => ?_))
    rw [hangle, hangle]
    exact hα hij
  · obtain ⟨i, rfl⟩ := hrim a ha
    obtain ⟨j, rfl⟩ := hrim b hb
    rw [hangle, hangle]
    exact hα' i j

end Published3.Links.PlanarDrawing
