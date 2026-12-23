/-
Two readings of the same curves are joined by a family of readings of webs.
-/
import Canon.Lemmas.Skein.SLnCounit.Openness
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Readings of the same curves

Two readings of webs of one net which run along the same curves in increasing times, with framings
that differ by positive factors and multiples of the velocities, are joined by a continuous family
of readings of webs.  Readings move along a renumbering of nets.

## Main definitions

* `Skein.SLnCounit.Net.Renumbering`, `Skein.SLnCounit.Net.Renumbering.pull`: renumberings.
* `Skein.SLnCounit.Reading.SameCurves`: the relation of two readings of the same curves.

## Main results

* `Skein.SLnCounit.Net.Renumbering.isWeb_pull`: renumbering keeps readings of webs.
* `Skein.SLnCounit.Reading.SameCurves.exists_family`: the family between two readings.
-/

open Set Filter Topology RibbonGraphB

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N N' : Net n}

/-! ### Renumberings -/

/-- A renumbering of a net: bijections of the loops, the edges and the vertices which respect the
incidences and keep the end points in their order. -/
structure Net.Renumbering (N N' : Net n) where
  /-- The bijection of loops. -/
  loops : Fin N.loops ≃ Fin N'.loops
  /-- The bijection of edges. -/
  edges : Fin N.edges ≃ Fin N'.edges
  /-- The bijection of vertices. -/
  vertices : Fin N.vertices ≃ Fin N'.vertices
  /-- There are as many end points. -/
  ends_eq : N.ends = N'.ends
  /-- The incidences agree. -/
  attach_eq : ∀ x, N'.attach (edges x.1, x.2) = (N.attach x).map (Fin.cast ends_eq) vertices

namespace Net.Renumbering

variable (r : N.Renumbering N')

/-- An end is at an end point when its image is at the same end point. -/
theorem attach_inl_iff (x : Fin N.edges × Bool) (i : Fin N.ends) :
    N'.attach (r.edges x.1, x.2) = .inl (Fin.cast r.ends_eq i) ↔ N.attach x = .inl i := by
  rw [r.attach_eq]
  cases N.attach x <;> simp

/-- An end is at a vertex when its image is at the image of the vertex. -/
theorem attach_inr_iff (x : Fin N.edges × Bool) (v : Fin N.vertices) :
    N'.attach (r.edges x.1, x.2) = .inr (r.vertices v) ↔ N.attach x = .inr v := by
  rw [r.attach_eq]
  cases N.attach x <;> simp

/-- The end at an end point goes to the end at the same end point. -/
theorem freeEnd_eq (i : Fin N.ends) :
    N'.freeEnd (Fin.cast r.ends_eq i) = (r.edges (N.freeEnd i).1, (N.freeEnd i).2) :=
  (N'.attach_eq_inl _ _).1 ((r.attach_inl_iff _ i).2 ((N.attach_eq_inl _ _).2 rfl))

/-- A reading of the second net as one of the first. -/
def pull (γ : Reading N') : Reading N where
  loop i := γ.loop (r.loops i)
  loopVel i := γ.loopVel (r.loops i)
  loopFraming i := γ.loopFraming (r.loops i)
  edge j := γ.edge (r.edges j)
  edgeVel j := γ.edgeVel (r.edges j)
  edgeFraming j := γ.edgeFraming (r.edges j)

/-- **Renumbering keeps readings of webs.** -/
theorem isWeb_pull {γ : Reading N'} (h : γ.IsWeb) : (r.pull γ).IsWeb := by
  refine
    { loop_mem := fun i => h.loop_mem _
      edge_mem := fun j => h.edge_mem _
      loop_independent := fun i => h.loop_independent _
      edge_independent := fun j => h.edge_independent _
      loop_injective := fun i i' s hs s' hs' e =>
        (h.loop_injective _ _ s hs s' hs' e).imp (fun q => r.loops.injective q) id
      loop_edge := fun i j => h.loop_edge _ _
      edge_injective := fun j j' s hs s' hs' e => ?_
      generic := fun x y v hx hy hxy => h.generic (r.edges x.1, x.2) (r.edges y.1, y.2)
        (r.vertices v) ((r.attach_inr_iff x v).2 hx) ((r.attach_inr_iff y v).2 hy)
        fun e => hxy (Prod.ext (r.edges.injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2)
      end_order := fun i j hij => ?_
      loop_periodic := fun i => h.loop_periodic _
      loopVel_periodic := fun i => h.loopVel_periodic _
      loopFraming_periodic := fun i => h.loopFraming_periodic _
      joined := fun x y v hx hy => h.joined (r.edges x.1, x.2) (r.edges y.1, y.2)
        (r.vertices v) ((r.attach_inr_iff x v).2 hx) ((r.attach_inr_iff y v).2 hy)
      end_level := fun i => ?_
      end_framing := fun i => ?_
      loop_below := fun i => h.loop_below _
      edge_below := fun j s hs hne => h.edge_below _ s hs fun a i ha hi => ?_
      loop_continuous := fun i => h.loop_continuous _
      loopFraming_continuous := fun i => h.loopFraming_continuous _
      loop_hasDeriv := fun i => h.loop_hasDeriv _
      edge_continuous := fun j => h.edge_continuous _
      edgeFraming_continuous := fun j => h.edgeFraming_continuous _
      edge_hasDeriv := fun j => h.edge_hasDeriv _ }
  · rcases h.edge_injective _ _ s hs s' hs' e with ⟨h1, h2⟩ | ⟨a, b, v, h1, h2, h3, h4⟩
    · exact Or.inl ⟨r.edges.injective h1, h2⟩
    · refine Or.inr ⟨a, b, r.vertices.symm v, h1, h2, (r.attach_inr_iff (j, a) _).1 ?_,
        (r.attach_inr_iff (j', b) _).1 ?_⟩
      · rwa [Equiv.apply_symm_apply]
      · rwa [Equiv.apply_symm_apply]
  · have := h.end_order (show Fin.cast r.ends_eq i < Fin.cast r.ends_eq j from hij)
    simpa [Reading.pos, pull, r.freeEnd_eq] using this
  · simpa [Reading.pos, pull, r.freeEnd_eq] using h.end_level (Fin.cast r.ends_eq i)
  · simpa [Reading.frame, pull, r.freeEnd_eq] using h.end_framing (Fin.cast r.ends_eq i)
  · obtain ⟨i₀, rfl⟩ : ∃ i₀, i = Fin.cast r.ends_eq i₀ :=
      ⟨Fin.cast r.ends_eq.symm i, by simp⟩
    exact hne a i₀ ha ((r.attach_inl_iff (j, a) i₀).1 hi)

end Net.Renumbering

/-! ### Changes of time -/

/-- A nonzero factor keeps the independence of a pair. -/
theorem linearIndependent_smul_pair {X : Type*} [AddCommGroup X] [Module ℝ X] {v f : X}
    (h : LinearIndependent ℝ ![v, f]) {a : ℝ} (ha : a ≠ 0) :
    LinearIndependent ℝ ![a • v, f] := by
  refine LinearIndependent.pair_iff.2 fun x z hxz => ?_
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (x * a) z (by rwa [mul_smul])
  exact ⟨(mul_eq_zero.1 h1).resolve_right ha, h2⟩

/-- An increasing change of the time of a loop, with its derivative. -/
structure IsLoopTime (θ θ' : ℝ → ℝ) : Prop where
  /-- The change commutes with the period. -/
  add_one : ∀ t, θ (t + 1) = θ t + 1
  /-- The derivative. -/
  hasDeriv : ∀ t, HasDerivAt θ (θ' t) t
  /-- The derivative is continuous. -/
  continuous_deriv : Continuous θ'
  /-- The derivative is positive. -/
  deriv_pos : ∀ t, 0 < θ' t

/-- An increasing change of the time of an edge, with its derivative. -/
structure IsEdgeTime (θ θ' : ℝ → ℝ) : Prop where
  /-- The tail stays. -/
  map_zero : θ 0 = 0
  /-- The head stays. -/
  map_one : θ 1 = 1
  /-- The derivative. -/
  hasDeriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt θ (θ' t) (Icc 0 1) t
  /-- The derivative is continuous. -/
  continuous_deriv : ContinuousOn θ' (Icc 0 1)
  /-- The derivative is positive. -/
  deriv_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < θ' t

namespace IsLoopTime

variable {θ θ' : ℝ → ℝ} (h : IsLoopTime θ θ')
include h

/-- A change of time is continuous. -/
theorem continuous : Continuous θ :=
  continuous_iff_continuousAt.2 fun t => (h.hasDeriv t).continuousAt

/-- A change of time increases. -/
theorem strictMono : StrictMono θ :=
  strictMono_of_hasDerivAt_pos h.hasDeriv fun t => h.deriv_pos t

/-- The derivative has the period. -/
theorem deriv_add_one (t : ℝ) : θ' (t + 1) = θ' t := by
  have h1 : HasDerivAt (fun r => θ (r + 1)) (θ' (t + 1)) t := by
    simpa [Function.comp_def] using
      (h.hasDeriv (t + 1)).comp t ((hasDerivAt_id t).add_const (1 : ℝ))
  have h2 : HasDerivAt (fun r => θ (r + 1)) (θ' t) t := by
    simpa only [h.add_one] using (h.hasDeriv t).add_const 1
  exact h1.unique h2

/-- Times that differ by an integer come from times that do. -/
theorem add_int (t : ℝ) (k : ℤ) : θ (t + k) = θ t + k := by
  have hp : Function.Periodic (fun r => θ r - r) 1 := fun r => by
    show θ (r + 1) - (r + 1) = θ r - r
    rw [h.add_one]; ring
  have := hp.int_mul k t
  simp only [mul_one] at this
  linarith

/-- Convex combinations with the identity are changes of time. -/
theorem lineMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IsLoopTime (fun t => (1 - a) * θ t + a * t) fun t => (1 - a) * θ' t + a where
  add_one t := by rw [h.add_one]; ring
  hasDeriv t := (((h.hasDeriv t).const_mul (1 - a)).add
    ((hasDerivAt_id t).const_mul a)).congr_deriv (by simp)
  continuous_deriv := (continuous_const.mul h.continuous_deriv).add continuous_const
  deriv_pos t := by
    rcases eq_or_lt_of_le ha.1 with rfl | ha'
    · simpa using h.deriv_pos t
    · have := mul_nonneg (sub_nonneg.2 ha.2) (h.deriv_pos t).le
      linarith

end IsLoopTime

namespace IsEdgeTime

variable {θ θ' : ℝ → ℝ} (h : IsEdgeTime θ θ')
include h

/-- A change of time is continuous. -/
theorem continuousOn : ContinuousOn θ (Icc 0 1) := fun t ht => (h.hasDeriv t ht).continuousWithinAt

/-- A change of time increases. -/
theorem strictMonoOn : StrictMonoOn θ (Icc 0 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) h.continuousOn
    (fun t ht => (h.hasDeriv t (interior_subset ht)).mono interior_subset)
    fun t ht => h.deriv_pos t (interior_subset ht)

/-- A change of time keeps the interval. -/
theorem mapsTo : MapsTo θ (Icc 0 1) (Icc 0 1) := fun _ ht =>
  ⟨h.map_zero ▸ h.strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1,
    h.map_one ▸ h.strictMonoOn.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2⟩

/-- The ends stay. -/
theorem map_endTime (b : Bool) : θ (endTime b) = endTime b := by
  cases b <;> simp [endTime, h.map_zero, h.map_one]

/-- Only an end goes to an end. -/
theorem eq_endTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b : Bool} (he : θ t = endTime b) :
    t = endTime b :=
  h.strictMonoOn.injOn ht (endTime_mem_unit b) (he.trans (h.map_endTime b).symm)

/-- Convex combinations with the identity are changes of time. -/
theorem lineMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IsEdgeTime (fun t => (1 - a) * θ t + a * t) fun t => (1 - a) * θ' t + a where
  map_zero := by simp [h.map_zero]
  map_one := by simp [h.map_one]
  hasDeriv t ht := (((h.hasDeriv t ht).const_mul (1 - a)).add
    ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_mul a)).congr_deriv (by simp)
  continuous_deriv := (continuousOn_const.mul h.continuous_deriv).add continuousOn_const
  deriv_pos t ht := by
    rcases eq_or_lt_of_le ha.1 with rfl | ha'
    · simpa using h.deriv_pos t ht
    · have := mul_nonneg (sub_nonneg.2 ha.2) (h.deriv_pos t ht).le
      linarith

end IsEdgeTime

namespace Reading

/-- Two readings agree on what matters for being a reading of a web. -/
structure Agrees (γ γ' : Reading N) : Prop where
  /-- The loops agree. -/
  loop : ∀ i, γ.loop i = γ'.loop i
  /-- The velocities of the loops agree. -/
  loopVel : ∀ i, γ.loopVel i = γ'.loopVel i
  /-- The framings of the loops agree. -/
  loopFraming : ∀ i, γ.loopFraming i = γ'.loopFraming i
  /-- The edges agree on the interval. -/
  edge : ∀ j, EqOn (γ.edge j) (γ'.edge j) (Icc 0 1)
  /-- The velocities of the edges agree. -/
  edgeVel : ∀ j, EqOn (γ.edgeVel j) (γ'.edgeVel j) (Icc 0 1)
  /-- The framings of the edges agree. -/
  edgeFraming : ∀ j, EqOn (γ.edgeFraming j) (γ'.edgeFraming j) (Icc 0 1)

/-- A reading that agrees with a reading of a web is one. -/
theorem IsWeb.congr {γ γ' : Reading N} (h : γ.IsWeb) (e : γ'.Agrees γ) : γ'.IsWeb := by
  have hp : ∀ x, γ'.pos x = γ.pos x := fun x => e.edge x.1 (endTime_mem_unit _)
  have hv : ∀ x, γ'.vel x = γ.vel x := fun x => e.edgeVel x.1 (endTime_mem_unit _)
  have hf : ∀ x, γ'.frame x = γ.frame x := fun x => e.edgeFraming x.1 (endTime_mem_unit _)
  exact
    { loop_mem := fun i => e.loop i ▸ h.loop_mem i
      edge_mem := fun j s hs => e.edge j hs ▸ h.edge_mem j s hs
      loop_independent := fun i s hs => by
        rw [e.loopVel, e.loopFraming]; exact h.loop_independent i s hs
      edge_independent := fun j s hs => by
        rw [e.edgeVel j hs, e.edgeFraming j hs]; exact h.edge_independent j s hs
      loop_injective := fun i i' => by rw [e.loop, e.loop]; exact h.loop_injective i i'
      loop_edge := fun i j s hs s' hs' => by
        rw [e.loop, e.edge j hs']; exact h.loop_edge i j s hs s' hs'
      edge_injective := fun j j' s hs s' hs' => by
        rw [e.edge j hs, e.edge j' hs']; exact h.edge_injective j j' s hs s' hs'
      generic := fun x y v => by simp only [hv, hf]; exact h.generic x y v
      end_order := fun i j hij => by
        show (γ'.pos (N.freeEnd i)).1 < (γ'.pos (N.freeEnd j)).1
        rw [hp, hp]; exact h.end_order hij
      loop_periodic := fun i => e.loop i ▸ h.loop_periodic i
      loopVel_periodic := fun i => e.loopVel i ▸ h.loopVel_periodic i
      loopFraming_periodic := fun i => e.loopFraming i ▸ h.loopFraming_periodic i
      joined := fun x y v => by simp only [hp, hf]; exact h.joined x y v
      end_level := fun i => by rw [hp]; exact h.end_level i
      end_framing := fun i => by rw [hf]; exact h.end_framing i
      loop_below := fun i => e.loop i ▸ h.loop_below i
      edge_below := fun j s hs hne => e.edge j hs ▸ h.edge_below j s hs hne
      loop_continuous := fun i => e.loopVel i ▸ h.loop_continuous i
      loopFraming_continuous := fun i => e.loopFraming i ▸ h.loopFraming_continuous i
      loop_hasDeriv := fun i => by rw [e.loop, e.loopVel]; exact h.loop_hasDeriv i
      edge_continuous := fun j => (h.edge_continuous j).congr (e.edgeVel j)
      edgeFraming_continuous := fun j => (h.edgeFraming_continuous j).congr (e.edgeFraming j)
      edge_hasDeriv := fun j s hs => by
        rw [e.edgeVel j hs]; exact (h.edge_hasDeriv j s hs).congr (e.edge j) (e.edge j hs) }

/-- A family that agrees with a continuous family of readings is continuous. -/
theorem IsContinuousFamily.congr {U : Type*} [TopologicalSpace U] {K : Set U}
    {G Γ : U → Reading N} (hG : Reading.IsContinuousFamily G K)
    (h : ∀ u ∈ K, (Γ u).Agrees (G u)) : Reading.IsContinuousFamily Γ K where
  loop i := (hG.loop i).congr fun p hp => congrFun ((h p.1 hp.1).loop i) p.2
  loopVel i := (hG.loopVel i).congr fun p hp => congrFun ((h p.1 hp.1).loopVel i) p.2
  loopFraming i := (hG.loopFraming i).congr fun p hp => congrFun ((h p.1 hp.1).loopFraming i) p.2
  edge j := (hG.edge j).congr fun p hp => (h p.1 hp.1).edge j hp.2
  edgeVel j := (hG.edgeVel j).congr fun p hp => (h p.1 hp.1).edgeVel j hp.2
  edgeFraming j := (hG.edgeFraming j).congr fun p hp => (h p.1 hp.1).edgeFraming j hp.2

variable (δ : Reading N) (θ θ' : Fin N.loops → ℝ → ℝ) (η η' : Fin N.edges → ℝ → ℝ)

/-- A reading in other times. -/
def retime : Reading N where
  loop i t := δ.loop i (θ i t)
  loopVel i t := θ' i t • δ.loopVel i (θ i t)
  loopFraming i t := δ.loopFraming i (θ i t)
  edge j t := δ.edge j (η j t)
  edgeVel j t := η' j t • δ.edgeVel j (η j t)
  edgeFraming j t := δ.edgeFraming j (η j t)

variable {δ θ θ' η η'}

/-- **Changes of time keep readings of webs.** -/
theorem IsWeb.retime (h : δ.IsWeb) (hθ : ∀ i, IsLoopTime (θ i) (θ' i))
    (hη : ∀ j, IsEdgeTime (η j) (η' j)) : (δ.retime θ θ' η η').IsWeb := by
  have hfr : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hmod : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Function.Periodic f 1 → ∀ t, f t = f (Int.fract t) :=
    fun {f} hf t => by
      rw [Int.fract, ← mul_one (⌊t⌋ : ℝ), hf.sub_int_mul_eq]
  have hl : ∀ i t, δ.loop i t = δ.loop i (Int.fract t) := fun i => hmod (h.loop_periodic i)
  have hlv : ∀ i t, δ.loopVel i t = δ.loopVel i (Int.fract t) := fun i =>
    hmod (h.loopVel_periodic i)
  have hlf : ∀ i t, δ.loopFraming i t = δ.loopFraming i (Int.fract t) := fun i =>
    hmod (h.loopFraming_periodic i)
  have hper : ∀ {f : ℝ → ℝ × ℝ × ℝ} (i : Fin N.loops), Function.Periodic f 1 →
      ∀ t, f (θ i (t + 1)) = f (θ i t) := fun {f} i hf t => by rw [(hθ i).add_one, hf]
  have hpos : ∀ x, (δ.retime θ θ' η η').pos x = δ.pos x := fun x => by
    simp [Reading.pos, Reading.retime, (hη x.1).map_endTime]
  have hfr' : ∀ x, (δ.retime θ θ' η η').frame x = δ.frame x := fun x => by
    simp [Reading.frame, Reading.retime, (hη x.1).map_endTime]
  have hvel : ∀ x, (δ.retime θ θ' η η').vel x = η' x.1 (endTime x.2) • δ.vel x := fun x => by
    simp [Reading.vel, Reading.retime, (hη x.1).map_endTime]
  refine
    { loop_mem := fun i s _ => (hl i _).symm ▸ h.loop_mem i _ (hfr (θ i s))
      edge_mem := fun j s hs => h.edge_mem j _ ((hη j).mapsTo hs)
      loop_independent := fun i s _ => ?_
      edge_independent := fun j s hs => ?_
      loop_injective := fun i i' s hs s' hs' he => ?_
      loop_edge := fun i j s _ s' hs' he =>
        h.loop_edge i j _ (hfr (θ i s)) _ ((hη j).mapsTo hs') ((hl i _).symm.trans he)
      edge_injective := fun j j' s hs s' hs' he => ?_
      generic := fun x y v hx hy hxy a r ha he => ?_
      end_order := fun i j hij => ?_
      loop_periodic := fun i s => hper i (h.loop_periodic i) s
      loopVel_periodic := fun i s => by
        show θ' i (s + 1) • δ.loopVel i (θ i (s + 1)) = θ' i s • δ.loopVel i (θ i s)
        rw [(hθ i).deriv_add_one, hper i (h.loopVel_periodic i)]
      loopFraming_periodic := fun i s => hper i (h.loopFraming_periodic i) s
      joined := fun x y v hx hy => by rw [hpos, hpos, hfr', hfr']; exact h.joined x y v hx hy
      end_level := fun i => by rw [hpos]; exact h.end_level i
      end_framing := fun i => by rw [hfr']; exact h.end_framing i
      loop_below := fun i s _ => (hl i _).symm ▸ h.loop_below i _ (hfr (θ i s))
      edge_below := fun j s hs hne => h.edge_below j _ ((hη j).mapsTo hs) fun a i ha =>
        hne a i ((hη j).eq_endTime hs ha)
      loop_continuous := fun i =>
        (hθ i).continuous_deriv.smul ((h.loop_continuous i).comp (hθ i).continuous)
      loopFraming_continuous := fun i => (h.loopFraming_continuous i).comp (hθ i).continuous
      loop_hasDeriv := fun i s => (h.loop_hasDeriv i _).scomp s ((hθ i).hasDeriv s)
      edge_continuous := fun j => (hη j).continuous_deriv.smul
        ((h.edge_continuous j).comp (hη j).continuousOn (hη j).mapsTo)
      edgeFraming_continuous := fun j =>
        (h.edgeFraming_continuous j).comp (hη j).continuousOn (hη j).mapsTo
      edge_hasDeriv := fun j s hs => (h.edge_hasDeriv j _ ((hη j).mapsTo hs)).scomp s
        ((hη j).hasDeriv s hs) (hη j).mapsTo }
  · show LinearIndependent ℝ ![θ' i s • δ.loopVel i (θ i s), δ.loopFraming i (θ i s)]
    rw [hlv, hlf]
    exact linearIndependent_smul_pair (h.loop_independent i _ (hfr _))
      ((hθ i).deriv_pos s).ne'
  · show LinearIndependent ℝ ![η' j s • δ.edgeVel j (η j s), δ.edgeFraming j (η j s)]
    exact linearIndependent_smul_pair (h.edge_independent j _ ((hη j).mapsTo hs))
      ((hη j).deriv_pos s hs).ne'
  · change δ.loop i (θ i s) = δ.loop i' (θ i' s') at he
    rw [hl i, hl i'] at he
    obtain ⟨rfl, hk⟩ := h.loop_injective i i' _ (hfr _) _ (hfr _) he
    refine ⟨rfl, ?_⟩
    have h1 : Int.fract (θ i s) = Int.fract (θ i s') := by
      rcases hk with hk | hk
      · exact hk
      · have := abs_lt.2 ⟨show -(1 : ℝ) < Int.fract (θ i s) - Int.fract (θ i s') by
          linarith [Int.fract_nonneg (θ i s), Int.fract_lt_one (θ i s')],
          show Int.fract (θ i s) - Int.fract (θ i s') < 1 by
            linarith [Int.fract_nonneg (θ i s'), Int.fract_lt_one (θ i s)]⟩
        linarith
    obtain ⟨k, hk'⟩ := Int.fract_eq_fract.1 h1
    have h2 : s = s' + k := (hθ i).strictMono.injective (by rw [(hθ i).add_int]; linarith)
    have h3 : (k : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
    have h4 : (-1 : ℝ) ≤ k := by linarith [hs.1, hs'.2]
    have h3' : k ≤ 1 := by exact_mod_cast h3
    have h4' : -1 ≤ k := by exact_mod_cast h4
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · right; rw [h2]; simp
    · left; rw [h2]; simp
    · right; rw [h2]; simp
  · rcases h.edge_injective j j' _ ((hη j).mapsTo hs) _ ((hη j').mapsTo hs') he with
      ⟨rfl, h2⟩ | ⟨a, b, v, h1, h2, h3, h4⟩
    · exact Or.inl ⟨rfl, (hη j).strictMonoOn.injOn hs hs' h2⟩
    · exact Or.inr ⟨a, b, v, (hη j).eq_endTime hs h1, (hη j').eq_endTime hs' h2, h3, h4⟩
  · rw [hvel, hvel, hfr'] at he
    have hy' := (hη y.1).deriv_pos _ (endTime_mem_unit y.2)
    refine h.generic x y v hx hy hxy (a * η' x.1 (endTime x.2) / η' y.1 (endTime y.2))
      (r / η' y.1 (endTime y.2))
      (div_pos (mul_pos ha ((hη x.1).deriv_pos _ (endTime_mem_unit _))) hy') ?_
    rw [← inv_smul_smul₀ hy'.ne' (δ.vel y), he, smul_add, smul_smul, smul_smul, smul_smul,
      div_eq_inv_mul, div_eq_inv_mul, mul_assoc]
  · show ((δ.retime θ θ' η η').pos (N.freeEnd i)).1 < ((δ.retime θ θ' η η').pos (N.freeEnd j)).1
    rw [hpos, hpos]
    exact h.end_order hij

/-! ### Two readings of the same curves -/

/-- The reading `δ` runs along the curves of `γ` in the times `θ` and `η`, and its framings differ
from those of `γ` by positive factors and multiples of the velocities. -/
structure SameCurves (γ δ : Reading N) (θ θ' : Fin N.loops → ℝ → ℝ)
    (η η' : Fin N.edges → ℝ → ℝ) : Prop where
  /-- The changes of time of the loops. -/
  loopTime : ∀ i, IsLoopTime (θ i) (θ' i)
  /-- The changes of time of the edges. -/
  edgeTime : ∀ j, IsEdgeTime (η j) (η' j)
  /-- The loops are the same curves. -/
  loop : ∀ i t, δ.loop i (θ i t) = γ.loop i t
  /-- The edges are the same curves. -/
  edge : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, δ.edge j (η j t) = γ.edge j t
  /-- The framings of the loops are equivalent. -/
  loopFraming : ∀ i t, ∃ b a : ℝ, 0 < b ∧
    δ.loopFraming i (θ i t) = b • γ.loopFraming i t + a • γ.loopVel i t
  /-- The framings of the edges are equivalent. -/
  edgeFraming : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ b a : ℝ, 0 < b ∧
    δ.edgeFraming j (η j t) = b • γ.edgeFraming j t + a • γ.edgeVel j t

/-- A reading with other framings. -/
def reframe (γ : Reading N) (L : Fin N.loops → ℝ → ℝ × ℝ × ℝ)
    (E : Fin N.edges → ℝ → ℝ × ℝ × ℝ) : Reading N :=
  { γ with loopFraming := L, edgeFraming := E }

/-- Independence survives convex combinations with an equivalent framing. -/
theorem linearIndependent_mix {X : Type*} [AddCommGroup X] [Module ℝ X] {v f f' : X}
    (h : LinearIndependent ℝ ![v, f]) {b a β : ℝ} (hb : 0 < b) (hf : f' = b • f + a • v)
    (hβ : β ∈ Icc (0 : ℝ) 1) : LinearIndependent ℝ ![v, (1 - β) • f + β • f'] := by
  have hp : 0 < 1 - β + β * b := by
    rcases eq_or_lt_of_le hβ.1 with rfl | hβ'
    · simp
    · nlinarith [mul_pos hβ' hb, hβ.2]
  refine LinearIndependent.pair_iff.2 fun x z hxz => ?_
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (x + z * β * a) (z * (1 - β + β * b)) (by
    rw [← hxz, hf]; module)
  have hz : z = 0 := (mul_eq_zero.1 h2).resolve_right hp.ne'
  exact ⟨by simpa [hz] using h1, hz⟩

/-- General position survives convex combinations with an equivalent framing. -/
theorem ne_combination_mix {X : Type*} [AddCommGroup X] [Module ℝ X] {v w f f' : X} {b c : ℝ}
    (hb : 0 < b) (hf : f' = b • f + c • v) (h : ∀ a r : ℝ, 0 < a → w ≠ a • v + r • f)
    (h' : ∀ a r : ℝ, 0 < a → w ≠ a • v + r • f') {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) {a : ℝ}
    (ha : 0 < a) (r : ℝ) : w ≠ a • v + r • ((1 - β) • f + β • f') := by
  intro he
  by_cases h1 : 0 < a + r * β * c
  · refine h _ (r * (1 - β + β * b)) h1 ?_
    rw [he, hf]
    module
  · have h2 : r * β * c < 0 := by linarith [not_lt.1 h1]
    have hβ' : 0 < β := lt_of_le_of_ne hβ.1 fun e => by simp [← e] at h2
    have h3 : r * c < 0 := by nlinarith
    have hq : 0 ≤ -(r * c) * (1 - β) / b :=
      div_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 hβ.2)) hb.le
    refine h' (a + -(r * c) * (1 - β) / b) (r * ((1 - β) / b + β)) (by linarith) ?_
    rw [he, hf]
    match_scalars <;> field_simp
    ring

namespace SameCurves

variable {γ : Reading N} (S : SameCurves γ δ θ θ' η η')
include S

/-- The velocities of the loops. -/
theorem loopVel_eq (hγ : γ.IsWeb) (hδ : δ.IsWeb) (i : Fin N.loops) (t : ℝ) :
    θ' i t • δ.loopVel i (θ i t) = γ.loopVel i t := by
  refine ((hδ.loop_hasDeriv i _).scomp t ((S.loopTime i).hasDeriv t)).unique ?_
  exact (hγ.loop_hasDeriv i t).congr_of_eventuallyEq (Eventually.of_forall fun r => S.loop i r)

/-- The velocities of the edges. -/
theorem edgeVel_eq (hγ : γ.IsWeb) (hδ : δ.IsWeb) (j : Fin N.edges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : η' j t • δ.edgeVel j (η j t) = γ.edgeVel j t := by
  refine ((uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
    ((hδ.edge_hasDeriv j _ ((S.edgeTime j).mapsTo ht)).scomp t ((S.edgeTime j).hasDeriv t ht)
      (S.edgeTime j).mapsTo) ?_)
  exact (hγ.edge_hasDeriv j t ht).congr (S.edge j) (S.edge j t ht)

/-- The first reading with framings moved towards those of the second is a reading of a web. -/
theorem isWeb_reframe (hγ : γ.IsWeb) (hδ : δ.IsWeb) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    (γ.reframe (fun i t => (1 - β) • γ.loopFraming i t + β • δ.loopFraming i (θ i t))
      fun j t => (1 - β) • γ.edgeFraming j t + β • δ.edgeFraming j (η j t)).IsWeb := by
  have hδf : ∀ x : Fin N.edges × Bool, δ.edgeFraming x.1 (η x.1 (endTime x.2)) = δ.frame x :=
    fun x => by rw [(S.edgeTime x.1).map_endTime]; rfl
  have hframe : ∀ x : Fin N.edges × Bool,
      (γ.reframe (fun i t => (1 - β) • γ.loopFraming i t + β • δ.loopFraming i (θ i t))
        fun j t => (1 - β) • γ.edgeFraming j t + β • δ.edgeFraming j (η j t)).frame x =
        (1 - β) • γ.frame x + β • δ.frame x := fun x => by rw [← hδf]; rfl
  refine
    { loop_mem := hγ.loop_mem
      edge_mem := hγ.edge_mem
      loop_independent := fun i s hs => ?_
      edge_independent := fun j s hs => ?_
      loop_injective := hγ.loop_injective
      loop_edge := hγ.loop_edge
      edge_injective := hγ.edge_injective
      generic := fun x y v hx hy hxy a r ha => ?_
      end_order := hγ.end_order
      loop_periodic := hγ.loop_periodic
      loopVel_periodic := hγ.loopVel_periodic
      loopFraming_periodic := fun i s => ?_
      joined := fun x y v hx hy => ⟨(hγ.joined x y v hx hy).1, by
        rw [hframe, hframe, (hγ.joined x y v hx hy).2, (hδ.joined x y v hx hy).2]⟩
      end_level := hγ.end_level
      end_framing := fun i => ?_
      loop_below := hγ.loop_below
      edge_below := hγ.edge_below
      loop_continuous := hγ.loop_continuous
      loopFraming_continuous := fun i => (((hγ.loopFraming_continuous i).const_smul (1 - β)).add
        (((hδ.loopFraming_continuous i).comp (S.loopTime i).continuous).const_smul β)).congr
          fun t => rfl
      loop_hasDeriv := hγ.loop_hasDeriv
      edge_continuous := hγ.edge_continuous
      edgeFraming_continuous := fun j => (((hγ.edgeFraming_continuous j).const_smul (1 - β)).add
        (((hδ.edgeFraming_continuous j).comp (S.edgeTime j).continuousOn
          (S.edgeTime j).mapsTo).const_smul β)).congr fun t _ => rfl
      edge_hasDeriv := hγ.edge_hasDeriv }
  · obtain ⟨b, a, hb, e⟩ := S.loopFraming i s
    exact linearIndependent_mix (hγ.loop_independent i s hs) hb e hβ
  · obtain ⟨b, a, hb, e⟩ := S.edgeFraming j s hs
    exact linearIndependent_mix (hγ.edge_independent j s hs) hb e hβ
  · obtain ⟨b, c, hb, e⟩ := S.edgeFraming x.1 _ (endTime_mem_unit x.2)
    rw [hδf] at e
    have hv : ∀ z : Fin N.edges × Bool,
        η' z.1 (endTime z.2) • δ.vel z = γ.vel z := fun z => by
      have := S.edgeVel_eq hγ hδ z.1 (endTime_mem_unit z.2)
      rwa [(S.edgeTime z.1).map_endTime] at this
    rw [hframe]
    refine ne_combination_mix hb e (hγ.generic x y v hx hy hxy) (fun a r ha he => ?_) hβ ha r
    have hy' := (S.edgeTime y.1).deriv_pos _ (endTime_mem_unit y.2)
    refine hδ.generic x y v hx hy hxy (a * η' x.1 (endTime x.2) / η' y.1 (endTime y.2))
      (r / η' y.1 (endTime y.2))
      (div_pos (mul_pos ha ((S.edgeTime x.1).deriv_pos _ (endTime_mem_unit _))) hy') ?_
    rw [← inv_smul_smul₀ hy'.ne' (δ.vel y), hv, he,
      show γ.edgeVel x.1 (endTime x.2) = γ.vel x from rfl, ← hv x, smul_add, smul_smul, smul_smul,
      smul_smul, div_eq_inv_mul, div_eq_inv_mul, mul_assoc]
  · show (1 - β) • γ.loopFraming i (s + 1) + β • δ.loopFraming i (θ i (s + 1)) = _
    rw [hγ.loopFraming_periodic, (S.loopTime i).add_one, hδ.loopFraming_periodic]
    rfl
  · obtain ⟨r, hr, hf⟩ := hγ.end_framing i
    obtain ⟨r', hr', hf'⟩ := hδ.end_framing i
    refine ⟨(1 - β) * r + β * r', ?_, ?_⟩
    · rcases eq_or_lt_of_le hβ.1 with rfl | hβ'
      · simpa using hr
      · nlinarith [mul_pos hβ' hr', mul_nonneg (sub_nonneg.2 hβ.2) hr.le]
    · rw [hframe, hf, hf']
      simp

/-- **Two readings of the same curves are joined by a continuous family of readings of webs.** -/
theorem exists_family (hγ : γ.IsWeb) (hδ : δ.IsWeb) :
    ∃ Γ : ℝ → Reading N, Reading.IsContinuousFamily Γ (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (Γ u).IsWeb) ∧ Γ 0 = γ ∧ Γ 1 = δ := by
  classical
  -- first the framings move, then the times
  set α : ℝ → ℝ := fun u => max 0 (2 * u - 1) with hα
  set β : ℝ → ℝ := fun u => min 1 (2 * u) with hβ
  set ψ : Fin N.loops → ℝ → ℝ → ℝ := fun i u t => (1 - α u) * θ i t + α u * t with hψ
  set χ : Fin N.edges → ℝ → ℝ → ℝ := fun j u t => (1 - α u) * η j t + α u * t with hχ
  have hαI : ∀ u ∈ Icc (0 : ℝ) 1, α u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hu.2])⟩
  have hβI : ∀ u ∈ Icc (0 : ℝ) 1, β u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨le_min zero_le_one (by linarith [hu.1]), min_le_left _ _⟩
  have hαc : Continuous α := by fun_prop
  have hβc : Continuous β := by fun_prop
  let G : ℝ → Reading N := fun u =>
    { loop := fun i t => δ.loop i (ψ i u t)
      loopVel := fun i t => ((1 - α u) * θ' i t + α u) • δ.loopVel i (ψ i u t)
      loopFraming := fun i t =>
        (1 - β u) • γ.loopFraming i t + β u • δ.loopFraming i (ψ i u t)
      edge := fun j t => δ.edge j (χ j u t)
      edgeVel := fun j t => ((1 - α u) * η' j t + α u) • δ.edgeVel j (χ j u t)
      edgeFraming := fun j t =>
        (1 - β u) • γ.edgeFraming j t + β u • δ.edgeFraming j (χ j u t) }
  have hχm : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, χ j p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
    fun j p hp => ((S.edgeTime j).lineMap (hαI p.1 hp.1)).mapsTo hp.2
  -- the family is continuous
  have hG : Reading.IsContinuousFamily G (Icc 0 1) := by
    have hψc : ∀ i, Continuous fun p : ℝ × ℝ => ψ i p.1 p.2 := fun i => by
      have := (S.loopTime i).continuous; fun_prop
    have hαp : Continuous fun p : ℝ × ℝ => α p.1 := hαc.comp continuous_fst
    have hβp : Continuous fun p : ℝ × ℝ => β p.1 := hβc.comp continuous_fst
    have hχc : ∀ j, ContinuousOn (fun p : ℝ × ℝ => χ j p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := fun j =>
      ((continuousOn_const.sub hαp.continuousOn).mul ((S.edgeTime j).continuousOn.comp
        continuousOn_snd fun p hp => hp.2)).add (hαp.continuousOn.mul continuousOn_snd)
    exact
      { loop := fun i => (((continuous_iff_continuousAt.2 fun t =>
            (hδ.loop_hasDeriv i t).continuousAt)).comp (hψc i)).continuousOn
        loopVel := fun i => ((((continuous_const.sub hαp).mul
            ((S.loopTime i).continuous_deriv.comp continuous_snd)).add hαp).smul
              ((hδ.loop_continuous i).comp (hψc i))).continuousOn
        loopFraming := fun i => (((continuous_const.sub hβp).smul
            ((hγ.loopFraming_continuous i).comp continuous_snd)).add
              (hβp.smul ((hδ.loopFraming_continuous i).comp (hψc i)))).continuousOn
        edge := fun j => (hδ.edge_continuousOn j).comp (hχc j) (hχm j)
        edgeVel := fun j => (((continuousOn_const.sub hαp.continuousOn).mul
            ((S.edgeTime j).continuous_deriv.comp continuousOn_snd fun p hp => hp.2)).add
              hαp.continuousOn).smul ((hδ.edge_continuous j).comp (hχc j) (hχm j))
        edgeFraming := fun j => ((continuousOn_const.sub hβp.continuousOn).smul
            ((hγ.edgeFraming_continuous j).comp continuousOn_snd fun p hp => hp.2)).add
              (hβp.continuousOn.smul ((hδ.edgeFraming_continuous j).comp (hχc j) (hχm j))) }
  -- before the middle the curves are those of the first reading
  have hfst : ∀ u, α u = 0 → (G u).Agrees
      (γ.reframe (fun i t => (1 - β u) • γ.loopFraming i t + β u • δ.loopFraming i (θ i t))
        fun j t => (1 - β u) • γ.edgeFraming j t + β u • δ.edgeFraming j (η j t)) := fun u hu =>
    { loop := fun i => funext fun t => by simp [G, reframe, hψ, hu, S.loop]
      loopVel := fun i => funext fun t => by
        simp [G, reframe, hψ, hu, S.loopVel_eq hγ hδ]
      loopFraming := fun i => funext fun t => by simp [G, reframe, hψ, hu]
      edge := fun j t ht => by simp [G, reframe, hχ, hu, S.edge j t ht]
      edgeVel := fun j t ht => by simp [G, reframe, hχ, hu, S.edgeVel_eq hγ hδ j ht]
      edgeFraming := fun j t ht => by simp [G, reframe, hχ, hu] }
  have hweb : ∀ u ∈ Icc (0 : ℝ) 1, (G u).IsWeb := by
    intro u hu
    rcases le_total u (1 / 2) with h | h
    · exact (S.isWeb_reframe hγ hδ (hβI u hu)).congr
        (hfst u (max_eq_left (by linarith)))
    · have hb : β u = 1 := min_eq_left (by linarith)
      refine (hδ.retime (fun i => (S.loopTime i).lineMap (hαI u hu))
        (fun j => (S.edgeTime j).lineMap (hαI u hu))).congr
          { loop := fun i => rfl
            loopVel := fun i => rfl
            loopFraming := fun i => funext fun t => by simp [G, Reading.retime, hψ, hb]
            edge := fun j t _ => rfl
            edgeVel := fun j t _ => rfl
            edgeFraming := fun j t _ => by simp [G, Reading.retime, hχ, hb] }
  have hα0 : α 0 = 0 := by simp [hα]
  have hβ0 : β 0 = 0 := by simp [hβ]
  have hα1 : α 1 = 1 := by norm_num [hα]
  have hβ1 : β 1 = 1 := by norm_num [hβ]
  have hA0 : γ.Agrees (G 0) :=
    { loop := fun i => funext fun t => by simp [G, hψ, hα0, S.loop]
      loopVel := fun i => funext fun t => by simp [G, hψ, hα0, S.loopVel_eq hγ hδ]
      loopFraming := fun i => funext fun t => by simp [G, hβ0]
      edge := fun j t ht => by simp [G, hχ, hα0, S.edge j t ht]
      edgeVel := fun j t ht => by simp [G, hχ, hα0, S.edgeVel_eq hγ hδ j ht]
      edgeFraming := fun j t _ => by simp [G, hβ0] }
  have hA1 : δ.Agrees (G 1) :=
    { loop := fun i => funext fun t => by simp [G, hψ, hα1]
      loopVel := fun i => funext fun t => by simp [G, hψ, hα1]
      loopFraming := fun i => funext fun t => by simp [G, hψ, hα1, hβ1]
      edge := fun j t _ => by simp [G, hχ, hα1]
      edgeVel := fun j t _ => by simp [G, hχ, hα1]
      edgeFraming := fun j t _ => by simp [G, hχ, hα1, hβ1] }
  refine ⟨fun u => if u = 0 then γ else if u = 1 then δ else G u, hG.congr fun u _ => ?_,
    fun u hu => ?_, if_pos rfl, by simp⟩
  · split_ifs with h0 h1
    · exact h0 ▸ hA0
    · exact h1 ▸ hA1
    · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl⟩
  · dsimp only
    split_ifs
    exacts [hγ, hδ, hweb u hu]

end SameCurves

end Reading

end Skein.SLnCounit

end
