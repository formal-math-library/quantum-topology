/-
The compact space glued from panels, and functions on it which are affine on each panel.
-/
import Canon.Lemmas.Surface.Panels.Shape
import Canon.Lemmas.Surface.ClosedTypes.Gluing

/-!
# Gluing panels

A gluing of panels identifies a forward ray at every boundary point with one backward ray and
with nothing else, and joins all the boundary points of one point of the space by these pairs
into one cycle.  The space is compact and Hausdorff.  Two functions which are affine on each
panel near a point are then related by one affine map near that point.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Panels`, `Surface.Panels.Space`: the gluing and the space.
* `Surface.Panels.Glues`, `Surface.Panels.succ`: the successor of a boundary point.
* `Surface.Panels.AffineAt`, `Surface.Panels.AffineAt.exists_eventually_eq`.
-/

noncomputable section

open Set Filter Complex
open scoped Topology

namespace Surface

variable {D : Type}

namespace PanelShape

variable (S : PanelShape D)

/-- The forward ray at `u` is the backward ray at `v` in the relation `r`, and meets nothing
else. -/
def RaysGlued (r : S.Point → S.Point → Prop) (u v : S.Spot) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ p q : S.Point, p.1 = S.ray u (S.dir u) t ∧
    q.1 = S.ray v (S.backDir v) t ∧ r p q ∧
    ∀ p', r p p' → p' = p ∨ p' = S.turn p ∨ p' = q ∨ p' = S.turn q

theorem dir_ne_backDir (u : S.Spot) : S.dir u ≠ S.backDir u := by
  intro h
  have h' : (I : ℂ) ^ S.quarters u = 1 := by
    apply mul_left_cancel₀ (S.dir_ne_zero u)
    rw [mul_one]
    exact h.symm
  rcases (show S.quarters u = 1 ∨ S.quarters u = 2 by
    have := S.quarters_pos u; have := S.quarters_le u; omega) with h1 | h1 <;> rw [h1] at h'
  · simpa using congrArg im h'
  · norm_num at h'

/-- Two rays which often meet are one ray. -/
theorem ray_inj {u u' : S.Spot} {a b : ℂ}
    (h : ∃ᶠ t in 𝓝[>] (0 : ℝ), S.ray u a t = S.ray u' b t) : u = u' ∧ a = b := by
  obtain ⟨t₁, ht₁⟩ := h.exists
  have he : S.edge u = S.edge u' := by
    refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝[>] (0 : ℝ))
      (f := fun t : ℝ => S.edge u + t * a) (g := fun t : ℝ => S.edge u' + t * b) ?_ ?_
      (h.mono fun t ht => congrArg Prod.snd ht) <;>
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine ⟨S.spot_ext (congrArg Prod.fst ht₁ :) he, ?_⟩
  obtain ⟨t, ht, htpos⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  have h' := congrArg Prod.snd ht
  simp only [ray, he, add_right_inj] at h'
  exact mul_left_cancel₀ (by simpa using (mem_Ioi.1 htpos).ne') h'

/-- A ray does not often meet a turned one. -/
-- check
theorem turnFun_ray_ne (u u' : S.Spot) (a b : ℂ) :
    ¬ ∃ᶠ t in 𝓝[>] (0 : ℝ), S.turnFun (S.ray u a t) = S.ray u' b t := by
  intro h
  obtain ⟨t, ht⟩ := h.exists
  have hd : S.τ (S.dart u) = S.dart u' := congrArg Prod.fst ht
  have he : S.corner (S.dart u) - S.edge u = S.edge u' := by
    refine tendsto_nhds_unique_of_frequently_eq (l := 𝓝[>] (0 : ℝ))
      (f := fun t : ℝ => S.corner (S.dart u) - (S.edge u + t * a))
      (g := fun t : ℝ => S.edge u' + t * b) ?_ ?_
      (h.mono fun t ht => congrArg Prod.snd ht) <;>
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  exact S.turnFun_edge_ne u u' (Prod.ext hd he)

theorem coord_ray (u : S.Spot) (a : ℂ) (t : ℝ) :
    S.coord u (S.edge u + t * a) = t * (a / S.dir u) := by
  simp [coord, mul_div_assoc]

/-- The rays at a spot run along the boundary. -/
theorem eventually_inPanel_ray (u : S.Spot) {a : ℂ} (ha : a = S.dir u ∨ a = S.backDir u) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), S.InPanel (S.ray u a t) ∧ ¬ S.IsInner (S.ray u a t) := by
  have h : Tendsto (fun t : ℝ => S.edge u + t * a) (𝓝[>] 0) (𝓝 (S.edge u)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  filter_upwards [h.eventually (S.eventually_inPanel_iff u), self_mem_nhdsWithin]
    with t ⟨h1, h2⟩ ht
  have ht : (0 : ℝ) < t := ht
  have hd := S.dir_ne_zero u
  simp only [ray, h1, h2, InSector, S.coord_ray]
  rcases ha with rfl | rfl
  · simp [div_self hd, ht.le]
  · rw [backDir, mul_div_cancel_left₀ _ hd]
    rcases (show S.quarters u = 1 ∨ S.quarters u = 2 by
      have := S.quarters_pos u; have := S.quarters_le u; omega) with hq | hq <;>
      simp [hq, ht.le]

/-- A forward ray is glued to one backward ray. -/
theorem RaysGlued.right_unique {r : S.Point → S.Point → Prop} {u v v' : S.Spot}
    (h : S.RaysGlued r u v) (h' : S.RaysGlued r u v') : v = v' := by
  have hcases : ∀ᶠ t in 𝓝[>] (0 : ℝ), S.ray v' (S.backDir v') t = S.ray u (S.dir u) t ∨
      S.turnFun (S.ray u (S.dir u) t) = S.ray v' (S.backDir v') t ∨
      S.ray v' (S.backDir v') t = S.ray v (S.backDir v) t ∨
      S.turnFun (S.ray v (S.backDir v) t) = S.ray v' (S.backDir v') t := by
    filter_upwards [h, h'] with t ⟨p, q, hp, hq, _, hall⟩ ⟨p', q', hp', hq', hr', _⟩
    obtain rfl : p' = p := Subtype.ext (hp'.trans hp.symm)
    rcases hall q' hr' with e | e | e | e <;> have e' := congrArg Subtype.val e <;>
      simp only [PanelShape.turn, hq', hp, hq] at e'
    · exact Or.inl e'
    · exact Or.inr (Or.inl e'.symm)
    · exact Or.inr (Or.inr (Or.inl e'))
    · exact Or.inr (Or.inr (Or.inr e'.symm))
  have h4 := hcases.frequently
  simp only [frequently_or_distrib] at h4
  rcases h4 with e | e | e | e
  · obtain ⟨rfl, e⟩ := S.ray_inj e
    exact absurd e.symm (S.dir_ne_backDir v')
  · exact absurd e (S.turnFun_ray_ne _ _ _ _)
  · exact (S.ray_inj e).1.symm
  · exact absurd e (S.turnFun_ray_ne _ _ _ _)

/-- A backward ray is glued to one forward ray. -/
theorem RaysGlued.left_unique {r : Setoid S.Point} {u u' v : S.Spot}
    (h : S.RaysGlued r u v) (h' : S.RaysGlued r u' v) : u = u' := by
  have hcases : ∀ᶠ t in 𝓝[>] (0 : ℝ), S.ray u' (S.dir u') t = S.ray u (S.dir u) t ∨
      S.turnFun (S.ray u (S.dir u) t) = S.ray u' (S.dir u') t ∨
      S.ray u' (S.dir u') t = S.ray v (S.backDir v) t ∨
      S.turnFun (S.ray v (S.backDir v) t) = S.ray u' (S.dir u') t := by
    filter_upwards [h, h'] with t ⟨p, q, hp, hq, hr, hall⟩ ⟨p', q', hp', hq', hr', _⟩
    obtain rfl : q' = q := Subtype.ext (hq'.trans hq.symm)
    rcases hall p' (r.trans hr (r.symm hr')) with e | e | e | e <;>
      have e' := congrArg Subtype.val e <;>
      simp only [PanelShape.turn, hp', hp, hq] at e'
    · exact Or.inl e'
    · exact Or.inr (Or.inl e'.symm)
    · exact Or.inr (Or.inr (Or.inl e'))
    · exact Or.inr (Or.inr (Or.inr e'.symm))
  have h4 := hcases.frequently
  simp only [frequently_or_distrib] at h4
  rcases h4 with e | e | e | e
  · exact (S.ray_inj e).1.symm
  · exact absurd e (S.turnFun_ray_ne _ _ _ _)
  · obtain ⟨rfl, e⟩ := S.ray_inj e
    exact absurd e (S.dir_ne_backDir u')
  · exact absurd e (S.turnFun_ray_ne _ _ _ _)

end PanelShape

/-- A gluing of panels. -/
structure Panels (D : Type) [TopologicalSpace D] extends PanelShape D where
  /-- The points which become one. -/
  rel : Setoid toPanelShape.Point
  turn_rel : ∀ p, rel (toPanelShape.turn p) p
  inner_rel : ∀ p q, toPanelShape.IsInner p.1 → rel p q → q = p ∨ q = toPanelShape.turn p
  exists_raysGlued : ∀ u, ∃ v, toPanelShape.RaysGlued rel u v
  parallel : ∀ u v, toPanelShape.RaysGlued rel u v →
    toPanelShape.dir u ^ 2 = toPanelShape.backDir v ^ 2
  cycle : ∀ u v, rel (toPanelShape.spotPoint u) (toPanelShape.spotPoint v) →
    Relation.ReflTransGen (toPanelShape.RaysGlued rel) u v
  finite_class : ∀ p, {q | rel p q}.Finite
  isClosed_rel : IsClosed {pq : toPanelShape.Point × toPanelShape.Point | rel pq.1 pq.2}

namespace Panels

variable [TopologicalSpace D] (P : Panels D)

/-- The panels glued. -/
def Space : Type :=
  Quotient P.rel

instance : TopologicalSpace P.Space :=
  inferInstanceAs (TopologicalSpace (Quotient P.rel))

/-- The point of a point of a panel. -/
def pt (p : P.Point) : P.Space :=
  Quotient.mk P.rel p

theorem continuous_pt : Continuous P.pt :=
  continuous_quotient_mk'

theorem surjective_pt : Function.Surjective P.pt :=
  Quotient.mk_surjective

theorem pt_eq_pt {p q : P.Point} : P.pt p = P.pt q ↔ P.rel p q :=
  Quotient.eq

theorem pt_turn (p : P.Point) : P.pt (P.turn p) = P.pt p :=
  P.pt_eq_pt.2 (P.turn_rel p)

variable [Finite D]

theorem isCompact_setOf_inPanel : IsCompact {p : D × ℂ | P.InPanel p} := by
  have h : {p : D × ℂ | P.InPanel p} =
      ⋃ d : D, ({d} : Set D) ×ˢ (Icc 0 (P.len d) ×ℂ Icc (-P.wid d) 0) := by
    ext ⟨d, z⟩
    simp [PanelShape.InPanel, mem_reProdIm]
  exact h ▸ isCompact_iUnion fun d =>
    isCompact_singleton.prod (isCompact_Icc.reProdIm isCompact_Icc)

instance instCompactSpacePoint : CompactSpace P.Point :=
  isCompact_iff_compactSpace.1 P.isCompact_setOf_inPanel

instance instCompactSpace : CompactSpace P.Space :=
  inferInstanceAs (CompactSpace (Quotient P.rel))

variable [DiscreteTopology D]

instance instT2Space : T2Space P.Space :=
  t2Space_quotient_of_isClosed_setOf P.rel P.isClosed_rel

omit [Finite D] [DiscreteTopology D] in
theorem isQuotientMap_pt : Topology.IsQuotientMap P.pt :=
  isQuotientMap_quotient_mk'

/-- A property of the preimages of a point that holds near each of them holds near the point. -/
theorem eventually_of_preimages {x : P.Space} {q : P.Space → Prop}
    (h : ∀ p, P.pt p = x → ∀ᶠ p' in 𝓝 p, q (P.pt p')) : ∀ᶠ y in 𝓝 x, q y := by
  set A : Set P.Point := {p | ∀ᶠ p' in 𝓝 p, q (P.pt p')}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hc : IsClosed (P.pt '' Aᶜ) := P.continuous_pt.isClosedMap _ hA.isClosed_compl
  have hx : x ∉ P.pt '' Aᶜ := fun ⟨p, hp, hpx⟩ => hp (h p hpx)
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
  obtain ⟨p, rfl⟩ := P.surjective_pt y
  by_contra hq
  exact hy ⟨p, fun hp => hq hp.self_of_nhds, rfl⟩

/-- The forward ray at `u` is glued to the backward ray at `v`. -/
def Glues (u v : P.Spot) : Prop :=
  P.RaysGlued P.rel u v

variable {P}

theorem Glues.rel {u v : P.Spot} (h : P.Glues u v) : P.rel (P.spotPoint u) (P.spotPoint v) := by
  set C : Set ((D × ℂ) × D × ℂ) :=
    Prod.map Subtype.val Subtype.val '' {pq : P.Point × P.Point | P.rel pq.1 pq.2}
  have hC : IsClosed C :=
    (P.isClosed_rel.isCompact.image (by fun_prop)).isClosed
  have hlim : Tendsto (fun t => (P.ray u (P.dir u) t, P.ray v (P.backDir v) t)) (𝓝[>] (0 : ℝ))
      (𝓝 ((P.spotPoint u).1, (P.spotPoint v).1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    refine Continuous.tendsto' ?_ _ _ ?_
    · unfold PanelShape.ray
      fun_prop
    · simp [PanelShape.ray, PanelShape.spotPoint]
  obtain ⟨⟨p, q⟩, hpq, he⟩ := hC.mem_of_tendsto hlim (h.mono fun t ht => by
    obtain ⟨p, q, hp, hq, hr, -⟩ := ht
    exact ⟨(p, q), hr, Prod.ext hp hq⟩)
  simp only [Prod.map, Prod.mk.injEq] at he
  rw [← Subtype.ext he.1, ← Subtype.ext he.2]
  exact hpq

omit [Finite D] [DiscreteTopology D] in
theorem Glues.right_unique {u v v' : P.Spot} (h : P.Glues u v) (h' : P.Glues u v') : v = v' :=
  PanelShape.RaysGlued.right_unique P.toPanelShape h h'

omit [Finite D] [DiscreteTopology D] in
theorem Glues.left_unique {u u' v : P.Spot} (h : P.Glues u v) (h' : P.Glues u' v) : u = u' :=
  PanelShape.RaysGlued.left_unique P.toPanelShape (r := P.rel) h h'

variable (P)

/-- The spot whose backward ray is glued to the forward ray at `u`. -/
def succ (u : P.Spot) : P.Spot :=
  (P.exists_raysGlued u).choose

omit [Finite D] [DiscreteTopology D] in
theorem glues_succ (u : P.Spot) : P.Glues u (P.succ u) :=
  (P.exists_raysGlued u).choose_spec

theorem pt_spotPoint_succ (u : P.Spot) : P.pt (P.spotPoint (P.succ u)) = P.pt (P.spotPoint u) :=
  (P.pt_eq_pt.2 (P.glues_succ u).rel).symm

omit [Finite D] [DiscreteTopology D] in
theorem injective_succ : Function.Injective P.succ := fun u u' h => by
  have := P.glues_succ u
  rw [h] at this
  exact this.left_unique (P.glues_succ u')

/-- The spots over one point. -/
def spotsAt (x : P.Space) : Set P.Spot :=
  {u | P.pt (P.spotPoint u) = x}

omit [Finite D] [DiscreteTopology D] in
theorem finite_spotsAt (x : P.Space) : (P.spotsAt x).Finite := by
  obtain ⟨p, rfl⟩ := P.surjective_pt x
  refine Set.Finite.subset ((P.finite_class p).preimage ?_)
    (fun u hu => P.pt_eq_pt.1 (Eq.symm hu) : P.spotsAt (P.pt p) ⊆ P.spotPoint ⁻¹' _)
  intro a _ b _ hab
  exact P.spot_ext (congrArg (fun q : P.Point => q.1.1) hab)
    (congrArg (fun q : P.Point => q.1.2) hab)

theorem exists_succ_iterate_eq {u v : P.Spot}
    (h : P.pt (P.spotPoint u) = P.pt (P.spotPoint v)) : ∃ n : ℕ, P.succ^[n] u = v := by
  induction P.cycle u v (P.pt_eq_pt.1 h) with
  | refl => exact ⟨0, rfl⟩
  | @tail b c _ hbc ih =>
    have hcb : P.pt (P.spotPoint b) = P.pt (P.spotPoint c) := P.pt_eq_pt.2 (Glues.rel hbc)
    obtain ⟨n, hn⟩ := ih (h.trans hcb.symm)
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', hn]
    exact (P.glues_succ b).right_unique hbc

omit [Finite D] [DiscreteTopology D] in
/-- A preimage is a spot, a turned spot, or inside its panel. -/
theorem preimage_cases (p : P.Point) :
    P.IsInner p.1 ∨ ∃ u : P.Spot, p = P.spotPoint u ∨ p = P.turn (P.spotPoint u) := by
  by_cases hi : P.IsInner p.1
  · exact Or.inl hi
  · obtain ⟨u, hu⟩ := P.exists_spot p.2 hi
    exact Or.inr ⟨u, hu.imp (fun e => Subtype.ext e) fun e => Subtype.ext e⟩

/-- Near every preimage of the point `x` the function `f` is, up to sign and translation, the
linear map `A` of the coordinate of the panel. -/
def AffineAt (f : P.Space → ℂ) (x : P.Space) (A : ℂ →ₗ[ℝ] ℂ) : Prop :=
  ∀ p, P.pt p = x → ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ p' in 𝓝 p, f (P.pt p') = ((σ : ℤ) : ℂ) * A p'.1.2 + c

omit [Finite D] in
theorem continuous_turn : Continuous P.turn :=
  Continuous.subtype_mk (by
    simp only [PanelShape.turnFun]
    exact ((continuous_of_discreteTopology (f := P.τ)).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (((continuous_of_discreteTopology (f := P.corner)).comp
          (continuous_fst.comp continuous_subtype_val)).sub
            (continuous_snd.comp continuous_subtype_val))) _

omit [Finite D] [DiscreteTopology D] in
theorem continuous_ray (w : P.Spot) (a : ℂ) : Continuous fun t => P.ray w a t := by
  unfold PanelShape.ray
  fun_prop

variable {P}

/-- A family of properties of which one holds near each preimage of a point, and never two of
them along a ray at the point, has one member which holds near the point. -/
theorem exists_eventually_of_rays {κ : Type*} {Q : κ → P.Space → Prop} {x : P.Space}
    (hloc : ∀ p, P.pt p = x → ∃ k, ∀ᶠ p' in 𝓝 p, Q k (P.pt p'))
    (huniq : ∀ u, P.pt (P.spotPoint u) = x → ∀ k k', (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ p : P.Point,
      p.1 = P.ray u (P.dir u) t ∧ Q k (P.pt p) ∧ Q k' (P.pt p)) → k = k') :
    ∃ k, ∀ᶠ y in 𝓝 x, Q k y := by
  obtain ⟨p, rfl⟩ := P.surjective_pt x
  obtain ⟨k, hk⟩ := hloc p rfl
  refine ⟨k, P.eventually_of_preimages fun p' hp' => ?_⟩
  have hturn : ∀ q : P.Point, (∀ᶠ z in 𝓝 q, Q k (P.pt z)) →
      ∀ᶠ z in 𝓝 (P.turn q), Q k (P.pt z) := by
    intro q hq
    have ht := P.continuous_turn.tendsto (P.turn q)
    rw [P.turn_turn] at ht
    filter_upwards [ht.eventually hq] with z hz
    rwa [P.pt_turn] at hz
  rcases P.preimage_cases p with hi | ⟨u₀, hu₀⟩
  · rcases P.inner_rel p p' hi (P.pt_eq_pt.1 hp'.symm) with rfl | rfl
    · exact hk
    · exact hturn _ hk
  have hu₀x : P.pt (P.spotPoint u₀) = P.pt p := by
    rcases hu₀ with rfl | rfl
    · rfl
    · rw [P.pt_turn]
  have h0 : ∀ᶠ z in 𝓝 (P.spotPoint u₀), Q k (P.pt z) := by
    rcases hu₀ with rfl | rfl
    · exact hk
    · simpa [P.turn_turn] using hturn _ hk
  have hstep : ∀ u, P.pt (P.spotPoint u) = P.pt p → (∀ᶠ z in 𝓝 (P.spotPoint u), Q k (P.pt z)) →
      ∀ᶠ z in 𝓝 (P.spotPoint (P.succ u)), Q k (P.pt z) := by
    intro u hux hu
    obtain ⟨k', h'⟩ := hloc _ ((P.pt_spotPoint_succ u).trans hux)
    suffices k = k' by rwa [this]
    refine huniq u hux k k' ?_
    have h'2 := h'
    rw [nhds_subtype_eq_comap, eventually_comap] at hu h'2
    have tr : ∀ (w : P.Spot) (a : ℂ),
        Tendsto (fun t => P.ray w a t) (𝓝[>] (0 : ℝ)) (𝓝 (P.spotPoint w).1) := fun w a =>
      tendsto_nhdsWithin_of_tendsto_nhds
        ((P.continuous_ray w a).tendsto' _ _ (by simp [PanelShape.ray, PanelShape.spotPoint]))
    filter_upwards [P.glues_succ u, (tr u (P.dir u)).eventually hu,
      (tr _ (P.backDir (P.succ u))).eventually h'2] with t ⟨q, q', hq, hq', hr, _⟩ e1 e2
    exact ⟨q, hq, e1 q hq, P.pt_eq_pt.2 hr ▸ e2 q' hq'⟩
  have hall : ∀ n : ℕ, P.pt (P.spotPoint (P.succ^[n] u₀)) = P.pt p ∧
      ∀ᶠ z in 𝓝 (P.spotPoint (P.succ^[n] u₀)), Q k (P.pt z) := by
    intro n
    induction n with
    | zero => exact ⟨hu₀x, h0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(P.pt_spotPoint_succ _).trans ih.1, hstep _ ih.1 ih.2⟩
  rcases P.preimage_cases p' with hi | ⟨u, hu⟩
  · have hrel := P.pt_eq_pt.1 (hu₀x.trans hp'.symm)
    rcases P.inner_rel p' _ hi (P.rel.symm hrel) with e | e
    · exact absurd ((congrArg (fun q : P.Point => P.IsInner q.1) e).mpr hi)
        (P.not_isInner_edge u₀)
    · have hh : P.IsInner (P.turn p').1 := P.isInner_turnFun hi
      exact absurd ((congrArg (fun q : P.Point => P.IsInner q.1) e).mpr hh)
        (P.not_isInner_edge u₀)
  have hux : P.pt (P.spotPoint u) = P.pt p := by
    rcases hu with rfl | rfl
    · exact hp'
    · rwa [P.pt_turn] at hp'
  obtain ⟨n, rfl⟩ := P.exists_succ_iterate_eq (hu₀x.trans hux.symm)
  rcases hu with rfl | rfl
  · exact (hall n).2
  · exact hturn _ (hall n).2

/-- Two functions which are affine on the panels near a point are related there by one affine
map. -/
theorem AffineAt.exists_eventually_eq {f g : P.Space → ℂ} {x : P.Space} {A : ℂ →ₗ[ℝ] ℂ}
    (hA : Function.Injective A) (hf : P.AffineAt f x LinearMap.id) (hg : P.AffineAt g x A) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ y in 𝓝 x, g y = ((σ : ℤ) : ℂ) * A (f y) + c := by
  refine Exists.elim (exists_eventually_of_rays
    (Q := fun k : ℤˣ × ℂ => fun y => g y = ((k.1 : ℤ) : ℂ) * A (f y) + k.2) (x := x) ?_ ?_)
    fun k hk => ⟨k.1, k.2, hk⟩
  · intro p hp
    obtain ⟨σ, c, h⟩ := hf p hp
    obtain ⟨σ', c', h'⟩ := hg p hp
    refine ⟨(σ' * σ, c' - ((σ' * σ : ℤˣ) : ℤ) * A c), ?_⟩
    filter_upwards [h, h'] with p' e e'
    have hσ : ∀ z : ℂ, A (((σ : ℤ) : ℂ) * z) = ((σ : ℤ) : ℂ) * A z := by
      intro z
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    rw [e', e, LinearMap.id_apply, map_add, hσ]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> ring
  · rintro u hux ⟨σ, c⟩ ⟨σ', c'⟩ hev
    obtain ⟨ρ, e, hfa⟩ := hf _ hux
    rw [nhds_subtype_eq_comap, eventually_comap] at hfa
    have htr : Tendsto (fun t => P.ray u (P.dir u) t) (𝓝[>] (0 : ℝ))
        (𝓝 (P.spotPoint u).1) := tendsto_nhdsWithin_of_tendsto_nhds
      ((P.continuous_ray u _).tendsto' _ _ (by simp [PanelShape.ray, PanelShape.spotPoint]))
    set F : ℝ → ℂ := fun t => ((ρ : ℤ) : ℂ) * (P.edge u + t * P.dir u) + e
    have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((σ : ℤ) : ℂ) * A (F t) + c =
        ((σ' : ℤ) : ℂ) * A (F t) + c' := by
      filter_upwards [hev, htr.eventually hfa] with t ⟨q, hq, g1, g2⟩ e2
      have f1 := e2 q hq
      rw [g1, f1, LinearMap.id_apply, hq] at g2
      exact g2
    obtain ⟨t₁, h1, ht₁⟩ := (hev'.and self_mem_nhdsWithin).exists
    obtain ⟨t₂, h2, ht₂⟩ := (hev'.and (Ioo_mem_nhdsGT (mem_Ioi.1 ht₁))).exists
    have hne : A (F t₁) - A (F t₂) ≠ 0 := by
      rw [sub_ne_zero]
      refine fun hh => ht₂.2.ne' ?_
      simpa [F, P.dir_ne_zero u] using hA hh
    have hσ' : ((σ : ℤ) : ℂ) = ((σ' : ℤ) : ℂ) :=
      mul_right_cancel₀ hne (by linear_combination h1 - h2)
    rw [hσ'] at h1
    exact Prod.ext (Units.ext (Int.cast_injective hσ')) (add_left_cancel h1)

end Panels

end Surface

end
