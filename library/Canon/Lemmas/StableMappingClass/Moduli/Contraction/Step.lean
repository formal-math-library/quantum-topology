/-
One sphere left out of nodal data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Bridge
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.SpherePieces
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# One step of the contraction

A component of genus zero less the small discs round its one or two special points is a disc or
an annulus.  So, for all small radii, a curve nearly within nodal data is nearly within the data
without a sphere with two special points.

## Main definitions

* `StableMappingClass.Moduli.NodalCurve.restrict`: a clopen part with a choice of special points.

## Main results

* `StableMappingClass.Moduli.eventually_restrict_bridge`
* `StableMappingClass.Moduli.eventually_restrict_markedSphere`
* `StableMappingClass.Moduli.forall_isNearlyWithin_of_small`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

namespace NodalCurve

variable {n m : ℕ}

/-- A clopen part `U` of a nodal curve, with `m` pairs and `n` marks chosen by `e` among the
branches and marks of the curve in `U`. -/
def restrict (C : NodalCurve n) (U : TopologicalSpace.Opens C.carrier)
    (hU : IsClosed (U : Set C.carrier)) (e : (Fin m × Bool) ⊕ Fin n → (Fin C.nodes × Bool) ⊕ Fin n)
    (he : Injective e) (hin : ∀ s, Sum.elim C.branch C.mark (e s) ∈ U) : NodalCurve n :=
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have hinj : Injective fun s => (⟨_, hin s⟩ : U) := fun s t h => he
    ((C.injective_branch.sumElim C.injective_mark fun p i hpi => C.mark_ne_branch i p hpi.symm)
      (congrArg Subtype.val h))
  { carrier := U
    nodes := m
    node := fun k => (⟨_, hin (.inl (k, false))⟩, ⟨_, hin (.inl (k, true))⟩)
    mark := fun i => ⟨_, hin (.inr i)⟩
    injective_branch := fun p q h => by
      obtain ⟨k, β⟩ := p
      obtain ⟨l, γ⟩ := q
      exact Sum.inl.inj (hinj (a₁ := .inl (k, β)) (a₂ := .inl (l, γ))
        (by cases β <;> cases γ <;> exact h))
    injective_mark := fun i j h => Sum.inr.inj (hinj (a₁ := .inr i) (a₂ := .inr j) h)
    mark_ne_branch := fun i p h => by
      obtain ⟨k, β⟩ := p
      have := hinj (a₁ := .inr i) (a₂ := .inl (k, β)) (by cases β <;> exact h)
      cases this }

variable {C : NodalCurve n} {U : TopologicalSpace.Opens C.carrier}
  {hU : IsClosed (U : Set C.carrier)} {e : (Fin m × Bool) ⊕ Fin n → (Fin C.nodes × Bool) ⊕ Fin n}
  {he : Injective e} {hin : ∀ s, Sum.elim C.branch C.mark (e s) ∈ U}

/-- The branches and marks of a part are the chosen ones. -/
theorem restrict_special (s : (Fin m × Bool) ⊕ Fin n) :
    (Sum.elim (C.restrict U hU e he hin).branch (C.restrict U hU e he hin).mark s : U) =
      (⟨Sum.elim C.branch C.mark (e s), hin s⟩ : U) := by
  rcases s with ⟨k, _ | _⟩ | i <;> rfl

end NodalCurve

variable {g n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] {τ : Type*} {p : τ → X} {z : τ → OpenPartialHomeomorph X ℂ}
  {U : TopologicalSpace.Opens X}

omit [RiemannSurface X] [CompactSpace X] in
/-- The core outside `U` is the rest of `X` less the discs at the points there. -/
private theorem core_sdiff (hz : IsCoordinateSystem p z) (hUc : IsClopen (U : Set X)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    core z r \ U = (U : Set X)ᶜ \ ⋃ s ∈ {s | p s ∉ U}, (z s).symm '' ball 0 r := by
  ext x
  refine ⟨fun h => ⟨h.2, fun hm => ?_⟩, fun h => ⟨fun s hs => ?_, h.1⟩⟩
  · obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 hm
    exact h.1 s hs
  · by_cases hp : p s ∈ U
    · exact h.1 (hz.disc_subset hUc hr hr0 hp (image_mono ball_subset_closedBall hs))
    · exact h.2 (mem_iUnion₂.2 ⟨s, hp, hs⟩)

/-- **The part of the core on a sphere with one special point is a disc.** -/
theorem eventually_exists_disc_core (hz : IsCoordinateSystem p z) (hUc : IsClopen (U : Set X))
    (hconn : IsConnected (U : Set X)ᶜ) (hgen : Surface.genus ↥((U : Set X)ᶜ) = 0) {s : τ}
    (hs : ∀ t, p t ∉ U ↔ t = s) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ b : C(closedBall (0 : ℂ) 1, X), Injective b ∧
      range b = core z r \ U ∧ b '' {w | ‖(w : ℂ)‖ = 1} = rim (z s) r := by
  let W : TopologicalSpace.Opens X := ⟨(U : Set X)ᶜ, hUc.compl.2⟩
  have hW : IsClopen (W : Set X) := hUc.compl
  have : CompactSpace W := isCompact_iff_compactSpace.1 hW.1.isCompact
  have : ConnectedSpace W := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨x, hx⟩ := hconn.nonempty
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  obtain ⟨zW, hzW, hsymm⟩ := exists_restrict (U := W) hz hW (e := fun _ : Unit => s)
    (injective_of_subsingleton _) (fun _ => (hs s).2 rfl)
  filter_upwards [eventually_exists_disc_compl (X := W) hgen (hzW.1 ()).1 (hzW.1 ()).2.1
    (hzW.1 ()).2.2.1, Ioo_mem_nhdsGT one_pos] with r ⟨a, ha, har, ha1⟩ hr
  have hval : ∀ S : Set ℂ, S ⊆ closedBall 0 1 →
      Subtype.val '' ((zW ()).symm '' S) = (z s).symm '' S := fun S hS => by
    rw [image_image]
    exact image_congr fun v hv => hsymm () v (mem_closedBall_zero_iff.1 (hS hv))
  refine ⟨⟨fun v => a v, continuous_subtype_val.comp a.continuous⟩,
    Subtype.val_injective.comp ha, ?_, ?_⟩
  · change range (Subtype.val ∘ a) = _
    rw [range_comp, har, compl_eq_univ_sdiff, image_sdiff Subtype.val_injective, image_univ,
      Subtype.range_coe,
      hval _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le)),
      core_sdiff hz hUc hr.1.le hr.2.le, show {t | p t ∉ U} = {s} from Set.ext hs,
      biUnion_singleton]
    rfl
  · change (Subtype.val ∘ a) '' _ = _
    rw [image_comp, ha1,
      hval _ (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le)), rim]

/-- **The part of the core on a sphere with two special points is an annulus.** -/
theorem eventually_exists_cylinder_core (hz : IsCoordinateSystem p z) (hUc : IsClopen (U : Set X))
    (hconn : IsConnected (U : Set X)ᶜ) (hgen : Surface.genus ↥((U : Set X)ᶜ) = 0) {s t : τ}
    (hne : p t ≠ p s) (hs : ∀ u, p u ∉ U ↔ u = s ∨ u = t) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ b : C(Circle × I, X), Injective b ∧ range b = core z r \ U ∧
      b '' {w | w.2 = 0} = rim (z s) r ∧ b '' {w | w.2 = 1} = rim (z t) r := by
  let W : TopologicalSpace.Opens X := ⟨(U : Set X)ᶜ, hUc.compl.2⟩
  have hW : IsClopen (W : Set X) := hUc.compl
  have : CompactSpace W := isCompact_iff_compactSpace.1 hW.1.isCompact
  have : ConnectedSpace W := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨x, hx⟩ := hconn.nonempty
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  have hst : s ≠ t := fun h => hne (by rw [h])
  obtain ⟨zW, hzW, hsymm⟩ := exists_restrict (U := W) hz hW
    (e := fun b : Bool => if b then t else s)
    (fun a b h => by cases a <;> cases b <;> simp_all [hst.symm])
    (fun b => (hs _).2 (by cases b <;> simp))
  filter_upwards [eventually_exists_cylinder_compl (X := W) hgen
    (p := ⟨p s, (hs s).2 (.inl rfl)⟩) (p' := ⟨p t, (hs t).2 (.inr rfl)⟩)
    (fun h => hne (congrArg Subtype.val h)) (hzW.1 false).1 (hzW.1 true).1 (hzW.1 false).2.1
    (hzW.1 false).2.2.1 (hzW.1 true).2.1 (hzW.1 true).2.2.1, Ioo_mem_nhdsGT one_pos]
    with r ⟨a, ha, har, ha0, ha1⟩ hr
  have hval : ∀ (b : Bool) (S : Set ℂ), S ⊆ closedBall 0 r →
      Subtype.val '' ((zW b).symm '' S) = (z (if b then t else s)).symm '' S := fun b S hS => by
    rw [image_image]
    exact image_congr fun v hv =>
      hsymm b v ((mem_closedBall_zero_iff.1 (hS hv)).trans hr.2.le)
  refine ⟨⟨fun v => a v, continuous_subtype_val.comp a.continuous⟩,
    Subtype.val_injective.comp ha, ?_, ?_, ?_⟩
  · change range (Subtype.val ∘ a) = _
    rw [range_comp, har, compl_eq_univ_sdiff, image_sdiff Subtype.val_injective, image_univ,
      Subtype.range_coe, image_union, hval _ _ ball_subset_closedBall,
      hval _ _ ball_subset_closedBall, core_sdiff hz hUc hr.1.le hr.2.le,
      show {u | p u ∉ U} = {s, t} from Set.ext hs, biUnion_pair]
    rfl
  · change (Subtype.val ∘ a) '' _ = _
    rw [image_comp, ha0, hval _ _ sphere_subset_closedBall, rim]
    rfl
  · change (Subtype.val ∘ a) '' _ = _
    rw [image_comp, ha1, hval _ _ sphere_subset_closedBall, rim]
    rfl

variable {ι ι' : Type*} [Finite ι] {q : (ι × Bool) ⊕ Fin n → X}
  {w : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}
  {z' : (ι' × Bool) ⊕ Fin n → OpenPartialHomeomorph U ℂ}
  {φ : ι' → ι} {e : (ι' × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n}

/-- **A sphere between two nodes is left out for all small radii.** -/
theorem eventually_restrict_bridge (hq : Injective q) (hw : IsCoordinateSystem q w)
    (hUc : IsClopen (U : Set X)) (hconn : IsConnected (U : Set X)ᶜ)
    (hgen : Surface.genus ↥((U : Set X)ᶜ) = 0) {k l : ι} {bk bl : Bool} (hkl : k ≠ l)
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk) ∧ s ≠ .inl (l, bl))
    (hφ : Injective φ) (hrange : range φ = {l}ᶜ)
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (w (e s)).symm v)
    (hek : ∀ j, φ j = k → e (.inl (j, bk)) = .inl (l, !bl))
    (hei : ∀ j β, ¬(φ j = k ∧ β = bk) → e (.inl (j, β)) = .inl (φ j, β))
    (her : ∀ i, e (.inr i) = .inr i) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (ε : ℝ) (D : StableNodalCurve g n) (h : X → D.carrier),
      IsNearlyWithinBy w r ε D h → IsNearlyWithinBy z' r ε D (h ∘ Subtype.val) := by
  have hne : q (.inl (l, bl)) ≠ q (.inl (k, bk)) := fun h =>
    hkl (by simpa using (congrArg (Sum.map Prod.fst id) (hq h)).symm)
  have hs : ∀ u, q u ∉ U ↔ u = .inl (k, bk) ∨ u = .inl (l, bl) := fun u => by
    rw [hU]
    tauto
  filter_upwards [eventually_exists_cylinder_core hw hUc hconn hgen hne hs,
    Ioo_mem_nhdsGT one_pos] with r ⟨b, hb, hbr, hb0, hb1⟩ hr ε D h hD
  exact hD.restrict_bridge hw hr.1.le hr.2.le hUc hkl hU hφ hrange hsymm hek hei her hb hbr hb0 hb1

/-- **A sphere with a node and a mark is left out for all small radii.** -/
theorem eventually_restrict_markedSphere (hq : Injective q) (hw : IsCoordinateSystem q w)
    (hUc : IsClopen (U : Set X)) (hconn : IsConnected (U : Set X)ᶜ)
    (hgen : Surface.genus ↥((U : Set X)ᶜ) = 0) {k : ι} {bk : Bool} {i₀ : Fin n}
    (hU : ∀ s, q s ∈ U ↔ s ≠ .inl (k, bk) ∧ s ≠ .inr i₀)
    (hφ : Injective φ) (hrange : range φ = {k}ᶜ)
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (w (e s)).symm v)
    (hei : ∀ j β, e (.inl (j, β)) = .inl (φ j, β)) (he₀ : e (.inr i₀) = .inl (k, !bk))
    (her : ∀ i, i ≠ i₀ → e (.inr i) = .inr i) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (ε : ℝ) (D : StableNodalCurve g n) (h : X → D.carrier),
      IsNearlyWithinBy w r ε D h → IsNearlyWithinBy z' r ε D (h ∘ Subtype.val) := by
  have hne : q (.inl (k, bk)) ≠ q (.inr i₀) := fun h => by simpa using hq h
  have hs : ∀ u, q u ∉ U ↔ u = .inr i₀ ∨ u = .inl (k, bk) := fun u => by
    rw [hU]
    tauto
  filter_upwards [eventually_exists_cylinder_core hw hUc hconn hgen hne hs,
    Ioo_mem_nhdsGT one_pos] with r ⟨b, hb, hbr, hb0, hb1⟩ hr ε D h hD
  exact hD.restrict_markedSphere hw hr.1.le hr.2.le hUc hU hφ hrange hsymm hei he₀ her hb hbr hb0
    hb1

omit [RiemannSurface X] [CompactSpace X] [Finite ι] in
/-- **Small radii suffice**: curves eventually nearly within the data for all small radii are so
for all radii at most one. -/
theorem forall_isNearlyWithin_of_small (hw : IsCoordinateSystem q w)
    {l : Filter (StableNodalCurve g n)}
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin w r ε D) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin w r ε D := by
  intro r hr ε hε
  obtain ⟨r₀, h₀, hr₀, hr₀r⟩ := (h.and (Ioo_mem_nhdsGT hr.1)).exists
  filter_upwards [h₀ ε hε] with D ⟨f, hf⟩
  exact ⟨f, hf.of_le hw hr₀ hr₀r.le hr.2⟩

end StableMappingClass.Moduli
