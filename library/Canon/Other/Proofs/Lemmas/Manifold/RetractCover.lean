import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldModTop
import Mathlib.Topology.Homotopy.Lifting

/-!
# Covers of a deformation retract of a manifold

Let `A` be a retract of `B` whose inclusion followed by the retraction is homotopic to the
identity of `B`. A path-connected covering `E` of `A` is then a retract of its pullback to `B`,
which is path connected and, for an open manifold `B`, an open manifold itself. So `E` has no
homology from the dimension on and no torsion one degree below.

## Main results

* `Canon.RetractCover.exists_pullback`
* `Canon.RetractCover.subsingleton_singularHomology`
* `Canon.RetractCover.eq_zero_of_zsmul_eq_zero`
-/

noncomputable section

open Set Topology

namespace Canon.RetractCover

variable {A B E : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]

/-- The pullback of a map along a map. -/
abbrev Pullback (r : C(B, A)) (p : E → A) : Type := {y : B × E // r y.1 = p y.2}

variable {r : C(B, A)} {p : E → A}

/-- The pullback of a covering map is a local homeomorphism over the base. -/
theorem isLocalHomeomorph_fst (hp : IsCoveringMap p) :
    IsLocalHomeomorph fun y : Pullback r p => y.1.1 := by
  refine IsLocalHomeomorph.mk _ fun y => ?_
  obtain ⟨s, hs, hps⟩ := hp.isLocalHomeomorph y.1.2
  classical
  let src : Set (Pullback r p) := {z | z.1.2 ∈ s.source}
  let tgt : Set B := {b | r b ∈ s.target}
  let inv : B → Pullback r p := fun b =>
    if h : r b ∈ s.target then ⟨(b, s.symm (r b)),
      (s.right_inv h).symm.trans (congrFun hps _).symm⟩ else y
  have hinv : ∀ b (h : r b ∈ s.target),
      inv b = ⟨(b, s.symm (r b)), (s.right_inv h).symm.trans (congrFun hps _).symm⟩ := fun b h =>
        dif_pos h
  refine ⟨{
    toFun := fun z => z.1.1
    invFun := inv
    source := src
    target := tgt
    map_source' := fun z hz => by
      show r z.1.1 ∈ s.target
      exact (z.2.trans (congrFun hps _)).symm ▸ s.map_source hz
    map_target' := fun b hb => by
      show (inv b).1.2 ∈ s.source
      rw [hinv b hb]
      exact s.map_target hb
    left_inv' := fun z hz => by
      have h : r z.1.1 ∈ s.target :=
        (z.2.trans (congrFun hps _)).symm ▸ s.map_source hz
      rw [hinv _ h]
      refine Subtype.ext (Prod.ext rfl ?_)
      show s.symm (r z.1.1) = z.1.2
      rw [z.2.trans (congrFun hps _), s.left_inv hz]
    right_inv' := fun b hb => by rw [hinv b hb]
    open_source := s.open_source.preimage (continuous_snd.comp continuous_subtype_val)
    open_target := s.open_target.preimage r.continuous
    continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
    continuousOn_invFun := by
      refine continuousOn_iff_continuous_domRestrict.2 (IsInducing.subtypeVal.continuous_iff.2 ?_)
      have : Continuous fun b : tgt => ((b : B), s.symm (r b)) :=
        continuous_subtype_val.prodMk (s.continuousOn_symm.comp_continuous
          (r.continuous.comp continuous_subtype_val) fun b => b.2)
      exact this.congr fun b => (congrArg Subtype.val (hinv b b.2)).symm },
    hs, fun z _ => rfl⟩

/-- The pullback of a path-connected covering of a deformation retract is path connected, and
retracts onto the covering. -/
theorem exists_pullback (hp : IsCoveringMap p) [PathConnectedSpace E] {ι : C(A, B)}
    (hr : ∀ a, r (ι a) = a) (hom : (ι.comp r).Homotopic (ContinuousMap.id B)) :
    PathConnectedSpace (Pullback r p) ∧
      ∃ (i : C(E, Pullback r p)) (q : C(Pullback r p, E)), ∀ e, q (i e) = e := by
  let i : C(E, Pullback r p) := ⟨fun e => ⟨(ι (p e), e), hr (p e)⟩,
    ((ι.continuous.comp hp.continuous).prodMk continuous_id).subtype_mk _⟩
  refine ⟨?_, i, ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩, fun e => rfl⟩
  obtain ⟨H⟩ := hom.symm
  have hjoin : ∀ z : Pullback r p, ∃ e, Joined z (i e) := fun z => by
    let γ : C(unitInterval, A) := ⟨fun t => r (H (t, z.1.1)), by fun_prop⟩
    have h0 : γ 0 = p z.1.2 := by simp [γ, z.2]
    let Γ := hp.liftPath γ z.1.2 h0
    have hΓ : ∀ t, p (Γ t) = r (H (t, z.1.1)) := congrFun (hp.liftPath_lifts γ z.1.2 h0)
    refine ⟨Γ 1, ⟨⟨⟨fun t => ⟨(H (t, z.1.1), Γ t), (hΓ t).symm⟩, ?_⟩, ?_, ?_⟩⟩⟩
    · exact ((H.continuous.comp (by fun_prop)).prodMk Γ.continuous).subtype_mk _
    · exact Subtype.ext (Prod.ext (by simp) (hp.liftPath_zero γ z.1.2 h0))
    · refine Subtype.ext (Prod.ext ?_ rfl)
      show H (1, z.1.1) = ι (p (Γ 1))
      rw [hΓ 1, H.apply_one, ContinuousMap.comp_apply, hr]
  refine ⟨⟨i (PathConnectedSpace.nonempty.some)⟩, fun z w => ?_⟩
  obtain ⟨a, ha⟩ := hjoin z
  obtain ⟨b, hb⟩ := hjoin w
  exact ha.trans (Joined.trans ⟨(PathConnectedSpace.somePath a b).map i.continuous⟩ hb.symm)

/-- The charts of the base, read on the pullback of a covering. -/
@[reducible] def chartedSpace (H : Type*) [TopologicalSpace H] [ChartedSpace H B]
    (hp : IsCoveringMap p) : ChartedSpace H (Pullback r p) where
  atlas := range fun z : Pullback r p =>
    ((isLocalHomeomorph_fst hp) z).choose.trans (chartAt H z.1.1)
  chartAt z := ((isLocalHomeomorph_fst hp) z).choose.trans (chartAt H z.1.1)
  mem_chart_source z := by
    obtain ⟨h1, h2⟩ := ((isLocalHomeomorph_fst (r := r) hp) z).choose_spec
    exact ⟨h1, (congrFun h2 z) ▸ mem_chart_source H z.1.1⟩
  chart_mem_atlas z := ⟨z, rfl⟩

variable [NoncompactSpace B]

/-- The pullback of a covering of a connected deformation retract of an open manifold is a
connected open manifold. -/
theorem noncompactSpace (hsurj : Function.Surjective p) :
    NoncompactSpace (Pullback r p) := by
  refine ⟨fun h => noncompact_univ B ?_⟩
  have himage := h.image (continuous_fst.comp (continuous_subtype_val
    (p := fun y : B × E => r y.1 = p y.2)))
  rwa [image_univ, show range (Prod.fst ∘ Subtype.val : Pullback r p → B) = univ from
    eq_univ_of_forall fun b => by
      obtain ⟨e, he⟩ := hsurj (r b)
      exact ⟨⟨(b, e), he.symm⟩, rfl⟩] at himage

omit [NoncompactSpace B] in
/-- The pullback of a covering of a subspace of a Hausdorff space is Hausdorff. -/
theorem t2Space [T2Space A] [T2Space B] (hp : IsCoveringMap p) : T2Space (Pullback r p) :=
  have : T2Space E := ⟨fun e e' h => (em (p e = p e')).elim
    (fun hpe => hp.isSeparatedMap e e' hpe h)
    fun hpe => separated_by_continuous hp.continuous hpe⟩
  inferInstance

/-- A path-connected covering of a deformation retract of an open manifold has no homology from
the dimension of the manifold on. -/
theorem subsingleton_singularHomology [T2Space A] [T2Space B] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) B] (hp : IsCoveringMap p) [PathConnectedSpace E]
    (hsurj : Function.Surjective p) {ι : C(A, B)} (hr : ∀ a, r (ι a) = a)
    (hom : (ι.comp r).Homotopic (ContinuousMap.id B)) {k : ℕ} (hk : m ≤ k) :
    Subsingleton (singularHomology (k + 1) E) := by
  obtain ⟨hc, i, q, hqi⟩ := exists_pullback (r := r) hp hr hom
  have := t2Space (r := r) hp
  let := chartedSpace (r := r) (EuclideanSpace ℝ (Fin (m + 1))) hp
  have := noncompactSpace (r := r) (p := p) hsurj
  have := subsingleton_singularHomology_of_noncompact (M := Pullback r p) (m := m) hk
  refine ⟨fun a b => ?_⟩
  have key : ∀ x, singularHomologyMap (k + 1) q (singularHomologyMap (k + 1) i x) = x := fun x => by
    rw [← singularHomologyMap_comp, show q.comp i = ContinuousMap.id E from ContinuousMap.ext hqi,
      singularHomologyMap_id]
  rw [← key a, ← key b, Subsingleton.elim (singularHomologyMap (k + 1) i a)]

/-- A path-connected covering of a deformation retract of an open manifold has no torsion in
homology one degree below the dimension of the manifold. -/
theorem eq_zero_of_zsmul_eq_zero [T2Space A] [T2Space B] {m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) B] (hp : IsCoveringMap p)
    [PathConnectedSpace E] (hsurj : Function.Surjective p) {ι : C(A, B)} (hr : ∀ a, r (ι a) = a)
    (hom : (ι.comp r).Homotopic (ContinuousMap.id B)) {k : ℕ} (hk : m ≤ k) {n : ℤ} (hn : n ≠ 0)
    {x : singularHomology (k + 1) E} (hx : n • x = 0) : x = 0 := by
  obtain ⟨hc, i, q, hqi⟩ := exists_pullback (r := r) hp hr hom
  have := t2Space (r := r) hp
  let := chartedSpace (r := r) (EuclideanSpace ℝ (Fin (m + 1 + 1))) hp
  have := noncompactSpace (r := r) (p := p) hsurj
  have key : singularHomologyMap (k + 1) q (singularHomologyMap (k + 1) i x) = x := by
    rw [← singularHomologyMap_comp, show q.comp i = ContinuousMap.id E from ContinuousMap.ext hqi,
      singularHomologyMap_id]
  have h0 : singularHomologyMap (k + 1) i x = 0 :=
    eq_zero_of_zsmul_eq_zero_of_noncompact (M := Pullback r p) (m := m) hk hn
      (by rw [← map_zsmul, hx, map_zero])
  rw [← key, h0, map_zero]

end Canon.RetractCover
