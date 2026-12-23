/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.NormalSurfaces.Haken.Bridge.PolygonPotential
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Deck
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Sheets
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Manifold3.Incompressible

/-!
# Developing coordinates give injective surfaces

When the flags of the cells of connected coordinates develop over the translations of the faces,
every surface with these coordinates is π₁-injective: the developing function follows every path
of the surface, so a path of the surface is determined up to homotopy by its class in the space.

* `NormalSurfaces.Haken.follows_of_discMap`: what follows the paths in the polygons follows all
  paths.
* `NormalSurfaces.Haken.isPi1Injective_of_develops`: the surfaces are injective.
-/

open Set Metric Topology NormalSurface TetrahedralGluing Surface
open scoped unitInterval

namespace NormalSurfaces.Haken

section Follows

variable {M : Type} [TopologicalSpace M] {S : Set M} [T2Space S] {ι : Type} [Finite ι]
  {G H : Type*} [Group G] [Group H] (T : PathTransport M G) (TH : PathTransport S H)
  {Λ : S → G → H}

/-- A point of the disc near another one is joined to it by a path that stays near it. -/
theorem exists_path_in_disc {ε : ℝ} (z : closedBall (0 : ℂ) 1) {w : closedBall (0 : ℂ) 1}
    (hw : dist w z < ε) : ∃ δ : Path w z, ∀ r, dist (δ r) z < ε := by
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg hw
  have hconv : Convex ℝ (closedBall (0 : ℂ) 1 ∩ ball (z : ℂ) ε) :=
    (convex_closedBall _ _).inter (convex_ball _ _)
  obtain ⟨p, hp⟩ := (hconv.isPathConnected ⟨z, z.2, mem_ball_self hε⟩).joinedIn
    (w : ℂ) ⟨w.2, hw⟩ z ⟨z.2, mem_ball_self hε⟩
  exact ⟨{ toFun := fun r => ⟨p r, (hp r).1⟩
           continuous_toFun := p.continuous.subtype_mk _
           source' := Subtype.ext p.source
           target' := Subtype.ext p.target }, fun r => (hp r).2⟩

/-- **What follows the paths in finitely many polygons that cover follows all paths.** -/
theorem follows_of_discMap (hs : SemilocallySimplyConnected S)
    (f : ι → C(closedBall (0 : ℂ) 1, S)) (hcov : ∀ y, ∃ i w, f i w = y)
    (hΛ : ∀ i (w z : closedBall (0 : ℂ) 1) (δ : Path w z) (k : G),
      Λ (f i z) (k * T.toFun ((δ.map (f i).continuous).map continuous_subtype_val)) =
        Λ (f i w) k * TH.toFun (δ.map (f i).continuous))
    {a b : S} (γ : Path a b) (k : G) :
    Λ b (k * T.toFun (γ.map continuous_subtype_val)) = Λ a k * TH.toFun γ := by
  revert k
  refine path_induction (P := fun u v δ => ∀ k,
    Λ v (k * T.toFun (δ.map continuous_subtype_val)) = Λ u k * TH.toFun δ)
    (fun u v δ δ' h e k => ?_) (fun u v w δ δ' e e' k => ?_) (fun y => ?_) γ
  · rw [← TH.map_homotopic h, ← e,
      T.map_homotopic (h.map ⟨Subtype.val, continuous_subtype_val⟩)]
  · rw [Path.map_trans, T.map_trans, TH.map_trans, ← mul_assoc, e', e, mul_assoc]
  obtain ⟨U, hU, hUs⟩ := hs y
  let q : (Σ _ : ι, closedBall (0 : ℂ) 1) → S := fun a => f a.1 a.2
  have hq : Continuous q := continuous_sigma fun i => (f i).continuous
  choose ε hε hball using fun a : Σ _ : ι, closedBall (0 : ℂ) 1 =>
    Metric.mem_nhds_iff.1 (show {w : closedBall (0 : ℂ) 1 | q a = y → f a.1 w ∈ U} ∈ 𝓝 a.2 by
      by_cases h : q a = y
      · filter_upwards [(f a.1).continuous.continuousAt.preimage_mem_nhds
          (show U ∈ 𝓝 (f a.1 a.2) by rw [show f a.1 a.2 = y from h]; exact hU)] with w hw
        exact fun _ => hw
      · filter_upwards with w e using absurd e h)
  have hev := eventually_fibre (Y := Σ _ : ι, closedBall (0 : ℂ) 1) (q := q) (x := y)
    hq.isClosedMap (M := fun a => Sigma.mk a.1 '' ball a.2 (ε a)) fun a _ => by
      rw [Sigma.nhds_mk]
      exact Filter.image_mem_map (ball_mem_nhds _ (hε a))
  refine ⟨_, Filter.inter_mem hev hU, fun u v δ hδ k => ?_⟩
  have key : ∀ p : S, (∀ b, q b = p → ∃ a, q a = y ∧ b ∈ Sigma.mk a.1 '' ball a.2 (ε a)) →
      ∃ ρ : Path p y, (∀ r, ρ r ∈ U) ∧ ∀ k, Λ y (k * T.toFun (ρ.map continuous_subtype_val)) =
        Λ p k * TH.toFun ρ := by
    intro p hp
    obtain ⟨i, w, rfl⟩ := hcov p
    obtain ⟨⟨j, z⟩, rfl, w', hw', he⟩ := hp ⟨i, w⟩ rfl
    obtain ⟨rfl, hw⟩ := Sigma.mk.inj he
    obtain rfl := eq_of_heq hw
    obtain ⟨ρ, hρ⟩ := exists_path_in_disc z (w := w') hw'
    exact ⟨ρ.map (f j).continuous, fun r => hball ⟨j, z⟩ (hρ r) rfl, hΛ j w' z ρ⟩
  obtain ⟨ρ, hρU, hρ⟩ := key u (δ.source ▸ (hδ 0).1)
  obtain ⟨ρ', hρU', hρ'⟩ := key v (δ.target ▸ (hδ 1).1)
  have hhom : δ.Homotopic (ρ.trans ρ'.symm) := by
    refine hUs δ _ (fun r => (hδ r).2) fun r => ?_
    have hr : (ρ.trans ρ'.symm) r ∈ range (ρ.trans ρ'.symm) := mem_range_self r
    rw [Path.trans_range, Path.symm_range] at hr
    rcases hr with ⟨r', hr'⟩ | ⟨r', hr'⟩
    exacts [hr' ▸ hρU r', hr' ▸ hρU' r']
  rw [TH.map_homotopic hhom, T.map_homotopic (hhom.map ⟨Subtype.val, continuous_subtype_val⟩),
    TH.map_trans, TH.toFun_symm, ← mul_assoc, ← hρ k]
  change Λ v (k * T.toFun ((ρ.trans ρ'.symm).map continuous_subtype_val)) = _
  rw [Path.map_trans, T.map_trans, ← Path.map_symm, T.toFun_symm]
  refine eq_mul_inv_of_mul_eq ?_
  rw [← hρ']
  simp only [mul_assoc, inv_mul_cancel, mul_one]

end Follows

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {S : Set g.space}
  {x : τ × Fin 10 → ℕ}

/-- **Developing connected coordinates have π₁-injective surfaces.** -/
theorem isPi1Injective_of_develops [PathConnectedSpace g.space] (x₀ : g.space)
    (h : g.HasPieceCoordinates S x) (hcon : g.IsConnectedCoordinates x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun ψ => faceTranslation x₀ (ψ.tetrahedron, ψ.face)) :
    Manifold3.IsPi1Injective S := by
  classical
  have := g.t2Space_space
  have := Fintype.ofFinite τ
  choose D hD' hd hU using h
  have hdisj : ∀ i j : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), i ≠ j → i.1 = j.1 →
      Disjoint (D i.1 i.2) (D j.1 j.2) := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ hne e
    obtain rfl : t = t' := e
    exact hd t fun e' => hne (congrArg (Sigma.mk t) e')
  have hpart : ∀ t y, y ∈ g.tetrahedronPart t S ↔
      ∃ i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), i.1 = t ∧ y ∈ D i.1 i.2 := fun t y => by
    rw [hU t, mem_iUnion]
    exact ⟨fun ⟨p, hp⟩ => ⟨⟨t, p⟩, rfl, hp⟩, fun ⟨⟨t', p⟩, e, hp⟩ => by
      obtain rfl : t' = t := e
      exact ⟨p, hp⟩⟩
  have h' : g.HasPieceCoordinates S x := fun t => ⟨D t, hD' t, hd t, hU t⟩
  obtain ⟨P, φ, face, hlift, -⟩ := exists_presentationLift (S := S)
    (fun i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)) => i.1) (fun i => i.2.1)
    (fun i => D i.1 i.2) (fun i => hD' i.1 i.2) hdisj hpart
  obtain ⟨ω, hωf, hω₀, hω₁, hω₂⟩ := exists_endFlagEquiv hlift hdisj hpart h' hoct hx
  choose e he using exists_planeChart_of_hasPieceCoordinates h'
  let _ : ChartedSpace ℂ S :=
    { atlas := univ
      chartAt := fun z => (e z).symm
      mem_chart_source := fun z => he z
      chart_mem_atlas := fun _ => mem_univ _ }
  have := isConnected_iff_connectedSpace.1 (isConnected_of_hasPieceCoordinates h' hcon hoct)
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  intro p a b hab
  induction a using Quotient.inductionOn with
  | _ γ =>
    induction b using Quotient.inductionOn with
    | _ γ' =>
      have hpq : (γ.map continuous_subtype_val).Homotopic (γ'.map continuous_subtype_val) :=
        Quotient.exact hab
      let T : PathTransport g.space (FundamentalGroup g.space x₀) :=
        ⟨pathClass x₀, pathClass_trans x₀, pathClass_homotopic x₀⟩
      let TH : PathTransport S (FundamentalGroup.Concat S p) := UniversalCover.pathTransport p
      obtain ⟨Λ, hΛ⟩ := exists_polygonPotential hlift (joinedCorners_univ hlift hdisj) T TH
        (place x₀) (faceTranslation x₀) (fun t z z' δ => place_mul_pathClass x₀ δ)
        (fun f z hz => shift_gluedPoint x₀ hz) fun F hF₁ hF₂ => by
          obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := hD _ (fun ψ _ => F (ω.symm ψ))
            (fun ψ _ => by
              obtain ⟨c, rfl⟩ := ω.surjective ψ
              rw [← hω₁, ω.symm_apply_apply, ω.symm_apply_apply, hF₁])
            (fun ψ _ => by
              obtain ⟨c, rfl⟩ := ω.surjective ψ
              rw [← hω₂, ← hω₀, ← hω₀]
              simp only [ω.symm_apply_apply]
              exact hF₂ c)
          refine ⟨fun c => Q (ω c), fun c k => ?_, fun c k => ?_, fun c k => ?_⟩
          · show Q (ω (cornerSwap P c)) k = Q (ω c) k
            rw [hω₁]
            exact hQ₁ _ _
          · have := hQ₂ (ω c) k
            simp only [(hωf c).1, (hωf c).2] at this
            show Q (ω (glueEnd P univ c)) _ = Q (ω c) k
            rw [hω₂]
            exact this
          · have := hQ (ω c) k
            rw [← hω₀] at this
            simpa only [ω.symm_apply_apply] using this
      have key := fun δ : Path p p => follows_of_discMap T TH
        (ChartedSpace.semilocallySimplyConnected ℂ S) (discMap P)
        (fun y => (P.cover y).imp fun i ⟨w, hw, hy⟩ => ⟨⟨w, hw⟩, hy⟩) hΛ δ 1
      have heq : TH.toFun γ = TH.toFun γ' := by
        have h1 := key γ
        rw [T.map_homotopic hpq, key γ'] at h1
        exact (mul_left_cancel h1).symm
      simp only [TH, UniversalCover.pathTransport_apply] at heq
      let A := UniversalCover.anchor p p
      have h2 : (A.trans (Path.Homotopic.Quotient.mk γ)).trans A.symm =
          (A.trans (Path.Homotopic.Quotient.mk γ')).trans A.symm := by
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc]
        exact MulOpposite.op_injective heq
      have h3 := congrArg (fun c => A.symm.trans c)
        ((Path.Homotopic.Quotient.trans_right_cancel_iff _).1 h2)
      simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans] at h3
      exact h3

end NormalSurfaces.Haken
