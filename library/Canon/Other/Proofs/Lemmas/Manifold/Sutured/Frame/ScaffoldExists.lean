import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LevelShift
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Outside
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SmoothEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.BallScaffold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CollarScaffold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldOver
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldUnion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Topology.DisjointNeighbourhoods

/-!
# Scaffolds exist

In a simply connected oriented manifold a compact side in which spheres bound balls, with
connected outside, has a scaffold: the components of a side with injective edge are balls or
stages with connected edge, and a disc cut is undone. Over given disc cuts of the side the
scaffold is over stages in what these leave.

## Main results

* `Canon.Sutured.exists_scaffold_over`
* `Canon.Sutured.nonempty_scaffold`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A connected side with injective connected edge in which spheres bound balls has a scaffold
whose cores lie in any neighbourhood of the side, the sheet map being minus one outside. It has at
most one core, and then the side is a stage and the core an image of it. -/
private theorem exists_scaffold_of_connected (o : ManifoldOrientation (𝓡 3) N)
    (hh : Chartwise.IsCompactSide h) (hb : Chartwise.SpheresBoundBalls {x | 0 < h x})
    (hi : Chartwise.HasInjectiveEdge h) (hc : IsConnected {x | 0 ≤ h x})
    (hedge : IsConnected {x | h x = 0}) {U : Set N} (hU : IsOpen U)
    (hside : {x | 0 ≤ h x} ⊆ U) :
    ∃ S : Scaffold h, ((∀ i, {x | 0 ≤ S.core i x} ⊆ U) ∧ ∀ x ∉ U, S.disc x = -1) ∧ S.card ≤ 1 ∧
      ∀ i : Fin S.card, Chartwise.IsStage {x | 0 ≤ h x} h ∧
        ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, S.core i = h ∘ Φ.symm := by
  by_cases hsph : ∃ x₀, h x₀ = 0 ∧ Nonempty (connectedComponentIn {y | h y = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · obtain ⟨x₀, hx₀, hs⟩ := hsph
    obtain ⟨S, h0, h1⟩ := exists_scaffold_of_sphere hh hb hc hx₀ hs
    exact ⟨S, ⟨fun i => (Fin.cast h0 i).elim0, fun x _ => h1 x⟩, h0.le.trans zero_le_one,
      fun i => (Fin.cast h0 i).elim0⟩
  have hstage : Chartwise.IsStage {x | 0 ≤ h x} h :=
    ⟨hh, hc, subset_rfl, hb, fun f hf hO _ => ⟨f, hf, hO, fun _ _ => rfl⟩, hi, hedge.nonempty,
      fun x hx => ⟨fun q => hsph ⟨x, hx, ⟨q⟩⟩⟩⟩
  obtain ⟨g, hgn, hgz, ⟨m⟩⟩ := hh.exists_levelModel o
  have hgp : ∀ x, 0 < g x ↔ 0 < h x := fun x => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hgn]
    exact and_congr_right fun _ => ne_comm.trans ((not_congr (hgz x)).trans ne_comm)
  have hz : ∀ p, h (m.collar (p, 0)) = 0 := fun p => (hgz _).1 ((m.zero_iff p 0).2 rfl)
  have hedge' : {x | g x = 0} = {x | h x = 0} := Set.ext hgz
  have : ConnectedSpace {x | g x = 0} := isConnected_iff_connectedSpace.1 (hedge' ▸ hedge)
  have : ConnectedSpace m.surface.carrier :=
    m.zeroHomeomorph.symm.surjective.connectedSpace m.zeroHomeomorph.symm.continuous
  obtain ⟨u, v, -, hv, huX, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := m.surface.carrier)) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage m.isLocalDiffeomorph.contMDiff.continuous)
    (by rintro ⟨p, t⟩ ⟨-, rfl⟩; exact hside (hz p).ge)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  have hε : (0 : ℝ) < δ / 4 := by linarith
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (δ / 4) hε.ne')
  have hL : ∀ s, L s = s * (δ / 4) := fun s => by simp [L]
  let κ : m.surface.carrier × ℝ → N := fun z => m.collar (z.1, L z.2)
  have hκ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ κ := fun z =>
    (((Diffeomorph.refl (𝓡 2) m.surface.carrier ∞).prodCongr L.toDiffeomorph).isLocalDiffeomorph
      z).comp (K := 𝓡 3) (P := N) (m.isLocalDiffeomorph _)
  suffices hS : ∃ S : Scaffold h, ((∀ i, {x | 0 ≤ S.core i x} ⊆ U) ∧ ∀ x ∉ U, S.disc x = -1) ∧
      S.card = 1 ∧ ∀ i, ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, S.core i = h ∘ Φ.symm by
    obtain ⟨S, hS, hcard, himage⟩ := hS
    exact ⟨S, hS, hcard.le, fun i => ⟨hstage, himage i⟩⟩
  refine exists_scaffold_of_collar hκ (fun z w he => ?_) (fun p s => ?_) (fun p s => ?_)
    (fun x hx => ?_) hh hstage hside ?_
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (m.injective he)
    exact Prod.ext h1 (L.injective h2)
  · rw [← hgp, m.pos_iff, hL, mul_pos_iff_of_pos_right hε]
  · rw [← hgz, m.zero_iff, hL, mul_eq_zero, or_iff_left hε.ne']
  · obtain ⟨⟨p, t⟩, rfl⟩ := m.zeros_subset ((hgz x).2 hx)
    exact ⟨(p, L.symm t), by simp [κ]⟩
  · rintro _ ⟨⟨p, s⟩, ⟨-, hs⟩, rfl⟩
    refine huv ⟨huX (mem_univ p), hball ?_⟩
    have : |s| ≤ 2 := abs_le.2 hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hL, abs_mul, abs_of_pos hε]
    nlinarith

/-- In a simply connected manifold a compact side with injective edge, in which spheres bound
balls, with connected outside has a scaffold over stages. -/
private theorem exists_isOver_of_injective [SimplyConnectedSpace N]
    (o : ManifoldOrientation (𝓡 3) N) (hh : Chartwise.IsCompactSide h)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < h x}) (hi : Chartwise.HasInjectiveEdge h)
    (hout : IsPreconnected {x | h x < 0}) (hne : {x | 0 ≤ h x} ≠ univ) :
    ∃ (S : Scaffold h) (k : Fin S.card → N → ℝ), S.IsOver k := by
  classical
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := hh.locallyPathConnectedSpace
  set X := {x | 0 ≤ h x}
  have : CompactSpace X := isCompact_iff_compactSpace.1 hh.isCompact
  let ι := ConnectedComponents X
  have : Fintype ι := Fintype.ofFinite ι
  choose x hx using fun i : ι => ConnectedComponents.surjective_coe i
  let P : ι → Set N := fun i => connectedComponentIn X (x i)
  have hmem : ∀ {i y}, y ∈ P i → ∀ hy : y ∈ X, (ConnectedComponents.mk ⟨y, hy⟩ : ι) = i :=
    fun {i y} hyP hy => by
      rw [← hx i, ConnectedComponents.coe_eq_coe']
      have : y ∈ connectedComponentIn X (x i) := hyP
      rw [connectedComponentIn_eq_image (x i).2] at this
      obtain ⟨z, hz, hzy⟩ := this
      rwa [show z = ⟨y, hy⟩ from Subtype.ext hzy] at hz
  choose k hk hkV' hkside hkpos hkzero using fun i : ι =>
    hh.exists_component_eqOn (x := (x i : N)) (x i).2
  choose V hkV using hkV'
  have hPK : ∀ i, IsCompact (P i) := fun i => by
    show IsCompact (connectedComponentIn X (x i))
    rw [← hkside i]
    exact (hk i).isCompact
  obtain ⟨W, hW, hWd⟩ := exists_pairwise_disjoint_open hPK fun i j hij =>
    disjoint_left.2 fun y hyi hyj => hij
      ((hmem hyi (connectedComponentIn_subset _ _ hyi)).symm.trans (hmem hyj _))
  let U : ι → Set N := fun i => W i ∩ V i
  have hU : ∀ i, IsOpen (U i) := fun i => (hW i).1.inter (hkV i).1
  have hsideU : ∀ i, {y | 0 ≤ k i y} ⊆ U i := fun i =>
    (hkside i).le.trans (subset_inter (hW i).2 (hkV i).2.1)
  have hS : ∀ i, ∃ S : Scaffold (k i),
      ((∀ j, {y | 0 ≤ S.core j y} ⊆ U i) ∧ ∀ y ∉ U i, S.disc y = -1) ∧ S.card ≤ 1 ∧
        ∀ j : Fin S.card, Chartwise.IsStage {y | 0 ≤ k i y} (k i) ∧
          ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, S.core j = k i ∘ Φ.symm := fun i => by
    refine exists_scaffold_of_connected o (hk i) ((hkpos i).symm ▸ hb.component ⟨_, rfl⟩)
      (hi.component ⟨_, rfl⟩ (hkside i) (hkzero i)) ?_ ?_ (hU i) (hsideU i)
    · rw [hkside i]
      exact ⟨⟨x i, mem_connectedComponentIn (x i).2⟩, isPreconnected_connectedComponentIn⟩
    · rw [hkzero i]
      exact hh.isConnected_edge_component hne hout (x i).2
  choose S hSU hcard hcore using hS
  obtain ⟨T, g₀, hg₀, hT⟩ := Scaffold.exists_of_parts hU
    (fun i j hij => (hWd hij).mono inter_subset_left inter_subset_left) hsideU
    (fun i => (hkV i).2.2.mono inter_subset_right)
    (fun y hy => mem_iUnion.2 ⟨ConnectedComponents.mk ⟨y, hy⟩, hsideU _ ((hkside _).ge (by
      rw [connectedComponentIn_eq_image (x _).2]
      exact ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe'.1 (hx _).symm, rfl⟩))⟩)
    S (fun i => (hSU i).1) fun i => (hSU i).2
  let idx : Fin T.card → ι := fun m => (g₀ m).1
  have hidx : Injective idx := fun m m' hm => hg₀ (by
    generalize ha : g₀ m = a, hb' : g₀ m' = b at *
    obtain ⟨i, l⟩ := a
    obtain ⟨j, l'⟩ := b
    obtain rfl : i = j := by simpa [idx, ha, hb'] using hm
    have := Fin.subsingleton_iff_le_one.2 (hcard i)
    rw [Subsingleton.elim l l'])
  have hPX : ∀ a, P a ⊆ X := fun a => connectedComponentIn_subset _ _
  refine ⟨T, k ∘ idx, fun m => (hcore _ (g₀ m).2).1,
    fun m m' hm => ?_, fun m => (hkside _).le.trans (hPX _), fun m => ?_,
    fun m => (hcore _ (g₀ m).2).2.imp fun Φ hΦ => (hT m).trans hΦ, fun g hg => ?_⟩
  · show Disjoint {y | 0 ≤ k (idx m) y} {y | 0 ≤ k (idx m') y}
    rw [hkside, hkside]
    exact disjoint_left.2 fun y hy hy' =>
      hidx.ne hm ((hmem hy (hPX _ hy)).symm.trans (hmem hy' _))
  · show Chartwise.DiscsRetreat X {y | 0 ≤ k (idx m) y}
    rw [hkside]
    exact (show Chartwise.DiscsRetreat X X from fun f hf hfO _ =>
      ⟨f, hf, hfO, fun _ _ => rfl⟩).component ⟨_, rfl⟩
  -- the maps of the components glued
  let g' : ι → N → Circle := Function.extend idx g fun _ _ => 1
  let G : N → Circle := fun y =>
    if hy : y ∈ X then g' (ConnectedComponents.mk ⟨y, hy⟩) y else 1
  have hG : ∀ a, EqOn G (g' a) (P a) := fun a y hy => by
    simp only [G, dif_pos (hPX a hy), hmem hy (hPX a hy)]
  refine ⟨G, ?_, fun m => ⟨fun _ => 0, continuousOn_const, fun y hy => ?_⟩⟩
  · refine ((locallyFinite_of_finite P).continuousOn_iUnion (fun a => (hPK a).isClosed)
      fun a => ?_).mono fun y hy => mem_iUnion.2 ⟨ConnectedComponents.mk ⟨y, hy⟩, ?_⟩
    · refine ContinuousOn.congr ?_ (hG a)
      by_cases ha : ∃ m, idx m = a
      · obtain ⟨m, rfl⟩ := ha
        rw [show g' (idx m) = g m from hidx.extend_apply g _ m]
        exact (hg m).mono (hkside _).ge
      · rw [show g' a = fun _ => 1 from Function.extend_apply' g _ a ha]
        exact continuousOn_const
    · show y ∈ connectedComponentIn X _
      rw [connectedComponentIn_eq_image (x _).2]
      exact ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe'.1 (hx _).symm, rfl⟩
  · show Circle.exp 0 = G y / g m y
    rw [hG (idx m) ((hkside _).le hy), show g' (idx m) = g m from hidx.extend_apply g _ m,
      Circle.exp_zero, div_self']

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A cut of a shifted side keeps the outside connected and not empty. -/
private theorem outside_of_cut {ε τ : ℝ} (hε : 0 < ε) {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    {h₁ : N → ℝ} {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΦ : ∀ x, (0 < h (Φ x) ↔ 0 < h x - ε) ∧ (h (Φ x) = 0 ↔ h x - ε = 0))
    (he : Chartwise.IsMeridianChart (fun x => h x - ε) e)
    (hc : Chartwise.IsHandleCut (fun x => h x - ε) e τ h₁) (hout : IsPreconnected {x | h x < 0})
    (hne : ∃ b, h b < 0) : IsPreconnected {x | h₁ x < 0} ∧ ∃ b, h₁ b < 0 := by
  obtain ⟨b, hb⟩ := hne
  have hneg : {x | h x - ε < 0} = Φ.symm '' {x | h x < 0} := by
    have hiff : ∀ x, h (Φ x) < 0 ↔ h x - ε < 0 := fun x => by
      rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, (hΦ x).1, (hΦ x).2,
        @eq_comm _ (0 : ℝ)]
    ext x
    exact ⟨fun hx => ⟨Φ x, (hiff x).2 hx, Φ.symm_apply_apply x⟩,
      by rintro ⟨y, hy, rfl⟩; exact (hiff _).1 (by simpa using hy)⟩
  have hbε : h b - ε < 0 := by linarith
  exact ⟨hc.isPreconnected_neg he hbε (hneg ▸ hout.image _ Φ.symm.continuous.continuousOn),
    b, not_le.1 fun hle => hbε.not_ge (hc.nonneg_of_nonneg he hle)⟩

variable [SimplyConnectedSpace N]

/-- In a simply connected oriented manifold a compact side in which spheres bound balls, with
connected nonempty outside, has a scaffold over stages. -/
private theorem exists_isOver (o : ManifoldOrientation (𝓡 3) N) (hh : Chartwise.IsCompactSide h)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < h x}) (hout : IsPreconnected {x | h x < 0})
    (hne : ∃ b, h b < 0) : ∃ (S : Scaffold h) (k : Fin S.card → N → ℝ), S.IsOver k := by
  refine Chartwise.IsCompactSide.induction_disc
    (Q := fun h : N → ℝ => IsPreconnected {x | h x < 0} → (∃ b, h b < 0) →
      ∃ (S : Scaffold h) (k : Fin S.card → N → ℝ), S.IsOver k)
    (R := fun h ε => Chartwise.IsShrinkHeight h ε ∧ ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      ∀ x, (0 < h (Φ x) ↔ 0 < h x - ε) ∧ (h (Φ x) = 0 ↔ h x - ε = 0))
    (fun h hh => ?_)
    (fun h hh hb hi hout ⟨b, hb'⟩ => exists_isOver_of_injective o hh hb hi hout
      fun hu => hb'.not_ge (hu.ge (mem_univ b))) ?_ hh hb hout hne
  · obtain ⟨δ, hδ, hΦ⟩ := hh.exists_diffeomorph_sub
    obtain ⟨δ', hδ', hs⟩ := hh.exists_shrink
    exact ⟨min δ δ', lt_min hδ hδ', fun ε h0 hle =>
      ⟨hs ε h0 (hle.trans (min_le_right _ _)), hΦ ε h0 (hle.trans (min_le_left _ _))⟩⟩
  intro h ε e τ h₁ hh _ hε ⟨hs, Φ, hΦ⟩ hhε _ he _ hc hb₁ ih hout hne
  obtain ⟨hout₁, hne₁⟩ := outside_of_cut hε hΦ he hc hout hne
  obtain ⟨S₁, k, ho⟩ := ih hout₁ hne₁
  obtain ⟨S, idx, hS⟩ := ho.exists_of_cut hh hε hs hΦ hhε he hc hb₁
  exact ⟨S, k ∘ idx, hS⟩

/-- Over disc cuts of a side there is a scaffold over stages in what they leave. -/
theorem exists_scaffold_over (o : ManifoldOrientation (𝓡 3) N) {l : N → ℝ}
    (hh : Chartwise.IsCompactSide h) (hb : Chartwise.SpheresBoundBalls {x | 0 < h x})
    (hout : IsPreconnected {x | h x < 0}) (hne : ∃ b, h b < 0)
    (hcuts : Relation.ReflTransGen Chartwise.IsDiscCut h l) :
    ∃ (S : Scaffold h) (k : Fin S.card → N → ℝ), S.IsOver k ∧
      ∀ i, {x | 0 ≤ k i x} ⊆ {x | 0 ≤ l x} := by
  induction hcuts using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨S, k, ho⟩ := exists_isOver o hh hb hout hne
    exact ⟨S, k, ho, ho.subset⟩
  | @head h h₁ hcut _ ih =>
    obtain ⟨ε, e, τ, hε, hs, ⟨Φ, hΦ⟩, hhε, he, hc⟩ := hcut
    obtain ⟨hout₁, hne₁⟩ := outside_of_cut hε hΦ he hc hout hne
    have hbε : Chartwise.SpheresBoundBalls {x | 0 < h x - ε} := by
      convert hb.image Φ.symm using 1
      ext x
      exact ⟨fun hx => ⟨Φ x, (hΦ x).1.2 hx, Φ.symm_apply_apply x⟩,
        by rintro ⟨y, hy, rfl⟩; exact (hΦ _).1.1 (by simpa using hy)⟩
    have hb₁ := hc.spheresBoundBalls he hbε
    obtain ⟨S₁, k, ho, hl⟩ := ih (hc.isCompactSide he hhε) hb₁ hout₁ hne₁
    obtain ⟨S, idx, hS⟩ := ho.exists_of_cut hh hε hs hΦ hhε he hc hb₁
    exact ⟨S, k ∘ idx, hS, fun i => hl (idx i)⟩

/-- In a simply connected oriented manifold a compact side in which spheres bound balls, with
connected nonempty outside, has a scaffold. -/
theorem nonempty_scaffold (o : ManifoldOrientation (𝓡 3) N)
    (hh : Chartwise.IsCompactSide h) (hb : Chartwise.SpheresBoundBalls {x | 0 < h x})
    (hout : IsPreconnected {x | h x < 0}) (hne : ∃ b, h b < 0) : Nonempty (Scaffold h) :=
  let ⟨S, _⟩ := exists_scaffold_over o hh hb hout hne .refl
  ⟨S⟩

end Canon.Sutured

end
