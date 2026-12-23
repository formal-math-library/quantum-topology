import Canon.Other.Proofs.Lemmas.Manifold.CollapsedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# The components of the edge of a filling

The edge of a filling is the core of the bands that the caps replace, moved by the diffeomorphism,
with the caps. So over each component of the edge of the piece off the filled sutures there is one
of the filling, of Euler characteristic greater by the number of sides of filled sutures there.

## Main results

* `Canon.Sutured.IsFilling.exists_caps`
* `Canon.Sutured.IsFilling.exists_cappedComponent`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- The bands that the caps replace, and the caps, one on each side. -/
theorem IsFilling.exists_caps (hQ : IsFilling ι γ P Q) :
    ∃ (b : P.filledCircles → Circle × ℝ → N) (cap : P.filledCircles × Bool → ℂ → M),
      P.IsBands b ∧
      (∀ p, ContinuousOn (cap p) (closedBall 0 1) ∧ InjOn (cap p) (closedBall 0 1) ∧
        MapsTo (cap p) (ball 0 1) Q.edge ∧
        cap p '' sphere 0 1 = ι '' (b p.1 '' (univ ×ˢ {Piece.sideSign p.2}))) ∧
      (Pairwise fun p q => Disjoint (cap p '' ball 0 1) (cap q '' ball 0 1)) ∧
      (∀ y ∈ P.bandCore b, ι y ∈ Q.edge ∧ ∀ p, ι y ∉ cap p '' ball 0 1) ∧
      ∀ y ∈ Q.edge, y ∈ ι '' P.bandCore b ∨ ∃ p, y ∈ cap p '' ball 0 1 := by
  obtain ⟨e, η, c, fp, fm, k, hloc, hconst, hdisj, -, hkeep, hQe, -⟩ := hQ.exists_handles
  choose r hr hrC using fun C : P.filledCircles => C.2
  have hrep : ∀ {x} (hx : x ∈ P.filled), c x = c (r ⟨_, mem_image_of_mem _ hx⟩) ∧
      fp x = fp (r ⟨_, mem_image_of_mem _ hx⟩) ∧
      fm x = fm (r ⟨_, mem_image_of_mem _ hx⟩) :=
    fun {x} hx => by
      have h := hconst _ (hr ⟨_, mem_image_of_mem _ hx⟩) x
        (by rw [hrC]; exact mem_connectedComponentIn hx)
      exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hne : ∀ {C D}, C ≠ D → r D ∉ connectedComponentIn P.filled (r C) :=
    fun {C D} hCD hm =>
    hCD (Subtype.ext (by rw [← hrC C, ← hrC D]; exact connectedComponentIn_eq hm))
  have h12 : (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 ⊆ univ ×ˢ Icc (-2) 2 :=
    prod_mono_right (Icc_subset_Icc (by norm_num) one_le_two)
  let b : P.filledCircles → Circle × ℝ → N := fun C => c (r C)
  have hcaps := fun C => (hloc _ (hr C)).2.1
  let cap : P.filledCircles × Bool → ℂ → M := fun p => cond p.2 (fp (r p.1)) (fm (r p.1))
  have hball : ∀ (C : P.filledCircles) (σ : Bool), cap (C, σ) '' ball 0 1 ⊆
      fp (r C) '' ball 0 1 ∪ fm (r C) '' ball 0 1 := fun C σ => by
    cases σ
    exacts [subset_union_right, subset_union_left]
  refine ⟨b, cap, ?_, fun p => ?_, fun p q hpq => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine ⟨fun C => (hcaps C).continuousOn.mono h12, fun C => (hcaps C).injOn.mono h12,
      fun C => (hcaps C).mapsTo.mono h12 subset_rfl, fun C => (hcaps C).zero.trans (hrC C),
      fun C z t ht => ((hcaps C).sign z t (h12 (show (z, t) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1
        from ⟨trivial, ht⟩)).2).1,
      fun C D hCD => ((hdisj _ (hr C) _ (hr D) (hne hCD)).2.1).mono (image_mono h12)
        (image_mono h12), fun C => ?_⟩
    -- the smaller band is open in the open band
    set T := (univ : Set Circle) ×ˢ Icc (-2 : ℝ) 2
    have hT : IsCompact (T \ univ ×ˢ Ioo (-1) 1) :=
      (isCompact_univ.prod isCompact_Icc).diff (isOpen_univ.prod isOpen_Ioo)
    have hcl : IsClosed (c (r C) '' (T \ univ ×ˢ Ioo (-1) 1)) :=
      (hT.image_of_continuousOn ((hcaps C).continuousOn.mono sdiff_subset)).isClosed
    have heq : ((↑) ⁻¹' (c (r C) '' (univ ×ˢ Ioo (-1) 1)) : Set P.edge) =
        (↑) ⁻¹' (c (r C) '' (univ ×ˢ Ioo (-2) 2)) ∩
          ((↑) ⁻¹' (c (r C) '' (T \ univ ×ˢ Ioo (-1) 1)))ᶜ := by
      have h2 : (univ : Set Circle) ×ˢ Ioo (-2 : ℝ) 2 ⊆ T :=
        prod_mono_right Ioo_subset_Icc_self
      have h1 : (univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1 ⊆ univ ×ˢ Ioo (-2) 2 :=
        prod_mono_right (Ioo_subset_Ioo (by norm_num) one_le_two)
      ext x
      constructor
      · rintro ⟨p, hp, hpx⟩
        refine ⟨⟨p, h1 hp, hpx⟩, fun ⟨q, hq, hqx⟩ => hq.2 ?_⟩
        rwa [(hcaps C).injOn hq.1 (h2 (h1 hp)) (hqx.trans hpx.symm)]
      · rintro ⟨⟨p, hp, hpx⟩, hx⟩
        exact ⟨p, by_contra fun h => hx ⟨p, ⟨h2 hp, h⟩, hpx⟩, hpx⟩
    rw [heq]
    exact (hcaps C).isOpen.inter (hcl.preimage continuous_subtype_val).isOpen_compl
  · obtain ⟨C, σ⟩ := p
    cases σ
    · have h := (hcaps C).cap_neg
      exact ⟨h.1, h.2.1, fun w hw => (h.2.2.1 hw).1, h.2.2.2⟩
    · have h := (hcaps C).cap_pos
      exact ⟨h.1, h.2.1, fun w hw => (h.2.2.1 hw).1, h.2.2.2⟩
  · obtain ⟨C, σ⟩ := p
    obtain ⟨D, τ⟩ := q
    rcases eq_or_ne C D with rfl | hCD
    · refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
      have hp : ∀ u ∈ ball (0 : ℂ) 1, 0 < Q.sign (fp (r C) u) :=
        fun u hu => ((hcaps C).cap_pos.2.2.1 hu).2
      have hm : ∀ u ∈ ball (0 : ℂ) 1, Q.sign (fm (r C) u) < 0 :=
        fun u hu => ((hcaps C).cap_neg.2.2.1 hu).2
      cases σ <;> cases τ <;> simp only [cap, cond] at hvw
      · exact hpq rfl
      · linarith [hp v hv, hm w hw, congrArg Q.sign hvw]
      · linarith [hp w hw, hm v hv, congrArg Q.sign hvw]
      · exact hpq rfl
    · exact ((hdisj _ (hr C) _ (hr D) (hne hCD)).2.2.1).mono (hball C σ) (hball D τ)
  · have h := hkeep y hy.1 fun x hx hyx => hy.2 (mem_iUnion.2
      ⟨⟨_, mem_image_of_mem _ hx⟩, by rwa [(hrep hx).1] at hyx⟩)
    exact ⟨h.1, fun p hp => h.2 _ (hr p.1) (hball p.1 p.2 hp)⟩
  · rcases hQe y hy with ⟨z, hz, hzy, hzc⟩ | ⟨x, hx, hyx⟩
    · refine Or.inl ⟨z, ⟨hz, fun hU => ?_⟩, hzy⟩
      obtain ⟨C, hC⟩ := mem_iUnion.1 hU
      exact hzc _ (hr C) hC
    · refine Or.inr ?_
      rw [(hrep hx).2.1, (hrep hx).2.2] at hyx
      rcases hyx with h | h
      exacts [⟨(_, true), h⟩, ⟨(_, false), h⟩]

variable [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M]

/-- Over a component of the edge off the filled sutures there is a component of the edge of the
filling of Euler characteristic greater by the number of sides there. -/
theorem IsFilling.exists_cappedComponent (hQ : IsFilling ι γ P Q)
    (o : ManifoldOrientation (𝓡 3) M) {y : N} (hy : y ∈ P.edge \ P.filled) :
    ∃ (b : P.filledCircles → Circle × ℝ → N) (x : M), P.IsBands b ∧ x ∈ Q.edge ∧
      eulerCharacteristic ↥(P.offFilled y ∩ P.bandCore b) + (P.bandSides b y).ncard =
        eulerCharacteristic ↥(connectedComponentIn Q.edge x) := by
  classical
  obtain ⟨b, cap, hb, hcap, hcd, hcore, hQe⟩ := hQ.exists_caps
  have := P.finite_filledCircles.to_subtype
  set C₀ := P.offFilled y ∩ P.bandCore b
  set J := P.bandSides b y
  have hC₀ : IsCompact C₀ := hb.isCompact_inter
  obtain ⟨y₀, hy₀⟩ := (hb.isConnected_inter hy).nonempty
  obtain ⟨U, -, hPU, hιe, -, -⟩ := hQ.exists_nhds
  have hιc : ContinuousOn ι P.side :=
    (continuousOn_iff_continuous_domRestrict.2 hιe.continuous).mono hPU
  have hιi : InjOn ι P.side := fun a ha b hb hab =>
    congrArg Subtype.val (hιe.injective (a₁ := ⟨a, hPU ha⟩) (a₂ := ⟨b, hPU hb⟩) hab)
  have hes : P.edge ⊆ P.side := fun z (hz : P.height z = 0) => hz.ge
  have hcs : P.bandCore b ⊆ P.side := fun z hz => hes hz.1
  have hrim : ∀ (p : P.filledCircles × Bool) (z : Circle),
      b p.1 (z, Piece.sideSign p.2) ∈ P.bandCore b := fun p z => by
    refine ⟨hb.mapsTo p.1 ⟨trivial, Piece.sideSign_mem p.2⟩, fun hU => ?_⟩
    obtain ⟨D, ⟨w, u⟩, ⟨-, hu⟩, hwu⟩ := mem_iUnion.1 hU
    obtain rfl : D = p.1 := by_contra fun hne => disjoint_left.1 (hb.disjoint hne)
      ⟨_, ⟨trivial, Ioo_subset_Icc_self hu⟩, rfl⟩
      ⟨_, ⟨trivial, Piece.sideSign_mem p.2⟩, hwu.symm⟩
    obtain rfl : u = Piece.sideSign p.2 := (Prod.ext_iff.1 (hb.injOn _
      ⟨trivial, Ioo_subset_Icc_self hu⟩ ⟨trivial, Piece.sideSign_mem p.2⟩ hwu)).2
    rcases p with ⟨C', _ | _⟩ <;> simp [Piece.sideSign] at hu
  -- the closed caps and their rims
  set K : P.filledCircles × Bool → Set M := fun p => cap p '' closedBall 0 1
  have hK : ∀ p, IsCompact (K p) := fun p =>
    (isCompact_closedBall _ _).image_of_continuousOn (hcap p).1
  have hsph : ∀ p w, w ∈ sphere (0 : ℂ) 1 → ∃ z : Circle,
      cap p w = ι (b p.1 (z, Piece.sideSign p.2)) := fun p w hw => by
    obtain ⟨_, ⟨⟨z, t⟩, ⟨-, rfl : t = _⟩, rfl⟩, hz⟩ :=
      (hcap p).2.2.2.subset (mem_image_of_mem _ hw)
    exact ⟨z, hz.symm⟩
  have hKJ : ∀ p w, w ∈ sphere (0 : ℂ) 1 → (cap p w ∈ ι '' C₀ ↔ p ∈ J) :=
    fun p w hw => by
    obtain ⟨z, hz⟩ := hsph p w hw
    rw [hz, hιi.mem_image_iff (inter_subset_right.trans hcs) (hcs (hrim p z))]
    exact ⟨fun h => hb.half_mem_one.1 h.1, fun h => ⟨hb.half_mem_one.2 h, hrim p z⟩⟩
  have hnot : ∀ p, ∀ w ∈ ball (0 : ℂ) 1, cap p w ∉ ι '' P.bandCore b := fun p w hw => by
    rintro ⟨z, hz, he⟩
    exact (hcore z hz).2 p ⟨w, hw, he.symm⟩
  have hKK : ∀ p q, p ≠ q → ∀ z ∈ K p, z ∈ K q → z ∈ ι '' P.bandCore b := by
    rintro p q hpq _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
    rw [← ball_union_sphere] at hw hv
    rcases hw with hw | hw
    · rcases hv with hv | hv
      · exact absurd ⟨v, hv, hvw⟩ (disjoint_left.1 (hcd hpq) ⟨w, hw, rfl⟩)
      · obtain ⟨z, hz⟩ := hsph q v hv
        exact ⟨_, hrim q z, (hz.symm.trans hvw :)⟩
    · obtain ⟨z, hz⟩ := hsph p w hw
      exact ⟨_, hrim p z, hz.symm⟩
  set R : Set M := ι '' (P.bandCore b \ P.offFilled y) ∪ ⋃ p ∈ Jᶜ, K p
  have hR : IsClosed R := (hb.isCompact_sdiff.image_of_continuousOn
    (hιc.mono (sdiff_subset.trans hcs))).isClosed.union
      ((Set.toFinite _).isClosed_biUnion fun p _ => (hK p).isClosed)
  set E : Set M := ι '' C₀ ∪ ⋃ p ∈ J, K p
  have hE : IsCompact E :=
    (hC₀.image_of_continuousOn (hιc.mono (inter_subset_right.trans hcs))).union
    ((Set.toFinite _).isCompact_biUnion fun p _ => hK p)
  have hKE : ∀ p, K p ⊆ Q.edge := fun p => by
    rintro _ ⟨w, hw, rfl⟩
    rw [← ball_union_sphere] at hw
    rcases hw with hw | hw
    · exact (hcap p).2.2.1 hw
    · obtain ⟨z, hz⟩ := hsph p w hw
      exact hz ▸ (hcore _ (hrim p z)).1
  have hEsub : E ⊆ Q.edge := union_subset
    (image_subset_iff.2 fun z hz => (hcore z hz.2).1) (iUnion₂_subset fun p _ => hKE p)
  have hER : Q.edge ⊆ E ∪ R := fun z hz => by
    rcases hQe z hz with ⟨w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩
    · by_cases hwy : w ∈ P.offFilled y
      · exact Or.inl (Or.inl ⟨w, ⟨hwy, hw⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨w, ⟨hw, hwy⟩, rfl⟩)
    · by_cases hp : p ∈ J
      · exact Or.inl (Or.inr (mem_biUnion hp ⟨w, ball_subset_closedBall hw, rfl⟩))
      · exact Or.inr (Or.inr (mem_biUnion hp ⟨w, ball_subset_closedBall hw, rfl⟩))
  have hKC : ∀ p, ∀ z ∈ K p, z ∈ ι '' P.bandCore b → ∃ w ∈ sphere (0 : ℂ) 1,
      cap p w = z := by
    rintro p _ ⟨w, hw, rfl⟩ hzc
    rw [← ball_union_sphere] at hw
    exact hw.elim (fun h => absurd hzc (hnot p w h)) fun h => ⟨w, h, rfl⟩
  have hdis : ∀ z ∈ E, z ∉ R := by
    have hin : ∀ z ∈ E, z ∈ ι '' P.bandCore b → z ∈ ι '' C₀ := fun z hz hzc => by
      refine hz.elim id fun h => ?_
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 h
      obtain ⟨w, hw, rfl⟩ := hKC p z hzp hzc
      exact (hKJ p w hw).2 hp
    intro z hz hzR
    rcases hzR with ⟨v, hv, rfl⟩ | h
    · obtain ⟨u, hu, huv⟩ := hin _ hz ⟨v, hv.1, rfl⟩
      exact hv.2 (hιi (hcs hu.2) (hcs hv.1) huv ▸ hu.1)
    · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 h
      have hzc : z ∈ ι '' P.bandCore b := by
        rcases hz with hz | hz
        · exact image_mono inter_subset_right hz
        · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
          exact hKK p q (fun h => hq (h ▸ hp)) z hzp hzq
      obtain ⟨w, hw, rfl⟩ := hKC q z hzq hzc
      exact hq ((hKJ q w hw).1 (hin _ hz hzc))
  have hx₀ : ι y₀ ∈ E := Or.inl ⟨y₀, hy₀, rfl⟩
  have hC₀c : IsPreconnected (ι '' C₀) :=
    (hb.isConnected_inter hy).isPreconnected.image _ (hιc.mono (inter_subset_right.trans hcs))
  have hEc : IsPreconnected E := by
    refine isPreconnected_of_forall (ι y₀) fun z hz => ?_
    rcases hz with hz | hz
    · exact ⟨ι '' C₀, subset_union_left, ⟨y₀, hy₀, rfl⟩, hz, hC₀c⟩
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
      have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
      exact ⟨ι '' C₀ ∪ K p, union_subset_union_right _ (subset_biUnion_of_mem (u := K) hp),
        Or.inl ⟨y₀, hy₀, rfl⟩, Or.inr hzp, hC₀c.union (cap p 1) ((hKJ p 1 h1).2 hp)
          ⟨1, sphere_subset_closedBall h1, rfl⟩
          ((convex_closedBall 0 1).isPreconnected.image _ (hcap p).1)⟩
  have hcomp : connectedComponentIn Q.edge (ι y₀) = E := by
    refine Subset.antisymm ?_ (hEc.subset_connectedComponentIn hx₀ hEsub)
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      E R hE.isClosed hR ((connectedComponentIn_subset _ _).trans hER) ?_).resolve_right fun h =>
        hdis _ hx₀ (h (mem_connectedComponentIn (hEsub hx₀))))
    exact eq_empty_of_forall_notMem fun z hz => hdis z hz.2.1 hz.2.2
  refine ⟨b, ι y₀, hb, hEsub hx₀, ?_⟩
  obtain ⟨g, hgE, -⟩ := Q.isCompactSide.exists_genus_component o (hEsub hx₀)
  have hE2 : HasEulerChar E (2 - 2 * (g : ℤ)) := hgE.of_homeomorph (Homeomorph.setCongr hcomp)
  rw [hcomp, hE2.eulerCharacteristic_eq]
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE
  have : Fintype J := Fintype.ofFinite J
  have hKE' : ∀ p : J, ∀ w ∈ closedBall (0 : ℂ) 1, cap p w ∈ E := fun p w hw =>
    Or.inr (mem_biUnion p.2 ⟨w, hw, rfl⟩)
  -- the open caps
  let f : ∀ p : J, closedBall (0 : ℂ) 1 → E := fun p w => ⟨cap p w, hKE' p w w.2⟩
  have hf : ∀ p, IsClosedEmbedding (f p) := fun p =>
    Continuous.isClosedEmbedding (((hcap p).1.comp_continuous continuous_subtype_val
      Subtype.coe_prop).subtype_mk _) fun w v h =>
        Subtype.ext ((hcap p).2.1 w.2 v.2 (congrArg Subtype.val h))
  set W : J → Set E := fun p => Subtype.val ⁻¹' (cap p '' ball 0 1)
  have hW : ∀ p, IsOpen (W p) := fun p => by
    have h : W p = (Subtype.val ⁻¹' (ι '' C₀ ∪ ⋃ q ∈ J \ {p.1}, K q) : Set E)ᶜ := by
      ext ⟨z, hz⟩
      refine ⟨?_, fun h => ?_⟩
      · rintro ⟨w, hw, hwz : cap p w = z⟩ (h | h)
        · exact hnot p w hw (hwz.symm ▸ image_mono inter_subset_right h)
        · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (h : z ∈ _)
          exact hnot p w hw (hwz.symm ▸ hKK q p hq.2 z hzq
            ⟨w, ball_subset_closedBall hw, hwz⟩)
      · rcases hz with hz | hz
        · exact absurd (Or.inl hz) h
        · obtain ⟨q, hq, w, hw, rfl⟩ := mem_iUnion₂.1 hz
          by_cases hqp : q = p.1
          · subst hqp
            rw [← ball_union_sphere] at hw
            exact hw.elim (fun h' => ⟨w, h', rfl⟩) fun h' =>
              absurd (Or.inl ((hKJ _ w h').2 hq)) h
          · exact absurd h (not_not.2
              (Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, hqp⟩, w, hw, rfl⟩)))
    rw [h]
    refine (IsClosed.preimage continuous_subtype_val ?_).isOpen_compl
    exact (hC₀.image_of_continuousOn (hιc.mono (inter_subset_right.trans hcs))).isClosed.union
      ((Set.toFinite _).isClosed_biUnion fun q _ => (hK q).isClosed)
  have hWd : Pairwise fun p q => Disjoint (W p) (W q) := fun p q h =>
    (hcd fun he => h (Subtype.ext he)).preimage _
  -- the edge without the centres of the caps
  set U : Set E := {z | ∀ p : J, z.1 ≠ cap p 0}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_ne.preimage continuous_subtype_val
  have hfU : ∀ p w, f p w ∈ U ↔ (w : ℂ) ≠ 0 := fun p w => by
    refine ⟨fun h h0 => h p (by rw [← h0]), fun h q hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      exact h ((hcap q).2.1 w.2 (mem_closedBall_self zero_le_one) hq)
    · exact hnot q 0 (mem_ball_self one_pos) (hq ▸ hKK p q (fun he => hqp (Subtype.ext he.symm))
        _ ⟨w, w.2, rfl⟩ ⟨0, mem_closedBall_self zero_le_one, hq.symm⟩)
  have he : ∀ p, ∃ e : ball (0 : ℂ) 1 ≃ₜ W p, ∀ w, (e w).1 ∈ U ↔ (w : ℂ) ≠ 0 :=
    fun p => by
    have hg : IsEmbedding (f p ∘ inclusion ball_subset_closedBall) :=
      (hf p).isEmbedding.comp (IsEmbedding.inclusion ball_subset_closedBall)
    have hr : range (f p ∘ inclusion ball_subset_closedBall) = W p :=
      Set.ext fun z => ⟨fun ⟨w, hw⟩ => ⟨w, w.2, congrArg Subtype.val hw⟩,
        fun ⟨w, hw, hwz⟩ => ⟨⟨w, hw⟩, Subtype.ext hwz⟩⟩
    exact ⟨hg.toHomeomorph.trans (Homeomorph.setCongr hr), fun w => hfU p _⟩
  have hdisc : ∀ p, HasEulerChar (W p) 1 := fun p => by
    obtain ⟨e, -⟩ := he p
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact hasEulerChar_of_contractible.of_homeomorph e
  have hring : ∀ p, HasEulerChar ↥(W p ∩ U) 0 := fun p => by
    obtain ⟨e, he⟩ := he p
    obtain ⟨h⟩ := nonempty_homotopyEquiv_punctured_ball
    have hcirc : HasEulerChar ↥(sphere (0 : ℂ) 1) 0 := hasEulerChar_circle
    exact (hcirc.of_homotopyEquiv h.symm).of_homeomorph
      { toFun := fun w => ⟨e ⟨w, w.2.1⟩, (e ⟨w, w.2.1⟩).2, (he _).2 w.2.2⟩
        invFun := fun z => ⟨e.symm ⟨z, z.2.1⟩, (e.symm ⟨z, z.2.1⟩).2,
          (he _).1 (by simpa using z.2.2)⟩
        left_inv := fun w => by simp
        right_inv := fun z => by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  have hcaps := HasEulerChar.iUnion_finset W hW hWd hdisc Finset.univ
  have hrings := HasEulerChar.iUnion_finset (fun p => W p ∩ U) (fun p => (hW p).inter hU)
    (fun p q h => (hWd h).mono inter_subset_left inter_subset_left) hring Finset.univ
  have hcover : U ∪ ⋃ p ∈ Finset.univ, W p = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ U
    · exact Or.inl hz
    · obtain ⟨p, hp⟩ := not_forall.1 hz
      exact Or.inr (mem_iUnion₂.2 ⟨p, Finset.mem_univ p, 0, mem_ball_self one_pos,
        (not_not.1 hp).symm⟩)
  have hVo : IsOpen (⋃ p ∈ Finset.univ, W p) := isOpen_biUnion fun p _ => hW p
  have hUV : HasEulerChar ↥(U ∩ ⋃ p ∈ Finset.univ, W p) 0 := by
    simpa using hrings.of_homeomorph (Homeomorph.setCongr
      (show (⋃ p ∈ Finset.univ, W p ∩ U) = U ∩ ⋃ p ∈ Finset.univ, W p by
        rw [inter_iUnion₂]; simp [inter_comm]))
  obtain ⟨u, hu⟩ := hE2.exists_of_cover hU hVo hcover hUV
  have htot := hu.of_cover hU hVo hcover hcaps hUV
  have heq := htot.eulerCharacteristic_eq.symm.trans hE2.eulerCharacteristic_eq
  -- without the centres it shrinks onto the core
  set A : Set U := {z | z.1.1 ∈ ι '' C₀}
  let φ : ∀ p, Circle × Ioc (0 : ℝ) 1 ≃ₜ f p ⁻¹' U := fun p =>
    { toFun := fun q => ⟨⟨(q.2 : ℝ) * (q.1 : ℂ), by
          simp [Circle.norm_coe, abs_of_pos q.2.2.1, q.2.2.2]⟩,
        (hfU p _).2 (mul_ne_zero (by simpa using q.2.2.1.ne') (Circle.coe_ne_zero _))⟩
      invFun := fun w => (circleDir w.1, ⟨‖(w.1 : ℂ)‖,
        norm_pos_iff.2 ((hfU p _).1 w.2), mem_closedBall_zero_iff.1 w.1.2⟩)
      left_inv := fun q => by
        refine Prod.ext (circleDir_mul q.2.2.1 _) (Subtype.ext ?_)
        simp [Circle.norm_coe, abs_of_pos q.2.2.1]
      right_inv := fun w => Subtype.ext (Subtype.ext (norm_mul_circleDir _))
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.prodMk (continuous_iff_continuousAt.2 fun w => ?_) (by fun_prop)
        exact (continuousAt_circleDir ((hfU p _).1 w.2)).comp
          (f := fun v : f p ⁻¹' U => (v.1 : ℂ)) (by fun_prop) }
  let j : J → Circle × Ioc (0 : ℝ) 1 → U := fun p => U.restrictPreimage (f p) ∘ φ p
  have hjv : ∀ (p : J) q, (j p q).1.1 = cap p ((q.2 : ℝ) * (q.1 : ℂ)) := fun p q => rfl
  have hball : ∀ q : Circle × Ioc (0 : ℝ) 1, (q.2 : ℝ) ≠ 1 →
      ((q.2 : ℝ) * (q.1 : ℂ) : ℂ) ∈ ball 0 1 := fun q hq => by
    simp [Circle.norm_coe, abs_of_pos q.2.2.1, lt_of_le_of_ne q.2.2.2 hq]
  obtain ⟨e, -⟩ := exists_homotopyEquiv_of_halfCollars (A := A)
    (((hC₀.image_of_continuousOn (hιc.mono (inter_subset_right.trans hcs))).isClosed.preimage
      continuous_subtype_val).preimage continuous_subtype_val) j
    (fun p => ((hf p).restrictPreimage U).comp (φ p).isClosedEmbedding)
    (fun p q => by
      refine ⟨fun h => by_contra fun hq => hnot p _ (hball q hq)
        (image_mono inter_subset_right ((hjv p q).symm ▸ h : cap p _ ∈ ι '' C₀)),
        fun h => ?_⟩
      show (j p q).1.1 ∈ ι '' C₀
      exact hjv p q ▸ (hKJ p _ (by simp [Circle.norm_coe, h])).2 p.2)
    (fun p p' q q' hne h => by
      have hz : (j p q).1.1 ∈ ι '' P.bandCore b := hKK p p' (fun he => hne (Subtype.ext he)) _
        ⟨_, (φ p q).1.2, rfl⟩ ⟨_, (φ p' q').1.2, (congrArg (fun z : U => z.1.1) h).symm⟩
      obtain ⟨w, hw, hwz⟩ := hKC p _ ⟨_, (φ p q).1.2, rfl⟩ hz
      show (j p q).1.1 ∈ ι '' C₀
      rw [show (j p q).1.1 = cap p w from hwz.symm]
      exact (hKJ p w hw).2 p.2)
    fun z => by
      rcases z.1.2 with hz | hz
      · exact Or.inl hz
      · obtain ⟨p, hp, w, hw, hwz⟩ := mem_iUnion₂.1 hz
        have hwU : f ⟨p, hp⟩ ⟨w, hw⟩ ∈ U := by
          rw [show f ⟨p, hp⟩ ⟨w, hw⟩ = z.1 from Subtype.ext hwz]
          exact z.2
        refine Or.inr ⟨⟨p, hp⟩, (φ ⟨p, hp⟩).symm ⟨⟨w, hw⟩, hwU⟩, ?_⟩
        simp only [j, comp_apply, Homeomorph.apply_symm_apply]
        exact Subtype.ext (Subtype.ext hwz)
  have : CompactSpace C₀ := isCompact_iff_compactSpace.1 hC₀
  let k : C₀ → U := fun z => ⟨⟨ι z, Or.inl ⟨z, z.2, rfl⟩⟩, fun p hp =>
    hnot p 0 (mem_ball_self one_pos) ⟨z, z.2.2, hp⟩⟩
  have hk : IsEmbedding k := (Continuous.isClosedEmbedding
    (((hιc.comp_continuous continuous_subtype_val fun z => hcs z.2.2).subtype_mk _).subtype_mk _)
    fun z z' h => Subtype.ext (hιi (hcs z.2.2) (hcs z'.2.2)
      (congrArg (fun v : U => v.1.1) h))).isEmbedding
  have hkA : range k = A := Set.ext fun z => ⟨fun ⟨v, hv⟩ => hv ▸ ⟨v, v.2, rfl⟩,
    fun ⟨v, hv, hvz⟩ => ⟨⟨v, hv⟩, Subtype.ext (Subtype.ext hvz)⟩⟩
  have hC := eulerCharacteristic_eq_of_homotopyEquiv
    ((hk.toHomeomorph.trans (Homeomorph.setCongr hkA)).toHomotopyEquiv.trans e)
  rw [hu.eulerCharacteristic_eq] at hC
  rw [hC, show (P.bandSides b y).ncard = Fintype.card J by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card], ← heq]
  simp

end Canon.Sutured

end
