/-
An endless sequence of steps gives nested stages in which no edge is carried.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.StageFunction
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Stages

/-!
# An endless sequence of steps

In an endless sequence of steps some nested sequence of pieces meets infinitely many of the new
tori.  The pieces at the moments at which they receive a torus are nested compact sides of the
interior, and the loops of the edge of one are never carried to loops of the edge of the one
before: the torus between them would be parallel to the boundary.

## Main results

* `NormalSurfaces.TorusUniqueness.BandFamily.exists_stages`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness.BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- A piece that receives no new band shrinks to one piece. -/
theorem Step.piece_next_of_notMem {S : BandFamily M} (s : S.Step) {y : M} (hy : y ∈ s.next.cut)
    (hne : s.x ∉ S.piece y) : s.next.piece y = S.piece y ∩ s.next.cut := by
  have hyT : y ∈ (S.widen s.h).cut := (S.widen s.h).cut_snoc_subset hy
  have hd : Disjoint (range s.e) (S.piece y) := disjoint_left.2 fun z hz hz' => hne <| by
    rw [S.piece_eq hz', ← S.piece_eq (s.range_subset_piece hz)]
    exact S.mem_piece s.mem_cut
  have hT := S.piece_widen s.h hyT
  rw [show s.next.piece y = (S.widen s.h).piece y from (S.widen s.h).piece_snoc_of_disjoint hyT
    (hd.mono_right (hT.subset.trans inter_subset_left)), hT]
  refine Subset.antisymm (fun z hz => ⟨hz.1, (S.widen s.h).cut_snoc.symm ▸ ⟨hz.2, ?_⟩⟩)
    (inter_subset_inter_right _ (S.widen s.h).cut_snoc_subset)
  exact fun ⟨p, _, hp⟩ => disjoint_left.1 hd ⟨p, hp⟩ hz.1

/-- A band of the family after the steps that is the band of an earlier step, up to a change of
height, and has a side in the piece. -/
private def HasSide (S : BandFamily M) (e : (Circle × Circle) × ℝ → M) (Q : Set M) : Prop :=
  ∃ (i : Fin S.n) (z : (Circle × Circle)) (σ : ℝ), |σ| = 1 ∧ (∀ k, S.band i (k, 0) = e (k, 0)) ∧
    range (S.band i) ⊆ range e ∧ S.band i (z, σ) ∈ Q

/-- A step has a side in each new piece inside its piece. -/
private theorem Step.hasSide {S : BandFamily M} (s : S.Step) {y : M} (hy : y ∈ s.next.cut)
    (hyx : y ∈ S.piece s.x) : HasSide s.next s.e (s.next.piece y) := by
  have hT : s.x ∈ S.cut := s.mem_cut
  have hyT : y ∈ (S.widen s.h).cut := (S.widen s.h).cut_snoc_subset hy
  have heT : range s.e ⊆ (S.widen s.h).piece y := by
    rw [S.piece_widen s.h hyT, ← S.piece_eq hyx]
    exact subset_inter s.range_subset_piece s.range_subset_cut
  obtain ⟨p, hp, hpy⟩ := (S.widen s.h).exists_end_mem_piece_snoc heT hy
    ((S.widen s.h).mem_piece hyT)
  have hband : s.next.band (Fin.last _) = s.e := by simp [Step.next, snoc]
  exact ⟨Fin.last _, p.1, p.2, by rcases hp with e | e <;> simp [e], fun k => by rw [hband],
    by rw [hband], by rw [hband]; exact hpy⟩

/-- A side stays while the piece receives no band. -/
private theorem Step.hasSide_next {S : BandFamily M} (s : S.Step) {e : (Circle × Circle) × ℝ → M}
    {y : M}
    (hy : y ∈ s.next.cut) (hne : s.x ∉ S.piece y) (h : HasSide S e (S.piece y)) :
    HasSide s.next e (s.next.piece y) := by
  obtain ⟨i, z, σ, hσ, h0, hr, hm⟩ := h
  have hband : s.next.band i.castSucc = (S.widen s.h).band i := by
    simp [Step.next, snoc, widen]
  refine ⟨i.castSucc, z, σ, hσ, fun k => ?_, ?_, ?_⟩
  · rw [hband, ← h0]
    show S.band i (k, s.h.toFun 0) = _
    rw [s.h.map_zero]
  · rw [hband]
    exact (range_comp_subset_range (Prod.map id s.h.toFun) (S.band i)).trans hr
  · rw [s.piece_next_of_notMem hy hne]
    refine ⟨?_, s.next.band_mem_cut (by rw [show |((z, σ) : (Circle × Circle) × ℝ).2| = 1 from hσ])⟩
    rw [hband]
    show S.band i (z, s.h.toFun σ) ∈ S.piece y
    have h1 : 1 < |s.h.toFun σ| := by rw [s.h.abs_apply, hσ]; exact s.h.one_lt
    refine (S.band_mem_piece_iff hσ.ge h1.le ?_).1 hm
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · simpa using zero_lt_one.trans s.h.one_lt
    · rw [s.h.map_neg]
      linarith [s.h.one_lt]

variable [CompactSpace M] [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
  (hirr : Manifold3.IsIrreducible M)
  (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
    Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))

include hM hirr hbd in
/-- The piece of a step does not lie in a piece with commutative fundamental group. -/
theorem Step.false_of_commutative {S : BandFamily M} (s : S.Step) (hn : 0 < S.n) {P : Set M}
    (hPS : S.piece s.x ⊆ P)
    (hc : ∀ (y : P) (a b : FundamentalGroup P y), Commute a b) : False := by
  have hX := S.isToralPiece hM hirr hbd hn s.mem_cut
  set Q := S.piece s.x
  let i : C(Q, P) := ⟨inclusion hPS, continuous_inclusion hPS⟩
  have hcQ : ∀ (y : Q) (a b : FundamentalGroup Q y), Commute a b := fun y a b => by
    have hi : Injective (FundamentalGroup.map i y) :=
      Canon.fundamentalGroup_map_injective_of_comp (g := ⟨Subtype.val, continuous_subtype_val⟩)
        (show Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, M)) y)
          from S.isPi1Injective_piece s.x y)
    refine hi ?_
    rw [map_mul, map_mul]
    exact hc _ _ _
  obtain ⟨⟨cF, -, -, hcF⟩, -⟩ := id s.isInnerTorus
  have := hX.connectedSpace
  have := hX.isIrreducible.1.locallyPathConnectedSpace
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨a, ha⟩ := hX.boundary_nonempty
  let u : ↥(Subtype.val ⁻¹' range fun k => s.e (k, 0) : Set Q) :=
    ⟨cF ((1, 1), 0), hcF.subset ⟨(1, 1), rfl⟩⟩
  obtain ⟨W, hW⟩ := exists_isParallelBy_of_commute hX s.isInnerTorus u ⟨a, ha⟩
    (PathConnectedSpace.somePath (u : Q) a) fun g _ h _ => hcQ _ _ _
  exact s.not_isParallelBy a ha W hW

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {κ : N → M}

omit [IsManifold (𝓡 3) ∞ N] in
include hM hirr hbd in
/-- **An endless sequence of steps** gives nested compact sides in which no edge is carried along
the stage to the edge before. -/
theorem exists_stages (hκd : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ κ) (hκo : IsOpenEmbedding κ)
    (hκr : range κ = (𝓡∂ 3).interior M) (S : ℕ → BandFamily M) (s : ∀ n, (S n).Step)
    (hs : ∀ n, S (n + 1) = (s n).next) (hn : 0 < (S 0).n)
    (hstart : ∀ x ∈ (S 0).cut, ((S 0).piece x ∩ (𝓡∂ 3).boundary M).Nonempty →
      ∀ (y : (S 0).piece x) (a b : FundamentalGroup ↥((S 0).piece x) y), Commute a b) :
    ∃ h : ℕ → N → ℝ, (∀ j, Canon.Chartwise.IsCompactSide (h j)) ∧
      (∀ j, IsConnected {x | 0 ≤ h j x}) ∧
      (∀ j, {x | 0 ≤ h (j + 1) x} ⊆ {x | 0 < h j x}) ∧
      (∀ j, ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) →
        MapsTo f (sphere 0 1) {x | h j x = 0} →
        ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧
          MapsTo f' (closedBall 0 1) {x | h j x = 0} ∧ (sphere 0 1).EqOn f' f) ∧
      (∀ j, ∀ x, h j x = 0 → IsEmpty (connectedComponentIn {y | h j y = 0} x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∀ j, ¬ ∀ x, h (j + 1) x = 0 → ∃ y, h j y = 0 ∧ ∃ p : Path x y, (∀ t, 0 ≤ h j (p t)) ∧
        ∀ γ : Path x x, (∀ t, h (j + 1) (γ t) = 0) → ∃ δ : Path y y,
          (∀ t, h j (δ t) = 0) ∧ γ.Homotopic (p.trans (δ.trans p.symm)) := by
  classical
  -- the families grow
  have hsucc : ∀ n, (S (n + 1)).cut ⊆ (S n).cut \ (S n).ends := fun n => by
    rw [hs]; exact (s n).cut_next_subset
  have hanti : ∀ {n m}, n ≤ m → (S m).cut ⊆ (S n).cut := fun {n m} h => by
    induction m, h using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih => exact fun z hz => ih (hsucc m hz).1
  have hpos : ∀ n, 0 < (S n).n := fun n => by
    induction n with
    | zero => exact hn
    | succ n _ => rw [hs]; exact Nat.succ_pos _
  -- pieces with infinitely many later tori
  let Inf : ℕ → M → Prop := fun n y =>
    y ∈ (S n).cut ∧ {m | n ≤ m ∧ (s m).x ∈ (S n).piece y}.Infinite
  have hfib : ∀ n (A : Set ℕ), A.Infinite → (∀ m ∈ A, n ≤ m) →
      ∃ y ∈ (S n).cut, {m ∈ A | (s m).x ∈ (S n).piece y}.Infinite := fun n A hA hge => by
    by_contra hno
    push Not at hno
    refine hA (((S n).finite_pieces.biUnion (t := fun P => {m ∈ A | (s m).x ∈ P})
      fun P ⟨y, hy, hP⟩ => hP ▸ hno y hy).subset fun m hm => mem_iUnion₂.2
      ⟨_, ⟨_, hanti (hge m hm) (s m).mem_cut, rfl⟩, hm,
        (S n).mem_piece (hanti (hge m hm) (s m).mem_cut)⟩)
  have hinf0 : ∃ y, Inf 0 y := by
    obtain ⟨y, hy, hy'⟩ := hfib 0 univ infinite_univ fun m _ => Nat.zero_le m
    exact ⟨y, hy, hy'.mono fun m hm => ⟨Nat.zero_le m, hm.2⟩⟩
  have hinfS : ∀ n y, Inf n y → ∃ y', Inf (n + 1) y' ∧ y' ∈ (S n).piece y := fun n y hy => by
    obtain ⟨y', hy', hA⟩ := hfib (n + 1) _ (hy.2.sdiff (finite_Iic n)) fun m hm => by
      have := hm.2
      simp only [mem_Iic, not_le] at this
      omega
    obtain ⟨m, ⟨⟨hnm, hmy⟩, hmn⟩, hmy'⟩ := hA.nonempty
    refine ⟨y', ⟨hy', hA.mono fun k hk => ⟨?_, hk.2⟩⟩, ?_⟩
    · have := hk.1.2
      simp only [mem_Iic, not_le] at this
      omega
    · rw [(S n).piece_eq hmy, ← (S n).piece_eq (y := (s m).x)
        (connectedComponentIn_mono y' (fun z hz => (hsucc n hz).1) hmy')]
      exact (S n).mem_piece (hsucc n hy').1
  choose y₀ hy₀ using hinf0
  choose next hnext hnextmem using hinfS
  let Y : ∀ n, {y // Inf n y} := fun n =>
    Nat.rec ⟨y₀, hy₀⟩ (fun k y => ⟨next k y.1 y.2, hnext k y.1 y.2⟩) n
  let Q : ℕ → Set M := fun n => (S n).piece (Y n).1
  have hQY : ∀ n, (Y (n + 1)).1 ∈ Q n := fun n => hnextmem n _ (Y n).2
  have hQs : ∀ n, Q (n + 1) ⊆ Q n := fun n => by
    show _ ⊆ (S n).piece (Y n).1
    rw [(S n).piece_eq (hQY n)]
    exact connectedComponentIn_mono _ fun z hz => (hsucc n hz).1
  have hQanti : ∀ {n m}, n ≤ m → Q m ⊆ Q n := fun {n m} h => by
    induction m, h using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih => exact (hQs m).trans ih
  -- a piece that receives no band
  have hkeep : ∀ k, (s k).x ∉ Q k → Q (k + 1) = Q k ∩ (S (k + 1)).cut := fun k hk => by
    show (S (k + 1)).piece _ = (S k).piece (Y k).1 ∩ _
    have hy' : (Y (k + 1)).1 ∈ (s k).next.cut := hs k ▸ (Y (k + 1)).2.1
    rw [(S k).piece_eq (hQY k), hs k, (s k).piece_next_of_notMem hy'
      ((S k).piece_eq (hQY k) ▸ hk)]
  -- each piece later receives a band
  have hfirst : ∀ n, ∃ m, n ≤ m ∧ (s m).x ∈ Q m := fun n => by
    by_contra hno
    push Not at hno
    obtain ⟨m, hnm, hm⟩ := (Y n).2.2.nonempty
    refine hno m hnm ?_
    have : ∀ k, n ≤ k → Q n ∩ (S k).cut ⊆ Q k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => exact inter_subset_left
      | succ k hk ih =>
        rw [hkeep k (hno k hk)]
        exact fun z hz => ⟨ih ⟨hz.1, (hsucc k hz.2).1⟩, hz.2⟩
    exact this m hnm ⟨hm, (s m).mem_cut⟩
  let first : ℕ → ℕ := fun n => Nat.find (hfirst n)
  let m : ℕ → ℕ := fun j => Nat.rec (first 0) (fun _ k => first (k + 1)) j
  have hm : ∀ j, (s (m j)).x ∈ Q (m j) := fun j => by
    cases j with
    | zero => exact (Nat.find_spec (hfirst 0)).2
    | succ j => exact (Nat.find_spec (hfirst (m j + 1))).2
  have hmlt : ∀ j, m j + 1 ≤ m (j + 1) := fun j => (Nat.find_spec (hfirst (m j + 1))).1
  have hmmin : ∀ j k, m j + 1 ≤ k → k < m (j + 1) → (s k).x ∉ Q k := fun j k h1 h2 hk =>
    Nat.find_min (hfirst (m j + 1)) h2 ⟨h1, hk⟩
  have hQm : ∀ j, (S (m j)).piece (s (m j)).x = Q (m j) := fun j =>
    ((S (m j)).piece_eq (hm j)).symm
  -- the stages lie in the interior
  have hint : ∀ j, Q (m j) ⊆ (𝓡∂ 3).interior M := fun j z hz => by
    rw [← ModelWithCorners.compl_boundary]
    intro hzb
    have h0 := (Y 0).2.1
    exact (s (m j)).false_of_commutative hM hirr hbd (hpos _)
      ((hQm j).subset.trans (hQanti (Nat.zero_le _)))
      (hstart _ h0 ⟨z, hQanti (Nat.zero_le _) hz, hzb⟩)
  choose h hh hhP hh0 using fun j =>
    (S (m j)).exists_stageFunction hκd hκo hκr (Y (m j)).2.1 (hint j)
  -- the side of the band of a step in the next stage
  have hside : ∀ j, HasSide (S (m (j + 1))) (s (m j)).e (Q (m (j + 1))) := fun j => by
    suffices ∀ k, m j + 1 ≤ k → k ≤ m (j + 1) → HasSide (S k) (s (m j)).e (Q k) from
      this _ (hmlt j) le_rfl
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have hy : (Y (m j + 1)).1 ∈ (s (m j)).next.cut := hs (m j) ▸ (Y (m j + 1)).2.1
      show HasSide _ _ ((S (m j + 1)).piece _)
      rw [hs (m j)]
      exact (s (m j)).hasSide hy ((hQm j).symm ▸ hQY (m j))
    | succ k hk ih =>
      intro hk'
      have hy : (Y (k + 1)).1 ∈ (s k).next.cut := hs k ▸ (Y (k + 1)).2.1
      have hne : (s k).x ∉ Q k := hmmin j k hk hk'
      have hQk : Q k = (S k).piece (Y (k + 1)).1 := (S k).piece_eq (hQY k)
      show HasSide _ _ ((S (k + 1)).piece _)
      rw [hs k]
      exact (s k).hasSide_next hy (hQk ▸ hne) (hQk ▸ ih (Nat.le_of_succ_le hk'))
  have hedge : ∀ j, {x | h j x = 0} = κ ⁻¹' (Q (m j) ∩ (S (m j)).ends) := hh0
  refine ⟨h, hh, fun j => ?_, fun j z hz => ?_, fun j f hf hfs => ?_, fun j z hz => ?_,
    fun j hc => ?_⟩
  · rw [hhP]
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ : (Y (m j)).1 ∈ range κ := hκr ▸ hint j ((S _).mem_piece (Y (m j)).2.1)
      refine ⟨z, ?_⟩
      show κ z ∈ Q (m j)
      rw [hz]
      exact (S _).mem_piece (Y (m j)).2.1
    · rw [← hκo.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset ((hint j).trans hκr.ge)]
      exact (S _).isPreconnected_piece _
  · have hz' : κ z ∈ Q (m (j + 1)) := (hhP (j + 1)).subset hz
    have hz1 : κ z ∈ Q (m j + 1) := hQanti (hmlt j) hz'
    have h0 : 0 ≤ h j z := (hhP j).superset (hQanti (Nat.le_succ _) hz1)
    refine h0.lt_of_ne fun h1 => ?_
    exact (hsucc (m j) ((S _).piece_subset _ hz1)).2 ((hedge j).subset h1.symm).2
  · rw [hedge] at hfs ⊢
    exact (S (m j)).exists_disc_in_edge hirr hbd (hpos _) hκo hκr (hint j) hf hfs
  · rw [hedge]
    exact (S (m j)).not_sphere_edge hM hirr hbd (hpos _) hκo hκr (hint j) (Y (m j)).2.1
      ((hedge j).subset hz)
  · obtain ⟨i, z₀, σ, hσ, hb0, hbr, hbQ⟩ := hside j
    have hsides : ∀ k, (S (m (j + 1))).band i (k, σ) ∈ Q (m (j + 1)) ∩ (S (m (j + 1))).ends :=
      fun k => by
      refine ⟨((S (m (j + 1))).band_mem_piece_iff hσ.ge hσ.ge ?_).1 hbQ,
        mem_iUnion.2 ⟨i, (k, σ), (abs_eq zero_le_one).1 hσ, rfl⟩⟩
      rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;> norm_num
    obtain ⟨x, hx⟩ : (S (m (j + 1))).band i (z₀, σ) ∈ range κ := hκr ▸ hint (j + 1) (hsides z₀).1
    obtain ⟨y, hy, p, hp, hγ⟩ := hc x ((hedge (j + 1)).superset
      (by rw [mem_preimage, hx]; exact hsides z₀))
    refine (s (m j)).false_of_carried hM hirr hbd (hpos _) hκo hκr
      ((S (m (j + 1))).isOpenEmbedding i).continuous hbr hb0 z₀ hx
      ((hQm j).symm ▸ (hedge j).subset hy) p
      (fun t => (hQm j).symm ▸ (hhP j).subset (hp t)) fun γ hγm => ?_
    obtain ⟨δ, hδ, hom⟩ := hγ γ fun t => (hedge (j + 1)).superset <| by
      obtain ⟨k, hk⟩ := hγm t
      rw [mem_preimage, ← hk]
      exact hsides k
    exact ⟨δ, fun t => (hQm j).symm ▸ (hedge j).subset (hδ t), hom⟩

end NormalSurfaces.TorusUniqueness.BandFamily

end
