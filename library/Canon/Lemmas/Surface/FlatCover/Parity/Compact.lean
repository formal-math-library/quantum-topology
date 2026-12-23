/-
The side function of a finite cycle is constant far away.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Approximation
import Canon.Lemmas.Surface.FlatCover.Parity.Count
import Canon.Lemmas.Surface.FlatCover.Parity.Ends
import Canon.Lemmas.Surface.FlatCover.Parity.Pullback
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Side functions of finite cycles

On a simply connected space a side function of a finite family with an even number of ends at
every point is constant outside a compact set, whether or not the complements of compact sets are
connected.  The cycle is joined to a base point into loops; outside the compact set swept by
contractions of the loops two points are joined by a staircase, and each loop has the sign `1` for
its side function, so the staircase meets the cycle an even number of times.

* `Surface.FlatCover.IsPieces.exists_compact_const`: the theorem.
-/

open Filter Topology Set
open scoped unitInterval

namespace Surface.FlatCover

variable {G X ι : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {g : ι → ℝ → X} {a : ι → ℝ} {f : X → ℤˣ}

/-- Two regular points are the ends of a path which runs along a staircase and has a sign for
every system of local sides for which its pieces have signs. -/
theorem exists_regular_path [T2Space X] [PreconnectedSpace X] {o x : X}
    (ho : ∀ q, D.point q ≠ some o) (hx : ∀ q, D.point q ≠ some x) :
    ∃ (n : ℕ) (k : Fin n → ℝ → X) (b : Fin n → ℝ), D.IsPieces k b ∧ ∃ γ : Path o x,
      range γ ⊆ insert o (pieceSet k b) ∧
      ∀ {κ : Type*} (L : Set X) (U : κ → Set X) (s : κ → X → ℤˣ), o ∉ L →
        (∀ j, ∃ ε, ∀ w, Parity.IsPullback L U s (k j) (Icc 0 (b j)) w → w (b j) = ε * w 0) →
          ∃ ε, Parity.HasSign L U s γ ε := by
  have hP : D.IsPieces (fun i : Empty => (i.elim : ℝ → X)) (fun i => i.elim) :=
    ⟨fun i => i.elim, fun i => i.elim, locallyFinite_of_finite _⟩
  obtain ⟨n, k, b, v, hk, rfl, rfl, hjoin, -⟩ :=
    (hP.staircaseJoined isOpen_univ isPreconnected_univ (mem_univ o) (mem_univ x) ho hx
      (by simp [pieceSet]) (by simp [pieceSet])).exists_pieces
  obtain ⟨γ, hγ, hsign⟩ :=
    Parity.exists_path_hasSign k b v hk.length_pos hk.continuousOn hjoin
  exact ⟨n, k, b, hk, γ, hγ, fun L U s => hsign L U s⟩

/-- A side function of a family takes the same values at two regular points joined by a staircase
whose own local sides give each piece an even count in all. -/
theorem IsSideOn.apply_eq_of_even [T2Space X] [Fintype ι] {m : ℕ} {k : Fin m → ℝ → X}
    {b : Fin m → ℝ} {u : Fin (m + 1) → X} (hP : D.IsPieces g a) (hf : D.IsSideOn g a f univ)
    (hk : D.IsPieces k b) (hu : ∀ l, k l 0 = u l.castSucc ∧ k l (b l) = u l.succ)
    (hfin : ∀ l, {r ∈ Icc 0 (b l) | k l r ∈ pieceSet g a}.Finite)
    (hoff : ∀ z, endPoint k b z ∉ pieceSet g a) (hoff' : ∀ z, endPoint g a z ∉ pieceSet k b)
    (R : ι → Finset ℝ) (hR : ∀ i r, r ∈ R i ↔ r ∈ Icc 0 (a i) ∧ g i r ∈ pieceSet k b)
    (heven : ∏ i, (-1 : ℤˣ) ^ (∑ r ∈ R i, multiplicity k b (g i r)) = 1) :
    f (u (Fin.last m)) = f (u 0) := by
  have hrule : ∀ l, f (u l.succ) =
      (-1) ^ (∑ r ∈ (hfin l).toFinset, multiplicity g a (k l r)) * f (u l.castSucc) := by
    intro l
    rw [← (hu l).1, ← (hu l).2]
    refine hf.apply_eq_mul hP (hk.length_pos l).le (hk.isSeg l) (fun _ _ => mem_univ _) (hfin l)
      (hoff (Sum.inl l)) (hoff (Sum.inr l)) fun r hr _ => ?_
    exact (ends_eq_zero_iff fun i => (hP.length_pos i).le).2 fun z hz =>
      hoff' z (hz ▸ mem_iUnion.2 ⟨l, r, hr, rfl⟩)
  rw [apply_last_eq_prod_mul (fun l => f (u l)) _ hrule, Finset.prod_pow_eq_pow_sum]
  have hS : ∀ l r, r ∈ (hfin l).toFinset ↔ r ∈ Icc 0 (b l) ∧ k l r ∈ pieceSet g a := fun l r =>
    (hfin l).mem_toFinset
  rw [← sum_multiplicity_comm R (fun l => (hfin l).toFinset) hR hS hP.finite_passages
    hk.finite_passages, ← Finset.prod_pow_eq_pow_sum, heven, one_mul]

/-- **Constancy far away.** On a simply connected space a side function of a finite family with
an even number of ends at every point is constant outside a compact set. -/
theorem IsPieces.exists_compact_const [T2Space X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [Finite ι] (hP : D.IsPieces g a)
    (heven : ∀ x, Even (ends g a x)) (hf : D.IsSideOn g a f univ) :
    ∃ (C : Set X) (c : ℤˣ), IsCompact C ∧ pieceSet g a ⊆ C ∧ ∀ x ∉ C, f x = c := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · obtain ⟨x₀⟩ : Nonempty X := inferInstance
    have hno : ∀ x, x ∉ pieceSet g a := fun x hx =>
      let ⟨i, _⟩ := mem_iUnion.1 hx; isEmptyElim i
    refine ⟨∅, f x₀, isCompact_empty, fun x hx => absurd hx (hno x), fun x _ => ?_⟩
    exact ((IsLocallyConstant.iff_eventually_eq f).2 fun y =>
      hf.eventually_eq y trivial (hno y)).apply_eq_of_preconnectedSpace x x₀
  have ha : ∀ i, 0 ≤ a i := fun i => (hP.length_pos i).le
  have hzero : ∀ i, (0 : ℝ) ∈ Icc 0 (a i) := fun i => ⟨le_rfl, ha i⟩
  have hlast : ∀ i, a i ∈ Icc 0 (a i) := fun i => ⟨ha i, le_rfl⟩
  -- paths from a base point to the ends
  set o := g i₀ 0
  set E := range (endPoint g a)
  have hend : ∀ z, endPoint g a z ∈ pieceSet g a := by
    rintro (i | i)
    exacts [mem_iUnion.2 ⟨i, 0, hzero i, rfl⟩, mem_iUnion.2 ⟨i, a i, hlast i, rfl⟩]
  have hreg : ∀ x : E, ∀ q, D.point q ≠ some (x : X) := by
    rintro ⟨_, z, rfl⟩
    obtain ⟨e, he, hx⟩ := hP.exists_chart_of_mem (hend z)
    exact point_ne_of_mem_source he hx
  have hoE : o ∈ E := ⟨Sum.inl i₀, rfl⟩
  choose n k b hk γ hγ hsign using fun x : E =>
    exists_regular_path (D := D) (hreg ⟨o, hoE⟩) (hreg x)
  -- the family enlarged by the paths
  set g' := Sum.elim g (fun z : Σ x : E, Fin (n x) => k z.1 z.2) with hg'
  set a' := Sum.elim a (fun z : Σ x : E, Fin (n x) => b z.1 z.2) with ha'
  have : Finite E := (finite_range _).to_subtype
  have hP' : D.IsPieces g' a' := by
    refine ⟨?_, ?_, locallyFinite_of_finite _⟩ <;> rintro (i | z)
    exacts [hP.length_pos i, (hk z.1).length_pos z.2, hP.isSeg i, (hk z.1).isSeg z.2]
  have hsub : pieceSet g a ⊆ pieceSet g' a' :=
    iUnion_subset fun i => subset_iUnion (fun j => g' j '' Icc 0 (a' j)) (Sum.inl i)
  -- the loops and their contractions
  let xs : ι → E := fun i => ⟨g i 0, Sum.inl i, rfl⟩
  let xe : ι → E := fun i => ⟨g i (a i), Sum.inr i, rfl⟩
  let piece : ∀ i, Path (g i 0) (g i (a i)) := fun i =>
    Parity.pathOfCurve (g i) (ha i) (hP.continuousOn i) rfl rfl
  let loop : ι → Path o o := fun i => ((γ (xs i)).trans (piece i)).trans (γ (xe i)).symm
  let H : ∀ i, (loop i).Homotopy (Path.refl o) := fun i =>
    (SimplyConnectedSpace.paths_homotopic (loop i) (Path.refl o)).some
  set K := pieceSet g' a' ∪ ⋃ i, range (H i) with hK
  have hKc : IsCompact K :=
    (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (hP'.continuousOn j)).union
      (isCompact_iUnion fun i => isCompact_range (H i).continuous)
  -- regular points outside have the same value
  have hmain : ∀ p ∉ K, ∀ q ∉ K, (∃ e ∈ D.charts, p ∈ e.source) →
      (∃ e ∈ D.charts, q ∈ e.source) → f q = f p := by
    intro p hp q hq ⟨e, he, hpe⟩ ⟨e', he', hqe⟩
    obtain ⟨m, κ, β, u, hσ, rfl, rfl, hu, -, huoff, hugen⟩ :=
      (hP'.staircaseJoined isOpen_univ isPreconnected_univ (mem_univ p) (mem_univ q)
        (point_ne_of_mem_source he hpe) (point_ne_of_mem_source he' hqe)
        (fun h => hp (Or.inl h)) (fun h => hq (Or.inl h))).exists_pieces
    have hoff : ∀ z, endPoint κ β z ∉ pieceSet g' a' := by
      rintro (l | l)
      exacts [(huoff l).1, (huoff l).2]
    have hoff' : ∀ z, endPoint g' a' z ∉ pieceSet κ β := by
      intro z hz
      obtain ⟨l, r, hr, hlr⟩ := mem_iUnion.1 hz
      exact (ends_eq_zero_iff fun j => (hP'.length_pos j).le).1 ((hugen l).2 r hr) z hlr.symm
    -- the common points
    set P := ⋃ l, κ l '' {r ∈ Icc 0 (β l) | κ l r ∈ pieceSet g' a'}
    have hPfin : P.Finite := finite_iUnion fun l => (hugen l).1.image _
    have hmeet : ∀ j, {r ∈ Icc 0 (a' j) | g' j r ∈ pieceSet κ β}.Finite := fun j =>
      (finite_meetings hP'.finite_passages j hPfin).subset fun r ⟨hr, hrL⟩ => by
        obtain ⟨l, t, ht, htr⟩ := mem_iUnion.1 hrL
        exact ⟨hr, mem_iUnion.2 ⟨l, t, ⟨ht, htr ▸ mem_iUnion.2 ⟨j, r, hr, rfl⟩⟩, htr⟩⟩
    -- the local sides of the staircase
    choose U s hUo hxU hs using fun y : {y // y ≠ u 0 ∧ y ≠ u (Fin.last m)} =>
      hσ.exists_isSideOn_of_even
        (even_ends_of_path (fun l => (hσ.length_pos l).le) hu y.2.1.symm y.2.2.symm)
    have hKU : ∀ y ∈ K, ∃ i, y ∈ U i := fun y hy =>
      ⟨⟨y, fun h => hp (h ▸ hy), fun h => hq (h ▸ hy)⟩, hxU _⟩
    -- the sign of every piece
    have hcurve : ∀ j w, Parity.IsPullback (pieceSet κ β) U s (g' j) (Icc 0 (a' j)) w →
        w (a' j) = (-1) ^ (∑ r ∈ (hmeet j).toFinset, multiplicity κ β (g' j r)) * w 0 := by
      intro j w hw
      refine hσ.eq_mul_of_forall_side (hP'.length_pos j).le (hP'.isSeg j) (fun t ht => ?_)
        (hmeet j) (hoff' (Sum.inl j)) (hoff' (Sum.inr j)) fun r hr _ => ?_
      · obtain ⟨i, hi, τ, hτ⟩ := hw t ht
        exact ⟨U i, s i, τ, hi, hs i, hτ⟩
      · exact (ends_eq_zero_iff fun l => (hσ.length_pos l).le).2 fun z hz =>
          hoff z (hz ▸ mem_iUnion.2 ⟨j, r, hr, rfl⟩)
    have hoL : o ∉ pieceSet κ β := hoff' (Sum.inl (Sum.inl i₀))
    choose c hc using fun x : E => hsign x (pieceSet κ β) U s hoL fun j =>
      ⟨_, hcurve (Sum.inr ⟨x, j⟩)⟩
    -- every loop has the sign one
    set ε : ι → ℤˣ := fun i =>
      (-1) ^ (∑ r ∈ (hmeet (Sum.inl i)).toFinset, multiplicity κ β (g i r))
    have hone : ∀ i, c (xs i) * ε i * c (xe i) = 1 := fun i =>
      Parity.HasSign.eq_one_of_homotopy hUo hσ.dense_compl
        (fun i j y hy => (hs i).sameSide hσ (hs j) ((hUo i).mem_nhds hy.1)
          ((hUo j).mem_nhds hy.2))
        hoL (H i) (fun z => hKU _ (Or.inr (mem_iUnion.2 ⟨i, mem_range_self z⟩)))
        (((hc (xs i)).trans (Parity.hasSign_pathOfCurve (hP.length_pos i) (hP.continuousOn i)
          rfl rfl (hcurve (Sum.inl i)))).trans (hc (xe i)).symm)
    have hprod : ∏ i, ε i = 1 := by
      let c' : X → ℤˣ := fun x => if hx : x ∈ E then c ⟨x, hx⟩ else 1
      have h1 : ∏ i, c (xs i) * ε i * c (xe i) = 1 := Finset.prod_eq_one fun i _ => hone i
      have h2 := prod_ends_eq_one ha heven c'
      have h3 : ∀ i, c' (g i 0) = c (xs i) ∧ c' (g i (a i)) = c (xe i) := fun i =>
        ⟨dif_pos (xs i).2, dif_pos (xe i).2⟩
      simp only [(h3 _).1, (h3 _).2, Finset.prod_mul_distrib] at h1 h2
      rw [mul_right_comm, h2, one_mul] at h1
      exact h1
    exact hf.apply_eq_of_even hP hσ hu
      (fun l => (hugen l).1.subset fun r hr => ⟨hr.1, hsub hr.2⟩)
      (fun z h => hoff z (hsub h)) (fun z => hoff' (Sum.map Sum.inl Sum.inl z) ∘ fun h => by
        cases z <;> exact h)
      (fun i => (hmeet (Sum.inl i)).toFinset) (fun i r => (hmeet (Sum.inl i)).mem_toFinset) hprod
  -- every point outside
  have hpoint : ∀ x ∉ K, ∃ y ∉ K, (∃ e ∈ D.charts, y ∈ e.source) ∧ f x = f y := by
    intro x hx
    obtain ⟨y, ⟨hy, hyf⟩, hyr⟩ := D.exists_regular_mem (inter_mem
      (hKc.isClosed.isOpen_compl.mem_nhds hx)
      (hf.eventually_eq x trivial fun h => hx (Or.inl (hsub h))))
    exact ⟨y, hy, hyr, hyf.symm⟩
  have hsubK : pieceSet g a ⊆ K := hsub.trans subset_union_left
  by_cases hne : ∃ x, x ∉ K
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨p, hp, hpr, -⟩ := hpoint x₀ hx₀
    refine ⟨K, f p, hKc, hsubK, fun x hx => ?_⟩
    obtain ⟨y, hy, hyr, hxy⟩ := hpoint x hx
    rw [hxy, hmain p hp y hy hpr hyr]
  · exact ⟨K, 1, hKc, hsubK, fun x hx => absurd ⟨x, hx⟩ hne⟩

end Surface.FlatCover
