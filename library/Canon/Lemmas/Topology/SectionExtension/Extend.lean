import Canon.Lemmas.Topology.SectionExtension.Grid
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Sections over manifolds with boundary

A space `M` with a subset `A` is locally a cube with its boundary when every point has an open
neighbourhood in an embedded cube `I^d` in which `A` is the boundary of the cube: these are the
topological manifolds with boundary `A`. A section over `A` of a map `π : W → M` with fillers for
the boundaries of the cubes of dimension at most `d` extends to `M`: it is extended over one cube
after the other, each time over a grid so fine that the values found before are kept. No
triangulation, no collar and no compactness are needed.

## Main definitions

* `SectionExtension.IsLocallyCube d A`: the ambient space is a manifold of dimension `d` with
  boundary `A`.

## Main results

* `SectionExtension.exists_section`: sections over the boundary extend.
-/

open Set Topology DeltaGeneratedQuillen
open scoped unitInterval

namespace SectionExtension

variable {W M : Type*} [TopologicalSpace W] [TopologicalSpace M] {d : ℕ}

/-- Every point of the space has an open neighbourhood in an embedded cube `I^d` in which the
subset `A` is the boundary of the cube. -/
def IsLocallyCube (d : ℕ) (A : Set M) : Prop :=
  ∀ x : M, ∃ e : C(I^(Fin d), M), Function.Injective e ∧ ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
    O ⊆ range e ∧ ∀ y, e y ∈ O → (e y ∈ A ↔ y ∈ Cube.boundary (Fin d))

/-- The boundary of a manifold is closed. -/
theorem IsLocallyCube.isClosed [T2Space M] {A : Set M} (hA : IsLocallyCube d A) : IsClosed A := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨e, he, O, hO, hxO, hOe, h⟩ := hA x
  have hb : IsClosed (Cube.boundary (Fin d)) := by
    have : Cube.boundary (Fin d) = ⋃ i, {y : I^(Fin d) | y i = 0} ∪ {y | y i = 1} := by
      ext y
      simp [Cube.boundary]
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  refine Filter.mem_of_superset ((hO.sdiff ((e.continuous.isClosedEmbedding he).isClosedMap _
    hb)).mem_nhds ⟨hxO, ?_⟩) ?_
  · rintro ⟨y, hy, rfl⟩
    exact hx ((h y hxO).2 hy)
  · rintro z ⟨hz, hzb⟩ hzA
    obtain ⟨y, rfl⟩ := hOe hz
    exact hzb ⟨y, (h y hz).1 hzA, rfl⟩

/-- One step of the extension. -/
theorem exists_step [T2Space M] [NormalSpace M] {A : Set M} (hA : IsClosed A)
    {π : C(W, M)} (hπ : ∀ n ≤ d, HasCubeLiftsAt π n) {e : C(I^(Fin d), M)}
    (he : Function.Injective e) {O : Set M} (hO : IsOpen O) (hOe : O ⊆ range e)
    (hOA : ∀ y, e y ∈ O → (e y ∈ A ↔ y ∈ Cube.boundary (Fin d))) {C N B : Set M}
    (hC : IsClosed C) (hCN : C ⊆ interior N) (hB : IsClosed B) (hBO : B ⊆ O)
    {s : M → W} (hs : ContinuousOn s (A ∪ N)) (hπs : ∀ x ∈ A ∪ N, π (s x) = x) :
    ∃ (N' : Set M) (s' : M → W), C ∪ B ⊆ interior N' ∧ ContinuousOn s' (A ∪ N') ∧
      (∀ x ∈ A ∪ N', π (s' x) = x) ∧ EqOn s' s (A ∪ C) := by
  classical
  obtain ⟨U, hU, hCU, hUN⟩ := normal_exists_closure_subset hC isOpen_interior hCN
  obtain ⟨V, hV, hBV, hVO⟩ := normal_exists_closure_subset hB hO hBO
  have hemb : IsClosedEmbedding e := e.continuous.isClosedEmbedding he
  obtain ⟨δ₁, hδ₁, h₁⟩ := ((isClosed_closure (s := U)).inter
    (isClosed_closure (s := V)) |>.preimage e.continuous).isCompact.exists_cthickening_subset_open
    (isOpen_interior.preimage e.continuous) (preimage_mono (inter_subset_left.trans hUN))
  obtain ⟨δ₂, hδ₂, h₂⟩ := ((isClosed_closure (s := V)).preimage
    e.continuous).isCompact.exists_cthickening_subset_open (hO.preimage e.continuous)
    (preimage_mono hVO)
  obtain ⟨g, hg, hgs⟩ := exists_lift_cube hπ e
    (hs.comp e.continuous.continuousOn (mapsTo_preimage e _)) (fun y hy => hπs _ hy)
    (lt_min hδ₁ hδ₂)
  have hkey : ∀ y, e y ∈ closure V → e y ∈ A ∪ closure U → g y = s (e y) := by
    rintro y hyV (hyA | hyU)
    · have hyb := (hOA y (hVO hyV)).1 hyA
      refine hgs y fun z hz hzb => Or.inl ((hOA z ?_).2 (hzb hyb))
      exact h₂ (Metric.mem_cthickening_of_dist_le z y δ₂ _ hyV (hz.trans (min_le_right _ _)))
    · refine hgs y fun z hz _ => Or.inr (interior_subset ?_)
      exact h₁ (Metric.mem_cthickening_of_dist_le z y δ₁ _ ⟨hyU, hyV⟩ (hz.trans (min_le_left _ _)))
  have hVe : closure V ⊆ range e := hVO.trans hOe
  let r : M → I^(Fin d) := Function.invFun e
  have her : ∀ x ∈ closure V, e (r x) = x := fun x hx => Function.invFun_eq (hVe hx)
  have hr : ContinuousOn r (closure V) :=
    hemb.isInducing.continuousOn_iff.2 (continuousOn_id.congr her)
  have hgr : ∀ x ∈ closure V, x ∈ A ∪ closure U → g (r x) = s x := fun x hx hx' => by
    rw [hkey (r x) (by rwa [her x hx]) (by rwa [her x hx]), her x hx]
  have hs' : ∀ x ∈ A ∪ closure U, (if x ∈ closure V then g (r x) else s x) = s x := by
    intro x hx
    split_ifs with h
    · exact hgr x h hx
    · rfl
  refine ⟨closure U ∪ closure V, fun x => if x ∈ closure V then g (r x) else s x,
    ?_, ?_, ?_, fun x hx => hs' x ?_⟩
  · exact union_subset (hCU.trans (interior_maximal (subset_closure.trans subset_union_left) hU))
      (hBV.trans (interior_maximal (subset_closure.trans subset_union_right) hV))
  · rw [← union_assoc]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.union isClosed_closure) isClosed_closure
    · exact (hs.mono (union_subset_union_right _ (hUN.trans interior_subset))).congr hs'
    · exact (g.continuous.comp_continuousOn hr).congr fun x hx => if_pos hx
  · rintro x hx
    by_cases h : x ∈ closure V
    · simp only [h, if_true]
      exact (DFunLike.congr_fun hg (r x)).trans (her x h)
    · simp only [h, if_false]
      exact hπs x (hx.imp_right fun h' =>
        interior_subset (hUN (h'.resolve_right h)))
  · exact hx.imp_right fun h => subset_closure (hCU h)

/-- **Sections over a manifold with boundary.** Let `M` be a `σ`-compact manifold of dimension `d`
with boundary `A`, and `π : W → M` a map with fillers for the boundaries of the cubes of dimension
at most `d`. Then every section of `π` over `A` extends to a section over `M`. -/
theorem exists_section [T2Space M] [SigmaCompactSpace M] {A : Set M} (hA : IsLocallyCube d A)
    {π : C(W, M)} (hπ : ∀ n ≤ d, HasCubeLiftsAt π n) (s : C(A, W)) (hs : ∀ a, π (s a) = a) :
    ∃ g : C(M, W), (∀ x, π (g x) = x) ∧ ∀ a : A, g a = s a := by
  classical
  have hAc := hA.isClosed
  have hlc : WeaklyLocallyCompactSpace M := ⟨fun x => by
    obtain ⟨e, he, O, hO, hxO, hOe, -⟩ := hA x
    exact ⟨range e, isCompact_range e.continuous, Filter.mem_of_superset (hO.mem_nhds hxO) hOe⟩⟩
  choose e he O hO hxO hOe hOA using hA
  have hreg : ∀ x, ∃ B, IsClosed B ∧ B ∈ 𝓝 x ∧ B ⊆ O x := fun x => by
    obtain ⟨B, hB, hBc, hBO⟩ := exists_mem_nhds_isClosed_subset ((hO x).mem_nhds (hxO x))
    exact ⟨B, hBc, hB, hBO⟩
  choose B hBc hBx hBO using hreg
  obtain ⟨T, hT, hTu⟩ := countable_cover_nhds_of_sigmaCompact fun x => interior_mem_nhds.2 (hBx x)
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨⟨fun x => isEmptyElim x, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩,
      fun x => isEmptyElim x, fun a => isEmptyElim a.1⟩
  obtain ⟨f, rfl⟩ := hT.exists_eq_range (by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hTu.symm.subset (mem_univ x₀))
    exact ⟨x, hx⟩)
  -- a section without continuity
  have hsurj : ∀ x, ∃ w, π w = x := fun x => by
    obtain ⟨L, -, hL⟩ := hπ 0 d.zero_le ⟨fun b => isEmptyElim b, continuous_of_discreteTopology⟩
      (ContinuousMap.const _ x) fun b => isEmptyElim b
    exact ⟨L cubePt0, DFunLike.congr_fun hL cubePt0⟩
  choose w hw using hsurj
  let s₀ : M → W := fun x => if h : x ∈ A then s ⟨x, h⟩ else w x
  have hs₀ : ∀ a : A, s₀ a = s a := fun a => dif_pos a.2
  let C : ℕ → Set M := fun n => ⋃ i < n, B (f i)
  have hC : ∀ n, IsClosed (C n) := fun n =>
    (finite_lt_nat n).isClosed_biUnion fun i _ => hBc (f i)
  let P : ℕ → Set M × (M → W) → Prop := fun n p => C n ⊆ interior p.1 ∧
    ContinuousOn p.2 (A ∪ p.1) ∧ (∀ x ∈ A ∪ p.1, π (p.2 x) = x) ∧ EqOn p.2 s₀ A
  have step : ∀ n p, P n p → ∃ p', P (n + 1) p' ∧ EqOn p'.2 p.2 (C n) := by
    rintro n ⟨N, t⟩ ⟨h1, h2, h3, h4⟩
    obtain ⟨N', t', h1', h2', h3', h4'⟩ := exists_step hAc hπ (he (f n)) (hO (f n)) (hOe (f n))
      (hOA (f n)) (hC n) h1 (hBc (f n)) (hBO (f n)) h2 h3
    refine ⟨(N', t'), ⟨?_, h2', h3', fun x hx => (h4' (Or.inl hx)).trans (h4 hx)⟩,
      fun x hx => h4' (Or.inr hx)⟩
    rwa [show C (n + 1) = C n ∪ B (f n) from biUnion_lt_succ _ n]
  choose! Φ hΦ hΦC using step
  let F : ℕ → Set M × (M → W) := fun n => Nat.rec (∅, s₀) (fun n p => Φ n p) n
  have hF : ∀ n, P n (F n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
      · simp [C]
      · change ContinuousOn s₀ (A ∪ ∅)
        rw [union_empty]
        exact continuousOn_iff_continuous_domRestrict.2 (s.continuous.congr fun a => (hs₀ a).symm)
      · rintro x (hx | hx)
        · exact (congrArg π (hs₀ ⟨x, hx⟩)).trans (hs ⟨x, hx⟩)
        · exact absurd hx (notMem_empty x)
    | succ n ih => exact hΦ n _ ih
  have hFC : ∀ n k, n ≤ k → EqOn (F k).2 (F n).2 (C n) := by
    intro n k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hk ih => exact fun x hx => (hΦC k _ (hF k) (biUnion_mono
        (fun i hi => lt_of_lt_of_le hi hk) (fun _ _ => le_rfl) hx)).trans (ih hx)
  have hcov : ∀ x, ∃ n, x ∈ interior (B (f n)) := fun x => by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_iUnion₂.1 (hTu.symm.subset (mem_univ x))
    exact ⟨n, hn⟩
  choose ν hν using hcov
  have hBC : ∀ n, B (f n) ⊆ C (n + 1) := fun n => subset_biUnion_of_mem (u := fun i => B (f i))
    n.lt_succ_self
  have hG : ∀ n, EqOn (fun x => (F (ν x + 1)).2 x) (F n).2 (C n) := by
    intro n x hx
    rcases le_total n (ν x + 1) with h | h
    · exact hFC _ _ h hx
    · exact (hFC _ _ h (hBC _ (interior_subset (hν x)))).symm
  refine ⟨⟨fun x => (F (ν x + 1)).2 x, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_,
    fun a => ?_⟩
  · have hx : B (f (ν x)) ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hν x)
    refine ((hF (ν x + 1)).2.1.continuousAt (Filter.mem_of_superset hx ?_)).congr
      (Filter.mem_of_superset hx fun z hz => (hG _ (hBC _ hz)).symm)
    exact (hBC _).trans ((hF _).1.trans (interior_subset.trans subset_union_right))
  · exact (hF _).2.2.1 x (Or.inr (interior_subset ((hF _).1 (hBC _ (interior_subset (hν x))))))
  · exact ((hF (ν a + 1)).2.2.2 a.2).trans (hs₀ a)

end SectionExtension
