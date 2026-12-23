/-
Two closed pieces of a space meeting along a two-sided collar, and deformations along the collar.
-/
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.Splitting
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Seams

A seam in a compact space is a decomposition into two closed pieces which meet in the middle level
of an open two-sided collar of a compact space.  Moving the collar parameter gives deformations of
the whole space: one that pushes a neighbourhood of the first piece onto it, one for the second
piece, and one that flattens a band of the collar to the seam and keeps both pieces.

## Main definitions

* `FarTopology.Rho.Seam X M`: the pieces and the collar.
* `FarTopology.Rho.Seam.push`: the deformation of a change of the parameter.
* `FarTopology.Rho.Seam.collapseA`, `FarTopology.Rho.Seam.collapseB`: the two collapses.
* `FarTopology.Rho.Seam.flatten`: the map that flattens the band.
-/

open Set Function Topology TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

/-- Two closed pieces of `X` that meet in the middle level of a two-sided collar `ℝ × M`. -/
structure Seam (X M : Type) [TopologicalSpace X] [TopologicalSpace M] where
  /-- The first piece. -/
  A : Set X
  /-- The second piece. -/
  B : Set X
  /-- The collar. -/
  collar : C(ℝ × M, X)
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding collar
  /-- The first piece is closed. -/
  isClosed_A : IsClosed A
  /-- The second piece is closed. -/
  isClosed_B : IsClosed B
  /-- The pieces cover. -/
  union : A ∪ B = univ
  /-- They meet in the middle level only. -/
  inter : A ∩ B ⊆ range fun y => collar (0, y)
  /-- The first piece is the non-negative side of the collar. -/
  mem_A : ∀ s y, collar (s, y) ∈ A ↔ 0 ≤ s
  /-- The second piece is the non-positive side. -/
  mem_B : ∀ s y, collar (s, y) ∈ B ↔ s ≤ 0

namespace Seam

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] (S : Seam X M)

/-- The middle level. -/
def mid : C(M, X) := S.collar.comp ⟨fun y => (0, y), by fun_prop⟩

/-- The middle level at a point. -/
@[simp]
theorem mid_apply (y : M) : S.mid y = S.collar (0, y) := rfl

/-- The pieces meet exactly in the middle level. -/
theorem inter_eq : S.A ∩ S.B = range S.mid :=
  S.inter.antisymm (range_subset_iff.2 fun y => ⟨(S.mem_A 0 y).2 le_rfl, (S.mem_B 0 y).2 le_rfl⟩)

/-- The middle level is an embedding. -/
theorem isEmbedding_mid : IsEmbedding S.mid :=
  S.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkRight (0 : ℝ))

/-- The change of parameter on the first side: it is zero on `[-1, 0]` and the identity off
`(-2, 0)`. -/
def stepA (s : ℝ) : ℝ := max s (min 0 (2 * s + 2))

/-- The change of parameter on the second side. -/
def stepB (s : ℝ) : ℝ := -stepA (-s)

/-- The first change is continuous. -/
@[fun_prop]
theorem continuous_stepA : Continuous stepA := by unfold stepA; fun_prop

/-- The second change is continuous. -/
@[fun_prop]
theorem continuous_stepB : Continuous stepB := by unfold stepB; fun_prop

/-- The first change fixes the non-negative parameters. -/
theorem stepA_of_nonneg {s : ℝ} (hs : 0 ≤ s) : stepA s = s :=
  max_eq_left ((min_le_left _ _).trans hs)

/-- The first change fixes the parameters at most `-2`. -/
theorem stepA_of_le {s : ℝ} (hs : s ≤ -2) : stepA s = s :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The first change is zero on `[-1, 0]`. -/
theorem stepA_of_mem {s : ℝ} (h₁ : -1 ≤ s) (h₀ : s ≤ 0) : stepA s = 0 := by
  rw [stepA, min_eq_left (by linarith), max_eq_right h₀]

/-- The first change keeps non-positive parameters so. -/
theorem stepA_nonpos {s : ℝ} (hs : s ≤ 0) : stepA s ≤ 0 := max_le hs (min_le_left _ _)

/-- The second change fixes the non-positive parameters. -/
theorem stepB_of_nonpos {s : ℝ} (hs : s ≤ 0) : stepB s = s := by
  rw [stepB, stepA_of_nonneg (by linarith), neg_neg]

/-- The second change fixes the parameters at least `2`. -/
theorem stepB_of_le {s : ℝ} (hs : 2 ≤ s) : stepB s = s := by
  rw [stepB, stepA_of_le (by linarith), neg_neg]

/-- The second change keeps non-negative parameters so. -/
theorem stepB_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stepB s :=
  neg_nonneg.2 (stepA_nonpos (by linarith))

/-- The second change is zero on `[0, 1]`. -/
theorem stepB_of_mem {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : stepB s = 0 := by
  rw [stepB, stepA_of_mem (by linarith) (by linarith), neg_zero]

open Classical in
/-- The deformation of `X` that moves the collar parameter towards `g`, as a function. -/
def pushFun (g : ℝ → ℝ) (p : ℝ × X) : X :=
  if h : p.2 ∈ range S.collar then
    S.collar (h.choose.1 + max 0 (min p.1 1) * (g h.choose.1 - h.choose.1), h.choose.2)
  else p.2

/-- The deformation on the collar. -/
theorem pushFun_collar (g : ℝ → ℝ) (t s : ℝ) (y : M) :
    S.pushFun g (t, S.collar (s, y)) = S.collar (s + max 0 (min t 1) * (g s - s), y) := by
  have h : S.collar (s, y) ∈ range S.collar := mem_range_self _
  have e := S.isOpenEmbedding.injective h.choose_spec
  rw [pushFun, dif_pos h, e]

/-- The deformation off the collar. -/
theorem pushFun_of_notMem (g : ℝ → ℝ) (t : ℝ) {x : X} (hx : x ∉ range S.collar) :
    S.pushFun g (t, x) = x := dif_neg hx

variable [T2Space X] [CompactSpace M]

/-- The deformation is continuous when the change of parameter is and has bounded support. -/
theorem continuous_pushFun {g : ℝ → ℝ} (hg : Continuous g) (hg2 : ∀ s, 2 ≤ |s| → g s = s) :
    Continuous (S.pushFun g) := by
  set K : Set X := S.collar '' (Icc (-2) 2 ×ˢ univ)
  have hK : IsClosed K :=
    ((isCompact_Icc.prod isCompact_univ).image S.collar.continuous).isClosed
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  by_cases hx : x ∈ range S.collar
  · obtain ⟨⟨s, y⟩, rfl⟩ := hx
    have he : IsOpenEmbedding (Prod.map id S.collar : ℝ × ℝ × M → ℝ × X) :=
      IsOpenEmbedding.id.prodMap S.isOpenEmbedding
    refine (he.continuousAt_iff (x := (t, s, y))).1 ?_
    have h : S.pushFun g ∘ Prod.map id S.collar =
        fun q : ℝ × ℝ × M => S.collar (q.2.1 + max 0 (min q.1 1) * (g q.2.1 - q.2.1), q.2.2) :=
      funext fun q => S.pushFun_collar g q.1 q.2.1 q.2.2
    rw [h]
    fun_prop
  · have hmem : (univ : Set ℝ) ×ˢ Kᶜ ∈ 𝓝 (t, x) :=
      (isOpen_univ.prod hK.isOpen_compl).mem_nhds
        ⟨trivial, fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩⟩
    refine continuous_snd.continuousAt.congr (Filter.eventually_of_mem hmem fun p hp => ?_)
    by_cases hp2 : p.2 ∈ range S.collar
    · obtain ⟨⟨s, y⟩, hs⟩ := hp2
      have hs2 : 2 ≤ |s| := by
        by_contra hcon
        have := abs_lt.1 (not_le.1 hcon)
        exact hp.2 ⟨(s, y), ⟨⟨this.1.le, this.2.le⟩, trivial⟩, hs⟩
      calc p.2 = S.collar (s, y) := hs.symm
        _ = S.pushFun g (p.1, S.collar (s, y)) := by simp [pushFun_collar, hg2 s hs2]
        _ = S.pushFun g p := by rw [hs]
    · exact (S.pushFun_of_notMem g p.1 hp2).symm

/-- The deformation of a change of parameter with bounded support. -/
def push (g : ℝ → ℝ) (hg : Continuous g) (hg2 : ∀ s, 2 ≤ |s| → g s = s) : C(ℝ × X, X) :=
  ⟨S.pushFun g, S.continuous_pushFun hg hg2⟩

variable {g : ℝ → ℝ} (hg : Continuous g) (hg2 : ∀ s, 2 ≤ |s| → g s = s)

/-- The deformation starts at the identity. -/
theorem push_zero (x : X) : S.push g hg hg2 (0, x) = x := by
  by_cases hx : x ∈ range S.collar
  · obtain ⟨⟨s, y⟩, rfl⟩ := hx
    exact (S.pushFun_collar g 0 s y).trans (by simp)
  · exact S.pushFun_of_notMem g 0 hx

/-- The end of the deformation on the collar. -/
theorem push_one_collar (s : ℝ) (y : M) :
    S.push g hg hg2 (1, S.collar (s, y)) = S.collar (g s, y) :=
  (S.pushFun_collar g 1 s y).trans (by simp)

/-- A change of parameter that keeps the non-negative ones so keeps the first piece. -/
theorem push_mem_A (h : ∀ s, 0 ≤ s → 0 ≤ g s) (t : ℝ) {x : X} (hx : x ∈ S.A) :
    S.push g hg hg2 (t, x) ∈ S.A := by
  by_cases hc : x ∈ range S.collar
  · obtain ⟨⟨s, y⟩, rfl⟩ := hc
    have hs := (S.mem_A s y).1 hx
    show S.pushFun g (t, _) ∈ S.A
    rw [S.pushFun_collar, S.mem_A]
    nlinarith [h s hs, le_max_left 0 (min t 1), max_le zero_le_one (min_le_right t 1)]
  · rwa [show S.push g hg hg2 (t, x) = x from S.pushFun_of_notMem g t hc]

/-- A change of parameter that keeps the non-positive ones so keeps the second piece. -/
theorem push_mem_B (h : ∀ s, s ≤ 0 → g s ≤ 0) (t : ℝ) {x : X} (hx : x ∈ S.B) :
    S.push g hg hg2 (t, x) ∈ S.B := by
  by_cases hc : x ∈ range S.collar
  · obtain ⟨⟨s, y⟩, rfl⟩ := hc
    have hs := (S.mem_B s y).1 hx
    show S.pushFun g (t, _) ∈ S.B
    rw [S.pushFun_collar, S.mem_B]
    nlinarith [h s hs, le_max_left 0 (min t 1), max_le zero_le_one (min_le_right t 1)]
  · rwa [show S.push g hg hg2 (t, x) = x from S.pushFun_of_notMem g t hc]

/-- A change of parameter that fixes the non-negative ones fixes the first piece. -/
theorem push_of_mem_A (h : ∀ s, 0 ≤ s → g s = s) (t : ℝ) {x : X} (hx : x ∈ S.A) :
    S.push g hg hg2 (t, x) = x := by
  by_cases hc : x ∈ range S.collar
  · obtain ⟨⟨s, y⟩, rfl⟩ := hc
    exact (S.pushFun_collar g t s y).trans (by simp [h s ((S.mem_A s y).1 hx)])
  · exact S.pushFun_of_notMem g t hc

/-- A change of parameter that fixes the non-positive ones fixes the second piece. -/
theorem push_of_mem_B (h : ∀ s, s ≤ 0 → g s = s) (t : ℝ) {x : X} (hx : x ∈ S.B) :
    S.push g hg hg2 (t, x) = x := by
  by_cases hc : x ∈ range S.collar
  · obtain ⟨⟨s, y⟩, rfl⟩ := hc
    exact (S.pushFun_collar g t s y).trans (by simp [h s ((S.mem_B s y).1 hx)])
  · exact S.pushFun_of_notMem g t hc

/-- The first piece with the band of width one. -/
def nhdA : Set X := S.A ∪ S.collar '' (Ioi (-1) ×ˢ univ)

/-- The second piece with the band of width one. -/
def nhdB : Set X := S.B ∪ S.collar '' (Iio 1 ×ˢ univ)

omit [T2Space X] [CompactSpace M] in
/-- The thickened first piece is open. -/
theorem isOpen_nhdA : IsOpen S.nhdA := by
  have h : S.nhdA = S.Bᶜ ∪ S.collar '' (Ioi (-1) ×ˢ univ) := by
    ext x
    refine ⟨fun hx => hx.elim (fun hA => ?_) Or.inr, fun hx => hx.elim (fun hB => ?_) Or.inr⟩
    · by_cases hB : x ∈ S.B
      · obtain ⟨y, rfl⟩ := S.inter ⟨hA, hB⟩
        exact Or.inr ⟨(0, y), ⟨show (-1 : ℝ) < 0 by norm_num, trivial⟩, rfl⟩
      · exact Or.inl hB
    · exact Or.inl ((S.union.symm.subset (mem_univ x)).resolve_right hB)
  rw [h]
  exact S.isClosed_B.isOpen_compl.union
    (S.isOpenEmbedding.isOpenMap _ (isOpen_Ioi.prod isOpen_univ))

omit [T2Space X] [CompactSpace M] in
/-- The thickened second piece is open. -/
theorem isOpen_nhdB : IsOpen S.nhdB := by
  have h : S.nhdB = S.Aᶜ ∪ S.collar '' (Iio 1 ×ˢ univ) := by
    ext x
    refine ⟨fun hx => hx.elim (fun hB => ?_) Or.inr, fun hx => hx.elim (fun hA => ?_) Or.inr⟩
    · by_cases hA : x ∈ S.A
      · obtain ⟨y, rfl⟩ := S.inter ⟨hA, hB⟩
        exact Or.inr ⟨(0, y), ⟨show (0 : ℝ) < 1 by norm_num, trivial⟩, rfl⟩
      · exact Or.inl hA
    · exact Or.inl ((S.union.symm.subset (mem_univ x)).resolve_left hA)
  rw [h]
  exact S.isClosed_A.isOpen_compl.union
    (S.isOpenEmbedding.isOpenMap _ (isOpen_Iio.prod isOpen_univ))

omit [T2Space X] [CompactSpace M] in
/-- Off the middle level a piece is open, so the neighbourhood and the other piece cover. -/
theorem interior_nhdA_union_interior : interior S.nhdA ∪ interior S.B = univ := by
  rw [S.isOpen_nhdA.interior_eq]
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ S.A
  · exact Or.inl (Or.inl hx)
  · refine Or.inr (interior_maximal ?_ S.isClosed_A.isOpen_compl hx)
    exact fun z hz => (S.union.symm.subset (mem_univ z)).resolve_left hz

omit [T2Space X] [CompactSpace M] in
/-- The same with the pieces exchanged. -/
theorem interior_nhdB_union_interior : interior S.nhdB ∪ interior S.A = univ := by
  rw [S.isOpen_nhdB.interior_eq]
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ S.B
  · exact Or.inl (Or.inl hx)
  · refine Or.inr (interior_maximal ?_ S.isClosed_B.isOpen_compl hx)
    exact fun z hz => (S.union.symm.subset (mem_univ z)).resolve_right hz

/-- The collapse onto the first piece. -/
def collapseA : Collapse S.A S.B where
  U := S.nhdA
  subset := subset_union_left
  cover := S.interior_nhdA_union_interior
  H := S.push stepA continuous_stepA fun s hs => (le_abs.1 hs).elim
    (fun h => stepA_of_nonneg (by linarith)) fun h => stepA_of_le (by linarith)
  zero := S.push_zero _ _
  fixed _ hx t := S.push_of_mem_A _ _ (fun _ => stepA_of_nonneg) t hx
  mapsU x hx := by
    rcases hx with hx | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
    · exact S.push_mem_A _ _ (fun s hs => by rwa [stepA_of_nonneg hs]) 1 hx
    · rw [S.push_one_collar, S.mem_A]
      by_cases h0 : 0 ≤ s
      · rwa [stepA_of_nonneg h0]
      · exact (stepA_of_mem (le_of_lt hs) (not_le.1 h0).le).ge
  mapsB _ hx := S.push_mem_B _ _ (fun _ => stepA_nonpos) 1 hx

/-- The collapse onto the second piece. -/
def collapseB : Collapse S.B S.A where
  U := S.nhdB
  subset := subset_union_left
  cover := S.interior_nhdB_union_interior
  H := S.push stepB continuous_stepB fun s hs => (le_abs.1 hs).elim
    (fun h => stepB_of_le h) fun h => stepB_of_nonpos (by linarith)
  zero := S.push_zero _ _
  fixed _ hx t := S.push_of_mem_B _ _ (fun _ => stepB_of_nonpos) t hx
  mapsU x hx := by
    rcases hx with hx | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
    · exact S.push_mem_B _ _ (fun s hs => by rwa [stepB_of_nonpos hs]) 1 hx
    · rw [S.push_one_collar, S.mem_B]
      by_cases h0 : s ≤ 0
      · rwa [stepB_of_nonpos h0]
      · exact (stepB_of_mem (not_le.1 h0).le (le_of_lt hs)).le
  mapsB _ hx := S.push_mem_A _ _ (fun _ => stepB_nonneg) 1 hx

/-- The deformation that flattens the band `[-1, 1]` to the seam. -/
def flatten : C(ℝ × X, X) :=
  S.push (stepA ∘ stepB) (continuous_stepA.comp continuous_stepB) fun s hs => by
    rcases le_abs.1 hs with h | h
    · rw [comp_apply, stepB_of_le h, stepA_of_nonneg (by linarith)]
    · rw [comp_apply, stepB_of_nonpos (by linarith), stepA_of_le (by linarith)]

/-- The flattening starts at the identity. -/
theorem flatten_zero (x : X) : S.flatten (0, x) = x := S.push_zero _ _ x

/-- The flattening keeps the first piece. -/
theorem flatten_mem_A (t : ℝ) {x : X} (hx : x ∈ S.A) : S.flatten (t, x) ∈ S.A :=
  S.push_mem_A _ _ (fun s hs => by rw [comp_apply, stepA_of_nonneg (stepB_nonneg hs)]
                                   exact stepB_nonneg hs) t hx

/-- The flattening keeps the second piece. -/
theorem flatten_mem_B (t : ℝ) {x : X} (hx : x ∈ S.B) : S.flatten (t, x) ∈ S.B :=
  S.push_mem_B _ _ (fun s hs => by rw [comp_apply, stepB_of_nonpos hs]
                                   exact stepA_nonpos hs) t hx

/-- The band is flattened to the middle level. -/
theorem flatten_one_collar {s : ℝ} (h₁ : -1 ≤ s) (h₂ : s ≤ 1) (y : M) :
    S.flatten (1, S.collar (s, y)) = S.mid y := by
  rw [flatten, S.push_one_collar, mid_apply, comp_apply]
  rcases le_total 0 s with h | h
  · rw [stepB_of_mem h h₂, stepA_of_nonneg le_rfl]
  · rw [stepB_of_nonpos h, stepA_of_mem h₁ h]

/-- The flattening fixes the middle level. -/
theorem flatten_mid (t : ℝ) (y : M) : S.flatten (t, S.mid y) = S.mid y := by
  show S.pushFun _ (t, S.collar (0, y)) = S.collar (0, y)
  rw [S.pushFun_collar, comp_apply, stepB_of_nonpos le_rfl, stepA_of_nonneg le_rfl]
  simp

/-- The thickened first piece is flattened into the first piece. -/
theorem flatten_one_nhdA {x : X} (hx : x ∈ S.nhdA) : S.flatten (1, x) ∈ S.A := by
  rcases hx with hx | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
  · exact S.flatten_mem_A 1 hx
  · by_cases h0 : 0 ≤ s
    · exact S.flatten_mem_A 1 ((S.mem_A s y).2 h0)
    · rw [S.flatten_one_collar (le_of_lt hs) (by linarith [not_le.1 h0]), mid_apply, S.mem_A]

/-- The thickened second piece is flattened into the second piece. -/
theorem flatten_one_nhdB {x : X} (hx : x ∈ S.nhdB) : S.flatten (1, x) ∈ S.B := by
  rcases hx with hx | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
  · exact S.flatten_mem_B 1 hx
  · by_cases h0 : s ≤ 0
    · exact S.flatten_mem_B 1 ((S.mem_B s y).2 h0)
    · rw [S.flatten_one_collar (by linarith [not_le.1 h0]) (le_of_lt hs), mid_apply, S.mem_B]

omit [T2Space X] [CompactSpace M] in
/-- The two thickenings cover. -/
theorem nhdA_union_nhdB : S.nhdA ∪ S.nhdB = univ :=
  eq_univ_of_forall fun x => (S.union.symm.subset (mem_univ x)).imp Or.inl Or.inl

omit [T2Space X] [CompactSpace M] in
/-- They meet in the band. -/
theorem nhdA_inter_nhdB_subset : S.nhdA ∩ S.nhdB ⊆ S.collar '' (Icc (-1) 1 ×ˢ univ) := by
  rintro x ⟨hA | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩, hB⟩
  · rcases hB with hB | ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
    · obtain ⟨y, rfl⟩ := S.inter ⟨hA, hB⟩
      exact ⟨(0, y), ⟨by norm_num, trivial⟩, rfl⟩
    · exact ⟨(s, y), ⟨⟨by linarith [(S.mem_A s y).1 hA], le_of_lt hs⟩, trivial⟩, rfl⟩
  · rcases hB with hB | ⟨⟨s', y'⟩, ⟨hs', -⟩, h⟩
    · exact ⟨(s, y), ⟨⟨le_of_lt hs, by linarith [(S.mem_B s y).1 hB]⟩, trivial⟩, rfl⟩
    · cases S.isOpenEmbedding.injective h
      exact ⟨_, ⟨⟨le_of_lt hs, le_of_lt hs'⟩, trivial⟩, rfl⟩

end Seam

end FarTopology.Rho
