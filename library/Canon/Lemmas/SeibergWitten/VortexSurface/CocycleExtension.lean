/-
Sections of complex line bundles over the product of the line with a compact space.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UnitInterval

/-!
# Extension of sections of line bundles

A complex line bundle over `ℝ × Y`, `Y` compact, is given by transition functions `g`. We extend a
continuous section without zeros from `s ≤ a` to all `s`: from one time to a slightly later one over
finitely many small sets of `Y` in turn, with a partition of unity.

## Main results

* `SeibergWitten.VortexSurface.exists_cocycle_extension`: the extension.
-/

open Filter Set Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The functions `f k` are a continuous section without zeros, over the set `A`, of the line bundle
with the transition functions `g`. -/
private structure IsCocycleSection (U : K → Set X) (g : K → K → X → ℂ) (A : Set X)
    (f : K → X → ℂ) : Prop where
  continuousOn (k : K) : ContinuousOn (f k) (U k ∩ A)
  ne_zero (k : K) (p : X) : p ∈ U k → p ∈ A → f k p ≠ 0
  mul_eq (k l : K) (p : X) : p ∈ U k ∩ U l → p ∈ A → f k p * g k l p = f l p

section Cocycle

variable {U : K → Set X} {g : K → K → X → ℂ} {A B : Set X} {f f' : K → X → ℂ}

/-- Sections can be restricted. -/
private theorem IsCocycleSection.mono (h : IsCocycleSection U g A f) (hB : B ⊆ A) :
    IsCocycleSection U g B f :=
  ⟨fun k => (h.continuousOn k).mono (inter_subset_inter_right _ hB),
    fun k p hk hp => h.ne_zero k p hk (hB hp), fun k l p hk hp => h.mul_eq k l p hk (hB hp)⟩

variable (hg : ∀ k l, ContinuousOn (g k l) (U k ∩ U l)) (hg0 : ∀ k l, ∀ p ∈ U k ∩ U l, g k l p ≠ 0)
  (hgc : ∀ k l m, ∀ p ∈ U k ∩ U l ∩ U m, g k l p * g l m p = g k m p)
include hg hg0 hgc

/-- A section extends to a set in the domain of one frame that has a retraction. -/
private theorem IsCocycleSection.exists_union (h : IsCocycleSection U g A f) (hA : IsClosed A)
    (hB : IsClosed B) {k : K} (hk : B ⊆ U k) {r : X → X} (hr : ContinuousOn r B)
    (hrA : ∀ p ∈ B, r p ∈ A ∩ B) (hr' : ∀ p ∈ A ∩ B, r p = p) :
    ∃ f', IsCocycleSection U g (A ∪ B) f' ∧ ∀ l, ∀ p ∈ A, f' l p = f l p := by
  classical
  have h1 (l : K) {p : X} (hl : p ∈ U l) (hp : p ∈ B) :
      (if p ∈ A then f l p else f k (r p) * g k l p) = f k (r p) * g k l p := by
    split_ifs with hA
    · rw [hr' p ⟨hA, hp⟩, h.mul_eq k l p ⟨hk hp, hl⟩ hA]
    · rfl
  refine ⟨fun l p => if p ∈ A then f l p else f k (r p) * g k l p, ⟨fun l => ?_, ?_, ?_⟩,
    fun l p hp => if_pos hp⟩
  · have h2 : ContinuousOn (fun p => if p ∈ A then f l p else f k (r p) * g k l p) (U l ∩ A) :=
      (h.continuousOn l).congr fun p hp => if_pos hp.2
    have h3 : ContinuousOn (fun p => if p ∈ A then f l p else f k (r p) * g k l p) (U l ∩ B) := by
      refine (((h.continuousOn k).comp (hr.mono inter_subset_right) fun p hp =>
        ⟨hk (hrA p hp.2).2, (hrA p hp.2).1⟩).mul ((hg k l).mono fun p hp =>
          ⟨hk hp.2, hp.1⟩)).congr fun p hp => h1 l hp.1 hp.2
    have h4 {C : Set X} (hC : IsClosed C) {F : X → ℂ} (hF : ContinuousOn F (U l ∩ C)) {p : X}
        (hp : p ∈ U l) : ContinuousWithinAt F (U l ∩ C) p := by
      by_cases hpC : p ∈ C
      · exact hF p ⟨hp, hpC⟩
      · exact continuousWithinAt_of_notMem_closure fun hp' =>
          hpC (closure_minimal inter_subset_right hC hp')
    rw [inter_union_distrib_left]
    exact fun p hp => (h4 hA h2 (hp.elim And.left And.left)).union
      (h4 hB h3 (hp.elim And.left And.left))
  · intro l p hl hp
    by_cases hpA : p ∈ A
    · simpa only [if_pos hpA] using h.ne_zero l p hl hpA
    · have hpB := hp.resolve_left hpA
      rw [h1 l hl hpB]
      exact mul_ne_zero (h.ne_zero k _ (hk (hrA p hpB).2) (hrA p hpB).1)
        (hg0 k l p ⟨hk hpB, hl⟩)
  · intro l m p hl hp
    by_cases hpA : p ∈ A
    · simpa only [if_pos hpA] using h.mul_eq l m p hl hpA
    · have hpB := hp.resolve_left hpA
      rw [h1 l hl.1 hpB, h1 m hl.2 hpB, mul_assoc, hgc k l m p ⟨⟨hk hpB, hl.1⟩, hl.2⟩]

end Cocycle

section Line

variable [CompactSpace Y] [T2Space Y] {U : K → Set (ℝ × Y)} {g : K → K → ℝ × Y → ℂ}
  {f : K → ℝ × Y → ℂ} (hg : ∀ k l, ContinuousOn (g k l) (U k ∩ U l))
  (hg0 : ∀ k l, ∀ p ∈ U k ∩ U l, g k l p ≠ 0)
  (hgc : ∀ k l m, ∀ p ∈ U k ∩ U l ∩ U m, g k l p * g l m p = g k m p)
include hg hg0 hgc

/-- A section extends over a slab that is covered by products in the domains of frames. -/
private theorem IsCocycleSection.exists_slab {b b' : ℝ} (hb : b ≤ b') {n : ℕ} {V : Fin n → Set Y}
    (hV : ∀ i, IsOpen (V i)) (hV' : univ ⊆ ⋃ i, V i) {κ : Fin n → K}
    (hVU : ∀ i, Icc b b' ×ˢ V i ⊆ U (κ i)) (h : IsCocycleSection U g {p | p.1 ≤ b} f) :
    ∃ f', IsCocycleSection U g {p | p.1 ≤ b'} f' ∧ ∀ l p, p.1 ≤ b → f' l p = f l p := by
  obtain ⟨θ, hθV, hθ1, hθ, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact hV isCompact_univ hV'
  have hθ1' (y : Y) : ∑ i, θ i y = 1 := by simpa using hθ1 (mem_univ y)
  set H : ℕ → Y → ℝ := fun j y => b + (b' - b) * ∑ i : Fin n, if (i : ℕ) < j then θ i y else 0
  have hHc (j : ℕ) : Continuous (H j) := continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ fun i _ => by split_ifs <;> fun_prop))
  have hHb (j : ℕ) (y : Y) : H j y ∈ Icc b b' := by
    have h1 : 0 ≤ ∑ i : Fin n, if (i : ℕ) < j then θ i y else 0 := Finset.sum_nonneg fun i _ => by
      split_ifs
      exacts [(hθ i y).1, le_rfl]
    have h2 : ∑ i : Fin n, (if (i : ℕ) < j then θ i y else 0) ≤ 1 :=
      (Finset.sum_le_sum fun i _ => by
        split_ifs
        exacts [le_rfl, (hθ i y).1]).trans_eq (hθ1' y)
    constructor <;> nlinarith
  have hHs (j : ℕ) (hj : j < n) (y : Y) : H (j + 1) y = H j y + (b' - b) * θ ⟨j, hj⟩ y := by
    simp only [H, add_assoc, ← mul_add]
    congr 2
    have h1 (i : Fin n) : (if (i : ℕ) < j + 1 then θ i y else 0) =
        (if (i : ℕ) < j then θ i y else 0) + if i = ⟨j, hj⟩ then θ i y else 0 := by
      rcases lt_trichotomy (i : ℕ) j with h1 | h1 | h1
      · simp [h1, h1.trans (Nat.lt_succ_self j), Fin.ext_iff, h1.ne]
      · simp [h1, Fin.ext_iff]
      · simp [h1.not_gt, Fin.ext_iff, h1.ne', (Nat.succ_le_of_lt h1).not_gt]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have key (j : ℕ) (hj : j ≤ n) : ∃ f', IsCocycleSection U g {p | p.1 ≤ H j p.2} f' ∧
      ∀ l p, p.1 ≤ b → f' l p = f l p := by
    induction j with
    | zero => exact ⟨f, h.mono fun p hp => by simpa [H] using hp, fun _ _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨f₁, h₁, hf₁⟩ := ih (by omega)
      have hθj (y : Y) : H j y ≤ H (j + 1) y := by
        rw [hHs j hj]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hb) (hθ _ y).1)
      obtain ⟨f₂, h₂, hf₂⟩ := h₁.exists_union (B := {p | p.2 ∈ tsupport (θ ⟨j, hj⟩) ∧
        H j p.2 ≤ p.1 ∧ p.1 ≤ H (j + 1) p.2}) (k := κ ⟨j, hj⟩) (r := fun p => (H j p.2, p.2)) hg hg0
        hgc (isClosed_le continuous_fst ((hHc j).comp continuous_snd))
        (((isClosed_tsupport _).preimage continuous_snd).inter
          ((isClosed_le ((hHc j).comp continuous_snd) continuous_fst).inter
            (isClosed_le continuous_fst ((hHc (j + 1)).comp continuous_snd))))
        (fun p hp => hVU _ ⟨⟨(hHb j _).1.trans hp.2.1, hp.2.2.trans (hHb (j + 1) _).2⟩, hθV _ hp.1⟩)
        (((hHc j).comp continuous_snd).prodMk continuous_snd).continuousOn
        (fun p hp => ⟨le_refl (H j p.2), hp.1, le_refl (H j p.2), hθj _⟩)
        (fun p hp => Prod.ext (hp.2.2.1.antisymm hp.1) rfl)
      refine ⟨f₂, h₂.mono fun p hp => ?_, fun l p hp => ?_⟩
      · rcases le_or_gt p.1 (H j p.2) with h3 | h3
        · exact Or.inl h3
        · refine Or.inr ⟨subset_tsupport _ fun h4 => ?_, h3.le, hp⟩
          have h5 : p.1 ≤ H (j + 1) p.2 := hp
          rw [hHs j hj, h4, mul_zero, add_zero] at h5
          exact h3.not_ge h5
      · rw [hf₂ l p (hp.trans (hHb j _).1), hf₁ l p hp]
  obtain ⟨f', h', hf'⟩ := key n le_rfl
  refine ⟨f', h'.mono fun p hp => ?_, hf'⟩
  have h1 : H n p.2 = b' := by
    simp only [H, Fin.is_lt, if_true, hθ1', mul_one, add_sub_cancel]
  exact hp.trans_eq h1.symm

/-- A section over the past extends to later times. -/
private theorem IsCocycleSection.exists_le (hU : ∀ k, IsOpen (U k)) (hU' : ⋃ k, U k = univ)
    {b b' : ℝ} (hb : b ≤ b') (h : IsCocycleSection U g {p | p.1 ≤ b} f) :
    ∃ f', IsCocycleSection U g {p | p.1 ≤ b'} f' ∧ ∀ l p, p.1 ≤ b → f' l p = f l p := by
  have h1 (s : ℝ) : ∃ ε > 0, ∀ b b', s - ε ≤ b → b ≤ b' → b' ≤ s + ε →
      ∀ f, IsCocycleSection U g {p | p.1 ≤ b} f →
        ∃ f', IsCocycleSection U g {p | p.1 ≤ b'} f' ∧ ∀ l p, p.1 ≤ b → f' l p = f l p := by
    have h1 (y : Y) : ∃ k, ∃ V, IsOpen V ∧ y ∈ V ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), Icc (s - ε) (s + ε) ×ˢ V ⊆ U k := by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hU' ▸ mem_univ (s, y))
      obtain ⟨I, V, hI, hV, hsI, hyV, hIV⟩ := isOpen_prod_iff.1 (hU k) s y hk
      refine ⟨k, V, hV, hyV, ?_⟩
      obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 hI s hsI
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      refine (prod_mono_left fun t ht => hδI ?_).trans hIV
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hε.2]
    choose κ V hV hyV hκ using h1
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV fun y _ =>
      mem_iUnion.2 ⟨y, hyV y⟩
    obtain ⟨ε, hε, hε0⟩ := (((Finset.eventually_all t).2 fun y _ => hκ y).and
      self_mem_nhdsWithin).exists
    refine ⟨ε, hε0, fun b b' hb h2 hb' f h => h.exists_slab (V := fun i => V (t.equivFin.symm i))
      hg hg0 hgc h2 (fun i => hV _) (fun y hy => ?_) (κ := fun i => κ (t.equivFin.symm i)) fun i =>
        (prod_mono_left (Icc_subset_Icc hb hb')).trans (hε _ (t.equivFin.symm i).2)⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, by simpa using hyz⟩
  choose ε hε h1 using h1
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hb
    (c := fun s => Subtype.val ⁻¹' Ioo (s - ε s) (s + ε s))
    (fun s => isOpen_Ioo.preimage continuous_subtype_val)
    fun x _ => mem_iUnion.2 ⟨x, sub_lt_self _ (hε _), lt_add_of_pos_right _ (hε _)⟩
  have h2 (n : ℕ) : ∃ f', IsCocycleSection U g {p | p.1 ≤ t n} f' ∧
      ∀ l p, p.1 ≤ b → f' l p = f l p := by
    induction n with
    | zero => exact ⟨f, by rwa [ht0], fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨f₁, h₁, hf₁⟩ := ih
      obtain ⟨s, hs⟩ := ht n
      obtain ⟨f₂, h₂, hf₂⟩ := h1 s (t n) (t (n + 1)) (hs ⟨le_rfl, htm n.le_succ⟩).1.le
        (htm n.le_succ) (hs ⟨htm n.le_succ, le_rfl⟩).2.le f₁ h₁
      exact ⟨f₂, h₂, fun l p hp => by rw [hf₂ l p (hp.trans (t n).2.1), hf₁ l p hp]⟩
  simpa only [hm m le_rfl] using h2 m

end Line

/-- **Extension of sections.** A section without zeros of a complex line bundle over the product of
the line with a compact space, given by transition functions, extends from a half line to the
line. -/
theorem exists_cocycle_extension {Y K : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {U : K → Set (ℝ × Y)} (hU : ∀ k, IsOpen (U k)) (hU' : ⋃ k, U k = univ)
    {g : K → K → ℝ × Y → ℂ} (hg : ∀ k l, ContinuousOn (g k l) (U k ∩ U l))
    (hg0 : ∀ k l, ∀ p ∈ U k ∩ U l, g k l p ≠ 0)
    (hgc : ∀ k l m, ∀ p ∈ U k ∩ U l ∩ U m, g k l p * g l m p = g k m p) {a : ℝ}
    {f : K → ℝ × Y → ℂ} (hf : ∀ k, ContinuousOn (f k) (U k ∩ {p | p.1 ≤ a}))
    (hf0 : ∀ k, ∀ p ∈ U k, p.1 ≤ a → f k p ≠ 0)
    (hfg : ∀ k l, ∀ p ∈ U k ∩ U l, p.1 ≤ a → f k p * g k l p = f l p) :
    ∃ F : K → ℝ × Y → ℂ, (∀ k, ContinuousOn (F k) (U k)) ∧ (∀ k, ∀ p ∈ U k, F k p ≠ 0) ∧
      (∀ k l, ∀ p ∈ U k ∩ U l, F k p * g k l p = F l p) ∧
      ∀ k, ∀ p ∈ U k, p.1 ≤ a → F k p = f k p := by
  have h1 (n : ℕ) (G : {f // IsCocycleSection U g {p | p.1 ≤ a + n} f}) :
      ∃ G' : {f // IsCocycleSection U g {p | p.1 ≤ a + (n + 1 : ℕ)} f},
        ∀ l p, p.1 ≤ a + n → G'.1 l p = G.1 l p := by
    obtain ⟨f', h', hf'⟩ := G.2.exists_le hg hg0 hgc hU hU'
      (add_le_add_right (Nat.cast_le.2 n.le_succ) a : a + n ≤ a + (n + 1 : ℕ))
    exact ⟨⟨f', h'⟩, hf'⟩
  choose step hstep using h1
  let G (n : ℕ) : {f // IsCocycleSection U g {p | p.1 ≤ a + n} f} :=
    Nat.rec ⟨f, by simpa using ⟨hf, hf0, hfg⟩⟩ step n
  have hG (n m : ℕ) (l : K) (p : ℝ × Y) (hp : p.1 ≤ a + n) (hnm : n ≤ m) :
      (G m).1 l p = (G n).1 l p := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      exact hstep m (G m) l p (hp.trans (by gcongr))
  have hN (p : ℝ × Y) : p.1 ≤ a + ⌈p.1 - a⌉₊ := by linarith [Nat.le_ceil (p.1 - a)]
  have hG' (m : ℕ) (l : K) (p : ℝ × Y) (hp : p.1 ≤ a + m) :
      (G ⌈p.1 - a⌉₊).1 l p = (G m).1 l p :=
    (hG _ _ l p (hN p) (Nat.ceil_le.2 (by linarith))).symm
  refine ⟨fun k p => (G ⌈p.1 - a⌉₊).1 k p, fun k p hp => ?_, fun k p hp =>
    (G _).2.ne_zero k p hp (hN p), fun k l p hp => ?_, fun k p hp h1 => ?_⟩
  · have h1 : p.1 < a + (⌈p.1 - a⌉₊ + 1 : ℕ) := by push_cast; linarith [hN p]
    have h2 : ∀ᶠ q : ℝ × Y in 𝓝 p, q.1 < a + (⌈p.1 - a⌉₊ + 1 : ℕ) :=
      continuousAt_fst.eventually_lt continuousAt_const h1
    refine (ContinuousAt.congr (((G (⌈p.1 - a⌉₊ + 1)).2.continuousOn k).continuousAt
      (inter_mem ((hU k).mem_nhds hp) (h2.mono fun q hq => le_of_lt hq)))
      ?_).continuousWithinAt
    filter_upwards [h2] with q hq using (hG' _ k q hq.le).symm
  · exact (G _).2.mul_eq k l p hp (hN p)
  · exact hG' 0 k p (by simpa using h1)

end SeibergWitten.VortexSurface
