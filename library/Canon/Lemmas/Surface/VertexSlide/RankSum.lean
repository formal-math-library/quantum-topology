/-
The points of a subset on a side of a face are the cut points of its cut curves, once each.
-/
import Canon.Lemmas.Surface.VertexSlide.States

/-!
# Summing over the points on a side

Let the subset `C` of a triangulated surface be swept out by finitely many pairwise disjoint
cut curves.  Every point of `C` on the side `k` of a face `g` is the starting point of exactly
one piece in a period of exactly one of the curves: a piece of `g` which starts on the side
`k`, or a piece of the face on the other side of the edge.  So a sum over these pieces of a
function of the rank of the point, counted along the side `k` of `g`, is the sum of the
function over all ranks.

## Main statements

* `Surface.IdealTriangulation.IsCutCurveOf.sum_rank_eq`: the sum formula.
-/

open Set

namespace Surface

open IdealRealization

namespace IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] {lam : IdealTriangulation S F E}
  {C : Set S} {n : ℕ} {δ : Fin n → ℝ → S} {M : Fin n → ℕ} {T : Fin n → ℤ → ℝ}
  {G : Fin n → ℤ → F} {A B : Fin n → ℤ → Fin 3} {Y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- The state `P` is the state of the piece `j` of a cut curve, or that state seen from the
other side of its edge: the piece starts at the point of `P`. -/
private def Hits (lam : IdealTriangulation S F E) (C : Set S) (t : ℤ → ℝ) (f : ℤ → F)
    (a : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) (j : ℤ) (P : F × Fin 3 × ℕ) : Prop :=
  P = lam.cutState C t f a y j ∨
    P = stateRev lam.side (fun g k => (lam.sideParams C g k).ncard) (lam.cutState C t f a y j)

/-- The state of a piece of a cut curve of `C`, and that state seen from the other side of its
edge, are states in the starting point of the piece. -/
private theorem Hits.isStateIn {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
    {y : ℤ → ℝ → Fin 3 → ℝ} (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    (h : lam.IsCutCurveOf C γ m t f a b y) {j : ℤ} {P : F × Fin 3 × ℕ}
    (hP : Hits lam C t f a y j P) : lam.IsStateIn C {γ (t j)} P := by
  have h0 : lam.IsStateIn C {γ (t j)} (lam.cutState C t f a y j) :=
    ⟨γ (t j), rfl, y j (t j) (a j + 1), h.cut.isSidePoint_start j, rfl⟩
  have hA : ({γ (t j)} : Set S) ⊆ C := singleton_subset_iff.2 (h.subset (mem_range_self _))
  rcases hP with rfl | rfl
  · exact h0
  · exact h0.stateRev hb hA h.finite

open Classical in
/-- The term of a piece in the sum over the pieces is a sum over the ranks: the piece
contributes at the rank of its starting point on the given side. -/
private theorem term_eq_sum {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
    {y : ℤ → ℝ → Fin 3 → ℝ} {N : Type*} [AddCommMonoid N]
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) (h : lam.IsCutCurveOf C γ m t f a b y)
    (g : F) (k : Fin 3) (Φ : ℕ → N) (j : ℤ) :
    (if (f j, a j) = (g, k) then Φ (lam.cutState C t f a y j).2.2
      else if (f j, a j) = partner lam.side g k then
        Φ ((lam.sideParams C g k).ncard - 1 - (lam.cutState C t f a y j).2.2)
      else 0) =
      ∑ ρ ∈ Finset.range (lam.sideParams C g k).ncard,
        if Hits lam C t f a y j (g, k, ρ) then Φ ρ else 0 := by
  have hlt := h.cutState_lt j
  have hst : lam.cutState C t f a y j = (f j, a j, (lam.cutState C t f a y j).2.2) := rfl
  set r := (lam.cutState C t f a y j).2.2 with hr
  have hlt' : r < (lam.sideParams C (f j) (a j)).ncard := hlt
  obtain ⟨hpne, -⟩ := partner_spec (hb g k)
  by_cases h1 : (f j, a j) = (g, k)
  · -- the piece lies in the face `g` and starts on the side `k`
    rw [if_pos h1]
    obtain ⟨hf, ha⟩ := Prod.mk.inj h1
    have hiff : ∀ ρ, Hits lam C t f a y j (g, k, ρ) ↔ ρ = r := by
      intro ρ
      constructor
      · rintro (e | e)
        · rw [hst] at e
          exact congrArg (fun P : F × Fin 3 × ℕ => P.2.2) e
        · exfalso
          rw [hst] at e
          simp only [stateRev] at e
          have e1 : g = (partner lam.side (f j) (a j)).1 := congrArg Prod.fst e
          have e2 : k = (partner lam.side (f j) (a j)).2 :=
            congrArg (fun P : F × Fin 3 × ℕ => P.2.1) e
          rw [hf, ha] at e1 e2
          exact hpne (Prod.ext e1.symm e2.symm)
      · rintro rfl
        left
        rw [hst, hf, ha]
    simp only [hiff]
    rw [Finset.sum_ite_eq', if_pos]
    rw [Finset.mem_range, ← hf, ← ha]
    exact hlt'
  · rw [if_neg h1]
    by_cases h2 : (f j, a j) = partner lam.side g k
    · -- the piece lies on the other side of the edge
      rw [if_pos h2]
      have hpp : partner lam.side (f j) (a j) = (g, k) := by
        have := partner_partner lam.sideLeTwo hb g k
        rw [← h2] at this
        exact this
      have hN : (lam.sideParams C (f j) (a j)).ncard = (lam.sideParams C g k).ncard := by
        have := ncard_sideParams_partner hb C g k
        rw [← h2] at this
        exact this
      have hiff : ∀ ρ, Hits lam C t f a y j (g, k, ρ) ↔
          ρ = (lam.sideParams C g k).ncard - 1 - r := by
        intro ρ
        constructor
        · rintro (e | e)
          · exfalso
            rw [hst] at e
            have e1 : g = f j := congrArg Prod.fst e
            have e2 : k = a j := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) e
            exact h1 (Prod.ext e1.symm e2.symm)
          · rw [hst] at e
            simp only [stateRev] at e
            have e3 : ρ = (lam.sideParams C (f j) (a j)).ncard - 1 - r :=
              congrArg (fun P : F × Fin 3 × ℕ => P.2.2) e
            rw [e3, hN]
        · rintro rfl
          right
          rw [hst]
          simp only [stateRev, hpp, hN]
      simp only [hiff]
      rw [Finset.sum_ite_eq', if_pos]
      rw [Finset.mem_range]
      omega
    · -- the piece does not start on the edge
      rw [if_neg h2]
      symm
      refine Finset.sum_eq_zero fun ρ _ => if_neg ?_
      rintro (e | e)
      · rw [hst] at e
        have e1 : g = f j := congrArg Prod.fst e
        have e2 : k = a j := congrArg (fun P : F × Fin 3 × ℕ => P.2.1) e
        exact h1 (Prod.ext e1.symm e2.symm)
      · rw [hst] at e
        simp only [stateRev] at e
        have e1 : g = (partner lam.side (f j) (a j)).1 := congrArg Prod.fst e
        have e2 : k = (partner lam.side (f j) (a j)).2 :=
          congrArg (fun P : F × Fin 3 × ℕ => P.2.1) e
        have e3 : partner lam.side (f j) (a j) = (g, k) := Prod.ext e1.symm e2.symm
        have e4 := partner_partner lam.sideLeTwo hb (f j) (a j)
        rw [e3] at e4
        exact h2 e4.symm

open Classical in
/-- **The points on a side are the cut points of the curves, once each.**  Let the subset `C`
be swept out by the pairwise disjoint cut curves `δ i`.  Every point of `C` on the side `k` of
the face `g` is the starting point of exactly one piece in a period of one of the curves, a
piece of `g` which starts on the side `k` or a piece of the face on the other side of the edge;
so the sum over these pieces of a function `Φ` of the rank of the point, counted along the side
`k` of `g`, is the sum of `Φ` over all ranks. -/
theorem IsCutCurveOf.sum_rank_eq {N : Type*} [AddCommMonoid N]
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    (hcs : ∀ i, lam.IsCutCurveOf C (δ i) (M i) (T i) (G i) (A i) (B i) (Y i))
    (hC : C = ⋃ i, range (δ i)) (hdisj : ∀ i i' s s', δ i s = δ i' s' → i = i')
    (j₀ : Fin n → ℤ) (g : F) (k : Fin 3) (Φ : ℕ → N) :
    ∑ i, ∑ j ∈ Finset.Ico (j₀ i) (j₀ i + M i),
      (if (G i j, A i j) = (g, k) then Φ (lam.cutState C (T i) (G i) (A i) (Y i) j).2.2
      else if (G i j, A i j) = partner lam.side g k then
        Φ ((lam.sideParams C g k).ncard - 1 - (lam.cutState C (T i) (G i) (A i) (Y i) j).2.2)
      else 0) = ∑ ρ ∈ Finset.range (lam.sideParams C g k).ncard, Φ ρ := by
  -- every piece contributes at the rank of its starting point
  have hterm : ∀ i, ∀ j ∈ Finset.Ico (j₀ i) (j₀ i + M i),
      (if (G i j, A i j) = (g, k) then Φ (lam.cutState C (T i) (G i) (A i) (Y i) j).2.2
      else if (G i j, A i j) = partner lam.side g k then
        Φ ((lam.sideParams C g k).ncard - 1 - (lam.cutState C (T i) (G i) (A i) (Y i) j).2.2)
      else 0) = ∑ ρ ∈ Finset.range (lam.sideParams C g k).ncard,
        if Hits lam C (T i) (G i) (A i) (Y i) j (g, k, ρ) then Φ ρ else 0 := fun i j _ =>
    term_eq_sum hb (hcs i) g k Φ j
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hterm i)]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Finset.mem_range] at hρ
  -- the point of rank `ρ` on the side is the starting point of a piece
  have hfin : (lam.sideParams C g k).Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨τ, ⟨p, hpC, hsp⟩, hrank⟩ := exists_sideRank_eq hfin hρ
  rw [hC] at hpC
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 hpC
  have hPin : lam.IsStateIn C (range (δ i₁)) (g, k, ρ) := ⟨p, hi₁, τ, hsp, hrank⟩
  obtain ⟨j, hj⟩ := (hcs i₁).cut.exists_cutState_of_isStateIn (hcs i₁).subset (hcs i₁).finite hPin
  have hM : (0 : ℤ) < M i₁ := by exact_mod_cast (hcs i₁).cut.pos
  set j₁ : ℤ := j + (-((j - j₀ i₁) / M i₁)) * M i₁ with hj₁
  have hj₁mem : j₁ ∈ Finset.Ico (j₀ i₁) (j₀ i₁ + M i₁) := by
    have h1 := Int.emod_nonneg (j - j₀ i₁) hM.ne'
    have h2 := Int.emod_lt_of_pos (j - j₀ i₁) hM
    have h3 := Int.emod_add_mul_ediv (j - j₀ i₁) (M i₁)
    rw [Finset.mem_Ico, hj₁]
    constructor <;> nlinarith
  have hhit : Hits lam C (T i₁) (G i₁) (A i₁) (Y i₁) j₁ (g, k, ρ) := by
    unfold Hits
    rw [hj₁, (hcs i₁).cut.cutState_add_mul]
    exact hj
  -- and of no other piece
  have huniq : ∀ i, ∀ j' ∈ Finset.Ico (j₀ i) (j₀ i + M i),
      Hits lam C (T i) (G i) (A i) (Y i) j' (g, k, ρ) → i = i₁ ∧ (i = i₁ → j' = j₁) := by
    intro i j' hj' hhit'
    have hA : ∀ i j, ({δ i (T i j)} : Set S) ⊆ C := fun i j =>
      singleton_subset_iff.2 ((hcs i).subset (mem_range_self _))
    obtain ⟨q, hq, hq'⟩ := (hhit'.isStateIn hb (hcs i)).inter_nonempty (hA i j') (hA i₁ j₁)
      (hcs i).finite (hhit.isStateIn hb (hcs i₁))
    have hpt : δ i (T i j') = δ i₁ (T i₁ j₁) := (mem_singleton_iff.1 hq).symm.trans hq'
    have hi : i = i₁ := hdisj i i₁ _ _ hpt
    refine ⟨hi, fun _ => ?_⟩
    subst hi
    obtain ⟨K, hK⟩ := (hcs i).cut.exists_eq_add_mul (hcs i).inj hpt
    rw [Finset.mem_Ico] at hj' hj₁mem
    have hK0 : K = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : K * (M i : ℤ) ≤ -1 * M i := by nlinarith
        omega
      · have : 1 * (M i : ℤ) ≤ K * M i := by nlinarith
        omega
    rw [hK, hK0, zero_mul, add_zero]
  rw [Finset.sum_eq_single i₁, Finset.sum_eq_single j₁, if_pos hhit]
  · intro j' hj' hne
    exact if_neg fun hh => hne ((huniq i₁ j' hj' hh).2 rfl)
  · intro hnot
    exact absurd hj₁mem hnot
  · intro i _ hne
    exact Finset.sum_eq_zero fun j' hj' => if_neg fun hh => hne (huniq i j' hj' hh).1
  · intro hnot
    exact absurd (Finset.mem_univ i₁) hnot

end IdealTriangulation

end Surface
