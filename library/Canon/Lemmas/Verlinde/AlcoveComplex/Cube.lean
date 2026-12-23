/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic.LinearCombination

/-!
# Complexes of invariants with triangular top elements

Let `ι` be a finite set of walls and `Λ` a set of weights.  A subgroup `M P` of the finitely
supported functions on `Λ` is given for every set `P` of walls, smaller for larger `P`; in the
application it is the invariants of the reflections in the walls of `P`.  With a choice of
signs the maps `M P → M (P \ {i})` make a complex, graded by the number of walls.

The hypothesis is that of a filtration by a rank `rk : Λ → ℕ`: for each weight `y` there is a
set `D y` of walls, the highest weights of the support of an element of `M P` have `P ⊆ D y`, and
each `y` with `P ⊆ D y` is the only highest weight of some element of `M P`, with coefficient one.
Then the graded pieces are Boolean cubes on the sets `D y`, so the complex is exact in positive
degrees and its cokernel in degree zero is free on the weights with `D y = ∅`.

## Main results

* `Verlinde.AlcoveComplex.exists_coboundary_eq`: exactness.
* `Verlinde.AlcoveComplex.isCompl_supported_relations`: the cokernel in degree zero.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

variable {ι Λ : Type*} [DecidableEq ι]

/-- The hypotheses under which the complex of the subgroups `M P` is split by the rank `rk`
into Boolean cubes on the sets `D y`. -/
structure IsTriangular (M : Finset ι → Submodule ℤ (Λ →₀ ℤ)) (rk : Λ → ℕ)
    (D : Λ → Finset ι) : Prop where
  antitone : ∀ {P Q : Finset ι}, P ⊆ Q → M Q ≤ M P
  top_subset : ∀ {P : Finset ι} {f : Λ →₀ ℤ} {y : Λ}, f ∈ M P → f y ≠ 0 →
    (∀ z, f z ≠ 0 → rk z ≤ rk y) → P ⊆ D y
  exists_top : ∀ {P : Finset ι} {y : Λ}, P ⊆ D y → ∃ f ∈ M P, f y = 1 ∧
    ∀ z, f z ≠ 0 → z = y ∨ rk z < rk y
  mem_empty : ∀ f : Λ →₀ ℤ, f ∈ M ∅

/-- A choice of signs for which the coboundary squares to zero. -/
structure IsSign (s : Finset ι → ι → ℤ) : Prop where
  mul_self : ∀ P i, s P i * s P i = 1
  anticomm : ∀ P i j, i ≠ j → i ∉ P → j ∉ P →
    s P i * s (insert i P) j = -(s P j * s (insert j P) i)

/-- The sign of a wall relative to a set of walls for a linear order on the walls. -/
def orderSign [LinearOrder ι] (P : Finset ι) (i : ι) : ℤ :=
  (-1) ^ (P.filter (· < i)).card

/-- The signs of a linear order square the coboundary to zero. -/
theorem isSign_orderSign [LinearOrder ι] : IsSign (orderSign (ι := ι)) := by
  refine ⟨fun P i => by rw [orderSign, ← mul_pow, neg_one_mul, neg_neg, one_pow], ?_⟩
  intro P i j hij hi hj
  simp only [orderSign, Finset.filter_insert]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_pos h, if_neg h.asymm, Finset.card_insert_of_notMem (by simp [hi]), pow_succ]
    ring
  · rw [if_neg h.asymm, if_pos h, Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
    ring

/-- The coboundary of a family `c` of functions indexed by sets of walls: its value at `Q` is
the signed sum of the values of `c` at the sets with one wall more. -/
def coboundary [Fintype ι] (s : Finset ι → ι → ℤ) (c : Finset ι → Λ →₀ ℤ) (Q : Finset ι) :
    Λ →₀ ℤ :=
  ∑ i ∈ Qᶜ, s Q i • c (insert i Q)

variable [Fintype ι] {s : Finset ι → ι → ℤ}

/-- The coboundary at a weight is the coboundary of the values. -/
theorem coboundary_apply (c : Finset ι → Λ →₀ ℤ) (Q : Finset ι) (y : Λ) :
    coboundary s c Q y = ∑ i ∈ Qᶜ, s Q i * c (insert i Q) y := by
  rw [coboundary, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_apply, smul_eq_mul]

/-- The coboundary is additive. -/
theorem coboundary_sub (c b : Finset ι → Λ →₀ ℤ) (Q : Finset ι) :
    coboundary s (c - b) Q = coboundary s c Q - coboundary s b Q := by
  simp only [coboundary, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- The coboundary is additive. -/
theorem coboundary_add (c b : Finset ι → Λ →₀ ℤ) (Q : Finset ι) :
    coboundary s (c + b) Q = coboundary s c Q + coboundary s b Q := by
  simp only [coboundary, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The coboundary squares to zero. -/
theorem coboundary_coboundary (hs : IsSign s) (b : Finset ι → Λ →₀ ℤ) (Q : Finset ι) :
    coboundary s (coboundary s b) Q = 0 := by
  simp only [coboundary, Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp
    rw [Finset.insert_comm i j, hs.anticomm Q i j (Ne.symm hp.2.1) hp.1 hp.2.2, neg_smul,
      neg_add_cancel]
  · rintro ⟨i, j⟩ hp - h
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp
    exact hp.2.1 (congrArg Sigma.fst h)
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_compl, Finset.mem_insert, not_or] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · exact fun _ _ => rfl

/-- A Boolean cube is acyclic: a function `a` on sets of walls that vanishes outside the subsets
of a set containing `i₀` and satisfies the cocycle equation at all sets without `i₀` is the
coboundary of its cone on `i₀`. -/
theorem sum_cone_eq (hs : IsSign s) (a : Finset ι → ℤ) (i₀ : ι)
    (ha : ∀ Q, i₀ ∉ Q → ∑ i ∈ Qᶜ, s Q i * a (insert i Q) = 0) (P : Finset ι) :
    ∑ i ∈ Pᶜ, s P i * (if i₀ ∈ insert i P then
      s ((insert i P).erase i₀) i₀ * a ((insert i P).erase i₀) else 0) = a P := by
  by_cases h₀ : i₀ ∈ P
  · have hQ : i₀ ∉ P.erase i₀ := Finset.notMem_erase _ _
    have hc := ha _ hQ
    rw [Finset.compl_erase, Finset.sum_insert (by simp [h₀]), Finset.insert_erase h₀] at hc
    have key : ∀ i ∈ Pᶜ, s P i * (if i₀ ∈ insert i P then
        s ((insert i P).erase i₀) i₀ * a ((insert i P).erase i₀) else 0) =
        -(s (P.erase i₀) i₀ * (s (P.erase i₀) i * a (insert i (P.erase i₀)))) := by
      intro i hi
      rw [Finset.mem_compl] at hi
      have hne : i ≠ i₀ := fun h => hi (h ▸ h₀)
      rw [if_pos (Finset.mem_insert_of_mem h₀), Finset.erase_insert_of_ne hne]
      have h1 := hs.anticomm (P.erase i₀) i₀ i hne.symm hQ (by simp [hi])
      rw [Finset.insert_erase h₀] at h1
      have e₀ := hs.mul_self (P.erase i₀) i₀
      linear_combination (s (P.erase i₀) i₀ * s (insert i (P.erase i₀)) i₀ *
          a (insert i (P.erase i₀))) * h1 -
        (s P i * s (insert i (P.erase i₀)) i₀ * a (insert i (P.erase i₀))) * e₀ -
        (s (P.erase i₀) i₀ * s (P.erase i₀) i * a (insert i (P.erase i₀))) *
          hs.mul_self (insert i (P.erase i₀)) i₀
    rw [Finset.sum_congr rfl key, Finset.sum_neg_distrib, ← Finset.mul_sum]
    linear_combination (-(s (P.erase i₀) i₀)) * hc + a P * hs.mul_self (P.erase i₀) i₀
  · rw [Finset.sum_eq_single i₀, if_pos (Finset.mem_insert_self _ _), Finset.erase_insert h₀,
      ← mul_assoc, hs.mul_self, one_mul]
    · intro i _ hi
      rw [if_neg (by simp [h₀, hi.symm]), mul_zero]
    · exact fun h => absurd (Finset.mem_compl.mpr h₀) h

/-- A coboundary of elements of the subgroups lies in the subgroups. -/
theorem coboundary_mem {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)} {rk : Λ → ℕ} {D : Λ → Finset ι}
    (hT : IsTriangular M rk D) {b : Finset ι → Λ →₀ ℤ} (hb : ∀ R, b R ∈ M R) (Q : Finset ι) :
    coboundary s b Q ∈ M Q :=
  Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hT.antitone (Finset.subset_insert i Q) (hb _))

/-- **Exactness of the complex.**  A family of degree `n ≥ 1` whose coboundary vanishes at every
weight with a nonempty set of walls is a coboundary of a family of degree `n + 1`. -/
theorem exists_coboundary_eq {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)} {rk : Λ → ℕ}
    {D : Λ → Finset ι} (hT : IsTriangular M rk D) (hs : IsSign s) {n : ℕ} (hn : 0 < n)
    (c : Finset ι → Λ →₀ ℤ) (hc : ∀ P, c P ∈ M P) (hdeg : ∀ P, c P ≠ 0 → P.card = n)
    (hd : ∀ Q y, (D y).Nonempty → coboundary s c Q y = 0) :
    ∃ b : Finset ι → Λ →₀ ℤ, (∀ R, b R ∈ M R) ∧ (∀ R, b R ≠ 0 → R.card = n + 1) ∧
      coboundary s b = c := by
  classical
  suffices H : ∀ (N : ℕ) (c : Finset ι → Λ →₀ ℤ), (∀ P, c P ∈ M P) →
      (∀ P, c P ≠ 0 → P.card = n) → (∀ Q y, (D y).Nonempty → coboundary s c Q y = 0) →
      (∀ P y, c P y ≠ 0 → rk y < N) →
      ∃ b : Finset ι → Λ →₀ ℤ, (∀ R, b R ∈ M R) ∧ (∀ R, b R ≠ 0 → R.card = n + 1) ∧
        coboundary s b = c by
    refine H ((Finset.univ.sup fun P => (c P).support.sup rk) + 1) c hc hdeg hd fun P y hy => ?_
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := rk) (Finsupp.mem_support_iff.mpr hy)).trans
      (Finset.le_sup (f := fun P => (c P).support.sup rk) (Finset.mem_univ P)))
  intro N
  induction N with
  | zero =>
    intro c _ _ _ hN
    refine ⟨0, fun R => zero_mem _, fun R hR => absurd rfl hR, ?_⟩
    funext Q
    have hQ : c Q = 0 := by
      ext y
      by_contra hy
      exact absurd (hN Q y hy) (Nat.not_lt_zero _)
    simp [coboundary, hQ]
  | succ N ih =>
    intro c hc hdeg hd hN
    have htop : ∀ P y, rk y = N → c P y ≠ 0 → P ⊆ D y := fun P y hy h =>
      hT.top_subset (hc P) h fun z hz => by
        have := hN P z hz
        omega
    let cone : Finset ι → Λ → ℤ := fun R y =>
      if h : (D y).Nonempty then
        if h.choose ∈ R then s (R.erase h.choose) h.choose * c (R.erase h.choose) y else 0
      else 0
    have hcone : ∀ R y, rk y = N → cone R y ≠ 0 → R ⊆ D y ∧ R.card = n + 1 := by
      intro R y hy h
      by_cases hne : (D y).Nonempty
      · simp only [cone, dif_pos hne] at h
        by_cases h0 : hne.choose ∈ R
        · rw [if_pos h0] at h
          have hne' : c (R.erase hne.choose) y ≠ 0 := right_ne_zero_of_mul h
          refine ⟨fun i hi => ?_, ?_⟩
          · by_cases hii : i = hne.choose
            · exact hii ▸ hne.choose_spec
            · exact htop _ y hy hne' (Finset.mem_erase.mpr ⟨hii, hi⟩)
          · rw [← Finset.card_erase_add_one h0,
              hdeg _ fun h0' => hne' (by rw [h0', Finsupp.zero_apply])]
        · rw [if_neg h0] at h
          exact absurd rfl h
      · simp only [cone, dif_neg hne] at h
        exact absurd rfl h
    let f : Finset ι → Λ → Λ →₀ ℤ := fun R y =>
      if h : R ⊆ D y then (hT.exists_top h).choose else 0
    let S : Finset Λ := (Finset.univ.biUnion fun P => (c P).support).filter fun y => rk y = N
    let b : Finset ι → Λ →₀ ℤ := fun R =>
      if R.card = n + 1 then ∑ y ∈ S, cone R y • f R y else 0
    have hb : ∀ R, b R ∈ M R := by
      intro R
      simp only [b]
      split_ifs
      · refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
        simp only [f]
        split_ifs with h
        · exact (hT.exists_top h).choose_spec.1
        · exact zero_mem _
      · exact zero_mem _
    have hbdeg : ∀ R, b R ≠ 0 → R.card = n + 1 := by
      intro R hR
      by_contra h
      exact hR (if_neg h)
    have hblow : ∀ R z, b R z ≠ 0 → rk z ≤ N := by
      intro R z hz
      simp only [b] at hz
      split_ifs at hz
      · rw [Finsupp.finsetSum_apply] at hz
        obtain ⟨y, hy, hyz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
        have hyN : rk y = N := (Finset.mem_filter.mp hy).2
        have hfz : f R y z ≠ 0 := by
          rw [Finsupp.smul_apply, smul_eq_mul] at hyz
          exact right_ne_zero_of_mul hyz
        simp only [f] at hfz
        split_ifs at hfz with h
        · rcases (hT.exists_top h).choose_spec.2.2 z hfz with rfl | hlt <;> omega
        · simp at hfz
      · simp at hz
    have hbtop : ∀ R y, rk y = N → b R y = cone R y := by
      intro R y hy
      by_cases hcard : R.card = n + 1
      · simp only [b, if_pos hcard, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        have hoff : ∀ y', y' ∈ S → y' ≠ y → cone R y' * f R y' y = 0 := by
          intro y' hy' hne
          have hy'N : rk y' = N := (Finset.mem_filter.mp hy').2
          refine mul_eq_zero_of_right _ ?_
          simp only [f]
          split_ifs with h
          · by_contra hz
            rcases (hT.exists_top h).choose_spec.2.2 y hz with h' | h'
            · exact hne h'.symm
            · omega
          · rfl
        by_cases hy' : y ∈ S
        · rw [Finset.sum_eq_single_of_mem y hy' hoff]
          by_cases hsub : R ⊆ D y
          · simp only [f, dif_pos hsub, (hT.exists_top hsub).choose_spec.2.1, mul_one]
          · rw [(not_ne_iff.mp fun h => hsub (hcone R y hy h).1 : cone R y = 0), zero_mul]
        · rw [Finset.sum_eq_zero fun y' h' => hoff y' h' (ne_of_mem_of_not_mem h' hy')]
          symm
          by_contra h
          have hne : (D y).Nonempty := by
            by_contra h'
            exact h (dif_neg h')
          simp only [cone, dif_pos hne] at h
          split_ifs at h
          · exact hy' (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
              ⟨_, Finset.mem_univ _, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul h)⟩, hy⟩)
          · exact h rfl
      · simp only [b, if_neg hcard, Finsupp.zero_apply]
        exact (not_ne_iff.mp fun h => hcard (hcone R y hy h).2).symm
    obtain ⟨b', hb', hb'deg, hb'c⟩ := ih (c - coboundary s b)
      (fun P => Submodule.sub_mem _ (hc P) (coboundary_mem hT hb P))
      (fun P hP => by
        by_contra hcard
        have h1 : c P = 0 := not_ne_iff.mp fun h => hcard (hdeg P h)
        have h2 : coboundary s b P = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have h3 : b (insert i P) = 0 := not_ne_iff.mp fun h => hcard (by
            have := hbdeg _ h
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)] at this
            omega)
          rw [h3, smul_zero]
        exact hP (by rw [Pi.sub_apply, h1, h2, sub_zero]))
      (fun Q y hy => by
        rw [coboundary_sub, Finsupp.sub_apply, hd Q y hy, coboundary_coboundary hs,
          Finsupp.zero_apply, sub_zero])
      (fun P y hy => by
        by_contra hlt
        apply hy
        rw [Pi.sub_apply, Finsupp.sub_apply]
        rcases eq_or_lt_of_le (not_lt.mp hlt) with h | h
        · rw [coboundary_apply, Finset.sum_congr rfl fun i _ => by rw [hbtop _ y h.symm]]
          by_cases hne : (D y).Nonempty
          · rw [sub_eq_zero]
            simp only [cone, dif_pos hne]
            exact (sum_cone_eq hs (fun P => c P y) _
              (fun Q _ => (coboundary_apply c Q y).symm.trans (hd Q y hne)) P).symm
          · rw [Finset.sum_eq_zero fun i _ => by simp only [cone, dif_neg hne, mul_zero], sub_zero]
            by_contra hP
            have hsub := htop P y h.symm hP
            rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.subset_empty] at hsub
            have := hdeg P fun h0 => hP (by rw [h0, Finsupp.zero_apply])
            rw [hsub, Finset.card_empty] at this
            omega
        · have h1 : c P y = 0 := not_ne_iff.mp fun h' => by
            have := hN P y h'
            omega
          have h2 : coboundary s b P y = 0 := by
            rw [coboundary_apply]
            refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
            exact not_ne_iff.mp fun h' => by
              have := hblow _ y h'
              omega
          rw [h1, h2, sub_zero])
    refine ⟨b + b', fun R => Submodule.add_mem _ (hb R) (hb' R), fun R hR => ?_, ?_⟩
    · by_contra hcard
      have h1 : b R = 0 := not_ne_iff.mp fun h => hcard (hbdeg R h)
      have h2 : b' R = 0 := not_ne_iff.mp fun h => hcard (hb'deg R h)
      exact hR (by rw [Pi.add_apply, h1, h2, add_zero])
    · funext Q
      rw [coboundary_add, hb'c, Pi.sub_apply, add_sub_cancel]

/-- The relations in degree zero: the sum of the subgroups of the single walls. -/
def relations (M : Finset ι → Submodule ℤ (Λ →₀ ℤ)) : Submodule ℤ (Λ →₀ ℤ) :=
  ⨆ i, M {i}

omit [DecidableEq ι] [Fintype ι] in
/-- Each weight is congruent modulo the relations to a combination of weights with no wall. -/
theorem single_mem_supported_sup_relations {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)} {rk : Λ → ℕ}
    {D : Λ → Finset ι} (hT : IsTriangular M rk D) (y : Λ) :
    Finsupp.single y 1 ∈ Finsupp.supported ℤ ℤ {y | D y = ∅} ⊔ relations M := by
  obtain ⟨N, hN⟩ : ∃ N, rk y = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing y with
  | _ N ih => ?_
  rcases Finset.eq_empty_or_nonempty (D y) with h | ⟨i, hi⟩
  · exact Submodule.mem_sup_left (Finsupp.single_mem_supported ℤ 1 h)
  · classical
    obtain ⟨f, hf, hfy, hlow⟩ := hT.exists_top (Finset.singleton_subset_iff.mpr hi)
    have h1 : Finsupp.single y 1 = f - ∑ z ∈ f.support.erase y, f z • Finsupp.single z 1 := by
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [← Finsupp.sum_single f, Finsupp.sum]
      rw [← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.mpr (hfy ▸ one_ne_zero)), hfy]
      simp
    rw [h1]
    refine Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i hf))
      (Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ ?_)
    obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
    exact ih (rk z) (hN ▸ ((hlow z (Finsupp.mem_support_iff.mp hz)).resolve_left hne)) z rfl

/-- **The cokernel of the complex is free on the weights with no wall.** -/
theorem isCompl_supported_relations {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)} {rk : Λ → ℕ}
    {D : Λ → Finset ι} (hT : IsTriangular M rk D) (hs : IsSign s) :
    IsCompl (Finsupp.supported ℤ ℤ {y | D y = ∅}) (relations M) := by
  classical
  constructor
  · rw [Submodule.disjoint_def]
    intro g hg hR
    obtain ⟨μ, hsum⟩ : ∃ μ : ∀ i, M {i}, ∑ i, (μ i : Λ →₀ ℤ) = g := by
      refine (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) (fun i => M {i}) g).mp ?_
      simpa only [relations, Finset.mem_univ, iSup_pos] using hR
    let c : Finset ι → Λ →₀ ℤ := fun P => if h : P.card = 1 then
      s ∅ (Finset.card_eq_one.mp h).choose • (μ (Finset.card_eq_one.mp h).choose : Λ →₀ ℤ) else 0
    have hc1 : ∀ i, c {i} = s ∅ i • (μ i : Λ →₀ ℤ) := by
      intro i
      have h1 : ({i} : Finset ι).card = 1 := Finset.card_singleton i
      have h2 := (Finset.card_eq_one.mp h1).choose_spec
      simp only [c, dif_pos h1]
      generalize hj : (Finset.card_eq_one.mp h1).choose = j at *
      rw [Finset.singleton_inj.mp h2]
    have hc : ∀ P, c P ∈ M P := by
      intro P
      by_cases h : P.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        rw [hc1]
        exact Submodule.smul_mem _ _ (μ i).2
      · simp only [c, dif_neg h]
        exact zero_mem _
    have hdc : coboundary s c ∅ = g := by
      rw [coboundary, Finset.compl_empty, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show insert i (∅ : Finset ι) = {i} from rfl, hc1, smul_smul, hs.mul_self, one_smul]
    obtain ⟨b, -, -, hb⟩ := exists_coboundary_eq hT hs Nat.one_pos c hc
      (fun P hP => by
        by_contra h
        exact hP (dif_neg h))
      (fun Q y hy => by
        rcases Finset.eq_empty_or_nonempty Q with rfl | hQ
        · rw [hdc]
          exact not_ne_iff.mp fun h => hy.ne_empty (hg (Finsupp.mem_support_iff.mpr h))
        · rw [coboundary_apply]
          refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
          have : (insert i Q).card ≠ 1 := by
            rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
            have := hQ.card_pos
            omega
          simp only [c, dif_neg this, Finsupp.zero_apply])
    rw [← hdc, ← hb, coboundary_coboundary hs]
  · rw [codisjoint_iff, eq_top_iff, ← Finsupp.supported_univ, Finsupp.supported_eq_span_single,
      Submodule.span_le]
    rintro _ ⟨y, -, rfl⟩
    exact single_mem_supported_sup_relations hT y

end Verlinde.AlcoveComplex
