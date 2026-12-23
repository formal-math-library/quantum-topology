import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.AttachFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Scalars
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowSymmetries
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Sliding

/-!
# The two ends of a strand at a crossing act alike

On the complex of a single crossing the difference of the variables of the two ends of either
strand is zero up to homotopy. For one strand the homotopy is the map against the edge of the
cube. For the sum of both differences, which lies among the second entries of the rows of each
resolution, it is exterior multiplication by those rows.

## Main results

* `Marking.isStateNull_of_seconds`, `Marking.isStateNull_corner_sub`;
* `scalarMap_strand_eq_zero`: the two ends of a strand of a crossing.
-/

noncomputable section

open MvPolynomial CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization VirtualTangleDiagram ArcCode

section Row

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Exterior multiplication by a row and the differential anticommute to the second entry. -/
lemma koszulDifferential_rowGenerator (a b : Fin m → R) (i : Fin m) :
    koszulDifferential a b ∘ₗ rowGenerator 1 0 i + rowGenerator 1 0 i ∘ₗ koszulDifferential a b =
      b i • LinearMap.id := by
  refine LinearMap.ext fun f => ?_
  simp only [koszulDifferential_eq_sum, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib, koszulTerm_eq_rowGenerator]
  rw [Finset.sum_eq_single i]
  · refine (LinearMap.congr_fun (rowGenerator_anticommutator _ _ _ _ i) f).trans ?_
    simp
  · intro j _ hj
    have := LinearMap.congr_fun (rowGenerator_anticomm (a j) (b j) (1 : R) 0 hj) f
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at this
    rw [this, neg_add_cancel]
  · simp

end Row

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (μ : Marking D) (n : ℕ)

lemma hasTotalDegree_of_isStateHomogeneous {v : μ.StateChain} {p : ZMod 2} {i j : ℤ}
    (hv : μ.IsStateHomogeneous n v p i j) (s : Finset (Fin D.numCrossings))
    (S : Finset (Fin μ.numRows)) :
    (v s S ≠ 0 → (S.card : ZMod 2) = p ∧ height D s = i) ∧
      HasTotalDegree (v s S)
        (j - quantumShift D n s + s.card - ∑ r ∈ S, μ.rowDegree n s r) := by
  refine ⟨fun hne => ?_, fun a e h => ?_⟩
  · obtain ⟨a, ha⟩ := exists_coeff_ne_zero hne
    obtain ⟨e, he⟩ := exists_coeff_ne_zero ha
    exact ⟨(hv s S a e he).1, (hv s S a e he).2.1⟩
  · have := (hv s S a e h).2.2
    rw [stateDegree] at this
    linarith

lemma isStateHomogeneous_of_hasTotalDegree {v : μ.StateChain} {p : ZMod 2} {i j : ℤ}
    (h : ∀ s S, (v s S ≠ 0 → (S.card : ZMod 2) = p ∧ height D s = i) ∧
      HasTotalDegree (v s S)
        (j - quantumShift D n s + s.card - ∑ r ∈ S, μ.rowDegree n s r)) :
    μ.IsStateHomogeneous n v p i j := by
  intro s S a e hne
  have hd := (h s S).2 a e hne
  obtain ⟨h₁, h₂⟩ := (h s S).1 fun h0 => hne (by rw [h0, coeff_zero, coeff_zero])
  exact ⟨h₁, h₂, by rw [stateDegree]; linarith⟩

/-- A difference of null maps of even parity is null. -/
lemma IsStateNull.sub {q : ℤ} {g g' : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain}
    (hg : μ.IsStateNull μ n 0 q g) (hg' : μ.IsStateNull μ n 0 q g') :
    μ.IsStateNull μ n 0 q (g - g') := by
  obtain ⟨h, K, h₁, h₂, h₃, rfl⟩ := hg
  obtain ⟨h', K', h₁', h₂', h₃', rfl⟩ := hg'
  simp only [ZMod.val_zero, pow_zero, one_smul] at h₂ h₂' ⊢
  refine ⟨h - h', K - K', h₁.sub h₁', ?_, h₃.sub h₃', LinearMap.ext fun v => ?_⟩
  · simp only [ZMod.val_zero, pow_zero, one_smul]
    rw [LinearMap.comp_sub, LinearMap.sub_comp, h₂, h₂']
  · simp only [ZMod.val_zero, pow_zero, one_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sub]
    abel

/-- The polynomials that act as zero up to homotopy are closed under differences. -/
lemma isStateNull_sub_smul {q : ℤ} {A A' B : MvPolynomial (Fin b) ℚ} (hB : B = A - A')
    (hA : μ.IsStateNull μ n 0 q (A • LinearMap.id))
    (hA' : μ.IsStateNull μ n 0 q (A' • LinearMap.id)) :
    μ.IsStateNull μ n 0 q (B • LinearMap.id) := by
  subst hB
  have e : (A - A') • (LinearMap.id : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain) =
      A • LinearMap.id - A' • LinearMap.id := LinearMap.ext fun v => sub_smul A A' v
  rw [e]
  exact hA.sub μ n hA'

/-- A polynomial that is in each resolution the sum of second entries of rows of degree `1 - n`
acts as zero up to homotopy. -/
theorem isStateNull_of_seconds {Q : MvPolynomial (Fin b) ℚ}
    (T : Finset (Fin D.numCrossings) → Finset (Fin μ.numRows))
    (hT : ∀ s, ∀ r ∈ T s, μ.rowDegree n s r = 1 - (n : ℤ))
    (hQ : ∀ s, ∑ r ∈ T s, μ.second s r = C Q) :
    μ.IsStateNull μ n 0 2 (Q • LinearMap.id) := by
  classical
  let u : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain :=
    LinearMap.pi fun s => ((∑ r ∈ T s, rowGenerator (R := μ.Ring) 1 0 r).restrictScalars
      (MvPolynomial (Fin b) ℚ)).comp (LinearMap.proj s)
  refine ⟨0, u, fun p₀ i j v _ s S a e h => by simp at h, by simp, fun p₀ i j v hv => ?_, ?_⟩
  · refine μ.isStateHomogeneous_of_hasTotalDegree n fun s S => ?_
    have hu : u v s S = ∑ r ∈ T s,
        koszulSign S r * (if r ∈ S then 1 else 0) * v s (symmDiff S {r}) := by
      show (∑ r ∈ T s, rowGenerator (R := μ.Ring) 1 0 r) (v s) S = _
      rw [LinearMap.sum_apply, Finset.sum_apply]
      rfl
    rw [hu]
    refine ⟨fun hne => ?_, HasTotalDegree.sum _ fun r hr => ?_⟩
    · obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨hp, hh⟩ := (μ.hasTotalDegree_of_isStateHomogeneous n hv s _).1
        (right_ne_zero_of_mul hne)
      refine ⟨?_, by rw [hh, add_zero]⟩
      rw [← hp, card_symmDiff_singleton, zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · by_cases hrS : r ∈ S
      · rw [if_pos hrS, mul_one]
        have he : symmDiff S {r} = S.erase r := by
          ext a
          by_cases ha : a = r <;> simp [Finset.mem_symmDiff, ha, hrS]
        refine ((hasTotalDegree_koszulSign S r).mul
          (μ.hasTotalDegree_of_isStateHomogeneous n hv s _).2).congr ?_
        rw [he, ← Finset.add_sum_erase S _ hrS, hT s r hr]
        ring
      · rw [if_neg hrS, mul_zero, zero_mul]
        exact hasTotalDegree_zero _
  · refine LinearMap.ext fun v => funext fun s => ?_
    have key : koszulDifferential (μ.first n s) (μ.second s) ∘ₗ
        (∑ r ∈ T s, rowGenerator (R := μ.Ring) 1 0 r) +
        (∑ r ∈ T s, rowGenerator (R := μ.Ring) 1 0 r) ∘ₗ
          koszulDifferential (μ.first n s) (μ.second s) = (C Q : μ.Ring) • LinearMap.id := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
        ← Finset.sum_add_distrib]
      rw [← hQ s]
      refine (Finset.sum_congr rfl fun r _ => LinearMap.congr_fun
        (koszulDifferential_rowGenerator (μ.first n s) (μ.second s) r) f).trans ?_
      simp [Finset.sum_smul]
    simp only [LinearMap.comp_zero, LinearMap.zero_comp, zero_add, add_zero, ZMod.val_zero,
      pow_zero, one_smul]
    show Q • v s = _
    refine Eq.trans ?_ ((LinearMap.congr_fun key (v s)).symm.trans rfl)
    exact funext fun S => (algebra_compatible_smul μ.Ring Q (v s S)).trans rfl

/-- At the crossing of a code with one crossing the first and third corners act alike up to
homotopy. -/
theorem isStateNull_corner_sub (c : Fin D.numCrossings) (hc : ∀ c', c' = c)
    {Q : MvPolynomial (Fin b) ℚ}
    (hQ : (C Q : μ.Ring) = μ.cornerVariable c 0 - μ.cornerVariable c 2) :
    μ.IsStateNull μ n 0 2 (Q • LinearMap.id) := by
  classical
  have : Subsingleton (Fin D.numCrossings) := ⟨fun a a' => (hc a).trans (hc a').symm⟩
  have hsign : ∀ s, edgeSign D s c = 1 := fun s => by
    have : s.filter (fun a => c < a) = ∅ := Finset.filter_false_of_mem fun a _ h =>
      h.ne (Subsingleton.elim _ _)
    simp [edgeSign, this]
  have hflip : ∀ s, EndsAt D (symmDiff s {c}) c ↔ ¬ EndsAt D s c := fun s => by
    by_cases h : c ∈ s <;> cases hp : D.isPositive c <;>
      simp [EndsAt, Finset.mem_symmDiff, h, hp]
  let h : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain :=
    LinearMap.pi fun s => if EndsAt D s c then 0 else
      ((μ.neighbourMap n s c).restrictScalars (MvPolynomial (Fin b) ℚ)).comp
        (LinearMap.proj (symmDiff s {c}))
  have hh : ∀ v s, h v s = if EndsAt D s c then 0 else
      μ.neighbourMap n s c (v (symmDiff s {c})) := fun v s => by
    simp only [h, LinearMap.pi_apply]
    split <;> rfl
  have hE : ∀ v s, μ.stateEdgeSum n v s = if EndsAt D s c then
      μ.neighbourMap n s c (v (symmDiff s {c})) else 0 := fun v s => by
    rw [stateEdgeSum_apply, Fintype.sum_subsingleton _ c]
    simp [hsign]
  refine ⟨h, 0, fun p₀ i j v hv => ?_, LinearMap.ext fun v => funext fun s => ?_,
    fun p₀ i j v _ s S a e h => by simp at h, LinearMap.ext fun v => funext fun s => ?_⟩
  · refine μ.isStateHomogeneous_of_hasTotalDegree n fun s S => ?_
    rw [hh]
    by_cases he : EndsAt D s c
    · rw [if_pos he]
      exact ⟨fun h0 => absurd rfl h0, hasTotalDegree_zero _⟩
    rw [if_neg he]
    have he' : EndsAt D (symmDiff s {c}) c := (hflip s).2 he
    have hq := quantumShift_symmDiff n he'
    have hht := height_symmDiff he'
    rw [symmDiff_symmDiff_cancel_right] at hq hht
    obtain ⟨hp, hd⟩ := μ.neighbourMap_degree n s c
      (d := j - quantumShift D n (symmDiff s {c}))
      (fun T hT => ((μ.hasTotalDegree_of_isStateHomogeneous n hv _ T).1 hT).1)
      (fun T => (μ.hasTotalDegree_of_isStateHomogeneous n hv _ T).2) S
    refine ⟨fun hne => ⟨by rw [hp hne, add_zero], ?_⟩, hd.congr (by rw [hq]; ring)⟩
    have hne' : v (symmDiff s {c}) ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨T, hT⟩ := Function.ne_iff.1 hne'
    have := ((μ.hasTotalDegree_of_isStateHomogeneous n hv _ T).1 hT).2
    omega
  · simp only [ZMod.val_zero, pow_zero, one_smul, LinearMap.comp_apply]
    rw [stateTotal_apply, hh, hh]
    split
    · exact map_zero _
    · exact μ.neighbourMap_koszulDifferential n s c _
  · simp only [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero,
      LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Pi.smul_apply]
    have hfin : Q • v s = (μ.cornerVariable c 0 - μ.cornerVariable c 2) • v s := by
      rw [← hQ]
      exact funext fun S => (algebra_compatible_smul μ.Ring Q (v s S)).trans rfl
    rw [hE, hh, hh, hE, symmDiff_symmDiff_cancel_right]
    by_cases he : EndsAt D s c
    · rw [if_pos he, if_pos he, if_neg fun h' => (hflip s).1 h' he, add_zero, hfin,
        neighbourMap_neighbourMap]
    · rw [if_neg he, if_neg he, if_pos ((hflip s).2 he), zero_add, hfin,
        neighbourMap_neighbourMap]

end Marking

/-- The two ends of a strand of a crossing act alike. -/
theorem scalarMap_strand_eq_zero (n : ℕ) (r : Fin 4) (p : Bool) (c : Fin 2)
    (hQ : (X (innerEnd c) - X (outerEnd c.rev) :
      MvPolynomial (Fin (2 + 2)) ℚ).IsHomogeneous 1) :
    (HomotopyCategory.quotient _ _).map
      (scalarMap hQ ((Marking.ofStripCrossing r p).homotopyCube n rfl)) = 0 := by
  classical
  let μ := Marking.ofStripCrossing r p
  have : IsEmpty μ.MarklessCircle := isEmpty_marklessCircle_ofStripCrossing r p
  refine (μ.scalarMap_eq_zero_iff n hQ rfl).2 ?_
  rw [Nat.cast_one, mul_one]
  let c₀ : Fin (stripCrossing r p).numCrossings := ⟨0, Nat.one_pos⟩
  have hc : ∀ c', c' = c₀ := fun c' => Subsingleton.elim (α := Fin 1) c' c₀
  let y : Fin 4 → Fin (2 + 2) := fun k => (if p then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k - r
  have hy : ∀ k, μ.cornerVariable c₀ k = C (X (y k)) := fun k => by
    show μ.slotVariable (c₀, (if p then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k) = _
    rw [← Marking.slotVariable_ofStripCrossing r p c₀ (y k)]
    simp [μ, y, stripSlot]
  have h02 : μ.IsStateNull μ n 0 2
      ((X (y 0) - X (y 2) : MvPolynomial (Fin (2 + 2)) ℚ) • LinearMap.id) :=
    μ.isStateNull_corner_sub n c₀ hc (by rw [map_sub, hy, hy])
  have hsum : μ.IsStateNull μ n 0 2
      ((X (y 0) + X (y 1) - X (y 2) - X (y 3) : MvPolynomial (Fin (2 + 2)) ℚ) •
        LinearMap.id) := by
    refine μ.isStateNull_of_seconds n
      (fun s => if c₀ ∈ s then {PairMap.row c₀ 0} else {PairMap.row c₀ 0, PairMap.row c₀ 1})
      (fun s r hr => ?_) fun s => ?_
    · split at hr
      · rw [Finset.mem_singleton] at hr
        subst hr
        rw [Marking.rowDegree_row]
        simp
      · next hs =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> rw [Marking.rowDegree_row] <;> simp [hs]
    · by_cases hs : c₀ ∈ s
      · simp [hs, Marking.second_row, hy]
      · rw [if_neg hs, Finset.sum_pair (fun h => by simp [PairMap.row_inj] at h)]
        simp [hs, Marking.second_row, hy]
        ring
  have h13 : μ.IsStateNull μ n 0 2
      ((X (y 1) - X (y 3) : MvPolynomial (Fin (2 + 2)) ℚ) • LinearMap.id) := by
    exact μ.isStateNull_sub_smul n (by ring) hsum h02
  have hneg : ∀ a a' : Fin (2 + 2), μ.IsStateNull μ n 0 2
        ((X a - X a' : MvPolynomial (Fin (2 + 2)) ℚ) • LinearMap.id) →
      μ.IsStateNull μ n 0 2 ((X a' - X a : MvPolynomial (Fin (2 + 2)) ℚ) • LinearMap.id) :=
    fun a a' h => by
    exact μ.isStateNull_sub_smul n (by ring) (μ.isStateNull_sub_smul n rfl h h) h
  have key : ∀ (r : Fin 4) (p : Bool) (c : Fin 2),
      let y : Fin 4 → Fin (2 + 2) := fun k => (if p then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k - r
      (innerEnd c = y 0 ∧ outerEnd c.rev = y 2) ∨ (innerEnd c = y 2 ∧ outerEnd c.rev = y 0) ∨
      (innerEnd c = y 1 ∧ outerEnd c.rev = y 3) ∨ (innerEnd c = y 3 ∧ outerEnd c.rev = y 1) := by
    decide
  rcases key r p c with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a, a']
  exacts [h02, hneg _ _ h02, h13, hneg _ _ h13]

end Canon.LinkHomology.KhovanovRozansky

end
