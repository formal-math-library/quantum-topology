/-
The chains of a frame.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FixedFlag
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Frame

/-!
# The chains of a frame

When the chain of a frame has small codimension, the frame is a basis of its graded pieces: the
members, their dimensions and the periodic extension are those of the frame.

## Main results

* `SkeinStructure.PlaneCurve.finrank_chainSpan_eq_add_card`: the dimension of a member.
* `SkeinStructure.PlaneCurve.periodic_chainSpan`: the periodic extension.
* `SkeinStructure.PlaneCurve.IsFrame.ker_le`: a frame has the kernel of `x` deep in its chain.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

section Chain

variable {L n D : ℕ} {C : Type*} {β : C → Fin L × Fin n → ℂ} {r : C → ℤ}

/-- The periodic extension of the members below the period is the chain. -/
theorem periodic_chainSpan (hD : 0 < D) (hr : ∀ p, r p < D) (u : ℕ) :
    periodic L n D (fun v : Fin D => chainSpan L n D β r (v : ℕ)) u =
      chainSpan L n D β r (u : ℤ) := by
  rw [periodic, dif_pos hD, ← chainSpan_add_mul fun p => by
    have := hr p
    simp only
    omega]
  congr 1
  simp only
  rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div']

variable [Fintype C]

omit [Fintype C] in
/-- The member at a position below the period is spanned by the frame there and the member at
the period. -/
theorem chainSpan_eq_span_sup (hr : ∀ p, 0 ≤ r p) {u : ℤ} (hu : u ≤ D) :
    chainSpan L n D β r u =
      Submodule.span ℂ (β '' {p | u ≤ r p}) ⊔ chainSpan L n D β r D := by
  refine le_antisymm (chainSpan_le_iff.2 fun q p hq => ?_) (sup_le ?_ (chainSpan_anti hu))
  · rcases q with _ | q
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨p, by simpa using hq, by simp⟩)
    · refine Submodule.mem_sup_right (pow_mem_chainSpan _ p ?_)
      have := hr p
      have : (D : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * D := le_mul_of_one_le_left (by omega) (by omega)
      omega
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact mem_chainSpan p hp

/-- Part of a frame adds its number to the dimension of the member at the period. -/
theorem finrank_span_sup_eq_add_card (hL : 0 < L) (hC : Fintype.card C = n)
    (hr : ∀ p, 0 ≤ r p ∧ r p < D)
    (hker : LinearMap.ker (mulX L n) ≤ chainSpan L n D β r D) (P : C → Prop) [DecidablePred P] :
    finrank ℂ (Submodule.span ℂ (β '' {p | P p}) ⊔ chainSpan L n D β r D :
        Submodule ℂ (Fin L × Fin n → ℂ)) =
      finrank ℂ (chainSpan L n D β r D) + (Finset.univ.filter P).card := by
  classical
  set T := {p : C // P p}
  have hind : ∀ a : T → ℂ, ∑ p : T, a p • β p.1 ∈ chainSpan L n D β r D → a = 0 := by
    intro a ha
    let a' : C → ℂ := fun p => if h : P p then a ⟨p, h⟩ else 0
    have hsum : ∑ p, a' p • β p = ∑ p : T, a p • β p.1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P))
        fun p _ hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                         simp [a', hp],
        Finset.sum_subtype (p := P) _ fun p => by simp]
      exact Finset.sum_congr rfl fun p _ => by simp [a', p.2]
    have h0 := eq_zero_of_sum_smul_mem_chainSpan hL hC hr hker (hsum ▸ ha)
    funext p
    simpa [a', p.2] using congrFun h0 p.1
  have hli : LinearIndependent ℂ fun p : T => β p.1 := Fintype.linearIndependent_iff.2 fun a ha =>
    congrFun (hind a (ha ▸ zero_mem _))
  have himage : β '' {p | P p} = Set.range fun p : T => β p.1 := by ext; simp [T]
  have hdis : Submodule.span ℂ (β '' {p | P p}) ⊓ chainSpan L n D β r D = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    rw [himage, Submodule.mem_inf, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨⟨a, rfl⟩, hv⟩ := hv
    simp [hind a hv]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ (β '' {p | P p}))
    (chainSpan L n D β r D)
  rw [hdis, finrank_bot, add_zero, himage, finrank_span_eq_card hli, Fintype.card_subtype] at h
  rw [himage, h, add_comm]

/-- **The dimension of a member** below the period. -/
theorem finrank_chainSpan_eq_add_card (hL : 0 < L) (hC : Fintype.card C = n)
    (hr : ∀ p, 0 ≤ r p ∧ r p < D)
    (hker : LinearMap.ker (mulX L n) ≤ chainSpan L n D β r D) {u : ℤ} (hu : u ≤ D) :
    finrank ℂ (chainSpan L n D β r u) =
      finrank ℂ (chainSpan L n D β r D) + (Finset.univ.filter fun p => u ≤ r p).card := by
  rw [chainSpan_eq_span_sup (fun p => (hr p).1) hu]
  exact finrank_span_sup_eq_add_card hL hC hr hker _

end Chain

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J l : ℕ}

/-- The residues of the cells lie in one period. -/
theorem cellResidue_bounds (hD : 0 < D) (p : μ.cells) :
    0 ≤ (cellResidue D J p.1 : ℤ) ∧ (cellResidue D J p.1 : ℤ) < D :=
  ⟨Int.natCast_nonneg _, by exact_mod_cast cellResidue_lt hD p.1⟩

/-- Each summand of the shift is bounded by the content. -/
theorem abs_neg_ediv_le (hD : 0 < D) (hJ : J ≤ D) (c : ℤ) :
    |-(-((J : ℤ) * c) / D)| ≤ |c| := by
  have h1 := Int.emod_add_mul_ediv (-((J : ℤ) * c)) D
  have h2 := Int.emod_nonneg (-((J : ℤ) * c)) (by omega : (D : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos (-((J : ℤ) * c)) (by omega : (0 : ℤ) < D)
  set e := -((J : ℤ) * c) / D
  have hJc : |(J : ℤ) * c| ≤ D * |c| := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (abs_nonneg c)
  rw [abs_neg]
  by_contra hlt
  rw [not_le, lt_abs] at hlt
  obtain ⟨h4, h5⟩ := abs_le.1 hJc
  have h0 := abs_nonneg c
  rcases hlt with hlt | hlt
  · nlinarith [mul_le_mul_of_nonneg_left (by omega : |c| + 1 ≤ e) (by omega : (0 : ℤ) ≤ D)]
  · nlinarith [mul_le_mul_of_nonneg_left (by omega : e ≤ -|c| - 1) (by omega : (0 : ℤ) ≤ D)]

/-- The total of the shifts is small. -/
theorem abs_cellShift_le (hD : 0 < D) (hJ : J ≤ D) {n : ℕ} (hμ : μ.cells.card = n) :
    |cellShift μ D J| ≤ n * n - n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((n : ℤ) - 1)
    fun p hp => (abs_neg_ediv_le hD hJ _).trans ?_).trans ?_)
  · have := abs_content_lt_card hp
    omega
  · rw [hμ, nsmul_eq_mul]
    exact le_of_eq (by ring)

/-- A chain of the index of the ideals of colength `l` has the kernels of the powers of `x` deep
in it. -/
theorem ker_pow_le_of_index (hD : 0 < D) (hJ : J ≤ D) (hμ : μ.cells.card = f.natDegree)
    {β : μ.cells → ChainWindow f l → ℂ} {r : μ.cells → ℤ} (hr : ∀ p, 0 ≤ r p ∧ r p < D)
    {q i : ℕ} (hqi : q + i ≤ f.natDegree + 2)
    (hindex : (finrank ℂ (chainSpan (chainBound f.natDegree l) f.natDegree D β r 0) : ℤ) + l +
      (f.natDegree.choose 2 : ℕ) + cellShift μ D J =
        chainBound f.natDegree l * f.natDegree) :
    LinearMap.ker (mulX (chainBound f.natDegree l) f.natDegree ^ q) ≤
      chainSpan (chainBound f.natDegree l) f.natDegree D β r (i * D) := by
  set n := f.natDegree
  set L := chainBound n l
  have hstable : (chainSpan L n D β r 0).map (mulX L n) ≤ chainSpan L n D β r 0 := by
    rw [← chainSpan_add_period fun p => by simpa using (hr p).2]
    exact chainSpan_anti (by omega)
  have hchoose : ∀ m : ℕ, 2 * ((m.choose 2 : ℕ) : ℤ) + m = m * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      linarith [ih]
  have hsh := abs_le.1 (abs_cellShift_le hD hJ hμ)
  set k := L * n - finrank ℂ (chainSpan L n D β r 0)
  have hnn : (n : ℤ) ≤ n * n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact le_mul_of_one_le_left (by omega) (by omega)
  have hL : (L : ℤ) = l + 3 * (n * n) + 2 := by
    simp only [L, chainBound]
    push_cast
    ring
  have hle : finrank ℂ (chainSpan L n D β r 0) ≤ L * n := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hkz : (k : ℤ) = l + (n.choose 2 : ℕ) + cellShift μ D J := by
    simp only [k]
    push_cast [Nat.cast_sub hle]
    linarith [hindex]
  have hk : k + q + i ≤ L := by
    have := hchoose n
    omega
  refine (ker_mulX_pow_le_range (show i + k + q ≤ L by omega)).trans ?_
  rw [← zero_add ((i : ℤ) * D), chainSpan_add_mul fun p => by simpa using (hr p).2, pow_add,
    Module.End.mul_eq_comp, LinearMap.range_comp]
  exact Submodule.map_mono (range_mulX_pow_le_of_finrank hstable (by simp only [k]; omega))

variable {b : μ.cells → ChainWindow f l → ℂ}

/-- A frame has the kernel of `x` two periods deep. -/
theorem IsFrame.ker_le_two (hb : IsFrame f μ D J l b) (hD : 0 < D) (hJ : J ≤ D)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree) :
    LinearMap.ker (mulX (chainBound f.natDegree l) f.natDegree) ≤
      frameSpan f μ D J l b (2 * D) := by
  simpa [frameSpan] using ker_pow_le_of_index (q := 1) (i := 2) hD hJ hμ
    (fun p => cellResidue_bounds hD p) (by omega) hb.index

/-- A frame has the kernel of `x` in the next period. -/
theorem IsFrame.ker_le (hb : IsFrame f μ D J l b) (hD : 0 < D) (hJ : J ≤ D)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree) :
    LinearMap.ker (mulX (chainBound f.natDegree l) f.natDegree) ≤ frameSpan f μ D J l b D :=
  (hb.ker_le_two hD hJ hn hμ).trans (chainSpan_anti (by omega))

/-- The window is not empty in the direction of `x`. -/
theorem chainBound_pos (n l : ℕ) : 0 < chainBound n l := by
  simp [chainBound]

end SkeinStructure.PlaneCurve

end
