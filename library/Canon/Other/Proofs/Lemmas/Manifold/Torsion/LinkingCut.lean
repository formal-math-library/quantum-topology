import Canon.Other.Proofs.Lemmas.LinearAlgebra.KernelComplement
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RowBasis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SubcomplexTorsion
import Mathlib.Data.ZMod.Basic

/-!
# The sign of the torsion of a complex cut along circles

A real complex of length three has a subcomplex with the homology of `m` circles, and the
quotient has arcs between the circles, `m` surfaces with a symmetric matrix `B` as boundary up to
sign, and one cycle of top degree. The sign-refined torsion of the complex, for the basis that the
kernel of `B` and a dual family give, has the sign of those of the two parts, times the sign of
the extension and `(-1)` to the positive index of inertia of `B`.

## Main results

* `Canon.BasedChainComplex.torsion_eq_of_rows`: the torsion from lists of lifts and cycles.
* `Canon.BasedChainComplex.exists_homologyBasis_of_linkingCut`: the bases and the real sign.
* `Canon.BasedChainComplex.sign_mul_torsion_of_linkingCut`: the product with a twisted torsion.
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

variable {F : Type*} [Field F] {C : BasedChainComplex F} {hb : C.HomologyBasis}

/-- The rows of an adapted basis as a list. -/
theorem AdaptedLifts.det_matrix_eq_rowDet (A : C.AdaptedLifts hb) (i : ℕ) :
    (A.matrix i).det = rowDet (List.ofFn (fun j => C.d i (A.lift i j)) ++
      List.ofFn (fun j => (A.cycle i j : C.Chains i)) ++ List.ofFn (A.prevLift i)) := by
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append, rowDet_ofFn _ (C.rank_eq i).symm]
  congr 1
  ext k l
  obtain ⟨(j | j) | j, rfl⟩ := (C.blockEquiv i).symm.surjective k <;>
    simp [AdaptedLifts.matrix, AdaptedLifts.vec, blockEquiv]

theorem eq_of_rank_eq_zero {i : ℕ} (h : C.rank i = 0) :
    C.boundaryRank i = 0 ∧ C.betti i = 0 ∧ C.prevRank i = 0 := by
  have := C.rank_eq i
  omega

/-- The torsion of a complex of length three from lists of lifts and cycles representing the
bases of the homology, the determinants of the lists being non-zero. -/
theorem torsion_eq_of_rows (hL : C.length ≤ 3) (u₀ : List (C.Chains 1)) (u₁ : List (C.Chains 2))
    (u₂ : List (C.Chains 3)) (z : ∀ i, Fin (C.betti i) → C.cycles i)
    (hz : ∀ i j, C.homologyMk i (z i j) = hb i j) {D₀ D₁ D₂ D₃ : F}
    (h₀ : rowDet (u₀.map (C.d 0) ++ List.ofFn (fun j => (z 0 j : C.Chains 0))) = D₀)
    (h₁ : rowDet (u₁.map (C.d 1) ++ List.ofFn (fun j => (z 1 j : C.Chains 1)) ++ u₀) = D₁)
    (h₂ : rowDet (u₂.map (C.d 2) ++ List.ofFn (fun j => (z 2 j : C.Chains 2)) ++ u₁) = D₂)
    (h₃ : rowDet (List.ofFn (fun j => (z 3 j : C.Chains 3)) ++ u₂) = D₃)
    (n₀ : D₀ ≠ 0) (n₁ : D₁ ≠ 0) (n₂ : D₂ ≠ 0) (n₃ : D₃ ≠ 0) :
    C.torsion hb = D₀⁻¹ * D₁ * D₂⁻¹ * D₃ := by
  subst h₀ h₁ h₂ h₃
  have hlen : ∀ {n : ℕ} {l : List (Fin n → F)}, rowDet l ≠ 0 → l.length = n := fun h =>
    by_contra fun hn => h (rowDet_of_length_ne hn)
  have hr : ∀ i, 3 ≤ i → C.boundaryRank i = 0 := fun i hi => by
    have := C.rank_eq (i + 1)
    rw [C.rank_eq_zero _ (by omega)] at this
    simp only [prevRank] at this
    omega
  have hlen₀ : u₀.length = C.boundaryRank 0 := by
    have := hlen n₀; have := C.rank_eq 0
    simp [prevRank] at *; omega
  have hlen₁ : u₁.length = C.boundaryRank 1 := by
    have := hlen n₁; have := C.rank_eq 1
    simp [prevRank] at *; omega
  have hlen₂ : u₂.length = C.boundaryRank 2 := by
    have := hlen n₂; have := C.rank_eq 2
    simp [prevRank] at *; omega
  let u : ∀ i, Fin (C.boundaryRank i) → C.Chains (i + 1)
    | 0 => fun j => u₀.get (j.cast hlen₀.symm)
    | 1 => fun j => u₁.get (j.cast hlen₁.symm)
    | 2 => fun j => u₂.get (j.cast hlen₂.symm)
    | _ + 3 => 0
  have hu₀ : u₀ = List.ofFn (u 0) := List.ext_getElem (by simp [hlen₀]) fun _ _ _ => by simp [u]
  have hu₁ : u₁ = List.ofFn (u 1) := List.ext_getElem (by simp [hlen₁]) fun _ _ _ => by simp [u]
  have hu₂ : u₂ = List.ofFn (u 2) := List.ext_getElem (by simp [hlen₂]) fun _ _ _ => by simp [u]
  have hdd : ∀ (i : ℕ) (v : C.Chains (i + 2)), C.d i (C.d (i + 1) v) = 0 := fun i v => by
    simp [d, mulVec_mulVec, C.differential_mul i]
  have hspan : ∀ i, Submodule.span F (Set.range fun j => C.d i (u i j)) = C.boundaries i := by
    intro i
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)) ?_
    rcases le_or_gt 3 i with hi | hi
    · rw [boundaries, LinearMap.range_eq_map]
      have : C.boundaries i = ⊥ := Submodule.finrank_eq_zero.1 (hr i hi)
      rw [← LinearMap.range_eq_map, ← boundaries, this]
      exact bot_le
    suffices H : ∀ (l : List (C.Chains (i + 1))), rowDet l ≠ 0 →
        (∀ v ∈ l, C.d i v = 0 ∨ v ∈ Set.range (u i)) →
          C.boundaries i ≤ Submodule.span F (Set.range fun j => C.d i (u i j)) by
      interval_cases i
      · refine H _ n₁ ?_
        simp only [hu₀, List.mem_append, List.mem_map, List.mem_ofFn', Set.mem_range]
        rintro v ((⟨w, -, rfl⟩ | ⟨j, rfl⟩) | h)
        exacts [.inl (hdd 0 w), .inl (z 1 j).2, .inr h]
      · refine H _ n₂ ?_
        simp only [hu₁, List.mem_append, List.mem_map, List.mem_ofFn', Set.mem_range]
        rintro v ((⟨w, -, rfl⟩ | ⟨j, rfl⟩) | h)
        exacts [.inl (hdd 1 w), .inl (z 2 j).2, .inr h]
      · refine H _ n₃ ?_
        simp only [hu₂, List.mem_append, List.mem_ofFn', Set.mem_range]
        rintro v (⟨j, rfl⟩ | h)
        exacts [.inl (z 3 j).2, .inr h]
    intro l hl hv
    rw [boundaries, LinearMap.range_eq_map, ← span_eq_top_of_rowDet_ne_zero hl,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hvl, rfl⟩
    rcases hv v hvl with h | ⟨j, rfl⟩
    · rw [SetLike.mem_coe, h]; exact zero_mem _
    · exact Submodule.subset_span ⟨j, rfl⟩
  let A : C.AdaptedLifts hb :=
    { cycle := z, homologyMk_cycle := hz, lift := u, span_lift := hspan }
  have he : ∀ (f : Fin (C.boundaryRank 3) → C.Chains 3), List.ofFn f = [] := fun f =>
    List.length_eq_zero_iff.1 (by simp [hr])
  rw [← A.value_eq_torsion, A.value_eq_prod_range hL]
  simp only [prod_range_succ, prod_range_zero, one_mul, A.det_matrix_eq_rowDet, A,
    AdaptedLifts.prevLift]
  simp only [hu₀, hu₁, hu₂, List.map_ofFn, Function.comp_def, he, List.nil_append]
  erw [List.ofFn_zero, List.append_nil]
  norm_num
  rfl

/-- The signs of the determinants combined. -/
private theorem pos_of_exponents {P U W : ℝ} {b ρ : ℕ} (hpos : 0 < P * (-1) ^ (b * ρ) * U * W)
    (s₀ s₁ s₂ s₃ a₀ a₁ q₀ q₁ q₂ q₃ : ℝ) (E N N' N'' k₀ k₁ : ℕ)
    (h₀ : s₀ * s₀ = 1) (h₁ : s₁ * s₁ = 1) (h₂ : s₂ * s₂ = 1) (h₃ : s₃ * s₃ = 1)
    (na₀ : a₀ ≠ 0) (na₁ : a₁ ≠ 0) (nq₀ : q₀ ≠ 0) (nq₁ : q₁ ≠ 0) (nq₂ : q₂ ≠ 0) (nq₃ : q₃ ≠ 0)
    (hE : ((E + N + N' + N'' + k₀ + k₁ : ℕ) : ZMod 2) = b * ρ) :
    0 < P * (s₀ * s₁ * s₂ * s₃ * (-1) ^ E) * ((-1) ^ N * (((-1) ^ k₀ * s₀ * (a₀ * q₀))⁻¹ *
      ((-1) ^ k₁ * s₁ * W * (a₁ * q₁)) * (s₂ * U * q₂)⁻¹ * (s₃ * q₃))) *
        ((-1) ^ N' * (a₀⁻¹ * a₁) * ((-1) ^ N'' * (q₀⁻¹ * q₁ * q₂⁻¹ * q₃))) := by
  have hU : U ≠ 0 := fun h => by simp [h] at hpos
  have hsign : ((-1 : ℝ) ^ E * (-1) ^ N * (-1) ^ N' * (-1) ^ N'' * (-1) ^ k₀ * (-1) ^ k₁) =
      (-1) ^ (b * ρ) := by
    simp only [← pow_add]
    refine neg_one_pow_congr ?_
    rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, hE, Nat.cast_mul]
  have ik : ((-1 : ℝ) ^ k₀)⁻¹ = (-1) ^ k₀ := by rw [← inv_pow, inv_neg_one]
  have hsq : 0 < (U⁻¹ * (a₀⁻¹ * a₁) * (q₀⁻¹ * q₁ * q₂⁻¹ * q₃)) ^ 2 := by
    have : U⁻¹ * (a₀⁻¹ * a₁) * (q₀⁻¹ * q₁ * q₂⁻¹ * q₃) ≠ 0 := by simp [*]
    positivity
  refine lt_of_lt_of_eq (mul_pos hpos hsq) ?_
  rw [← hsign]
  simp only [mul_inv, inv_eq_of_mul_eq_one_right h₀, inv_eq_of_mul_eq_one_right h₂, ik]
  linear_combination (-((-1 : ℝ) ^ E * (-1) ^ N * (-1) ^ N' * (-1) ^ N'' * (-1) ^ k₀ *
    (-1) ^ k₁) * P * W * U⁻¹ * a₀⁻¹ ^ 2 * q₀⁻¹ ^ 2 * q₂⁻¹ ^ 2 * a₁ ^ 2 * q₁ ^ 2 * q₃ ^ 2) *
      ((s₁ * s₁) * (s₂ * s₂) * (s₃ * s₃) * h₀ + (s₂ * s₂) * (s₃ * s₃) * h₁ + (s₃ * s₃) * h₂ + h₃) +
      ((-1 : ℝ) ^ E * (-1) ^ N * (-1) ^ N' * (-1) ^ N'' * (-1) ^ k₀ * (-1) ^ k₁ * P * W * U⁻¹ *
        a₀⁻¹ ^ 2 * q₀⁻¹ ^ 2 * q₂⁻¹ ^ 2 * a₁ ^ 2 * q₁ ^ 2 * q₃ ^ 2) * mul_inv_cancel₀ hU

variable {C A Q : BasedChainComplex ℝ}
  (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))
  {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1))) ℝ}
  (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (X i) 0 (Q.differential i))

include hπ in
/-- In a complex cut along circles a point, the loops of the duals to the kernel, the surfaces of
the kernel and the top class form bases of the homology, and the sign-refined torsion there has
the sign of those of the two parts times that of the extension and of the cut. -/
theorem exists_homologyBasis_of_linkingCut (hCL : C.length ≤ 3) (hAL : A.length ≤ 3)
    (hQL : Q.length ≤ 3) (hA₂ : A.rank 2 = 0) (hA₃ : A.rank 3 = 0) {n b : ℕ}
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsHermitian)
    (x y : Fin b → Fin (n + 1) → ℝ) (hx : ∀ i, B *ᵥ x i = 0)
    (hxy : ∀ i j, y i ⬝ᵥ x j = if i = j then 1 else 0)
    (hker : ∀ v, B *ᵥ v = 0 → v ∈ Submodule.span ℝ (Set.range x))
    (hbA : A.HomologyBasis) (hbQ : Q.HomologyBasis)
    (p : Fin (n + 1) → A.Chains 0) (core : Fin (n + 1) → A.cycles 1)
    (arc : Fin n → Q.cycles 1) (surface : Fin (n + 1) → Q.cycles 2) (μ : Q.cycles 3)
    (bA₀ : A.betti 0 = n + 1) (bA₁ : A.betti 1 = n + 1) (bQ₀ : Q.betti 0 = 0)
    (bQ₁ : Q.betti 1 = n) (bQ₂ : Q.betti 2 = n + 1) (bQ₃ : Q.betti 3 = 1)
    (hp : ∀ j, A.homologyMk 0 ⟨p (j.cast bA₀), trivial⟩ = hbA 0 j)
    (hcore : ∀ j, A.homologyMk 1 (core (j.cast bA₁)) = hbA 1 j)
    (harc : ∀ j, Q.homologyMk 1 (arc (j.cast bQ₁)) = hbQ 1 j)
    (hsurface : ∀ j, Q.homologyMk 2 (surface (j.cast bQ₂)) = hbQ 2 j)
    (hμ : ∀ j, Q.homologyMk 3 μ = hbQ 3 j)
    (darc : ∀ a, ∃ w, C.d 0 (joinChain π 1 (w, (arc a : Q.Chains 1))) =
      subIncl π 0 (p a.castSucc - p (Fin.last n)))
    (dsurface : ∀ a, C.d 1 (joinChain π 2 (0, (surface a : Q.Chains 2))) =
      subIncl π 1 (-∑ c, B a c • (core c : A.Chains 1))) :
    ∃ (hbC : C.HomologyBasis) (z : ∀ i, Fin (C.betti i) → C.cycles i),
      C.betti 0 = 1 ∧ C.betti 3 = 1 ∧ (∀ i j, C.homologyMk i (z i j) = hbC i j) ∧
      (∀ j, (z 0 j : C.Chains 0) = subIncl π 0 (p (Fin.last n))) ∧
      (∃ e : C.betti 1 = b, ∀ j, (z 1 j : C.Chains 1) =
        subIncl π 1 (∑ c, y (j.cast e) c • (core c : A.Chains 1))) ∧
      (∃ e : C.betti 2 = b, ∀ j, (z 2 j : C.Chains 2) =
        joinChain π 2 (0, ∑ c, x (j.cast e) c • (surface c : Q.Chains 2))) ∧
      (∀ j, (z 3 j : C.Chains 3) = joinChain π 3 (0, (μ : Q.Chains 3))) ∧
      0 < (-1) ^ sigPos B.toQuadraticForm' * ((extensionSign π 3 : ℤ) : ℝ) *
        C.signRefinedTorsion hbC * (A.signRefinedTorsion hbA * Q.signRefinedTorsion hbQ) := by
  classical
  choose eA darc using darc
  obtain ⟨ρ, w, hρ, hpos⟩ := exists_rowDet_kernel_complement hB x y hx hxy hker
  set U := rowDet (List.ofFn x ++ List.ofFn w)
  set W := rowDet (List.ofFn (fun i => -(B *ᵥ w i)) ++ List.ofFn y)
  -- The adapted lifts of the two parts with the given cycles.
  have hAhigh : ∀ i, A.betti (i + 2) = 0 := fun i => by
    refine (eq_of_rank_eq_zero ?_).2.1
    rcases i with _ | _ | i
    exacts [hA₂, hA₃, A.rank_eq_zero _ (by omega)]
  let zA : ∀ i, Fin (A.betti i) → A.cycles i
    | 0 => fun j => ⟨p (j.cast bA₀), trivial⟩
    | 1 => fun j => core (j.cast bA₁)
    | i + 2 => fun j => (j.cast (hAhigh i)).elim0
  have hzA : ∀ i j, A.homologyMk i (zA i j) = hbA i j
    | 0, j => hp j
    | 1, j => hcore j
    | i + 2, j => (j.cast (hAhigh i)).elim0
  have hQhigh : ∀ i, Q.betti (i + 4) = 0 := fun i =>
    (eq_of_rank_eq_zero (Q.rank_eq_zero _ (by omega))).2.1
  let zQ : ∀ i, Fin (Q.betti i) → Q.cycles i
    | 0 => fun j => (j.cast bQ₀).elim0
    | 1 => fun j => arc (j.cast bQ₁)
    | 2 => fun j => surface (j.cast bQ₂)
    | 3 => fun _ => μ
    | i + 4 => fun j => (j.cast (hQhigh i)).elim0
  have hzQ : ∀ i j, Q.homologyMk i (zQ i j) = hbQ i j
    | 0, j => (j.cast bQ₀).elim0
    | 1, j => harc j
    | 2, j => hsurface j
    | 3, j => hμ j
    | i + 4, j => (j.cast (hQhigh i)).elim0
  obtain ⟨A'⟩ := A.nonempty_adaptedLifts hbA
  let AA : A.AdaptedLifts hbA := { A' with cycle := zA, homologyMk_cycle := hzA }
  obtain ⟨Q'⟩ := Q.nonempty_adaptedLifts hbQ
  let AQ : Q.AdaptedLifts hbQ := { Q' with cycle := zQ, homologyMk_cycle := hzQ }
  set uA := List.ofFn (AA.lift 0) with huA
  set v₀ := List.ofFn (AQ.lift 0) with hv₀
  set v₁ := List.ofFn (AQ.lift 1) with hv₁
  set v₂ := List.ofFn (AQ.lift 2) with hv₂
  have hrA : A.boundaryRank 1 = 0 := (eq_of_rank_eq_zero hA₂).2.2
  have hrA' : A.boundaryRank 2 = 0 := (eq_of_rank_eq_zero hA₃).2.2
  have hrQ : Q.boundaryRank 3 = 0 := by
    have := Q.rank_eq 4
    rw [Q.rank_eq_zero 4 (by omega)] at this
    simp only [prevRank] at this
    omega
  -- The rows of the two parts.
  have nil : ∀ {α : Type} {k : ℕ} (f : Fin k → α), k = 0 → List.ofFn f = [] :=
    fun f hk => List.length_eq_zero_iff.1 (by simp [hk])
  have eA₀ : (AA.matrix 0).det = rowDet (uA.map (A.d 0) ++ List.ofFn p) := by
    rw [AA.det_matrix_eq_rowDet, nil (AA.prevLift 0) rfl, List.append_nil, huA, List.map_ofFn,
      List.ofFn_congr bA₀]
    rfl
  have eA₁ : (AA.matrix 1).det =
      rowDet (List.ofFn (fun c => (core c : A.Chains 1)) ++ uA) := by
    rw [AA.det_matrix_eq_rowDet, nil (fun j => A.d 1 (AA.lift 1 j)) hrA, List.nil_append,
      List.ofFn_congr bA₁]
    rfl
  have eQ₀ : (AQ.matrix 0).det = rowDet (v₀.map (Q.d 0)) := by
    rw [AQ.det_matrix_eq_rowDet, nil (AQ.prevLift 0) rfl, List.append_nil,
      nil (fun j => (AQ.cycle 0 j : Q.Chains 0)) bQ₀, List.append_nil, hv₀, List.map_ofFn]
    rfl
  have eQ₁ : (AQ.matrix 1).det =
      rowDet (v₁.map (Q.d 1) ++ List.ofFn (fun a => (arc a : Q.Chains 1)) ++ v₀) := by
    rw [AQ.det_matrix_eq_rowDet, hv₁, List.map_ofFn, List.ofFn_congr bQ₁]
    rfl
  have eQ₂ : (AQ.matrix 2).det =
      rowDet (v₂.map (Q.d 2) ++ List.ofFn (fun a => (surface a : Q.Chains 2)) ++ v₁) := by
    rw [AQ.det_matrix_eq_rowDet, hv₂, List.map_ofFn, List.ofFn_congr bQ₂]
    rfl
  have eQ₃ : (AQ.matrix 3).det = rowDet ([(μ : Q.Chains 3)] ++ v₂) := by
    rw [AQ.det_matrix_eq_rowDet, nil (fun j => Q.d 3 (AQ.lift 3 j)) hrQ, List.nil_append,
      List.ofFn_congr bQ₃, List.ofFn_succ, List.ofFn_zero]
    rfl
  -- Maps between the parts and the complex.
  let iQ i : Q.Chains i →ₗ[ℝ] C.Chains i := joinChain π i ∘ₗ LinearMap.inr ℝ _ _
  let pQ i : C.Chains i → Q.Chains i := fun v k => v ((π i).symm (Sum.inr k))
  have pQ_iQ : ∀ i v, pQ i (iQ i v) = v := fun i v => funext fun k => by
    simp [pQ, iQ, joinChain_apply]
  have pQ_join : ∀ i u v, pQ i (joinChain π i (u, v)) = v := fun i u v => funext fun k => by
    simp [pQ, joinChain_apply]
  have pQ_d : ∀ i v, pQ i (C.d i (iQ (i + 1) v)) = Q.d i v := fun i v => funext fun k => by
    simp only [pQ, iQ, LinearMap.comp_apply, LinearMap.inr_apply, d_joinChain π hπ,
      joinChain_apply, Equiv.apply_symm_apply, Sum.elim_inr]
  have hiA : ∀ i (v : A.Chains i), subIncl π i v =
      fun l => Sum.elim v (0 : Fin (Q.rank i) → ℝ) (π i l) := fun i v =>
    funext fun l => by simp [subIncl, joinChain_apply]
  have blocks : ∀ i (u : List (A.Chains i)) (v : List (C.Chains i)), u.length = A.rank i →
      v.length = Q.rank i → rowDet (u.map (subIncl π i) ++ v) =
        ((Equiv.Perm.sign (splitPerm (π i)) : ℤ) : ℝ) * rowDet u * rowDet (v.map (pQ i)) :=
    fun i u v hu hv => by
      rw [show (subIncl π i : A.Chains i → C.Chains i) = fun v l =>
          Sum.elim v (0 : Fin (Q.rank i) → ℝ) (π i l) from
        funext (hiA i)]
      exact rowDet_blocks (π i) u v hu hv
  have rA₀ := A.rank_eq 0
  have rA₁ := A.rank_eq 1
  have rQ₀ := Q.rank_eq 0
  have rQ₁ := Q.rank_eq 1
  have rQ₂ := Q.rank_eq 2
  have rQ₃ := Q.rank_eq 3
  simp only [prevRank, bA₀, bA₁, bQ₀, bQ₁, bQ₂, bQ₃, hrA, hrQ] at rA₀ rA₁ rQ₀ rQ₁ rQ₂ rQ₃
  set u₀ := uA.map (subIncl π 1) ++
    List.ofFn (fun a => joinChain π 1 (eA a, (arc a : Q.Chains 1))) ++
    v₀.map (iQ 1) with hu₀
  set u₁ := List.ofFn (fun i => iQ 2 (∑ a, w i a • (surface a : Q.Chains 2))) ++ v₁.map (iQ 2)
    with hu₁
  have hempty : ∀ i, A.rank i = 0 → rowDet ([] : List (A.Chains i)) = 1 := fun i h => by
    have : IsEmpty (Fin (A.rank i)) := by rw [h]; infer_instance
    rw [rowDet, dif_pos (by simp [h]), Matrix.det_isEmpty]
  -- The cycles of the whole complex.
  let c₀ : Fin 1 → C.cycles 0 := fun _ => ⟨subIncl π 0 (p (Fin.last n)), trivial⟩
  have hc₁ : ∀ i, subIncl π 1 (∑ c, y i c • (core c : A.Chains 1)) ∈ C.cycles 1 := fun i => by
    show C.d 0 _ = 0
    rw [d_subIncl π hπ, show A.d 0 (∑ c, y i c • (core c : A.Chains 1)) = 0 from
      (sum_mem fun c _ => Submodule.smul_mem _ _ (core c).2 :
        ∑ c, y i c • (core c : A.Chains 1) ∈ A.cycles 1), map_zero]
  let c₁ : Fin b → C.cycles 1 := fun i => ⟨_, hc₁ i⟩
  have hc₂ : ∀ i, joinChain π 2 (0, ∑ c, x i c • (surface c : Q.Chains 2)) ∈ C.cycles 2 :=
    fun i => by
      have dS : ∀ a, C.d 1 (iQ 2 (surface a : Q.Chains 2)) =
          subIncl π 1 (-∑ c, B a c • (core c : A.Chains 1)) := dsurface
      show C.d 1 (iQ 2 (∑ c, x i c • (surface c : Q.Chains 2))) = 0
      simp only [map_sum, map_smul, dS, ← Finset.sum_neg_distrib, ← neg_smul]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.smul_sum) ?_
      rw [Finset.sum_comm]
      refine sum_eq_zero fun c _ => ?_
      simp only [smul_smul, ← Finset.sum_smul]
      have h := congrFun (hx i) c
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
      have h' : ∑ a, x i a * -B a c = 0 := by
        simp only [mul_neg, sum_neg_distrib, neg_eq_zero]
        rw [← h]
        exact sum_congr rfl fun a _ => by
          rw [show B a c = B c a by simpa using (congrFun (congrFun hB.eq a) c).symm, mul_comm]
      rw [h', zero_smul]
  let c₂ : Fin b → C.cycles 2 := fun i => ⟨_, hc₂ i⟩
  have hc₃ : joinChain π 3 (0, (μ : Q.Chains 3)) ∈ C.cycles 3 := by
    show C.d 2 (iQ 3 (μ : Q.Chains 3)) = 0
    funext l
    obtain ⟨k | k, rfl⟩ := (π 2).symm.surjective l
    · exact (k.cast hA₂).elim0
    · exact (congrFun (pQ_d 2 (μ : Q.Chains 3)) k).trans (congrFun (show Q.d 2 _ = 0 from μ.2) k)
  let c₃ : Fin 1 → C.cycles 3 := fun _ => ⟨_, hc₃⟩
  -- Degree zero.
  have e₀ : rowDet (u₀.map (C.d 0) ++ List.ofFn (fun j => (c₀ j : C.Chains 0))) =
      (-1) ^ Q.boundaryRank 0 * ((Equiv.Perm.sign (splitPerm (π 0)) : ℤ) : ℝ) *
        ((AA.matrix 0).det * (AQ.matrix 0).det) := by
    have hz₀ : List.ofFn (fun j => (c₀ j : C.Chains 0)) =
        [subIncl π 0 (p (Fin.last n))] := by
      simp [c₀]
    have hu : u₀.map (C.d 0) = (uA.map (A.d 0) ++
        List.ofFn fun a => p a.castSucc - p (Fin.last n)).map (subIncl π 0) ++
          v₀.map (fun v => C.d 0 (iQ 1 v)) := by
      simp only [hu₀, List.map_append, List.map_map, List.map_ofFn, Function.comp_def]
      congr 2
      · exact List.map_congr_left fun v _ => d_subIncl π hπ 0 v
      · exact congrArg List.ofFn (funext fun a => darc a)
    have h := rowDet_swap ((uA.map (A.d 0) ++
        List.ofFn fun a => p a.castSucc - p (Fin.last n)).map (subIncl π 0))
      (v₀.map fun v => C.d 0 (iQ 1 v)) [subIncl π 0 (p (Fin.last n))] []
    simp only [List.append_nil] at h
    rw [hz₀, hu, h]
    rw [show ∀ (l : List (A.Chains 0)) a, l.map (subIncl π 0) ++ [subIncl π 0 a] =
      (l ++ [a]).map (subIncl π 0) from fun l a => by simp]
    rw [blocks 0 _ _ (by simp [huA]; omega) (by simp [hv₀]; omega), eA₀, eQ₀]
    have hp' : rowDet (uA.map (A.d 0) ++ (List.ofFn fun a => p a.castSucc - p (Fin.last n)) ++
        [p (Fin.last n)]) = rowDet (uA.map (A.d 0) ++ List.ofFn p) := by
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
        (if i = j then 1 else 0) - if i ≠ Fin.last n ∧ j = Fin.last n then 1 else 0
      have hM : M.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular (fun i j (hji : j < i) => ?_)]
        · exact prod_eq_one fun i _ => by simp [M]
        · simp [M, hji.ne', (hji.trans_le (Fin.le_last i)).ne]
      have := rowDet_combine (uA.map (A.d 0)) [] M p
        (Fin.snoc (fun a => p a.castSucc - p (Fin.last n)) (p (Fin.last n))) fun i => by
          cases i using Fin.lastCases with
          | last => simp [M, Finset.sum_ite_eq]
          | cast i => simp [M, sub_smul, Finset.sum_sub_distrib, (Fin.castSucc_lt_last i).ne]
      rw [hM, one_mul] at this
      rw [List.ofFn_succ', List.concat_eq_append] at this
      simpa [List.append_assoc] using this
    rw [List.append_assoc] at hp' ⊢
    rw [hp', List.map_map, show (pQ 0 ∘ fun v => C.d 0 (iQ 1 v)) = Q.d 0 from funext (pQ_d 0)]
    simp only [List.length_map, hv₀, List.length_ofFn, List.length_singleton, mul_one]
    ring
  -- Degree one.
  have e₁ : rowDet (u₁.map (C.d 1) ++ List.ofFn (fun j => (c₁ j : C.Chains 1)) ++ u₀) =
      (-1) ^ (Q.boundaryRank 1 * (b + A.boundaryRank 0)) *
        ((Equiv.Perm.sign (splitPerm (π 1)) : ℤ) : ℝ) * W *
        ((AA.matrix 1).det * (AQ.matrix 1).det) := by
    let T : (Fin (n + 1) → ℝ) → A.Chains 1 := fun r => ∑ c, r c • (core c : A.Chains 1)
    have hsw : ∀ i, C.d 1 (iQ 2 (∑ a, w i a • (surface a : Q.Chains 2))) =
        subIncl π 1 (T (-(B *ᵥ w i))) := fun i => by
      simp only [map_sum, map_smul, T]
      have dS : ∀ a, C.d 1 (iQ 2 (surface a : Q.Chains 2)) =
          subIncl π 1 (-∑ c, B a c • (core c : A.Chains 1)) := dsurface
      simp only [dS, map_neg, map_sum, map_smul, smul_neg, Finset.smul_sum, smul_smul,
        Pi.neg_apply, neg_smul, sum_neg_distrib, Matrix.mulVec, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine congrArg Neg.neg (sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_)
      rw [show B a c = B c a by simpa using (congrFun (congrFun hB.eq a) c).symm, mul_comm]
    have hu : u₁.map (C.d 1) = ((List.ofFn fun i => -(B *ᵥ w i)).map T).map (subIncl π 1) ++
        v₁.map (fun v => C.d 1 (iQ 2 v)) := by
      simp only [hu₁, List.map_append, List.map_map, List.map_ofFn, Function.comp_def, hsw]
    have hz₁ : List.ofFn (fun j => (c₁ j : C.Chains 1)) =
        ((List.ofFn y).map T).map (subIncl π 1) := by
      simp only [List.map_ofFn, Function.comp_def, c₁, T]
    have h := rowDet_swap (((List.ofFn fun i => -(B *ᵥ w i)).map T).map (subIncl π 1))
      (v₁.map fun v => C.d 1 (iQ 2 v)) ((((List.ofFn y).map T) ++ uA).map (subIncl π 1))
      (List.ofFn (fun a => joinChain π 1 (eA a, (arc a : Q.Chains 1))) ++ v₀.map (iQ 1))
    simp only [List.map_append, List.append_assoc] at h
    simp only [hu, hz₁, hu₀, List.append_assoc]
    rw [h]
    simp only [← List.append_assoc, ← List.map_append]
    rw [List.append_assoc, List.append_assoc,
      blocks 1 _ _ (by simp [huA]; omega) (by simp [hv₀, hv₁]; omega),
      eA₁, eQ₁]
    have hT := rowDet_combine_list [] uA ((List.ofFn fun i => -(B *ᵥ w i)) ++ List.ofFn y)
      (by simp; omega) fun c => (core c : A.Chains 1)
    simp only [List.nil_append] at hT
    rw [hT]
    simp only [List.map_append, List.map_map, List.map_ofFn, Function.comp_def, pQ_iQ, pQ_join,
      pQ_d,
      hv₁, huA, List.length_ofFn, List.length_append, List.map_id',
      List.append_assoc]
    ring
  -- Degrees two and three.
  have e₂ : rowDet ((v₂.map (iQ 3)).map (C.d 2) ++
      List.ofFn (fun j => (c₂ j : C.Chains 2)) ++ u₁) =
        ((Equiv.Perm.sign (splitPerm (π 2)) : ℤ) : ℝ) * U * (AQ.matrix 2).det := by
    let T : (Fin (n + 1) → ℝ) → Q.Chains 2 := fun r => ∑ c, r c • (surface c : Q.Chains 2)
    have h := blocks 2 [] ((v₂.map (iQ 3)).map (C.d 2) ++
      ((List.ofFn x ++ List.ofFn w).map T).map (iQ 2) ++ v₁.map (iQ 2))
      (by simp [hA₂]) (by simp [hv₁, hv₂]; omega)
    simp only [List.map_nil, List.nil_append] at h
    have hlhs : (v₂.map (iQ 3)).map (C.d 2) ++ List.ofFn (fun j => (c₂ j : C.Chains 2)) ++ u₁ =
        (v₂.map (iQ 3)).map (C.d 2) ++
          ((List.ofFn x ++ List.ofFn w).map T).map (iQ 2) ++ v₁.map (iQ 2) := by
      simp only [hu₁, List.map_append, List.map_ofFn, Function.comp_def, c₂, T, List.append_assoc]
      rfl
    have hproj : (v₂.map (iQ 3)).map (fun v => pQ 2 (C.d 2 v)) = v₂.map (Q.d 2) := by
      simp only [List.map_map, Function.comp_def, pQ_d]
    have hT := rowDet_combine_list (v₂.map (Q.d 2)) v₁ (List.ofFn x ++ List.ofFn w)
      (by simp; omega) fun c => (surface c : Q.Chains 2)
    rw [hlhs, h, eQ₂, hempty 2 hA₂, mul_one]
    simp only [List.map_append, List.map_map, Function.comp_def, pQ_iQ, pQ_d, List.map_id',
      List.map_ofFn, T] at hT ⊢
    rw [hT]
    ring
  have e₃ : rowDet (List.ofFn (fun j => (c₃ j : C.Chains 3)) ++ v₂.map (iQ 3)) =
      ((Equiv.Perm.sign (splitPerm (π 3)) : ℤ) : ℝ) * (AQ.matrix 3).det := by
    have h := blocks 3 [] (([(μ : Q.Chains 3)] ++ v₂).map (iQ 3)) (by simp [hA₃])
      (by simp [hv₂]; omega)
    simp only [List.map_nil, List.nil_append] at h
    have hlhs : List.ofFn (fun j => (c₃ j : C.Chains 3)) ++ v₂.map (iQ 3) =
        ([(μ : Q.Chains 3)] ++ v₂).map (iQ 3) := by
      simp [c₃, iQ]
    rw [hlhs, h, hempty 3 hA₃, eQ₃, mul_one, List.map_map]
    congr 2
    simp [Function.comp_def, pQ_iQ]
  -- The product of the three.
  have hU : U ≠ 0 := fun h => by simp [h] at hpos
  have hW : W ≠ 0 := fun h => by simp [h] at hpos
  have nA := AA.det_matrix_ne_zero
  have nQ := AQ.det_matrix_ne_zero
  obtain ⟨hbC, z, hz, ⟨bC₀, z₀⟩, ⟨bC₁, z₁⟩, ⟨bC₂, z₂⟩, bC₃, z₃⟩ :=
    exists_homologyBasis_of_rows hCL u₀ u₁ (v₂.map (iQ 3)) c₀ c₁ c₂ c₃
      (by rw [e₀]; simp [nA, nQ]) (by rw [e₁]; simp [nA, nQ, hW]) (by rw [e₂]; simp [nQ, hU])
      (by rw [e₃]; simp [nQ])
  refine ⟨hbC, z, bC₀, bC₃, hz, fun j => by rw [z₀ j], ⟨bC₁, fun j => by rw [z₁ j]⟩,
    ⟨bC₂, fun j => by rw [z₂ j]⟩, fun j => by rw [z₃ j], ?_⟩
  have hlist : ∀ {i k : ℕ} (e : C.betti i = k) (c : Fin k → C.cycles i),
      (∀ j, z i j = c (j.cast e)) →
        List.ofFn (fun j => (z i j : C.Chains i)) = List.ofFn fun a => (c a : C.Chains i) :=
    fun e c he => by
      rw [List.ofFn_congr e]
      exact congrArg List.ofFn (funext fun a => by rw [he]; rfl)
  have hτ := torsion_eq_of_rows hCL u₀ u₁ (v₂.map (iQ 3)) z hz
    (hlist bC₀ c₀ z₀ ▸ e₀) (hlist bC₁ c₁ z₁ ▸ e₁) (hlist bC₂ c₂ z₂ ▸ e₂) (hlist bC₃ c₃ z₃ ▸ e₃)
    (by simp [nA, nQ]) (by simp [nA, nQ, hW]) (by simp [nQ, hU]) (by simp [nQ])
  have hA₂det : (AA.matrix 2).det = 1 := by
    have : IsEmpty (Fin (A.rank 2)) := by rw [hA₂]; infer_instance
    exact Matrix.det_isEmpty
  have hA₃det : (AA.matrix 3).det = 1 := by
    have : IsEmpty (Fin (A.rank 3)) := by rw [hA₃]; infer_instance
    exact Matrix.det_isEmpty
  have hτA : A.torsion hbA = (AA.matrix 0).det⁻¹ * (AA.matrix 1).det := by
    rw [← AA.value_eq_torsion, AA.value_eq_prod_range hAL]
    simp [prod_range_succ, hA₂det, hA₃det]
  have hτQ : Q.torsion hbQ = (AQ.matrix 0).det⁻¹ * (AQ.matrix 1).det * (AQ.matrix 2).det⁻¹ *
      (AQ.matrix 3).det := by
    rw [← AQ.value_eq_torsion, AQ.value_eq_prod_range hQL]
    simp [prod_range_succ]
  -- The parity of the exponents.
  have hrC : ∀ i, C.rank i = A.rank i + Q.rank i := fun i => rank_eq_add π i
  have hev : ∀ E : BasedChainComplex ℝ, E.length ≤ 3 →
      Even (E.rank 0 + E.rank 1 + E.rank 2 + E.rank 3) →
        Even (∑ i ∈ range (E.length + 1), E.rank i) := fun E hE h => by
    rw [sum_subset (range_subset_range.2 (Nat.succ_le_succ hE)) fun i _ hi =>
      E.rank_eq_zero i (by simp at hi; omega)]
    simpa [sum_range_succ] using h
  have hA₂b : A.betti 2 = 0 := hAhigh 0
  have hA₃b : A.betti 3 = 0 := hAhigh 1
  rw [signRefinedTorsion, signRefinedTorsion, signRefinedTorsion,
    neg_one_pow_signExponent hAL (hev A hAL (Nat.even_iff.2 (by omega))),
    neg_one_pow_signExponent hQL (hev Q hQL (Nat.even_iff.2 (by omega))),
    neg_one_pow_signExponent hCL (hev C hCL (Nat.even_iff.2 (by simp only [hrC]; omega))),
    hτ, hτA, hτQ, extensionSign]
  simp only [sum_range_succ, sum_range_zero, prod_range_succ, prod_range_zero, zero_add, one_mul,
    hrC, bA₀, bA₁, hA₂b, hA₃b, bQ₀, bQ₁, bQ₂, bQ₃, bC₀, bC₁, bC₂, bC₃]
  push_cast
  set P : ℝ := (-1) ^ sigPos B.toQuadraticForm' with hP
  have hP' : 0 < P * (-1) ^ (b * ρ) * U * W := by rwa [hP, ← pow_add]
  have hn : ((n : ZMod 2)) = b + ρ + 1 := by
    have h := congrArg (Nat.cast : ℕ → ZMod 2) hρ
    push_cast at h
    rw [h]
    generalize (n : ZMod 2) = m
    revert m
    decide
  refine pos_of_exponents hP' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ (nA 0) (nA 1) (nQ 0)
    (nQ 1) (nQ 2) (nQ 3) ?_
  iterate 4
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [rA₀, rA₁, rQ₀, rQ₁, rQ₂, rQ₃, hA₂, hA₃]
  push_cast
  rw [hn]
  generalize (A.boundaryRank 0 : ZMod 2) = α
  generalize (Q.boundaryRank 0 : ZMod 2) = r₀
  generalize (Q.boundaryRank 1 : ZMod 2) = r₁
  generalize (Q.boundaryRank 2 : ZMod 2) = r₂
  generalize (b : ZMod 2) = b'
  generalize (ρ : ZMod 2) = ρ'
  revert α r₀ r₁ r₂ b' ρ'
  decide

/-- A complex over a ring, cut along circles: the product of the sign of the sign-refined real
torsion and of the torsion twisted into a field splits into those of the two parts, with the sign
`(-1)` to the positive index of the linking matrix. -/
theorem sign_mul_torsion_of_linkingCut {R : Type*} [CommRing R] {C A Q : BasedChainComplex R}
    (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))
    {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1))) R}
    (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
      fromBlocks (A.differential i) (X i) 0 (Q.differential i))
    (hCL : C.length ≤ 3) (hAL : A.length ≤ 3) (hQL : Q.length ≤ 3)
    (f : R →+* ℝ) {F : Type*} [Field F] (g : R →+* F) {p : ℕ}
    {hbA : (A.baseChange f).HomologyBasis} {hbQ : (Q.baseChange f).HomologyBasis}
    {hbC : (C.baseChange f).HomologyBasis}
    (hpos : 0 < (-1) ^ p * ((extensionSign π 3 : ℤ) : ℝ) *
      (C.baseChange f).signRefinedTorsion hbC *
        ((A.baseChange f).signRefinedTorsion hbA * (Q.baseChange f).signRefinedTorsion hbQ))
    (hA : (A.baseChange g).IsAcyclic) (hQ : (Q.baseChange g).IsAcyclic)
    (hC : (C.baseChange g).IsAcyclic) :
    ((SignType.sign ((C.baseChange f).signRefinedTorsion hbC) : ℤ) : F) * hC.torsion =
      (-1) ^ p *
        (((SignType.sign ((A.baseChange f).signRefinedTorsion hbA) : ℤ) : F) * hA.torsion) *
        (((SignType.sign ((Q.baseChange f).signRefinedTorsion hbQ) : ℤ) : F) * hQ.torsion) := by
  have ht : hC.torsion = ((extensionSign π 3 : ℤ) : F) * hA.torsion * hQ.torsion :=
    torsion_eq_extensionSign_mul (C := C.baseChange g) (A := A.baseChange g)
    (B := Q.baseChange g) π (blockForm_baseChange π hπ g) 3 hC hA hQ hCL hAL hQL
  rw [ht]
  have key : ((SignType.sign ((C.baseChange f).signRefinedTorsion hbC) : ℤ)) *
      (extensionSign π 3 : ℤ) = (-1) ^ p *
        ((SignType.sign ((A.baseChange f).signRefinedTorsion hbA) : ℤ) *
          (SignType.sign ((Q.baseChange f).signRefinedTorsion hbQ) : ℤ)) := by
    have h := sign_pos hpos
    rw [sign_mul, sign_mul, sign_mul, sign_mul] at h
    rcases Nat.even_or_odd p with hp | hp <;>
      rcases Int.units_eq_one_or (extensionSign π 3) with e | e <;>
      simp only [e, hp.neg_one_pow, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
        sign_one, Left.sign_neg] at h ⊢ <;>
      revert h <;>
      generalize SignType.sign ((C.baseChange f).signRefinedTorsion hbC) = c <;>
      generalize SignType.sign ((A.baseChange f).signRefinedTorsion hbA) = a <;>
      generalize SignType.sign ((Q.baseChange f).signRefinedTorsion hbQ) = q <;>
      revert c a q <;> decide
  have key' := congrArg (Int.cast : ℤ → F) key
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at key'
  linear_combination (hA.torsion * hQ.torsion) * key'

end Canon.BasedChainComplex

end
