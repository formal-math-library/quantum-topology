import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.GenericFormula
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.GenericParameters
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# A solution of a handle word with the full number of parameters

Let a solution of `x y x⁻¹ y⁻¹ s = 1` in a field have `s ≠ 1` and need `3 m + 3` parameters, `m` the
number of variables of `s`. Then the first three entries of its matrices of `s` are algebraically
independent, and, if some tuple over the ground field gives `s` a trace other than `2`, so are
these together with the numbers `w`, `t`, `p` of the parametrisation, none of whose denominators
vanishes.
-/

open Matrix Set
open scoped MatrixGroups

namespace Canon.CharacterVariety.Relator

universe u v w

variable {k : Type w} [Field k] {K : Type v} [Field K] [Algebra k K] {τ : Type u} [Fintype τ]

/-- A solution of the handle word on `s` that needs `3 m + 3` parameters in the field it
generates, with `s` not `1` at it. -/
structure IsFullPoint (k : Type w) [Field k] {K : Type v} [Field K] [Algebra k K]
    (s : FreeGroup τ) (ρ : Fin 2 ⊕ τ → SL(2, K)) : Prop where
  relation : FreeGroup.lift ρ (handleWord s) = 1
  rest_ne_one : FreeGroup.lift (fun i => ρ (Sum.inr i)) s ≠ 1
  hull_eq_top : ∀ S : Set K, TupleIn k S ρ → algebraicHull k S = ⊤
  le_trdeg : ((3 * Fintype.card τ + 3 : ℕ) : Cardinal) ≤ Algebra.trdeg k K

variable {s : FreeGroup τ} {ρ : Fin 2 ⊕ τ → SL(2, K)}

variable (ρ) in
/-- The first three entries of the matrices of the rest. -/
def restParams : τ × Fin 3 → K := fun x =>
  ![(ρ (Sum.inr x.1) : Matrix (Fin 2) (Fin 2) K) 0 0,
    (ρ (Sum.inr x.1) : Matrix (Fin 2) (Fin 2) K) 0 1,
    (ρ (Sum.inr x.1) : Matrix (Fin 2) (Fin 2) K) 1 0] x.2

variable (s ρ) in
/-- The trace free matrix `(s⁻¹ - 1) y` of a point. -/
noncomputable def pointShift : Matrix (Fin 2) (Fin 2) K :=
  ((((FreeGroup.lift fun i => ρ (Sum.inr i)) s)⁻¹ : SL(2, K)) - 1 : Matrix (Fin 2) (Fin 2) K) *
    (ρ (Sum.inl 1) : Matrix (Fin 2) (Fin 2) K)

variable (s ρ) in
/-- All parameters of a point: those of the rest and `w`, `t`, `p`. -/
noncomputable def pointParams : (τ × Fin 3) ⊕ Fin 3 → K :=
  Sum.elim (restParams ρ) ![pointShift s ρ 0 0, pointShift s ρ 0 1,
    (ρ (Sum.inl 0) : Matrix (Fin 2) (Fin 2) K) 0 0]

/-- The entries of a matrix of determinant one are algebraic over the first three, or over the
second and the fourth if the first vanishes. -/
theorem entriesIn_of_entries (X : SL(2, K)) {S : Set K}
    (h : ((X : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 ∧ (X : Matrix (Fin 2) (Fin 2) K) 0 0 ∈ S ∧
      (X : Matrix (Fin 2) (Fin 2) K) 0 1 ∈ S ∧ (X : Matrix (Fin 2) (Fin 2) K) 1 0 ∈ S) ∨
      ((X : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 ∧ (X : Matrix (Fin 2) (Fin 2) K) 0 1 ∈ S ∧
      (X : Matrix (Fin 2) (Fin 2) K) 1 1 ∈ S)) :
    EntriesIn k S (X : Matrix (Fin 2) (Fin 2) K) := by
  have hd := X.2
  rw [Matrix.det_fin_two] at hd
  have hS := subset_algebraicHull (k := k) S
  rcases h with ⟨h0, ha, hb, hc⟩ | ⟨h0, hb, hd'⟩
  · have he : (X : Matrix (Fin 2) (Fin 2) K) 1 1 = (1 + (X : Matrix (Fin 2) (Fin 2) K) 0 1 *
        (X : Matrix (Fin 2) (Fin 2) K) 1 0) / (X : Matrix (Fin 2) (Fin 2) K) 0 0 := by
      rw [eq_div_iff h0]; linear_combination hd
    intro a b
    fin_cases a <;> fin_cases b
    exacts [hS ha, hS hb, hS hc,
      he ▸ div_mem (add_mem (one_mem _) (mul_mem (hS hb) (hS hc))) (hS ha)]
  · have hb0 : (X : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0 := fun e => by simp [h0, e] at hd
    have he : (X : Matrix (Fin 2) (Fin 2) K) 1 0 = -((X : Matrix (Fin 2) (Fin 2) K) 0 1)⁻¹ := by
      rw [h0] at hd
      field_simp
      linear_combination -hd
    intro a b
    fin_cases a <;> fin_cases b
    exacts [by simp [h0], hS hb, he ▸ neg_mem (inv_mem (hS hb)), hS hd']

/-- A matrix of determinant one with nonzero upper left entry is determined by three entries, so
the trace of a word in such matrices maps to the trace of the word in the images. -/
theorem map_trace_lift {α : Type*} {R F : Type*} [CommRing R] [Field F] (g : R →+* F)
    (T : α → SL(2, R)) (σ : α → SL(2, F)) (r : FreeGroup α)
    (h0 : ∀ i, (σ i : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (e0 : ∀ i, g ((T i : Matrix (Fin 2) (Fin 2) R) 0 0) = (σ i : Matrix (Fin 2) (Fin 2) F) 0 0)
    (e1 : ∀ i, g ((T i : Matrix (Fin 2) (Fin 2) R) 0 1) = (σ i : Matrix (Fin 2) (Fin 2) F) 0 1)
    (e2 : ∀ i, g ((T i : Matrix (Fin 2) (Fin 2) R) 1 0) = (σ i : Matrix (Fin 2) (Fin 2) F) 1 0) :
    g ((FreeGroup.lift T r : Matrix (Fin 2) (Fin 2) R).trace) =
      (FreeGroup.lift σ r : Matrix (Fin 2) (Fin 2) F).trace := by
  have hT : ∀ i, SpecialLinearGroup.map g (T i) = σ i := fun i => by
    have hd := (σ i).2
    have hd' := congrArg g (T i).2
    rw [Matrix.det_fin_two] at hd
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one, e0, e1, e2] at hd'
    have h11 : g ((T i : Matrix (Fin 2) (Fin 2) R) 1 1) = (σ i : Matrix (Fin 2) (Fin 2) F) 1 1 :=
      mul_left_cancel₀ (h0 i) (by linear_combination hd' - hd)
    apply Subtype.ext
    ext a b
    change g ((T i : Matrix (Fin 2) (Fin 2) R) a b) = _
    fin_cases a <;> fin_cases b
    exacts [e0 i, e1 i, e2 i, h11]
  have hlift : SpecialLinearGroup.map g (FreeGroup.lift T r) = FreeGroup.lift σ r := by
    rw [← MonoidHom.comp_apply]
    exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun i => by simp [hT]) r
  rw [← hlift, AddMonoidHom.map_trace]
  rfl

namespace IsFullPoint

variable (h : IsFullPoint k s ρ)
include h

/-- A set over which the point is algebraic has at least `3 m + 3` elements. -/
theorem le_card {S : Finset K} (hS : TupleIn k (S : Set K) ρ) :
    3 * Fintype.card τ + 3 ≤ S.card :=
  Nat.cast_le.1 (h.le_trdeg.trans (trdeg_le_card_of_algebraicHull_eq_top (h.hull_eq_top _ hS)))

/-- The relation, with `s` moved to the right. -/
theorem left_mul_middle :
    ρ (Sum.inl 0) * ρ (Sum.inl 1) =
      (FreeGroup.lift (fun i => ρ (Sum.inr i)) s)⁻¹ * ρ (Sum.inl 1) * ρ (Sum.inl 0) := by
  have h1 := h.relation
  rw [lift_handleWord] at h1
  set X := ρ (Sum.inl 0)
  set Y := ρ (Sum.inl 1)
  set Z := FreeGroup.lift (fun i => ρ (Sum.inr i)) s
  calc X * Y = (X * Y * X⁻¹ * Y⁻¹ * Z) * (Z⁻¹ * Y * X) := by group
    _ = Z⁻¹ * Y * X := by rw [h1, one_mul]

/-- The trace free property of `(s⁻¹ - 1) y`. -/
theorem trace_pointShift : (pointShift s ρ).trace = 0 := by
  set X := ρ (Sum.inl 0)
  set Y := ρ (Sum.inl 1)
  set Z := FreeGroup.lift (fun i => ρ (Sum.inr i)) s
  have e : Z⁻¹ * Y = X * Y * X⁻¹ := by
    change Z⁻¹ * Y = ρ (Sum.inl 0) * ρ (Sum.inl 1) * (ρ (Sum.inl 0))⁻¹
    rw [h.left_mul_middle, mul_inv_cancel_right]
  change ((((Z⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) - 1) *
    (Y : Matrix (Fin 2) (Fin 2) K)).trace = 0
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, ← SpecialLinearGroup.coe_mul, e,
    SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
    ← mul_assoc, inv_mul_cancel, one_mul, sub_self]

/-- The middle matrix is not scalar. -/
theorem middle_ne_smul_one (c : K) : (ρ (Sum.inl 1) : Matrix (Fin 2) (Fin 2) K) ≠ c • 1 := by
  intro hc
  have hcomm : ρ (Sum.inl 0) * ρ (Sum.inl 1) = ρ (Sum.inl 1) * ρ (Sum.inl 0) := Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hc]; simp)
  have h1 := h.left_mul_middle
  rw [hcomm, mul_assoc] at h1
  exact h.rest_ne_one (inv_eq_one.1 (mul_eq_right.1 h1.symm))

/-- One more parameter gives `x`. -/
theorem le_card_succ {S : Finset K} (hrest : TupleIn k (S : Set K) fun i => ρ (Sum.inr i))
    (hY : EntriesIn k (S : Set K) (ρ (Sum.inl 1) : Matrix (Fin 2) (Fin 2) K)) :
    3 * Fintype.card τ + 3 ≤ S.card + 1 := by
  classical
  obtain ⟨S', h1, h2, hX⟩ := exists_entriesIn_of_intertwines hY ((hrest.lift s).inv.mul hY)
    h.middle_ne_smul_one (X := ρ (Sum.inl 0)) (by
      rw [← SpecialLinearGroup.coe_mul, h.left_mul_middle, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_mul])
  have hle : (S : Set K) ⊆ algebraicHull k (S' : Set K) :=
    (Finset.coe_subset.2 h1).trans (subset_algebraicHull _)
  refine (h.le_card (S := S') ?_).trans h2
  rintro (i | i)
  · fin_cases i
    exacts [hX, hY.mono hle]
  · exact (hrest i).mono hle

/-- A set for the rest extends to one for the point by three elements. -/
theorem exists_extend {S₀ : Finset K} (hrest : TupleIn k (S₀ : Set K) fun i => ρ (Sum.inr i)) :
    ∃ S : Finset K, S₀ ⊆ S ∧ S.card ≤ S₀.card + 3 ∧ TupleIn k (S : Set K) ρ := by
  classical
  have hT : EntriesIn k (S₀ : Set K) ((((FreeGroup.lift fun i => ρ (Sum.inr i)) s)⁻¹ : SL(2, K)) -
      1 : Matrix (Fin 2) (Fin 2) K) := fun a b =>
    sub_mem ((hrest.lift s).inv a b) (by by_cases hab : a = b <;> simp [Matrix.one_apply, hab])
  have hT0 : ((((FreeGroup.lift fun i => ρ (Sum.inr i)) s)⁻¹ : SL(2, K)) - 1 :
      Matrix (Fin 2) (Fin 2) K) ≠ 0 := fun h0 =>
    h.rest_ne_one (inv_eq_one.1 (Subtype.ext (sub_eq_zero.1 h0)))
  obtain ⟨S₁, h1, h2, hY⟩ := exists_entriesIn_of_trace_eq_zero hT hT0 h.trace_pointShift
  have hle : (S₀ : Set K) ⊆ algebraicHull k (S₁ : Set K) :=
    (Finset.coe_subset.2 h1).trans (subset_algebraicHull _)
  obtain ⟨S', h1', h2', hX⟩ := exists_entriesIn_of_intertwines hY
    (((hrest.lift s).inv.mono hle).mul hY)
    h.middle_ne_smul_one (X := ρ (Sum.inl 0)) (by
      rw [← SpecialLinearGroup.coe_mul, h.left_mul_middle, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_mul])
  refine ⟨S', h1.trans h1', by omega, ?_⟩
  have hle' : (S₁ : Set K) ⊆ algebraicHull k (S' : Set K) :=
    (Finset.coe_subset.2 h1').trans (subset_algebraicHull _)
  rintro (i | i)
  · fin_cases i
    exacts [hX, hY.mono hle']
  · exact ((hrest i).mono hle).mono hle'

/-- No upper left entry of the rest vanishes. -/
theorem upperLeft_ne_zero (i₀ : τ) : (ρ (Sum.inr i₀) : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
  classical
  intro h0
  let M : τ → Matrix (Fin 2) (Fin 2) K := fun i => ρ (Sum.inr i)
  let P : τ → Finset K := fun i =>
    if M i 0 0 = 0 then {M i 0 1, M i 1 1} else {M i 0 0, M i 0 1, M i 1 0}
  have hP : ∀ i, (P i).card ≤ 3 := fun i => by
    by_cases hi : M i 0 0 = 0
    · simp only [P, if_pos hi]
      exact Finset.card_le_two.trans (by norm_num)
    · simp only [P, if_neg hi]
      exact Finset.card_le_three
  have hrest : TupleIn k ((Finset.univ.biUnion P : Finset K) : Set K)
      fun i => ρ (Sum.inr i) := fun i => by
    refine entriesIn_of_entries _ ?_
    by_cases hi : M i 0 0 = 0
    · exact Or.inr ⟨hi, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        by simp [P, M, hi]⟩), Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        by simp [P, M, hi]⟩)⟩
    · exact Or.inl ⟨hi, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        by simp [P, M, hi]⟩), Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        by simp [P, M, hi]⟩), Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        by simp [P, M, hi]⟩)⟩
  have hlt : ∑ i, (P i).card < ∑ _i : τ, 3 :=
    Finset.sum_lt_sum (fun i _ => hP i) ⟨i₀, Finset.mem_univ _, by
      simp only [P, M, h0, if_true]
      exact Finset.card_le_two.trans_lt (by norm_num)⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  obtain ⟨S, -, hS, hS'⟩ := h.exists_extend hrest
  have := h.le_card hS'
  have := Finset.card_biUnion_le (s := (Finset.univ : Finset τ)) (t := P)
  omega

/-- The parametrised tuple of the parameters of a point is the rest of the point. -/
theorem paramTuple_restParams : paramTuple (restParams ρ) = fun i => ρ (Sum.inr i) := by
  funext i
  apply Subtype.ext
  have hd := (ρ (Sum.inr i)).2
  rw [Matrix.det_fin_two] at hd
  change ((slOfParams _ _ _ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) = _
  rw [coe_slOfParams (by simpa [restParams] using h.upperLeft_ne_zero i)]
  ext a b
  fin_cases a <;> fin_cases b
  · simp [restParams]
  · simp [restParams]
  · simp [restParams]
  · simp [restParams, div_eq_iff (h.upperLeft_ne_zero i)]
    linear_combination -hd

/-- The finite set of the parameters of the rest carries the rest. -/
theorem tupleIn_restParams [DecidableEq K] :
    TupleIn k ((Finset.univ.image (restParams ρ) : Finset K) : Set K) fun i => ρ (Sum.inr i) :=
  fun i => entriesIn_of_entries _ (Or.inl ⟨h.upperLeft_ne_zero i,
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, 0), Finset.mem_univ _, rfl⟩),
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, 1), Finset.mem_univ _, rfl⟩),
    Finset.mem_coe.2 (Finset.mem_image.2 ⟨(i, 2), Finset.mem_univ _, rfl⟩)⟩)

omit h [Algebra k K] in
/-- There are at most `3 m` parameters of the rest. -/
theorem card_image_restParams [DecidableEq K] :
    (Finset.univ.image (restParams ρ)).card ≤ 3 * Fintype.card τ :=
  Finset.card_image_le.trans (by simp [mul_comm])

/-- The parameters of the rest are algebraically independent. -/
theorem algebraicIndependent_restParams : AlgebraicIndependent k (restParams ρ) := by
  classical
  obtain ⟨S, hsub, hcard, hS⟩ := h.exists_extend h.tupleIn_restParams
  have h0 := card_image_restParams (ρ := ρ)
  have hS' := h.le_card hS
  have hind := algebraicIndependent_of_algebraicHull_eq_top (h.hull_eq_top _ hS)
    ((Nat.cast_le.2 (by omega)).trans h.le_trdeg)
  have hinj : Function.Injective (restParams ρ) := by
    rw [← Finset.coe_univ.symm.subst (motive := fun t => Set.InjOn (restParams ρ) t ↔ _)
      Set.injOn_univ, ← Finset.card_image_iff, Finset.card_univ]
    simp
    omega
  exact hind.comp (fun x => (⟨restParams ρ x,
    hsub (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩ : S)) fun x y hxy =>
      hinj (congrArg Subtype.val hxy)

/-- If some tuple over the ground field gives `s` a trace other than `2`, then `s⁻¹ - 1` is
invertible at the point. -/
theorem restDet_ne_zero {ρ₀ : τ → SL(2, k)}
    (h00 : ∀ i, (ρ₀ i : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0)
    (htr : (FreeGroup.lift ρ₀ s : Matrix (Fin 2) (Fin 2) k).trace ≠ 2) :
    restDet s (restParams ρ) ≠ 0 := by
  classical
  let e : τ × Fin 3 → k := fun x => ![(ρ₀ x.1 : Matrix (Fin 2) (Fin 2) k) 0 0,
    (ρ₀ x.1 : Matrix (Fin 2) (Fin 2) k) 0 1, (ρ₀ x.1 : Matrix (Fin 2) (Fin 2) k) 1 0] x.2
  let ev : MvPolynomial (τ × Fin 3) k →+* k := MvPolynomial.eval e
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  let R := Localization.AtPrime (RingHom.ker ev)
  have hinj := algebraicIndependent_iff_injective_aeval.1 h.algebraicIndependent_restParams
  let gK : R →+* K := IsLocalization.lift (M := (RingHom.ker ev).primeCompl)
    (g := ((MvPolynomial.aeval (restParams ρ) : MvPolynomial (τ × Fin 3) k →ₐ[k] K) :
      MvPolynomial (τ × Fin 3) k →+* K))
    fun y => IsUnit.mk0 _ fun h0 => y.2 (by
      have h1 := hinj (h0.trans (map_zero (MvPolynomial.aeval (restParams ρ))).symm)
      exact h1.symm ▸ (zero_mem _))
  let gC : R →+* k := IsLocalization.lift (M := (RingHom.ker ev).primeCompl) (g := ev)
    fun y => IsUnit.mk0 _ y.2
  let X' : τ × Fin 3 → R := fun x => algebraMap (MvPolynomial (τ × Fin 3) k) R (MvPolynomial.X x)
  have hu : ∀ i, IsUnit (X' (i, 0)) := fun i =>
    IsLocalization.map_units R (M := (RingHom.ker ev).primeCompl)
      ⟨MvPolynomial.X (i, 0), fun h0 => h00 i (by simpa [ev, e] using h0)⟩
  let T : τ → SL(2, R) := fun i => ⟨!![X' (i, 0), X' (i, 1); X' (i, 2),
    (1 + X' (i, 1) * X' (i, 2)) * ↑(hu i).unit⁻¹], by
      rw [Matrix.det_fin_two_of, mul_left_comm, IsUnit.mul_val_inv, mul_one]; ring⟩
  have hK : ∀ x, gK (X' x) = restParams ρ x := fun x => by simp [gK, X']
  have hC : ∀ x, gC (X' x) = e x := fun x => by simp [gC, X', ev]
  have hz : gK ((FreeGroup.lift T s : Matrix (Fin 2) (Fin 2) R).trace - 2) =
      -restDet s (restParams ρ) := by
    rw [map_sub, map_trace_lift gK T (fun i => ρ (Sum.inr i)) s
      (fun i => h.upperLeft_ne_zero i) (fun i => hK (i, 0)) (fun i => hK (i, 1))
      (fun i => hK (i, 2)), map_ofNat, restDet, restInv, h.paramTuple_restParams,
      SpecialLinearGroup.coe_inv, Matrix.det_fin_two]
    have hd := (FreeGroup.lift (fun i => ρ (Sum.inr i)) s).2
    rw [Matrix.det_fin_two] at hd
    simp [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    linear_combination hd
  intro h0
  rw [h0, neg_zero] at hz
  obtain ⟨f, m, hfm⟩ := IsLocalization.exists_mk'_eq (RingHom.ker ev).primeCompl
    ((FreeGroup.lift T s : Matrix (Fin 2) (Fin 2) R).trace - 2)
  rw [← hfm, IsLocalization.lift_mk'_spec, mul_zero] at hz
  obtain rfl := hinj (hz.trans (map_zero (MvPolynomial.aeval (restParams ρ))).symm)
  refine htr (sub_eq_zero.1 ?_)
  rw [← map_trace_lift gC T ρ₀ s h00 (fun i => hC (i, 0)) (fun i => hC (i, 1))
    (fun i => hC (i, 2)),
    ← map_ofNat gC 2, ← map_sub, ← hfm]
  simp

end IsFullPoint

end Canon.CharacterVariety.Relator
