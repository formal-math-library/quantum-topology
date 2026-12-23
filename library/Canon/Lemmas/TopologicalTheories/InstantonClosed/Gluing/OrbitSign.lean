/-
The signs of trajectories modulo translation and of solutions of index zero do not depend on the
choices in their definitions, given that the auxiliary borders agree.
-/
import Canon.InstantonFloer.Closed.Continuation
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.ComplexFraming
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# Uniqueness of the signs of orbits and solutions

Two borders of one equation which are positive on one vector of the kernel give one orientation,
and so do two complex framings of a complex linear map: these are the auxiliary choices in the
sign of a trajectory.  Two gauge transformations which carry an irreducible connection to the
same connection differ by a sign, so they carry a framing to the same framing.

## Main results

* `FarTopology.InstantonClosed.relSign_eq_one_of_pos_of_mem_ker`,
  `FarTopology.InstantonClosed.relSign_eq_one_of_isComplexFraming`.
* `FarTopology.InstantonClosed.eq_or_eq_neg_of_gaugeTransform_eq`.
* `FarTopology.InstantonClosed.transportSign_change_ends`.
* `FarTopology.InstantonClosed.existsUnique_isOrbitSign`,
  `FarTopology.InstantonClosed.isSolutionSign_subsingleton`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed
open SingularInstanton (Border relSign TransportSign det_realification relSign_eq relSign_mul
  isFraming_of_relSign_ne_zero)
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)

noncomputable section

namespace FarTopology.InstantonClosed

section SignAlgebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- Two framings by one equation which are positive on one vector of the kernel give one
orientation. -/
theorem relSign_eq_one_of_pos_of_mem_ker (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    {v : U} (hv : v ∈ U0) (hDv : D v = 0) (hfm : f.m = 0) (hfn : f.n = 1) (hgm : g.m = 0)
    (hgn : g.n = 1) (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0)
    (hfv : ∀ i, 0 < f.Q v i) (hgv : ∀ i, 0 < g.Q v i) :
    relSign D U0 T0 Q0 f g = 1 := by
  obtain ⟨mf, nf, ψf, Qf, Mf⟩ := f
  obtain ⟨mg, ng, ψg, Qg, Mg⟩ := g
  obtain ⟨rfl, rfl⟩ : mf = 0 ∧ nf = 1 := ⟨hfm, hfn⟩
  obtain ⟨rfl, rfl⟩ : mg = 0 ∧ ng = 1 := ⟨hgm, hgn⟩
  set f : Border U T := ⟨0, 1, ψf, Qf, Mf⟩ with hfdef
  set g : Border U T := ⟨0, 1, ψg, Qg, Mg⟩ with hgdef
  have hf' := hf.isUniquelySolvable_pad 0 (μ := 0) (ν := 1) rfl rfl
  have hg' := hg.isUniquelySolvable_pad 0 (μ := 0) (ν := 1) rfl rfl
  have epad : ∀ (h : Border U T) (hn : h.n = 1) u, h.padQ 1 u 0 = h.Q u ⟨0, by omega⟩ :=
    fun h hn u => dif_pos _
  have hfpos : 0 < f.padQ 1 v 0 := by rw [epad f rfl]; exact hfv _
  have hgpos : 0 < g.padQ 1 v 0 := by rw [epad g rfl]; exact hgv _
  let w : U0 := (g.padQ 1 v 0)⁻¹ • ⟨v, hv⟩
  have hQw : ∀ (h : Border U T),
      (IsLinearMap ℝ fun u : U0 => h.padQ 1 u) →
        h.padQ 1 (w : U) 0 = (g.padQ 1 v 0)⁻¹ * h.padQ 1 v 0 := fun h hh => by
    have := congrFun (hh.map_smul (g.padQ 1 v 0)⁻¹ ⟨v, hv⟩) 0
    simpa [w] using this
  have hsolve : Border.solve D (U0 : Set U) (g.padψ 0) (g.padQ 1) (g.padM 0 1)
      ((0 : T), Pi.single 0 (1 : ℝ)) = ((w : U), 0) := by
    refine Border.solve_eq (hg'.existsUnique 0 T0.zero_mem _) ⟨w.2, Prod.ext ?_ ?_⟩
    · have h := hD.map_smul (g.padQ 1 v 0)⁻¹ ⟨v, hv⟩
      simp only [hDv, smul_zero, Submodule.coe_smul] at h
      simp [Border.extend, w, h]
    · funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [Border.extend, hQw g hg'.isLinearMap, hgpos.ne']
  rw [relSign_eq hD hf hg (μ := 0) (ν := 1) (a := 0) (b := 0) rfl rfl rfl rfl,
    ← Matrix.det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin 1)).symm, Matrix.det_fin_one]
  have hentry : ∀ (i : Fin 0 ⊕ Fin 1), i = Sum.inr 0 →
      Border.compMatrix D (U0 : Set U) (f.padψ 0) (g.padψ 0) (f.padQ 1) (g.padQ 1) (f.padM 0 1)
        (g.padM 0 1) i i = (g.padQ 1 v 0)⁻¹ * f.padQ 1 v 0 := by
    rintro i rfl
    simp [Border.compMatrix, hsolve, hQw g hg'.isLinearMap, hQw f hf'.isLinearMap, hgpos.ne']
  rw [Matrix.submatrix_apply, hentry _ (by simp), sign_pos (by positivity)]
  rfl

/-- The index of the real coordinate `b` of the complex coordinate `c`. -/
private def realIndex {K : ℕ} (c : Fin K) (b : Fin 2) : Fin (K * 2) :=
  finProdFinEquiv (c, b)

private theorem realIndex_inj {K : ℕ} {c c' : Fin K} {b b' : Fin 2} :
    realIndex c b = realIndex c' b' ↔ c = c' ∧ b = b' := by
  simp [realIndex]

/-- Multiplication by `i` of complex vectors written in real coordinates. -/
private def rotate {K : ℕ} (p : Fin (K * 2) → ℝ) (j : Fin (K * 2)) : ℝ :=
  if (finProdFinEquiv.symm j).2 = 0 then -p (realIndex (finProdFinEquiv.symm j).1 1)
  else p (realIndex (finProdFinEquiv.symm j).1 0)

private theorem rotate_zero_index {K : ℕ} (p : Fin (K * 2) → ℝ) (c : Fin K) :
    rotate p (realIndex c 0) = -p (realIndex c 1) := by
  unfold rotate
  rw [show finProdFinEquiv.symm (realIndex c 0) = (c, 0) from Equiv.symm_apply_apply _ _]
  simp

private theorem rotate_one_index {K : ℕ} (p : Fin (K * 2) → ℝ) (c : Fin K) :
    rotate p (realIndex c 1) = p (realIndex c 0) := by
  unfold rotate
  rw [show finProdFinEquiv.symm (realIndex c 1) = (c, 1) from Equiv.symm_apply_apply _ _]
  simp

/-- Real border data which come from complex ones. -/
private structure IsComplexData (J : U → U) (JT : T → T) (U0 : Submodule ℝ U) {K L : ℕ}
    (ψ : Fin (K * 2) → T) (Q : U → Fin (L * 2) → ℝ)
    (M : Matrix (Fin (L * 2)) (Fin (K * 2)) ℝ) : Prop where
  vector : ∀ c, ψ (realIndex c 1) = JT (ψ (realIndex c 0))
  form : ∀ u ∈ U0, Q (J u) = rotate (Q u)
  matrix : ∀ p, M.mulVec (rotate p) = rotate (M.mulVec p)

private theorem ext_realIndex {K : ℕ} {p q : Fin (K * 2) → ℝ}
    (h : ∀ c b, p (realIndex c b) = q (realIndex c b)) : p = q := by
  funext i
  obtain ⟨⟨c, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact h c b

private theorem mulVec_rotate_of_pairs {K L : ℕ} {M : Matrix (Fin (L * 2)) (Fin (K * 2)) ℝ}
    (h0 : ∀ r c, M (realIndex r 0) (realIndex c 1) = -M (realIndex r 1) (realIndex c 0))
    (h1 : ∀ r c, M (realIndex r 1) (realIndex c 1) = M (realIndex r 0) (realIndex c 0))
    (p : Fin (K * 2) → ℝ) : M.mulVec (rotate p) = rotate (M.mulVec p) := by
  have e : ∀ (q : Fin (K * 2) → ℝ) i, M.mulVec q i =
      ∑ c, (M i (realIndex c 0) * q (realIndex c 0) + M i (realIndex c 1) * q (realIndex c 1)) :=
    fun q i => by
      rw [Matrix.mulVec, dotProduct,
        ← (finProdFinEquiv (m := K) (n := 2)).sum_comp, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, realIndex]
  refine ext_realIndex fun r b => ?_
  fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, rotate_zero_index, e, rotate_one_index, h0, h1]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  · simp only [Fin.mk_one, Fin.isValue, rotate_one_index, e, rotate_zero_index, h0, h1]
    exact Finset.sum_congr rfl fun c _ => by ring

private theorem isComplexData_pad {J : U → U} {JT : T → T} (hJT : IsLinearMap ℝ JT) {k l : ℕ}
    {ψ : Fin k → T} {Q : U → Fin l → ℂ} {M : Matrix (Fin l) (Fin k) ℂ}
    (hQ : ∀ u ∈ U0, ∀ i, Q (J u) i = Complex.I * Q u i) (K L : ℕ) :
    IsComplexData J JT U0 ((Border.ofComplex JT k l ψ Q M).padψ (K * 2))
      ((Border.ofComplex JT k l ψ Q M).padQ (L * 2))
      ((Border.ofComplex JT k l ψ Q M).padM (K * 2) (L * 2)) := by
  have val : ∀ {n : ℕ} (c : Fin n) (b : Fin 2), (realIndex c b : ℕ) = b + 2 * c :=
    fun c b => rfl
  have par : ∀ {n : ℕ} (c : Fin n) (b : Fin 2), (realIndex c b : ℕ) % 2 = b := fun c b => by
    have := b.2
    rw [val]
    omega
  have lt : ∀ {n : ℕ} (m : ℕ) (c : Fin n) (b : Fin 2),
      ((realIndex c b : ℕ) < m * 2) ↔ (c : ℕ) < m :=
    fun m c b => by have := b.2; rw [val]; omega
  have coord : ∀ (m : ℕ) {n : ℕ} (c : Fin n) (b : Fin 2) (h : (realIndex c b : ℕ) < m * 2),
      (⟨(realIndex c b : ℕ), h⟩ : Fin (m * 2)).divNat = ⟨c, (lt m c b).1 h⟩ ∧
        (⟨(realIndex c b : ℕ), h⟩ : Fin (m * 2)).modNat = b := fun m n c b h => by
    have := b.2
    constructor <;> ext <;> simp [val] <;> omega
  refine ⟨fun c => ?_, fun u hu => ext_realIndex fun r b => ?_,
    mulVec_rotate_of_pairs (fun r c => ?_) fun r c => ?_⟩
  · by_cases hc : (c : ℕ) < k
    · simp [Border.padψ, Border.ofComplex, Border.ψ, (lt k c 0).2 hc, (lt k c 1).2 hc,
        coord k c 0 ((lt k c 0).2 hc), coord k c 1 ((lt k c 1).2 hc), par]
    · have h0 : JT 0 = 0 := hJT.map_zero
      simp [Border.padψ, Border.ofComplex, Border.m, lt, hc, h0]
  · by_cases hr : (r : ℕ) < l
    · fin_cases b <;>
        simp [rotate_zero_index, rotate_one_index, Border.padQ, Border.ofComplex, Border.Q,
          (lt l r 0).2 hr, (lt l r 1).2 hr, coord l r 0 ((lt l r 0).2 hr),
          coord l r 1 ((lt l r 1).2 hr), hQ u hu, par]
    · fin_cases b <;>
        simp [rotate_zero_index, rotate_one_index, Border.padQ, Border.ofComplex, Border.n, lt, hr]
  all_goals
    by_cases hr : (r : ℕ) < l <;> by_cases hc : (c : ℕ) < k
    · simp [Border.padM, Border.ofComplex, Border.M, (lt l r 0).2 hr, (lt l r 1).2 hr,
        (lt k c 0).2 hc, (lt k c 1).2 hc, coord l r 0 ((lt l r 0).2 hr),
        coord l r 1 ((lt l r 1).2 hr), coord k c 0 ((lt k c 0).2 hc),
        coord k c 1 ((lt k c 1).2 hc), par]
    all_goals
      simp [Border.padM, Border.ofComplex, Border.n, Border.m, lt, hr, hc]
      try simp only [val, Fin.isValue, Fin.val_zero, Fin.val_one]
      try (split_ifs <;> first | rfl | (exfalso; omega) | simp)

private theorem det_nonneg_of_pairs {K L : ℕ}
    {C : Matrix (Fin (K * 2) ⊕ Fin (L * 2)) (Fin (K * 2) ⊕ Fin (L * 2)) ℝ}
    (h : ∀ (row col : Fin K ⊕ Fin L),
      C (row.map (realIndex · 0) (realIndex · 0)) (col.map (realIndex · 1) (realIndex · 1)) =
          -C (row.map (realIndex · 1) (realIndex · 1)) (col.map (realIndex · 0) (realIndex · 0)) ∧
        C (row.map (realIndex · 1) (realIndex · 1)) (col.map (realIndex · 1) (realIndex · 1)) =
          C (row.map (realIndex · 0) (realIndex · 0)) (col.map (realIndex · 0) (realIndex · 0))) :
    0 ≤ C.det := by
  let e : Fin ((K + L) * 2) ≃ Fin (K * 2) ⊕ Fin (L * 2) :=
    finProdFinEquiv.symm.trans ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)))
  let idx : Fin (K + L) → Fin 2 → Fin (K * 2) ⊕ Fin (L * 2) := fun r b =>
    (finSumFinEquiv.symm r).map (realIndex · b) (realIndex · b)
  have he : ∀ i, e i = idx i.divNat i.modNat := fun i => by
    obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
    have hd := finProdFinEquiv.symm_apply_apply (finSumFinEquiv s, b)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hd
    rw [hd.1, hd.2]
    cases s <;> simp [e, idx, realIndex]
  let N : Matrix (Fin (K + L)) (Fin (K + L)) ℂ :=
    Matrix.of fun r c => ⟨C (idx r 0) (idx c 0), C (idx r 1) (idx c 0)⟩
  rw [← Matrix.det_submatrix_equiv_self e]
  have hC : C.submatrix e e = Matrix.of fun i j : Fin ((K + L) * 2) =>
      if (i.modNat : ℕ) = (j.modNat : ℕ) then (N i.divNat j.divNat).re
      else if (i.modNat : ℕ) = 0 then -(N i.divNat j.divNat).im
      else (N i.divNat j.divNat).im := by
    ext i j
    rw [Matrix.submatrix_apply, he i, he j, Matrix.of_apply]
    generalize i.divNat = r
    generalize j.divNat = c
    obtain ⟨h01, h11⟩ := h (finSumFinEquiv.symm r) (finSumFinEquiv.symm c)
    generalize i.modNat = a
    generalize j.modNat = b
    fin_cases a <;> fin_cases b <;> simp [N, idx, h01, h11]
  rw [hC, det_realification]
  exact Complex.normSq_nonneg _

/-- Two complex framings of a complex linear map give one orientation. -/
theorem relSign_eq_one_of_isComplexFraming {J : U → U} {JT : T → T}
    (hD : IsLinearMap ℝ fun u : U0 => D u) (hJ : ∀ u ∈ U0, J u ∈ U0)
    (hcomm : ∀ u ∈ U0, D (J u) = JT (D u)) (hJT : IsLinearMap ℝ JT)
    (hJT0 : ∀ w ∈ T0, JT w ∈ T0) (hJT2 : ∀ w ∈ T0, JT (JT w) = -w) {f g : Border U T}
    (hf : f.IsComplexFraming D J JT U0 T0 Q0) (hg : g.IsComplexFraming D J JT U0 T0 Q0) :
    relSign D U0 T0 Q0 f g = 1 := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hf⟩ := hf
  obtain ⟨k', l', ψ', Q', M', rfl, hQ', hg⟩ := hg
  have hidx := hf.index_eq hD hg
  have hkl : l + k' = l' + k := by
    have : l * 2 + k' * 2 = l' * 2 + k * 2 := hidx
    omega
  set K := k + k' with hK
  set L := l + k' with hL
  set f := Border.ofComplex JT k l ψ Q M with hfdef
  set g := Border.ofComplex JT k' l' ψ' Q' M' with hgdef
  have a1 : K * 2 = f.m + k' * 2 := by show K * 2 = k * 2 + k' * 2; omega
  have a2 : L * 2 = f.n + k' * 2 := by show L * 2 = l * 2 + k' * 2; omega
  have b1 : K * 2 = g.m + k * 2 := by show K * 2 = k' * 2 + k * 2; omega
  have b2 : L * 2 = g.n + k * 2 := by show L * 2 = l' * 2 + k * 2; omega
  have Hf := hf.isUniquelySolvable_pad _ a1 a2
  have Hg := hg.isUniquelySolvable_pad _ b1 b2
  have Cf := isComplexData_pad (U0 := U0) (J := J) (M := M) (ψ := ψ) hJT hQ K L
  have Cg := isComplexData_pad (U0 := U0) (J := J) (M := M') (ψ := ψ') hJT hQ' K L
  rw [← hfdef] at Cf
  rw [← hgdef] at Cg
  rw [relSign_eq hD hf hg a1 a2 b1 b2]
  have hne := Border.IsUniquelySolvable.det_compMatrix_ne_zero hD Hf Hg
  have hrot : ∀ t ∈ T0, ∀ y : Fin (L * 2) → ℝ,
      Border.solve D (U0 : Set U) (g.padψ (K * 2)) (g.padQ (L * 2)) (g.padM (K * 2) (L * 2))
          (JT t, rotate y) =
        (J (Border.solve D (U0 : Set U) (g.padψ (K * 2)) (g.padQ (L * 2))
            (g.padM (K * 2) (L * 2)) (t, y)).1,
          rotate (Border.solve D (U0 : Set U) (g.padψ (K * 2)) (g.padQ (L * 2))
            (g.padM (K * 2) (L * 2)) (t, y)).2) := by
    intro t ht y
    obtain ⟨hu, hx⟩ := Border.solve_spec (Hg.existsUnique t ht y).exists
    generalize Border.solve D (U0 : Set U) (g.padψ (K * 2)) (g.padQ (L * 2))
      (g.padM (K * 2) (L * 2)) (t, y) = x at hu hx ⊢
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    refine Border.solve_eq (Hg.existsUnique _ (hJT0 t ht) _) ⟨hJ _ hu, Prod.ext ?_ ?_⟩
    · simp only [Border.extend] at h1 ⊢
      rw [hcomm _ hu, ← h1, hJT.map_add]
      congr 1
      have e : ∀ p : Fin (K * 2) → ℝ, ∑ j, p j • g.padψ (K * 2) j = ∑ c,
          (p (realIndex c 0) • g.padψ (K * 2) (realIndex c 0) +
            p (realIndex c 1) • JT (g.padψ (K * 2) (realIndex c 0))) := fun p => by
        rw [← (finProdFinEquiv (m := K) (n := 2)).sum_comp, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun c _ => by rw [Fin.sum_univ_two, ← Cg.vector]; rfl
      rw [e, e, show JT (∑ c, _) = _ from map_sum (IsLinearMap.mk' JT hJT) _ _]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [IsLinearMap.mk'_apply, hJT.map_add, hJT.map_smul, rotate_zero_index,
        rotate_one_index, hJT2 _ (Hg.mem _), smul_neg, neg_smul]
      abel
    · simp only [Border.extend] at h2 ⊢
      rw [Cg.form _ hu, Cg.matrix, ← h2]
      refine ext_realIndex fun r b => ?_
      fin_cases b <;> simp [rotate_zero_index, rotate_one_index]
      ring
  have hdiff : ∀ j, f.padψ (K * 2) j - g.padψ (K * 2) j ∈ T0 := fun j =>
    T0.sub_mem (Hf.mem j) (Hg.mem j)
  have hnonneg : 0 ≤ (Border.compMatrix D (U0 : Set U) (f.padψ (K * 2)) (g.padψ (K * 2))
      (f.padQ (L * 2)) (g.padQ (L * 2)) (f.padM (K * 2) (L * 2))
      (g.padM (K * 2) (L * 2))).det := by
    refine det_nonneg_of_pairs fun row col => ?_
    -- the second column of a pair solves the rotated right-hand side of the first one
    set W : Fin (K * 2) ⊕ Fin (L * 2) → T × (Fin (L * 2) → ℝ) :=
      Sum.elim (fun j => (f.padψ (K * 2) j - g.padψ (K * 2) j, (0 : Fin (L * 2) → ℝ)))
        (fun i => ((0 : T), Pi.single i (1 : ℝ))) with hW
    have hWmem : (W (col.map (realIndex · 0) (realIndex · 0))).1 ∈ T0 := by
      cases col <;> simp [hW, hdiff]
    have hWrot : W (col.map (realIndex · 1) (realIndex · 1)) =
        (JT (W (col.map (realIndex · 0) (realIndex · 0))).1,
          rotate (W (col.map (realIndex · 0) (realIndex · 0))).2) := by
      rcases col with c | c
      · refine Prod.ext ?_ (ext_realIndex fun r b => ?_)
        · simp [hW, Cf.vector, Cg.vector, hJT.map_sub]
        · fin_cases b <;> simp [hW, rotate_zero_index, rotate_one_index]
      · refine Prod.ext (by simp [hW, hJT.map_zero]) (ext_realIndex fun r b => ?_)
        fin_cases b <;>
          simp [hW, rotate_zero_index, rotate_one_index, realIndex_inj, Pi.single_apply, eq_comm]
    have hsol := hrot _ hWmem (W (col.map (realIndex · 0) (realIndex · 0))).2
    rw [← hWrot, Prod.mk.eta] at hsol
    obtain ⟨hu, -⟩ := Border.solve_spec
      (Hg.existsUnique _ hWmem (W (col.map (realIndex · 0) (realIndex · 0))).2).exists
    rw [Prod.mk.eta] at hu
    simp only [Border.compMatrix, Matrix.of_apply, ← hW, hsol]
    generalize Border.solve D (U0 : Set U) (g.padψ (K * 2)) (g.padQ (L * 2))
      (g.padM (K * 2) (L * 2)) (W (col.map (realIndex · 0) (realIndex · 0))) = x at hu ⊢
    rw [Cf.form _ hu, Cg.form _ hu, Matrix.sub_mulVec, Cf.matrix, Cg.matrix, Matrix.sub_mulVec]
    rcases row with r | r <;> rcases col with c | c <;>
      simp [rotate_zero_index, rotate_one_index, Matrix.one_apply, realIndex_inj] <;> ring_nf
  rw [sign_pos (lt_of_le_of_ne hnonneg hne.symm)]
  rfl

/-- Changing the framings at the two ends of a path multiplies the transported sign by their
relative signs. -/
theorem transportSign_change_ends {D : ℝ → U → T} {U0 : Set U} {T0 : Set T}
    {f₀ f₀' f₁ f₁' : Border U T} {s : ℤ} (h : TransportSign D U0 T0 Q0 f₀ f₁ s)
    (hf₀ : f₀.IsFraming (D 0) U0 T0 Q0) (hf₀' : f₀'.IsFraming (D 0) U0 T0 Q0)
    (hf₁ : f₁.IsFraming (D 1) U0 T0 Q0) (hf₁' : f₁'.IsFraming (D 1) U0 T0 Q0) :
    TransportSign D U0 T0 Q0 f₀' f₁'
      (relSign (D 0) U0 T0 Q0 f₀' f₀ * s * relSign (D 1) U0 T0 Q0 f₁ f₁') := by
  obtain ⟨hlin, N, r, g, hr0, hr1, hmono, hfr, hcont, hs⟩ := h
  obtain ⟨⟨E, rfl, hE⟩, F, rfl⟩ := hlin 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨E', hE', hlin1⟩, -⟩ := hlin 1 ⟨zero_le_one, le_rfl⟩
  obtain rfl : E' = E := SetLike.coe_injective hE'
  have hg0 : (g 0).IsFraming (D 0) E' F Q0 :=
    hfr 0 0 ⟨by simp [hr0], by simpa [hr0] using (hmono.monotone (Fin.zero_le (Fin.succ 0)))⟩
  have hgN : (g (Fin.last N)).IsFraming (D 1) E' F Q0 := hfr _ 1
    ⟨by simpa [hr1] using hmono.monotone (Fin.le_last (Fin.last N).castSucc),
      le_of_eq (by rw [Fin.succ_last, hr1])⟩
  refine ⟨hlin, N, r, g, hr0, hr1, hmono, hfr, hcont, ?_⟩
  rw [← hs, ← relSign_mul hE hf₀' hf₀ hg0 (hf₀'.index_eq hE hf₀) (hf₀.index_eq hE hg0),
    ← relSign_mul hlin1 hgN hf₁ hf₁' (hgN.index_eq hlin1 hf₁) (hf₁.index_eq hlin1 hf₁')]
  ring

end SignAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- Two gauge transformations which carry an irreducible connection to the same connection
differ by a sign. -/
theorem eq_or_eq_neg_of_gaugeTransform_eq {α : Form M} (hirr : IsIrreducible e α)
    {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (heq : gaugeTransform e g α = gaugeTransform e h α) : g = h ∨ g = -h := by
  have hs := star_mem_gaugeGroup hh
  have hfix : gaugeTransform e (fun x => g x * star (h x)) α = α := by
    rw [gaugeTransform_mul e hg hs, heq, ← gaugeTransform_mul e hh hs]
    funext a x
    simp [gaugeTransform, mul_star_of_mem_gaugeGroup hh, OrientedFrame.deriv,
      Manifold.frameDeriv_fun_const]
  have key : ∀ x, g x = g x * star (h x) * h x := fun x => by
    rw [mul_assoc, star_mul_of_mem_gaugeGroup hh, mul_one]
  rcases hirr _ (mul_mem_gaugeGroup hg hs) hfix with e1 | e1
  · left; funext x; rw [key x, congrFun e1 x]; simp
  · right; funext x; rw [key x, congrFun e1 x]; simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A gauge transformation and its negative conjugate alike. -/
theorem gaugeConj_neg (g : M → ℍ[ℝ]) : gaugeConj (-g) = gaugeConj g := by
  funext u t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [gaugeConj, inv_neg]

/-- Two gauge transformations which carry an irreducible connection to the same connection carry
a border to the same border. -/
theorem transport_gaugeConj_eq {α : Form M} (hirr : IsIrreducible e α) {g h : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (heq : gaugeTransform e g α = gaugeTransform e h α)
    (b : Border (PairPath M) (PairPath M)) :
    b.transport (gaugeConj g) (gaugeConj g⁻¹) = b.transport (gaugeConj h) (gaugeConj h⁻¹) := by
  rcases eq_or_eq_neg_of_gaugeTransform_eq hirr hg hh heq with rfl | rfl
  · rfl
  · rw [inv_neg, gaugeConj_neg, gaugeConj_neg]

/-- A path of connections has one limit to which it converges exponentially at `+∞`, also after
a translation of time. -/
theorem eq_of_isExpSmall_sub {A : ℝ → Form M} {c : ℝ} {β β' : Form M}
    (h : IsExpSmall e (Ici 0) fun t => (0, A t - β))
    (h' : IsExpSmall e (Ici 0) fun t => (0, A (t + c) - β')) : β = β' := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  obtain ⟨C, hC⟩ := h 0 []
  obtain ⟨C', hC'⟩ := h' 0 []
  funext a x
  have hlim : ∀ (d K : ℝ), 0 < d → Tendsto (fun t : ℝ => K * Real.exp (-d * t)) atTop (𝓝 0) :=
    fun d K hd => by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hd))).const_mul K
  have hsum := (hlim δ C hδ).comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  have hsum' := hsum.add (hlim δ' C' hδ')
  rw [zero_add] at hsum'
  have hle : ∀ᶠ t : ℝ in atTop, ‖β a x - β' a x‖ ≤
      C * Real.exp (-δ * (t + c)) + C' * Real.exp (-δ' * t) := by
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-c)] with t ht htc
    have h1 := (hC (t + c) (mem_Ici.2 (by linarith)) x).2 a
    have h2 := (hC' t (mem_Ici.2 ht) x).2 a
    simp [OrientedFrame.iteratedDeriv, abs_of_nonneg (by linarith : 0 ≤ t + c)] at h1
    simp [OrientedFrame.iteratedDeriv, abs_of_nonneg ht] at h2
    calc ‖β a x - β' a x‖ ≤ ‖A (t + c) a x - β a x‖ + ‖A (t + c) a x - β' a x‖ := by
          rw [norm_sub_rev (A (t + c) a x) (β a x)]; exact norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ C * Real.exp (-δ * (t + c)) + C' * Real.exp (-δ' * t) := by
          simp only [neg_mul]
          linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1
    (le_of_tendsto_of_tendsto tendsto_const_nhds hsum' hle))

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The representative of a class is irreducible. -/
theorem isIrreducible_rep (d : OrientationData P π) (b : IrreducibleCriticalClass P π) :
    IsIrreducible e (d.rep b) := by
  obtain ⟨B, hB, -⟩ := (d.representative b).2
  have h := B.2.2
  rw [hB] at h
  exact h

/-- An unparametrised trajectory has one sign, if each parametrised one has a sign and
translations keep it. -/
theorem existsUnique_isOrbitSign (d : OrientationData P π) {a b : IrreducibleCriticalClass P π}
    {O : Set (ℝ → Form M)} (hO : O ∈ trajectoryOrbits d a b)
    (hsign : ∀ p ∈ indexOneTrajectories d a b, ∃ σ, IsTrajectorySign P π (d.framing a)
      ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) p.1 σ)
    (htr : ∀ p ∈ indexOneTrajectories d a b, ∀ (c : ℝ) σ, IsTrajectorySign P π (d.framing a)
      ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) p.1 σ →
      IsTrajectorySign P π (d.framing a)
        ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) (fun t => p.1 (t + c)) σ) :
    ∃! σ, IsOrbitSign d a b O σ := by
  obtain ⟨p, hp, hpO⟩ := mem_trajectoryOrbits_iff.1 hO
  obtain ⟨σ, hσ⟩ := hsign p hp
  refine ⟨σ, ⟨⟨p, hp, hpO⟩, fun q hq hqO => ?_⟩, fun τ hτ => ?_⟩
  · obtain ⟨c, hc⟩ : q.1 ∈ translationOrbit p.1 := by
      rw [hpO, ← hqO]
      exact ⟨0, by simp⟩
    have hend : gaugeTransform e p.2 (d.rep b) = gaugeTransform e q.2 (d.rep b) := by
      refine eq_of_isExpSmall_sub (c := c) hp.2.1.2.2.2.2 ?_
      have h := hq.2.1.2.2.2.2
      rw [hc] at h
      exact h
    rw [hc, ← transport_gaugeConj_eq (isIrreducible_rep d b) hp.1 hq.1 hend]
    exact htr p hp c σ hσ
  · obtain ⟨hu, ⟨bA, c, haux, hglue⟩, -⟩ := hτ.2 p hp hpO
    exact hσ.2.2 bA c haux τ hu hglue

/-- A solution of index zero has at most one sign, if any two admissible pairs of auxiliary
borders, glued late and early to the framings of the ends, give one orientation at each end of
the family. -/
theorem isSolutionSign_subsingleton (H : Homotopy P π P' π') (d : OrientationData P π)
    (d' : OrientationData P' π') {a : IrreducibleCriticalClass P π}
    {b : IrreducibleCriticalClass P' π'} {A : ℝ → Form M} {g₀ : M → ℍ[ℝ]}
    (hA : (A, g₀) ∈ H.indexZeroSolutions d d' a b)
    (haux : ∀ bA c bA' c' : Border (PairPath M) (PairPath M),
      bA.m = 0 → bA.n = 0 → bA'.m = 0 → bA'.n = 0 →
      bA.IsFraming (H.linearizedOperator A) (orientationSections e) (orientationSections e)
        (evalForms M) →
      bA'.IsFraming (H.linearizedOperator A) (orientationSections e) (orientationSections e)
        (evalForms M) →
      c.IsComplexFraming
        (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 1)
        (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections e)
        (orientationSections e) (evalForms M) →
      c'.IsComplexFraming
        (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 1)
        (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections e)
        (orientationSections e) (evalForms M) →
      ∀ᶠ T in atTop,
        relSign
          ((fun r => pathOperator
            (fun t => H.operatorAt (switchTime T r t) (A (switchTime T r t)))
            fun t => Real.smoothTransition (-switchTime (-T) r t)) 0)
          (orientationSections e) (orientationSections e) (evalForms M)
          ((bA'.transport (shift T)
              (shift (-T))).append
            ((d.framing a).transport (shift (-T))
              (shift T)))
          ((bA.transport (shift T)
              (shift (-T))).append
            ((d.framing a).transport (shift (-T))
              (shift T))) = 1 ∧
        relSign
          ((fun r => pathOperator
            (fun t => H.operatorAt (switchTime T r t) (A (switchTime T r t)))
            fun t => Real.smoothTransition (-switchTime (-T) r t)) 1)
          (orientationSections e) (orientationSections e) (evalForms M)
          ((c.transport (shift (-T))
              (shift T)).append
            (((d'.framing b).transport (gaugeConj g₀) (gaugeConj g₀⁻¹)).transport
              (shift T) (shift (-T))))
          ((c'.transport (shift (-T))
              (shift T)).append
            (((d'.framing b).transport (gaugeConj g₀) (gaugeConj g₀⁻¹)).transport
              (shift T) (shift (-T)))) = 1)
    {σ τ : ℤ} (hσ : H.IsSolutionSign d d' a b A σ) (hτ : H.IsSolutionSign d d' a b A τ) :
    σ = τ := by
  have hirr := isIrreducible_rep d' b
  have same : ∀ g, (A, g) ∈ H.indexZeroSolutions d d' a b →
      (d'.framing b).transport (gaugeConj g) (gaugeConj g⁻¹) =
        (d'.framing b).transport (gaugeConj g₀) (gaugeConj g₀⁻¹) := fun g hg => by
    refine transport_gaugeConj_eq hirr hg.1 hA.1 (eq_of_isExpSmall_sub (c := 0) hg.2.1.2.2.2.2 ?_) _
    simpa using hA.2.1.2.2.2.2
  obtain ⟨g, hg, bA, c, hm, hn, hbA, hc, T₀, hT⟩ := hσ
  obtain ⟨g', hg', bA', c', hm', hn', hbA', hc', T₁, hT'⟩ := hτ
  obtain ⟨S, hS⟩ := eventually_atTop.1 (haux bA c bA' c' hm hn hm' hn' hbA hbA' hc hc')
  obtain ⟨h0, h1⟩ := hS _ ((le_max_left S T₀).trans (le_max_left _ T₁))
  have key := hT _ ((le_max_right S T₀).trans (le_max_left _ T₁))
  have key' := hT' _ (le_max_right (max S T₀) T₁)
  rw [same g hg] at key
  rw [same g' hg'] at key'
  have hne0 := isFraming_of_relSign_ne_zero (h0.trans_ne one_ne_zero)
  have hne1 := isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)
  have hch := transportSign_change_ends key hne0.2.1 hne0.1 hne1.1 hne1.2.1
  rw [h0, h1, one_mul, mul_one] at hch
  exact hch.eq_sign key'

end FarTopology.InstantonClosed

end
