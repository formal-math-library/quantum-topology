/-
Representations with parabolic peripheral values are framed.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.LaurentTrace

/-!
# Framings of representations with trace minus two at the cusps

Signs form a cocycle when the sign of a product is the product of the signs.  When they are minus
one at the generators of the stabilisers of the cusps, a representation of trace minus two at
these generators has at every cusp an eigenvector of eigenvalue minus one, and these vectors can
be chosen compatibly with the deck transformations.  Along an edge they are independent as soon as
the trace of the product of the two generators is not two.

## Main statements

* `Skein.RogerYang.exists_isFramed_of_trace`: the framing.
* `Skein.RogerYang.trace_mul_sub_two_mul_det_sq`: the trace of the product of two generators.
-/

open FareySet FareySet.IdealTriangulation Filter Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein.RogerYang

/-- A matrix of trace minus two has an eigenvector of eigenvalue minus one. -/
theorem exists_mulVec_eq_neg {M : SL(2, ℂ)} (h : M.1.trace = -2) :
    ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ M.1 *ᵥ u = -u := by
  have hdet : M.1.det = 1 := M.2
  obtain ⟨u, hu, hu'⟩ := exists_mulVec_eq_zero_iff.2 (show (M.1 + 1).det = 0 by
    rw [trace_fin_two] at h
    rw [det_fin_two] at hdet ⊢
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one,
      not_false_eq_true, one_ne_zero, Matrix.one_apply_ne, add_zero]
    linear_combination hdet + h)
  rw [add_mulVec, one_mulVec, add_eq_zero_iff_eq_neg] at hu'
  exact ⟨u, hu, hu'⟩

/-- A matrix with eigenvalue minus one has trace minus two. -/
theorem trace_eq_neg_two {M : SL(2, ℂ)} {u : Fin 2 → ℂ} (hu : u ≠ 0) (h : M.1 *ᵥ u = -u) :
    M.1.trace = -2 := by
  have hdet : M.1.det = 1 := M.2
  have := exists_mulVec_eq_zero_iff.1 ⟨u, hu, show (M.1 + 1) *ᵥ u = 0 by
    rw [add_mulVec, one_mulVec, h, neg_add_cancel]⟩
  rw [det_fin_two] at hdet this
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one,
    not_false_eq_true, one_ne_zero, Matrix.one_apply_ne, add_zero] at this
  rw [trace_fin_two]
  linear_combination this - hdet

/-- Two matrices with a common eigenvector of eigenvalue minus one have a product of trace two. -/
theorem trace_mul_eq_two {M N : SL(2, ℂ)} {u w : Fin 2 → ℂ} (hu : u ≠ 0) (hw : w ≠ 0)
    (hM : M.1 *ᵥ u = -u) (hN : N.1 *ᵥ w = -w) (h : cuspDet u w = 0) : (M.1 * N.1).trace = 2 := by
  simp only [cuspDet] at h
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, z • u = w := by
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> assumption)
      have : w 0 = 0 := by simpa [h0, h1] using h
      refine ⟨w 1 / u 1, funext fun i => ?_⟩
      fin_cases i <;> simp [h0, h1, this]
    · refine ⟨w 0 / u 0, funext fun i => ?_⟩
      fin_cases i
      · simp [h0]
      · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
        field_simp
        linear_combination -h
  rw [mulVec_smul] at hN
  have hz : z ≠ 0 := fun hz => hw (by rw [hz, zero_smul])
  have hN' : N.1 *ᵥ u = -u := by rwa [← smul_neg, smul_right_inj hz] at hN
  have := exists_mulVec_eq_zero_iff.1 ⟨u, hu, show (M.1 * N.1 - 1) *ᵥ u = 0 by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hN', mulVec_neg, hM, neg_neg, sub_self]⟩
  have hdet : (M.1 * N.1).det = 1 := by rw [det_mul, M.2, N.2, one_mul]
  rw [det_fin_two] at hdet this
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one,
    not_false_eq_true, one_ne_zero, Matrix.one_apply_ne, sub_zero] at this
  rw [trace_fin_two]
  linear_combination hdet - this

/-- **The trace of a product of two parabolics.** -/
theorem trace_mul_sub_two_mul_det_sq {M N : SL(2, ℂ)} {u w : Fin 2 → ℂ}
    (hM : M.1 *ᵥ u = -u) (hN : N.1 *ᵥ w = -w) :
    ((M.1 * N.1).trace - 2) * cuspDet u w ^ 2 = cuspDet u (N.1 *ᵥ u) * cuspDet (M.1 *ᵥ w) w := by
  have h := trace_mul_det_pair (M.1 * N.1) u w
  have hMd : cuspDet u (M.1 *ᵥ w) = -cuspDet u w := by
    have e := det_mulVec_pair M u w
    rw [hM] at e
    simp only [cuspDet, Pi.neg_apply] at e ⊢
    linear_combination -e
  have hNd : cuspDet (N.1 *ᵥ u) w = -cuspDet u w := by
    have e := det_mulVec_pair N u w
    rw [hN] at e
    simp only [cuspDet, Pi.neg_apply] at e ⊢
    linear_combination -e
  have hcr : cuspDet u w • (N.1 *ᵥ u) = cuspDet (N.1 *ᵥ u) w • u + cuspDet u (N.1 *ᵥ u) • w :=
    funext fun i => by
    simp only [cuspDet, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
  have e := congrArg (M.1 *ᵥ ·) hcr
  simp only [hNd, mulVec_add, mulVec_smul, hM, mulVec_mulVec] at e
  rw [← mulVec_mulVec w, hN, mulVec_neg] at h
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [cuspDet, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at h hMd e0 e1 ⊢
  linear_combination (u 0 * w 1 - u 1 * w 0) * h - (u 0 * w 1 - u 1 * w 0) * hMd +
    w 1 * e0 - w 0 * e1

variable {S E G C K : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  [Fintype K] {T : IdealTriangulation G p cusp K} {ε : G → C → ℂ} {r : G →* SL(2, ℂ)}

omit [TopologicalSpace S] [TopologicalSpace E] [CircularOrder C] [MulAction G E]
  [SimplyConnectedSpace E] [Fintype K] in
/-- A power of an element that scales a vector by its sign scales it by the sign of the power. -/
theorem mulVec_zpow_eq (hε : ∀ a c, ε a c * ε a c = 1)
    (hcoc : ∀ a b c, ε (a * b) c = ε a (b • c) * ε b c) {a : G} {c : C} (hac : a • c = c)
    {u : Fin 2 → ℂ} (hu : (r a).1 *ᵥ u = ε a c • u) (n : ℤ) :
    (r (a ^ n)).1 *ᵥ u = ε (a ^ n) c • u := by
  have h1 : ε 1 c = 1 := by
    have := hcoc 1 1 c
    rw [mul_one, one_smul] at this
    exact this.trans (hε 1 c)
  have hmul : ∀ {b : G}, (r b).1 *ᵥ u = ε b c • u → (r (b * a)).1 *ᵥ u = ε (b * a) c • u := by
    intro b hb
    rw [map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hu, mulVec_smul, hb, smul_smul,
      hcoc, hac, mul_comm]
  induction n using Int.induction_on with
  | zero => simp [h1]
  | succ n ih => rw [zpow_add_one]; exact hmul ih
  | pred n ih =>
    rw [zpow_sub_one]
    set b := a ^ (-(n : ℤ))
    have hai : a⁻¹ • c = c := inv_smul_eq_iff.2 hac.symm
    have hia : ε a c * ε a⁻¹ c = 1 := by
      have := hcoc a a⁻¹ c
      rw [mul_inv_cancel, h1, hai] at this
      exact this.symm
    have hinv : (r a⁻¹).1 *ᵥ u = ε a⁻¹ c • u := by
      have hone : (r a⁻¹).1 * (r a).1 = 1 := by
        rw [← SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
          SpecialLinearGroup.coe_one]
      have := congrArg ((r a⁻¹).1 *ᵥ ·) hu
      simp only [mulVec_mulVec, hone, one_mulVec, mulVec_smul] at this
      calc (r a⁻¹).1 *ᵥ u = (ε a⁻¹ c * ε a c) • ((r a⁻¹).1 *ᵥ u) := by
            rw [mul_comm, hia, one_smul]
        _ = ε a⁻¹ c • u := by rw [← smul_smul, ← this]
    rw [map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hinv, mulVec_smul, ih, smul_smul,
      hcoc, hai, mul_comm]

omit [Fintype K] in
/-- **A representation of trace minus two at the cusps is framed** when along every edge the
trace of the product of the two generators is not two. -/
theorem exists_isFramed_of_trace (hε : ∀ a c, ε a c * ε a c = 1)
    (hcoc : ∀ a b c, ε (a * b) c = ε a (b • c) * ε b c) {t : C → G}
    (ht : ∀ c, MulAction.stabilizer G c = Subgroup.zpowers (t c)) (hpar : ∀ c, ε (t c) c = -1)
    (htr : ∀ c, (r (t c)).1.trace = -2)
    (hne : ∀ e, ((r (t (edgeLift T e).1)).1 * (r (t (edgeLift T e).2)).1).trace ≠ 2) :
    ∃ v, IsFramed T ε r v := by
  let base : C → C := fun c => (Quotient.mk (MulAction.orbitRel G C) c).out
  have hbase : ∀ c, ∃ g : G, g • base c = c := fun c => by
    have h : (MulAction.orbitRel G C).r (base c) c := Quotient.exact (Quotient.out_eq _)
    obtain ⟨g, hg⟩ := h
    exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩
  choose g hg using hbase
  choose u hu0 hu using fun c => exists_mulVec_eq_neg (htr c)
  have hsmul : ∀ a c, base (a • c) = base c := fun a c => by
    simp only [base]
    exact congrArg Quotient.out (Quotient.sound ⟨a, rfl⟩)
  have hinv : ∀ b (w : Fin 2 → ℂ), (r b⁻¹).1 *ᵥ ((r b).1 *ᵥ w) = w := fun b w => by
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
      SpecialLinearGroup.coe_one, one_mulVec]
  let v : C → Fin 2 → ℂ := fun c => ε (g c) (base c) • ((r (g c)).1 *ᵥ u (base c))
  have hv0 : ∀ c, v c ≠ 0 := fun c h => by
    rcases smul_eq_zero.1 h with h | h
    · simpa [h] using hε (g c) (base c)
    · exact hu0 (base c) (by rw [← hinv (g c) (u (base c)), h, mulVec_zero])
  have hv : ∀ a c, (r a).1 *ᵥ v c = ε a c • v (a • c) := fun a c => by
    set h := (g (a • c))⁻¹ * a * g c with hh
    have hmem : h • base c = base c := by
      rw [hh, mul_smul, mul_smul, hg, inv_smul_eq_iff]
      conv_rhs => rw [← hsmul a c, hg (a • c)]
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
      (ht (base c) ▸ MulAction.mem_stabilizer_iff.2 hmem)
    have key := mulVec_zpow_eq (r := r) hε hcoc
      (MulAction.mem_stabilizer_iff.1 (ht (base c) ▸ Subgroup.mem_zpowers (t (base c))))
      (u := u (base c)) (by rw [hu, hpar, neg_one_smul]) n
    rw [hn] at key
    have hag : a * g c = g (a • c) * h := by rw [hh, mul_assoc, mul_inv_cancel_left]
    have e := hcoc a (g c) (base c)
    rw [hg, hag, hcoc, hmem] at e
    simp only [v, hsmul, mulVec_smul, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← map_mul]
    rw [hag, map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, key, mulVec_smul, smul_smul,
      smul_smul]
    congr 1
    linear_combination ε (g (a • c)) (base c) * ε (g c) (base c) * e +
      ε a c * ε (g (a • c)) (base c) * hε (g c) (base c) -
        ε (g c) (base c) * ε h (base c) * hε (g (a • c)) (base c)
  refine ⟨v, hv, fun c d hcd => ?_⟩
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 hcd
  obtain ⟨a, ha⟩ := T.exists_smul_eq _ _ i (label_edgeLift T i) hi
  have hq : cuspDet (v (edgeLift T i).1) (v (edgeLift T i).2) ≠ 0 := fun h => by
    refine hne i (trace_mul_eq_two (hv0 _) (hv0 _) ?_ ?_ h) <;>
    · rw [hv, hpar, neg_one_smul,
        MulAction.mem_stabilizer_iff.1 ((ht _).symm ▸ Subgroup.mem_zpowers (t _))]
  have hmove : ∀ x y, cuspDet (v (a • x)) (v (a • y)) = ε a x * ε a y * cuspDet (v x) (v y) :=
    fun x y =>
    det_smul_of_mulVec_eq hε hv a x y
  have hne0 : ε a (edgeLift T i).1 * ε a (edgeLift T i).2 ≠ 0 := fun h => by
    rcases mul_eq_zero.1 h with h | h
    · simpa [h] using hε a (edgeLift T i).1
    · simpa [h] using hε a (edgeLift T i).2
  rw [Sym2.map_mk, Sym2.eq_iff] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hmove]
    exact mul_ne_zero hne0 hq
  · intro h
    refine mul_ne_zero hne0 hq ((hmove _ _).symm.trans ?_)
    simp only [cuspDet] at h ⊢
    linear_combination -h

omit [Fintype K] [CircularOrder C] in
/-- At vectors of which any two are independent the trace of the product of the generators of
two different cusps is not two. -/
theorem trace_mul_ne_two (hε : ∀ a c, ε a c * ε a c = 1) {v : C → Fin 2 → ℂ}
    (hv : ∀ a c, (r a).1 *ᵥ v c = ε a c • v (a • c))
    (hD : ∀ c d, c ≠ d → cuspDet (v c) (v d) ≠ 0) {a b : C} {s t : G} (hs : s • a = a)
    (ht : t • b = b) (hεs : ε s a = -1) (hεt : ε t b = -1) (hsb : s • b ≠ b) (hta : t • a ≠ a) :
    ((r s).1 * (r t).1).trace ≠ 2 := by
  intro h
  have e := trace_mul_sub_two_mul_det_sq (M := r s) (N := r t) (u := v a) (w := v b)
    (by rw [hv, hs, hεs, neg_one_smul]) (by rw [hv, ht, hεt, neg_one_smul])
  have h0 : ∀ x c, ε x c ≠ 0 := fun x c h => by simpa [h] using hε x c
  rw [h, sub_self, zero_mul, hv, hv] at e
  refine mul_ne_zero (mul_ne_zero (h0 t a) (hD _ _ hta.symm))
    (mul_ne_zero (h0 s b) (hD _ _ hsb)) ?_
  simp only [cuspDet, Pi.smul_apply,
    smul_eq_mul] at e ⊢
  linear_combination -e

end Skein.RogerYang
