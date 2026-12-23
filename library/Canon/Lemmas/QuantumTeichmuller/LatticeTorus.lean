/-
A representation of the torus with one puncture given by a lattice.
-/
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.QuantumTeichmuller.Shadow.CompatibleStep
import Canon.QuantumTeichmuller.CoreRepresentation
import Canon.QuantumTeichmuller.CuspElements
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The torus with one puncture and a lattice

The edges of a triangulation of a flat torus with one vertex are three vectors of sum zero that
span a lattice, and the cross-ratio at an edge is minus the square of the quotient of the other
two.  A diagonal exchange replaces one of the vectors by the difference of the other two.  These
cross-ratios are the values of a representation at `q = 1` on a line.  Their product is `-1`: the
element of the surface acts by `-1`, and that of the puncture, its square, by `1`.

## Main results

* `FareySet.Modular.IsLatticeParameters.exists_flip`: the cross-ratios after an exchange.
* `FareySet.Modular.exists_latticeRep`: the representation.
-/

open CentralFractionEval Skein.QuantumTorus
open scoped ComplexConjugate

noncomputable section

namespace FareySet

namespace Modular

open IdealTriangulation

/-- The numbers `x` at the edges of a triangulation of the torus with one puncture come from a
lattice: the edges are vectors of sum zero, no two of them on a line, and the number at an edge
is minus the square of the quotient of the other two.  The vectors may turn either way, so that
complex conjugate numbers come from a lattice, too. -/
def IsLatticeParameters (T : ModelTriangulation torusGroup Cusp (Fin 3)) (x : Fin 3 → ℂ) : Prop :=
  ∃ (α : Equiv.Perm (Fin 3)) (d : Fin 3 → ℂ), d 0 + d 1 + d 2 = 0 ∧
    ∀ i, (conj (d i) * d (i + 1)).im ≠ 0 ∧ T.cornerCount (α (i + 1)) (α i) = 2 ∧
      T.cornerCount (α i) (α (i + 1)) = 0 ∧ x (α i) = -(d (i + 1) / d (i + 2)) ^ 2

variable {T T' : ModelTriangulation torusGroup Cusp (Fin 3)} {x : Fin 3 → ℂ}

/-- The Farey triangulation and the lattice spanned by `1` and `i`. -/
theorem isLatticeParameters_puncturedTorus :
    IsLatticeParameters puncturedTorus ![-Complex.I / 2, -2 * Complex.I, 1] := by
  refine ⟨1, ![1, Complex.I, -1 - Complex.I], by simp, fun i => ?_⟩
  simp only [cornerCount_puncturedTorus, Equiv.Perm.one_apply]
  have h : (-1 - Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  fin_cases i
  · refine ⟨by simp, by simp, by simp, ?_⟩
    change -Complex.I / 2 = -(Complex.I / (-1 - Complex.I)) ^ 2
    field_simp
    linear_combination -Complex.I_sq
  · refine ⟨by simp, by simp, by simp, ?_⟩
    change -2 * Complex.I = -((-1 - Complex.I) / 1) ^ 2
    linear_combination Complex.I_sq
  · refine ⟨by simp, by simp, by simp, ?_⟩
    change 1 = -(1 / Complex.I) ^ 2
    simp

/-- The numbers follow a re-indexing. -/
theorem IsLatticeParameters.reindex (h : IsLatticeParameters T x) (β : Equiv.Perm (Fin 3)) :
    IsLatticeParameters (T.reindex β) (x ∘ β) := by
  obtain ⟨α, d, hd, h⟩ := h
  refine ⟨α.trans β.symm, d, hd, fun i => ?_⟩
  simpa [cornerCount_reindex] using h i

/-- The edges may be numbered from any of them. -/
theorem IsLatticeParameters.exists_zero (h : IsLatticeParameters T x) (j : Fin 3) :
    ∃ (α : Equiv.Perm (Fin 3)) (d : Fin 3 → ℂ), α 0 = j ∧ d 0 + d 1 + d 2 = 0 ∧
      ∀ i, (conj (d i) * d (i + 1)).im ≠ 0 ∧ T.cornerCount (α (i + 1)) (α i) = 2 ∧
        T.cornerCount (α i) (α (i + 1)) = 0 ∧ x (α i) = -(d (i + 1) / d (i + 2)) ^ 2 := by
  obtain ⟨α, d, hd, h⟩ := h
  obtain ⟨k, rfl⟩ := α.surjective j
  refine ⟨(Equiv.addRight k).trans α, fun i => d (i + k), by simp, ?_, fun i => ?_⟩
  · fin_cases k
    · exact hd
    · rw [← hd]
      change d 1 + d 2 + d 0 = _
      ring
    · rw [← hd]
      change d 2 + d 0 + d 1 = _
      ring
  · simpa [add_right_comm] using h (i + k)

/-- **A diagonal exchange.** After an exchange in the edge `j` the numbers given by the coordinate
change at `q = 1` come again from a lattice. -/
theorem IsLatticeParameters.exists_flip (h : IsLatticeParameters T x) {j : Fin 3}
    (hf : T.IsFlip T' j) : ∃ y, IsLatticeParameters T' y ∧ 1 + x j ≠ 0 ∧ y j = (x j)⁻¹ ∧
      ∀ h, h ≠ j →
        y h * (1 + (x j)⁻¹) ^ T.cornerCount j h = x h * (1 + x j) ^ T.cornerCount h j := by
  have := T.isFareyAction
  obtain ⟨α, d, rfl, hd, h⟩ := h.exists_zero j
  obtain ⟨h0, a10, a01, x0⟩ := h 0
  obtain ⟨h1, a21, a12, x1⟩ := h 1
  obtain ⟨h2, a02, a20, x2⟩ := h 2
  simp only [zero_add, Fin.reduceAdd] at h0 a10 a01 x0 h1 a21 a12 x1 h2 a02 a20 x2
  have hd0 : d 0 = -(d 1 + d 2) := by linear_combination hd
  rw [hd0] at x1 x2
  generalize d 1 = p, d 2 = q at h1 x0 x1 x2
  have hp : p ≠ 0 := by rintro rfl; simp at h1
  have hq : q ≠ 0 := by rintro rfl; simp at h1
  have hs : p + q ≠ 0 := fun h => h1 (by rw [eq_neg_of_add_eq_zero_right h]; simp [mul_comm])
  have hm : p - q ≠ 0 := fun h => h1 (by rw [sub_eq_zero.1 h]; simp [mul_comm])
  have hne : ∀ {i k : Fin 3}, i ≠ k → α i ≠ α k := fun h => α.injective.ne h
  have hadj := hf.adjacency_of_ne (hne (i := 1) (k := 0) (by decide))
    (hne (i := 2) (k := 0) (by decide))
  have hle := T'.cornerCount_le_two (α 1) (α 2)
  simp only [adjacency, a10, a01, a21, a12, a02, a20] at hadj
  have b12 : T'.cornerCount (α 1) (α 2) = 2 := by omega
  have b21 : T'.cornerCount (α 2) (α 1) = 0 := by omega
  refine ⟨fun h => ![-(q / p) ^ 2, -((p - q) / q) ^ 2, -(p / (p - q)) ^ 2] (α.symm h),
    ⟨(Equiv.swap 1 2).trans α, ![p - q, q, -p], by simp, fun i => ?_⟩, ?_, ?_, fun h hh => ?_⟩
  · have e1 : (conj (p - q) * q).im = (conj p * q).im := by simp; ring
    have e2 : (conj q * -p).im = (conj p * q).im := by simp; ring
    have e3 : (conj (-p) * (p - q)).im = (conj p * q).im := by simp; ring
    fin_cases i
    · refine ⟨e1.trans_ne h1, (hf.cornerCount_right _).trans a02, (hf.cornerCount_left _).trans a20,
        ?_⟩
      change ![-(q / p) ^ 2, -((p - q) / q) ^ 2, -(p / (p - q)) ^ 2] (α.symm (α 0)) = -(q / -p) ^ 2
      simp [div_neg]
    · refine ⟨e2.trans_ne h1, b12, b21, ?_⟩
      change ![-(q / p) ^ 2, -((p - q) / q) ^ 2, -(p / (p - q)) ^ 2] (α.symm (α 2)) =
        -(-p / (p - q)) ^ 2
      simp [neg_div]
    · refine ⟨e3.trans_ne h1, (hf.cornerCount_left _).trans a10, (hf.cornerCount_right _).trans a01,
        ?_⟩
      change ![-(q / p) ^ 2, -((p - q) / q) ^ 2, -(p / (p - q)) ^ 2] (α.symm (α 1)) =
        -((p - q) / q) ^ 2
      simp
  · have h : 1 + x (α 0) = -((p + q) * (p - q)) / q ^ 2 := by
      rw [x0]
      field_simp
      ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hs hm)) (pow_ne_zero 2 hq)
  · simp [x0, inv_neg, ← inv_pow]
  · obtain ⟨k, rfl⟩ := α.surjective h
    fin_cases k
    · exact absurd rfl hh
    · change ![-(q / p) ^ 2, -((p - q) / q) ^ 2, -(p / (p - q)) ^ 2] (α.symm (α 1)) *
        _ ^ T.cornerCount (α 0) (α 1) = x (α 1) * _ ^ T.cornerCount (α 1) (α 0)
      rw [a01, a10, x0, x1, α.symm_apply_apply, pow_zero, mul_one]
      change -((p - q) / q) ^ 2 = _
      field_simp
      ring
    · change ![-(q / p) ^ 2, -((p - q) / q) ^ 2, -(p / (p - q)) ^ 2] (α.symm (α 2)) *
        _ ^ T.cornerCount (α 0) (α 2) = x (α 2) * _ ^ T.cornerCount (α 2) (α 0)
      rw [a02, a20, x0, x2, α.symm_apply_apply, pow_zero, mul_one]
      change -(p / (p - q)) ^ 2 * _ = _
      field_simp
      ring

/-- The numbers are not zero. -/
theorem IsLatticeParameters.ne_zero (h : IsLatticeParameters T x) (j : Fin 3) : x j ≠ 0 := by
  obtain ⟨α, d, -, h⟩ := h
  have hd : ∀ i, d i ≠ 0 := fun i h0 => (h i).1 (by simp [h0])
  obtain ⟨i, rfl⟩ := α.surjective j
  rw [(h i).2.2.2]
  exact neg_ne_zero.2 (pow_ne_zero 2 (div_ne_zero (hd _) (hd _)))

/-- The product of the numbers is `-1`. -/
theorem IsLatticeParameters.prod_eq (h : IsLatticeParameters T x) : x 0 * x 1 * x 2 = -1 := by
  obtain ⟨α, d, -, h⟩ := h
  have hd : ∀ i, d i ≠ 0 := fun i h0 => (h i).1 (by simp [h0])
  have h0 := (h 0).2.2.2
  have h1 := (h 1).2.2.2
  have h2 := (h 2).2.2.2
  simp only [zero_add, Fin.reduceAdd] at h0 h1 h2
  rw [← Fin.prod_univ_three, ← Equiv.prod_comp α, Fin.prod_univ_three, h0, h1, h2]
  field_simp [hd 0, hd 1, hd 2]

/-- **The representation of a lattice.** On the torus with one puncture there is a representation
on a line at `q = 1` in which, along every triangulation, the element of the puncture acts by `1`
and the element of the surface by `-1`. -/
theorem exists_latticeRep :
    ∃ ρ : CoreRepresentation torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) (1 : ℂˣ) ℂ,
      ∀ T, (∀ c, ρ.hom T (T.cuspElement 1 c) = 1) ∧ ρ.hom T (T.surfaceElement 1) = -1 := by
  classical
  have hin : ∀ (T : ModelTriangulation torusGroup Cusp (Fin 3)) i, T.IsInnerEdge i :=
    fun T i _ _ hab => exists_sbtw_of_ne (T.isEdge_of_label_eq_some hab).ne
  obtain ⟨Θ, hΘ⟩ := IdealTriangulation.exists_isCoordinateChange torusGroup
    (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) ℂ (1 : ℂˣ)
  have : Fintype {i : Fin 3 // puncturedTorus.IsInnerEdge i} := Fintype.ofFinite _
  let u : Fin 3 → ℂ := ![-Complex.I / 2, -2 * Complex.I, 1]
  have hu : IsLatticeParameters puncturedTorus u := isLatticeParameters_puncturedTorus
  obtain ⟨ρ₀, hρ₀⟩ := exists_algHom_single (1 : ℂˣ) puncturedTorus.edgeFormInner
    (fun a b => puncturedTorus.edgeFormInner_swap a b)
    (fun i => Units.map (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom
      (Units.mk0 (u i) (hu.ne_zero i)))
    (fun i j => by
      rw [one_zpow, Units.val_one, one_smul]
      exact Algebra.commutes _ _)
  let P : ModelTriangulation torusGroup Cusp (Fin 3) → Prop := fun T =>
    ∃ (x : Fin 3 → ℂ) (σ : T.InnerChekhovFock ℂ (1 : ℂˣ) →ₐ[ℂ] Module.End ℂ ℂ),
      IsLatticeParameters T x ∧
      (∀ (h : Fin 3) (hh : T.IsInnerEdge h), σ (InnerChekhovFock.gen 1 T h hh) ^ 1 = x h • 1) ∧
      (∀ a, TakesValue (K := puncturedTorus.InnerFractionAlgebra ℂ (1 : ℂˣ))
        (toFractionField 1 puncturedTorus.edgeFormInner) ρ₀
        (Θ puncturedTorus T (toFractionField 1 T.edgeFormInner a)) (σ a)) ∧
      ∀ a, TakesValue (K := T.InnerFractionAlgebra ℂ (1 : ℂˣ)) (toFractionField 1 T.edgeFormInner) σ
        (Θ T puncturedTorus (toFractionField 1 puncturedTorus.edgeFormInner a)) (ρ₀ a)
  have h1 : ((1 : ℂˣ) : ℂ) ^ 1 = 1 := by simp
  have hcd : ∀ {T : ModelTriangulation torusGroup Cusp (Fin 3)}
      (σ : T.InnerChekhovFock ℂ (1 : ℂˣ) →ₐ[ℂ] Module.End ℂ ℂ), HasCentralDenominators σ :=
    fun σ => hasCentralDenominators_of_irreducible h1 odd_one σ fun U _ => eq_bot_or_eq_top U
  have hall : ∀ T, P T := by
    intro T
    have := T.isFareyAction
    obtain ⟨α, hpath⟩ := exists_reflTransGen_isFlip puncturedTorus T
    have hgen : ∀ U, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) puncturedTorus U →
        P U := by
      intro U hU
      induction hU with
      | refl =>
        exact ⟨u, ρ₀, hu, fun i hi => (pow_one _).trans
          ((hρ₀ ⟨i, hi⟩).trans (Algebra.algebraMap_eq_smul_one _)),
          hΘ.takesValue_refl ρ₀, hΘ.takesValue_refl ρ₀⟩
      | tail _ hstep ih =>
        obtain ⟨i, hf⟩ := hstep
        obtain ⟨x, σ, hx, hσ, h2, h3⟩ := ih
        obtain ⟨y, hy, hxi, hyi, hyh⟩ := hx.exists_flip hf
        obtain ⟨σ', -, hσ', h4, h5⟩ := hΘ.exists_step_flip (by simp) h1 odd_one hf
          (fun U _ => eq_bot_or_eq_top U) hσ (fun h _ => hx.ne_zero h) (fun h _ => hy.ne_zero h)
          hxi hyi fun h _ => hyh h
        exact ⟨y, σ', hy, hσ', hΘ.takesValue_trans (hcd _) h2 h4,
          hΘ.takesValue_trans (hcd _) h5 h3⟩
    obtain ⟨x, σ, hx, hσ, h2, h3⟩ := hgen _ hpath
    have hT : T = (T.reindex α).reindex α⁻¹ := eq_reindex_inv_of_eq_reindex rfl
    obtain ⟨σ', -, hσ', h4, h5⟩ := hΘ.exists_step_reindex h1 odd_one α⁻¹ hT
      (fun U _ => eq_bot_or_eq_top U) hσ (x' := x ∘ ⇑α⁻¹) fun _ _ => rfl
    exact ⟨_, σ', hT ▸ hx.reindex α⁻¹, hσ', hΘ.takesValue_trans (hcd _) h2 h4,
      hΘ.takesValue_trans (hcd _) h5 h3⟩
  choose x hom hx hhom hρ1 hρ2 using hall
  have hcomp : ∀ T T' a, TakesValue (K := T.InnerFractionAlgebra ℂ (1 : ℂˣ))
      (toFractionField 1 T.edgeFormInner) (hom T)
      (Θ T T' (toFractionField 1 T'.edgeFormInner a)) (hom T' a) :=
    fun T T' => hΘ.takesValue_trans (hcd _) (hρ2 T) (hρ1 T')
  refine ⟨⟨hom, Θ, hΘ, fun T T' i hi => ?_⟩, fun T => ?_⟩
  · obtain ⟨a, c, -, hu, hx, hM⟩ := hcomp T T' (InnerChekhovFock.gen 1 T' i hi)
    have hc : c ≠ 0 := by
      rintro rfl
      exact not_isUnit_zero (map_zero (hom T) ▸ hu)
    have hc' : toFractionField 1 T.edgeFormInner c ≠ 0 := fun e =>
      hc (toFractionField_injective (e.trans (map_zero _).symm))
    refine ⟨a, c, hc, hu, ?_, ?_⟩
    · exact (mul_inv_cancel_right₀ hc' _).symm.trans (congrArg (· * _) hx)
    · rw [← hM, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have hH : hom T (T.surfaceElement 1) = -1 := by
    have he : T.surfaceElement (1 : ℂˣ) = InnerChekhovFock.gen 1 T 0 (hin T 0) *
        InnerChekhovFock.gen 1 T 1 (hin T 1) * InnerChekhovFock.gen 1 T 2 (hin T 2) := by
      simp only [InnerChekhovFock.gen, e_mul_e, one_zpow, Units.val_one, one_smul]
      refine congrArg (e _ _) (funext fun ⟨i, hi⟩ => ?_)
      fin_cases i <;> simp
    have hg : ∀ i, hom T (InnerChekhovFock.gen 1 T i (hin T i)) = x T i • 1 := fun i => by
      rw [← hhom T i (hin T i), pow_one]
    rw [he, map_mul, map_mul, hg, hg, hg, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, one_mul,
      (hx T).prod_eq, neg_one_smul]
  refine ⟨fun c => ?_, hH⟩
  change hom T (T.cuspElement 1 c) = 1
  have hK : ∀ i, T.cuspEndCount c i = 2 := fun i => by
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b =>
      rw [T.cuspEndCount_eq c hs,
        if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup c a)),
        if_pos (MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq torusGroup c b))]
  have he : T.cuspElement (1 : ℂˣ) c = T.surfaceElement 1 * T.surfaceElement 1 := by
    rw [IdealTriangulation.surfaceElement, e_mul_e, one_zpow, Units.val_one, one_smul]
    exact congrArg (e _ _) (funext fun i => by simp [hK i.1])
  rw [he, map_mul, hH, neg_one_mul, neg_neg]

end Modular

end FareySet

end
