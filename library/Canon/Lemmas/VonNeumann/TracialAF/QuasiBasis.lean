import Canon.Lemmas.VonNeumann.TracialGNS
import Canon.Subfactor.PimsnerPopa

/-!
# Quasi-bases pass from a dense subalgebra to its von Neumann algebra

In a tracial datum `D`, let `N` and `M` be the von Neumann algebras of two `*`-subalgebras `B_N`
and `B_M` of the algebra, and let `E` be the trace-preserving conditional expectation onto `N`.
A finite family `b` of `M` that expands the operators of `B_M`, in the sense
`∑ j, b j * E (star (b j) * x) = x`, expands every operator of `M`: it is a quasi-basis of `M`
for `E` (`TracialData.isQuasiBasis_subAlg`). The same holds for an expansion
`∑ j, b j * E (star (c j) * x) = x` with two families
(`TracialData.sum_mul_traceExpectation_eq_of_forall_rep`). The expansion map is continuous for
the norm at the cyclic vector, because `E` does not increase that norm, and the operators of
`B_M` are dense in `M` for it.
-/

open scoped InnerProductSpace

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- **An expansion of the dense subalgebra holds on its von Neumann algebra.** Let `b` and `c` be
finite families of operators of the von Neumann algebra of the datum with
`∑ j, b j * E (star (c j) * x) = x` for the operators `x` of `B_M`, where `E` is the
trace-preserving conditional expectation onto the von Neumann algebra of `B_N`. Then the same
holds for every `x` in the von Neumann algebra of `B_M`. -/
theorem sum_mul_traceExpectation_eq_of_forall_rep (B_N : StarSubalgebra ℂ D.alg)
    {B_M : StarSubalgebra ℂ D.alg} {ι : Type*} [Fintype ι] {b c : ι → D.Space →L[ℂ] D.Space}
    (hb : ∀ j, b j ∈ D.vnAlg) (hc : ∀ j, c j ∈ D.vnAlg)
    (h : ∀ a ∈ B_M, ∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * D.rep a) = D.rep a)
    {x : D.Space →L[ℂ] D.Space} (hx : x ∈ D.subAlg B_M) :
    ∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * x) = x := by
  have hMV : D.subAlg B_M ≤ D.vnAlg := subAlg_le_vnAlg B_M
  have hNV : D.subAlg B_N ≤ D.vnAlg := subAlg_le_vnAlg B_N
  have hE := D.isTrace_vnAlg.isExpectation_traceExpectation hNV
  have hmem : ∀ y ∈ D.vnAlg, ∀ j, star (c j) * y ∈ D.vnAlg :=
    fun y hy j => mul_mem (star_mem (hc j)) hy
  -- the expansion map is bounded for the norm at the cyclic vector
  have hbound : ∀ y ∈ D.vnAlg,
      ‖(∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
        (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * y)) D.Ω‖
        ≤ (∑ j, ‖b j‖ * ‖star (c j)‖) * ‖y D.Ω‖ := by
    intro y hy
    rw [sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    calc ‖(b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
          (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * y)) D.Ω‖
        ≤ ‖b j‖ * ‖VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
            (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * y) D.Ω‖ := (b j).le_opNorm _
      _ ≤ ‖b j‖ * ‖(star (c j) * y) D.Ω‖ :=
          mul_le_mul_of_nonneg_left (norm_traceExpectation_apply_Ω_le B_N (hmem y hy j))
            (norm_nonneg _)
      _ ≤ ‖b j‖ * (‖star (c j)‖ * ‖y D.Ω‖) :=
          mul_le_mul_of_nonneg_left ((star (c j)).le_opNorm _) (norm_nonneg _)
      _ = ‖b j‖ * ‖star (c j)‖ * ‖y D.Ω‖ := by ring
  -- and additive
  have hsub : ∀ y ∈ D.vnAlg, ∀ y' ∈ D.vnAlg,
      ∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
        (star (c j) * (y - y'))
      = ∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)
          (star (c j) * y)
        - ∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
          (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * y') := by
    intro y hy y' hy'
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_sub, hE.map_sub (hmem y hy j) (hmem y' hy' j), mul_sub]
  have hxV : x ∈ D.vnAlg := hMV hx
  have hGx : ∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * x) ∈ D.vnAlg :=
    sum_mem (fun j _ => mul_mem (hb j) (hNV (hE.map_mem (hmem x hxV j))))
  refine D.eq_of_apply_Ω_eq hGx hxV ?_
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_lt_add (fun δ hδ => ?_)
  rw [zero_add]
  have hC : 0 < (∑ j, ‖b j‖ * ‖star (c j)‖) + 1 := by positivity
  obtain ⟨a, ha, hlt⟩ := exists_mem_norm_apply_Ω_sub_lt hx (div_pos hδ hC)
  have hsubV : x - D.rep a ∈ D.vnAlg := sub_mem hxV (D.rep_mem_vnAlg a)
  have hxa : (x - D.rep a) D.Ω = x D.Ω - D.vec a := by
    rw [sub_apply, rep_Ω]
  have hsplit : (∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
        (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * x)) D.Ω - x D.Ω
      = (∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
        (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * (x - D.rep a))) D.Ω - (x - D.rep a) D.Ω := by
    rw [hsub x hxV (D.rep a) (D.rep_mem_vnAlg a), h a ha, sub_apply,
      sub_apply]
    abel
  rw [hsplit]
  calc ‖(∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
        (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (c j) * (x - D.rep a))) D.Ω - (x - D.rep a) D.Ω‖
      ≤ (∑ j, ‖b j‖ * ‖star (c j)‖) * ‖(x - D.rep a) D.Ω‖ + ‖(x - D.rep a) D.Ω‖ :=
        (norm_sub_le _ _).trans (add_le_add (hbound _ hsubV) le_rfl)
    _ = ((∑ j, ‖b j‖ * ‖star (c j)‖) + 1) * ‖x D.Ω - D.vec a‖ := by
        rw [hxa]
        ring
    _ < ((∑ j, ‖b j‖ * ‖star (c j)‖) + 1) * (δ / ((∑ j, ‖b j‖ * ‖star (c j)‖) + 1)) :=
        mul_lt_mul_of_pos_left hlt hC
    _ = δ := by field_simp

/-- **A quasi-basis on the dense subalgebra is a quasi-basis of the von Neumann algebra.** Let
`b` be a finite family in the von Neumann algebra of `B_M` with
`∑ j, b j * E (star (b j) * x) = x` for the operators `x` of `B_M`, where `E` is the
trace-preserving conditional expectation onto the von Neumann algebra of `B_N`. Then the same
holds for every `x` in the von Neumann algebra of `B_M`. -/
theorem isQuasiBasis_subAlg (B_N : StarSubalgebra ℂ D.alg) {B_M : StarSubalgebra ℂ D.alg}
    {ι : Type*} [Fintype ι] {b : ι → D.Space →L[ℂ] D.Space} (hb : ∀ j, b j ∈ D.subAlg B_M)
    (h : ∀ a ∈ B_M, ∑ j, b j * VonNeumannAlgebra.traceExpectation (D.subAlg B_N)
      (fun x => ⟪D.Ω, x D.Ω⟫_ℂ) (star (b j) * D.rep a) = D.rep a) :
    Subfactor.IsQuasiBasis (D.subAlg B_M)
      (VonNeumannAlgebra.traceExpectation (D.subAlg B_N) (fun x => ⟪D.Ω, x D.Ω⟫_ℂ)) b :=
  ⟨hb, fun _ hx => sum_mul_traceExpectation_eq_of_forall_rep B_N
    (fun j => subAlg_le_vnAlg B_M (hb j)) (fun j => subAlg_le_vnAlg B_M (hb j)) h hx⟩

end TracialData
