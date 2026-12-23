import Canon.Lemmas.VonNeumann.TracialAF.Compactness
import Canon.Subfactor.Extremal
import Canon.Subfactor.Factor

/-!
# Compactness for scalars: relative commutants and factors

In a tracial datum `D` let `Nl n ≤ Rl n` be levels of two towers of `*`-subalgebras of the
algebra, with unions `B_N` and `B_R`. Suppose the levels satisfy the stability estimate for
scalars: an element of `Rl n` commuting with `Nl n` is as close to the scalars, up to a constant,
as it is to the elements of `Rl (n + m₀)` commuting with `Nl (n + m₀)`, distances taken at the
trace vector. Then the abstract compactness theorem `TracialData.exists_rep_eq_of_stability`,
applied to the sets `Nl n`, the spaces `Rl n` and the line of scalars, gives:

* `TracialData.eq_smul_one_of_stability`: an operator of the von Neumann algebra of `B_R` that
  commutes with the von Neumann algebra of `B_N` is a scalar;
* `TracialData.isFactorB_subAlg_of_stability`: with `Rl = Nl`, the von Neumann algebra of `B_N`
  is a factor.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- **Relative commutant of the closures.** Let `Nl n ≤ Rl n` be levels in the algebra of `D`,
the `Rl n` increasing and finite-dimensional, with unions `B_N` and `B_R`, and suppose stability
for scalars: for `ξ` in `Rl n` commuting with `Nl n` and `ζ` in `Rl (n + m₀)` commuting with
`Nl (n + m₀)` there is a scalar `c` with `‖vec ξ - c Ω‖ ≤ C ‖vec ξ - vec ζ‖`. Then an operator of
the von Neumann algebra of `B_R` that commutes with the von Neumann algebra of `B_N` is a scalar
multiple of the identity. -/
theorem eq_smul_one_of_stability (hfaith : ∀ x : D.alg, D.tr (star x * x) = 0 → x = 0)
    {B_N B_R : StarSubalgebra ℂ D.alg} (Nl Rl : ℕ → StarSubalgebra ℂ D.alg) (hRl : Monotone Rl)
    (hRfin : ∀ n, FiniteDimensional ℂ (Rl n)) (hle : ∀ n, Nl n ≤ Rl n)
    (hBN : ∀ b, b ∈ B_N ↔ ∃ n, b ∈ Nl n) (hBR : ∀ b, b ∈ B_R ↔ ∃ n, b ∈ Rl n) {C : ℝ} {m₀ : ℕ}
    (hstab : ∀ n, ∀ ξ ∈ Rl n, (∀ b ∈ Nl n, b * ξ = ξ * b) →
      ∀ ζ ∈ Rl (n + m₀), (∀ b ∈ Nl (n + m₀), b * ζ = ζ * b) →
        ∃ c : ℂ, ‖D.vec ξ - c • D.Ω‖ ≤ C * ‖D.vec ξ - D.vec ζ‖)
    {y : D.Space →L[ℂ] D.Space} (hy : y ∈ D.subAlg B_R) (hcomm : y ∈ (D.subAlg B_N).commutant) :
    ∃ c : ℂ, y = c • (1 : D.Space →L[ℂ] D.Space) := by
  have hΩ : ∀ c : ℂ, D.vec (c • (1 : D.alg)) = c • D.Ω := fun c => D.vec_smul c 1
  have hVfin : ∀ n, FiniteDimensional ℂ (Rl n).toSubalgebra.toSubmodule := hRfin
  have hyV : y D.Ω ∈ closure (D.vec '' ⋃ n, ((Rl n).toSubalgebra.toSubmodule : Set D.alg)) := by
    have h := apply_Ω_mem_closure hy
    have hset : (B_R : Set D.alg) = ⋃ n, ((Rl n).toSubalgebra.toSubmodule : Set D.alg) := by
      ext b
      rw [Set.mem_iUnion]
      exact hBR b
    rwa [hset] at h
  obtain ⟨φ, hφ, hyφ⟩ := exists_rep_eq_of_stability hfaith (fun n => (Nl n : Set D.alg))
    (fun n b hb => star_mem (s := Nl n) hb) (fun n => (Rl n).toSubalgebra.toSubmodule)
    (fun m n hmn => hRl hmn) hVfin
    (fun n b hb v hv => ⟨mul_mem (s := Rl n) (hle n hb) hv, mul_mem (s := Rl n) hv (hle n hb)⟩)
    (ℂ ∙ (1 : D.alg))
    (fun n ξ hξ hξc ζ hζ hζc => by
      obtain ⟨c, hc⟩ := hstab n ξ hξ hξc ζ hζ hζc
      exact ⟨c • 1, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1), by rwa [hΩ]⟩)
    (subAlg_le_vnAlg B_R hy) hyV
    (fun n b hb => VonNeumannAlgebra.mem_commutant_iff.mp hcomm (D.rep b)
      (rep_mem_subAlg ((hBN b).mpr ⟨n, hb⟩)))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ
  exact ⟨c, by rw [hyφ, rep_smul, rep_one]⟩

/-- **A factor from stability.** Let `Nl n` be increasing finite-dimensional levels in the
algebra of `D` with union `B_N`, stable for scalars: for `ξ` central in `Nl n` and `ζ` central in
`Nl (n + m₀)` there is a scalar `c` with `‖vec ξ - c Ω‖ ≤ C ‖vec ξ - vec ζ‖`. Then the von
Neumann algebra of `B_N` is a factor. -/
theorem isFactorB_subAlg_of_stability (hfaith : ∀ x : D.alg, D.tr (star x * x) = 0 → x = 0)
    {B_N : StarSubalgebra ℂ D.alg} (Nl : ℕ → StarSubalgebra ℂ D.alg) (hNl : Monotone Nl)
    (hNfin : ∀ n, FiniteDimensional ℂ (Nl n)) (hBN : ∀ b, b ∈ B_N ↔ ∃ n, b ∈ Nl n)
    {C : ℝ} {m₀ : ℕ}
    (hstab : ∀ n, ∀ ξ ∈ Nl n, (∀ b ∈ Nl n, b * ξ = ξ * b) →
      ∀ ζ ∈ Nl (n + m₀), (∀ b ∈ Nl (n + m₀), b * ζ = ζ * b) →
        ∃ c : ℂ, ‖D.vec ξ - c • D.Ω‖ ≤ C * ‖D.vec ξ - D.vec ζ‖) :
    (D.subAlg B_N).IsFactorB := fun _ hz hz' =>
  eq_smul_one_of_stability hfaith Nl Nl hNl hNfin (fun _ => le_rfl) hBN hBN hstab hz hz'

end TracialData
