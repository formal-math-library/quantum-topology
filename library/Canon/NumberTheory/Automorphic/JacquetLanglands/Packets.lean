import Canon.NumberTheory.Automorphic.Adelic.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic

open MeasureTheory Matrix.GeneralLinearGroup
open scoped ENNReal RestrictedProduct TensorProduct Pointwise ComplexConjugate InnerProductSpace

noncomputable section

namespace AutomorphicForm

variable {G : Type*} [Group G]

/-- The right regular representation `(ρ(h)φ)(g) = φ(gh)` of `G` on `G → ℂ`. On `A₀⁺(η)` this is
`ρ₀⁺`, and on `A(η)` it is `ρ`. For `G : Type` it is Mathlib's
`TannakaDuality.FiniteGroup.rightRegular` (which is universe-monomorphic; no finiteness is used).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 269.
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
def rightRegular : Representation ℂ G (G → ℂ) where
  toFun h := LinearMap.funLeft ℂ ℂ (· * h)
  map_one' := LinearMap.ext fun φ => funext fun g => by
    simp only [LinearMap.funLeft_apply, mul_one, Module.End.one_apply]
  map_mul' h₁ h₂ := LinearMap.ext fun φ => funext fun g => by
    simp only [LinearMap.funLeft_apply, Module.End.mul_apply, mul_assoc]

variable (F : Type*) [Field F] {A : Type*} [CommRing A] [Algebra F A]

/-- The functions `g ↦ χ(N g)`, where `χ` runs over characters of `F^×\I` with `χ² = η` that satisfy
`P`. Here `N` is `det` on `G_A` and the reduced norm `ν` on `G'_A`. The source's characters are
continuous; `χ ∘ N` is required to be measurable (a measurable character of a locally compact
group is continuous).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 269.
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
def normCharacters [MeasurableSpace G] (N : G →* Aˣ) (η : Aˣ →* Circle)
    (P : (Aˣ →* Circle) → Prop) : Set (G → ℂ) :=
  {φ | ∃ χ : Aˣ →* Circle, χ.comp (Units.map (algebraMap F A).toMonoidHom) = 1 ∧ χ ^ 2 = η ∧
    P χ ∧ Measurable (fun g => (χ (N g) : ℂ)) ∧ φ = fun g => (χ (N g) : ℂ)}

section Measure

variable [MeasurableSpace G] {H : Subgroup G} (μ : Measure (Quotient (QuotientGroup.rightRel H)))

/-- The `L²(H\G, μ)`-closure of `span (X ∩ W)` inside the ambient space `W`: the `φ ∈ W` such that
for every `ε > 0` some `ψ ∈ span (X ∩ W)` has `|φ - ψ| ≤ Φ` on `H\G` (read at `Quotient.out`)
for a measurable `Φ` with `∫ Φ² dμ < ε`. The majorant makes the distance an outer `L²`
seminorm, so no measurability of `φ - ψ` is needed and the set is a subspace.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 269.
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
def l2Closure (W : Submodule ℂ (G → ℂ)) (X : Set (G → ℂ)) : Submodule ℂ (G → ℂ) where
  carrier := {φ | φ ∈ W ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ ψ ∈ Submodule.span ℂ (X ∩ W),
    ∃ Φ : Quotient (QuotientGroup.rightRel H) → ℝ≥0∞, Measurable Φ ∧
      (∀ q, ‖φ (Quotient.out q) - ψ (Quotient.out q)‖ₑ ≤ Φ q) ∧ ∫⁻ q, Φ q ^ 2 ∂μ < ε}
  zero_mem' := ⟨W.zero_mem, fun ε hε => ⟨0, zero_mem _, 0, measurable_const,
    fun q => by simp only [Pi.zero_apply, sub_zero, enorm_zero, le_refl], by
      simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        lintegral_const, zero_mul] using hε⟩⟩
  add_mem' := by
    rintro φ₁ φ₂ ⟨hW₁, h₁⟩ ⟨hW₂, h₂⟩
    refine ⟨add_mem hW₁ hW₂, fun ε hε => ?_⟩
    have hδ : 0 < ε / 2 / 2 := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
    obtain ⟨ψ₁, hψ₁, Φ₁, hm₁, hle₁, hlt₁⟩ := h₁ _ hδ
    obtain ⟨ψ₂, hψ₂, Φ₂, hm₂, hle₂, hlt₂⟩ := h₂ _ hδ
    refine ⟨ψ₁ + ψ₂, add_mem hψ₁ hψ₂, Φ₁ + Φ₂, hm₁.add hm₂, fun q => ?_, ?_⟩
    · have h : (φ₁ + φ₂) (Quotient.out q) - (ψ₁ + ψ₂) (Quotient.out q) =
          (φ₁ (Quotient.out q) - ψ₁ (Quotient.out q)) +
            (φ₂ (Quotient.out q) - ψ₂ (Quotient.out q)) := by
        simp only [Pi.add_apply]; ring
      rw [h]
      exact (enorm_add_le _ _).trans (add_le_add (hle₁ q) (hle₂ q))
    · have hsq : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
        intro a b
        rcases eq_or_ne a ∞ with rfl | ha
        · simp only [top_add, ENNReal.top_pow two_ne_zero, ENNReal.mul_top two_ne_zero, le_refl]
        rcases eq_or_ne b ∞ with rfl | hb
        · simp only [add_top, ENNReal.top_pow two_ne_zero, ENNReal.mul_top two_ne_zero, le_refl]
        lift a to NNReal using ha
        lift b to NNReal using hb
        exact_mod_cast (add_sq_le (a := a) (b := b))
      calc ∫⁻ q, (Φ₁ + Φ₂) q ^ 2 ∂μ ≤ ∫⁻ q, 2 * (Φ₁ q ^ 2 + Φ₂ q ^ 2) ∂μ :=
            lintegral_mono fun q => hsq _ _
        _ = 2 * (∫⁻ q, Φ₁ q ^ 2 ∂μ + ∫⁻ q, Φ₂ q ^ 2 ∂μ) := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (hm₁.pow_const 2)]
        _ < 2 * (ε / 2 / 2 + ε / 2 / 2) :=
            ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top (ENNReal.add_lt_add hlt₁ hlt₂)
        _ = ε := by rw [ENNReal.add_halves, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  smul_mem' := by
    rintro c φ ⟨hW, h⟩
    refine ⟨W.smul_mem c hW, fun ε hε => ?_⟩
    by_cases hc : c = 0
    · refine ⟨0, zero_mem _, 0, measurable_const, fun q => ?_, by
        simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          lintegral_const, zero_mul] using hε⟩
      simp only [hc, zero_smul, Pi.zero_apply, sub_zero, enorm_zero, le_refl]
    have hc2 : ‖c‖ₑ ^ 2 ≠ 0 := pow_ne_zero _ (enorm_ne_zero.2 hc)
    have hc2' : ‖c‖ₑ ^ 2 ≠ ∞ := ENNReal.pow_ne_top enorm_ne_top
    obtain ⟨ψ, hψ, Φ, hm, hle, hlt⟩ := h (ε / ‖c‖ₑ ^ 2) (ENNReal.div_pos hε.ne' hc2')
    refine ⟨c • ψ, Submodule.smul_mem _ c hψ, fun q => ‖c‖ₑ * Φ q, hm.const_mul _,
      fun q => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, enorm_mul]
      exact mul_le_mul_right (hle q) _
    · calc ∫⁻ q, (‖c‖ₑ * Φ q) ^ 2 ∂μ = ‖c‖ₑ ^ 2 * ∫⁻ q, Φ q ^ 2 ∂μ := by
            simp only [mul_pow]; exact lintegral_const_mul _ (hm.pow_const 2)
        _ < ‖c‖ₑ ^ 2 * (ε / ‖c‖ₑ ^ 2) := ENNReal.mul_lt_mul_right hc2 hc2' hlt
        _ = ε := ENNReal.mul_div_cancel hc2 hc2'

/-- The packet `M ⊆ W` (`W = A₀(η)` for `M`, `W = A'(η)` for `N'`). For each `v ∈ S` it lies in the
`L²`-closure of the vectors `T u_v`, where `T : U_v → W` ranges over the `L²`-bounded
intertwiners of `σ_v` with right translation by the local group at `v`. For irreducible `σ_v`,
Schur's lemma identifies this with the source's `⊕_{i ∈ X} (⊗_{v ∈ S} u_v) ⊗ (⊗_{v ∉ S} V^i_v)`.
For `S = ∅` it is `W`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 264, prose.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
def packet (W : Submodule ℂ (G → ℂ)) {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
    (comp : ∀ v, G →* L v) (S : Finset V) {U : V → Type*} [∀ v, SeminormedAddCommGroup (U v)]
    [∀ v, NormedSpace ℂ (U v)] (σ : ∀ v, Representation ℂ (L v) (U v)) (u : ∀ v, U v) :
    Submodule ℂ (G → ℂ) :=
  W ⊓ ⨅ v ∈ S, l2Closure μ W {φ | ∃ T : U v →ₗ[ℂ] G → ℂ, (∀ x, T x ∈ W) ∧
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, ∫⁻ q, ‖T x (Quotient.out q)‖ₑ ^ 2 ∂μ ≤ C * ‖x‖ₑ ^ 2) ∧
    (∀ g, (∀ w, w ≠ v → comp w g = 1) → ∀ x, T (σ v (comp v g) x) = rightRegular g (T x)) ∧
    φ = T (u v)}

/-- `ξ'_v(g) = d(σ'_v) · conj (σ'_v(g)u', u')`. The pairing is linear in the first slot, so the
conjugate is Mathlib's `⟪σ'_v(g) u', u'⟫`. The formal degree is
`d = ‖u'‖⁴ / ∫_{Z'\G'} |(σ'_v(g)u', u')|² dμ`.
With the conjugate `ξ'_v` is a local factor of a test function: under the centre it transforms by
the inverse of the central character of `σ'_v`, as `IsLocalTestFunction` asks, and for a unit vector
`u'` the operator `σ'_v(ξ'_v)` fixes `u'`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 265.
Catalogue: nt-con-the-normalised-matrix-coefficient-v-attached-to-the-formal-d. -/
def normalisedMatrixCoeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ : Representation ℂ G E) (u : E) (g : G) : ℂ :=
  ((‖u‖ ^ 4 / ∫ q, ‖⟪u, σ (Quotient.out q) u⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) * ⟪σ g u, u⟫_ℂ

end Measure

/-- `A₀⁺(η)`: the Hilbert sum of `A₀(η)` and the lines `ℂ · (χ ∘ det)` with `χ² = η`, the closure
taken in `A(η)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 269.
Catalogue: nt-con-the-space-a0-and-the-representation-0-of-ga. -/
def gl2CuspidalPlus [MeasurableSpace (GL (Fin 2) A)] [MeasurableSpace A] (η : Aˣ →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (ν : Measure (GL (Fin 2) A)) (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup)) :
    Submodule ℂ (GL (Fin 2) A → ℂ) :=
  l2Closure μ (gl2L2 F A η μ) (gl2Cuspidal F A η μ ν dx ∪ normCharacters F det η fun _ => True)

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] (O : ∀ v, Subring (K v))
  {L : V → Type*} [∀ v, Group (L v)] (ν : ∀ v, L v →* (K v)ˣ) (S : Finset V)
  {U' : V → Type*} [∀ v, SeminormedAddCommGroup (U' v)] [∀ v, NormedSpace ℂ (U' v)]
  (σ' : ∀ v, Representation ℂ (L v) (U' v))

/-- For each `v ∈ S`, `σ'_v(h) = χ_v(ν(h))`. Here `χ_v(x) = χ(a)` for an idèle `a` with `a_v = x`
and `a_w = 1` for `w ≠ v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 264, prose.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
def IsLocalTwist (χ : (Πʳ v, [K v, O v])ˣ →* Circle) : Prop :=
  ∀ v ∈ S, ∀ (h : L v) (a : (Πʳ v, [K v, O v])ˣ), (a : Πʳ v, [K v, O v]) v = ν v h →
    (∀ w, w ≠ v → (a : Πʳ v, [K v, O v]) w = 1) → σ' v h = (χ a : ℂ) • LinearMap.id

variable [Algebra F (Πʳ v, [K v, O v])] [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))]
  [MeasurableSpace (Πʳ v, [K v, O v])]

open scoped Classical in
/-- The packet `N ⊇ M` for `G = GL₂`, where `M = packet` over `A₀(η)` for `(σ_v, u_v)_{v ∈ S}`. If
some `σ'_v` is not one-dimensional, `N = M`. Otherwise `N` is the closed span in `A(η)` of `M` and
the `χ ∘ det` with `χ² = η` and `σ'_v = χ_v ∘ ν` on `S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 264, prose.
Catalogue: nt-con-the-packets-m-and-n-of-cusp-forms-matching-prescribed-local. -/
def gl2PacketN (η : (Πʳ v, [K v, O v])ˣ →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F (Πʳ v, [K v, O v])))))
    (dg : Measure (GL (Fin 2) (Πʳ v, [K v, O v])))
    (dx : Measure ((Πʳ v, [K v, O v]) ⧸ (algebraMap F (Πʳ v, [K v, O v])).range.toAddSubgroup))
    {U : V → Type*} [∀ v, SeminormedAddCommGroup (U v)] [∀ v, NormedSpace ℂ (U v)]
    (σ : ∀ v, Representation ℂ (GL (Fin 2) (K v)) (U v)) (u : ∀ v, U v) :
    Submodule ℂ (GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ) :=
  let M := packet μ (gl2Cuspidal F _ η μ dg dx) (gl2Component K O) S σ u
  if ∀ v ∈ S, Module.finrank ℂ (U' v) = 1 then
    l2Closure μ (gl2L2 F _ η μ) (M ∪ normCharacters F det η (IsLocalTwist K O ν S σ'))
  else M

open scoped Classical in
/-- The packet `M' ⊆ N'` on `G'_A = (A ⊗_F M)ˣ`, with `N' = packet` over `A'(η)` for `(σ'_v, u'_v)`.
If some `σ'_v` is not one-dimensional, `M' = N'`. Otherwise `M'` is the orthogonal complement
in `N'` of the `χ ∘ ν_A` with `χ² = η` and `σ'_v = χ_v ∘ ν` on `S` (`ν_A` the reduced norm):
the `φ` with `φ · conj ψ` integrable on `H\G` and `∫ φ · conj ψ dμ = 0` for every such `ψ`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 264, prose.
Catalogue: nt-con-the-packets-n-and-m-of-automorphic-forms-on-g-f-g-a-matching. -/
def innerFormPacketM (M : Type*) [Ring M] [Algebra F M]
    [MeasurableSpace ((Πʳ v, [K v, O v]) ⊗[F] M)ˣ]
    (η : (Πʳ v, [K v, O v])ˣ →* Circle)
    (μ : Measure (Quotient
      (QuotientGroup.rightRel (innerFormRationalCentre F (Πʳ v, [K v, O v]) M))))
    (comp : ∀ v, ((Πʳ v, [K v, O v]) ⊗[F] M)ˣ →* L v)
    (νA : ((Πʳ v, [K v, O v]) ⊗[F] M)ˣ →* (Πʳ v, [K v, O v])ˣ)
    (u' : ∀ v, U' v) : Submodule ℂ (((Πʳ v, [K v, O v]) ⊗[F] M)ˣ → ℂ) :=
  let N' := packet μ (innerFormL2 F (Πʳ v, [K v, O v]) M η μ) comp S σ' u'
  if ∀ v ∈ S, Module.finrank ℂ (U' v) = 1 then
    N' ⊓
      { carrier := {φ | ∀ ψ ∈ normCharacters F νA η (IsLocalTwist K O ν S σ'),
          Integrable (fun q => φ (Quotient.out q) * conj (ψ (Quotient.out q))) μ ∧
          ∫ q, φ (Quotient.out q) * conj (ψ (Quotient.out q)) ∂μ = 0}
        zero_mem' := fun ψ _ => by
          simp only [Pi.zero_apply, zero_mul, integral_zero]
          exact ⟨integrable_zero _ _ _, trivial⟩
        add_mem' := fun {φ₁ φ₂} h₁ h₂ ψ hψ => by
          obtain ⟨i₁, e₁⟩ := h₁ ψ hψ
          obtain ⟨i₂, e₂⟩ := h₂ ψ hψ
          simp only [Pi.add_apply, add_mul]
          exact ⟨i₁.add i₂, by rw [integral_add i₁ i₂, e₁, e₂, add_zero]⟩
        smul_mem' := fun c φ h ψ hψ => by
          obtain ⟨i, e⟩ := h ψ hψ
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
          exact ⟨i.const_mul c, by rw [integral_const_mul, e, mul_zero]⟩ }
  else N'

/-- Local conditions (i)–(iv) on `f_v` at `v ∉ S`: `f(ag) = η_v⁻¹(a) f(g)`; `f` is `K_v`-finite on
both sides; the support of `f` is compact modulo `Z_v`; `f` is `smooth` at archimedean (connected)
`v` and locally constant otherwise.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 265.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-the-complementary-adelic. -/
def IsLocalTestFunction {k : Type*} [Field k] [TopologicalSpace k] (ηv : kˣ →* ℂˣ)
    (Kv : Subgroup (GL (Fin 2) k)) (smooth : Set (GL (Fin 2) k → ℂ)) (f : GL (Fin 2) k → ℂ) :
    Prop :=
  (∀ a g, f (scalar (Fin 2) a * g) = ((ηv a)⁻¹ : ℂˣ) * f g) ∧
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : Kv × Kv => fun g => f (k.1 * g * k.2))) ∧
  (∃ C : Set (GL (Fin 2) k), IsCompact C ∧
    Function.support f ⊆ Set.range (scalar (Fin 2) : kˣ →* GL (Fin 2) k) * C) ∧
  (ConnectedSpace k → f ∈ smooth) ∧ (¬ ConnectedSpace k → IsLocallyConstant f)

/-- `Ĝ_S = {g ∈ G_A : g_v = 1 for v ∈ S}`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 265.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-the-complementary-adelic. -/
abbrev gl2AwayFrom : Subgroup (GL (Fin 2) (Πʳ v, [K v, O v])) := ⨅ v ∈ S, (gl2Component K O v).ker

/-- `B`: the span of the `f(g) = ∏_{v ∉ S} f_v(g_v)` on `Ĝ_S`, where each `f_v` satisfies (i)–(iv),
and for almost all `v`, `f_v = 1_{Z_v GL₂(O_v)} · ω_v⁻¹ ∘ det` with `ω_v` unramified and
`ω_v² = η_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 265.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-the-complementary-adelic. -/
def heckeAlgebraAway [∀ v, TopologicalSpace (K v)] (η : ∀ v, (K v)ˣ →* ℂˣ)
    (Kv : ∀ v, Subgroup (GL (Fin 2) (K v))) (smooth : ∀ v, Set (GL (Fin 2) (K v) → ℂ)) :
    Submodule ℂ (gl2AwayFrom K O S → ℂ) :=
  Submodule.span ℂ {f | ∃ fv : ∀ v, GL (Fin 2) (K v) → ℂ,
    (∀ v, v ∉ S → IsLocalTestFunction (η v) (Kv v) (smooth v) (fv v)) ∧
    (∀ᶠ v in Filter.cofinite, ∃ ω : (K v)ˣ →* ℂˣ,
      (∀ x : (K v)ˣ, (x : K v) ∈ O v → ((x⁻¹ : (K v)ˣ) : K v) ∈ O v → ω x = 1) ∧ ω ^ 2 = η v ∧
      fv v = Set.indicator (Set.range (scalar (Fin 2) : (K v)ˣ →* GL (Fin 2) (K v)) *
        ((map (n := Fin 2) (O v).subtype).range : Set (GL (Fin 2) (K v))))
        fun g => (((ω (det g))⁻¹ : ℂˣ) : ℂ)) ∧
    f = fun g => ∏ᶠ (v) (_ : v ∉ S), fv v (gl2Component K O v g.1)}

/-- `B'` on `Ĝ'_S`, identified with `B` through `θ : Ĝ'_S ≃ Ĝ_S`: `f' ∈ B'` iff `f' ∘ θ⁻¹ ∈ B`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 265.
Catalogue: nt-con-the-algebra-b-of-test-functions-on-s-identified-with-b. -/
def heckeAlgebraAwayInner [∀ v, TopologicalSpace (K v)] (η : ∀ v, (K v)ˣ →* ℂˣ)
    (Kv : ∀ v, Subgroup (GL (Fin 2) (K v))) (smooth : ∀ v, Set (GL (Fin 2) (K v) → ℂ))
    {G' : Type*} [Group G'] (θ : G' ≃* gl2AwayFrom K O S) : Submodule ℂ (G' → ℂ) :=
  (heckeAlgebraAway K O S η Kv smooth).comap (LinearMap.funLeft ℂ ℂ θ.symm)

variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]

/-- `H_v`: the subgroup generated by `Z_v`, the Iwahori subgroup
`{(a b; c d) ∈ GL₂(O_v) : c ∈ p_v}`, and `(0 1; ϖ 0)`. This is the normaliser of the Iwahori
subgroup.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 268.
Catalogue: nt-con-the-compact-mod-centre-group-hv-and-the-character-v. -/
def iwahoriNormalizer (ϖ : kˣ) : Subgroup (GL (Fin 2) k) :=
  Subgroup.closure (Set.range (scalar (Fin 2) : kˣ →* GL (Fin 2) k) ∪
    {g | g ∈ (map (n := Fin 2) (Valued.integer k).subtype).range ∧
    Valued.v ((g : Matrix (Fin 2) (Fin 2) k) 1 0) < 1} ∪
    {mkOfDetNeZero !![0, 1; (ϖ : k), 0] (by
      simp only [Matrix.det_fin_two_of, zero_mul, one_mul, zero_sub, ne_eq, neg_eq_zero,
        Units.ne_zero, not_false_eq_true])})

/-- `ω_v(a) = (-1)^n χ_v(a)` for `|a| = |ϖ_v|^n`, where `n = -log v(a)` (normalised `v`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 268.
Catalogue: nt-con-the-compact-mod-centre-group-hv-and-the-character-v. -/
def unramifiedSignTwist (χ : kˣ →* ℂˣ) : kˣ →* ℂˣ :=
  (zpowersHom ℂˣ (-1)).comp (WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map
      (Valued.v : Valuation k (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom)) * χ

variable [MeasurableSpace (GL (Fin 2) k)]
  (μv : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) k)))))

/-- `ζ'_v`: `0` outside `Z_v K_v` (`K_v = GL₂(O_v)`); on `Z_v K_v` it equals
`μ(Z_v\Z_v K_v)⁻¹ χ_v⁻¹(det g)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 268.
Catalogue: nt-con-the-function-v-supported-on-zvkv. -/
def sphericalIndicator (χ : kˣ →* ℂˣ) : GL (Fin 2) k → ℂ :=
  Set.indicator (Set.range (scalar (Fin 2) : kˣ →* GL (Fin 2) k) *
      ((map (n := Fin 2) (Valued.integer k).subtype).range : Set (GL (Fin 2) k))) fun g =>
    ((μv.real (Quotient.mk _ '' (map (n := Fin 2) (Valued.integer k).subtype).range))⁻¹ : ℂ) *
      (((χ (det g))⁻¹ : ℂˣ) : ℂ)

/-- `ζ''_v`: `0` outside `H_v`; on `H_v` it equals `μ(Z_v\H_v)⁻¹ ω_v⁻¹(det g)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 268.
Catalogue: nt-con-the-function-v-supported-on-hv-and-v-v-v. -/
def iwahoriNormalizerIndicator (ϖ : kˣ) (χ : kˣ →* ℂˣ) : GL (Fin 2) k → ℂ :=
  Set.indicator (iwahoriNormalizer ϖ) fun g =>
    ((μv.real (Quotient.mk _ '' (iwahoriNormalizer ϖ : Set (GL (Fin 2) k))))⁻¹ : ℂ) *
      (((unramifiedSignTwist χ (det g))⁻¹ : ℂˣ) : ℂ)

/-- `ζ_v = ζ''_v - ζ'_v`: the pseudo-coefficient of `σ_v = π(χ_v ∘ ν)` (a special representation)
at non-archimedean `v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 267-268.
Catalogue: nt-con-the-function-v-a-pseudo-coefficient-for-the-one-dimensional. -/
def specialPseudoCoefficient (ϖ : kˣ) (χ : kˣ →* ℂˣ) : GL (Fin 2) k → ℂ :=
  iwahoriNormalizerIndicator μv ϖ χ - sphericalIndicator μv χ

end AutomorphicForm
