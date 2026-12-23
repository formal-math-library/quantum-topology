import Canon.NumberTheory.Automorphic.JacquetLanglands.Packets
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Matrix.GeneralLinearGroup
open scoped ENNReal NNReal RestrictedProduct TensorProduct

noncomputable section

namespace AutomorphicForm

universe u

variable {G : Type*} [Group G] {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
/-- `Φ'(g) = (∏_{v ∈ S} ξ'_v(g_v)) f(ĝ_S)` on `G'_A`, for `f ∈ B'` on `Ĝ'_S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 265-266.
Catalogue: nt-con-trace-formula-kernel-function. -/
def kernelFunction {H : Type*} [Group H] (comp : ∀ v, G →* L v) (S : Finset V) (ξ : ∀ v, L v → ℂ)
    (proj : G →* H) (f : H → ℂ) (g : G) : ℂ :=
  (∏ v ∈ S, ξ v (comp v g)) * f (proj g)

/-- The automorphic kernel `Φ(g, h) = Σ_{γ ∈ Z_F\G_F} Φ(g⁻¹ γ h)` (`Γ = G_F`, `Z = Z_F`); the sum
is `tsum`, `0` when not summable.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 265-266.
Catalogue: nt-con-trace-formula-kernel-function. -/
def automorphicKernel (Γ : Subgroup G) (Z : Subgroup Γ) (Φ : G → ℂ) (g h : G) : ℂ :=
  ∑' γ : Quotient (QuotientGroup.rightRel Z), Φ (g⁻¹ * ((Quotient.out γ : Γ) : G) * h)

/-- `ω_B` on `B_A\G_A` is the quotient of `ω₀` on `Z_A\G_A` by `db` on `Z_A\B_A`:
`∫_{Z\G} f ω₀ = ∫_{B\G} ∫_{Z\B} f(b g) db ω_B` for measurable left-`Z`-invariant `f ≥ 0`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266-267.
Catalogue: nt-con-the-quotient-measure-b-on-ba-g-a-and-the-evaluation-of-the-i. -/
def IsQuotientMeasure [MeasurableSpace G] {Z B : Subgroup G}
    (ω₀ : Measure (Quotient (QuotientGroup.rightRel Z)))
    (db : Measure (Quotient (QuotientGroup.rightRel (Z.subgroupOf B))))
    (ωB : Measure (Quotient (QuotientGroup.rightRel B))) : Prop :=
  ∀ f : G → ℝ≥0∞, Measurable f → (∀ z ∈ Z, ∀ g, f (z * g) = f g) →
    ∫⁻ q, f (Quotient.out q) ∂ω₀ =
      ∫⁻ x, ∫⁻ b, f (((Quotient.out b : B) : G) * Quotient.out x) ∂db ∂ωB

/-- `diag(t₀, t₁) ∈ GL₂(R)`; the diagonal torus `A_F` of `G_F` is `(gl2Diagonal F).range`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 273.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
def gl2Diagonal (R : Type*) [CommRing R] : (Fin 2 → Rˣ) →* GL (Fin 2) R :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) R).toMonoidHom).comp
    (MulEquiv.piUnits).symm.toMonoidHom

section Local
variable {k : Type*} [Field k] [MeasurableSpace k] [MeasurableSpace (GL (Fin 2) k)]
  {Kv : Subgroup (GL (Fin 2) k)}

/-- Condition (16.1.7): `∫_{K_v} ∫_{N_v} f(k⁻¹ a n k) dn dk = 0` for every `a ∈ A_v`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), equation (16.1.7).
Catalogue: nt-def-vanishing-condition-16-1-7-on-a-local-test-function. -/
def IsOrbitalVanishing (dk : Measure Kv) (dn : Measure k) (f : GL (Fin 2) k → ℂ) : Prop :=
  ∀ t : Fin 2 → kˣ,
    ∫ κ, ∫ x, f ((κ : GL (Fin 2) k)⁻¹ * gl2Diagonal k t * upperRightHom x * κ) ∂dn ∂dk = 0

/-- `θ(s, f_v) = L(1+s, 1_v)⁻¹ ∫_{Z_v\A_v} ∫_{K_v} f_v(k⁻¹ a⁻¹ n₀ a k) |α/β|^{-1-s} da dk`, with
`a = diag(t, 1)`, `da = dt`, `n₀ = (1 1; 0 1) = n(1)`, `|·| = distribHaarChar k`; `Lv = L(·, 1_v)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 274-275.
Catalogue: nt-con-the-local-zeta-type-integral-s-fv. -/
def localZetaIntegral [TopologicalSpace k] [IsTopologicalRing k] [LocallyCompactSpace k]
    [MeasurableSpace kˣ] (Lv : ℂ → ℂ) (dt : Measure kˣ) (dk : Measure Kv)
    (f : GL (Fin 2) k → ℂ) (s : ℂ) : ℂ :=
  (Lv (1 + s))⁻¹ * ∫ t, ∫ κ, f ((κ : GL (Fin 2) k)⁻¹ * (gl2Diagonal k ![t, 1])⁻¹ *
    upperRightHom (1 : k) * gl2Diagonal k ![t, 1] * κ) *
      ((distribHaarChar k t : ℝ) : ℂ) ^ (-1 - s) ∂dk ∂dt

end Local
section Quadratic
variable (F : Type u) [Field F]
/-- `Q`: representatives `E_i`, with embeddings `E_i → M`, of the isomorphism classes of quadratic
extensions `E/F` satisfying `P` (`P = True` for `M = M₂(F)`; `IsNonsplitAt` for `M'`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 273.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
structure QuadraticSubfieldData (M : Type*) [Ring M] [Algebra F M]
    (P : ∀ (E : Type u) [Field E] [Algebra F E], Prop) where
  Q : Type u
  E : Q → Type u
  [field : ∀ i, Field (E i)]
  [algebra : ∀ i, Algebra F (E i)]
  finrank_eq : ∀ i, Module.finrank F (E i) = 2
  prop : ∀ i, P (E i)
  embedding : ∀ i, E i →ₐ[F] M
  pairwise_not_iso : Pairwise fun i j => IsEmpty (E i ≃ₐ[F] E j)
  exists_iso : ∀ (E' : Type u) [Field E'] [Algebra F E'], Module.finrank F E' = 2 → P E' →
    ∃ i, Nonempty (E' ≃ₐ[F] E i)

attribute [instance] QuadraticSubfieldData.field QuadraticSubfieldData.algebra

/-- `Q₁ ⊆ Q`: the separable extensions (`Q₂` is the complement).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 273.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
def QuadraticSubfieldData.separableIndex {M : Type*} [Ring M] [Algebra F M]
    {P : ∀ (E : Type u) [Field E] [Algebra F E], Prop} (D : QuadraticSubfieldData F M P) :
    Set D.Q :=
  {i | Algebra.IsSeparable F (D.E i)}

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)]
/-- `E ⊗_F F_v` is a field for every `v ∈ S` (`F_v = K v` through `ι v`): the condition on `Q'`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
def IsNonsplitAt (ι : ∀ v, F →+* K v) (S : Finset V) (E : Type*) [Field E] [Algebra F E] : Prop :=
  ∀ v ∈ S, letI := (ι v).toAlgebra; IsField (E ⊗[F] K v)

variable {F} {E M : Type*} [Field E] [Algebra F E] [Ring M] [Algebra F M]
/-- `B_F(E)`: the multiplicative group of `E`, embedded in `M^×` by `ι`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 273.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
def quadraticUnits (ι : E →ₐ[F] M) : Subgroup Mˣ := (Units.map ι.toMonoidHom).range

variable (A : Type*) [CommRing A] [Algebra F A]
/-- `B_A(E)` for `G = GL₂`: the centraliser of `E ⊆ M₂(F)` in `G_A = GL₂(A)`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 273.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-af-for-the-split-gr. -/
def gl2AdelicCentralizer (ι : E →ₐ[F] Matrix (Fin 2) (Fin 2) F) : Subgroup (GL (Fin 2) A) :=
  Subgroup.centralizer (Set.range ((map (algebraMap F A)).comp (Units.map ι.toMonoidHom)))

/-- `B_A(E)` for `G' = M'^×`: the centraliser of `E ⊆ M'` in `G'_A = (A ⊗_F M')^×`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266.
Catalogue: nt-con-the-quadratic-extension-data-q-bf-e-ba-e-used-to-expand-the. -/
def innerFormAdelicCentralizer (ι : E →ₐ[F] M) : Subgroup (A ⊗[F] M)ˣ :=
  Subgroup.centralizer (Set.range (Units.map
    ((Algebra.TensorProduct.includeRight : M →ₐ[F] A ⊗[F] M).comp ι).toMonoidHom))

variable [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
variable (F) in
/-- `H ⊆ A_F Z_A\A_A ≅ F^×\A^×` (by `diag(α, β) ↦ α/β`): the classes of content `|t| = 1`
(`|·| = distribHaarChar A`), i.e. the kernel of `diag(α, β) ↦ log |α/β|^{1/2}`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 273.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
def iwasawaCompactSubgroup : Subgroup (Aˣ ⧸ (Units.map (algebraMap F A).toMonoidHom).range) :=
  (distribHaarChar (G := Aˣ) A).ker.map (QuotientGroup.mk' _)

variable [MeasurableSpace A] [MeasurableSpace Aˣ] [MeasurableSpace (GL (Fin 2) A)]
variable (F) in
/-- Haar measures on `GL₂(A)` and `c`: the Haar measure `dn` on `N_A ≅ A` gives `F\A` measure 1;
`dk` is the normalised Haar measure on `K`; the Haar measure `da` on `Z_A\A_A ≅ A^×` restricted
to a fundamental domain of `A_F Z_A` pushes forward along `L(t) = log |t|^{1/2}` (`|·|` the
content `distribHaarChar A`) to Lebesgue (`L` onto `ℝ`) or counting measure on `range L`:
`H = ker L` (`iwasawaCompactSubgroup`) has measure 1. Then `∫ f ω₀ = c ∫∫∫ f(a n k) da dn dk`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 273-274.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
structure IwasawaNormalisation (Kc : Subgroup (GL (Fin 2) A))
    (ω₀ : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) A))))) where
  dn : Measure A
  dn_haar : dn.IsAddHaarMeasure
  dn_quotient : ∃ D, IsAddFundamentalDomain (algebraMap F A).range.toAddSubgroup D dn ∧ dn D = 1
  dk : Measure Kc
  dk_haar : dk.IsHaarMeasure
  dk_prob : IsProbabilityMeasure dk
  da : Measure Aˣ
  da_haar : da.IsHaarMeasure
  da_quotient : ∃ D, IsFundamentalDomain (Units.map (algebraMap F A).toMonoidHom).range D da ∧
    (da.restrict D).map (fun t : Aˣ => Real.log (distribHaarChar A t) / 2) =
      if Set.range (fun t : Aˣ => Real.log (distribHaarChar A t) / 2) = Set.univ then volume
      else Measure.count.restrict (Set.range fun t : Aˣ => Real.log (distribHaarChar A t) / 2)
  c : ℝ≥0∞
  lintegral_eq : ∀ f : GL (Fin 2) A → ℝ≥0∞, Measurable f →
    (∀ z ∈ Subgroup.center (GL (Fin 2) A), ∀ g, f (z * g) = f g) →
    ∫⁻ q, f (Quotient.out q) ∂ω₀ =
      c * ∫⁻ t, ∫⁻ x, ∫⁻ κ, f (gl2Diagonal A ![t, 1] * upperRightHom x * κ) ∂dk ∂dn ∂da

end Quadratic
section Global
variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] (O : ∀ v, Subring (K v)) (S : Finset V)
  (U' : V → Type*) [∀ v, AddCommGroup (U' v)] [∀ v, Module ℂ (U' v)]
  (ζ ξ : ∀ v, GL (Fin 2) (K v) → ℂ)

/-- `M ↦ e·1 + (1 - e)·M` on `M₂(R)` for an idempotent `e`: multiplicative, as `e (1 - e) = 0`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266.
Catalogue: nt-con-the-kernel-function-on-ga-mixing-v-and-v-over-s1-s2. -/
def idempotentMatrixHom {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin 2) (Fin 2) R where
  toFun M := e • 1 + (1 - e) • M
  map_one' := by rw [← add_smul, add_sub_cancel, one_smul]
  map_mul' M N := by
    have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have h2 : (1 - e) * e = 0 := by rw [mul_comm, h1]
    have h3 : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
      he.eq, h1, h2, h3, zero_smul, add_zero, zero_add]

open scoped Classical in
/-- The idempotent `e_S ∈ 𝔸`: `(e_S)_v = 1` for `v ∈ S` and `0` for `v ∉ S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266.
Catalogue: nt-con-the-kernel-function-on-ga-mixing-v-and-v-over-s1-s2. -/
def awayIdempotent : Πʳ v, [K v, O v] :=
  ⟨fun v => if v ∈ S then 1 else 0, by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    simp only [Set.mem_compl_iff, Finset.mem_coe] at hv
    simp only [hv, if_false, SetLike.mem_coe, zero_mem]⟩

/-- The projection `g ↦ ĝ_S` of `G_A` on `Ĝ_S`: `ĝ_S = e_S·1 + (1 - e_S)·g`, so `(ĝ_S)_v = 1` for
`v ∈ S` and `(ĝ_S)_v = g_v` for `v ∉ S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 266.
Catalogue: nt-con-the-kernel-function-on-ga-mixing-v-and-v-over-s1-s2. -/
def gl2ProjAway : GL (Fin 2) (Πʳ v, [K v, O v]) →* gl2AwayFrom K O S :=
  have he : IsIdempotentElem (awayIdempotent K O S) := by
    classical
    refine RestrictedProduct.ext _ _ fun v => ?_
    change (if v ∈ S then (1 : K v) else 0) * (if v ∈ S then 1 else 0) = if v ∈ S then 1 else 0
    split_ifs <;> simp only [mul_one, mul_zero]
  (Units.map (idempotentMatrixHom he)).codRestrict _ fun g => by
    classical
    simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
    intro v hv
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    change RestrictedProduct.evalRingHom K v ((awayIdempotent K O S •
      (1 : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v])) + (1 - awayIdempotent K O S) •
        (g : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v]))) i j) =
      (1 : Matrix (Fin 2) (Fin 2) (K v)) i j
    have he' : RestrictedProduct.evalRingHom K v (awayIdempotent K O S) = 1 := if_pos hv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_sub,
      map_one, he', sub_self, zero_mul, add_zero, one_mul, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]

open scoped Classical in
/-- `Φ(g) = (∏_{v ∈ S₁} ζ_v(g_v)) (∏_{v ∈ S₂} ξ_v(g_v)) f(ĝ_S)` on `G_A`, where
`S₁ = {v ∈ S : dim σ'_v = 1}` (`σ'_v` on `U' v`) and `S₂ = S \ S₁`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, p. 269.
Catalogue: nt-con-the-kernel-function-on-ga-mixing-v-and-v-over-s1-s2. -/
def mixedKernelFunction (f : gl2AwayFrom K O S → ℂ) : GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ :=
  kernelFunction (gl2Component K O) S
    (fun v => if Module.finrank ℂ (U' v) = 1 then ζ v else ξ v) (gl2ProjAway K O S) f

open scoped Classical in
/-- `Φ` is the special test function: `|S| ≥ 2`, `ζ_v` (`v ∈ S₁`) and `ξ_v` (`v ∈ S₂`) satisfy
(16.1.7), and `Φ = mixedKernelFunction … f` with `f = f₁ * f₂`, `f₁, f₂ ∈ B`, and
`f(ĝ_S) = ∏_{v ∉ S} f_v(g_v)`, a finite product (`f_v(g_v) = 1` for almost all `v`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), p. 276, prose.
Catalogue: nt-con-the-special-test-function-used-for-the-application. -/
def IsSpecialTestFunction [∀ v, TopologicalSpace (K v)] [∀ v, MeasurableSpace (K v)]
    [∀ v, MeasurableSpace (GL (Fin 2) (K v))] [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))]
    (η : ∀ v, (K v)ˣ →* ℂˣ) (Kv : ∀ v, Subgroup (GL (Fin 2) (K v)))
    (smooth : ∀ v, Set (GL (Fin 2) (K v) → ℂ)) (dk : ∀ v, Measure (Kv v)) (dn : ∀ v, Measure (K v))
    (μ : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (gl2AwayFrom K O S)))))
    (Φ : GL (Fin 2) (Πʳ v, [K v, O v]) → ℂ) : Prop :=
  2 ≤ S.card ∧
  (∀ v ∈ S, IsOrbitalVanishing (dk v) (dn v)
    (if Module.finrank ℂ (U' v) = 1 then ζ v else ξ v)) ∧
  ∃ f₁ ∈ heckeAlgebraAway K O S η Kv smooth, ∃ f₂ ∈ heckeAlgebraAway K O S η Kv smooth,
    ∃ fv : ∀ v, GL (Fin 2) (K v) → ℂ,
      (∀ h : gl2AwayFrom K O S,
        (Function.mulSupport fun v => fv v (gl2Component K O v h.1)).Finite) ∧
      centralCharConvolution _ μ f₁ f₂ =
        (fun h => ∏ᶠ (v) (_ : v ∉ S), fv v (gl2Component K O v h.1)) ∧
    Φ = mixedKernelFunction K O S U' ζ ξ (centralCharConvolution _ μ f₁ f₂)

end Global

end AutomorphicForm
