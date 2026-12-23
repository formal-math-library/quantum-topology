import Canon.NumberTheory.Automorphic.TraceFormula.GeometricExpansion
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Canon.Lemmas.ComplementaryLemmas.Automorphic.LeviFour
import Canon.Lemmas.ComplementaryLemmas.ModifiedKernel.Invariance
import Canon.Lemmas.ComplementaryLemmas.ModifiedKernel.StandardParabolic
import Canon.NumberTheory.Automorphic.JacquetLanglands.TraceFormula.Sanity

universe u

noncomputable section

open CategoryTheory Set MeasureTheory AutomorphicForm Matrix.GeneralLinearGroup
open AlgebraicGeometry.AffineGroupScheme

namespace GeometricExpansionSanity

theorem quotient_eq_one_of_le {G : Type*} [Group G] {K L : Subgroup G} (h : L ≤ K)
    (q : Quotient (QuotientGroup.rightRel (K.subgroupOf L))) : q = Quotient.mk _ 1 :=
  Quotient.inductionOn q fun _ => Quotient.sound (QuotientGroup.rightRel_apply.2
    (Subgroup.mem_subgroupOf.2 (h (SetLike.coe_mem _))))

theorem tsum_quotient_of_le {G : Type*} [Group G] {K L : Subgroup G} (h : L ≤ K)
    (f : Quotient (QuotientGroup.rightRel (K.subgroupOf L)) → ℂ) :
    ∑' q, f q = f (Quotient.mk _ 1) :=
  tsum_eq_single _ fun q hq => absurd (quotient_eq_one_of_le h q) hq

theorem set_cases {S : Type*} [Subsingleton S] (Θ : Set S) : Θ = ∅ ∨ Θ = univ := by
  rcases Θ.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · exact Or.inr (eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)

theorem set_cases_absurd {S : Type*} [Subsingleton S] {p : Prop} (Θ : Set S)
    (h : Θ ≠ ∅ ∧ Θ ≠ univ) : p :=
  (set_cases Θ).elim (fun e => absurd e h.1) (fun e => absurd e h.2)

theorem inv_subsingleton_apply {κ : Type*} [Subsingleton κ] {_f : Fintype κ} {_d : DecidableEq κ}
    (B : Matrix κ κ ℝ) (i₀ : κ) (h : B i₀ i₀ ≠ 0) (i j : κ) : B⁻¹ i j = (B i₀ i₀)⁻¹ := by
  have hB : B⁻¹ = Matrix.of fun _ _ => (B i₀ i₀)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    ext k l
    rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i₀, Matrix.one_apply, Matrix.of_apply,
      Subsingleton.elim k i₀, Subsingleton.elim l i₀, if_pos rfl, inv_mul_cancel₀ h]
  rw [hB, Matrix.of_apply]

theorem corootConeIndicator_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H : N) :
    b.corootConeIndicator univ H = 1 := by
  unfold RootPairing.Base.corootConeIndicator
  exact if_pos fun i => absurd (mem_univ _) i.2

theorem parabolicProjection_empty {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H : N) :
    b.parabolicProjection ∅ H = H := by
  simp [RootPairing.Base.parabolicProjection]

open Classical in
/-- `Γ'_G(H, X) = τ̂_G(H − X) = 1`: no `Q ⊋ G`. -/
theorem arthurGammaPrime_univ {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base) (H X : N) :
    b.arthurGammaPrime univ H X = 1 := by
  rw [RootPairing.Base.arthurGammaPrime, compl_univ, ncard_empty, pow_zero, one_mul,
    corootConeIndicator_univ, Finset.sum_eq_zero fun Q _ =>
      absurd (Finset.mem_filter.1 Q.2).2 fun h => h.2 (subset_univ _), sub_zero]

/-- The simple root `e₁^* − e₂^*` of `GL(2)`. -/
def i₀ : (standardBase 2).support :=
  ⟨⟨(0, 1), by decide⟩, by simp [standardBase]⟩

theorem eq_i₀ (i : (standardBase 2).support) : i = i₀ := by
  obtain ⟨⟨⟨a, c⟩, hac⟩, hi⟩ := i
  simp only [standardBase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  apply Subtype.ext; apply Subtype.ext
  fin_cases a <;> fin_cases c <;> simp_all [i₀]

instance : Unique (standardBase 2).support := ⟨⟨i₀⟩, eq_i₀⟩

instance : IsEmpty (standardBase 1).support :=
  ⟨fun ⟨⟨⟨a, c⟩, h⟩, _⟩ => h (Subsingleton.elim a c)⟩

theorem gl2_root_apply (i : (standardBase 2).support) (H : Fin 2 → ℝ) :
    (rootPairing 2).toLinearMap ((rootPairing 2).root i.1) H = H 0 - H 1 := by
  rw [eq_i₀ i]; rfl

theorem fundamentalWeight_gl2 (i : (standardBase 2).support) (H : Fin 2 → ℝ) :
    (rootPairing 2).toLinearMap ((standardBase 2).rootSpanFundamentalWeight i) H =
      (H 0 - H 1) / 2 := by
  simp only [RootPairing.Base.rootSpanFundamentalWeight, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [Fintype.sum_subsingleton _ i, inv_subsingleton_apply _ i (by simp), gl2_root_apply,
    RootPairing.Base.cartanMatrixIn_apply_same]
  ring

theorem corootInd_empty_gl2 (H : Fin 2 → ℝ) :
    (standardBase 2).corootConeIndicator ∅ H = if 0 < H 0 - H 1 then 1 else 0 := by
  unfold RootPairing.Base.corootConeIndicator
  by_cases h : 0 < H 0 - H 1
  · rw [if_pos h, if_pos fun i => by rw [fundamentalWeight_gl2]; linarith]
  · rw [if_neg h, if_neg fun h' => h (by
      have := h' ⟨i₀, notMem_empty _⟩; rw [fundamentalWeight_gl2] at this; linarith)]

/-- `G = 𝔞₀ = ℝ²` written multiplicatively. -/
abbrev G₂ := Multiplicative (Fin 2 → ℝ)

instance : MeasurableSpace G₂ := ⊤

instance : MeasurableSingletonClass G₂ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `H₀ = toAdd`. -/
def H₂ : G₂ → Fin 2 → ℝ := Multiplicative.toAdd

/-- `P(ℚ) = M_P(ℚ) = N_P = 1` for every `P`. -/
abbrev triv₂ : Set (standardBase 2).support → Subgroup G₂ := fun _ => ⊥

theorem hH₂ : ∀ Θ, ∀ p ∈ triv₂ Θ, ∀ y, (standardBase 2).parabolicProjection Θ (H₂ (p * y)) =
    (standardBase 2).parabolicProjection Θ (H₂ y) := by
  rintro Θ p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

theorem hK₂ (K : Set (standardBase 2).support → G₂ → G₂ → ℂ) :
    ∀ Θ, ∀ p ∈ triv₂ Θ, ∀ y, K Θ (p * y) (p * y) = K Θ y y := by
  rintro Θ p hp y; rw [Subgroup.mem_bot.1 hp, one_mul]

/-- `GL(2)`, `P(ℚ) = 1`: `k^T(x) = K_G(x,x) − τ̂_{P₀}(H₀(x) − T) K_{P₀}(x,x)`. -/
theorem truncatedKernel_gl2 (K : Set (standardBase 2).support → G₂ → G₂ → ℂ) (T : Fin 2 → ℝ)
    (x : G₂) : truncatedKernel (standardBase 2) H₂ triv₂ K (hK₂ K) hH₂ T x =
      K univ x x - ((standardBase 2).corootConeIndicator ∅ (H₂ x - T) : ℂ) * K ∅ x x := by
  unfold truncatedKernel
  rw [Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h => set_cases_absurd Θ h]
  rw [tsum_quotient_of_le le_rfl, tsum_quotient_of_le le_rfl]
  simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, corootConeIndicator_univ,
    parabolicProjection_empty, compl_empty, compl_univ, ncard_empty, ncard_univ, Nat.card_unique]
  push_cast
  ring

/-- `ℤ/2`, written multiplicatively. -/
abbrev G₁ := Multiplicative (ZMod 2)

instance : MeasurableSpace G₁ := ⊤

instance : MeasurableSingletonClass G₁ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The generator of `ℤ/2`. -/
def g₁ : G₁ := Multiplicative.ofAdd 1

theorem one_ne_g₁ : (1 : G₁) ≠ g₁ := by decide

/-- The symmetric group `S₃`. -/
abbrev G₃ := Equiv.Perm (Fin 3)

instance : MeasurableSpace G₃ := ⊤

instance : MeasurableSingletonClass G₃ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- With no anisotropic classes there is no anisotropic datum; fails if `α` were any class.
Catalogue: nt-def-anisotropic-rational-datum. -/
theorem isEmpty_anisotropicRationalDatum {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M]
    [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    (Mℚ : Set b.support → Subgroup G) (w : P.weylGroup → G) :
    IsEmpty (AnisotropicRationalDatum b Mℚ w fun _ => ∅) :=
  ⟨fun d => Quot.inductionOn d fun p => notMem_empty _ p.2⟩

/-- The `G(ℚ)`-class of `α` is an invariant of the datum `{(P, α)}` (the map to semisimple
classes is well defined). Catalogue: nt-def-anisotropic-rational-datum. -/
theorem conjClasses_eq_of_datum_eq {G : Type*} [Group G] {ι M N : Type*} [AddCommGroup M]
    [Module ℝ M] [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} (b : P.Base)
    (Mℚ : Set b.support → Subgroup G) (w : P.weylGroup → G) (anis : ∀ Θ, Set (ConjClasses (Mℚ Θ)))
    {p q : {p : Σ Θ, ConjClasses (Mℚ Θ) // p.2 ∈ anis p.1}}
    (h : (Quot.mk _ p : AnisotropicRationalDatum b Mℚ w anis) = Quot.mk _ q) :
    ConjClasses.map (Mℚ p.1.1).subtype p.1.2 = ConjClasses.map (Mℚ q.1.1).subtype q.1.2 := by
  have e := Quot.eqvGen_exact h
  clear h
  induction e with
  | rel p q hpq =>
    obtain ⟨t, -, m, hm, m', hm', e⟩ := hpq
    rw [← ConjClasses.mem_carrier_iff_mk_eq.1 hm, ← ConjClasses.mem_carrier_iff_mk_eq.1 hm']
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨w t, e.symm⟩)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `ℤ/2`, no roots, `M_G(ℚ) = G`: the data of the classes `{1}` and `{g}` differ.
Catalogue: nt-def-anisotropic-rational-datum. -/
theorem anisotropicRationalDatum_ne :
    (Quot.mk _ ⟨⟨∅, ConjClasses.mk 1⟩, trivial⟩ : AnisotropicRationalDatum (standardBase 1)
      (fun _ => (⊤ : Subgroup G₁)) (fun _ => 1) fun _ => univ) ≠
      Quot.mk _ ⟨⟨∅, ConjClasses.mk ⟨g₁, Subgroup.mem_top _⟩⟩, trivial⟩ := fun h => by
  have h' : ConjClasses.mk ((1 : (⊤ : Subgroup G₁)) : G₁) = ConjClasses.mk g₁ :=
    conjClasses_eq_of_datum_eq (standardBase 1) (fun _ => (⊤ : Subgroup G₁)) (fun _ => 1)
      (fun _ => univ) h
  exact one_ne_g₁ (isConj_iff_eq.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h'))

open ComplementaryLemmas.LeviFour in
/-- `GL(4)`, `P` of type `(1,1,2)` and `P'` of type `(1,2,1)`: the Weyl element
`(a,b,c,c) ↦ (b,c,c,a)` makes the class of `diag(a₁,a₂,a₃,a₄)` in `M_P` and that of
`diag(a₂,a₃,a₄,a₁)` in `M_{P'}` one datum. Catalogue: nt-def-anisotropic-rational-datum. -/
theorem anisotropicRationalDatum_gl4 (a : Fin 4 → ℂˣ) (anis : ∀ Θ, Set (ConjClasses (levi Θ)))
    (h : ConjClasses.mk ⟨diagonal a, diagonal_mem_levi a _⟩ ∈ anis {β₃})
    (h' : ConjClasses.mk ⟨diagonal fun j => a (j + 1), diagonal_mem_levi _ _⟩ ∈ anis {β₂}) :
    (Quot.mk _ ⟨⟨{β₃}, _⟩, h⟩ : AnisotropicRationalDatum (standardBase 4) levi matrix anis) =
      Quot.mk _ ⟨⟨{β₂}, _⟩, h'⟩ := by
  obtain ⟨t, ht⟩ := exists_perm_eq (finRotate 4)⁻¹
  refine Quot.sound ⟨t, (Submodule.map_symm_eq_iff _).2 (map_vanishing ht), _,
    ConjClasses.mem_carrier_mk, _, ConjClasses.mem_carrier_mk, ?_⟩
  rw [matrix_mul_diagonal, ht]
  exact congrArg diagonal (funext fun j => congrArg a (by fin_cases j <;> rfl))

open ComplementaryLemmas.LeviFour in
/-- So these two classes alone make up one datum. Catalogue: nt-def-anisotropic-rational-datum. -/
theorem subsingleton_anisotropicRationalDatum_gl4 (a : Fin 4 → ℂˣ) :
    Subsingleton (AnisotropicRationalDatum (standardBase 4) levi matrix fun Θ => {α |
      Θ = {β₃} ∧ α = ConjClasses.mk ⟨diagonal a, diagonal_mem_levi _ _⟩ ∨
      Θ = {β₂} ∧ α = ConjClasses.mk ⟨diagonal fun j => a (j + 1), diagonal_mem_levi _ _⟩}) := by
  let anis (Θ : Set (standardBase 4).support) : Set (ConjClasses (levi Θ)) := {α |
    Θ = {β₃} ∧ α = ConjClasses.mk ⟨diagonal a, diagonal_mem_levi _ _⟩ ∨
    Θ = {β₂} ∧ α = ConjClasses.mk ⟨diagonal fun j => a (j + 1), diagonal_mem_levi _ _⟩}
  refine ⟨fun x y => Quot.induction_on₂ x y fun ⟨⟨Θ, α⟩, (hα : α ∈ anis Θ)⟩
    ⟨⟨Θ', α'⟩, (hα' : α' ∈ anis Θ')⟩ => ?_⟩
  rcases id hα with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases id hα' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact anisotropicRationalDatum_gl4 a anis hα hα'
  · exact (anisotropicRationalDatum_gl4 a anis hα' hα).symm
  · rfl

/-- `M_G(ℚ) = G`: the class of `1` is unramified. Catalogue: nt-def-unramified-o-class. -/
theorem isUnramifiedClass_top : IsUnramifiedClass (standardBase 1) (fun _ => (⊤ : Subgroup G₁))
    (fun _ => univ) (ConjClasses.mk 1) :=
  ⟨⟨∅, ConjClasses.mk 1, trivial, 1, ConjClasses.mem_carrier_iff_mk_eq.2 rfl, rfl⟩,
    fun _ _ _ _ _ _ => le_top⟩

/-- `M_P(ℚ) = 1`: the centraliser `G` of `1` is not in `M_P(ℚ)`, so `{1}` is ramified; fails if
the centraliser condition were dropped. Catalogue: nt-def-unramified-o-class. -/
theorem not_isUnramifiedClass_bot : ¬ IsUnramifiedClass (standardBase 1)
    (fun _ => (⊥ : Subgroup G₁)) (fun _ => univ) (ConjClasses.mk 1) := fun h => by
  have hle := h.2 ∅ (ConjClasses.mk 1) trivial 1 (ConjClasses.mem_carrier_iff_mk_eq.2 rfl) rfl
  exact one_ne_g₁ (Subgroup.mem_bot.1
    (hle (Subgroup.mem_centralizer_singleton_iff.2 (mul_comm _ _)))).symm

/-- A class with no anisotropic datum is not unramified; fails if only the centraliser condition
were asked. Catalogue: nt-def-unramified-o-class. -/
theorem not_isUnramifiedClass_of_empty : ¬ IsUnramifiedClass (standardBase 1)
    (fun _ => (⊤ : Subgroup G₁)) (fun _ => ∅) (ConjClasses.mk 1) :=
  fun ⟨⟨_, _, hα, _⟩, _⟩ => notMem_empty _ hα

/-- `K = N = 1`, `H_Q = toAdd`, `ρ = e₁^*`: `f_Q(m) = e^{ρ(H(m))} f(m) = e f(m)` at `H(m) = (1,0)`;
fails for `δ_Q` in place of `δ_Q^{1/2}`. Catalogue: nt-def-harish-chandra-s-descent-map. -/
theorem parabolicDescent_exp (f : G₂ → ℂ) :
    parabolicDescent (fun g : G₂ => Multiplicative.toAdd g)
      (LinearMap.proj 0 : Module.Dual ℝ (Fin 2 → ℝ)) ⊥ ⊥ ⊤ (Measure.dirac 1) (Measure.dirac 1) f
      ⟨Multiplicative.ofAdd ![1, 0], Subgroup.mem_top _⟩ =
        f (Multiplicative.ofAdd ![1, 0]) * (Real.exp 1 : ℂ) := by
  rw [parabolicDescent, integral_dirac, integral_dirac]
  simp

/-- `K = 1`, `dn` the point mass at `g ∈ N_Q(𝔸) = ℤ/2`, `δ = 1`: `f_Q(1) = f(g)`; fails if the
`N_Q(𝔸)`-integral were omitted. Catalogue: nt-def-harish-chandra-s-descent-map. -/
theorem parabolicDescent_unipotent (f : G₁ → ℂ) :
    parabolicDescent (fun _ : G₁ => (0 : ℝ)) 0 ⊥ ⊤ ⊤ (Measure.dirac 1)
      (Measure.dirac ⟨g₁, Subgroup.mem_top _⟩) f 1 = f g₁ := by
  rw [parabolicDescent, integral_dirac, integral_dirac]
  simp

/-- For `Q = G` (`Γ'_G = 1`, `dH` the point mass on `𝔞_G^G = 0`) `f_{G,y} = f_G`; fails for `δ_G`
in place of `δ_G^{1/2}` in `f_G`. Catalogue: nt-con-the-transform-f-fq-y-on-cc-mq-a. -/
theorem weightedParabolicDescent_univ_eq {G : Type*} [Group G] [MeasurableSpace G] {ι M N : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] [MeasurableSpace N]
    [MeasurableSingletonClass N] {P : RootPairing ι ℝ M N} (b : P.Base) (H₀ : G → N) (ρ : M)
    (K Nu MQ : Subgroup G) (dk : Measure K) (dn : Measure Nu) (y : G) (f : G → ℂ) (m : MQ) :
    weightedParabolicDescent b H₀ ρ univ (Measure.dirac 0) K Nu MQ dk dn y f m =
      parabolicDescent (fun g => b.parabolicProjection univ (H₀ g)) (P.toLinearMap ρ) K Nu MQ dk
        dn f m := by
  simp only [weightedParabolicDescent, parabolicDescent, arthurGammaPrime_univ, integral_dirac,
    Complex.ofReal_one, mul_one]

/-- `GL(1)`, `Q = G`, `dH = 2δ₀`: `u'_G = 2`, `f_{G,y}(m) = 2 f(m)`; fails if the weight `u'_Q`
were omitted. Catalogue: nt-con-the-transform-f-fq-y-on-cc-mq-a. -/
theorem weightedParabolicDescent_univ (f : G₁ → ℂ) (y : G₁) (m : (⊤ : Subgroup G₁)) :
    weightedParabolicDescent (standardBase 1) (fun _ => 0) 0 univ
      ((2 : ENNReal) • Measure.dirac (0 : Fin 1 → ℝ)) ⊥ ⊥ ⊤ (Measure.dirac 1) (Measure.dirac 1)
      y f m = 2 * f m := by
  simp only [weightedParabolicDescent, arthurGammaPrime_univ, integral_smul_measure,
    integral_dirac]
  simp [mul_comm]

open Classical in
/-- `M_P(ℚ) = N_P(𝔸) = 1`: `K_{P,o}(x,y) = f(x⁻¹y)` if `1 ∈ o`, else `0`; fails if the sum ran
over all of `M_P(ℚ)`.
Catalogue: nt-def-o-indexed-decomposition-of-the-kernel-and-truncated-kernel. -/
theorem parabolicClassKernel_bot {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (o : Set G) (f : G → ℂ) (x y : G) :
    parabolicClassKernel ⊥ ⊥ (Measure.dirac 1) o f x y =
      if (1 : G) ∈ o then f (x⁻¹ * y) else 0 := by
  unfold parabolicClassKernel
  split_ifs with h
  · rw [tsum_eq_single (⟨1, h⟩ : {γ : (⊥ : Subgroup G) // (γ : G) ∈ o})
        fun γ hγ => absurd (Subtype.ext (Subsingleton.elim _ _)) hγ,
      integral_dirac]
    simp
  · have : IsEmpty {γ : (⊥ : Subgroup G) // (γ : G) ∈ o} :=
      ⟨fun γ => h ((Subgroup.mem_bot.1 γ.1.2) ▸ γ.2)⟩
    exact tsum_empty

/-- `K_{G,o}(x,x) = 1` for `o = {1}`, `f = 1`, `G = ℤ/2`, `M(ℚ) = N = 1`.
Catalogue: nt-def-o-indexed-decomposition-of-the-kernel-and-truncated-kernel. -/
theorem parabolicClassKernel_one (x : G₁) :
    parabolicClassKernel ⊥ ⊥ (Measure.dirac 1) {1} (fun _ => 1) x x = 1 := by
  rw [parabolicClassKernel_bot, if_pos (mem_singleton _)]

/-- `GL(2)`, `o = {1}`, `f = 1`, below `T` (`H₀(x) − T = (−1, 0)`): `k_o^T(x) = 1`; fails for
`τ̂_P(H_P(x) + T)`. Catalogue: nt-def-o-indexed-decomposition-of-the-kernel-and-truncated-kernel. -/
theorem classTruncatedKernel_gl2_below :
    classTruncatedKernel (standardBase 2) H₂ triv₂ triv₂ triv₂ {1} (fun _ => 1)
      (fun _ => Measure.dirac 1) (hK₂ _) hH₂ ![2, 0] (Multiplicative.ofAdd ![1, 0]) = 1 := by
  rw [classTruncatedKernel, truncatedKernel_gl2, corootInd_empty_gl2, if_neg (by simp [H₂])]
  simp [parabolicClassKernel_bot]

/-- Above `T` (`H₀(x) − T = (1, 0)`): `k_o^T(x) = 1 − 1 = 0`.
Catalogue: nt-def-o-indexed-decomposition-of-the-kernel-and-truncated-kernel. -/
theorem classTruncatedKernel_gl2_above :
    classTruncatedKernel (standardBase 2) H₂ triv₂ triv₂ triv₂ {1} (fun _ => 1)
      (fun _ => Measure.dirac 1) (hK₂ _) hH₂ ![2, 0] (Multiplicative.ofAdd ![3, 0]) = 0 := by
  rw [classTruncatedKernel, truncatedKernel_gl2, corootInd_empty_gl2,
    if_pos (by simp [H₂]; norm_num)]
  simp [parabolicClassKernel_bot]

/-- `J_o^T(f) = 1` for `dx` the point mass below `T`.
Catalogue: nt-def-the-o-component-distribution-jo-f. -/
theorem classTruncatedDistribution_gl2_below :
    classTruncatedDistribution (standardBase 2) H₂ triv₂ triv₂ triv₂ {1} (fun _ => 1)
      (fun _ => Measure.dirac 1) (Measure.dirac (Multiplicative.ofAdd ![1, 0])) (hK₂ _) hH₂
      ![2, 0] = 1 := by
  rw [classTruncatedDistribution, integral_dirac, classTruncatedKernel_gl2_below]

/-- `J_o^T(f) = 0` for `dx` the point mass above `T`; fails for the untruncated `∫ K_o(x,x) dx`.
Catalogue: nt-def-the-o-component-distribution-jo-f. -/
theorem classTruncatedDistribution_gl2_above :
    classTruncatedDistribution (standardBase 2) H₂ triv₂ triv₂ triv₂ {1} (fun _ => 1)
      (fun _ => Measure.dirac 1) (Measure.dirac (Multiplicative.ofAdd ![3, 0])) (hK₂ _) hH₂
      ![2, 0] = 0 := by
  rw [classTruncatedDistribution, integral_dirac, classTruncatedKernel_gl2_above]

open Classical in
/-- `M_P(ℚ) = N_P(𝔸) = N_P(ℚ) = 1`: `K̃_{P,o}(x,y) = f(x⁻¹y)` if `1 ∈ o`, else `0` (`= K_{P,o}`).
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedParabolicClassKernel_bot {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (s : G → G) (o : Set G) (f : G → ℂ) (hf) (x y : G) :
    modifiedParabolicClassKernel ⊥ ⊥ ⊥ s (fun _ => Measure.dirac 1) o f hf x y =
      if (1 : G) ∈ o then f (x⁻¹ * y) else 0 := by
  unfold modifiedParabolicClassKernel
  split_ifs with h
  · rw [tsum_eq_single (⟨1, h⟩ : {γ : (⊥ : Subgroup G) // (γ : G) ∈ o})
        fun γ hγ => absurd (Subtype.ext (Subsingleton.elim _ _)) hγ,
      tsum_quotient_of_le bot_le]
    simp only [Quotient.lift_mk]
    rw [restrict_dirac, if_pos, integral_dirac]
    · simp
    · exact Commute.one_left _
  · have : IsEmpty {γ : (⊥ : Subgroup G) // (γ : G) ∈ o} :=
      ⟨fun γ => h ((Subgroup.mem_bot.1 γ.1.2) ▸ γ.2)⟩
    exact tsum_empty

/-- The summand is invariant for constant `f`. -/
theorem hasInvariantSummand_const {G : Type*} [Group G] [MeasurableSpace G] {Nu Γ Nℚ : Subgroup G}
    {s : G → G} {dn : G → Measure Nu} {o : Set G} {c : ℂ} :
    ComplementaryLemmas.ModifiedKernel.HasInvariantSummand Nu Γ Nℚ s dn o fun _ => c :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- `K̃_{G,o}(x,x) = 1` for `o = {1}`, `f = 1`, `G = ℤ/2`.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedParabolicClassKernel_one (x : G₁) :
    modifiedParabolicClassKernel ⊥ ⊥ ⊥ id (fun _ => Measure.dirac 1) {1} (fun _ => 1)
      hasInvariantSummand_const x x = 1 := by
  rw [modifiedParabolicClassKernel_bot, if_pos (mem_singleton _)]

/-- `S₃`, `o = {(0 1)}`, `N_P(𝔸) = S₃` with `dn` the point mass at `(1 2)`, which does not commute
with `γ_s = (0 1)`: the integral over `N_P(𝔸)_{γ_s}` vanishes, `K̃ = 0`; fails for the integral
over all of `N_P(𝔸)`.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedParabolicClassKernel_noncentral :
    modifiedParabolicClassKernel ⊤ ⊤ ⊥ id
      (fun _ => Measure.dirac ⟨Equiv.swap (1 : Fin 3) 2, Subgroup.mem_top _⟩)
      {Equiv.swap (0 : Fin 3) 1} (fun _ => 1)
      hasInvariantSummand_const 1 1 = 0 := by
  classical
  unfold modifiedParabolicClassKernel
  refine (tsum_congr fun γ => ?_).trans tsum_zero
  rw [tsum_quotient_of_le bot_le]
  simp only [Quotient.lift_mk]
  have hγ : ((γ.1 : G₃)) = Equiv.swap 0 1 := γ.2
  rw [restrict_dirac, if_neg, integral_zero_measure]
  intro hc
  have hc' : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 1 * Equiv.swap 1 2 := by
    rw [← hγ]; exact hc
  exact absurd hc' (by decide)

/-- `GL(2)`, `o = {1}`, `f = 1`, below `T`: `k̃_o^T(x) = 1`; fails for `τ̂_P(H_P(x) + T)`.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedClassTruncatedKernel_gl2_below :
    modifiedClassTruncatedKernel (standardBase 2) H₂ triv₂ triv₂ triv₂ {1} (fun _ => 1) triv₂ id
      (fun _ _ => Measure.dirac 1) (fun _ => hasInvariantSummand_const)
      (hK₂ _) hH₂ ![2, 0] (Multiplicative.ofAdd ![1, 0]) = 1 := by
  rw [modifiedClassTruncatedKernel, truncatedKernel_gl2, corootInd_empty_gl2,
    if_neg (by simp [H₂])]
  simp [modifiedParabolicClassKernel_bot]

section Invariance

open ComplementaryLemmas.ModifiedKernel

/-- No condition on `f`: if `N_P(ℚ) ⊆ N_P(𝔸)`, each `γ ∈ M_P(ℚ) ∩ o` normalises `N_P(𝔸)` and
commutes with `γ_s`, and the measure on `N_P(𝔸)_{γ_s}` is invariant under translations from both
sides, then the summand of `K̃_{P,o}` depends only on the class of `η`, for every `f`.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem hasInvariantSummand {G : Type*} [Group G] [MeasurableSpace G] {Nu Γ Nℚ : Subgroup G}
    [MeasurableMul Nu] (hle : Nℚ ≤ Nu) {s : G → G} {dn : G → Measure Nu} {o : Set G}
    (hs : ∀ γ ∈ Γ, γ ∈ o → Commute γ (s γ)) (hΓ : ∀ γ ∈ Γ, γ ∈ o → ∀ n ∈ Nu, γ⁻¹ * n * γ ∈ Nu)
    (hdn : ∀ γ ∈ Γ, γ ∈ o → ∀ a : Nu, Commute (a : G) (s γ) →
      ((dn (s γ)).restrict {n | Commute (n : G) (s γ)}).map (a * ·) =
          (dn (s γ)).restrict {n | Commute (n : G) (s γ)} ∧
        ((dn (s γ)).restrict {n | Commute (n : G) (s γ)}).map (· * a) =
          (dn (s γ)).restrict {n | Commute (n : G) (s γ)}) (f : G → ℂ) :
    HasInvariantSummand Nu Γ Nℚ s dn o f := fun γ hγ ho x y c η hc =>
  integral_mul_left hle (hs γ hγ ho) (hΓ γ hγ ho) (fun a ha => (hdn γ hγ ho a ha).1)
    (fun a ha => (hdn γ hγ ho a ha).2) f x y c η hc

/-- Any representatives `r` of `N_P(ℚ)_{γ_s}\N_P(ℚ)` give the kernel.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedParabolicClassKernel_eq_tsum {G : Type*} [Group G] [MeasurableSpace G]
    {Nu Γ Nℚ : Subgroup G} {s : G → G} {dn : G → Measure Nu} {o : Set G} {f : G → ℂ}
    (hf : HasInvariantSummand Nu Γ Nℚ s dn o f)
    (r : ∀ γ : {γ : Γ // (γ : G) ∈ o}, Quotient (QuotientGroup.rightRel
      ((Subgroup.centralizer {s γ.1}).subgroupOf Nℚ)) → Nℚ)
    (hr : ∀ γ q, Quotient.mk _ (r γ q) = q) (x y : G) :
    modifiedParabolicClassKernel Nu Γ Nℚ s dn o f hf x y =
      ∑' γ : {γ : Γ // (γ : G) ∈ o}, ∑' q, ∫ n : Nu, f (x⁻¹ * (r γ q : G)⁻¹ * γ.1 * n * r γ q * y)
        ∂(dn (s γ.1)).restrict {n | Commute (n : G) (s γ.1)} := by
  refine tsum_congr fun γ => tsum_congr fun q => ?_
  conv_lhs => rw [← hr γ q]
  rfl

/-- On a unipotent class, where `γ_s = 1`, the modified kernel is the kernel `K_{P,o}`.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedParabolicClassKernel_unipotent {G : Type*} [Group G] [MeasurableSpace G]
    {Nu Γ Nℚ : Subgroup G} {dn : G → Measure Nu} {o : Set G} {f : G → ℂ}
    (hf : HasInvariantSummand Nu Γ Nℚ (fun _ => 1) dn o f) (x y : G) :
    modifiedParabolicClassKernel Nu Γ Nℚ (fun _ => 1) dn o f hf x y =
      parabolicClassKernel Nu Γ (dn 1) o f x y := by
  refine tsum_congr fun γ => ?_
  have hc (S : Subgroup G) : S ≤ Subgroup.centralizer {1} := fun _ _ =>
    Subgroup.mem_centralizer_singleton_iff.2 (Commute.one_right _)
  have hu : {n : Nu | Commute (n : G) 1} = univ := eq_univ_of_forall fun _ => Commute.one_right _
  rw [tsum_quotient_of_le (hc Nℚ), Quotient.lift_mk, hu, Measure.restrict_univ]
  simp only [OneMemClass.coe_one, inv_one, mul_one]

end Invariance

section GLTwo

open ComplementaryLemmas.ModifiedKernel Matrix

variable {k A : Type*} [Field k] [CommRing A] [Nontrivial A] [Algebra k A] [TopologicalSpace A]
  [IsTopologicalRing A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace (GL (Fin 2) A)] [BorelSpace (GL (Fin 2) A)]

/-- For the unipotent class of `GL(2)` the summand of `K̃_{P,o}` is invariant, for every standard
parabolic subgroup `P` and every `f`. -/
theorem hasInvariantSummand_gl2 (ν : Measure A) [ν.IsAddLeftInvariant]
    (Θ : Set (standardBase 2).support) (f : GL (Fin 2) A → ℂ) :
    HasInvariantSummand (standardUnipotentRadical (blocks Θ) A)
      (points k A (standardLevi (blocks Θ) k)) (points k A (standardUnipotentRadical (blocks Θ) k))
      (fun _ => 1) (fun _ => haar ν Θ) (unipotentClass k A) f := by
  refine hasInvariantSummand (points_radical_le Θ) (fun _ _ _ => Commute.one_right _)
    (fun γ hγ ho n hn => ?_) (fun γ _ _ a _ => ?_) f
  · rcases eq_or_ne Θ ∅ with rfl | hΘ
    · rw [eq_one_of_mem_levi hγ ho]
      simpa using hn
    · rw [eq_one_of_mem_standardUnipotentRadical hΘ hn]
      simp
  · have h : {n : standardUnipotentRadical (blocks Θ) A | Commute (n : GL (Fin 2) A) 1} = univ :=
      eq_univ_of_forall fun _ => Commute.one_right _
    rw [h, Measure.restrict_univ]
    exact map_haar ν Θ a

/-- The Levi subgroup of the Borel subgroup of `GL(2)` meets the unipotent class in `1` alone, and
the kernel is the integral of `f(x⁻¹ny)` over `N_P(𝔸)`. -/
theorem parabolicClassKernel_borel (ν : Measure A) (f : GL (Fin 2) A → ℂ) (x y : GL (Fin 2) A) :
    parabolicClassKernel (standardUnipotentRadical (blocks ∅) A)
      (points k A (standardLevi (blocks ∅) k)) (haar ν ∅) (unipotentClass k A) f x y =
        ∫ a, f (x⁻¹ * upperRightHom a * y) ∂ν := by
  let γ₁ : {γ : points k A (standardLevi (blocks ∅) k) // (γ : GL (Fin 2) A) ∈ unipotentClass k A} :=
    ⟨1, one_mem_unipotentClass⟩
  rw [parabolicClassKernel, tsum_eq_single γ₁ fun γ hγ =>
    absurd (Subtype.ext (Subtype.ext (eq_one_of_mem_levi γ.1.2 γ.2))) hγ]
  exact (integral_haar_empty ν fun n => f (x⁻¹ * 1 * n * y)).trans (by simp only [mul_one])

/-- The unipotent class of `GL(2)`: for every `f` the kernel `K̃_{P,o}` of the Borel subgroup `P`
exists, and it is the integral of `f(x⁻¹ny)` over `N_P(𝔸)`. It fails if the invariance under
`η ↦ cη` is asked for all of the class, also outside `M_P(ℚ)`.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedParabolicClassKernel_borel (ν : Measure A) [ν.IsAddLeftInvariant]
    (f : GL (Fin 2) A → ℂ) : ∃ hf, ∀ x y,
      modifiedParabolicClassKernel (standardUnipotentRadical (blocks ∅) A)
        (points k A (standardLevi (blocks ∅) k)) (points k A (standardUnipotentRadical (blocks ∅) k))
        (fun _ => 1) (fun _ => haar ν ∅) (unipotentClass k A) f hf x y =
          ∫ a, f (x⁻¹ * upperRightHom a * y) ∂ν :=
  ⟨hasInvariantSummand_gl2 ν ∅ f, fun x y =>
    (modifiedParabolicClassKernel_unipotent _ x y).trans (parabolicClassKernel_borel ν f x y)⟩

omit [Nontrivial A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [BorelSpace A]
  [BorelSpace (GL (Fin 2) A)] in
/-- For `P = GL(2)` the kernel of the unipotent class is the sum of `f(x⁻¹γy)` over the class. -/
theorem parabolicClassKernel_gl2 (ν : Measure A) {Θ : Set (standardBase 2).support} (hΘ : Θ ≠ ∅)
    (f : GL (Fin 2) A → ℂ) (x y : GL (Fin 2) A) :
    parabolicClassKernel (standardUnipotentRadical (blocks Θ) A)
      (points k A (standardLevi (blocks Θ) k)) (haar ν Θ) (unipotentClass k A) f x y =
        ∑' γ : unipotentClass k A, f (x⁻¹ * γ * y) := by
  let e : {γ : points k A (standardLevi (blocks Θ) k) // (γ : GL (Fin 2) A) ∈ unipotentClass k A} ≃
      unipotentClass k A :=
    { toFun := fun γ => ⟨γ.1, γ.2⟩
      invFun := fun γ => ⟨⟨γ, Subgroup.map_mono (fun g _ => mem_standardLevi hΘ g) γ.2.1⟩, γ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun γ => (integral_haar ν hΘ fun n => f (x⁻¹ * γ.1 * n * y)).trans ?_
  rw [mul_one]
  rfl

/-- `K̃_{P,o}(px,px) = K̃_{P,o}(x,x)` for `p ∈ P(ℚ)` and the unipotent class of `GL(2)`, if the
measure on `𝔸` is invariant under multiplication by `ℚˣ` (the product formula). -/
theorem parabolicClassKernel_gl2_mul (ν : Measure A) (hν : ∀ q : kˣ, ν.map (algebraMap k A q * ·) = ν)
    (Θ : Set (standardBase 2).support) (f : GL (Fin 2) A → ℂ) {p : GL (Fin 2) A}
    (hp : p ∈ points k A (standardParabolic (blocks Θ) k)) (x : GL (Fin 2) A) :
    parabolicClassKernel (standardUnipotentRadical (blocks Θ) A)
      (points k A (standardLevi (blocks Θ) k)) (haar ν Θ) (unipotentClass k A) f (p * x) (p * x) =
    parabolicClassKernel (standardUnipotentRadical (blocks Θ) A)
      (points k A (standardLevi (blocks Θ) k)) (haar ν Θ) (unipotentClass k A) f x x := by
  rcases eq_or_ne Θ ∅ with rfl | hΘ
  · obtain ⟨g, hg, rfl⟩ := hp
    have h10 := mem_standardParabolic_empty.1 hg
    have hdet : g 0 0 * g 1 1 ≠ 0 := by
      have h := g.det_ne_zero
      rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at h
    rw [parabolicClassKernel_borel, parabolicClassKernel_borel]
    refine integral_borel ν (α := Units.map (algebraMap k A) (Units.mk0 _ (left_ne_zero_of_mul hdet)))
      (δ := Units.map (algebraMap k A) (Units.mk0 _ (right_ne_zero_of_mul hdet))) rfl rfl ?_ ?_ f x x
    · exact (congrArg (algebraMap k A) h10).trans (map_zero _)
    · rw [← map_inv, ← map_mul]
      exact hν _
  · have hp' := Subgroup.map_mono le_top hp
    let e : unipotentClass k A ≃ unipotentClass k A :=
      { toFun := fun γ => ⟨p * γ * p⁻¹, (conj_mem_unipotentClass hp').2 γ.2⟩
        invFun := fun γ => ⟨p⁻¹ * γ * p, by
          simpa using (conj_mem_unipotentClass (inv_mem hp')).2 γ.2⟩
        left_inv := fun γ => Subtype.ext (by simp [mul_assoc])
        right_inv := fun γ => Subtype.ext (by simp [mul_assoc]) }
    rw [parabolicClassKernel_gl2 ν hΘ, parabolicClassKernel_gl2 ν hΘ, ← e.tsum_eq]
    refine tsum_congr fun γ => congrArg f ?_
    change (p * x)⁻¹ * (p * γ * p⁻¹) * (p * x) = _
    group

/-- The unipotent class of `GL(2)`, for every `f`: `k̃_o^T(x)` is the sum of `f(x⁻¹γx)` over the class
minus the sum over `δ ∈ P₀(ℚ)\G(ℚ)` with `α(H₀(δx)) > α(T)` of the integral of `f(x⁻¹δ⁻¹nδx)` over
`N_{P₀}(𝔸)` (`r` chooses representatives). It fails if the invariance under `η ↦ cη` is asked for
all of the class, also outside `M_P(ℚ)`.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedClassTruncatedKernel_gl2 (ν : Measure A) [ν.IsAddLeftInvariant]
    (hν : ∀ q : kˣ, ν.map (algebraMap k A q * ·) = ν) (H₀ : GL (Fin 2) A → Fin 2 → ℝ)
    (hH : ∀ Θ, ∀ p ∈ points k A (standardParabolic (blocks Θ) k), ∀ y,
      (standardBase 2).parabolicProjection Θ (H₀ (p * y)) =
        (standardBase 2).parabolicProjection Θ (H₀ y))
    (r : Quotient (QuotientGroup.rightRel ((points k A (standardParabolic (blocks ∅) k)).subgroupOf
      (points k A (standardParabolic (blocks univ) k)))) →
        points k A (standardParabolic (blocks univ) k)) (hr : ∀ δ, Quotient.mk _ (r δ) = δ)
    (f : GL (Fin 2) A → ℂ) : ∃ hf hK, ∀ T x,
      modifiedClassTruncatedKernel (standardBase 2) H₀
        (fun Θ => points k A (standardParabolic (blocks Θ) k))
        (fun Θ => points k A (standardLevi (blocks Θ) k))
        (fun Θ => standardUnipotentRadical (blocks Θ) A) (unipotentClass k A) f
        (fun Θ => points k A (standardUnipotentRadical (blocks Θ) k)) (fun _ => 1)
        (fun Θ _ => haar ν Θ) hf hK hH T x =
          ∑' γ : unipotentClass k A, f (x⁻¹ * γ * x) -
            ∑' δ, if T 0 - T 1 < H₀ (r δ * x) 0 - H₀ (r δ * x) 1 then
              ∫ a, f ((r δ * x)⁻¹ * upperRightHom a * (r δ * x)) ∂ν else 0 := by
  refine ⟨fun Θ => hasInvariantSummand_gl2 ν Θ f, fun Θ p hp y => ?_, fun T x => ?_⟩
  · rw [modifiedParabolicClassKernel_unipotent, modifiedParabolicClassKernel_unipotent]
    exact parabolicClassKernel_gl2_mul ν hν Θ f hp y
  · have hne : (univ : Set (standardBase 2).support) ≠ ∅ := empty_ne_univ.symm
    rw [modifiedClassTruncatedKernel, truncatedKernel,
      Fintype.sum_eq_add ∅ univ empty_ne_univ fun Θ h => set_cases_absurd Θ h, add_comm,
      sub_eq_add_neg]
    congr 1
    · rw [tsum_quotient_of_le le_rfl]
      simp only [Quotient.lift_mk, OneMemClass.coe_one, one_mul, corootConeIndicator_univ,
        compl_univ, ncard_empty, pow_zero]
      rw [modifiedParabolicClassKernel_unipotent, parabolicClassKernel_gl2 ν hne]
      push_cast
      exact mul_one _
    · rw [compl_empty, ncard_univ, Nat.card_unique, pow_one, neg_one_mul]
      refine congrArg Neg.neg (tsum_congr fun δ => ?_)
      conv_lhs => rw [← hr δ]
      rw [Quotient.lift_mk, modifiedParabolicClassKernel_unipotent, parabolicClassKernel_borel,
        corootInd_empty_gl2, parabolicProjection_empty]
      have h : 0 < (H₀ (r δ * x) - T) 0 - (H₀ (r δ * x) - T) 1 ↔
          T 0 - T 1 < H₀ (r δ * x) 0 - H₀ (r δ * x) 1 := by
        rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, sub_pos]
      simp only [h]
      split_ifs <;> simp

end GLTwo

section Adeles

open ComplementaryLemmas.ModifiedKernel IsDedekindDomain NumberField RatIwasawaPrep

attribute [local instance] ratAdeleMeasurableSpace ratAdelicGLMeasurableSpace

/-- The product formula: multiplication by `q ∈ ℚˣ` preserves the Haar measure of `𝔸_ℚ`. -/
theorem map_mul_ratAdeleSelfDualMeasure (q : ℚˣ) :
    ratAdeleSelfDualMeasure.map (algebraMap ℚ (AdeleRing ℤ ℚ) q * ·) = ratAdeleSelfDualMeasure := by
  obtain ⟨D, hD, h1⟩ := ratAdeleSelfDualMeasure_quotient
  have : Countable (algebraMap ℚ (AdeleRing ℤ ℚ)).range.toAddSubgroup :=
    (algebraMap ℚ (AdeleRing ℤ ℚ)).rangeRestrict_surjective.countable
  refine map_mul_eq _ hD (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top)
    (Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom q) fun a => ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine ⟨(q⁻¹ : ℚˣ) * b, ?_⟩
    rw [map_mul, hb, ← mul_assoc]
    exact (congrArg (· * a) ((map_mul _ _ _).symm.trans ((congrArg _ q.inv_mul).trans
      (map_one _)))).trans (one_mul a)
  · rintro ⟨b, rfl⟩
    exact ⟨q * b, map_mul _ _ _⟩

/-- `GL(2)` over `ℚ`, the unipotent class, every `f` on `GL(2, 𝔸)` and every height map `H₀`:
`k̃_o^T(x)` is the sum of `f(x⁻¹γx)` over the class minus the sum over `δ ∈ P₀(ℚ)\G(ℚ)` with
`α(H₀(δx)) > α(T)` of the integral of `f(x⁻¹δ⁻¹nδx)` over `N_{P₀}(𝔸)`.
Catalogue: nt-con-the-modified-kernel-k-p-o-and-modified-truncated-kernel-k-ot. -/
theorem modifiedClassTruncatedKernel_adeles (H₀ : GL (Fin 2) (AdeleRing ℤ ℚ) → Fin 2 → ℝ)
    (hH : ∀ Θ, ∀ p ∈ points ℚ (AdeleRing ℤ ℚ) (standardParabolic (blocks Θ) ℚ), ∀ y,
      (standardBase 2).parabolicProjection Θ (H₀ (p * y)) =
        (standardBase 2).parabolicProjection Θ (H₀ y)) (f : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ) :
    ∃ hf hK, ∀ T x,
      modifiedClassTruncatedKernel (standardBase 2) H₀
        (fun Θ => points ℚ (AdeleRing ℤ ℚ) (standardParabolic (blocks Θ) ℚ))
        (fun Θ => points ℚ (AdeleRing ℤ ℚ) (standardLevi (blocks Θ) ℚ))
        (fun Θ => standardUnipotentRadical (blocks Θ) (AdeleRing ℤ ℚ))
        (unipotentClass ℚ (AdeleRing ℤ ℚ)) f
        (fun Θ => points ℚ (AdeleRing ℤ ℚ) (standardUnipotentRadical (blocks Θ) ℚ)) (fun _ => 1)
        (fun Θ _ => haar ratAdeleSelfDualMeasure Θ) hf hK hH T x =
          ∑' γ : unipotentClass ℚ (AdeleRing ℤ ℚ), f (x⁻¹ * γ * x) -
            ∑' δ : Quotient (QuotientGroup.rightRel ((points ℚ (AdeleRing ℤ ℚ)
                (standardParabolic (blocks ∅) ℚ)).subgroupOf (points ℚ (AdeleRing ℤ ℚ)
                  (standardParabolic (blocks univ) ℚ)))),
              if T 0 - T 1 < H₀ (δ.out * x) 0 - H₀ (δ.out * x) 1 then
                ∫ a, f ((δ.out * x)⁻¹ * upperRightHom a * (δ.out * x)) ∂ratAdeleSelfDualMeasure
              else 0 := by
  have : Nontrivial (InfiniteAdeleRing ℚ) := infiniteAdeleHomeomorphReal.toEquiv.nontrivial
  have : Nontrivial (AdeleRing ℤ ℚ) :=
    inferInstanceAs (Nontrivial (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ))
  exact modifiedClassTruncatedKernel_gl2 ratAdeleSelfDualMeasure map_mul_ratAdeleSelfDualMeasure
    H₀ hH Quotient.out Quotient.out_eq f

end Adeles

end GeometricExpansionSanity
