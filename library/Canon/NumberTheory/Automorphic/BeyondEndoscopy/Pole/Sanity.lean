import Canon.NumberTheory.Automorphic.BeyondEndoscopy.Pole
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Int.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.Calculus.LogDeriv
import Canon.RepresentationTheory.Endoscopy.SpectralTransfer.Sanity

noncomputable section

open Filter Topology IsDedekindDomain TraceFormula LanglandsDual
open scoped NNReal Classical

namespace BeyondEndoscopyPoleSanity

/-- The place `(2)` of `ℤ`. -/
def place2 : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {2}
  isPrime := (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero

/-- `ᴸG = 1 ⋊ ℂˣ` acting on `ℂ` through `x ↦ x.right ∈ ℂˣ`. -/
abbrev LGc := (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) ⋊[1] ℂˣ

/-- The character `x ↦ x.right` of `1 ⋊ ℂˣ`, on `ℂ`. -/
def rightChar : Representation ℂ LGc ℂ :=
  (Algebra.lmul ℂ ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp SemidirectProduct.rightHom)

/-- `1 ⋊ 2 ∈ 1 ⋊ ℂˣ`: at one place with `q = 2`, `r(x2) = 2 = q` and `L(s) = (1 - 2^{1-s})⁻¹`. -/
def x2 : LGc := SemidirectProduct.inr (Units.mk0 2 two_ne_zero)

/-- `Ĝ = GL₁(ℂ)`. -/
abbrev GL1 : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ) := ⊤

/-- The identity L-homomorphism of `ᴸG = GL₁(ℂ) ⋊ 1`. -/
def idL : Endoscopy.LHomomorphism (1 : Unit →* MulAut GL1) (1 : Unit →* MulAut GL1) where
  toHom := MonoidHom.id _
  right_toHom _ := rfl
  continuous_toHom := continuous_id.congr fun _ => rfl
  isRegular := ⟨fun i j => MvPolynomial.X (some (i, j)), fun h i j => by simp⟩

/-- The trivial `ᴸG = 1 ⋊ 1`. -/
abbrev LG0 := (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) ⋊[(1 : Unit →* MulAut
  (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)))] Unit

/-- The germ of the class of `1` at the places of `ℤ`. -/
def c0 : Germ (cofinite : Filter (HeightOneSpectrum ℤ)) (ConjClasses LG0) :=
  ((fun _ => ConjClasses.mk 1 : HeightOneSpectrum ℤ → ConjClasses LG0) : Germ _ _)

/-- `S_c = id` for `c = c0` at `t = 0`, `0` otherwise. -/
def Sc0 (t : ℝ≥0) (c : Germ (cofinite : Filter (HeightOneSpectrum ℤ)) (ConjClasses LG0)) :
    Module.Dual ℂ ℂ :=
  if t = 0 ∧ c = c0 then LinearMap.id else 0

/-- `χ₄` as a Dirichlet character mod `4` over `ℂ`. -/
def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- `ᴸG̃' = 1 ⋊ ℤˣ`, `ℤˣ ≅ Gal(ℚ(i)/ℚ)`. -/
abbrev LGi := (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) ⋊[1] ℤˣ

/-- The odd primes: the places of `ℚ` unramified in `ℚ(i)`. -/
abbrev OddPrimes : Set Nat.Primes := {p | (p : ℕ) ≠ 2}

/-- `Frob_p ∈ Gal(ℚ(i)/ℚ) = ℤˣ`: `1` for `p ≡ 1 mod 4`, `-1` otherwise. -/
def frobI (p : Nat.Primes) : LGi := SemidirectProduct.inr (if (p : ℕ) % 4 = 1 then 1 else -1)

/-- `ᴸ1 = 1 ⋊ ℤ → GL₂(ℂ) ⋊ ℤ`, `x ↦ (1, x.right)`. -/
def trivGL2 : Endoscopy.LHomomorphism
    (1 : Endoscopy.SpectralTransferSanity.Z →* MulAut Endoscopy.SpectralTransferSanity.GL2hat)
    (1 : Endoscopy.SpectralTransferSanity.Z →*
      MulAut (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ))) where
  toHom := SemidirectProduct.inr.comp SemidirectProduct.rightHom
  right_toHom _ := by simp
  continuous_toHom := ((continuous_const :
    Continuous fun _ : _ × Endoscopy.SpectralTransferSanity.Z =>
      (1 : Endoscopy.SpectralTransferSanity.GL2hat)).prodMk continuous_snd).congr fun x => by simp
  isRegular := ⟨fun i j => MvPolynomial.C (if i = j then 1 else 0),
    fun h i j => by simp [Matrix.one_apply]⟩

/-- `ᴸG̃' = 1 ⋊ ℝ`, `ℝ = Multiplicative ℝ` the image of `W_ℚ` under `log ‖·‖`. -/
abbrev LGr := (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) ⋊[1] Multiplicative ℝ

/-- `c_p = 1 ⋊ log p ∈ 1 ⋊ ℝ`: the image of `Frob_p`, with `‖Frob_p‖⁻¹ = p`. -/
def frobR (p : Nat.Primes) : LGr :=
  SemidirectProduct.inr (Multiplicative.ofAdd (Real.log ((p : ℕ) : ℝ)))

/-- The unbounded continuous character `‖·‖⁻¹ : x ↦ e^{x.right}` of `1 ⋊ ℝ`, on `ℂ`. -/
def normChar : Representation ℂ LGr ℂ where
  toFun x := Complex.exp (Multiplicative.toAdd x.right : ℝ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Complex.exp_add, mul_comm]

theorem int_ideal_eq_span_card (I : Ideal ℤ) :
    I = Ideal.span {((Nat.card (ℤ ⧸ I) : ℕ) : ℤ)} := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  replace hg : I = Ideal.span {g} := hg
  subst hg
  rw [Nat.card_congr (Int.quotientSpanEquivZMod g).toEquiv, Nat.card_zmod, Int.span_natAbs]

theorem card_place2 : Nat.card (ℤ ⧸ place2.asIdeal) = 2 := by
  change Nat.card (ℤ ⧸ Ideal.span {((2 : ℕ) : ℤ)}) = 2
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv, Nat.card_zmod]

theorem card_quot_ge_two (v : HeightOneSpectrum ℤ) (hv : Finite (ℤ ⧸ v.asIdeal)) :
    2 ≤ Nat.card (ℤ ⧸ v.asIdeal) := by
  have := Ideal.Quotient.nontrivial_iff.2 v.isPrime.ne_top
  exact Finite.one_lt_card

theorem place_eq_of_card (u v : HeightOneSpectrum ℤ)
    (h : Nat.card (ℤ ⧸ u.asIdeal) = Nat.card (ℤ ⧸ v.asIdeal)) : u = v :=
  HeightOneSpectrum.ext (by
    rw [int_ideal_eq_span_card u.asIdeal, int_ideal_eq_span_card v.asIdeal, h])

theorem places_le_finite (N : ℕ) : {v : HeightOneSpectrum ℤ | v ∈ (∅ : Set (HeightOneSpectrum ℤ))ᶜ ∧
    Finite (ℤ ⧸ v.asIdeal) ∧ (Nat.card (ℤ ⧸ v.asIdeal) : ℝ) ≤ N}.Finite := by
  refine Set.Finite.of_finite_image (f := fun v : HeightOneSpectrum ℤ => Nat.card (ℤ ⧸ v.asIdeal))
    ((Set.finite_Iic N).subset ?_) (fun u _ v _ h => place_eq_of_card u v h)
  rintro _ ⟨v, ⟨-, -, hv⟩, rfl⟩
  exact Set.mem_Iic.2 (by exact_mod_cast hv)

theorem place2_mem (N : ℕ) (hN : 2 ≤ N) : place2 ∈ {v : HeightOneSpectrum ℤ |
    v ∈ (∅ : Set (HeightOneSpectrum ℤ))ᶜ ∧ Finite (ℤ ⧸ v.asIdeal) ∧
      (Nat.card (ℤ ⧸ v.asIdeal) : ℝ) ≤ N} :=
  ⟨by simp, Nat.finite_of_card_ne_zero (by rw [card_place2]; norm_num),
    by rw [card_place2]; exact_mod_cast hN⟩

theorem places_le_two : {v : HeightOneSpectrum ℤ | v ∈ (∅ : Set (HeightOneSpectrum ℤ))ᶜ ∧
    Finite (ℤ ⧸ v.asIdeal) ∧ (Nat.card (ℤ ⧸ v.asIdeal) : ℝ) ≤ (2 : ℕ)} = {place2} := by
  ext v
  refine ⟨fun ⟨_, hf, hle⟩ => ?_, fun h => h ▸ place2_mem 2 le_rfl⟩
  have h2 := card_quot_ge_two v hf
  have hle' : Nat.card (ℤ ⧸ v.asIdeal) ≤ 2 := by exact_mod_cast hle
  exact place_eq_of_card v place2 ((le_antisymm hle' h2).trans card_place2.symm)

theorem finsum_places_const (N : ℕ) (g : HeightOneSpectrum ℤ → ℂ) (a : ℂ) (hg : ∀ v, g v = a) :
    ∑ᶠ v ∈ {v : HeightOneSpectrum ℤ | v ∈ (∅ : Set (HeightOneSpectrum ℤ))ᶜ ∧
      Finite (ℤ ⧸ v.asIdeal) ∧ (Nat.card (ℤ ⧸ v.asIdeal) : ℝ) ≤ N}, g v =
    ({v : HeightOneSpectrum ℤ | v ∈ (∅ : Set (HeightOneSpectrum ℤ))ᶜ ∧
      Finite (ℤ ⧸ v.asIdeal) ∧ (Nat.card (ℤ ⧸ v.asIdeal) : ℝ) ≤ N}.ncard : ℂ) * a := by
  rw [finsum_mem_congr rfl fun v _ => hg v,
    finsum_mem_eq_finite_toFinset_sum _ (places_le_finite N), Finset.sum_const,
    Set.ncard_eq_toFinset_card _ (places_le_finite N), nsmul_eq_mul]

theorem tendsto_neg_logDeriv_zeta :
    Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * -(deriv riemannZeta σ / riemannZeta σ))
      (𝓝[>] 1) (𝓝 1) := by
  set A := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hA : Tendsto (fun σ : ℝ => A σ) (𝓝[>] 1) (𝓝 (A 1)) := by
    have hc := ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (q := 1) 1 1
      (by simp)
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (Complex.continuous_ofReal.tendsto' (1 : ℝ) (1 : ℂ) (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simpa using le_of_lt hσ
  have hrc : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1) =
      fun n => ArithmeticFunction.vonMangoldt n := by
    funext n
    exact Set.indicator_of_mem (show n ∈ {n : ℕ | (n : ZMod 1) = 1} from Subsingleton.elim _ _)
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ))
  have heq : ∀ σ : ℝ, 1 < σ → ((σ : ℂ) - 1) * -(deriv riemannZeta σ / riemannZeta σ) =
      ((σ : ℂ) - 1) * A σ + 1 := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have h1 : A σ = LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) σ -
        ((Nat.totient 1 : ℕ) : ℂ)⁻¹ / ((σ : ℂ) - 1) := by
      have := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) (a := 1)
        isUnit_one hs
      rw [hrc] at this
      exact this
    have hne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hσ.ne')
    rw [← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, h1,
      Nat.totient_one, Nat.cast_one, inv_one, mul_sub, mul_one_div_cancel hne, sub_add_cancel]
  have h0 : Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (𝓝[>] 1) (𝓝 0) :=
    ((Complex.continuous_ofReal.sub (continuous_const : Continuous fun _ : ℝ => (1 : ℂ))).tendsto'
      (1 : ℝ) (0 : ℂ) (by simp)).mono_left nhdsWithin_le_nhds
  have hlim := (h0.mul hA).add_const 1
  rw [zero_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ using (heq σ hσ).symm

theorem neg_logDeriv_pow_aux (z d : ℂ) (hz : z ≠ 0) (k : ℕ) :
    -((k : ℂ) * z ^ (k - 1) * d / z ^ k) = k * -(d / z) := by
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

theorem partialLFunction_trivial {ι L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (e : ι ≃ Nat.Primes) (r : Representation ℂ L E) (hr : ∀ x, r x = 1)
    (c : ι → L) (q : ι → ℕ) (hq : ∀ v, q v = e v) {s : ℂ} (hs : 1 < s.re) :
    r.partialLFunction c q s = riemannZeta s ^ Module.finrank ℂ E := by
  have hfac : ∀ v, r.unramifiedLFactor (c v) (q v) s =
      (1 - ((e v : ℕ) : ℂ) ^ (-s))⁻¹ ^ Module.finrank ℂ E := by
    intro v
    simp only [Representation.unramifiedLFactor, hr, hq]
    rw [show (1 : Module.End ℂ E) - ((e v : ℕ) : ℂ) ^ (-s) • 1 =
      (1 - ((e v : ℕ) : ℂ) ^ (-s)) • 1 by rw [sub_smul, one_smul], LinearMap.det_smul, map_one,
      mul_one, inv_pow]
  simp only [Representation.partialLFunction, hfac]
  exact ((e.hasProd_iff).2 ((riemannZeta_eulerProduct_hasProd hs).pow _)).tprod_eq

theorem partialLFunction_of_isEmpty {ι L E : Type*} [IsEmpty ι] [Group L] [AddCommGroup E]
    [Module ℂ E] [FiniteDimensional ℂ E] (r : Representation ℂ L E) (c : ι → L) (q : ι → ℕ) :
    r.partialLFunction c q = fun _ => 1 := by
  funext s; exact tprod_empty

theorem invariants_eq_top {L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E]
    (r : Representation ℂ L E) (hr : ∀ x, r x = 1) : r.invariants = ⊤ :=
  eq_top_iff.2 fun v _ => by simp [Representation.mem_invariants, hr]

theorem gl1_comm (a b : GL1) : a * b = b * a := by
  apply Subtype.ext; apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem Sc0_single (f : ℂ) (b : {p : ℝ≥0 × Germ (cofinite : Filter (HeightOneSpectrum ℤ))
      (ConjClasses LG0) // p.2 ∈ temperedCuspidalClasses Sc0 ∅ (fun _ => ∅)})
    (hmem : c0 ∈ temperedCuspidalClasses Sc0 ∅ (fun _ => ∅)) (hb : b ≠ ⟨(0, c0), hmem⟩) :
    Sc0 b.1.1 b.1.2 f = 0 := by
  have hne : ¬ (b.1.1 = 0 ∧ b.1.2 = c0) := fun ⟨h1, h2⟩ => hb (Subtype.ext (Prod.ext h1 h2))
  simp only [Sc0, if_neg hne, LinearMap.zero_apply]

theorem c0_mem : c0 ∈ temperedCuspidalClasses Sc0 ∅ (fun _ => ∅) := by
  refine ⟨⟨0, ?_⟩, fun ℒ h => absurd h (by simp), ?_⟩
  · show Sc0 0 c0 ≠ 0
    rw [Sc0, if_pos ⟨rfl, rfl⟩]
    intro h
    simpa using LinearMap.congr_fun h 1
  · exact Germ.liftPred_coe.2 (Eventually.of_forall fun _ =>
      ⟨1, rfl, {1}, isCompact_singleton, fun k => by simp⟩)

theorem hS0 : ∀ f, Summable fun p : {p : ℝ≥0 × Germ (cofinite : Filter (HeightOneSpectrum ℤ))
    (ConjClasses LG0) // p.2 ∈ temperedCuspidalClasses Sc0 ∅ (fun _ => ∅)} => Sc0 p.1.1 p.1.2 f :=
  fun f => (hasSum_single _ fun b hb => Sc0_single f b c0_mem hb).summable

theorem temperedCuspidalPart_Sc0 (f : ℂ) : temperedCuspidalPart Sc0 ∅ (fun _ => ∅) hS0 f = f := by
  simp only [temperedCuspidalPart, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(hasSum_single _ fun b hb => Sc0_single f b c0_mem hb).tsum_eq]
  simp [Sc0]

theorem det_one_sub_smul_of_mul_self_eq_one {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (T : Module.End ℂ E) (hT : T * T = 1) (t : ℂ) :
    LinearMap.det (1 - t • T) = (1 - t) ^ Module.finrank ℂ (LinearMap.ker (T - 1)) *
      (1 + t) ^ (Module.finrank ℂ E - Module.finrank ℂ (LinearMap.ker (T - 1))) := by
  have hT' : ∀ v, T (T v) = v := fun v => by
    simpa using LinearMap.congr_fun hT v
  set P := LinearMap.ker (T - 1)
  set Q := LinearMap.ker (T + 1)
  have hP : ∀ v, v ∈ P ↔ T v = v := fun v => by simp [P, sub_eq_zero]
  have hQ : ∀ v, v ∈ Q ↔ T v = -v := fun v => by simp [Q, add_eq_zero_iff_eq_neg]
  have hc : IsCompl P Q := by
    refine ⟨Submodule.disjoint_def.2 fun v h1 h2 => ?_, Submodule.codisjoint_iff_exists_add_eq.2
      fun v => ⟨(2 : ℂ)⁻¹ • (v + T v), (2 : ℂ)⁻¹ • (v - T v), ?_, ?_, ?_⟩⟩
    · have h := ((hP v).1 h1).symm.trans ((hQ v).1 h2)
      have : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · rw [hP, map_smul, map_add, hT', add_comm]
    · rw [hQ, map_smul, map_sub, hT', ← smul_neg, neg_sub]
    · rw [← smul_add, show v + T v + (v - T v) = (2 : ℂ) • v by rw [two_smul]; abel, smul_smul]
      norm_num
  set e := Submodule.prodEquivOfIsCompl P Q hc
  have hconj : (1 - t • T : Module.End ℂ E) = (e : P × Q →ₗ[ℂ] E) ∘ₗ
      LinearMap.prodMap ((1 - t) • LinearMap.id) ((1 + t) • LinearMap.id) ∘ₗ
        (e.symm : E →ₗ[ℂ] P × Q) := by
    have h : (1 - t • T : Module.End ℂ E) ∘ₗ (e : P × Q →ₗ[ℂ] E) = (e : P × Q →ₗ[ℂ] E) ∘ₗ
        LinearMap.prodMap ((1 - t) • LinearMap.id) ((1 + t) • LinearMap.id) := by
      ext x
      · simp [e, (hP _).1 x.2, sub_smul]
      · simp [e, (hQ _).1 x.2, add_smul]
    rw [← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc]
    simp
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id, mul_one, mul_one,
    ← Submodule.finrank_add_eq_of_isCompl hc, Nat.add_sub_cancel_left]

theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  have h4 : ZMod.χ₄ 3 = -1 := by decide
  have := DFunLike.congr_fun h 3
  rw [MulChar.one_apply h3] at this
  have h' : ((-1 : ℤ) : ℂ) = 1 := by simpa [chi4, MulChar.ringHomComp_apply, h4] using this
  norm_num at h'

theorem tendsto_sub_one_mul_neg_logDeriv_chi4 :
    Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * -logDeriv (DirichletCharacter.LFunction chi4) σ)
      (𝓝[>] 1) (𝓝 0) := by
  have hd := DirichletCharacter.differentiable_LFunction chi4_ne_one
  have hcont : ContinuousAt (fun s => -logDeriv (DirichletCharacter.LFunction chi4) s) 1 := by
    simp only [logDeriv_apply]
    exact (((hd.contDiff.continuous_deriv le_rfl).continuousAt).div hd.continuous.continuousAt
      (DirichletCharacter.LFunction_apply_one_ne_zero chi4_ne_one)).neg
  have hA := (hcont.tendsto.comp (Complex.continuous_ofReal.tendsto 1)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have h0 : Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (𝓝[>] 1) (𝓝 0) :=
    ((Complex.continuous_ofReal.sub continuous_const).tendsto' (1 : ℝ) (0 : ℂ)
      (by simp)).mono_left nhdsWithin_le_nhds
  simpa using h0.mul hA

theorem tendsto_sub_one_mul_neg_logDeriv_one :
    Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) *
      -logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 4)) σ) (𝓝[>] 1) (𝓝 1) := by
  set F := DirichletCharacter.LFunctionTrivChar₁ 4
  have hd := DirichletCharacter.differentiable_LFunctionTrivChar₁ 4
  have hcont : ContinuousAt (fun s => -logDeriv F s) 1 := by
    simp only [logDeriv_apply]
    exact (((hd.contDiff.continuous_deriv le_rfl).continuousAt).div hd.continuous.continuousAt
      (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 4)).neg
  have hA := (hcont.tendsto.comp (Complex.continuous_ofReal.tendsto 1)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have h0 : Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (𝓝[>] 1) (𝓝 0) :=
    ((Complex.continuous_ofReal.sub continuous_const).tendsto' (1 : ℝ) (0 : ℂ)
      (by simp)).mono_left nhdsWithin_le_nhds
  have hlim := (h0.mul hA).add_const 1
  rw [zero_mul, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ' : (σ : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hσ)
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hne : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 4) σ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hσ') hs.le
  have hsub : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hσ'
  simp only [Function.comp_apply, logDeriv_apply, F]
  rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 4 hσ',
    DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hσ']
  simp only [DirichletCharacter.LFunctionTrivChar]
  field_simp
  ring

theorem LGi_eq_inr (g : LGi) : g = SemidirectProduct.inr g.right :=
  SemidirectProduct.ext (Subsingleton.elim _ _) rfl

theorem invariants_LGi {E : Type*} [AddCommGroup E] [Module ℂ E] (r : Representation ℂ LGi E) :
    r.invariants = LinearMap.ker (r (SemidirectProduct.inr (-1)) - 1) := by
  ext v
  simp only [Representation.mem_invariants, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, sub_eq_zero]
  refine ⟨fun h => h _, fun h g => ?_⟩
  rw [LGi_eq_inr g]
  rcases Int.units_eq_one_or g.right with h1 | h1
  · rw [h1, map_one, map_one, Module.End.one_apply]
  · rw [h1, h]

theorem det_frobI {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (r : Representation ℂ LGi E) (p : Nat.Primes) (hp : (p : ℕ) ≠ 2) (s : ℂ) :
    LinearMap.det (1 - ((p : ℕ) : ℂ) ^ (-s) • r (frobI p)) =
      (1 - (1 : DirichletCharacter ℂ 4) (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s)) ^
          Module.finrank ℂ r.invariants *
        (1 - chi4 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s)) ^
          (Module.finrank ℂ E - Module.finrank ℂ r.invariants) := by
  have h3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  have hodd := (p.2.eq_two_or_odd).resolve_left hp
  have hle := Submodule.finrank_le r.invariants
  rcases (show (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 by omega) with h4 | h4
  · have hz : ((p : ℕ) : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h4, Nat.cast_one]
    simp only [frobI, if_pos h4, map_one, hz]
    rw [show (1 : Module.End ℂ E) - ((p : ℕ) : ℂ) ^ (-s) • 1 = (1 - ((p : ℕ) : ℂ) ^ (-s)) • 1 by
      rw [sub_smul, one_smul], LinearMap.det_smul, map_one, mul_one, ← pow_add,
      Nat.add_sub_cancel' hle]
    simp
  · have hz : ((p : ℕ) : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, h4]; rfl
    have hc : ZMod.χ₄ 3 = -1 := by decide
    simp only [frobI, if_neg (show ¬ (p : ℕ) % 4 = 1 by omega), hz]
    rw [det_one_sub_smul_of_mul_self_eq_one _ (by
      rw [← map_mul, ← map_mul, show ((-1 : ℤˣ) * -1) = 1 by decide, map_one, map_one]),
      ← invariants_LGi]
    simp [chi4, MulChar.ringHomComp_apply, hc, MulChar.one_apply h3, sub_eq_add_neg]

theorem partialLFunction_LGi {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (r : Representation ℂ LGi E) {s : ℂ} (hs : 1 < s.re) :
    r.partialLFunction (fun p : OddPrimes => frobI p) (fun p => (p : ℕ)) s =
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 4) s ^ Module.finrank ℂ r.invariants *
        DirichletCharacter.LFunction chi4 s ^
          (Module.finrank ℂ E - Module.finrank ℂ r.invariants) := by
  set a := Module.finrank ℂ r.invariants
  set b := Module.finrank ℂ E - Module.finrank ℂ r.invariants
  set G : Nat.Primes → ℂ := fun p =>
    (1 - (1 : DirichletCharacter ℂ 4) (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ ^ a *
      (1 - chi4 (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ ^ b
  have hG : HasProd G (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 4) s ^ a *
      DirichletCharacter.LFunction chi4 s ^ b) := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs, DirichletCharacter.LFunction_eq_LSeries _ hs]
    exact ((DirichletCharacter.LSeries_eulerProduct_hasProd _ hs).pow a).mul
      ((DirichletCharacter.LSeries_eulerProduct_hasProd _ hs).pow b)
  have h2 : ¬ IsUnit (((2 : ℕ) : ℕ) : ZMod 4) :=
    (ZMod.isUnit_iff_coprime 2 4).not.2 (by decide)
  have hind : OddPrimes.mulIndicator G = G := by
    refine Set.mulIndicator_eq_self.2 fun p hp => ?_
    by_contra hp'
    have hp2 : (p : ℕ) = 2 := not_not.1 hp'
    apply hp
    simp only [G, hp2, MulChar.map_nonunit _ h2, zero_mul, sub_zero, inv_one, one_pow, mul_one]
  have hsub := (hasProd_subtype_iff_mulIndicator (f := G) (s := OddPrimes)).2 (hind ▸ hG)
  refine Eq.trans ?_ hsub.tprod_eq
  unfold Representation.partialLFunction Representation.unramifiedLFactor
  congr 1
  funext p
  show (LinearMap.det (1 - (((p : Nat.Primes) : ℕ) : ℂ) ^ (-s) • r (frobI p)))⁻¹ = G p
  rw [det_frobI r p p.2 s, mul_inv, ← inv_pow, ← inv_pow]

theorem isSemisimpleRepresentation_trivial (G E : Type*) [Group G] [AddCommGroup E]
    [Module ℂ E] : (Representation.trivial ℂ G E).IsSemisimpleRepresentation := by
  refine ⟨fun σ => ?_⟩
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl σ.toSubmodule
  refine ⟨⟨q, fun g v hv => by simpa using hv⟩, disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
  · exact Subrepresentation.toSubmodule_injective
      ((Subrepresentation.toSubmodule_inf _ _).trans hq.inf_eq_bot)
  · exact Subrepresentation.toSubmodule_injective
      ((Subrepresentation.toSubmodule_sup _ _).trans hq.sup_eq_top)

theorem LG0_eq_one (x : LG0) : x = 1 :=
  SemidirectProduct.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem unramifiedLFactor_eq_of_isConj {L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (r : Representation ℂ L E) {x y : L} (h : IsConj x y) (q : ℕ)
    (s : ℂ) : r.unramifiedLFactor x q s = r.unramifiedLFactor y q s := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  unfold Representation.unramifiedLFactor
  congr 1
  have hg : r g * r g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have e : (1 : Module.End ℂ E) - ((q : ℂ) ^ (-s)) • r (g * x * g⁻¹) =
      r g * ((1 : Module.End ℂ E) - ((q : ℂ) ^ (-s)) • r x) * r g⁻¹ := by
    rw [map_mul, map_mul, mul_sub, sub_mul, mul_one, hg, mul_smul_comm, smul_mul_assoc]
  rw [e, map_mul, map_mul, mul_right_comm, ← map_mul LinearMap.det (r g) (r g⁻¹), hg, map_one,
    one_mul]

theorem partialLFunction_zeta_compl (S : Finset Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    (Representation.trivial ℂ Unit ℂ).partialLFunction (fun _ : {p // p ∉ S} => ())
      (fun p => ((p : Nat.Primes) : ℕ)) s =
      riemannZeta s * ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s)) := by
  set f : Nat.Primes → ℂ := fun p => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹
  have hne : ∀ p : Nat.Primes, 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 :=
    fun p => Complex.one_sub_prime_cpow_ne_zero p.2 hs
  have hfac : ∀ p : Nat.Primes, (Representation.trivial ℂ Unit ℂ).unramifiedLFactor () p s =
      f p := by
    have key : ∀ t : ℂ, (LinearMap.det (1 - t • (1 : Module.End ℂ ℂ)))⁻¹ = (1 - t)⁻¹ := by
      intro t
      rw [show (1 : Module.End ℂ ℂ) - t • 1 = (1 - t) • 1 by rw [sub_smul, one_smul],
        LinearMap.det_smul, map_one, mul_one, Module.finrank_self, pow_one]
    exact fun p => key _
  have hg : HasProd (fun p => if p ∈ S then 1 - ((p : ℕ) : ℂ) ^ (-s) else 1)
      (∏ p ∈ S, if p ∈ S then 1 - ((p : ℕ) : ℂ) ^ (-s) else 1) :=
    hasProd_prod_of_ne_finset_one fun p hp => if_neg hp
  rw [Finset.prod_congr rfl fun p hp => if_pos hp] at hg
  have hfg := (riemannZeta_eulerProduct_hasProd hs).mul hg
  have hind : (fun p => f p * if p ∈ S then 1 - ((p : ℕ) : ℂ) ^ (-s) else 1) =
      (↑S : Set Nat.Primes)ᶜ.mulIndicator f := by
    funext p
    by_cases hp : p ∈ S
    · rw [if_pos hp, Set.mulIndicator_of_notMem (by simpa using hp), inv_mul_cancel₀ (hne p)]
    · rw [if_neg hp, mul_one, Set.mulIndicator_of_mem (by simpa using hp)]
  rw [hind] at hfg
  have hsub := (hasProd_subtype_iff_mulIndicator (f := f) (s := (↑S : Set Nat.Primes)ᶜ)).2 hfg
  refine Eq.trans ?_ hsub.tprod_eq
  unfold Representation.partialLFunction
  exact tprod_congr fun p => hfac p

theorem differentiable_prod_one_sub_cpow (S : Finset Nat.Primes) :
    Differentiable ℂ fun s : ℂ => ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s)) := by
  refine Differentiable.fun_finsetProd (f := fun (p : Nat.Primes) (s : ℂ) =>
    1 - ((p : ℕ) : ℂ) ^ (-s)) fun p _ => (differentiable_const _).sub ?_
  exact differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 p.2.ne_zero))

theorem prod_one_sub_cpow_one_ne_zero (S : Finset Nat.Primes) :
    ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-(1 : ℂ))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p _ => ?_
  rw [Complex.cpow_neg_one, sub_ne_zero, ne_comm, inv_ne_one]
  exact_mod_cast p.2.one_lt.ne'

theorem LGr_eq_inr (g : LGr) : g = SemidirectProduct.inr g.right :=
  SemidirectProduct.ext (Subsingleton.elim _ _) rfl

theorem LGr_comm (g h : LGr) : g * h = h * g :=
  SemidirectProduct.ext (Subsingleton.elim _ _) (mul_comm g.right h.right)

theorem exists_common_eigenvector {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ G E) (hc : ∀ g h, ρ g * ρ h = ρ h * ρ g)
    (n : ℕ) : ∀ D : Submodule ℂ E, Module.finrank ℂ D = n → (∀ g, ∀ v ∈ D, ρ g v ∈ D) →
      D ≠ ⊥ → ∃ v ∈ D, v ≠ 0 ∧ ∀ g, ∃ μ : ℂ, ρ g v = μ • v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hD hne
  by_cases hall : ∀ g, ∃ μ : ℂ, ∀ v ∈ D, ρ g v = μ • v
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv, hv0, fun g => (hall g).imp fun μ h => h v hv⟩
  push Not at hall
  obtain ⟨g, hg⟩ := hall
  have : Nontrivial D := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((ρ g).restrict (hD g))
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hw' : ρ g w = μ • (w : E) := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hw.1)
    simpa using this
  have hD' : ∀ h, ∀ v ∈ D ⊓ Module.End.eigenspace (ρ g) μ,
      ρ h v ∈ D ⊓ Module.End.eigenspace (ρ g) μ := by
    intro h v hv
    refine ⟨hD h v hv.1, Module.End.mem_eigenspace_iff.2 ?_⟩
    have h1 : ρ g v = μ • v := Module.End.mem_eigenspace_iff.1 hv.2
    rw [← Module.End.mul_apply, hc, Module.End.mul_apply, h1, map_smul]
  have hne' : D ⊓ Module.End.eigenspace (ρ g) μ ≠ ⊥ := by
    intro h
    have : (w : E) ∈ D ⊓ Module.End.eigenspace (ρ g) μ := ⟨w.2, Module.End.mem_eigenspace_iff.2 hw'⟩
    rw [h, Submodule.mem_bot] at this
    exact hw.2 (Subtype.ext this)
  have hlt : D ⊓ Module.End.eigenspace (ρ g) μ < D := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    obtain ⟨v, hv, hv'⟩ := hg μ
    have : v ∈ D ⊓ Module.End.eigenspace (ρ g) μ := by rw [h]; exact hv
    exact hv' (Module.End.mem_eigenspace_iff.1 this.2)
  obtain ⟨v, hv, hv0, hvg⟩ :=
    ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) _ rfl hD' hne'
  exact ⟨v, hv.1, hv0, hvg⟩

theorem exists_eigenbasis {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : Representation ℂ G E) (hc : ∀ g h, ρ g * ρ h = ρ h * ρ g)
    (hss : ρ.IsSemisimpleRepresentation) :
    ∃ (κ : Set E) (b : Module.Basis κ ℂ E), ∀ k g, ∃ μ : ℂ, ρ g (b k) = μ • b k := by
  set s : Set E := {v | ∀ g, ∃ μ : ℂ, ρ g v = μ • v}
  have hS : ∀ g, ∀ v ∈ Submodule.span ℂ s, ρ g v ∈ Submodule.span ℂ s := by
    intro g v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨μ, hμ⟩ := hx g
      rw [hμ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  obtain ⟨τ, hτ⟩ := exists_isCompl (⟨Submodule.span ℂ s, hS⟩ : Subrepresentation ρ)
  have hτ0 : τ.toSubmodule = ⊥ := by
    by_contra hne
    obtain ⟨v, hv, hv0, hvg⟩ := exists_common_eigenvector ρ hc _ τ.toSubmodule rfl
      (fun g v hv => τ.apply_mem_toSubmodule g hv) hne
    have hmem : v ∈ ((⟨Submodule.span ℂ s, hS⟩ : Subrepresentation ρ) ⊓ τ).toSubmodule := by
      rw [Subrepresentation.toSubmodule_inf]
      exact Submodule.mem_inf.2 ⟨Submodule.subset_span hvg, hv⟩
    rw [hτ.inf_eq_bot] at hmem
    exact hv0 ((Submodule.mem_bot ℂ).1 hmem)
  have htop : Submodule.span ℂ s = ⊤ := by
    have := congrArg Subrepresentation.toSubmodule hτ.sup_eq_top
    rw [Subrepresentation.toSubmodule_sup, hτ0, sup_bot_eq] at this
    exact this
  obtain ⟨κ, hκs, hspan, hli⟩ := exists_linearIndependent ℂ s
  refine ⟨κ, Module.Basis.mk hli (by rw [Subtype.range_coe, hspan, htop]), fun k g => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hκs k.2 g

theorem exists_eq_exp_of_continuous_mul {f : ℝ → ℂ} (hf : Continuous f)
    (hmul : ∀ x y, f (x + y) = f x * f y) (h0 : f 0 = 1) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    ∃ t : ℝ, ∀ x, f x = Complex.exp (t * x * Complex.I) := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf.continuousAt (1 / 2) (by norm_num)
  set h := δ / 2 with hh
  have hhpos : 0 < h := by positivity
  set c := ∫ x in (0 : ℝ)..h, f x with hcdef
  have hc : c ≠ 0 := by
    intro hc0
    have hsub : ∫ x in (0 : ℝ)..h, (f x - 1) = -h := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        intervalIntegrable_const, ← hcdef, hc0]
      simp
    have hle : ‖∫ x in (0 : ℝ)..h, (f x - 1)‖ ≤ 1 / 2 * |h - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le hhpos.le] at hx
      have h' : dist (f x) (f 0) < 1 / 2 := hδf (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2])
      rw [dist_eq_norm, h0] at h'
      exact h'.le
    rw [hsub, norm_neg, sub_zero, abs_of_pos hhpos, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hhpos] at hle
    linarith
  set F : ℝ → ℂ := fun u => ∫ x in (0 : ℝ)..u, f x
  have hF : ∀ u, HasDerivAt F (f u) u := fun u => (hf.integral_hasStrictDerivAt 0 u).hasDerivAt
  have key : ∀ x, f x = (F (x + h) - F x) / c := by
    intro x
    rw [eq_div_iff hc]
    have e1 : f x * c = ∫ u in (0 : ℝ)..h, f (u + x) := by
      rw [hcdef, ← intervalIntegral.integral_const_mul]
      congr 1; funext u; rw [hmul, mul_comm]
    rw [e1, intervalIntegral.integral_comp_add_right, zero_add, add_comm h x]
    exact (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  set a := (f h - 1) / c
  have hderiv : ∀ x, HasDerivAt f (a * f x) x := by
    intro x
    have h1 := (((hF (x + h)).scomp x ((hasDerivAt_id x).add_const h)).sub (hF x)).div_const c
    have h2 := h1.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [id]; exact key y)
    refine h2.congr_deriv ?_
    simp only [one_smul, a]
    rw [hmul]
    field_simp
  have hg : ∀ x, f x = Complex.exp (a * x) := by
    have hd : ∀ x, HasDerivAt (fun y : ℝ => f y * Complex.exp (-(a * y))) 0 x := by
      intro x
      have he : HasDerivAt (fun y : ℝ => Complex.exp (-(a * y)))
          (Complex.exp (-(a * x)) * -a) x := by
        have := ((hasDerivAt_id (x : ℂ)).const_mul a).neg.cexp.comp_ofReal
        simpa using this
      refine ((hderiv x).mul he).congr_deriv ?_
      ring
    have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv)
    intro x
    have := hconst x 0
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, h0] at this
    rw [← mul_one (f x), ← Complex.exp_zero, ← neg_add_cancel (a * x), Complex.exp_add,
      ← mul_assoc, this, one_mul]
  have hre : a.re = 0 := by
    by_contra hne
    set y := (Real.log (|B| + 1) + 1) / a.re
    have hy : a.re * y = Real.log (|B| + 1) + 1 := by
      simp only [y]; field_simp
    have h1 := hB y
    rw [hg y, Complex.norm_exp] at h1
    have : (a * y).re = a.re * y := by simp
    rw [this, hy, Real.exp_add, Real.exp_log (by positivity)] at h1
    have : (|B| + 1) * 1 < (|B| + 1) * Real.exp 1 :=
      mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.2 one_pos) (by positivity)
    linarith [le_abs_self B]
  refine ⟨a.im, fun x => ?_⟩
  rw [hg x]
  congr 1
  apply Complex.ext <;> simp [hre]

theorem det_one_sub_smul_of_eigenbasis {κ E : Type*} [Fintype κ] [AddCommGroup E]
    [Module ℂ E] (b : Module.Basis κ ℂ E) (T : Module.End ℂ E) (μ : κ → ℂ)
    (hT : ∀ k, T (b k) = μ k • b k) (y : ℂ) :
    LinearMap.det (1 - y • T) = ∏ k, (1 - y * μ k) := by
  rw [← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix b b (1 - y • T) = Matrix.diagonal fun k => 1 - y * μ k := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hT, smul_smul,
      map_sub, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [this, Matrix.det_diagonal]

theorem finrank_invariants_of_eigenbasis {G κ E : Type*} [Group G] [Fintype κ] [AddCommGroup E]
    [Module ℂ E] (ρ : Representation ℂ G E) (b : Module.Basis κ ℂ E) (μ : κ → G → ℂ)
    (hμ : ∀ k g, ρ g (b k) = μ k g • b k) :
    Module.finrank ℂ ρ.invariants = Fintype.card {k // ∀ g, μ k g = 1} := by
  have hcoord : ∀ k g v, b.coord k (ρ g v) = μ k g * b.coord k v := by
    intro k g v
    have : (b.coord k).comp (ρ g) = μ k g • b.coord k := by
      refine b.ext fun i => ?_
      simp only [LinearMap.comp_apply, hμ, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    exact LinearMap.congr_fun this v
  have heq : ρ.invariants =
      Submodule.span ℂ (Set.range (b ∘ (Subtype.val : {k // ∀ g, μ k g = 1} → κ))) := by
    apply le_antisymm
    · intro v hv
      rw [Representation.mem_invariants] at hv
      rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : ∀ g, μ k g = 1
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      · push Not at hk
        obtain ⟨g, hg⟩ := hk
        have h1 := hcoord k g v
        rw [hv g] at h1
        have : b.repr v k = 0 := by
          have h2 : (μ k g - 1) * b.coord k v = 0 := by rw [sub_mul, ← h1]; ring
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact absurd (sub_eq_zero.1 h3) hg
          · simpa using h3
        rw [this, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨k, hk⟩, rfl⟩
      exact Representation.mem_invariants _ _ |>.2 fun g => by simp [hμ, hk]
  rw [heq, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)]

theorem partialLFunction_frobR {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (r : Representation ℂ LGr E) {κ : Type*} [Fintype κ] (b : Module.Basis κ ℂ E) (t : κ → ℝ)
    (ht : ∀ k x, r (SemidirectProduct.inr (Multiplicative.ofAdd x)) (b k) =
      Complex.exp (t k * x * Complex.I) • b k) {s : ℂ} (hs : 1 < s.re) :
    r.partialLFunction frobR (fun p => (p : ℕ)) s = ∏ k, riemannZeta (s - t k * Complex.I) := by
  have hfac : ∀ p : Nat.Primes, r.unramifiedLFactor (frobR p) p s =
      ∏ k, (1 - ((p : ℕ) : ℂ) ^ (-(s - t k * Complex.I)))⁻¹ := by
    intro p
    rw [Representation.unramifiedLFactor,
      det_one_sub_smul_of_eigenbasis b (r (frobR p)) _ (fun k => ht k _), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hp : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero
    rw [Complex.cpow_def_of_ne_zero hp, Complex.cpow_def_of_ne_zero hp, ← Complex.exp_add,
      ← Complex.natCast_log]
    congr 3
    ring
  have hprod := hasProd_prod (s := (Finset.univ : Finset κ)) fun k _ =>
    riemannZeta_eulerProduct_hasProd (s := s - t k * Complex.I) (by simpa using hs)
  unfold Representation.partialLFunction
  rw [tprod_congr hfac]
  exact hprod.tprod_eq

theorem tendsto_neg_logDeriv_zeta_shift (t : ℝ) :
    Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) *
      -logDeriv (fun s => riemannZeta (s - t * Complex.I)) σ)
      (𝓝[>] 1) (𝓝 (if t = 0 then 1 else 0)) := by
  split_ifs with ht
  · subst ht
    simpa [logDeriv_apply] using tendsto_neg_logDeriv_zeta
  · have hne : (1 : ℂ) - t * Complex.I ≠ 1 := by
      intro h
      apply ht
      simpa using congrArg Complex.im h
    have han : AnalyticAt ℂ (fun s => riemannZeta (s - t * Complex.I)) 1 := by
      have h1 : AnalyticAt ℂ riemannZeta (1 - t * Complex.I) :=
        DifferentiableOn.analyticAt (s := {1}ᶜ)
          (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
          (isOpen_compl_singleton.mem_nhds hne)
      exact h1.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    have h0ne : riemannZeta (1 - t * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp)
    have hcont : ContinuousAt
        (fun s => -logDeriv (fun s => riemannZeta (s - t * Complex.I)) s) 1 := by
      simp only [logDeriv_apply]
      exact (han.deriv.continuousAt.div han.continuousAt (by simpa using h0ne)).neg
    have hA := (hcont.tendsto.comp (Complex.continuous_ofReal.tendsto 1)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    have h0 : Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (𝓝[>] 1) (𝓝 0) :=
      ((Complex.continuous_ofReal.sub continuous_const).tendsto' (1 : ℝ) (0 : ℂ)
        (by simp)).mono_left nhdsWithin_le_nhds
    simpa using h0.mul hA

theorem normChar_frobR_unbounded :
    (∀ (φ : Module.Dual ℂ ℂ) (e : ℂ), Continuous fun x :
      (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) × Multiplicative ℝ =>
        φ (normChar ⟨x.1, x.2⟩ e)) ∧
    ¬ BddAbove (Set.range fun w : Multiplicative ℝ => ‖normChar (.inr w) 1‖) ∧
    ∀ p : Nat.Primes, normChar (frobR p) 1 = (p : ℕ) := by
  refine ⟨fun φ e => ?_, fun ⟨B, hB⟩ => ?_, fun p => ?_⟩
  · have : (fun x : (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) × Multiplicative ℝ =>
        φ (normChar ⟨x.1, x.2⟩ e)) =
        fun x => Complex.exp (Multiplicative.toAdd x.2 : ℝ) * φ e := by
      funext x; simp [normChar]; rw [← smul_eq_mul, map_smul, smul_eq_mul]
    rw [this]
    exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      (continuous_toAdd.comp continuous_snd))).mul continuous_const
  · have h := hB ⟨Multiplicative.ofAdd (|B| + 1), rfl⟩
    simp only [normChar, MonoidHom.coe_mk, OneHom.coe_mk, SemidirectProduct.right_inr,
      toAdd_ofAdd, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
      Complex.norm_exp, Complex.ofReal_re] at h
    linarith [Real.add_one_le_exp (|B| + 1), le_abs_self B]
  · simp [normChar, frobR, ← Complex.ofReal_exp,
      Real.exp_log (Nat.cast_pos.2 p.2.pos)]

/-- The character `x ↦ x.right` is ramified where the inertia is all of `ℂˣ` (`r(1 ⋊ -1) = -1`). -/
theorem mem_ramificationLocus_rightChar :
    () ∈ ramificationLocus (fun _ : Unit => (⊤ : Subgroup ℂˣ)) rightChar := by
  intro h
  have := LinearMap.congr_fun (h (-1) trivial).2 1
  norm_num [rightChar] at this

/-- With trivial inertia nothing is ramified, even for a character nontrivial on `W`. -/
theorem ramificationLocus_trivial_inertia :
    ramificationLocus (fun _ : Unit => (⊥ : Subgroup ℂˣ)) rightChar = ∅ := by
  ext v
  simp only [ramificationLocus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  intro w hw
  rw [Subgroup.mem_bot.1 hw]
  exact ⟨map_one _, by rw [map_one, map_one]⟩

/-- A place where inertia acts nontrivially on `Ĝ` is ramified, whatever `r`. -/
theorem mem_ramificationLocus_of_action {ι W E : Type*} [Group W] [AddCommGroup E] [Module ℂ E]
    {n : ℕ} {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    (I : ι → Subgroup W) (r : Representation ℂ (Ghat ⋊[ρG] W) E) (v : ι) (w : W) (hw : w ∈ I v)
    (hρ : ρG w ≠ 1) : v ∈ ramificationLocus I r :=
  fun h => hρ (h w hw).1

/-- On an empty set of places `L^V = 1`: `n(π, r) = m` iff `m = 0`. -/
theorem hasPoleOrderAtOne_of_isEmpty_iff {ι L E : Type*} [IsEmpty ι] [Group L] [AddCommGroup E]
    [Module ℂ E] [FiniteDimensional ℂ E] (r : Representation ℂ L E) (c : ι → L) (q : ι → ℕ)
    (m : ℤ) : r.HasPoleOrderAtOne c q m ↔ m = 0 := by
  unfold Representation.HasPoleOrderAtOne
  rw [partialLFunction_of_isEmpty]
  simp only [deriv_const, zero_div, neg_zero, mul_zero]
  constructor
  · intro h
    exact_mod_cast (tendsto_nhds_unique tendsto_const_nhds h).symm
  · rintro rfl
    rw [Int.cast_zero]
    exact tendsto_const_nhds

/-- `ᴸG` acting trivially on `E` over the primes: `L^V = ζ^{dim E}`, `n(π, r) = dim E`. -/
theorem hasPoleOrderAtOne_trivial {ι L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (e : ι ≃ Nat.Primes) (r : Representation ℂ L E) (hr : ∀ x, r x = 1)
    (c : ι → L) (q : ι → ℕ) (hq : ∀ v, q v = e v) :
    r.HasPoleOrderAtOne c q (Module.finrank ℂ E) := by
  unfold Representation.HasPoleOrderAtOne
  have key : ∀ σ : ℝ, 1 < σ → ((σ : ℂ) - 1) *
      -(deriv (r.partialLFunction c q) σ / r.partialLFunction c q σ) =
      Module.finrank ℂ E * (((σ : ℂ) - 1) * -(deriv riemannZeta σ / riemannZeta σ)) := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have hev : r.partialLFunction c q =ᶠ[𝓝 (σ : ℂ)]
        fun s => riemannZeta s ^ Module.finrank ℂ E := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with s hs'
      exact partialLFunction_trivial e r hr c q hq hs'
    have hd : DifferentiableAt ℂ riemannZeta σ :=
      differentiableAt_riemannZeta fun h => by rw [h] at hs; simp at hs
    rw [hev.deriv_eq, partialLFunction_trivial e r hr c q hq hs,
      (hd.hasDerivAt.fun_pow (Module.finrank ℂ E)).deriv,
      neg_logDeriv_pow_aux _ _ (riemannZeta_ne_zero_of_one_lt_re hs)]
    ring
  have h := tendsto_neg_logDeriv_zeta.const_mul (Module.finrank ℂ E : ℂ)
  rw [mul_one] at h
  rw [Int.cast_natCast]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ using (key σ hσ).symm

/-- The trivial `r` on `ℂ` over the primes, `L^V = ζ`, has `n(π, r) = 1`. -/
theorem hasPoleOrderAtOne_zeta :
    (Representation.trivial ℂ Unit ℂ).HasPoleOrderAtOne (fun _ : Nat.Primes => ())
      (fun p => (p : ℕ)) 1 := by
  have h := hasPoleOrderAtOne_trivial (Equiv.refl _) (Representation.trivial ℂ Unit ℂ)
    (fun _ => rfl) (fun _ : Nat.Primes => ()) (fun p => (p : ℕ)) (fun _ => rfl)
  rwa [Module.finrank_self, Nat.cast_one] at h

/-- Over `ᴸG' = Gal(ℚ(i)/ℚ)` with `c_p = Frob_p` at the odd primes, every `r` has
`n(π, r) = dim r^{ᴸG'}`: `L(s, r) = L(s, 1_4)^{dim r^L} L(s, χ₄)^{dim r - dim r^L}`, and
`L(1, χ₄) ≠ 0`. -/
theorem hasPoleOrderAtOne_LGi {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (r : Representation ℂ LGi E) :
    r.HasPoleOrderAtOne (fun p : OddPrimes => frobI p) (fun p => (p : ℕ))
      (Module.finrank ℂ r.invariants) := by
  unfold Representation.HasPoleOrderAtOne
  set a := Module.finrank ℂ r.invariants
  set b := Module.finrank ℂ E - Module.finrank ℂ r.invariants
  set L0 := DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 4)
  set L4 := DirichletCharacter.LFunction chi4
  have key : ∀ σ : ℝ, 1 < σ → ((σ : ℂ) - 1) *
      -(deriv (r.partialLFunction (fun p : OddPrimes => frobI p) (fun p => (p : ℕ))) σ /
        r.partialLFunction (fun p : OddPrimes => frobI p) (fun p => (p : ℕ)) σ) =
      a * (((σ : ℂ) - 1) * -logDeriv L0 σ) + b * (((σ : ℂ) - 1) * -logDeriv L4 σ) := by
    intro σ hσ
    have hσ' : (σ : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hσ)
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have hd0 : DifferentiableAt ℂ L0 σ :=
      DirichletCharacter.differentiableAt_LFunction _ _ (.inl hσ')
    have hd4 : DifferentiableAt ℂ L4 σ :=
      DirichletCharacter.differentiableAt_LFunction _ _ (.inl hσ')
    have hn0 : L0 σ ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hσ') hs.le
    have hn4 : L4 σ ≠ 0 := DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr hσ') hs.le
    have hev : r.partialLFunction (fun p : OddPrimes => frobI p) (fun p => (p : ℕ)) =ᶠ[𝓝 (σ : ℂ)]
        fun s => L0 s ^ a * L4 s ^ b := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with s hs'
      exact partialLFunction_LGi r hs'
    rw [hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
      logDeriv_mul (f := fun s => L0 s ^ a) (g := fun s => L4 s ^ b) _ (pow_ne_zero _ hn0)
        (pow_ne_zero _ hn4) (hd0.pow a) (hd4.pow b),
      logDeriv_fun_pow hd0, logDeriv_fun_pow hd4]
    ring
  have h := (tendsto_sub_one_mul_neg_logDeriv_one.const_mul (a : ℂ)).add
    (tendsto_sub_one_mul_neg_logDeriv_chi4.const_mul (b : ℂ))
  rw [mul_one, mul_zero, add_zero] at h
  rw [Int.cast_natCast]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ using (key σ hσ).symm

/-- Weil form, `ᴸG = 1 ⋊ ℝ` at `c_p = 1 ⋊ log p`: for `r` with characters `x ↦ e^{i t_k x}` on an
eigenbasis, `L(s, r) = ∏_k ζ(s - i t_k)` and `n(π, r) = #{k | t_k = 0}` (`ζ(1 + it) ≠ 0`). -/
theorem hasPoleOrderAtOne_frobR {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (r : Representation ℂ LGr E) {κ : Type*} [Fintype κ] (b : Module.Basis κ ℂ E) (t : κ → ℝ)
    (ht : ∀ k x, r (SemidirectProduct.inr (Multiplicative.ofAdd x)) (b k) =
      Complex.exp (t k * x * Complex.I) • b k) :
    r.HasPoleOrderAtOne frobR (fun p => (p : ℕ)) (Finset.univ.filter fun k => t k = 0).card := by
  unfold Representation.HasPoleOrderAtOne
  have key : ∀ σ : ℝ, 1 < σ → ((σ : ℂ) - 1) *
      -(deriv (r.partialLFunction frobR fun p => (p : ℕ)) σ /
        r.partialLFunction frobR (fun p => (p : ℕ)) σ) =
      ∑ k, ((σ : ℂ) - 1) * -logDeriv (fun s => riemannZeta (s - t k * Complex.I)) σ := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have hev : r.partialLFunction frobR (fun p => (p : ℕ)) =ᶠ[𝓝 (σ : ℂ)]
        fun s => ∏ k, riemannZeta (s - t k * Complex.I) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with s hs'
      exact partialLFunction_frobR r b t ht hs'
    have hre : ∀ k, 1 < ((σ : ℂ) - t k * Complex.I).re := fun k => by simpa using hσ
    rw [hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
      logDeriv_prod (f := fun k s => riemannZeta (s - t k * Complex.I)) (s := Finset.univ)
        (fun k _ => riemannZeta_ne_zero_of_one_lt_re (hre k)) (fun k _ =>
        (differentiableAt_riemannZeta fun h => by
          have := hre k; rw [h] at this; simp at this).comp _
          (differentiableAt_id.sub_const _)),
      ← Finset.sum_neg_distrib, Finset.mul_sum]
  have h := tendsto_finsetSum (Finset.univ : Finset κ) fun k _ =>
    tendsto_neg_logDeriv_zeta_shift (t k)
  rw [Finset.sum_boole] at h
  rw [Int.cast_natCast]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ using (key σ hσ).symm

/-- `n(c, r)` is a value: a class has at most one pole order, whatever the representatives and
the large finite sets `S` chosen (conjugate classes give equal Euler factors off a finite set). -/
theorem hasClassPoleOrder_unique {ι L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (r : Representation ℂ L E) (q : ι → ℕ)
    (c : Germ (cofinite : Filter ι) (ConjClasses L)) {m m' : ℤ}
    (h : HasClassPoleOrder r q c m) (h' : HasClassPoleOrder r q c m') : m = m' := by
  obtain ⟨c₀, hc₀, hS⟩ := h
  obtain ⟨c₁, hc₁, hS'⟩ := h'
  have hT : {v | ¬ ConjClasses.mk (c₀ v) = ConjClasses.mk (c₁ v)}.Finite :=
    eventually_cofinite.1 (Germ.coe_eq.1 (hc₀.trans hc₁.symm))
  obtain ⟨S, ⟨h0, h1⟩, hTS⟩ := ((hS.and hS').and (eventually_ge_atTop hT.toFinset)).exists
  have hL : r.partialLFunction (fun v : {v // v ∉ S} => c₀ v) (fun v => q v) =
      r.partialLFunction (fun v : {v // v ∉ S} => c₁ v) (fun v => q v) := by
    funext s
    refine tprod_congr fun v => unramifiedLFactor_eq_of_isConj r ?_ _ _
    refine ConjClasses.mk_eq_mk_iff_isConj.1 (not_not.1 fun hv => v.2 (hTS ?_))
    exact hT.mem_toFinset.2 hv
  unfold Representation.HasPoleOrderAtOne at h0 h1
  rw [hL] at h0
  exact_mod_cast tendsto_nhds_unique h0 h1

/-- Removing Euler factors `P` that are entire and nonzero at `1` does not change `n(π, r)`: if
`L^V = F P` on `Re s > 1` and `(σ - 1)(-F'/F)(σ) → m`, then `n(π, r) = m`. -/
theorem hasPoleOrderAtOne_of_eq_mul {ι L E : Type*} [Group L] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (r : Representation ℂ L E) (c : ι → L) (q : ι → ℕ) (F P : ℂ → ℂ)
    (m : ℤ) (hL : ∀ s : ℂ, 1 < s.re → r.partialLFunction c q s = F s * P s)
    (hFd : ∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ F s ∧ F s ≠ 0)
    (hF : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * -logDeriv F σ) (𝓝[>] 1) (𝓝 (m : ℂ)))
    (hP : Differentiable ℂ P) (hP1 : P 1 ≠ 0) : r.HasPoleOrderAtOne c q m := by
  unfold Representation.HasPoleOrderAtOne
  have hof : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto' (1 : ℝ) (1 : ℂ) (by simp)).mono_left nhdsWithin_le_nhds
  have hcont : ContinuousAt (fun s => -logDeriv P s) 1 := by
    simp only [logDeriv_apply]
    exact (((hP.contDiff.continuous_deriv le_rfl).continuousAt).div
      hP.continuous.continuousAt hP1).neg
  have hA := hcont.tendsto.comp hof
  have h0 : Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using hof.sub_const 1
  have hlim := hF.add (h0.mul hA)
  rw [zero_mul, add_zero] at hlim
  have hPev : ∀ᶠ σ : ℝ in 𝓝[>] 1, P σ ≠ 0 :=
    hof.eventually (hP.continuous.continuousAt.eventually_ne hP1)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hPev] with σ hσ hPσ
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  obtain ⟨hFd', hFσ⟩ := hFd σ hs
  have hev : r.partialLFunction c q =ᶠ[𝓝 (σ : ℂ)] fun s => F s * P s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with s hs'
    exact hL s hs'
  rw [hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
    logDeriv_mul (f := F) (g := P) _ hFσ hPσ hFd' (hP _)]
  simp only [Function.comp_apply]
  ring

/-- `n(c, r) = 1` for the trivial `r` on `ℂ` and the class of `1` at every prime: for every finite
`S`, `L(s, c^S, r) = ζ(s) ∏_{p ∈ S} (1 - p^{-s})` has a simple pole. -/
theorem hasClassPoleOrder_zeta :
    HasClassPoleOrder (Representation.trivial ℂ Unit ℂ) (fun p : Nat.Primes => (p : ℕ))
      ((fun _ : Nat.Primes => ConjClasses.mk ()) : Germ (cofinite : Filter Nat.Primes)
        (ConjClasses Unit)) 1 := by
  refine ⟨fun _ => (), rfl, Eventually.of_forall fun S => ?_⟩
  refine hasPoleOrderAtOne_of_eq_mul _ _ _ riemannZeta
    (fun s => ∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s))) 1
    (fun s hs => partialLFunction_zeta_compl S hs) (fun s hs => ⟨?_, ?_⟩) ?_
    (differentiable_prod_one_sub_cpow S) (prod_one_sub_cpow_one_ne_zero S)
  · exact differentiableAt_riemannZeta fun h => by rw [h] at hs; simp at hs
  · exact riemannZeta_ne_zero_of_one_lt_re hs
  · simpa only [logDeriv_apply, Int.cast_one] using tendsto_neg_logDeriv_zeta

/-- The Euler factor
`(1 - 2^{1-s})⁻¹` has a simple pole at `1`, but every large `S` removes it: `n(c, r) = m` iff
`m = 0` (the reading with one `S` gave both `0` and `1`). -/
theorem hasClassPoleOrder_x2_iff (m : ℤ) :
    HasClassPoleOrder rightChar (fun _ : Unit => 2)
      ((fun _ => ConjClasses.mk x2 : Unit → ConjClasses LGc) :
        Germ (cofinite : Filter Unit) (ConjClasses LGc)) m ↔ m = 0 := by
  have h0 : HasClassPoleOrder rightChar (fun _ : Unit => 2)
      ((fun _ => ConjClasses.mk x2 : Unit → ConjClasses LGc) :
        Germ (cofinite : Filter Unit) (ConjClasses LGc)) 0 := by
    refine ⟨fun _ => x2, rfl, ?_⟩
    filter_upwards [eventually_ge_atTop {()}] with S hS
    have : IsEmpty {v : Unit // v ∉ S} :=
      ⟨fun v => v.2 (by rw [Subsingleton.elim v.1 ()]; exact hS (Finset.mem_singleton_self ()))⟩
    exact (hasPoleOrderAtOne_of_isEmpty_iff _ _ _ _).2 rfl
  exact ⟨fun h => hasClassPoleOrder_unique _ _ _ h h0, fun h => h ▸ h0⟩

/-- With no places, every family has `n(c, r) = 0`. -/
theorem hasClassPoleOrder_empty (c : Germ (cofinite : Filter Empty) (ConjClasses Unit)) :
    HasClassPoleOrder (Representation.trivial ℂ Unit ℂ) Empty.elim c 0 := by
  induction c using Germ.inductionOn with
  | h f => exact ⟨fun _ => (), Germ.coe_eq.2 (Eventually.of_forall fun v => v.elim),
      Eventually.of_forall fun _ => (hasPoleOrderAtOne_of_isEmpty_iff _ _ _ _).2 rfl⟩

/-- For `r` trivial on `ℂ²` (`tr r = 2`) and `φ_G(c) = φ`, `φ^r_v = 2` is the test family. -/
theorem isLanglandsTestFamily_trivial_fin2 :
    IsLanglandsTestFamily (Hv := fun _ : HeightOneSpectrum ℤ => ℂ) (fun _ a _ => a)
      (Representation.trivial ℂ Unit (Fin 2 → ℂ)) ∅ (fun _ => Set.univ) (fun _ => 2) := by
  intro v _ x _
  simp [Representation.trivial, LinearMap.trace_one]

/-- `φ^r_v = 1` is not: `tr r = 2`. -/
theorem not_isLanglandsTestFamily_trivial_fin2_one :
    ¬ IsLanglandsTestFamily (Hv := fun _ : HeightOneSpectrum ℤ => ℂ) (fun _ a _ => a)
      (Representation.trivial ℂ Unit (Fin 2 → ℂ)) ∅ (fun _ => Set.univ) (fun _ => 1) := by
  intro h
  have := h place2 (by simp) () (Set.mem_univ _)
  simp [Representation.trivial, LinearMap.trace_one] at this

/-- Only `v ∉ V` and the unramified classes are read: a Satake transform that is junk (`0`) at the
place `(2) ∈ V` and off the class of `1 ∈ ℤˣ` still gives a test family `φ^r_v = 2` for `r`
trivial on `ℂ²`, although it differs from `tr r = 2` there (the identity at every place and every
class fails). -/
theorem isLanglandsTestFamily_junk :
    IsLanglandsTestFamily (Hv := fun _ : HeightOneSpectrum ℤ => ℂ)
      (fun v a c => if v = place2 ∨ c ≠ ConjClasses.mk 1 then 0 else a)
      (Representation.trivial ℂ ℤˣ (Fin 2 → ℂ)) {place2} (fun _ => {ConjClasses.mk 1})
      (fun _ => 2) ∧
    ¬ ∀ v (x : ℤˣ), (if v = place2 ∨ ConjClasses.mk x ≠ ConjClasses.mk 1 then 0 else (2 : ℂ)) =
      LinearMap.trace ℂ (Fin 2 → ℂ) (Representation.trivial ℂ ℤˣ (Fin 2 → ℂ) x) := by
  refine ⟨fun v hv x hx => ?_, fun h => ?_⟩
  · have hv' : v ≠ place2 := hv
    have hx' : ConjClasses.mk x = ConjClasses.mk 1 := hx
    simp [hv', hx', Representation.trivial, LinearMap.trace_one]
  · have := h place2 1
    simp [Representation.trivial, LinearMap.trace_one] at this

/-- `f_2 = f` for `V = ∅` over `ℤ` and `f φ^r_v = f`: only `(2)` has `q_v ≤ 2`. -/
theorem langlandsTestFunction_two (f : ℂ) :
    langlandsTestFunction (Hv := fun _ : HeightOneSpectrum ℤ => ℂ) (fun _ a => a • LinearMap.id)
      (fun _ => 1) ∅ 2 f = f := by
  unfold langlandsTestFunction
  rw [places_le_two, finsum_mem_singleton]
  simp

/-- `f_1 = 0`: no place of `ℤ` has `q_v ≤ 1`. -/
theorem langlandsTestFunction_one (f : ℂ) :
    langlandsTestFunction (Hv := fun _ : HeightOneSpectrum ℤ => ℂ) (fun _ a => a • LinearMap.id)
      (fun _ => 1) ∅ 1 f = 0 := by
  unfold langlandsTestFunction
  have : {v : HeightOneSpectrum ℤ | v ∈ (∅ : Set (HeightOneSpectrum ℤ))ᶜ ∧
      Finite (ℤ ⧸ v.asIdeal) ∧ (Nat.card (ℤ ⧸ v.asIdeal) : ℝ) ≤ (1 : ℕ)} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hf, h⟩
    have h2 := card_quot_ge_two v hf
    have h' : Nat.card (ℤ ⧸ v.asIdeal) ≤ 1 := by exact_mod_cast h
    omega
  rw [this, finsum_mem_empty]

/-- One tempered cuspidal `π` with multiplicity `2` and `tr π(f) = f`: `I_temp,cusp(f) = 2f`. -/
theorem temperedCuspidalTrace_example (f : ℂ) :
    temperedCuspidalTrace (H := ℂ) (Set.univ : Set Unit) (fun _ => 2) (fun _ => LinearMap.id)
      (fun _ => Summable.of_finite) f = 2 * f := by
  simp only [temperedCuspidalTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(hasSum_single (⟨(), trivial⟩ : (Set.univ : Set Unit))
    fun b hb => absurd (Subtype.ext (Subsingleton.elim _ _)) hb).tsum_eq]
  simp

/-- No tempered cuspidal spectrum: `I_temp,cusp = 0`. -/
theorem temperedCuspidalTrace_empty (f : ℂ) :
    temperedCuspidalTrace (H := ℂ) (∅ : Set Unit) (fun _ => 2) (fun _ => LinearMap.id)
      (fun _ => Summable.of_finite) f = 0 := by
  simp [temperedCuspidalTrace]

/-- For `Λ = id` and `f φ^r_v = f` (trivial `r` on `ℂ`), `Λ(f_N) = V_N f`: `Λ^r(f) = a` iff
`a = f`. -/
theorem hasRLimit_trivial_iff (f a : ℂ) :
    HasRLimit (Hv := fun _ : HeightOneSpectrum ℤ => ℂ) LinearMap.id (fun _ a => a • LinearMap.id)
      (fun _ => 1) ∅ f a ↔ a = f := by
  have hf : HasRLimit (Hv := fun _ : HeightOneSpectrum ℤ => ℂ) LinearMap.id
      (fun _ a => a • LinearMap.id) (fun _ => 1) ∅ f f := by
    unfold HasRLimit langlandsTestFunction HeightOneSpectrum.residueCardCount
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [LinearMap.id_apply]
    erw [finsum_places_const N _ f (fun v => by simp)]
    rw [← Set.ncard_def]
    have hpos : (({v : HeightOneSpectrum ℤ | v ∈ (∅ : Set (HeightOneSpectrum ℤ))ᶜ ∧
        Finite (ℤ ⧸ v.asIdeal) ∧ (Nat.card (ℤ ⧸ v.asIdeal) : ℝ) ≤ N}.ncard : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 ((Set.ncard_pos (places_le_finite N)).2 ⟨place2, place2_mem N hN⟩).ne'
    exact (mul_div_cancel_left₀ f hpos).symm
  exact ⟨fun h => tendsto_nhds_unique h hf, fun h => h ▸ hf⟩

/-- The `r`-limit of the zero linear form is `0`. -/
theorem hasRLimit_zero (V : Set (HeightOneSpectrum ℤ)) (f : ℂ) :
    HasRLimit (Hv := fun _ : HeightOneSpectrum ℤ => ℂ) (0 : Module.Dual ℂ ℂ)
      (fun _ a => a • LinearMap.id) (fun _ => 1) V f 0 := by
  unfold HasRLimit
  simp only [LinearMap.zero_apply, zero_div]
  exact tendsto_const_nhds

/-- With `S_c = 0` for every class, `S^r_temp,cusp(f) = 0`. -/
theorem hasStableRLimit_zero (f : ℂ)
    (hS : ∀ f, Summable fun p : {p : ℝ≥0 × Germ (cofinite : Filter (HeightOneSpectrum ℤ))
      (ConjClasses LG0) // p.2 ∈ temperedCuspidalClasses (fun _ _ => (0 : Module.Dual ℂ ℂ)) ∅
        (fun _ => ∅)} => (0 : Module.Dual ℂ ℂ) f) :
    HasStableRLimit (fun _ _ => (0 : Module.Dual ℂ ℂ)) ∅ (fun _ => ∅) hS
      (Hv := fun _ : HeightOneSpectrum ℤ => ℂ) (fun _ a => a • LinearMap.id) (fun _ => 1) ∅ f
        0 := by
  have : temperedCuspidalPart (fun _ _ => (0 : Module.Dual ℂ ℂ)) ∅ (fun _ => ∅) hS = 0 :=
    LinearMap.ext fun g => by simp [temperedCuspidalPart]
  rw [HasStableRLimit, this]
  exact hasRLimit_zero ∅ f

/-- One class `c0` with `S_c = id`: `S_temp,cusp = id`, and `S^r(f) = a` iff `a = f`. -/
theorem hasStableRLimit_example_iff (f a : ℂ) :
    HasStableRLimit Sc0 ∅ (fun _ => ∅) hS0 (Hv := fun _ : HeightOneSpectrum ℤ => ℂ)
      (fun _ a => a • LinearMap.id) (fun _ => 1) ∅ f a ↔ a = f := by
  have : temperedCuspidalPart Sc0 ∅ (fun _ => ∅) hS0 = LinearMap.id :=
    LinearMap.ext temperedCuspidalPart_Sc0
  rw [HasStableRLimit, this]
  exact hasRLimit_trivial_iff f a

/-- When `Ĝ` is commutative every L-homomorphism into `ᴸG` is elliptic. -/
theorem isElliptic_of_comm {W : Type*} [Group W] [TopologicalSpace W] {n m : ℕ}
    {Ghat : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)} {ρG : W →* MulAut Ghat}
    {Hhat : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)} {ρH : W →* MulAut Hhat}
    (hG : ∀ a b : Ghat, a * b = b * a) (ρ : Endoscopy.LHomomorphism ρG ρH) : ρ.IsElliptic := by
  unfold Endoscopy.LHomomorphism.IsElliptic Endoscopy.IsEllipticHom
  intro s _
  have hs : SemidirectProduct.inl (s : Ghat) ∈ Subgroup.centralizer (Set.range ρ.toHom) := s.2
  rw [Subgroup.mem_centralizer_iff] at hs
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_center_iff.2 fun g => hG g s,
    Subgroup.mem_iInf.2 fun w => ?_⟩
  have h := congrArg SemidirectProduct.left (hs _ ⟨SemidirectProduct.inr w, rfl⟩)
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, ρ.right_toHom] at h
  simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    SemidirectProduct.right_inr, map_one, MulAut.one_apply] at h
  rw [hG (s : Ghat)] at h
  exact mul_left_cancel h

/-- The identity of `ᴸG = GL₁(ℂ)` is elliptic. -/
theorem isElliptic_gl1_id : idL.IsElliptic :=
  isElliptic_of_comm gl1_comm idL

/-- Non-instance: `1 ⋊ ℤ → GL₂(ℂ) ⋊ ℤ`, `x ↦ (1, x.right)`, is not elliptic: the centraliser of
its image is `GL₂(ℂ)`, connected and not central (its image lies in the Borel). -/
theorem not_isElliptic_trivGL2 : ¬ trivGL2.IsElliptic := by
  have hrange : Set.range (trivGL2.toHom.comp SemidirectProduct.inr) = Set.range trivGL2.toHom := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.right, by simp [trivGL2]⟩
  have hc : Endoscopy.parameterCentralizer (trivGL2.toHom.comp SemidirectProduct.inr) =
      Endoscopy.parameterCentralizer trivGL2.toHom := by
    unfold Endoscopy.parameterCentralizer; rw [hrange]
  intro h
  refine Endoscopy.SpectralTransferSanity.not_isEllipticHom_of_left_eq_one
    (trivGL2.toHom.comp SemidirectProduct.inr) (fun x => by simp [trivGL2]) ?_
  unfold Endoscopy.LHomomorphism.IsElliptic Endoscopy.IsEllipticHom at h
  unfold Endoscopy.IsEllipticHom
  have key : ∀ H₁ H₂ : Subgroup Endoscopy.SpectralTransferSanity.GL2hat, H₁ = H₂ →
      (∀ s ∈ Subgroup.connectedComponentOfOne H₁, (s : Endoscopy.SpectralTransferSanity.GL2hat) ∈
        Endoscopy.invariantCenter (1 : Endoscopy.SpectralTransferSanity.Z →*
          MulAut Endoscopy.SpectralTransferSanity.GL2hat)) →
      ∀ s ∈ Subgroup.connectedComponentOfOne H₂, (s : Endoscopy.SpectralTransferSanity.GL2hat) ∈
        Endoscopy.invariantCenter (1 : Endoscopy.SpectralTransferSanity.Z →*
          MulAut Endoscopy.SpectralTransferSanity.GL2hat) := by
    rintro _ _ rfl h; exact h
  exact key _ _ hc.symm h

/-- Over the primes with `ᴸG'` trivial, `n(π', r') = dim r' = dim (r')^{ᴸG'}`: all `π'` are
primitive. -/
theorem primitivePoleSet_zeta :
    primitivePoleSet (Set.univ : Set Unit) (fun _ (_ : Nat.Primes) => (1 : LG0))
      (fun p => (p : ℕ)) = Set.univ := by
  refine Set.eq_univ_of_forall fun π => ⟨trivial, fun E _ _ _ r _ _ _ _ => ?_⟩
  have hr : ∀ x, r x = 1 := fun x => by rw [LG0_eq_one x, map_one]
  rw [invariants_eq_top r hr, finrank_top]
  exact hasPoleOrderAtOne_trivial (Equiv.refl _) r hr _ _ fun _ => rfl

/-- At the non-trivial `ᴸG̃' = 1 ⋊ Gal(ℚ(i)/ℚ)`, with `c_p = Frob_p` at the odd primes, every `π'`
is primitive (`hasPoleOrderAtOne_LGi`, from `L(1, χ₄) ≠ 0`). -/
theorem primitivePoleSet_gal :
    primitivePoleSet (Set.univ : Set Unit) (fun _ (p : OddPrimes) => frobI p)
      (fun p => (p : ℕ)) = Set.univ := by
  refine Set.eq_univ_of_forall fun π => ⟨trivial, fun E _ _ _ r _ _ _ _ => ?_⟩
  exact hasPoleOrderAtOne_LGi r

/-- Weil form: `ᴸG̃' = 1 ⋊ ℝ` (`W_ℚ` through `log ‖·‖`, with the unbounded continuous character
`‖·‖⁻¹`), `c_p = 1 ⋊ log p` at every prime. Every `π'` is primitive: a bounded continuous `r'`
has an eigenbasis with characters `x ↦ e^{i t_k x}`, `L(s, r') = ∏_k ζ(s - i t_k)`, and
`ζ(1 + it) ≠ 0` for `t ≠ 0`, so `n(π', r') = #{k | t_k = 0} = dim (r')^{ᴸG̃'}`. (Without the
bound on `W`, `r' = 1 ⊕ ‖·‖⁻¹` excluded every `π'`.) -/
theorem primitivePoleSet_weil :
    ((∀ (φ : Module.Dual ℂ ℂ) (e : ℂ), Continuous fun x :
      (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ)) × Multiplicative ℝ =>
        φ (normChar ⟨x.1, x.2⟩ e)) ∧
      ¬ BddAbove (Set.range fun w : Multiplicative ℝ => ‖normChar (.inr w) 1‖)) ∧
    primitivePoleSet (Set.univ : Set Unit) (fun _ => frobR) (fun p => (p : ℕ)) = Set.univ := by
  refine ⟨⟨normChar_frobR_unbounded.1, normChar_frobR_unbounded.2.1⟩,
    Set.eq_univ_of_forall fun π => ⟨trivial, fun E _ _ _ r hss hcont hbdd _ => ?_⟩⟩
  have hc : ∀ g h, r g * r h = r h * r g := fun g h => by rw [← map_mul, ← map_mul, LGr_comm]
  obtain ⟨κ, b, hb⟩ := exists_eigenbasis r hc hss
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  choose μ hμ using hb
  have hcoord : ∀ k g, b.coord k (r g (b k)) = μ k g := fun k g => by simp [hμ]
  have hchar : ∀ k, ∃ t : ℝ, ∀ x : ℝ,
      μ k (SemidirectProduct.inr (Multiplicative.ofAdd x)) = Complex.exp (t * x * Complex.I) := by
    intro k
    obtain ⟨B, hB⟩ := hbdd (b.coord k) (b k)
    have hmulμ : ∀ g h, μ k (g * h) = μ k g * μ k h := by
      intro g h
      have e : r (g * h) (b k) = (μ k g * μ k h) • b k := by
        rw [map_mul, Module.End.mul_apply, hμ k h, map_smul, hμ k g, smul_smul, mul_comm]
      have := hcoord k (g * h)
      rw [e] at this
      simpa using this.symm
    have hone : μ k 1 = 1 := by
      have := hcoord k 1
      rw [map_one, Module.End.one_apply] at this
      simpa using this.symm
    refine exists_eq_exp_of_continuous_mul ?_ (fun x y => ?_) ?_ B fun x => ?_
    · have := (hcont (b.coord k) (b k)).comp
        ((continuous_const (y := (1 : (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℂ))))).prodMk
          continuous_ofAdd)
      refine this.congr fun x => ?_
      show b.coord k (r ⟨1, Multiplicative.ofAdd x⟩ (b k)) = _
      exact hcoord k (SemidirectProduct.inr _)
    · rw [ofAdd_add, map_mul, hmulμ]
    · rw [ofAdd_zero, map_one]
      exact hone
    · have := hB (Set.mem_range_self (Multiplicative.ofAdd x))
      simp only [hcoord] at this
      exact this
  choose t ht using hchar
  have hfin : Module.finrank ℂ r.invariants = (Finset.univ.filter fun k => t k = 0).card := by
    rw [finrank_invariants_of_eigenbasis r b μ hμ, Fintype.card_subtype]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra htk
      have h1 := h (SemidirectProduct.inr (Multiplicative.ofAdd (Real.pi / t k)))
      have htk' : (t k : ℂ) ≠ 0 := by exact_mod_cast htk
      rw [ht, show (t k : ℂ) * ((Real.pi / t k : ℝ) : ℂ) = Real.pi by
        push_cast; field_simp, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    · intro h g
      have := ht k (Multiplicative.toAdd g.right)
      rw [h] at this
      rw [LGr_eq_inr g]
      simpa using this
  rw [hfin]
  exact hasPoleOrderAtOne_frobR r b t fun k x => by rw [hμ, ht]

/-- With no places `L = 1` has no pole, but `dim (triv)^{ᴸG'} = 1`: no `π'` is primitive. -/
theorem primitivePoleSet_empty :
    primitivePoleSet (Set.univ : Set Unit) (fun _ => (Empty.elim : Empty → LG0)) Empty.elim =
      ∅ := by
  ext π
  simp only [primitivePoleSet, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 := h ℂ (Representation.trivial ℂ LG0 ℂ) (isSemisimpleRepresentation_trivial LG0 ℂ)
    (fun φ e => by simp only [Representation.trivial_apply]; exact continuous_const)
    (fun φ e => ⟨‖φ e‖, by rintro _ ⟨w, rfl⟩; simp⟩)
    ⟨fun φ e => MvPolynomial.C (φ e), fun φ e h => by simp⟩
  rw [invariants_eq_top _ (fun _ => rfl), finrank_top, Module.finrank_self,
    hasPoleOrderAtOne_of_isEmpty_iff] at h1
  exact absurd h1 (by norm_num)

/-- One primitive `π'` with stable coefficient `2` and `tr π'(f) = f`: `S'_prim(f) = 2f`. -/
theorem primitiveStableForm_zeta (f : ℂ) :
    primitiveStableForm (H := ℂ) (Set.univ : Set Unit) (fun _ (_ : Nat.Primes) => (1 : LG0))
      (fun p => (p : ℕ)) (fun _ => 2) (fun _ => LinearMap.id) (fun _ => Summable.of_finite) f =
      2 * f := by
  have hmem : () ∈ primitivePoleSet (Set.univ : Set Unit) (fun _ (_ : Nat.Primes) => (1 : LG0))
      (fun p => (p : ℕ)) := by
    rw [primitivePoleSet_zeta]; trivial
  simp only [primitiveStableForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(hasSum_single ⟨(), hmem⟩
    fun b hb => absurd (Subtype.ext (Subsingleton.elim _ _)) hb).tsum_eq]
  simp

/-- With no primitive `π'`, `S'_prim = 0` although `P` is not empty. -/
theorem primitiveStableForm_empty (f : ℂ) :
    primitiveStableForm (H := ℂ) (Set.univ : Set Unit) (fun _ => (Empty.elim : Empty → LG0))
      Empty.elim (fun _ => 2) (fun _ => LinearMap.id) (fun _ => Summable.of_finite) f = 0 := by
  have : IsEmpty (primitivePoleSet (Set.univ : Set Unit) (fun _ => (Empty.elim : Empty → LG0))
      Empty.elim) := ⟨fun x => by simpa [primitivePoleSet_empty] using x.2⟩
  simp only [primitiveStableForm, LinearMap.coe_mk, AddHom.coe_mk]
  exact tsum_empty

/-- Two parameters, only `ψ = true` with `G_ψ = H`; `f^ψ_N = f`, `2f`; `V_2 = 1`: the value is
`f`. -/
theorem nontemperedContribution_example (f : ℂ) :
    nontemperedContribution (R := ℤ) (H := ℂ) (id : Bool → Bool) true (fun _ => LinearMap.id)
      (fun ψ _ => (if ψ then 1 else 2 : ℂ) • LinearMap.id) ∅ 2 (fun _ => .of_finite) f = f := by
  simp only [nontemperedContribution, LinearMap.coe_mk, AddHom.coe_mk,
    HeightOneSpectrum.residueCardCount, places_le_two, Set.encard_singleton]
  rw [(hasSum_single (⟨true, rfl⟩ : {ψ : Bool // id ψ = true})
    fun b hb => absurd (Subtype.ext b.2) hb).tsum_eq]
  simp

/-- No parameter with `G_ψ = H`: the contribution is `0`. -/
theorem nontemperedContribution_none (f : ℂ) (N : ℕ) :
    nontemperedContribution (R := ℤ) (H := ℂ) (fun _ : Bool => false) true
      (fun _ => LinearMap.id) (fun _ _ => LinearMap.id) ∅ N (fun _ => .of_finite) f = 0 := by
  have : IsEmpty {ψ : Bool // false = true} := ⟨fun x => Bool.false_ne_true x.2⟩
  simp [nontemperedContribution]

end BeyondEndoscopyPoleSanity

namespace ComplementaryLemmas.NontemperedContribution

open BeyondEndoscopyPoleSanity TraceFormula

/-- Infinitely many parameters `ψ = 0, 1, 2, …` with `G_ψ = H` and `S_ψ(f^ψ_N) = f/2^(ψ+1)`. The
contribution is the sum `f` of the geometric series. -/
theorem geometric : ∃ hS, nontemperedContribution (R := ℤ) (H := ℂ) (fun _ : ℕ => ()) ()
    (fun ψ => (1 / 2 / 2 ^ ψ : ℂ) • LinearMap.id) (fun _ _ => LinearMap.id) ∅ 2 hS 1 = 1 := by
  have h : HasSum (fun ψ : {ψ : ℕ // () = ()} => (1 / 2 / 2 ^ (ψ : ℕ) : ℂ)) 1 :=
    (Equiv.hasSum_iff (Equiv.subtypeUnivEquiv fun _ => rfl)
      (f := fun ψ : ℕ => (1 / 2 / 2 ^ ψ : ℂ))).2 (by
        simpa using Complex.hasSum_ofReal.2 (hasSum_geometric_two' 1))
  refine ⟨fun f => by simpa using h.summable.mul_right f, ?_⟩
  simp only [nontemperedContribution, LinearMap.coe_mk, AddHom.coe_mk,
    HeightOneSpectrum.residueCardCount, places_le_two, Set.encard_singleton]
  simpa using h.tsum_eq

end ComplementaryLemmas.NontemperedContribution
