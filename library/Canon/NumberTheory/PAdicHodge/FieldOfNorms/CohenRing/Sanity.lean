import Canon.NumberTheory.PAdicHodge.FieldOfNorms.CohenRing
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section

open PowerSeries

local notation "𝕎" => WittVector

section Admissible

variable (p : ℕ) [hp : Fact p.Prime]

/-- Non-instance: `ℚ_p` over itself is not admissible (its absolute values `< 1` are `≤ 1/p`).
Catalogue: nt-def-extensions-admissible-for-the-theory-of-norm-fields. -/
theorem padic_top_not_isNormFieldAdmissible :
    ¬ (⊤ : IntermediateField ℚ_[p] ℚ_[p]).IsNormFieldAdmissible p := by
  intro h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨x, -, hx1, hx2⟩ := h.infinitelyRamified ((p : ℝ) ^ (-1 : ℤ))
    (by rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ hp1)
  have h2 : ‖x‖ < (p : ℝ) ^ ((-1 : ℤ) + 1) := by simpa using hx2
  exact absurd ((Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 h2) (not_le.2 hx1)

/-- Characterisation, easiest instance: for `ℚ_p` over itself the Galois group is trivial, so the
`p`-adic Lie clause holds and admissibility is exactly infinite ramification.
Catalogue: nt-def-extensions-admissible-for-the-theory-of-norm-fields. -/
theorem padic_top_isNormFieldAdmissible_iff :
    (⊤ : IntermediateField ℚ_[p] ℚ_[p]).IsNormFieldAdmissible p ↔
      ∀ r : ℝ, r < 1 → ∃ x ∈ (⊤ : IntermediateField ℚ_[p] ℚ_[p]), r < ‖x‖ ∧ ‖x‖ < 1 := by
  refine ⟨fun h => h.infinitelyRamified, fun h => ⟨h, 0, 1, continuous_const, fun σ τ _ => ?_⟩⟩
  refine AlgEquiv.ext fun y => ?_
  have hy : algebraMap ℚ_[p] _ (y : ℚ_[p]) = y := Subtype.ext rfl
  rw [← hy, σ.commutes, τ.commutes]

end Admissible

section Cyclotomic

namespace PadicAlgCl

open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-power roots of unity of `ℚ̄_p`. -/
def muPPow : Set (PadicAlgCl p) := {x | ∃ n : ℕ, x ^ p ^ n = 1}

/-- The cyclotomic tower `K∞ = ℚ_p(μ_{p^∞}) ⊆ ℚ̄_p`. -/
noncomputable def cyclotomicTower : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] (muPPow p)

/-- `ℚ̄_p` has a primitive `pⁿ`-th root of unity. -/
theorem exists_isPrimitiveRoot_pow (n : ℕ) : ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ (p ^ n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _
    (degree_cyclotomic_pos (p ^ n) (PadicAlgCl p) (NeZero.pos _)).ne'
  exact ⟨z, (isRoot_cyclotomic_iff).1 hz⟩

/-- Roots of unity have absolute value `1`. -/
theorem norm_eq_one_of_pow_eq_one (ζ : PadicAlgCl p) {m : ℕ} (hm : m ≠ 0) (h : ζ ^ m = 1) :
    ‖ζ‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 this

/-- `|1 - ζ^a| ≤ |1 - ζ|` for `|ζ| = 1`. -/
theorem norm_one_sub_pow_le (ζ : PadicAlgCl p) (hζ : ‖ζ‖ = 1) (a : ℕ) :
    ‖1 - ζ ^ a‖ ≤ ‖1 - ζ‖ := by
  rw [← mul_neg_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    fun i _ => by rw [norm_pow, hζ, one_pow]

/-- `|1 - ζ_{p^{n+1}}|^{φ(p^{n+1})} = |Φ_{p^{n+1}}(1)| = 1/p`. -/
theorem norm_one_sub_pow_totient {ζ : PadicAlgCl p} (n : ℕ)
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖1 - ζ‖ ^ (p ^ (n + 1)).totient = (p : ℝ)⁻¹ := by
  have hpn : p ^ (n + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hnorm : ∀ μ ∈ primitiveRoots (p ^ (n + 1)) (PadicAlgCl p), ‖1 - μ‖ = ‖1 - ζ‖ := by
    intro μ hμ
    rw [mem_primitiveRoots (Nat.pos_of_ne_zero hpn)] at hμ
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
    obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    refine le_antisymm ?_ ?_
    · rw [← hi]
      exact norm_one_sub_pow_le p ζ (norm_eq_one_of_pow_eq_one p ζ hpn hζ.pow_eq_one) i
    · rw [← hj]
      exact norm_one_sub_pow_le p μ (norm_eq_one_of_pow_eq_one p μ hpn hμ.pow_eq_one) j
  have hprod := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [eval_one_cyclotomic_prime_pow, eval_prod] at hprod
  simp only [eval_sub, eval_X, eval_C] at hprod
  have := congrArg norm hprod
  rw [norm_prod, Finset.prod_congr rfl hnorm, Finset.prod_const, hζ.card_primitiveRoots] at this
  rw [← this, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_p]

/-- `ℚ_p(μ_{p^∞})` is infinitely ramified (`|1 - ζ_{p^n}| → 1`). -/
theorem cyclotomicTower_infinitelyRamified (r : ℝ) (hr : r < 1) :
    ∃ x ∈ cyclotomicTower p, r < ‖x‖ ∧ ‖x‖ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hpinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, max r 0 ^ m < (p : ℝ)⁻¹ :=
    exists_pow_lt_of_lt_one hpinv (max_lt hr zero_lt_one)
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_pow p (m + 1)
  have hN := norm_one_sub_pow_totient p m hζ
  have htot : m ≤ (p ^ (m + 1)).totient := by
    rw [Nat.totient_prime_pow_succ hp.out]
    calc m ≤ p ^ m := (Nat.lt_pow_self hp.out.one_lt).le
      _ ≤ p ^ m * (p - 1) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.out.one_lt)
  refine ⟨1 - ζ, sub_mem (one_mem _) (IntermediateField.subset_adjoin _ _ ⟨m + 1,
    hζ.pow_eq_one⟩), ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left r 0) (lt_of_not_ge fun h => ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) h (p ^ (m + 1)).totient
    rw [hN] at this
    exact absurd (this.trans (pow_le_pow_of_le_one (le_max_right _ _)
      (max_le hr.le zero_le_one) htot)) (not_le.2 hm)
  · refine lt_of_not_ge fun h => ?_
    have := one_le_pow₀ (n := (p ^ (m + 1)).totient) h
    rw [hN] at this
    exact absurd hpinv1 (not_lt.2 this)

/-- `ℚ_p`-automorphisms of `ℚ̄_p` permute the `p`-power roots of unity. -/
theorem muPPow_map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) : σ '' muPPow p ⊆ muPPow p := by
  rintro _ ⟨x, ⟨n, hn⟩, rfl⟩
  exact ⟨n, by rw [← map_pow, hn, map_one]⟩

/-- `ℚ_p(μ_{p^∞})/ℚ_p` is normal. -/
instance normal_cyclotomicTower : Normal ℚ_[p] (cyclotomicTower p) := by
  refine (IntermediateField.normal_iff_forall_map_le (L := PadicAlgCl p)).2 fun σ => ?_
  rw [cyclotomicTower, IntermediateField.adjoin_map]
  exact IntermediateField.adjoin.mono _ _ _ (muPPow_map p σ)

/-- The Galois closure `K∞'` of `K∞/ℚ_p` (which is `K∞`). -/
abbrev cyclotomicTowerClosure : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.normalClosure ℚ_[p] (cyclotomicTower p) (PadicAlgCl p)

/-- `K∞' = K∞`. -/
theorem cyclotomicTowerClosure_eq : cyclotomicTowerClosure p = cyclotomicTower p :=
  IntermediateField.normalClosure_of_normal (cyclotomicTower p)

/-- `μ_{p^∞} ⊆ K∞'`. -/
theorem muPPow_subset_cyclotomicTowerClosure : muPPow p ⊆ cyclotomicTowerClosure p := by
  rw [cyclotomicTowerClosure_eq]
  exact IntermediateField.subset_adjoin _ _

/-- `K∞'` contains all `pⁱ`-th roots of unity. -/
instance hasEnoughRootsOfUnity_cyclotomicTowerClosure (i : ℕ) :
    HasEnoughRootsOfUnity (cyclotomicTowerClosure p) (p ^ i) where
  prim := by
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_pow p i
    refine ⟨⟨ζ, muPPow_subset_cyclotomicTowerClosure p ⟨i, hζ.pow_eq_one⟩⟩, ?_⟩
    exact (IsPrimitiveRoot.coe_submonoidClass_iff (M := PadicAlgCl p)).1 hζ
  cyc := rootsOfUnity.isCyclic _ _

/-- `ℤ_p^× → GL_1(ℤ_p)`. -/
noncomputable def unitsToGLOne : ℤ_[p]ˣ →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[p] :=
  Units.map (Matrix.scalar (Fin 1) : ℤ_[p] →+* Matrix (Fin 1) (Fin 1) ℤ_[p]).toMonoidHom

/-- The cyclotomic character `Gal(K∞'/ℚ_p) → ℤ_p^× = GL_1(ℤ_p)`. -/
noncomputable def cyclotomicCharacterGL :
    (cyclotomicTowerClosure p ≃ₐ[ℚ_[p]] cyclotomicTowerClosure p) →*
      Matrix.GeneralLinearGroup (Fin 1) ℤ_[p] :=
  (unitsToGLOne p).comp ((cyclotomicCharacter (cyclotomicTowerClosure p) p).comp
    (MulSemiringAction.toRingAut _ (cyclotomicTowerClosure p)))

/-- The cyclotomic character is continuous for the Krull topology. -/
theorem continuous_cyclotomicCharacterGL : Continuous (cyclotomicCharacterGL p) := by
  rw [cyclotomicCharacterGL, MonoidHom.coe_comp]
  refine Continuous.comp ?_ (cyclotomicCharacter.continuous p ℚ_[p] (cyclotomicTowerClosure p))
  refine Continuous.units_map _ ?_
  have : Continuous (fun a : ℤ_[p] => Matrix.diagonal (fun _ : Fin 1 => a)) :=
    (continuous_pi fun _ => continuous_id).matrix_diagonal
  exact this.congr fun a => by simp [Matrix.scalar_apply]

/-- The cyclotomic character of `K∞' = ℚ_p(μ_{p^∞})` is injective. -/
theorem injective_cyclotomicCharacterGL : Function.Injective (cyclotomicCharacterGL p) := by
  refine (injective_iff_map_eq_one (cyclotomicCharacterGL p)).2 fun σ hσ => ?_
  have h1 : cyclotomicCharacter (cyclotomicTowerClosure p) p
      (MulSemiringAction.toRingAut _ _ σ) = 1 := by
    refine Units.map_injective (f := (Matrix.scalar (Fin 1) :
      ℤ_[p] →+* Matrix (Fin 1) (Fin 1) ℤ_[p]).toMonoidHom) (fun a b h => ?_) ?_
    · simpa using congrFun (congrFun h 0) 0
    · rw [map_one]; exact hσ
  have hroot : ∀ (y : cyclotomicTowerClosure p) (n : ℕ), y ^ p ^ n = 1 → σ y = y := by
    intro y n hy
    have := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ σ) y hy
    rw [h1, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hy,
      pow_one] at this
    exact this
  ext ⟨x, hx⟩
  have hx' : x ∈ cyclotomicTower p := cyclotomicTowerClosure_eq p ▸ hx
  have hle : cyclotomicTower p ≤ cyclotomicTowerClosure p := IntermediateField.le_normalClosure _
  change ((σ ⟨x, hx⟩ : cyclotomicTowerClosure p) : PadicAlgCl p) = x
  refine congrArg Subtype.val (IntermediateField.adjoin_induction (F := ℚ_[p])
    (s := muPPow p) (p := fun y hy => σ ⟨y, hle hy⟩ = ⟨y, hle hy⟩) ?_ ?_ ?_ ?_ ?_ hx')
  · rintro y ⟨n, hn⟩
    exact hroot _ n (Subtype.ext (by simpa using hn))
  · intro c
    exact σ.commutes c
  · intro a b ha hb iha ihb
    exact (map_add σ ⟨a, hle ha⟩ ⟨b, hle hb⟩).trans (by rw [iha, ihb])
  · intro a ha iha
    exact (map_inv₀ σ ⟨a, hle ha⟩).trans (by rw [iha])
  · intro a b ha hb iha ihb
    exact (map_mul σ ⟨a, hle ha⟩ ⟨b, hle hb⟩).trans (by rw [iha, ihb])

/-- The cyclotomic tower `K∞ = ℚ_p(μ_{p^∞}) ⊆ ℚ̄_p` is admissible for the theory of norm
fields, the source's example `K(μ_{p^∞})` for `K = ℚ_p`: it is infinitely ramified
(`|1 - ζ_{p^n}| = p^{-1/φ(p^n)} → 1`), and the cyclotomic character embeds its Galois group
continuously into `ℤ_p^× = GL_1(ℤ_p)`.
Catalogue: nt-def-extensions-admissible-for-the-theory-of-norm-fields. -/
theorem cyclotomicTower_isNormFieldAdmissible :
    (cyclotomicTower p).IsNormFieldAdmissible p where
  infinitelyRamified := cyclotomicTower_infinitelyRamified p
  isPAdicLie := ⟨1, cyclotomicCharacterGL p, continuous_cyclotomicCharacterGL p,
    injective_cyclotomicCharacterGL p⟩

end PadicAlgCl

end Cyclotomic

section Uniformizer

variable (p : ℕ) [Fact p.Prime]

/-- Non-instance: a tower of fields `O_{L_n}` has no canonical uniformiser (fields have no
irreducible elements).
Catalogue: nt-con-the-canonical-uniformizer-l-of-e-l. -/
theorem PreTilt.not_isNormFieldUniformizer_of_isField {O : Type*} [CommRing O]
    [Fact (¬IsUnit (p : O))] (a : Ideal O) (ha : Ideal.span {(p : O)} ≤ a) (OL : ℕ → Subring O)
    (nL : ℕ) (hF : ∀ n, IsField (OL n)) (x : PreTilt O p) :
    ¬ PreTilt.IsNormFieldUniformizer p a ha OL nL x := by
  intro h
  obtain ⟨π, hπ, -⟩ := h nL le_rfl
  obtain ⟨b, hb⟩ := (hF nL).mul_inv_cancel hπ.ne_zero
  exact hπ.not_isUnit (IsUnit.of_mul_eq_one b hb)

/-- `p` is not a unit of `ℤ_p`. -/
local instance instFactNotIsUnitPadicInt : Fact (¬IsUnit (p : ℤ_[p])) :=
  ⟨PadicInt.irreducible_p.not_isUnit⟩

/-- Instance: for the constant tower `O_{L_n} = ℤ_p` with uniformiser `p` and `a = pℤ_p`, the
element `0 ∈ R(ℤ_p/p)` qualifies: uniformisers are only recorded modulo `a`.
Catalogue: nt-con-the-canonical-uniformizer-l-of-e-l. -/
theorem PreTilt.zero_isNormFieldUniformizer_padicInt :
    PreTilt.IsNormFieldUniformizer p (Ideal.span {(p : ℤ_[p])}) le_rfl (fun _ => ⊤) 0 0 := by
  intro n _
  refine ⟨⟨p, trivial⟩, ?_, ?_⟩
  · exact (MulEquiv.irreducible_iff (Subring.topEquiv (R := ℤ_[p])).toMulEquiv
      (x := ⟨p, trivial⟩)).1 PadicInt.irreducible_p
  · rw [map_zero, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm

end Uniformizer

section Theta

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact (¬IsUnit (p : O))]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- Characterisation: `θ_L(X) = π_L`.
Catalogue: nt-con-the-map-l-k-l-x-e-l. -/
theorem PreTilt.normFieldTheta_X (j : k →+* ModP O p) (π : PreTilt O p)
    (hπ : IsNilpotent (PreTilt.coeff 0 π)) : PreTilt.normFieldTheta p j π hπ X = π :=
  Perfection.ext fun n => by
    let _ : UniformSpace k := ⊥
    let _ : UniformSpace (ModP O p) := ⊥
    exact (congrFun (coe_eval₂Hom (φ := (PreTilt.coeff n).comp (PreTilt.residueFieldEmbedding p j))
      continuous_of_discreteTopology (IsNilpotent.isTopologicallyNilpotent <|
        IsNilpotent.of_pow (m := p ^ n) <|
          (Perfection.coeffMonoidHom_pow_p_pow_self π n).symm ▸ hπ)) X).trans (eval₂_X _ _)

/-- Characterisation: `θ_L` is a `k_{L∞}`-algebra map, `θ_L(c) = c` for `c ∈ k_{L∞} ⊆ R`.
Catalogue: nt-con-the-map-l-k-l-x-e-l. -/
theorem PreTilt.normFieldTheta_C (j : k →+* ModP O p) (π : PreTilt O p)
    (hπ : IsNilpotent (PreTilt.coeff 0 π)) (c : k) :
    PreTilt.normFieldTheta p j π hπ (C c) = PreTilt.residueFieldEmbedding p j c :=
  Perfection.ext fun n => by
    let _ : UniformSpace k := ⊥
    let _ : UniformSpace (ModP O p) := ⊥
    exact (congrFun (coe_eval₂Hom (φ := (PreTilt.coeff n).comp (PreTilt.residueFieldEmbedding p j))
      continuous_of_discreteTopology (IsNilpotent.isTopologicallyNilpotent <|
        IsNilpotent.of_pow (m := p ^ n) <|
          (Perfection.coeffMonoidHom_pow_p_pow_self π n).symm ▸ hπ)) (C c)).trans
      (eval₂_C _ _ _)

end Theta

section Laurent

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact (¬IsUnit (p : O))]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- Characterisation: `π̂` is a unit of `Ã = W(Frac R)` (its inverse is `j_{K∞}(X⁻¹)`).
Catalogue: nt-con-the-embedding-j-k-of-a-completed-laurent-series-ring-into-w. -/
theorem PreTilt.LaurentSeriesEmbedding.isUnit_map {j : k →+* ModP O p} {π : PreTilt O p}
    {πhat : 𝕎 p (PreTilt O p)} (e : PreTilt.LaurentSeriesEmbedding p j π πhat) :
    IsUnit (WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) πhat) := by
  rw [← e.map_X]
  refine (IsUnit.map (algebraMap _ _) ?_).map e.toRingHom
  refine ⟨⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, ?_, ?_⟩, rfl⟩ <;>
    rw [HahnSeries.single_mul_single] <;> simp

/-- Non-instance: for `R` a domain there is no embedding with `π̂ = 0` (`X` is a unit of the
Laurent series ring, but `0` is not a unit of `W(Frac R)`).
Catalogue: nt-con-the-embedding-j-k-of-a-completed-laurent-series-ring-into-w. -/
theorem PreTilt.LaurentSeriesEmbedding.isEmpty_zero [IsDomain (PreTilt O p)]
    (j : k →+* ModP O p) (π : PreTilt O p) :
    IsEmpty (PreTilt.LaurentSeriesEmbedding p j π 0) :=
  ⟨fun e => by
    have h := e.isUnit_map
    rw [map_zero] at h
    exact not_isUnit_zero (M₀ := 𝕎 p (FractionRing (PreTilt O p))) h⟩

end Laurent

section WittRings

variable (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] [Fact (¬IsUnit (p : O))]

/-- `A_L^+ = W(R_L)` is a subring of `Ã_L = W(Frac(R_L))` through `W(R_L → Frac(R_L))`,
as the period rings `W(R) ⊆ W(Frac R)` are for `L = K̄`.
Catalogue: nt-def-witt-rings-a-l-and-a-l-attached-to-a-subextension-of-k-f0. -/
theorem wittVector_preTilt_map_fractionRing_injective :
    Function.Injective
      (WittVector.map (algebraMap (PreTilt O p) (FractionRing (PreTilt O p))) :
        𝕎 p (PreTilt O p) → 𝕎 p (FractionRing (PreTilt O p))) :=
  WittVector.map_injective _ (IsFractionRing.injective (PreTilt O p) (FractionRing (PreTilt O p)))

end WittRings

section CohenRing

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] [PerfectRing F p]

/-- `W(F) → F`, `x ↦ x_0`. -/
local instance fieldOfNormsCohenRing_instAlgebraWittVectorSelf : Algebra (𝕎 p F) F :=
  WittVector.constantCoeff.toAlgebra

/-- `W(F)` with `x ↦ x_0` is a Cohen ring of the perfect field `F`. -/
theorem wittVector_isCohenRing' : IsCohenRing p (𝕎 p F) F where
  surjective_algebraMap := WittVector.constantCoeff_surjective p
  ker_algebraMap := WittVector.ker_constantCoeff
  isAdicComplete := inferInstance
  isSMulRegular x y h := by
    have h' : (x - y) * (p : 𝕎 p F) = 0 := by
      rw [sub_mul, mul_comm x, mul_comm y]
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ h')
  charP := inferInstance

/-- Instance: for `E_K = E_L = F` perfect, `A_K = A_L = W(F)` with the identity embedding into
`W(F)` is a Cohen ring `A_L` with its embedding.
Catalogue: nt-con-the-cohen-ring-a-l-for-a-finite-extension-l-k. -/
theorem isNormFieldCohenRing_wittVector_id :
    IsNormFieldCohenRing p (𝕎 p F) F (𝕎 p F) F F (RingHom.id _) (RingHom.id _) where
  isCohenRingLift := ⟨wittVector_isCohenRing' p F, wittVector_isCohenRing' p F, inferInstance,
    inferInstance⟩
  comp_algebraMap := rfl
  constantCoeff_comp := rfl

omit [PerfectRing F p] in
/-- Non-instance: the Witt vector Frobenius `W(F) → W(F)` is compatible with itself on `A_K` but
lifts the inclusion `F → F` only if the Frobenius of `F` is the identity (`F = F_p`).
Catalogue: nt-con-the-cohen-ring-a-l-for-a-finite-extension-l-k. -/
theorem pow_eq_self_of_isNormFieldCohenRing_frobenius
    (h : IsNormFieldCohenRing p (𝕎 p F) F (𝕎 p F) F F WittVector.frobenius WittVector.frobenius)
    (x : F) : x ^ p = x := by
  obtain ⟨w, rfl⟩ := WittVector.constantCoeff_surjective p x
  have h1 := RingHom.congr_fun h.constantCoeff_comp w
  have h2 := WittVector.coeff_frobenius_charP p w 0
  simp only [RingHom.comp_apply, WittVector.constantCoeff_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at h1
  rw [WittVector.constantCoeff_apply, ← h2]
  exact h1

end CohenRing

namespace LaurentPrepWitness

section Laurent

variable (p : ℕ) [hp : Fact p.Prime]

/-- Two ring maps out of `A⟦X⟧` that agree on constants and on `X`, with `X` sent to a
nilpotent element, agree. -/
theorem powerSeries_ringHom_ext_of_nilpotent {A S : Type*} [CommRing A] [CommRing S]
    {h₁ h₂ : A⟦X⟧ →+* S} (hC : h₁.comp C = h₂.comp C) (hX : h₁ X = h₂ X) {N : ℕ}
    (hN : h₁ X ^ N = 0) : h₁ = h₂ := by
  have hpol : h₁.comp (Polynomial.coeToPowerSeries.ringHom) =
      h₂.comp (Polynomial.coeToPowerSeries.ringHom) :=
    Polynomial.ringHom_ext (fun a => by simpa using congrArg (· a) hC) (by simpa using hX)
  ext1 f
  obtain ⟨g, hg⟩ : X ^ N ∣ f - (trunc N f : A⟦X⟧) := by
    refine (X_pow_dvd_iff).2 fun m hm => ?_
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
  have hN' : h₂ X ^ N = 0 := hX ▸ hN
  have e : f = (trunc N f : A⟦X⟧) + X ^ N * g := by rw [← hg]; ring
  have h1 := congrArg (· (trunc N f)) hpol
  simp only [RingHom.comp_apply] at h1
  rw [e, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hN, hN', zero_mul, zero_mul,
    add_zero, add_zero]
  exact h1

/-- Evaluation of `A⟦X⟧` at a nilpotent element. -/
noncomputable def evalNil {A S : Type*} [CommRing A] [CommRing S] (φ : A →+* S) (a : S)
    (ha : IsNilpotent a) : A⟦X⟧ →+* S :=
  letI : UniformSpace A := ⊥
  letI : UniformSpace S := ⊥
  eval₂Hom (φ := φ) continuous_of_discreteTopology ha.isTopologicallyNilpotent

theorem evalNil_C {A S : Type*} [CommRing A] [CommRing S] (φ : A →+* S) (a : S)
    (ha : IsNilpotent a) (c : A) : evalNil φ a ha (C c) = φ c := by
  let _ : UniformSpace A := ⊥
  let _ : UniformSpace S := ⊥
  exact (congrFun (coe_eval₂Hom (φ := φ) continuous_of_discreteTopology
    ha.isTopologicallyNilpotent) (C c)).trans (eval₂_C _ _ _)

theorem evalNil_X {A S : Type*} [CommRing A] [CommRing S] (φ : A →+* S) (a : S)
    (ha : IsNilpotent a) : evalNil φ a ha X = a := by
  let _ : UniformSpace A := ⊥
  let _ : UniformSpace S := ⊥
  exact (congrFun (coe_eval₂Hom (φ := φ) continuous_of_discreteTopology
    ha.isTopologicallyNilpotent) X).trans (eval₂_X _ _)

variable (k : Type*) [CommRing k]

/-- `k⟦X⟧ / (X^N)`. -/
abbrev Trunc (N : ℕ) : Type _ := k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧) ^ N}

theorem coeff_eq_of_mk_eq {N m : ℕ} (hm : m < N) {a b : k⟦X⟧}
    (h : Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N}) a = Ideal.Quotient.mk _ b) :
    coeff m a = coeff m b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have := (X_pow_dvd_iff.1 h) m hm
  rwa [map_sub, sub_eq_zero] at this

theorem span_X_pow_le {M N : ℕ} (h : M ≤ N) :
    Ideal.span {(X : k⟦X⟧) ^ N} ≤ Ideal.span {(X : k⟦X⟧) ^ M} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X h)

/-- `X` is nilpotent in `W(k⟦X⟧/(X^N))` through its Teichmüller lift. -/
theorem isNilpotent_teichmuller_X (N : ℕ) :
    IsNilpotent (WittVector.teichmuller p (Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N}) X)) :=
  ⟨N, by
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      WittVector.teichmuller_zero]⟩

/-- `W(k)⟦X⟧ → W(k⟦X⟧/(X^N))`, `X ↦ [X]`. -/
noncomputable def truncEval (N : ℕ) : (WittVector p k)⟦X⟧ →+* WittVector p (Trunc k N) :=
  evalNil (WittVector.map ((Ideal.Quotient.mk _).comp C)) _ (isNilpotent_teichmuller_X p k N)

theorem truncEval_C (N : ℕ) (c : WittVector p k) :
    truncEval p k N (C c) = WittVector.map ((Ideal.Quotient.mk _).comp C) c :=
  evalNil_C _ _ _ c

theorem truncEval_X (N : ℕ) :
    truncEval p k N X = WittVector.teichmuller p (Ideal.Quotient.mk _ X) :=
  evalNil_X _ _ _

theorem map_comp_witt {A B D : Type*} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B)
    (g : B →+* D) : (WittVector.map g).comp (WittVector.map (p := p) f) =
      WittVector.map (g.comp f) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]

/-- The evaluations are compatible with `k⟦X⟧/(X^N) → k⟦X⟧/(X^M)`. -/
theorem truncEval_compat {M N : ℕ} (h : M ≤ N) :
    (WittVector.map (Ideal.Quotient.factor (span_X_pow_le k h))).comp (truncEval p k N) =
      truncEval p k M := by
  refine powerSeries_ringHom_ext_of_nilpotent (RingHom.ext fun c => ?_) ?_
    (N := M) ?_
  · simp only [RingHom.comp_apply, truncEval_C, ← RingHom.comp_apply (WittVector.map _),
      map_comp_witt]
    rfl
  · rw [RingHom.comp_apply, truncEval_X, truncEval_X, WittVector.map_teichmuller]
    rfl
  · rw [RingHom.comp_apply, truncEval_X, WittVector.map_teichmuller, ← map_pow,
      Ideal.Quotient.factor_mk, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      WittVector.teichmuller_zero]

/-- A representative in `k⟦X⟧` of a class in `k⟦X⟧/(X^N)`. -/
noncomputable def rep {N : ℕ} (q : Trunc k N) : k⟦X⟧ :=
  Function.surjInv Ideal.Quotient.mk_surjective q

theorem mk_rep {N : ℕ} (q : Trunc k N) : Ideal.Quotient.mk _ (rep k q) = q :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective q

/-- The function underlying `W(k)⟦X⟧ → W(k⟦X⟧)`, `X ↦ [X]`. -/
noncomputable def limEvalFun (f : (WittVector p k)⟦X⟧) : WittVector p k⟦X⟧ :=
  WittVector.mk p fun n =>
    PowerSeries.mk fun m => coeff m (rep k ((truncEval p k (m + 1) f).coeff n))

theorem map_mk_limEvalFun (N : ℕ) (f : (WittVector p k)⟦X⟧) :
    WittVector.map (Ideal.Quotient.mk _) (limEvalFun p k f) = truncEval p k N f := by
  ext n
  rw [WittVector.map_coeff, ← mk_rep k ((truncEval p k N f).coeff n), Ideal.Quotient.eq,
    Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, limEvalFun, WittVector.coeff_mk, coeff_mk]
  apply coeff_eq_of_mk_eq k (Nat.lt_succ_self m)
  rw [mk_rep, ← truncEval_compat p k (Nat.succ_le_of_lt hm), RingHom.comp_apply,
    WittVector.map_coeff]
  nth_rewrite 1 [← mk_rep k ((truncEval p k N f).coeff n)]
  exact Ideal.Quotient.factor_mk _ _

theorem ext_of_map_mk {x y : WittVector p k⟦X⟧}
    (h : ∀ N, WittVector.map (Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N})) x =
      WittVector.map (Ideal.Quotient.mk _) y) : x = y := by
  ext n m
  have := congrArg (fun z => WittVector.coeff z n) (h (m + 1))
  simp only [WittVector.map_coeff] at this
  exact coeff_eq_of_mk_eq k (Nat.lt_succ_self m) this

/-- `W(k)⟦X⟧ → W(k⟦X⟧)`, `c ↦ W(C)(c)`, `X ↦ [X]`: the `X`-adic limit of the evaluations
`W(k)⟦X⟧ → W(k⟦X⟧/(X^N))` at the nilpotent `[X]`. -/
noncomputable def limEval : (WittVector p k)⟦X⟧ →+* WittVector p k⟦X⟧ where
  toFun := limEvalFun p k
  map_one' := ext_of_map_mk p k fun N => by rw [map_mk_limEvalFun, map_one, map_one]
  map_mul' f g := ext_of_map_mk p k fun N => by
    rw [map_mk_limEvalFun, map_mul, map_mul, map_mk_limEvalFun, map_mk_limEvalFun]
  map_zero' := ext_of_map_mk p k fun N => by rw [map_mk_limEvalFun, map_zero, map_zero]
  map_add' f g := ext_of_map_mk p k fun N => by
    rw [map_mk_limEvalFun, map_add, map_add, map_mk_limEvalFun, map_mk_limEvalFun]

theorem limEval_C (c : WittVector p k) : limEval p k (C c) = WittVector.map C c :=
  ext_of_map_mk p k fun N => by
    show WittVector.map _ (limEvalFun p k (C c)) = _
    rw [map_mk_limEvalFun, truncEval_C,
      ← RingHom.comp_apply (WittVector.map _), map_comp_witt]

theorem limEval_X : limEval p k X = WittVector.teichmuller p X :=
  ext_of_map_mk p k fun N => by
    show WittVector.map _ (limEvalFun p k X) = _
    rw [map_mk_limEvalFun, truncEval_X,
      WittVector.map_teichmuller]

/-- The maps `Â → A/I^n` of the `I`-adic completion are compatible. -/
theorem factorPow_comp_evalₐ {A : Type*} [CommRing A] (I : Ideal A) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow I h).comp (AdicCompletion.evalₐ I n).toRingHom =
      (AdicCompletion.evalₐ I m).toRingHom := by
  ext x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk]
  have := AdicCompletion.AdicCauchySequence.mk_eq_mk h s
  rw [Submodule.Quotient.eq] at this
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  simpa using this

/-- The maps `Â → A/I^n → B/J^n` induced by `φ : A → B` with `φ(I) ⊆ J`. -/
noncomputable def adicQuot {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (φ : A →+* B) (hIJ : I.map φ ≤ J) (n : ℕ) : AdicCompletion I A →+* B ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) φ (Ideal.le_comap_of_map_le
    (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hIJ n))).comp
      (AdicCompletion.evalₐ I n).toRingHom

theorem adicQuot_compat {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (φ : A →+* B) (hIJ : I.map φ ≤ J) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow J h).comp (adicQuot I J φ hIJ n) = adicQuot I J φ hIJ m := by
  rw [adicQuot, adicQuot, ← factorPow_comp_evalₐ I h, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  ext x
  simp [Ideal.Quotient.factorPow]

/-- A ring map `A → B` extends to the `I`-adic completion of `A` when `B` is
`J`-adically complete and `I` maps into `J`. -/
noncomputable def adicExtend {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    [IsAdicComplete J B] (φ : A →+* B) (hIJ : I.map φ ≤ J) : AdicCompletion I A →+* B :=
  IsAdicComplete.liftRingHom J (adicQuot I J φ hIJ) (adicQuot_compat I J φ hIJ)

theorem adicExtend_algebraMap {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A)
    (J : Ideal B) [IsAdicComplete J B] (φ : A →+* B) (hIJ : I.map φ ≤ J) (x : A) :
    adicExtend I J φ hIJ (algebraMap A (AdicCompletion I A) x) = φ x := by
  refine congrFun (IsHausdorff.funext' J (f := fun y => adicExtend I J φ hIJ
    (algebraMap A (AdicCompletion I A) y)) (g := φ) fun n y => ?_) x
  rw [adicExtend, IsAdicComplete.mk_liftRingHom, adicQuot]
  simp [AdicCompletion.algebraMap_apply]

end Laurent

section Model

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

instance charPLaurentSeries : CharP (LaurentSeries k) p :=
  charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := k)) p

/-- The perfect field `L = k((X))^{perf}`, playing `O` (so `R = R(L/p) = L`). -/
abbrev PerfLaurent : Type _ := PerfectClosure (LaurentSeries k) p

instance factNotIsUnitPerfLaurent : Fact (¬IsUnit (p : PerfLaurent p k)) :=
  ⟨by rw [CharP.cast_eq_zero]; exact not_isUnit_zero⟩

/-- `k⟦X⟧ → k((X)) → L`. -/
noncomputable def powerSeriesToPerf : k⟦X⟧ →+* PerfLaurent p k :=
  (PerfectClosure.of (LaurentSeries k) p).comp (HahnSeries.ofPowerSeries ℤ k)

/-- `L → R = R(L/p)`, `x ↦ (x^{1/p^n} mod p)_n`. -/
noncomputable def perfToPreTilt : PerfLaurent p k →+* PreTilt (PerfLaurent p k) p :=
  Perfection.lift p (PerfLaurent p k) (ModP (PerfLaurent p k) p) (Ideal.Quotient.mk _)

/-- `k⟦X⟧ → R`, `X ↦ π := (X^{1/p^n})_n`. -/
noncomputable def powerSeriesToPreTilt : k⟦X⟧ →+* PreTilt (PerfLaurent p k) p :=
  (perfToPreTilt p k).comp (powerSeriesToPerf p k)

/-- The embedding `k → O/p` of the residue field. -/
noncomputable def residueMap : k →+* ModP (PerfLaurent p k) p :=
  (Ideal.Quotient.mk _).comp ((powerSeriesToPerf p k).comp C)

theorem residueFieldEmbedding_eq :
    PreTilt.residueFieldEmbedding p (residueMap p k) = (powerSeriesToPreTilt p k).comp C := by
  rw [PreTilt.residueFieldEmbedding]
  refine (Perfection.lift p k (ModP (PerfLaurent p k) p)).symm.injective ?_
  rw [Equiv.symm_apply_apply]
  ext c
  rfl

/-- The element `π = (X^{1/p^n})_n ∈ R`. -/
noncomputable def piR : PreTilt (PerfLaurent p k) p := powerSeriesToPreTilt p k X

omit [PerfectRing k p] in
theorem isUnit_piR : IsUnit (piR p k) := by
  refine IsUnit.map (perfToPreTilt p k) (isUnit_iff_ne_zero.2 ?_)
  rw [powerSeriesToPerf, RingHom.comp_apply, HahnSeries.ofPowerSeries_X]
  exact (map_ne_zero (PerfectClosure.of _ p)).2 (HahnSeries.single_ne_zero one_ne_zero)

/-- `W(k)⟦X⟧ → W(R)`, `X ↦ [π]`. -/
noncomputable def powerSeriesToWitt : (WittVector p k)⟦X⟧ →+* WittVector p
    (PreTilt (PerfLaurent p k) p) :=
  (WittVector.map (powerSeriesToPreTilt p k)).comp (limEval p k)

omit [PerfectRing k p] in
theorem isUnit_powerSeriesToWitt (y : Submonoid.powers (X : (WittVector p k)⟦X⟧)) :
    IsUnit (powerSeriesToWitt p k y) := by
  obtain ⟨n, hn⟩ := y.2
  rw [← hn, map_pow]
  refine IsUnit.pow n ?_
  rw [powerSeriesToWitt, RingHom.comp_apply, limEval_X, WittVector.map_teichmuller]
  exact (isUnit_piR p k).map (WittVector.teichmuller p)

/-- `W(k)((X)) → W(R)`, `X ↦ [π]` (a unit). -/
noncomputable def laurentToWitt : LaurentSeries (WittVector p k) →+* WittVector p
    (PreTilt (PerfLaurent p k) p) :=
  IsLocalization.lift (M := Submonoid.powers X) (isUnit_powerSeriesToWitt p k)

theorem laurentToWitt_ofPowerSeries (f : (WittVector p k)⟦X⟧) :
    laurentToWitt p k (HahnSeries.ofPowerSeries ℤ _ f) = powerSeriesToWitt p k f :=
  IsLocalization.lift_eq _ f

theorem map_span_p_le :
    (Ideal.span {(p : LaurentSeries (WittVector p k))}).map (laurentToWitt p k) ≤
      Ideal.span {(p : WittVector p (PreTilt (PerfLaurent p k) p))} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- `j_{K∞}` on the completion, with values in `W(R)`. -/
noncomputable def completionToWitt : AdicCompletion (Ideal.span {(p : LaurentSeries
    (WittVector p k))}) (LaurentSeries (WittVector p k)) →+* WittVector p
      (PreTilt (PerfLaurent p k) p) :=
  adicExtend _ _ (laurentToWitt p k) (map_span_p_le p k)

theorem completionToWitt_ofPowerSeries (f : (WittVector p k)⟦X⟧) :
    completionToWitt p k (algebraMap _ _ (HahnSeries.ofPowerSeries ℤ _ f)) =
      powerSeriesToWitt p k f := by
  rw [completionToWitt, adicExtend_algebraMap, laurentToWitt_ofPowerSeries]

end Model

end LaurentPrepWitness

namespace LaurentPrepWitness

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- The embedding `j : W(k)⟦X⟧{X⁻¹} → W(Frac R)`, `X ↦ [π]`, for `O = L = k((X))^{perf}`
(`R = L`, `π = (X^{1/p^n})_n`, `π̂ = [π]`).
Catalogue: nt-con-the-embedding-j-k-of-a-completed-laurent-series-ring-into-w. -/
noncomputable def laurentSeriesEmbedding :
    PreTilt.LaurentSeriesEmbedding p (residueMap p k) (piR p k)
      (WittVector.teichmuller p (piR p k)) where
  toRingHom := (WittVector.map (algebraMap _ _)).comp (completionToWitt p k)
  constantCoeff_lift := WittVector.teichmuller_coeff_zero p _
  map_C c := by
    rw [RingHom.comp_apply, ← HahnSeries.ofPowerSeries_C, completionToWitt_ofPowerSeries,
      residueFieldEmbedding_eq, powerSeriesToWitt, RingHom.comp_apply, limEval_C,
      ← RingHom.comp_apply (WittVector.map _), map_comp_witt, ← RingHom.comp_apply,
      map_comp_witt, RingHom.comp_assoc]
  map_X := by
    rw [RingHom.comp_apply, ← HahnSeries.ofPowerSeries_X, completionToWitt_ofPowerSeries,
      powerSeriesToWitt, RingHom.comp_apply, limEval_X, WittVector.map_teichmuller]
    rfl
  mem_range F := ⟨_, rfl⟩

end LaurentPrepWitness

/-- Example: `j_{K∞}` for `p = 3`, `k = F_3`, `O = F_3((X))^{perf}`: the embedding
`W(F_3)⟦X⟧{X⁻¹} → W(Frac R)`, `X ↦ [π]`, `π = (X^{1/3^n})_n ∈ R = R(O/3)`, a unit.
Catalogue: nt-con-the-embedding-j-k-of-a-completed-laurent-series-ring-into-w. -/
noncomputable def laurentSeriesEmbedding_three_prepWitness :
    PreTilt.LaurentSeriesEmbedding 3 (LaurentPrepWitness.residueMap 3 (ZMod 3))
      (LaurentPrepWitness.piR 3 (ZMod 3))
      (WittVector.teichmuller 3 (LaurentPrepWitness.piR 3 (ZMod 3))) :=
  LaurentPrepWitness.laurentSeriesEmbedding 3 (ZMod 3)

section Agreement

variable (p : ℕ) [Fact p.Prime]

attribute [local instance] fieldOfNormsCohenRing_instAlgebraWittVectorSelf

/-- Agreement: for `E` perfect of characteristic `p`, `O_E = W(E)` (reduction
`x ↦ x_0`) with the Witt vector Frobenius is a pair `(O_E, ϕ)` of the source: `IsCohenRing` holds
(`O_E` is `p`-adically complete and separated, `p`-torsion free, with `O_E/p = E`) and `ϕ` lifts
the Frobenius `ϕ_E` of `E` on the residue field.
Catalogue: nt-def-cohen-ring-2. -/
theorem isCohenRing_wittVector_and_isFrobeniusLift (E : Type*) [Field E] [CharP E p]
    [PerfectRing E p] :
    IsCohenRing p (𝕎 p E) E ∧ (WittVector.frobenius : 𝕎 p E →+* 𝕎 p E).IsFrobeniusLift p E :=
  ⟨wittVector_isCohenRing' p E, fun x => by
    simp only [RingHom.algebraMap_toAlgebra, WittVector.constantCoeff_apply]
    exact WittVector.coeff_frobenius_charP p x 0⟩

/-- Agreement: the Frobenius `φ` of `A_L^+ = W(R_L)`, `R_L = PreTilt O_L p`, is Mathlib's
`WittVector.frobenius`; as `R_L` has characteristic `p` it is the coordinatewise `p`-th power
`W(x ↦ xᵖ)`, and it is bijective since `R_L` is perfect.
Catalogue: nt-def-witt-rings-a-l-and-a-l-attached-to-a-subextension-of-k-f0. -/
theorem wittVector_preTilt_frobenius_agreement (O : Type*) [CommRing O]
    [Fact (¬IsUnit (p : O))] :
    (∀ (x : 𝕎 p (PreTilt O p)) (n : ℕ), (WittVector.frobenius x).coeff n = x.coeff n ^ p) ∧
      Function.Bijective (WittVector.frobenius : 𝕎 p (PreTilt O p) → 𝕎 p (PreTilt O p)) := by
  refine ⟨WittVector.coeff_frobenius_charP p, ?_⟩
  rw [WittVector.frobenius_eq_map_frobenius]
  exact ⟨WittVector.map_injective _ (bijective_frobenius (PreTilt O p) p).1,
    WittVector.map_surjective _ (bijective_frobenius (PreTilt O p) p).2⟩

end Agreement

