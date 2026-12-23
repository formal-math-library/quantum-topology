import Canon.NumberTheory.PAdicHodge.DiscretePhiNModule
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Topology.Order

open TensorProduct Module PhiNGModule
open scoped Isocrystal

noncomputable section

namespace DiscretePhiNModuleSanity

/-- The Galois group `Gal(ℚ₂/ℚ₂)`. -/
abbrev Gal := ℚ_[2] ≃ₐ[ℚ_[2]] ℚ_[2]

lemma gal_smul (g : Gal) (a : ℚ_[2]) : g • a = a := g.commutes a

lemma hGal :
    ∀ (g : Gal) (a : ℚ_[2]), algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a :=
  fun g a => by simp

lemma hσGal : ∀ (g : Gal) (a : ℚ_[2]), RingHom.id ℚ_[2] (g • a) = g • RingHom.id ℚ_[2] a :=
  fun _ _ => rfl

/-- The trivial semilinear action of `Gal` on a `ℚ₂`-space. -/
def trivAct (D : Type) [AddCommGroup D] [Module ℚ_[2] D] (g : Gal) :
    D →ₛₗ[MulSemiringAction.toRingHom Gal ℚ_[2] g] D where
  toFun d := d
  map_add' _ _ := rfl
  map_smul' a d := by
    show a • d = (g • a) • d
    rw [gal_smul]

/-- `D` with `φ = id`, `N = 0` and trivial `Gal`-action. -/
def idModule (D : Type) [AddCommGroup D] [Module ℚ_[2] D] :
    PhiNGModule 2 (RingHom.id ℚ_[2]) Gal D where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act := trivAct D
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl

/-- `D = ℚ₂²`, `φ = diag(1, 2)`, `N(x, y) = (y, 0)`, trivial `Gal`-action. -/
def monodromyExample : PhiNGModule 2 (RingHom.id ℚ_[2]) Gal (ℚ_[2] × ℚ_[2]) where
  phi := LinearMap.prodMap LinearMap.id ((2 : ℚ_[2]) • LinearMap.id)
  phi_injective u w huw :=
    Prod.ext (by simpa using congrArg Prod.fst huw) (by simpa using congrArg Prod.snd huw)
  monodromy := LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2] ∘ₗ LinearMap.snd ℚ_[2] ℚ_[2] ℚ_[2]
  monodromy_phi d := by ext <;> simp
  act := trivAct (ℚ_[2] × ℚ_[2])
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl

lemma monodromyExample_bijective : Function.Bijective monodromyExample.phi :=
  ⟨monodromyExample.phi_injective, fun y => ⟨(y.1, y.2 / 2), Prod.ext rfl (by
    show (2 : ℚ_[2]) • (y.2 / 2) = y.2
    rw [smul_eq_mul]
    field_simp)⟩⟩

/-- The unit object over `Gal`. -/
abbrev unitGal : PhiNGModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] :=
  PhiNGModule.unit 2 (RingHom.id ℚ_[2]) Gal hσGal

lemma unitGal_bijective : Function.Bijective unitGal.phi :=
  ⟨unitGal.phi_injective, fun y => ⟨y, rfl⟩⟩

/-- The group `C₂ = S₂`, acting trivially on `ℚ₂`, with the indiscrete topology. -/
abbrev C₂ := Equiv.Perm (Fin 2)

instance : MulSemiringAction C₂ ℚ_[2] where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : TopologicalSpace C₂ := ⊤

lemma c2_smul (g : C₂) (a : ℚ_[2]) : g • a = a := rfl

lemma hC₂ :
    ∀ (g : C₂) (a : ℚ_[2]), algebraMap ℚ_[2] ℚ_[2] (g • a) = g • algebraMap ℚ_[2] ℚ_[2] a :=
  fun _ _ => rfl

/-- The nontrivial element of `C₂`. -/
abbrev τ₂ : C₂ := Equiv.swap 0 1

/-- `D = ℚ₂`, `φ = 1`, `N = 0`, `g ∈ C₂` acting by its sign. -/
def signModule : PhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act g :=
    { toFun := fun d => ((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * d
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun a d => by
        show ((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * (a * d) =
          a * (((Equiv.Perm.sign g : ℤ) : ℚ_[2]) * d)
        ring }
  act_one d := by simp
  act_mul g h d := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Units.val_mul, Int.cast_mul]
    ring
  act_phi _ _ := rfl
  act_monodromy _ _ := by simp

/-- `D = ℚ₂`, `φ = 1`, `N = 0`, `C₂` acting trivially. -/
def trivC₂ : PhiNGModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act g := { toFun := fun d => d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl

lemma signModule_act_τ₂ : signModule.act τ₂ 1 = -1 := by
  simp [signModule]

/-- The filtration with a single jump at `h`. -/
def jumpFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h i : ℤ) : Submodule K V :=
  if i ≤ h then ⊤ else ⊥

/-- The sign module with the filtration jumping at `0`. -/
def signFiltered : FilteredPhiNModule 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] hC₂ ℚ_[2] where
  toPhiNGModule := signModule
  fil := jumpFil 0
  fil_antitone i j hij := by
    unfold jumpFil; split_ifs <;> first | omega | exact le_rfl | exact le_top
  iSup_fil := eq_top_iff.2 (le_iSup_of_le 0 (by simp [jumpFil]))
  iInf_fil := eq_bot_iff.2 (iInf_le_of_le 1 (by simp [jumpFil]))
  map_mem_fil g i x hx := by
    unfold jumpFil at *
    split_ifs at * with hi
    · exact Submodule.mem_top
    · rw [Submodule.mem_bot] at *; subst hx; exact map_zero _

/-- The rank-one filtered module over `Gal`, `φ = 1`, `N = 0`, filtration jumping at `0`. -/
def idFiltered : FilteredPhiNModule 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal ℚ_[2] where
  toPhiNGModule := idModule ℚ_[2]
  fil := jumpFil 0
  fil_antitone i j hij := by
    unfold jumpFil; split_ifs <;> first | omega | exact le_rfl | exact le_top
  iSup_fil := eq_top_iff.2 (le_iSup_of_le 0 (by simp [jumpFil]))
  iInf_fil := eq_bot_iff.2 (iInf_le_of_le 1 (by simp [jumpFil]))
  map_mem_fil g i x hx := by
    unfold jumpFil at *
    split_ifs at * with hi
    · exact Submodule.mem_top
    · rw [Submodule.mem_bot] at *; subst hx; exact map_zero _

section Setting

variable {p : ℕ} [Fact p.Prime] {L₀ L G : Type*} [Field L₀] [Field L] [Algebra L₀ L] [Group G]
  [MulSemiringAction G L₀] [MulSemiringAction G L]

/-- In characteristic zero the ring of integers `𝒪_{L₀}` is a proper valuation ring (`p` is not
invertible in it). -/
theorem integers_ne_top {k : Type*} [Field k] [CharP k p] [PerfectRing k p] [Algebra K(p, k) L₀]
    [CharZero L₀] (S : UnramifiedFrobenius p k L₀ L G) : S.integers ≠ ⊤ := by
  intro h
  have hp : (p : S.integers) ∈ IsLocalRing.maximalIdeal S.integers := by
    rw [S.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _
  have hinv : (p : L₀)⁻¹ ∈ S.integers := by rw [h]; exact ValuationSubring.mem_top _
  have hp0 : (p : L₀) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hp))
    (IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hp0)))

/-- For `k = 𝔽_p` (`K₀ = Frac W(𝔽_p)`), `σ` fixes `K₀`: the Frobenius of `W(𝔽_p)` is trivial. -/
theorem σ_algebraMap_zmod [Algebra K(p, ZMod p) L₀] (S : UnramifiedFrobenius p (ZMod p) L₀ L G)
    (x : K(p, ZMod p)) : S.σ (algebraMap _ L₀ x) = algebraMap _ L₀ x := by
  have h : WittVector.frobeniusEquiv p (ZMod p) = RingEquiv.refl _ :=
    RingEquiv.ext fun y => WittVector.frobenius_zmodp p y
  rw [S.σ_algebraMap, WittVector.FractionRing.frobenius, h,
    IsFractionRing.ringEquivOfRingEquiv_refl]
  rfl

/-- In characteristic zero `𝒪_L` is a proper valuation ring too: `𝒪_{L₀} = 𝒪_L ∩ L₀` and
`𝒪_{L₀} ≠ L₀`. -/
theorem integersL_ne_top {k : Type*} [Field k] [CharP k p] [PerfectRing k p] [Algebra K(p, k) L₀]
    [CharZero L₀] (S : UnramifiedFrobenius p k L₀ L G) : S.integersL ≠ ⊤ := by
  intro h
  refine integers_ne_top S (eq_top_iff.2 fun x _ => ?_)
  rw [← S.comap_integersL, ValuationSubring.mem_comap, h]
  exact ValuationSubring.mem_top _

/-- `W(k) ⊆ 𝒪_{L₀} ⊆ 𝒪_L`: every Witt vector lands in the valuation ring of `L`. -/
theorem algebraMap_witt_mem_integersL {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    [Algebra K(p, k) L₀] (S : UnramifiedFrobenius p k L₀ L G) (w : WittVector p k) :
    algebraMap L₀ L (algebraMap K(p, k) L₀ (algebraMap (WittVector p k) K(p, k) w)) ∈
      S.integersL := by
  rw [← ValuationSubring.mem_comap, S.comap_integersL]
  exact S.algebraMap_witt_mem w

/-- `k_{L₀} = k_L`: every residue class of `𝒪_L` is the class of an element of `𝒪_{L₀}`. -/
theorem residue_surjective' {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    [Algebra K(p, k) L₀] (S : UnramifiedFrobenius p k L₀ L G) (y : S.integersL) :
    ∃ x ∈ S.integers, ∃ hx : algebraMap L₀ L x ∈ S.integersL,
      IsLocalRing.residue S.integersL y = IsLocalRing.residue S.integersL ⟨_, hx⟩ := by
  obtain ⟨x, hx, hxy⟩ := S.residue_surjective y y.2
  have hx' : algebraMap L₀ L x ∈ S.integersL := by
    rw [← ValuationSubring.mem_comap, S.comap_integersL]; exact hx
  exact ⟨x, hx, hx', Ideal.Quotient.eq.2 (ValuationSubring.coe_mem_nonunits_iff.1 hxy)⟩

end Setting

section Model

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_p` as a valuation subring of `ℚ_p`. -/
def padicIntegers : ValuationSubring ℚ_[p] where
  toSubring := PadicInt.subring p
  mem_or_inv_mem' x := by
    show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    rw [norm_inv]
    rcases le_total ‖x‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)

/-- `W(𝔽_p) ≅ ℤ_p ⊆ ℚ_p`, an injective ring map. -/
def wittToPadic : WittVector p (ZMod p) →+* ℚ_[p] :=
  PadicInt.Coe.ringHom.comp (WittVector.equiv p).toRingHom

lemma wittToPadic_injective : Function.Injective (wittToPadic p) :=
  Subtype.val_injective.comp (WittVector.equiv p).injective

/-- `K₀ = Frac W(𝔽_p) → ℚ_p`, extending `W(𝔽_p) ≅ ℤ_p`. -/
instance algebraK0Padic : Algebra K(p, ZMod p) ℚ_[p] :=
  (IsFractionRing.lift (wittToPadic_injective p)).toAlgebra

/-- `K₀ = Frac W(𝔽_p) → ℚ_p` is surjective (`ℚ_p = Frac ℤ_p`). -/
lemma algebraMapK0Padic_surjective : Function.Surjective (algebraMap K(p, ZMod p) ℚ_[p]) := by
  intro z
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective ℤ_[p] z
  have h : ∀ w : ℤ_[p], algebraMap K(p, ZMod p) ℚ_[p]
      (algebraMap (WittVector p (ZMod p)) _ ((WittVector.equiv p).symm w)) =
        algebraMap ℤ_[p] _ w := fun w => by
    change IsFractionRing.lift (wittToPadic_injective p) _ = _
    rw [IsFractionRing.lift_algebraMap]
    change ((WittVector.equiv p ((WittVector.equiv p).symm w) : ℤ_[p]) : ℚ_[p]) = _
    rw [RingEquiv.apply_symm_apply]; rfl
  exact ⟨algebraMap _ _ ((WittVector.equiv p).symm x) /
    algebraMap _ _ ((WittVector.equiv p).symm y), by rw [map_div₀, h, h]⟩

/-- `ℚ_p` is algebraic over `K₀ = Frac W(𝔽_p)` (the algebra map is onto). -/
instance isAlgebraicK0Padic : Algebra.IsAlgebraic K(p, ZMod p) ℚ_[p] :=
  have := Algebra.IsIntegral.of_surjective (Algebra.ofId K(p, ZMod p) ℚ_[p])
    (algebraMapK0Padic_surjective p)
  Algebra.IsIntegral.isAlgebraic

/-- The Frobenius of `K(p, 𝔽_p)` is the identity. -/
lemma frobenius_zmod (x : K(p, ZMod p)) : WittVector.FractionRing.frobenius p (ZMod p) x = x := by
  have h : WittVector.frobeniusEquiv p (ZMod p) = RingEquiv.refl _ :=
    RingEquiv.ext fun y => WittVector.frobenius_zmodp p y
  rw [WittVector.FractionRing.frobenius, h, IsFractionRing.ringEquivOfRingEquiv_refl]
  rfl

/-- The Galois group `Gal(ℚ_p/ℚ_p)`. -/
abbrev GalQp : Type := ℚ_[p] ≃ₐ[ℚ_[p]] ℚ_[p]

/-- Fermat on `ℤ_p`: `z ≡ z^p mod p`. -/
lemma exists_eq_pow_add (z : ℤ_[p]) : ∃ w : ℤ_[p], z = z ^ p + p * w := by
  have hz : z ^ p - z ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hz
  obtain ⟨w, hw⟩ := hz
  exact ⟨-w, by linear_combination -hw⟩

/-- Fermat on `ℤ_p ⊆ ℚ_p`: `z ≡ z^p mod p`. -/
lemma exists_eq_pow_add' (z : ℤ_[p]) :
    ∃ y : ℚ_[p], ‖y‖ ≤ 1 ∧ (z : ℚ_[p]) = (z : ℚ_[p]) ^ p + p * y := by
  obtain ⟨w, hw⟩ := exists_eq_pow_add p z
  refine ⟨(w : ℚ_[p]), w.2, ?_⟩
  have h := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hw
  rw [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_natCast] at h
  exact h

/-- The standing data of §4.2 for `K = L = L₀ = K₀ = ℚ_p`, `k = 𝔽_p`: `σ = id`, `𝒪_{L₀} = ℤ_p`,
`G = Gal(ℚ_p/ℚ_p)`. -/
def unramifiedFrobeniusPadic : UnramifiedFrobenius p (ZMod p) ℚ_[p] ℚ_[p] (GalQp p) where
  σ := RingHom.id ℚ_[p]
  bijective := Function.bijective_id
  σ_algebraMap x := by
    rw [frobenius_zmod]
    rfl
  smul_algebraMap g x := g.commutes _
  algebraMap_smul _ _ := rfl
  σ_smul _ _ := rfl
  isAlgebraic_L₀ := inferInstance
  isAlgebraic_L := inferInstance
  integers := padicIntegers p
  integersL := padicIntegers p
  comap_integersL := by ext; exact ValuationSubring.mem_comap
  residue_surjective y hy :=
    ⟨y, hy, by rw [Algebra.algebraMap_self_apply, sub_self]; exact zero_mem _⟩
  algebraMap_witt_mem w := by
    change IsFractionRing.lift (wittToPadic_injective p) _ ∈ padicIntegers p
    rw [IsFractionRing.lift_algebraMap]
    exact ((WittVector.equiv p) w).2
  maximalIdeal_eq := PadicInt.maximalIdeal_eq_span_p
  σ_congr x hx := by
    exact exists_eq_pow_add' p ⟨x, hx⟩

/-- Fontaine §4.2, unnumbered setup (p. 144), in the unramified case `K = L = ℚ_2`:
`K₀ = Frac W(𝔽_2) ≅ ℚ_2 = L₀ = L`, `σ = id` (Frobenius of `W(𝔽_2)`), `𝒪_{L₀} = ℤ_2`
(maximal ideal `(2)`), `G_{L/K} = Gal(ℚ_2/ℚ_2)`. -/
def unramifiedFrobeniusQ2 : UnramifiedFrobenius 2 (ZMod 2) ℚ_[2] ℚ_[2] Gal :=
  unramifiedFrobeniusPadic 2

end Model

section WittModel

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- `W(k)` as a valuation subring of `K(p, k)` (`W(k)` is a DVR). -/
def wittIntegers : ValuationSubring K(p, k) where
  toSubring := (algebraMap (WittVector p k) K(p, k)).range
  mem_or_inv_mem' x := ValuationRing.isInteger_or_isInteger (WittVector p k) x

/-- `W(k) → 𝒪_{L₀}`, a bijection. -/
def wittToIntegers : WittVector p k →+* wittIntegers p k :=
  (algebraMap (WittVector p k) K(p, k)).codRestrict (wittIntegers p k) fun w => ⟨w, rfl⟩

lemma wittToIntegers_bijective : Function.Bijective (wittToIntegers p k) :=
  ⟨fun _ _ h => IsFractionRing.injective (WittVector p k) K(p, k) (congrArg Subtype.val h),
    fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩

/-- The Witt Frobenius lifts `x ↦ x^p`: `F w = w^p + p v`. -/
lemma exists_frobenius_eq (w : WittVector p k) :
    ∃ v, WittVector.frobenius w = w ^ p + p * v := by
  have hmax : RingHom.ker (WittVector.constantCoeff : WittVector p k →+* k) =
      IsLocalRing.maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun r =>
      ⟨WittVector.teichmuller p r, WittVector.teichmuller_coeff_zero p r⟩)
  have h : WittVector.frobenius w - w ^ p ∈ Ideal.span {(p : WittVector p k)} := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1
        (WittVector.irreducible p (k := k)),
      ← hmax, RingHom.mem_ker, map_sub, map_pow]
    simp [WittVector.constantCoeff, WittVector.coeff_frobenius_charP]
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨v, by linear_combination -hv⟩

/-- The trivial group `Gal(K₀/K₀)`. -/
abbrev GalW : Type := K(p, k) ≃ₐ[K(p, k)] K(p, k)

omit [PerfectRing k p] in
lemma galW_smul (g : GalW p k) (a : K(p, k)) : g • a = a := g.commutes a

/-- The standing data of §4.2 for `K = L = L₀ = K₀ = K(p, k)`: `σ` the Witt Frobenius of `K₀`,
`𝒪_{L₀} = 𝒪_L = W(k)` (maximal ideal `(p)`), `G = Gal(K₀/K₀)`. -/
def unramifiedFrobeniusWitt : UnramifiedFrobenius p k K(p, k) K(p, k) (GalW p k) where
  σ := (WittVector.FractionRing.frobenius p k : K(p, k) →+* K(p, k))
  bijective := (WittVector.FractionRing.frobenius p k).bijective
  σ_algebraMap _ := rfl
  smul_algebraMap g _ := galW_smul p k g _
  algebraMap_smul _ _ := rfl
  σ_smul g a := by rw [galW_smul, galW_smul]
  isAlgebraic_L₀ := inferInstance
  isAlgebraic_L := inferInstance
  integers := wittIntegers p k
  integersL := wittIntegers p k
  comap_integersL := by ext; exact ValuationSubring.mem_comap
  residue_surjective y hy :=
    ⟨y, hy, by rw [Algebra.algebraMap_self_apply, sub_self]; exact zero_mem _⟩
  algebraMap_witt_mem w := ⟨w, rfl⟩
  maximalIdeal_eq := by
    have hW := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1
      (WittVector.irreducible p (k := k))
    let e := RingEquiv.ofBijective _ (wittToIntegers_bijective p k)
    ext x
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton,
      isUnit_map_iff e, ← map_natCast e p, map_dvd_iff e, ← Ideal.mem_span_singleton, ← hW,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  σ_congr x hx := by
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨v, hv⟩ := exists_frobenius_eq p k w
    refine ⟨algebraMap _ _ v, ⟨v, rfl⟩, ?_⟩
    change IsFractionRing.ringEquivOfRingEquiv (WittVector.frobeniusEquiv p k) _ = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, WittVector.frobeniusEquiv_apply, hv,
      map_add, map_pow, map_mul, map_natCast]

/-- Fontaine §4.2, unnumbered setup (p. 144), for `k = 𝔽_4`, `p = 2` and
`K = L = L₀ = K₀ = Frac W(𝔽_4)`: `σ` is the Witt Frobenius (not the identity, sanity
`unramifiedFrobeniusF4_σ_ne_id`), `𝒪_{L₀} = 𝒪_L = W(𝔽_4)` with maximal ideal `(2)`. -/
def unramifiedFrobeniusF4 :
    UnramifiedFrobenius 2 (GaloisField 2 2) K(2, GaloisField 2 2) K(2, GaloisField 2 2)
      (GalW 2 (GaloisField 2 2)) :=
  unramifiedFrobeniusWitt 2 (GaloisField 2 2)

lemma unramifiedFrobeniusWitt_σ : (unramifiedFrobeniusWitt p k).σ =
    (WittVector.FractionRing.frobenius p k : K(p, k) →+* K(p, k)) := rfl

/-- Some `a ∈ 𝔽_4` is not fixed by `x ↦ x²` (`𝔽_4` has more than two elements). -/
lemma exists_sq_ne_self : ∃ a : GaloisField 2 2, a ^ 2 ≠ a := by
  by_contra! hall
  have hsurj : Function.Surjective fun b : Bool => cond b (1 : GaloisField 2 2) 0 := fun c => by
    have : c * (c - 1) = 0 := by linear_combination hall c
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, (sub_eq_zero.1 h).symm⟩
  have := Nat.card_le_card_of_surjective _ hsurj
  rw [GaloisField.card 2 2 two_ne_zero, Nat.card_eq_fintype_card, Fintype.card_bool] at this
  norm_num at this

/-- In the model over `W(𝔽_4)` the Frobenius `σ` is not the identity. -/
theorem unramifiedFrobeniusF4_σ_ne_id : unramifiedFrobeniusF4.σ ≠ RingHom.id _ := by
  rw [unramifiedFrobeniusF4, unramifiedFrobeniusWitt_σ]
  intro h
  obtain ⟨a, ha⟩ := exists_sq_ne_self
  have h1 := congrArg (fun f => f (algebraMap (WittVector 2 (GaloisField 2 2)) _
    (WittVector.teichmuller 2 a))) h
  simp only [RingHom.id_apply, RingHom.coe_coe] at h1
  rw [WittVector.FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    WittVector.frobeniusEquiv_apply] at h1
  have h2 := congrArg (fun x => WittVector.coeff x 0)
    (IsFractionRing.injective (WittVector 2 (GaloisField 2 2)) _ h1)
  simp only [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero] at h2
  exact ha h2

end WittModel

section F4Model

/-- `𝔽_2 → 𝔽_4`. -/
abbrev f24 : ZMod 2 →+* GaloisField 2 2 := algebraMap (ZMod 2) (GaloisField 2 2)

lemma f24_injective : Function.Injective f24 := (algebraMap (ZMod 2) (GaloisField 2 2)).injective

/-- `W(𝔽_2) → W(𝔽_4) → K(2, 𝔽_4)`. -/
def wittF2ToK4 : WittVector 2 (ZMod 2) →+* K(2, GaloisField 2 2) :=
  (algebraMap (WittVector 2 (GaloisField 2 2)) K(2, GaloisField 2 2)).comp (WittVector.map f24)

lemma wittF2ToK4_injective : Function.Injective wittF2ToK4 :=
  (IsFractionRing.injective (WittVector 2 (GaloisField 2 2)) K(2, GaloisField 2 2)).comp
    (WittVector.map_injective f24 f24_injective)

/-- `K(2, 𝔽_2) → K(2, 𝔽_4)`, extending `WittVector.map`. -/
instance algebraK2K4 : Algebra K(2, ZMod 2) K(2, GaloisField 2 2) :=
  (IsFractionRing.lift wittF2ToK4_injective).toAlgebra

lemma algebraMapK2K4_witt (w : WittVector 2 (ZMod 2)) :
    algebraMap K(2, ZMod 2) K(2, GaloisField 2 2) (algebraMap _ _ w) =
      algebraMap (WittVector 2 (GaloisField 2 2)) _ (WittVector.map f24 w) :=
  IsFractionRing.lift_algebraMap _ _

/-- `σ` of `K(2, 𝔽_4)`. -/
abbrev σ4 : K(2, GaloisField 2 2) →+* K(2, GaloisField 2 2) :=
  (WittVector.FractionRing.frobenius 2 (GaloisField 2 2) : _ →+* _)

lemma σ4_algebraMap (w : WittVector 2 (GaloisField 2 2)) :
    σ4 (algebraMap _ _ w) = algebraMap _ _ (WittVector.frobenius w) := by
  simp only [σ4, RingHom.coe_coe]
  rw [WittVector.FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    WittVector.frobeniusEquiv_apply]

lemma frobenius_map_f24 (w : WittVector 2 (ZMod 2)) :
    WittVector.frobenius (WittVector.map f24 w) = WittVector.map f24 w := by
  ext n
  rw [WittVector.coeff_frobenius_charP, WittVector.map_coeff, ← map_pow, ZMod.pow_card]

lemma frobenius_frobenius_F4 (w : WittVector 2 (GaloisField 2 2)) :
    WittVector.frobenius (WittVector.frobenius w) = w := by
  let := Fintype.ofFinite (GaloisField 2 2)
  have hc : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]; rfl
  ext n
  rw [WittVector.coeff_frobenius_charP, WittVector.coeff_frobenius_charP, ← pow_mul]
  rw [show 2 * 2 = Fintype.card (GaloisField 2 2) from hc.symm]
  exact FiniteField.pow_card _

lemma σ4_σ4 (x : K(2, GaloisField 2 2)) : σ4 (σ4 x) = x := by
  have h : σ4.comp σ4 = RingHom.id _ := IsLocalization.ringHom_ext
    (nonZeroDivisors (WittVector 2 (GaloisField 2 2))) (RingHom.ext fun w => by
      simp only [RingHom.comp_apply, σ4_algebraMap, frobenius_frobenius_F4, RingHom.id_apply])
  exact RingHom.congr_fun h x

lemma σ4_algebraMapK2K4 (x : K(2, ZMod 2)) :
    σ4 (algebraMap K(2, ZMod 2) K(2, GaloisField 2 2) x) = algebraMap _ _ x := by
  have h : σ4.comp (algebraMap K(2, ZMod 2) K(2, GaloisField 2 2)) = algebraMap _ _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors (WittVector 2 (ZMod 2))) (RingHom.ext fun w => by
      simp only [RingHom.comp_apply, algebraMapK2K4_witt, σ4_algebraMap, frobenius_map_f24])
  exact RingHom.congr_fun h x

lemma exists_map_f24 {w : WittVector 2 (GaloisField 2 2)} (hw : WittVector.frobenius w = w) :
    ∃ v, WittVector.map f24 v = w := by
  classical
  refine ⟨WittVector.mk 2 fun n => if w.coeff n = 0 then 0 else 1, ?_⟩
  ext n
  rw [WittVector.map_coeff, WittVector.coeff_mk]
  have h2 : w.coeff n ^ 2 = w.coeff n := by
    rw [← WittVector.coeff_frobenius_charP, hw]
  split_ifs with h
  · rw [map_zero, h]
  · rw [map_one]
    have : w.coeff n * (w.coeff n - 1) = 0 := by linear_combination h2
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h)).symm

/-- The `σ`-fixed elements of `K(2, 𝔽_4)` come from `K(2, 𝔽_2)`. -/
lemma mem_range_of_σ4 {y : K(2, GaloisField 2 2)} (hy : σ4 y = y) :
    ∃ x, algebraMap K(2, ZMod 2) K(2, GaloisField 2 2) x = y := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := WittVector 2 (GaloisField 2 2)) y
  have hb' : algebraMap (WittVector 2 (GaloisField 2 2)) K(2, GaloisField 2 2) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hfb : algebraMap (WittVector 2 (GaloisField 2 2)) K(2, GaloisField 2 2)
      (WittVector.frobenius b) ≠ 0 := by
    rw [← σ4_algebraMap]; exact (map_ne_zero σ4).2 hb'
  have hy' : algebraMap _ K(2, GaloisField 2 2) (WittVector.frobenius a) *
      algebraMap _ _ b = algebraMap _ _ a * algebraMap _ _ (WittVector.frobenius b) := by
    rw [map_div₀, σ4_algebraMap, σ4_algebraMap, div_eq_div_iff hfb hb'] at hy
    exact hy
  have inj := IsFractionRing.injective (WittVector 2 (GaloisField 2 2)) K(2, GaloisField 2 2)
  obtain ⟨u, hu⟩ := exists_map_f24 (w := a * WittVector.frobenius b) (inj (by
    rw [map_mul WittVector.frobenius, frobenius_frobenius_F4, map_mul, map_mul]; exact hy'))
  obtain ⟨v, hv⟩ := exists_map_f24 (w := b * WittVector.frobenius b) (by
    rw [map_mul WittVector.frobenius, frobenius_frobenius_F4, mul_comm])
  refine ⟨algebraMap _ _ u / algebraMap _ _ v, ?_⟩
  rw [map_div₀, algebraMapK2K4_witt, algebraMapK2K4_witt, hu, hv, map_mul, map_mul,
    mul_div_mul_right _ _ hfb]

/-- `K(2, 𝔽_4)` is algebraic over `K(2, 𝔽_2)` (`x` is a root of
`(X - x)(X - σ x)`, whose coefficients are `σ`-fixed). -/
instance isAlgebraicK2K4 : Algebra.IsAlgebraic K(2, ZMod 2) K(2, GaloisField 2 2) := by
  constructor
  intro x
  obtain ⟨s, hs⟩ := mem_range_of_σ4 (y := x + σ4 x) (by rw [map_add, σ4_σ4, add_comm])
  obtain ⟨t, ht⟩ := mem_range_of_σ4 (y := x * σ4 x) (by rw [map_mul, σ4_σ4, mul_comm])
  have hi : IsIntegral K(2, ZMod 2) x := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C t, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, hs, ht]
    ring
  exact hi.isAlgebraic

/-- `σ` as a `K(2, 𝔽_2)`-automorphism of `K(2, 𝔽_4)`. -/
def σ4Alg : K(2, GaloisField 2 2) ≃ₐ[K(2, ZMod 2)] K(2, GaloisField 2 2) :=
  { WittVector.FractionRing.frobenius 2 (GaloisField 2 2) with
    commutes' := σ4_algebraMapK2K4 }

/-- `G = ⟨σ⟩ ≤ Gal(K(2, 𝔽_4)/K(2, 𝔽_2))`, of order `2` (`galF4W_card`). -/
abbrev GalF4W : Subgroup (K(2, GaloisField 2 2) ≃ₐ[K(2, ZMod 2)] K(2, GaloisField 2 2)) :=
  Subgroup.zpowers σ4Alg

/-- `σ` commutes with every `g ∈ ⟨σ⟩`. -/
lemma σ4_smul (g : GalF4W) (a : K(2, GaloisField 2 2)) : σ4 (g • a) = g • σ4 a := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 g.2
  change σ4Alg ((g : _ ≃ₐ[K(2, ZMod 2)] _) a) = (g : _ ≃ₐ[K(2, ZMod 2)] _) (σ4Alg a)
  rw [← hn, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, (Commute.refl σ4Alg).zpow_right n]

/-- Fontaine §4.2, unnumbered setup (p. 144), for `k = 𝔽_2`, `p = 2`, `K₀ = K(2, 𝔽_2)` and
`L = L₀ = K(2, 𝔽_4)` (the unramified quadratic extension, via `WittVector.map`): `σ` the Witt
Frobenius of `𝔽_4`, `𝒪_{L₀} = 𝒪_L = W(𝔽_4)` with maximal ideal `(2)`, and `G = ⟨σ⟩`, of order `2`
(`galF4W_card`), moving an element of `L₀` (`unramifiedFrobeniusF4F2_moves`). -/
def unramifiedFrobeniusF4F2 :
    UnramifiedFrobenius 2 (ZMod 2) K(2, GaloisField 2 2) K(2, GaloisField 2 2) GalF4W where
  σ := σ4
  bijective := (WittVector.FractionRing.frobenius 2 (GaloisField 2 2)).bijective
  σ_algebraMap x := by rw [frobenius_zmod, σ4_algebraMapK2K4]
  smul_algebraMap g x :=
    (g : K(2, GaloisField 2 2) ≃ₐ[K(2, ZMod 2)] K(2, GaloisField 2 2)).commutes x
  algebraMap_smul _ _ := rfl
  σ_smul := σ4_smul
  isAlgebraic_L₀ := inferInstance
  isAlgebraic_L := inferInstance
  integers := wittIntegers 2 (GaloisField 2 2)
  integersL := wittIntegers 2 (GaloisField 2 2)
  comap_integersL := unramifiedFrobeniusF4.comap_integersL
  residue_surjective := unramifiedFrobeniusF4.residue_surjective
  algebraMap_witt_mem w := by
    rw [algebraMapK2K4_witt]; exact ⟨_, rfl⟩
  maximalIdeal_eq := unramifiedFrobeniusF4.maximalIdeal_eq
  σ_congr := unramifiedFrobeniusF4.σ_congr

/-- In the model over `K(2, 𝔽_4)` the group `G = ⟨σ⟩` acts nontrivially on `L₀`. -/
theorem unramifiedFrobeniusF4F2_moves :
    ∃ (g : GalF4W) (a : K(2, GaloisField 2 2)), g • a ≠ a := by
  by_contra! h
  exact unramifiedFrobeniusF4_σ_ne_id (RingHom.ext fun a => h ⟨σ4Alg, Subgroup.mem_zpowers _⟩ a)

/-- `G = ⟨σ⟩` has order `2`: `σ² = 1` (`σ4_σ4`) and `σ ≠ 1`. -/
theorem galF4W_card : Nat.card GalF4W = 2 := by
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime (AlgEquiv.ext fun a => ?_) fun h => ?_
  · rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply]; exact σ4_σ4 a
  · exact unramifiedFrobeniusF4_σ_ne_id (RingHom.ext fun a => AlgEquiv.congr_fun h a)

end F4Model

/-- The defining relation `Uφ = φU^p` holds in `Γ₀`. -/
theorem frobeniusMonodromyGroup_rel (p : ℕ) :
    (PresentedGroup.of 1 * PresentedGroup.of 0 : FrobeniusMonodromyGroup p) =
      PresentedGroup.of 0 * PresentedGroup.of 1 ^ p := by
  have h := PresentedGroup.one_of_mem
    (rels := {FreeGroup.of (1 : Fin 2) * .of 0 * (FreeGroup.of 0 * .of 1 ^ p)⁻¹})
    (Set.mem_singleton _)
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_pow] at h
  exact h

/-- The affine maps `φ x = x / 2`, `U x = x + 1` of `ℚ`. -/
def affine : Fin 2 → Equiv.Perm ℚ := ![Equiv.mulLeft₀ (1 / 2 : ℚ) (by norm_num), Equiv.addRight 1]

/-- `Γ₀` is not abelian (`p = 2`): `Uφ ≠ φU`, seen on the affine maps `x/2`, `x + 1` of `ℚ`. -/
theorem frobeniusMonodromyGroup_not_comm :
    (PresentedGroup.of 1 * PresentedGroup.of 0 : FrobeniusMonodromyGroup 2) ≠
      PresentedGroup.of 0 * PresentedGroup.of 1 := by
  have hrel : ∀ r ∈ ({FreeGroup.of (1 : Fin 2) * .of 0 * (FreeGroup.of 0 * .of 1 ^ 2)⁻¹} :
      Set (FreeGroup (Fin 2))), FreeGroup.lift affine r = 1 := by
    rintro r rfl
    rw [map_mul, map_inv, mul_inv_eq_one]
    ext x
    simp [affine, pow_two]
    ring
  intro h
  have h0 := congrArg (fun g => PresentedGroup.toGroup hrel g 0) h
  norm_num [affine] at h0

/-- `(φ, 1) ∈ Γ_{L/K}` acts on `L₀` by `σ` (not `σ⁻¹`). -/
theorem toRingAut_phi {L₀ G : Type*} [Field L₀] [Group G] [MulSemiringAction G L₀]
    {σ : L₀ →+* L₀} [RingHomSurjective σ] (hσ : Function.Bijective σ)
    (hσG : ∀ (g : G) (a : L₀), σ (g • a) = g • σ a) :
    FrobeniusMonodromyGroup.toRingAut 2 G hσ hσG (PresentedGroup.of 0, 1) =
      RingEquiv.ofBijective σ hσ := by
  simp [FrobeniusMonodromyGroup.toRingAut, FrobeniusMonodromyGroup.degree]

/-- `(U, 1) ∈ Γ_{L/K}` acts trivially on `L₀`. -/
theorem toRingAut_U {L₀ G : Type*} [Field L₀] [Group G] [MulSemiringAction G L₀]
    {σ : L₀ →+* L₀} [RingHomSurjective σ] (hσ : Function.Bijective σ)
    (hσG : ∀ (g : G) (a : L₀), σ (g • a) = g • σ a) :
    FrobeniusMonodromyGroup.toRingAut 2 G hσ hσG (PresentedGroup.of 1, 1) = 1 := by
  simp [FrobeniusMonodromyGroup.toRingAut, FrobeniusMonodromyGroup.degree]

/-- A morphism must commute with `G`: the only morphism from the sign module to the trivial one
is `0`. -/
theorem hom_sign_triv_eq_zero (f : PhiNGModule.Hom signModule trivC₂) : f.toLinearMap = 0 := by
  have h := f.map_act τ₂ 1
  rw [signModule_act_τ₂] at h
  change f.toLinearMap (-1) = f.toLinearMap 1 at h
  rw [map_neg] at h
  have h2 : (2 : ℚ_[2]) * f.toLinearMap 1 = 0 := by linear_combination -h
  ext
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A morphism must commute with `N`: the coordinate swap of `ℚ₂²` is not an endomorphism of the
monodromy example. -/
theorem swap_not_hom :
    ¬ ∃ f : PhiNGModule.Hom monodromyExample monodromyExample,
      f.toLinearMap = (LinearEquiv.prodComm ℚ_[2] ℚ_[2] ℚ_[2]).toLinearMap := by
  rintro ⟨f, hf⟩
  have h := f.map_monodromy (0, 1)
  rw [hf] at h
  simp [monodromyExample] at h

/-- The inclusion of the unit object `ℚ₂` as `ker N = ℚ₂ × 0` of the monodromy example: the
`ℚ₂`-linear map `d ↦ (d, 0)`, commuting with `φ` (slope `0` on the first factor), `N` and `Gal`.
Fontaine, Définition 4.2.1 (p. 145). -/
def unitToMonodromy : PhiNGModule.Hom unitGal monodromyExample where
  toLinearMap := LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]
  map_phi _ := by simp [monodromyExample, unitGal, PhiNGModule.unit]
  map_monodromy _ := by simp [monodromyExample, unitGal, PhiNGModule.unit]
  map_act g d := by
    simp only [unitGal, PhiNGModule.unit, monodromyExample, trivAct, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.inl_apply, gal_smul]

/-- The morphism `unitToMonodromy` is nonzero (it is injective). -/
theorem unitToMonodromy_apply_one : unitToMonodromy.toLinearMap 1 = (1, 0) := rfl

/-- The monodromy example `ℚ₂²` (`φ = diag(1, 2)`, `N(x, y) = (y, 0)`) as an object of the
category of `(φ, N, Gal)`-modules. Fontaine, Définition 4.2.1 (p. 145). -/
def monodromyObject : PhiNGModuleCat 2 (RingHom.id ℚ_[2]) Gal :=
  ⟨ℚ_[2] × ℚ_[2], monodromyExample⟩

/-- The scalars `ℚ₂` are fixed by `σ = id` and by `Gal(ℚ₂/ℚ₂)`. -/
instance factQ2 : Fact (∀ c : ℚ_[2], RingHom.id ℚ_[2] (algebraMap ℚ_[2] ℚ_[2] c) =
    algebraMap ℚ_[2] ℚ_[2] c ∧
      ∀ g : Gal, g • algebraMap ℚ_[2] ℚ_[2] c = algebraMap ℚ_[2] ℚ_[2] c) :=
  ⟨fun _ => ⟨rfl, fun g => gal_smul g _⟩⟩

open CategoryTheory in
/-- The sum of morphisms is the sum of the underlying linear maps. -/
theorem hom_add_toLinearMap {L₀ G : Type*} [Field L₀] [Group G] [MulSemiringAction G L₀]
    {σ : L₀ →+* L₀} [RingHomSurjective σ] {X Y : PhiNGModuleCat 2 σ G} (f g : X ⟶ Y) :
    PhiNGModule.Hom.toLinearMap (f + g) =
      PhiNGModule.Hom.toLinearMap f + PhiNGModule.Hom.toLinearMap g := rfl

open CategoryTheory in
/-- A scalar `c ∈ F` acts on morphisms through `F → L₀`. -/
theorem hom_smul_toLinearMap {F L₀ G : Type*} [Field F] [Field L₀] [Algebra F L₀] [Group G]
    [MulSemiringAction G L₀] {σ : L₀ →+* L₀} [RingHomSurjective σ]
    [Fact (∀ c : F, σ (algebraMap F L₀ c) = algebraMap F L₀ c ∧
      ∀ g : G, g • algebraMap F L₀ c = algebraMap F L₀ c)]
    {X Y : PhiNGModuleCat 2 σ G} (c : F) (f : X ⟶ Y) :
    PhiNGModule.Hom.toLinearMap (c • f) = algebraMap F L₀ c • PhiNGModule.Hom.toLinearMap f :=
  rfl

open CategoryTheory in
/-- Non-instance: the `ℚ₂`-structure is not trivial, `2 • 𝟙 ≠ 𝟙` on the monodromy example. -/
theorem two_smul_id_ne_id : (2 : ℚ_[2]) • 𝟙 monodromyObject ≠ 𝟙 monodromyObject := by
  intro h
  have h1 := LinearMap.congr_fun (congrArg PhiNGModule.Hom.toLinearMap h) (1, 0)
  change (algebraMap ℚ_[2] ℚ_[2] 2) • ((1 : ℚ_[2]), (0 : ℚ_[2])) = (1, 0) at h1
  norm_num [Prod.ext_iff] at h1

open CategoryTheory in
/-- `Mod(φ,N,G)` inherits the `ℚ₂`-linear structure (a full subcategory). -/
theorem linear_discretePhiNGModuleCat :
    Nonempty (Linear ℚ_[2] (DiscretePhiNGModuleCat.{_, _, 0} 2 (RingHom.id ℚ_[2]) Gal)) :=
  ⟨inferInstance⟩

/-- Over the (discrete) group `Gal(ℚ₂/ℚ₂)` every module is discrete. -/
theorem isDiscrete_gal {D : Type} [AddCommGroup D] [Module ℚ_[2] D]
    (M : PhiNGModule 2 (RingHom.id ℚ_[2]) Gal D) : M.IsDiscrete :=
  fun _ => isOpen_discrete _

/-- Non-instance: the sign module over `C₂` with the indiscrete topology is not discrete. -/
theorem signModule_not_discrete : ¬ signModule.IsDiscrete := by
  intro h
  rcases (TopologicalSpace.isOpen_top_iff _).1 (h 1) with h' | h'
  · have h1 : (1 : C₂) ∈ {g : C₂ | signModule.act g 1 = 1} := signModule.act_one 1
    rw [h'] at h1
    exact h1
  · have h1 : τ₂ ∈ {g : C₂ | signModule.act g 1 = 1} := h' ▸ Set.mem_univ _
    change signModule.act τ₂ 1 = 1 at h1
    rw [signModule_act_τ₂] at h1
    norm_num at h1

/-- `ℤ`, written multiplicatively, with the `2`-adic topology (induced by `ℤ → ℤ₂`;
Hausdorff, not discrete). -/
def Z2 : Type := Multiplicative ℤ

instance : CommGroup Z2 := inferInstanceAs (CommGroup (Multiplicative ℤ))

/-- `ℤ → ℤ₂` on `Z2`. -/
def z2Coe (g : Z2) : ℤ_[2] := ((Multiplicative.toAdd g : ℤ) : ℤ_[2])

instance : TopologicalSpace Z2 := TopologicalSpace.induced z2Coe inferInstance

instance : MulSemiringAction Z2 ℚ_[2] where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

lemma five_zpow_eq_one_iff (m : ℤ) : (5 : ℚ_[2]) ^ m = 1 ↔ m = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  have h' : (((5 : ℚ) ^ m : ℚ) : ℚ_[2]) = ((1 : ℚ) : ℚ_[2]) := by push_cast; exact h
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 (Rat.cast_injective h')

/-- `D = ℚ₂`, `φ = 1`, `N = 0`, `n ∈ ℤ` acting by `5^n` (continuous for the `2`-adic topology). -/
def powFive : PhiNGModule 2 (RingHom.id ℚ_[2]) Z2 ℚ_[2] where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act g :=
    { toFun := fun d => (5 : ℚ_[2]) ^ (Multiplicative.toAdd g : ℤ) * d
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun a d => by
        show (5 : ℚ_[2]) ^ (Multiplicative.toAdd g : ℤ) * (a * d) =
          a * ((5 : ℚ_[2]) ^ (Multiplicative.toAdd g : ℤ) * d)
        ring }
  act_one d := by
    show (5 : ℚ_[2]) ^ (Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) * d = d
    simp
  act_mul g h d := by
    show (5 : ℚ_[2]) ^ (Multiplicative.toAdd g + Multiplicative.toAdd h : ℤ) * d =
      (5 : ℚ_[2]) ^ (Multiplicative.toAdd g : ℤ) * ((5 : ℚ_[2]) ^ (Multiplicative.toAdd h : ℤ) * d)
    rw [zpow_add₀ (by norm_num)]
    ring
  act_phi _ _ := rfl
  act_monodromy _ _ := by simp

lemma powFive_act_one_iff (g : Z2) : powFive.act g 1 = 1 ↔ z2Coe g = 0 := by
  change (5 : ℚ_[2]) ^ (Multiplicative.toAdd g : ℤ) * 1 = 1 ↔
    ((Multiplicative.toAdd g : ℤ) : ℤ_[2]) = 0
  rw [mul_one, five_zpow_eq_one_iff, Int.cast_eq_zero]

/-- The stabiliser `{0}` of `1` is closed in the `2`-adic topology. -/
lemma powFive_stabilizer_isClosed : IsClosed {g : Z2 | powFive.act g 1 = 1} := by
  rw [show {g : Z2 | powFive.act g 1 = 1} = z2Coe ⁻¹' {0} from
    Set.ext fun g => powFive_act_one_iff g]
  exact isClosed_singleton.preimage continuous_induced_dom

/-- Non-instance: `ℚ₂` with `n ∈ ℤ` (`2`-adic topology) acting by `5^n` is not discrete: the
stabiliser `{0}` of `1` is closed (`powFive_stabilizer_isClosed`) but not open (`2^k → 0`). -/
theorem powFive_not_discrete : ¬ powFive.IsDiscrete := by
  intro h
  obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.1 (h 1)
  have h0 : (0 : ℤ_[2]) ∈ t := by
    have : (1 : Z2) ∈ z2Coe ⁻¹' t := by rw [hpre]; exact powFive.act_one 1
    change (((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ)) : ℤ_[2]) ∈ t at this
    simpa using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht 0 h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hmem : (Multiplicative.ofAdd ((2 : ℤ) ^ n) : Z2) ∈ z2Coe ⁻¹' t := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have e : z2Coe (Multiplicative.ofAdd ((2 : ℤ) ^ n)) = ((2 : ℕ) : ℤ_[2]) ^ n := by
      simp [z2Coe]
    rw [e, PadicInt.norm_p_pow]
    simpa [zpow_neg, one_div, inv_pow] using hn
  rw [hpre] at hmem
  have := (powFive_act_one_iff _).1 hmem
  simp [z2Coe] at this

/-- The unit object `L₀` over `Gal` is an object of `Mod(φ,N,G)`. -/
theorem unit_mem_discreteFinite :
    PhiNGModuleCat.discreteFinite 2 (RingHom.id ℚ_[2]) Gal ⟨ℚ_[2], unitGal⟩ :=
  ⟨fun _ => isOpen_discrete _, inferInstance⟩

/-- Non-instance: the non-discrete sign module is not an object of `Mod(φ,N,C₂)`. -/
theorem signModule_not_mem_discreteFinite :
    ¬ PhiNGModuleCat.discreteFinite 2 (RingHom.id ℚ_[2]) C₂ ⟨ℚ_[2], signModule⟩ :=
  fun h => signModule_not_discrete h.1

/-- Non-instance: the infinite-dimensional `ℚ₂^{(ℕ)}` is not an object of `Mod(φ,N,G)`. -/
theorem finsupp_not_mem_discreteFinite :
    ¬ PhiNGModuleCat.discreteFinite 2 (RingHom.id ℚ_[2]) Gal
      ⟨ℕ →₀ ℚ_[2], idModule (ℕ →₀ ℚ_[2])⟩ := by
  rintro ⟨-, h⟩
  have := rank_lt_aleph0_iff.2 h
  simp at this

/-- The unit object is a `(φ, G)`-module (discrete, `N = 0`). -/
theorem unit_isPhiGModule : unitGal.IsPhiGModule := ⟨isDiscrete_gal _, rfl⟩

/-- Non-instance: the monodromy example (`N ≠ 0`) is not a `(φ, G)`-module. -/
theorem monodromyExample_not_isPhiGModule : ¬ monodromyExample.IsPhiGModule := by
  intro h
  have := LinearMap.congr_fun h.2 (0, 1)
  simp [monodromyExample] at this

/-- Non-instance: the non-discrete sign module is not a `(φ, G)`-module. -/
theorem signModule_not_isPhiGModule : ¬ signModule.IsPhiGModule :=
  fun h => signModule_not_discrete h.1

/-- On `L'₀ ⊗ D` (here `L'₀ = L₀`, `π = id`), `N(1 ⊗ d) = 1 ⊗ N d`. -/
theorem baseChange_monodromy :
    ((monodromyExample.inflate (MonoidHom.id Gal) (fun _ _ => rfl)).baseChange (L₀' := ℚ_[2])
      (RingHom.id ℚ_[2]) (fun _ => rfl) hGal hσGal).monodromy ((1 : ℚ_[2]) ⊗ₜ (0, 1)) =
      (1 : ℚ_[2]) ⊗ₜ (1, 0) := by
  simp [PhiNGModule.baseChange, PhiNGModule.inflate, monodromyExample]

/-- `G'` acts through `π`: along the trivial `π`, the inflated sign module is trivial. -/
theorem inflate_one_act : (signModule.inflate (1 : C₂ →* C₂) (fun _ _ => rfl)).act τ₂ 1 = 1 := by
  change signModule.act ((1 : C₂ →* C₂) τ₂) 1 = 1
  exact (congrArg (fun x => signModule.act x 1) (MonoidHom.one_apply τ₂)).trans
    (signModule.act_one 1)

/-- Along `π = id` the action is unchanged: `τ₂` still acts by `-1`. -/
theorem inflate_id_act :
    (signModule.inflate (MonoidHom.id C₂) (fun _ _ => rfl)).act τ₂ 1 = -1 :=
  signModule_act_τ₂

/-- The unit object has `φ(1) = 1` (slope `0`, no Tate twist). -/
theorem unit_phi_one {L₀ G : Type*} [Field L₀] [Group G] [MulSemiringAction G L₀]
    {σ : L₀ →+* L₀} [RingHomSurjective σ] (hσG : ∀ (g : G) (a : L₀), σ (g • a) = g • σ a) :
    (PhiNGModule.unit 2 σ G hσG).phi 1 = 1 :=
  map_one σ

/-- Leibniz rule on `L₀ ⊗ D`: `N(1 ⊗ d) = N(1) ⊗ d + 1 ⊗ N d = 1 ⊗ N d`. -/
theorem tensor_monodromy :
    (unitGal.tensor monodromyExample unitGal_bijective monodromyExample_bijective).monodromy
      ((1 : ℚ_[2]) ⊗ₜ (0, 1)) = (1 : ℚ_[2]) ⊗ₜ (1, 0) := by
  simp [PhiNGModule.tensor, PhiNGModule.unit, monodromyExample]

lemma signModule_bijective : Function.Bijective signModule.phi :=
  ⟨signModule.phi_injective, fun y => ⟨y, rfl⟩⟩

/-- `N` on `Hom(L₀, D)`: `N(η) = N ∘ η - η ∘ N_{L₀}`, so `N(inr)(1) = N(0, 1) = (1, 0)`. -/
theorem ihom_monodromy_inr :
    (unitGal.ihom monodromyExample unitGal_bijective).monodromy
      (LinearMap.inr ℚ_[2] ℚ_[2] ℚ_[2]) 1 = (1, 0) := by
  simp [PhiNGModule.ihom, monodromyExample, unitGal, PhiNGModule.unit]

/-- The sign of `η ∘ N₁` in `N(η)`: on `Hom(D, L₀)`, `N(pr₁)(0, 1) = -pr₁(N(0, 1)) = -1`. -/
theorem ihom_monodromy_fst :
    (monodromyExample.ihom unitGal monodromyExample_bijective).monodromy
      (LinearMap.fst ℚ_[2] ℚ_[2] ℚ_[2]) (0, 1) = -1 := by
  simp [PhiNGModule.ihom, monodromyExample, unitGal, PhiNGModule.unit]

/-- `φ(η) = σ ∘ η ∘ φ⁻¹` (not `∘ φ`): on `Hom(D, L₀)`, `φ(pr₂)(0, 1) = pr₂(0, 1/2) = 1/2`. -/
theorem ihom_phi_snd :
    (monodromyExample.ihom unitGal monodromyExample_bijective).phi
      (LinearMap.snd ℚ_[2] ℚ_[2] ℚ_[2]) (0, 1) = 1 / 2 := by
  have h : monodromyExample.phiInv monodromyExample_bijective (0, 1) = (0, 1 / 2) := by
    refine monodromyExample.phi_injective ?_
    rw [show monodromyExample.phi (monodromyExample.phiInv monodromyExample_bijective (0, 1)) =
      (0, 1) from Function.surjInv_eq monodromyExample_bijective.2 _]
    ext <;> simp [monodromyExample]
  simp [PhiNGModule.ihom, unitGal, PhiNGModule.unit, h]

/-- `G` acts on `Hom(D₁, D₂)` by `η ↦ g ∘ η ∘ g⁻¹`: on `Hom(sign, triv)`, `τ₂ · id = -id`. -/
theorem ihom_act_sign :
    (signModule.ihom trivC₂ signModule_bijective).act τ₂ LinearMap.id 1 = -1 := by
  simp [PhiNGModule.ihom, trivC₂, signModule, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- Every `1 ⊗ d` is `G`-invariant when `G` acts trivially. -/
theorem tmul_mem_invariants :
    ((1 : ℚ_[2]) ⊗ₜ[ℚ_[2]] ((0 : ℚ_[2]), (1 : ℚ_[2])) : ℚ_[2] ⊗[ℚ_[2]] (ℚ_[2] × ℚ_[2])) ∈
      monodromyExample.invariants ℚ_[2] hGal ℚ_[2] (fun g _ => gal_smul g _) := fun g => by
  simp [galoisSemilinear, monodromyExample, trivAct]

/-- For the sign module `D_K = 0`: `τ₂` acts by `-1` on `D_L`. -/
theorem invariants_signModule :
    signModule.invariants ℚ_[2] hC₂ ℚ_[2] (fun _ _ => rfl) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have hneg : ∀ y : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2],
      TensorProduct.map (galoisSemilinear ℚ_[2] hC₂ τ₂) (signModule.act τ₂) y = -y := fun y =>
    y.induction_on (by simp) (fun l d => by simp [galoisSemilinear, signModule, c2_smul, tmul_neg])
      fun _ _ h₁ h₂ => by rw [map_add, h₁, h₂, neg_add]
  have h : -(x : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) = x := (hneg x).symm.trans (hx τ₂)
  have h2 : (2 : ℚ_[2]) • (x : ℚ_[2] ⊗[ℚ_[2]] ℚ_[2]) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

section Absolute

/-- Over `L = K̄` (`I_L = 1`), semi-stable means discrete. -/
theorem isSemistableOverField_top {L₀ K Kbar D : Type*} [Field L₀] [Field K] [Field Kbar]
    [Algebra K Kbar] [MulSemiringAction Gal(Kbar/K) L₀] [AddCommGroup D] [Module L₀ D]
    {σ : L₀ →+* L₀} [RingHomSurjective σ] (A : ValuationSubring Kbar)
    (M : PhiNGModule 2 σ Gal(Kbar/K) D) : M.IsSemistableOverField A ⊤ ↔ M.IsDiscrete := by
  unfold PhiNGModule.IsSemistableOverField PhiNGModule.IsSemistableOver
  rw [IntermediateField.fixingSubgroup_top, inf_bot_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, fun g hg d => by
    obtain rfl := Subgroup.mem_bot.1 hg; exact M.act_one d⟩⟩

/-- Semi-stability over `L` passes to every `L' ⊇ L` (`I_{L'} ⊆ I_L`). -/
theorem isSemistableOverField_mono {L₀ K Kbar D : Type*} [Field L₀] [Field K] [Field Kbar]
    [Algebra K Kbar] [MulSemiringAction Gal(Kbar/K) L₀] [AddCommGroup D] [Module L₀ D]
    {σ : L₀ →+* L₀} [RingHomSurjective σ] (A : ValuationSubring Kbar)
    {E E' : IntermediateField K Kbar}
    (hE : E ≤ E') (M : PhiNGModule 2 σ Gal(Kbar/K) D) (h : M.IsSemistableOverField A E) :
    M.IsSemistableOverField A E' :=
  ⟨h.1, fun g hg => h.2 g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1,
    IntermediateField.fixingSubgroup_antitone hE (Subgroup.mem_inf.1 hg).2⟩)⟩

/-- `Gal(𝔽_4/𝔽_2)`. -/
abbrev GalF4 : Type := Gal(GaloisField 2 2/ZMod 2)

instance : MulSemiringAction GalF4 ℚ_[2] where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

lemma card_galF4 : Nat.card GalF4 = 2 :=
  (IsGalois.card_aut_eq_finrank _ _).trans (GaloisField.finrank 2 two_ne_zero)

lemma galF4_cases (a b c : GalF4) : a = b ∨ a = c ∨ b = c := by
  obtain ⟨x, y, -, hu⟩ := Nat.card_eq_two_iff.1 card_galF4
  have hxy : ∀ z : GalF4, z = x ∨ z = y := fun z => by
    have : z ∈ ({x, y} : Set GalF4) := hu ▸ Set.mem_univ z
    simpa using this
  rcases hxy a with rfl | rfl <;> rcases hxy b with rfl | rfl <;> rcases hxy c with rfl | rfl <;>
    simp

open Classical in
/-- The nontrivial character `Gal(𝔽_4/𝔽_2) → {±1}` (Frobenius ↦ `-1`). -/
def frobSign (g : GalF4) : ℚ_[2] := if g = 1 then 1 else -1

lemma frobSign_mul (g h : GalF4) : frobSign (g * h) = frobSign g * frobSign h := by
  by_cases hg : g = 1
  · subst hg; rw [one_mul]; simp [frobSign]
  by_cases hh : h = 1
  · subst hh; rw [mul_one]; simp [frobSign]
  have hgh : g * h = 1 := by
    rcases galF4_cases 1 g (g * h) with h1 | h1 | h1
    · exact absurd h1.symm hg
    · exact h1.symm
    · exact absurd (mul_eq_left.1 h1.symm) hh
  simp [frobSign, hg, hh, hgh]

/-- `D = ℚ₂`, `φ = 1`, `N = 0`, `Gal(𝔽_4/𝔽_2)` acting through `frobSign` (Frobenius by `-1`). -/
def frobSignModule : PhiNGModule 2 (RingHom.id ℚ_[2]) GalF4 ℚ_[2] where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act g :=
    { toFun := fun d => frobSign g * d
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun a d => by
        show frobSign g * (a * d) = a * (frobSign g * d)
        ring }
  act_one d := by
    show frobSign 1 * d = d
    simp [frobSign]
  act_mul g h d := by
    show frobSign (g * h) * d = frobSign g * (frobSign h * d)
    rw [frobSign_mul]
    ring
  act_phi _ _ := rfl
  act_monodromy _ _ := by simp

/-- `G_K = Gal(𝔽_4/𝔽_2)` acts nontrivially on `frobSignModule` (Frobenius by `-1`). -/
lemma frobSignModule_not_trivial : ∃ g : GalF4, frobSignModule.act g 1 ≠ 1 := by
  obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 card_galF4
  have key : ∀ g : GalF4, g ≠ 1 → frobSignModule.act g 1 ≠ 1 := fun g hg => by
    change frobSign g * 1 ≠ 1
    rw [frobSign, if_neg hg]
    norm_num
  by_cases hx : x = 1
  · exact ⟨y, key y (hx ▸ hxy.symm)⟩
  · exact ⟨x, key x hx⟩

/-- Inertia exercised: for `A = ⊤` (trivial valuation) the inertia group is trivial, so the
module on which Frobenius acts by `-1` is semi-stable over `E = ⊥` (`= 𝔽_2`), although `G_K` acts
nontrivially (`frobSignModule_not_trivial`). -/
theorem frobSignModule_isSemistableOverField_bot :
    frobSignModule.IsSemistableOverField (⊤ : ValuationSubring (GaloisField 2 2)) ⊥ := by
  refine ⟨fun _ => isOpen_discrete _, fun g hg d => ?_⟩
  obtain ⟨x, hxI, rfl⟩ := Subgroup.mem_map.1 (Subgroup.mem_inf.1 hg).1
  have hx : ∀ a : GaloisField 2 2, (x : GalF4) a = a := by
    intro a
    have h1 := congrArg (fun f => f (IsLocalRing.residue _
      (⟨a, ValuationSubring.mem_top a⟩ : (⊤ : ValuationSubring (GaloisField 2 2)))))
      (MonoidHom.mem_ker.1 hxI)
    change x • IsLocalRing.residue (⊤ : ValuationSubring (GaloisField 2 2)) _ =
      IsLocalRing.residue (⊤ : ValuationSubring (GaloisField 2 2)) _ at h1
    rw [← IsLocalRing.ResidueField.residue_smul] at h1
    have h2 := Ideal.Quotient.eq.1 h1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h2
    by_contra hne
    exact h2 (IsUnit.of_mul_eq_one ⟨((x : GalF4) a - a)⁻¹, ValuationSubring.mem_top _⟩
      (Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.2 hne))))
  show frobSignModule.act (x : GalF4) d = d
  rw [show (x : GalF4) = 1 from AlgEquiv.ext hx]
  exact frobSignModule.act_one d

/-- Over `L = K̄`, good reduction means discrete with `N = 0`. -/
theorem hasGoodReductionOverField_top {L₀ K Kbar D : Type*} [Field L₀] [Field K] [Field Kbar]
    [Algebra K Kbar] [MulSemiringAction Gal(Kbar/K) L₀] [AddCommGroup D] [Module L₀ D]
    {σ : L₀ →+* L₀} [RingHomSurjective σ] (A : ValuationSubring Kbar)
    (M : PhiNGModule 2 σ Gal(Kbar/K) D) :
    M.HasGoodReductionOverField A ⊤ ↔ M.IsDiscrete ∧ M.monodromy = 0 :=
  ⟨fun h => ⟨h.1.1, h.1.2⟩, fun h => ⟨h, (isSemistableOverField_top A M).2 h.1⟩⟩

end Absolute

section GaloisModels

/-- `D = ℚ₂²`, `φ = diag(1, 2)`, `N(x, y) = (y, 0)`, `Gal(𝔽_4/𝔽_2)` acting on both coordinates
through `frobSign`. -/
def frobSignMonodromy : PhiNGModule 2 (RingHom.id ℚ_[2]) GalF4 (ℚ_[2] × ℚ_[2]) where
  phi := LinearMap.prodMap LinearMap.id ((2 : ℚ_[2]) • LinearMap.id)
  phi_injective u w huw :=
    Prod.ext (by simpa using congrArg Prod.fst huw) (by simpa using congrArg Prod.snd huw)
  monodromy := LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2] ∘ₗ LinearMap.snd ℚ_[2] ℚ_[2] ℚ_[2]
  monodromy_phi d := by ext <;> simp
  act g :=
    { toFun := fun d => frobSign g • d
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun a d => by
        show frobSign g • a • d = a • frobSign g • d
        exact smul_comm _ _ _ }
  act_one d := by
    show frobSign 1 • d = d
    simp [frobSign]
  act_mul g h d := by
    show frobSign (g * h) • d = frobSign g • frobSign h • d
    rw [frobSign_mul, mul_smul]
  act_phi g d := by
    ext <;> simp
  act_monodromy g d := by
    ext <;> simp

/-- `Gal(𝔽_4/𝔽_2)` acts nontrivially on `frobSignMonodromy`. -/
lemma frobSignMonodromy_not_trivial : ∃ g : GalF4, frobSignMonodromy.act g (1, 0) ≠ (1, 0) := by
  obtain ⟨g, hg⟩ := frobSignModule_not_trivial
  refine ⟨g, fun h => hg ?_⟩
  change frobSign g * 1 = 1
  simpa [frobSignMonodromy] using congrArg Prod.fst h

/-- Fontaine, Définition 4.2.1 (p. 145): `ℚ₂²` (`φ = diag(1, 2)`, `N(x, y) = (y, 0)`) with
`Gal(𝔽_4/𝔽_2)` acting on both coordinates by `frobSign`, nontrivially
(`frobSignMonodromy_not_trivial`), as an object of the category of `(φ, N, G)`-modules. -/
def frobSignMonodromyObject : PhiNGModuleCat 2 (RingHom.id ℚ_[2]) GalF4 :=
  ⟨ℚ_[2] × ℚ_[2], frobSignMonodromy⟩

/-- Fontaine, Définition 4.2.1 (p. 145): the inclusion of `frobSignModule` as the first factor
of `frobSignMonodromy`, a morphism commuting with `φ`, `N` and the nontrivial `Gal(𝔽_4/𝔽_2)`-action. -/
def frobSignToMonodromy : PhiNGModule.Hom frobSignModule frobSignMonodromy where
  toLinearMap := LinearMap.inl ℚ_[2] ℚ_[2] ℚ_[2]
  map_phi _ := by simp [frobSignModule, frobSignMonodromy]
  map_monodromy _ := by simp [frobSignModule, frobSignMonodromy]
  map_act g d := by simp [frobSignModule, frobSignMonodromy]

/-- The morphism `frobSignToMonodromy` is nonzero. -/
theorem frobSignToMonodromy_apply_one : frobSignToMonodromy.toLinearMap 1 = (1, 0) := rfl

end GaloisModels

section IsocrystalAgreement

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (V : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V]

/-- The trivial group acting trivially on `K(p, k)`. -/
instance unitMulSemiringAction : MulSemiringAction Unit K(p, k) where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- An isocrystal `V` (`WittVector.Isocrystal p k V`) as a `(φ, N, G)`-module over `L₀ = K(p, k)`,
`G` trivial: `φ` the isocrystal Frobenius, `N = 0`. -/
def isocrystalPhiNGModule : PhiNGModule p φ(p, k) Unit V where
  phi := (WittVector.Isocrystal.frobenius p k (V := V)).toLinearMap
  phi_injective := (WittVector.Isocrystal.frobenius p k (V := V)).injective
  monodromy := 0
  monodromy_phi _ := by simp
  act _ := { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_phi _ _ := rfl
  act_monodromy _ _ := rfl

/-- The Frobenius of `isocrystalPhiNGModule` is the isocrystal Frobenius `Φ(p, k)`. -/
theorem isocrystalPhiNGModule_phi :
    (isocrystalPhiNGModule p k V).phi =
      (WittVector.Isocrystal.frobenius p k (V := V)).toLinearMap :=
  rfl

/-- An isocrystal is a `φ`-module relative to `K = K₀` (`L = K`): `isocrystalPhiNGModule` is a
discrete `(φ, G)`-module. -/
theorem isocrystalPhiNGModule_isPhiGModule : (isocrystalPhiNGModule p k V).IsPhiGModule :=
  ⟨fun _ => isOpen_discrete _, rfl⟩

end IsocrystalAgreement

/-- Non-instance: the monodromy example over `G_{ℚ₂} := Gal(ℚ₂/ℚ₂)` has no good reduction. -/
theorem monodromyExample_not_goodReduction (A : ValuationSubring ℚ_[2])
    (E : IntermediateField ℚ_[2] ℚ_[2]) : ¬ monodromyExample.HasGoodReductionOverField A E :=
  fun h => monodromyExample_not_isPhiGModule h.1

section Inertia

open Polynomial
open scoped Pointwise

/-- `K̄ = ℚ(X)`. -/
abbrev QX : Type := RatFunc ℚ

/-- The involution `X ↦ -X` of `ℚ(X)`. -/
def negX : QX ≃ₐ[ℚ] QX := IsFractionRing.algEquivOfAlgEquiv Polynomial.algEquivAevalNegX

lemma negX_algebraMap (q : ℚ[X]) :
    negX (algebraMap ℚ[X] QX q) = algebraMap ℚ[X] QX (q.comp (-X)) := by
  simp [negX, Polynomial.comp_eq_aeval]

lemma negX_negX (f : QX) : negX (negX f) = f := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℚ[X]) f
  simp only [map_div₀, negX_algebraMap, comp_neg_X_comp_neg_X]

lemma negX_X : negX RatFunc.X = -RatFunc.X := by
  rw [← RatFunc.algebraMap_X, negX_algebraMap, X_comp, map_neg]

lemma X_ne_neg_X : (RatFunc.X : QX) ≠ -RatFunc.X := fun h => RatFunc.X_ne_zero (by
  have h2 : (2 : QX) * RatFunc.X = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- A polynomial with `Q(0) ≠ 0` is nonzero in `ℚ(X)`. -/
lemma algebraMap_ne_zero_of_eval {R : ℚ[X]} (hR : R.eval 0 ≠ 0) : algebraMap ℚ[X] QX R ≠ 0 :=
  fun h => hR (by rw [(IsFractionRing.injective ℚ[X] QX) (h.trans (map_zero _).symm), eval_zero])

/-- The `X`-adic valuation ring `{P/Q | Q(0) ≠ 0}` of `ℚ(X)`. -/
def xadic : ValuationSubring QX where
  carrier := {f | ∃ P Q : ℚ[X], Q.eval 0 ≠ 0 ∧ f = algebraMap _ _ P / algebraMap _ _ Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * P', Q * Q', by rw [eval_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [eval_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ (algebraMap_ne_zero_of_eval hQ) (algebraMap_ne_zero_of_eval hQ'), map_add,
      map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
  mem_or_inv_mem' f := by
    by_cases hd : f.denom.eval 0 = 0
    · obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
      have hn : f.num.eval 0 ≠ 0 := fun hn => by
        have := congrArg (eval 0) hab
        simp only [eval_add, eval_mul, hn, hd, mul_zero, add_zero, eval_one] at this
        exact zero_ne_one this
      refine Or.inr ⟨f.denom, f.num, hn, ?_⟩
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [inv_div]
    · exact Or.inl ⟨f.num, f.denom, hd, (RatFunc.num_div_denom f).symm⟩

lemma X_mem_xadic : (RatFunc.X : QX) ∈ xadic := ⟨X, 1, by simp, by simp⟩

lemma X_not_isUnit : ¬ IsUnit (⟨RatFunc.X, X_mem_xadic⟩ : xadic) := by
  rintro ⟨u, hu⟩
  obtain ⟨P, Q, hQ, hPQ⟩ := (u⁻¹ : xadicˣ).1.2
  have h1 : (RatFunc.X : QX) * (u⁻¹ : xadicˣ).1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [hu] at this
    exact this
  rw [hPQ, ← RatFunc.algebraMap_X, ← mul_div_assoc, ← map_mul,
    div_eq_one_iff_eq (algebraMap_ne_zero_of_eval hQ)] at h1
  have h2 := congrArg (eval 0) (IsFractionRing.injective ℚ[X] QX h1)
  simp only [eval_mul, eval_X, zero_mul] at h2
  exact hQ h2.symm

/-- The `X`-adic valuation ring is not all of `ℚ(X)`. -/
theorem xadic_ne_top : xadic ≠ ⊤ := fun h =>
  X_not_isUnit (IsUnit.of_mul_eq_one ⟨(RatFunc.X)⁻¹, h ▸ ValuationSubring.mem_top _⟩
    (Subtype.ext (mul_inv_cancel₀ RatFunc.X_ne_zero)))

lemma negX_mem {f : QX} (hf : f ∈ xadic) : negX f ∈ xadic := by
  obtain ⟨P, Q, hQ, rfl⟩ := hf
  refine ⟨P.comp (-X), Q.comp (-X), by simpa [eval_comp] using hQ, ?_⟩
  rw [map_div₀, negX_algebraMap, negX_algebraMap]

lemma negX_sub_mem {f : QX} (hf : f ∈ xadic) : ∃ r ∈ xadic, negX f - f = RatFunc.X * r := by
  obtain ⟨P, Q, hQ, rfl⟩ := hf
  have hQ' : (Q.comp (-X)).eval 0 ≠ 0 := by simpa [eval_comp] using hQ
  obtain ⟨R, hR⟩ : X ∣ P.comp (-X) * Q - Q.comp (-X) * P := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [eval_comp, mul_comm]
  refine ⟨algebraMap _ _ R / algebraMap _ _ (Q.comp (-X) * Q),
    ⟨R, _, by rw [eval_mul]; exact mul_ne_zero hQ' hQ, rfl⟩, ?_⟩
  rw [map_div₀, negX_algebraMap, negX_algebraMap,
    div_sub_div _ _ (algebraMap_ne_zero_of_eval hQ') (algebraMap_ne_zero_of_eval hQ),
    ← RatFunc.algebraMap_X,
    ← mul_div_assoc, ← map_mul (algebraMap ℚ[X] QX) X R, ← hR]
  simp only [map_sub, map_mul]

/-- `Γ = ⟨X ↦ -X⟩`, of order `2`. -/
abbrev NegXGroup : Subgroup (QX ≃ₐ[ℚ] QX) := Subgroup.zpowers negX

instance : Finite NegXGroup :=
  (finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, AlgEquiv.ext fun f => by
    rw [pow_two, AlgEquiv.mul_apply, negX_negX, AlgEquiv.one_apply]⟩)).to_subtype

/-- `K = ℚ(X)^{X ↦ -X} = ℚ(X²)`. -/
abbrev KX : Subfield QX := FixedPoints.subfield NegXGroup QX

example : DiscreteTopology Gal(QX/KX) := inferInstance

/-- `X ↦ -X` as an element of `Gal(ℚ(X)/ℚ(X²))`. -/
def negXGal : Gal(QX/KX) :=
  { negX with commutes' := fun k => k.2 ⟨negX, Subgroup.mem_zpowers negX⟩ }

lemma X_sq_mem : (RatFunc.X : QX) ^ 2 ∈ KX := fun g =>
  (Subgroup.zpowers_le.2 (show negX ∈ MulAction.stabilizer (QX ≃ₐ[ℚ] QX) ((RatFunc.X : QX) ^ 2)
    by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, map_pow, negX_X, neg_sq])) g.2

lemma gal_X (g : Gal(QX/KX)) : g RatFunc.X = RatFunc.X ∨ g RatFunc.X = -RatFunc.X := by
  have h : g (RatFunc.X ^ 2) = RatFunc.X ^ 2 := g.commutes ⟨_, X_sq_mem⟩
  rw [map_pow] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

open Classical in
/-- The sign character of `Gal(ℚ(X)/ℚ(X²))` (`X ↦ -X` goes to `-1`). -/
def negXSign (g : Gal(QX/KX)) : ℚ_[2] := if g RatFunc.X = RatFunc.X then 1 else -1

lemma negXSign_mul (g h : Gal(QX/KX)) : negXSign (g * h) = negXSign g * negXSign h := by
  have hgh : (g * h) RatFunc.X = g (h RatFunc.X) := rfl
  rcases gal_X h with hh | hh <;> rcases gal_X g with hg | hg <;>
    simp [negXSign, hgh, hh, hg, X_ne_neg_X.symm]

instance : MulSemiringAction Gal(QX/KX) ℚ_[2] where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- `D = ℚ₂`, `φ = 1`, `N = 0`, `Gal(ℚ(X)/ℚ(X²))` acting by its sign character. -/
def negXSignModule : PhiNGModule 2 (RingHom.id ℚ_[2]) Gal(QX/KX) ℚ_[2] where
  phi := LinearMap.id
  phi_injective _ _ h := h
  monodromy := 0
  monodromy_phi _ := by simp
  act g :=
    { toFun := fun d => negXSign g * d
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun a d => by
        show negXSign g * (a * d) = a * (negXSign g * d)
        ring }
  act_one d := by
    show negXSign 1 * d = d
    simp [negXSign]
  act_mul g h d := by
    show negXSign (g * h) * d = negXSign g * (negXSign h * d)
    rw [negXSign_mul]
    ring
  act_phi _ _ := rfl
  act_monodromy _ _ := by simp

/-- `negXSignModule` is a `(φ, G_K)`-module: discrete (`Gal(ℚ(X)/ℚ(X²))` is finite) with `N = 0`. -/
theorem negXSignModule_isPhiGModule : negXSignModule.IsPhiGModule :=
  ⟨fun _ => isOpen_discrete _, rfl⟩

/-- `X ↦ -X` preserves the `X`-adic valuation ring. -/
lemma negXGal_mem_decomposition : negXGal ∈ xadic.decompositionSubgroup KX := by
  rw [MulAction.mem_stabilizer_iff]
  ext f
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have hinv : negXGal⁻¹ = negXGal := inv_eq_of_mul_eq_one_left (AlgEquiv.ext negX_negX)
  rw [hinv]
  exact ⟨fun h => negX_negX f ▸ negX_mem h, negX_mem⟩

/-- `X ↦ -X` lies in the inertia group `I_L` of the `X`-adic valuation ring over `K = ℚ(X²)`,
`L = K`: it acts trivially on the residue field. -/
theorem negXGal_mem_inertia :
    negXGal ∈ (xadic.inertiaSubgroup KX).map (xadic.decompositionSubgroup KX).subtype ⊓
      (⊥ : IntermediateField KX QX).fixingSubgroup := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_map.2 ⟨⟨negXGal, negXGal_mem_decomposition⟩, ?_, rfl⟩,
    ?_⟩
  · refine MonoidHom.mem_ker.2 (RingEquiv.ext fun r => ?_)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    change (⟨negXGal, negXGal_mem_decomposition⟩ : xadic.decompositionSubgroup KX) •
      IsLocalRing.residue xadic a = IsLocalRing.residue xadic a
    rw [← IsLocalRing.ResidueField.residue_smul]
    refine Ideal.Quotient.eq.2 ?_
    obtain ⟨r, hr, hra⟩ := negX_sub_mem a.2
    have : (⟨negXGal, negXGal_mem_decomposition⟩ : xadic.decompositionSubgroup KX) • a - a =
        ⟨RatFunc.X, X_mem_xadic⟩ * ⟨r, hr⟩ := Subtype.ext hra
    rw [this]
    exact Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 X_not_isUnit)
  · rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top _

lemma negXSignModule_act : negXSignModule.act negXGal 1 = -1 := by
  change negXSign negXGal * 1 = -1
  have : negXGal RatFunc.X = -RatFunc.X := negX_X
  simp [negXSign, this, X_ne_neg_X.symm]

/-- Non-instance (inertia exercised, `A ≠ ⊤`): for `K̄ = ℚ(X)`, `K = ℚ(X²)`, `A` the `X`-adic
valuation ring and `L = K`, the `(φ, G_K)`-module `ℚ₂` with the sign character is discrete with
`N = 0` (`negXSignModule_isPhiGModule`) but not semi-stable over `L`: `X ↦ -X ∈ I_L` acts by
`-1`. -/
theorem negXSignModule_not_isSemistableOverField :
    ¬ negXSignModule.IsSemistableOverField xadic ⊥ := fun h => by
  have h1 := h.2 negXGal negXGal_mem_inertia 1
  rw [negXSignModule_act] at h1
  norm_num at h1

/-- Non-instance (inertia exercised, `A ≠ ⊤`): the same module has `N = 0` and is discrete, but has
no good reduction over `L = K = ℚ(X²)`: the failure comes from `I_L`. -/
theorem negXSignModule_not_hasGoodReductionOverField :
    ¬ negXSignModule.HasGoodReductionOverField xadic ⊥ := fun h =>
  negXSignModule_not_isSemistableOverField h.2

end Inertia

/-- A filtered module over the discrete `Gal` is an object of `MF_{L/K}(φ,N)`. -/
theorem idFiltered_mem :
    FilteredPhiNModuleCat.isDiscrete 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal ⟨ℚ_[2], idFiltered⟩ :=
  isDiscrete_gal _

/-- Non-instance: the filtered sign module over the indiscrete `C₂` is not in `MF_{L/K}(φ,N)`. -/
theorem signFiltered_not_mem :
    ¬ FilteredPhiNModuleCat.isDiscrete 2 (RingHom.id ℚ_[2]) C₂ ℚ_[2] hC₂ ⟨ℚ_[2], signFiltered⟩ :=
  signModule_not_discrete

/-- `idFiltered` as an object of `MF_{L/K}(φ,N)`. -/
def idFilteredMF : DiscreteFilteredPhiNModuleCat.{0} 2 (RingHom.id ℚ_[2]) Gal ℚ_[2] hGal :=
  ⟨⟨ℚ_[2], idFiltered⟩, idFiltered_mem⟩

open CategoryTheory in
/-- Non-instance: `MF_{L/K}(φ,N)` is `ℚ₂`-linear with a nontrivial scalar action, `2 • 𝟙 ≠ 𝟙` on
`idFilteredMF`. -/
theorem mf_two_smul_id_ne_id : (2 : ℚ_[2]) • 𝟙 idFilteredMF ≠ 𝟙 idFilteredMF := by
  intro h
  have h1 := LinearMap.congr_fun
    (congrArg (fun f =>
      FilteredPhiNModule.Hom.toLinearMap (CategoryTheory.InducedCategory.Hom.hom f)) h)
    (show idFilteredMF.obj.carrier from (1 : ℚ_[2]))
  change (algebraMap ℚ_[2] ℚ_[2] 2) • (1 : ℚ_[2]) = 1 at h1
  norm_num at h1

open CategoryTheory in
/-- The additive and `ℚ₂`-linear structures of `MF_{L/K}(φ,N)` agree: `𝟙 + 𝟙 = 2 • 𝟙`. -/
theorem mf_add_id : 𝟙 idFilteredMF + 𝟙 idFilteredMF = (2 : ℚ_[2]) • 𝟙 idFilteredMF := by
  refine CategoryTheory.ObjectProperty.hom_ext _
    (FilteredPhiNModule.Hom.ext (LinearMap.ext fun x => ?_))
  change x + x = algebraMap ℚ_[2] ℚ_[2] 2 • x
  rw [Algebra.algebraMap_self_apply, two_smul]

open CategoryTheory in
/-- `MF_{L/K}(φ,N)` inherits the `ℚ₂`-linear structure of `FilteredPhiNModuleCat`. -/
theorem linear_mf :
    Nonempty (Linear ℚ_[2] (DiscreteFilteredPhiNModuleCat.{0} 2 (RingHom.id ℚ_[2]) Gal ℚ_[2]
      hGal)) := ⟨inferInstance⟩

end DiscretePhiNModuleSanity
