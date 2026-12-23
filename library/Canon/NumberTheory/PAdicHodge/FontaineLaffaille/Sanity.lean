import Canon.NumberTheory.PAdicHodge.FontaineLaffaille
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory WittVector FilteredPhiModuleCat
open scoped Isocrystal TensorProduct

noncomputable section

namespace FontaineLaffailleSanity

/-- `ℚ/ℤ`. -/
abbrev QZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

theorem three_smul_zmod (x : ZMod 3) : ((3 : ℕ) : ℤ) • x = 0 := by
  rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- `x ↦ x/3 mod ℤ` on `ℤ/3`. -/
def chi : ZMod 3 →+ QZ :=
  ZMod.lift 3 ⟨(QuotientAddGroup.mk' _).comp ((AddMonoidHom.mulLeft (3 : ℚ)⁻¹).comp
    (Int.castAddHom ℚ)), by
      change (((3 : ℚ)⁻¹ * (((3 : ℕ) : ℤ) : ℚ) : ℚ) : QZ) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by norm_num⟩⟩

theorem chi_intCast (n : ℤ) : chi (n : ZMod 3) = (((n : ℚ) / 3 : ℚ) : QZ) := by
  rw [chi, ZMod.lift_coe]
  change (((3 : ℚ)⁻¹ * (n : ℚ) : ℚ) : QZ) = _
  rw [div_eq_inv_mul]

theorem chi_eq_zero_iff (x : ZMod 3) : chi x = 0 ↔ x = 0 := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  rw [chi_intCast, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hm
    have h : (n : ℚ) = 3 * m := by rw [hm]; ring
    exact_mod_cast h
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    ring

/-- The pairing `(f, x) ↦ f x / 3 mod ℤ` on `ℤ/3`. -/
def pairing : ZMod 3 →+ ZMod 3 →+ QZ := AddMonoidHom.compr₂ AddMonoidHom.mul chi

theorem pairing_apply (f x : ZMod 3) : pairing f x = chi (f * x) := rfl

theorem pairing_bijective : Function.Bijective pairing := by
  refine ⟨fun f f' h => ?_, fun g => ?_⟩
  · have h1 := DFunLike.congr_fun h 1
    rw [pairing_apply, pairing_apply, mul_one, mul_one] at h1
    rw [← sub_eq_zero, ← chi_eq_zero_iff, map_sub, h1, sub_self]
  · obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (g 1)
    have h3 : (3 : ℕ) • g 1 = 0 := by
      rw [← map_nsmul, show (3 : ℕ) • (1 : ZMod 3) = 0 by decide, map_zero]
    rw [← hr, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff] at h3
    obtain ⟨m, hm⟩ := h3
    have hrm : r = (m : ℚ) / 3 := by
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
      push_cast at hm
      linarith
    refine ⟨(m : ZMod 3), AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [pairing_apply, ← Int.cast_mul, chi_intCast,
      show (n : ZMod 3) = n • (1 : ZMod 3) by rw [zsmul_eq_mul, mul_one], map_zsmul, ← hr,
      ← QuotientAddGroup.mk_zsmul, hrm, zsmul_eq_mul]
    congr 1
    push_cast
    ring

/-- `μ₃`: `ℤ/3` with `D⁰ = D`, `φ_0 = id`, `φ_{-1} = 0`. -/
def multObj : FontaineLaffailleCat 3 ℤ where
  carrier := ZMod 3
  fil := ⊤
  phiNegOne := 0
  phiZero := (⊤ : Submodule ℤ (ZMod 3)).subtype
  phiNegOne_apply x := (three_smul_zmod (x : ZMod 3)).symm
  range_sup_range := by rw [Submodule.range_subtype, sup_top_eq]

/-- `ℤ/3`: `D⁰ = 0`, `φ_{-1} = id`, `φ_0 = 0`. -/
def etObj : FontaineLaffailleCat 3 ℤ where
  carrier := ZMod 3
  fil := ⊥
  phiNegOne := LinearMap.id
  phiZero := 0
  phiNegOne_apply x := by
    have hx : (x : ZMod 3) = 0 := (Submodule.mem_bot ℤ).1 x.2
    simp [hx]
  range_sup_range := by rw [LinearMap.range_id, top_sup_eq]

/-- `(ℤ/3)²` with `D⁰ = ℤ/3 × 0`, `φ_0(a, 0) = (0, a)` and `φ_{-1}(a, b) = (b, 0)` (the shape
of the object of `E[3]` for a supersingular `E`): `0 ≠ D⁰ ≠ D`. -/
def ssObj : FontaineLaffailleCat 3 ℤ where
  carrier := ZMod 3 × ZMod 3
  fil := LinearMap.range (LinearMap.inl ℤ (ZMod 3) (ZMod 3))
  phiNegOne := (LinearMap.inl ℤ (ZMod 3) (ZMod 3)).comp (LinearMap.snd ℤ (ZMod 3) (ZMod 3))
  phiZero := ((LinearMap.inr ℤ (ZMod 3) (ZMod 3)).comp (LinearMap.fst ℤ (ZMod 3) (ZMod 3))).comp
    (LinearMap.range (LinearMap.inl ℤ (ZMod 3) (ZMod 3))).subtype
  phiNegOne_apply x := by
    obtain ⟨⟨y, a, ha⟩, rfl⟩ : ∃ y, y = x := ⟨x, rfl⟩
    subst ha
    ext <;> simp
    left
    rfl
  range_sup_range := by
    refine eq_top_iff.2 fun v _ => ?_
    have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
    rw [hv]
    exact Submodule.add_mem_sup ⟨(0, v.1), rfl⟩ ⟨⟨(v.2, 0), v.2, rfl⟩, rfl⟩

/-- `(ℤ/3)²` with `D⁰ = ℤ/3 × 0`, `φ_0(a, 0) = (a, 0)` and `φ_{-1}(a, b) = (b, b)`: an extension
of `etObj` by `multObj` with `0 ≠ D⁰ ≠ D`. (It splits: `b ↦ (b, b)` is a morphism
`etObj ⟶ extObj`.) -/
def extObj : FontaineLaffailleCat 3 ℤ where
  carrier := ZMod 3 × ZMod 3
  fil := LinearMap.range (LinearMap.inl ℤ (ZMod 3) (ZMod 3))
  phiNegOne := ((LinearMap.inl ℤ (ZMod 3) (ZMod 3)) + (LinearMap.inr ℤ (ZMod 3) (ZMod 3))).comp
    (LinearMap.snd ℤ (ZMod 3) (ZMod 3))
  phiZero := (LinearMap.range (LinearMap.inl ℤ (ZMod 3) (ZMod 3))).subtype
  phiNegOne_apply x := by
    obtain ⟨⟨y, a, ha⟩, rfl⟩ : ∃ y, y = x := ⟨x, rfl⟩
    subst ha
    ext
    · simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.inl_apply,
        LinearMap.snd_apply, LinearMap.add_apply, LinearMap.inr_apply, Prod.smul_mk,
        three_smul_zmod]
      simp
    · simp
  range_sup_range := by
    refine eq_top_iff.2 fun v _ => ?_
    have hv : v = (v.2, v.2) + (v.1 - v.2, 0) := by ext <;> simp
    rw [hv]
    exact Submodule.add_mem_sup ⟨(0, v.2), by simp⟩ ⟨⟨(v.1 - v.2, 0), v.1 - v.2, rfl⟩, rfl⟩

/-- If `ℓ` kills `D`, then `φ_{-1}` vanishes on `D⁰` (`φ_{-1}|_{D⁰} = ℓ φ_0`). -/
theorem phiNegOne_fil_eq_zero {ℓ : ℕ} {O : Type} [CommRing O] (D : FontaineLaffailleCat ℓ O)
    (h : ∀ x : D, (ℓ : O) • x = 0) (x : D.fil) : D.phiNegOne x = 0 := by
  rw [D.phiNegOne_apply, h]

/-- A nonzero `D` cannot have `D⁰ = 0` and `φ_{-1} = 0` (`Im φ_{-1} + Im φ_0 = D`). -/
theorem subsingleton_of_fil_eq_bot_of_phiNegOne_eq_zero {ℓ : ℕ} {O : Type} [CommRing O]
    (D : FontaineLaffailleCat ℓ O) (h0 : D.fil = ⊥) (h1 : D.phiNegOne = 0) : Subsingleton D := by
  have hz : ∀ y : D.fil, D.phiZero y = 0 := fun y => by
    have hy : (y : D) ∈ (⊥ : Submodule O D) := by rw [← h0]; exact y.2
    have hy0 : y = 0 := Subtype.ext ((Submodule.mem_bot O).1 hy)
    rw [hy0, map_zero]
  have htop := D.range_sup_range
  rw [h1, LinearMap.range_zero, bot_sup_eq, eq_top_iff] at htop
  refine ⟨fun a b => ?_⟩
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (htop (Submodule.mem_top : a ∈ ⊤))
  obtain ⟨z, hz'⟩ := LinearMap.mem_range.1 (htop (Submodule.mem_top : b ∈ ⊤))
  rw [← hy, ← hz', hz, hz]

/-- The identity of `ℤ/3` is not a morphism `etObj ⟶ multObj`: it does not commute with
`φ_{-1}`. -/
theorem not_exists_hom_etObj_multObj : ¬ ∃ f : etObj ⟶ multObj, ∀ x : ZMod 3, f.hom x = x := by
  rintro ⟨f, hf⟩
  have h := f.phiNegOne_comm (1 : ZMod 3)
  rw [hf, hf] at h
  have h' : (1 : ZMod 3) = 0 := h
  exact absurd h' (by decide)

/-- The inversion `[-1] : μ_3 → μ_3` as an endomorphism of `multObj` in `MF_ℤ` (`ℓ = 3`):
`x ↦ -x` preserves `D⁰ = D` and commutes with `φ_{-1} = 0` and `φ_0 = id`. -/
def multObjNeg : FontaineLaffailleCat.Hom multObj multObj where
  hom := -(LinearMap.id : ZMod 3 →ₗ[ℤ] ZMod 3)
  map_fil _ _ := show _ ∈ (⊤ : Submodule ℤ (ZMod 3)) from Submodule.mem_top
  phiNegOne_comm x := by
    show -((0 : ZMod 3 →ₗ[ℤ] ZMod 3) x) = (0 : ZMod 3 →ₗ[ℤ] ZMod 3) (-x)
    rw [LinearMap.zero_apply, LinearMap.zero_apply, neg_zero]
  phiZero_comm _ := rfl

/-- The inversion of `μ_3` is not the identity morphism: it sends `1` to `-1 = 2 ≠ 1`. -/
theorem multObjNeg_ne_id : (multObjNeg : multObj ⟶ multObj) ≠ 𝟙 multObj := fun h => by
  have h1 := congrArg (fun f : multObj ⟶ multObj => f.hom (1 : ZMod 3)) h
  have h2 : (-1 : ZMod 3) = 1 := h1
  exact absurd h2 (by decide)

/-- The inclusion `μ_3 → extObj`, `a ↦ (a, 0)`. It preserves `D⁰` (`ℤ/3 × 0`), and it commutes
with `φ_{-1}` (`0` on `multObj`, `(a, 0) ↦ (0, 0)` on `extObj`) and with `φ_0`. -/
def multExtInl : FontaineLaffailleCat.Hom multObj extObj where
  hom := LinearMap.inl ℤ (ZMod 3) (ZMod 3)
  map_fil x _ := ⟨x, rfl⟩
  phiNegOne_comm x := by
    show (0 : ZMod 3 × ZMod 3) = (0 + 0, 0 + 0)
    rw [add_zero]
    rfl
  phiZero_comm _ := rfl

/-- The diagonal `a ↦ (a, a)` is not a morphism `multObj ⟶ extObj`: it does not carry
`D⁰ = ℤ/3` into `D⁰ = ℤ/3 × 0`. -/
theorem not_exists_hom_multObj_extObj_diag :
    ¬ ∃ f : multObj ⟶ extObj, ∀ x : ZMod 3, f.hom x = (x, x) := by
  rintro ⟨f, hf⟩
  obtain ⟨y, hy⟩ := f.map_fil (1 : ZMod 3)
    (Submodule.mem_top : (1 : ZMod 3) ∈ (⊤ : Submodule ℤ (ZMod 3)))
  rw [hf] at hy
  have h : (0 : ZMod 3) = 1 := congrArg Prod.snd hy
  exact absurd h (by decide)

/-- `etObj` (`ℤ/3`) is the dual of `multObj` (`μ_3`). -/
theorem isDual_multObj_etObj : FontaineLaffailleCat.IsDual multObj etObj pairing := by
  refine ⟨fun (a : ℤ) (f x : ZMod 3) => ?_, pairing_bijective, fun (f : ZMod 3) => ?_,
    fun (f x : ZMod 3) (y : (⊤ : Submodule ℤ (ZMod 3))) => ?_,
    fun (f : (⊥ : Submodule ℤ (ZMod 3))) (x : ZMod 3) (y : (⊤ : Submodule ℤ (ZMod 3))) => ?_⟩
  · show chi ((a • f) * x) = chi (f * (a • x))
    rw [smul_mul_assoc, mul_smul_comm]
  · show f ∈ (⊥ : Submodule ℤ (ZMod 3)) ↔ ∀ x ∈ (⊤ : Submodule ℤ (ZMod 3)), chi (f * x) = 0
    rw [Submodule.mem_bot]
    refine ⟨fun hf x _ => by rw [hf, zero_mul, map_zero], fun h => ?_⟩
    have := h 1 Submodule.mem_top
    rwa [mul_one, chi_eq_zero_iff] at this
  · show chi (f * (0 + (y : ZMod 3))) = chi (f * (((3 : ℕ) : ℤ) • x + (y : ZMod 3)))
    rw [three_smul_zmod]
  · have hf : (f : ZMod 3) = 0 := (Submodule.mem_bot ℤ).1 f.2
    show chi (0 * _) = chi ((f : ZMod 3) * x)
    rw [hf, zero_mul, zero_mul]

/-- `multObj` (`μ_3`) is the dual of `etObj` (`ℤ/3`). -/
theorem isDual_etObj_multObj : FontaineLaffailleCat.IsDual etObj multObj pairing := by
  refine ⟨fun (a : ℤ) (f x : ZMod 3) => ?_, pairing_bijective, fun (f : ZMod 3) => ?_,
    fun (f x : ZMod 3) (y : (⊥ : Submodule ℤ (ZMod 3))) => ?_,
    fun (f : (⊤ : Submodule ℤ (ZMod 3))) (x : ZMod 3) (y : (⊥ : Submodule ℤ (ZMod 3))) => ?_⟩
  · show chi ((a • f) * x) = chi (f * (a • x))
    rw [smul_mul_assoc, mul_smul_comm]
  · show f ∈ (⊤ : Submodule ℤ (ZMod 3)) ↔ ∀ x ∈ (⊥ : Submodule ℤ (ZMod 3)), chi (f * x) = 0
    refine ⟨fun _ x hx => ?_, fun _ => Submodule.mem_top⟩
    rw [(Submodule.mem_bot ℤ).1 hx, mul_zero, map_zero]
  · have hy : (y : ZMod 3) = 0 := (Submodule.mem_bot ℤ).1 y.2
    show chi (0 * _) = chi (f * (((3 : ℕ) : ℤ) • x + (y : ZMod 3)))
    rw [hy, three_smul_zmod, zero_mul, add_zero, mul_zero]
  · show chi ((f : ZMod 3) * (x + 0)) = chi ((f : ZMod 3) * x)
    rw [add_zero]

/-- `multObj` is not self-dual under `pairing`: `(D*)⁰` must annihilate `D⁰`. -/
theorem not_isDual_multObj_multObj : ¬ FontaineLaffailleCat.IsDual multObj multObj pairing := by
  rintro ⟨-, -, h, -, -⟩
  have h' : ∀ f : ZMod 3, f ∈ (⊤ : Submodule ℤ (ZMod 3)) →
      ∀ x ∈ (⊤ : Submodule ℤ (ZMod 3)), chi (f * x) = 0 := fun f => (h f).1
  have h'' := h' 1 Submodule.mem_top 1 Submodule.mem_top
  rw [mul_one, chi_eq_zero_iff] at h''
  exact absurd h'' (by decide)

/-- The zero object of `MF_O`: `D = 0`. -/
abbrev zeroObj (ℓ : ℕ) (O : Type) [CommRing O] : FontaineLaffailleCat ℓ O where
  carrier := PUnit
  fil := ⊤
  phiNegOne := 0
  phiZero := 0
  phiNegOne_apply _ := Subsingleton.elim _ _
  range_sup_range := Subsingleton.elim _ _

/-- The zero object of `MF_O` is its own dual via the zero pairing. -/
theorem isDual_zeroObj (ℓ : ℕ) (O : Type) [CommRing O] :
    FontaineLaffailleCat.IsDual (zeroObj ℓ O) (zeroObj ℓ O) 0 := by
  refine ⟨fun _ _ _ => rfl, ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _, fun g => ⟨0, ?_⟩⟩,
    fun f => ⟨fun _ _ _ => rfl, fun _ => trivial⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  ext x
  change (0 : QZ) = g x
  rw [show x = 0 from Subsingleton.elim (α := PUnit) _ _, map_zero]

section FLModule

variable (p : ℕ) [Fact p.Prime]

/-- `W(𝔽_p)/p`. -/
abbrev Mp : Type := WittVector p (ZMod p) ⧸ Ideal.span {(p : WittVector p (ZMod p))}

theorem p_smul_Mp (m : Mp p) : (p : WittVector p (ZMod p)) • m = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right a _ (Ideal.subset_span (Set.mem_singleton _))

instance : Nontrivial (Mp p) := Ideal.Quotient.nontrivial_iff.2 (by
  rw [Ne, Ideal.span_singleton_eq_top]; exact (WittVector.irreducible p).not_isUnit)

theorem isFiniteLength_Mp : IsFiniteLength (WittVector p (ZMod p)) (Mp p) := by
  have hmax : (Ideal.span {(p : WittVector p (ZMod p))}).IsMaximal := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible p)]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have : IsSimpleModule (WittVector p (ZMod p)) (Mp p) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hmax)
  have : IsSimpleModule (WittVector p (ZMod p))
      (Mp p ⧸ (⊥ : Submodule (WittVector p (ZMod p)) (Mp p))) :=
    IsSimpleModule.congr (Submodule.quotEquivOfEqBot ⊥ rfl)
  exact IsFiniteLength.of_simple_quotient (N := ⊥) IsFiniteLength.of_subsingleton

/-- `σ = id` on `W(𝔽_p)/p`, as a `σ`-semilinear map. -/
def frobId : Mp p →ₛₗ[(WittVector.frobenius : WittVector p (ZMod p) →+* WittVector p (ZMod p))]
    Mp p where
  toFun := id
  map_add' _ _ := rfl
  map_smul' a x := by simp [WittVector.frobenius_zmodp]

/-- `Fil^i = M` for `i ≤ a`, `0` for `i > a`. -/
def jumpFil (a i : ℤ) : Submodule (WittVector p (ZMod p)) (Mp p) := if i ≤ a then ⊤ else ⊥

/-- `φ^a = σ`, `φ^i = 0` for `i ≠ a`. -/
def jumpPhi (a i : ℤ) :
    jumpFil p a i →ₛₗ[(WittVector.frobenius : WittVector p (ZMod p) →+* WittVector p (ZMod p))]
      Mp p :=
  if i = a then (frobId p).comp (jumpFil p a i).subtype else 0

/-- The Fontaine–Laffaille module `W(𝔽_p)/p` of weight `a ≥ 0`. -/
def jumpFL (a : ℤ) (ha : 0 ≤ a) : FontaineLaffailleModule p (ZMod p) (Mp p) where
  isFiniteLength := isFiniteLength_Mp p
  fil := jumpFil p a
  antitone i j hij := by
    unfold jumpFil
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact absurd (hij.trans h₁) h₂
  fil_zero := if_pos ha
  exists_fil_eq_bot := ⟨a + 1, if_neg (by omega)⟩
  phi := jumpPhi p a
  phi_restrict i x hx := by
    rw [p_smul_Mp]
    by_cases hi : i = a
    · have hbot : jumpFil p a (i + 1) = ⊥ := if_neg (by omega)
      have hx' := hx
      rw [hbot] at hx'
      have hx0 : x = 0 := (Submodule.mem_bot _).1 hx'
      subst hx0
      convert map_zero (jumpPhi p a i)
      rfl
    · rw [jumpPhi, if_neg hi, LinearMap.zero_apply]
  iSup_range := eq_top_iff.2 fun y _ => AddSubgroup.mem_iSup_of_mem a
    (AddMonoidHom.mem_range.2 ⟨⟨y, by rw [jumpFil, if_pos le_rfl]; exact Submodule.mem_top⟩,
      by rw [jumpPhi, if_pos rfl]; rfl⟩)

/-- The weight-`0` module `W(𝔽_3)/3` (the module of the trivial representation `ℤ/3`). -/
def unitFL3 : FontaineLaffailleModule 3 (ZMod 3) (Mp 3) := jumpFL 3 0 le_rfl

/-- A `W(𝔽_p)`-linear map read as a `σ`-semilinear one (`σ = id` on `W(𝔽_p)`). -/
def frobLin {N N' : Type} [AddCommGroup N] [Module (WittVector p (ZMod p)) N] [AddCommGroup N']
    [Module (WittVector p (ZMod p)) N'] (f : N →ₗ[WittVector p (ZMod p)] N') :
    N →ₛₗ[(WittVector.frobenius : WittVector p (ZMod p) →+* WittVector p (ZMod p))] N' where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by simp [WittVector.frobenius_zmodp]

/-- `Fil^i (W(𝔽_p)/p)²`: everything for `i ≤ 0`, `W(𝔽_p)/p × 0` for `i = 1`, `0` for `i ≥ 2`. -/
def twoFil (i : ℤ) : Submodule (WittVector p (ZMod p)) (Mp p × Mp p) :=
  if i ≤ 0 then ⊤ else if i = 1 then LinearMap.range (LinearMap.inl _ (Mp p) (Mp p)) else ⊥

/-- `φ⁰(a, b) = (b, 0)`, `φ¹(a, 0) = (0, a)`, `φ^i = 0` for `i ∉ {0, 1}`. -/
def twoPhi (i : ℤ) :
    twoFil p i →ₛₗ[(WittVector.frobenius : WittVector p (ZMod p) →+* WittVector p (ZMod p))]
      Mp p × Mp p :=
  if i = 0 then (frobLin p ((LinearMap.inl _ (Mp p) (Mp p)).comp
      (LinearMap.snd _ (Mp p) (Mp p)))).comp (twoFil p i).subtype
  else if i = 1 then (frobLin p ((LinearMap.inr _ (Mp p) (Mp p)).comp
      (LinearMap.fst _ (Mp p) (Mp p)))).comp (twoFil p i).subtype
  else 0

/-- The rank-2 Fontaine–Laffaille module `(W(𝔽_p)/p)²` with `Fil¹ = W(𝔽_p)/p × 0`, `Fil² = 0`,
`φ⁰(a, b) = (b, 0)` and `φ¹(a, 0) = (0, a)`. -/
def twoFL : FontaineLaffailleModule p (ZMod p) (Mp p × Mp p) where
  isFiniteLength := by
    have ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 (isFiniteLength_Mp p)
    exact isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩
  fil := twoFil p
  antitone i j hij := by
    unfold twoFil
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
  fil_zero := if_pos le_rfl
  exists_fil_eq_bot := ⟨2, by rw [twoFil, if_neg (by omega), if_neg (by omega)]⟩
  phi := twoPhi p
  phi_restrict i x hx := by
    rw [show (p : WittVector p (ZMod p)) • twoPhi p (i + 1) ⟨x, hx⟩ = 0 from
      Prod.ext (p_smul_Mp p _) (p_smul_Mp p _)]
    by_cases h0 : i = 0
    · subst h0
      have h1 : twoFil p (0 + 1) = LinearMap.range (LinearMap.inl _ (Mp p) (Mp p)) := by
        rw [twoFil, if_neg (by omega), if_pos (by omega)]
      rw [h1] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [twoPhi, if_pos rfl]
      rfl
    · by_cases h1 : i = 1
      · subst h1
        have hbot : twoFil p (1 + 1) = ⊥ := by
          rw [twoFil, if_neg (by omega), if_neg (by omega)]
        have hx' := hx
        rw [hbot] at hx'
        have hx0 : x = 0 := (Submodule.mem_bot _).1 hx'
        subst hx0
        convert map_zero (twoPhi p 1)
        rfl
      · rw [twoPhi, if_neg h0, if_neg h1, LinearMap.zero_apply]
  iSup_range := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : y = (y.1, 0) + (0, y.2) := by ext <;> simp
    rw [hy]
    refine AddSubgroup.add_mem _ (AddSubgroup.mem_iSup_of_mem 0 (AddMonoidHom.mem_range.2
      ⟨⟨(0, y.1), by rw [twoFil, if_pos le_rfl]; exact Submodule.mem_top⟩, ?_⟩))
      (AddSubgroup.mem_iSup_of_mem 1 (AddMonoidHom.mem_range.2
      ⟨⟨(y.2, 0), by rw [twoFil, if_neg (by omega), if_pos rfl]; exact ⟨y.2, rfl⟩⟩, ?_⟩))
    · rw [twoPhi, if_pos rfl]; rfl
    · rw [twoPhi, if_neg (by omega), if_pos rfl]; rfl

/-- The rank-2 model over `W(𝔽_3)`. -/
def twoFL3 : FontaineLaffailleModule 3 (ZMod 3) (Mp 3 × Mp 3) := twoFL 3

/-- The zero module, with `Fil^i = 0` for all `i` and `φ^i = 0`. -/
def zeroFL : FontaineLaffailleModule p (ZMod p) PUnit where
  isFiniteLength := .of_subsingleton
  fil _ := ⊥
  antitone _ _ _ := le_rfl
  fil_zero := Subsingleton.elim _ _
  exists_fil_eq_bot := ⟨0, rfl⟩
  phi _ := 0
  phi_restrict _ _ _ := Subsingleton.elim _ _
  iSup_range := Subsingleton.elim _ _

/-- On `W(𝔽_p)/p` every `φ^i` vanishes on `Fil^{i+1}` (`φ^i|_{Fil^{i+1}} = p φ^{i+1}`). -/
theorem phi_eq_zero_of_mem_fil_succ (F : FontaineLaffailleModule p (ZMod p) (Mp p)) (i : ℤ)
    (x : Mp p) (hx : x ∈ F.fil (i + 1)) :
    F.phi i ⟨x, F.antitone (show i ≤ i + 1 by omega) hx⟩ = 0 := by
  rw [F.phi_restrict i x hx, p_smul_Mp]

/-- On the nonzero `W(𝔽_p)/p`, some `φ^i` is nonzero (`Σ φ^i(Fil^i) = M`). -/
theorem exists_phi_ne_zero (F : FontaineLaffailleModule p (ZMod p) (Mp p)) :
    ∃ i, F.phi i ≠ 0 := by
  by_contra hne
  have h : ∀ i, F.phi i = 0 := fun i => not_not.1 fun hi => hne ⟨i, hi⟩
  have hbot : (⨆ i, (F.phi i).toAddMonoidHom.range) = ⊥ :=
    eq_bot_iff.2 (iSup_le fun i y hy => by
      obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.1 hy
      simp [h i])
  rw [F.iSup_range] at hbot
  have h1 : (1 : Mp p) ∈ (⊥ : AddSubgroup (Mp p)) := hbot ▸ AddSubgroup.mem_top 1
  exact one_ne_zero (AddSubgroup.mem_bot.1 h1)

/-- Weight `0` (`φ⁰ = σ`) is not connected. -/
theorem not_isConnected_jumpFL_zero : ¬ (jumpFL p 0 le_rfl).IsConnected := by
  rintro ⟨n, hn⟩
  have h := hn 1
  rw [Function.iterate_fixed] at h
  · exact one_ne_zero h
  · show jumpPhi p 0 0 _ = 1
    rw [jumpPhi, if_pos rfl]
    rfl

/-- Weight `1` (`φ⁰ = p φ¹ = 0`) is connected. -/
theorem isConnected_jumpFL_one : (jumpFL p 1 zero_le_one).IsConnected := by
  refine ⟨1, fun x => ?_⟩
  show jumpPhi p 1 0 _ = 0
  rw [jumpPhi, if_neg (by decide)]
  rfl

/-- The zero module is a connected Fontaine–Laffaille module. -/
theorem zeroFL_isConnected : (zeroFL p).IsConnected :=
  ⟨0, fun _ => Subsingleton.elim _ _⟩

end FLModule

section Lattice

variable (p : ℕ) [Fact p.Prime]

instance (m : ℤ) : FiniteDimensional K(p, ZMod p) (StandardOneDimIsocrystal p (ZMod p) m) :=
  Module.Finite.self K(p, ZMod p)

instance (m : ℤ) : Module (WittVector p (ZMod p)) (StandardOneDimIsocrystal p (ZMod p) m) :=
  inferInstanceAs (Module (WittVector p (ZMod p)) K(p, ZMod p))

instance (m : ℤ) : IsScalarTower (WittVector p (ZMod p)) K(p, ZMod p)
    (StandardOneDimIsocrystal p (ZMod p) m) :=
  inferInstanceAs (IsScalarTower (WittVector p (ZMod p)) K(p, ZMod p) K(p, ZMod p))

/-- `K₀(m)` (`φ = p^m σ`) with the filtration jumping at `a`, over `K = K₀`. -/
abbrev oneDim (m a : ℤ) : FilteredPhiModuleCat p (ZMod p) K(p, ZMod p) where
  carrier := StandardOneDimIsocrystal p (ZMod p) m
  fil i := if i ≤ a then ⊤ else ⊥
  antitone i j hij := by
    dsimp only
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact absurd (hij.trans h₁) h₂
  exists_fil_eq_top := ⟨a, if_pos le_rfl⟩
  exists_fil_eq_bot := ⟨a + 1, if_neg (by omega)⟩

theorem oneDim_fil_of_le (m a i : ℤ) (h : i ≤ a) : (oneDim p m a).fil i = ⊤ := if_pos h

theorem oneDim_fil_of_lt (m a i : ℤ) (h : a < i) : (oneDim p m a).fil i = ⊥ :=
  if_neg (not_le.2 h)

/-- `1 ∈ K₀(m)`. -/
def oneV (m : ℤ) : StandardOneDimIsocrystal p (ZMod p) m := (1 : K(p, ZMod p))

/-- The lattice `W(𝔽_p) · 1 ⊆ K₀(m)`. -/
def latW (m : ℤ) : Submodule (WittVector p (ZMod p)) (StandardOneDimIsocrystal p (ZMod p) m) :=
  Submodule.span _ {oneV p m}

theorem oneV_mem_latW (m : ℤ) : oneV p m ∈ latW p m := Submodule.subset_span rfl

theorem mem_latW {m : ℤ} {y : StandardOneDimIsocrystal p (ZMod p) m} :
    y ∈ latW p m ↔ ∃ w : WittVector p (ZMod p), algebraMap _ K(p, ZMod p) w = y := by
  rw [latW, Submodule.mem_span_singleton]
  refine exists_congr fun w => ?_
  rw [Algebra.algebraMap_eq_smul_one]
  try exact Iff.rfl

theorem not_exists_algebraMap_eq_inv_p :
    ¬ ∃ w : WittVector p (ZMod p), algebraMap _ K(p, ZMod p) w = (p : K(p, ZMod p))⁻¹ := by
  rintro ⟨w, hw⟩
  have h1 : algebraMap (WittVector p (ZMod p)) K(p, ZMod p) ((p : WittVector p (ZMod p)) * w) =
      algebraMap (WittVector p (ZMod p)) K(p, ZMod p) 1 := by
    rw [map_mul, map_natCast, hw, map_one,
      mul_inv_cancel₀ (WittVector.FractionRing.p_nonzero p (ZMod p))]
  have h2 := congrArg (WittVector.constantCoeff (p := p) (R := ZMod p))
    (IsFractionRing.injective _ K(p, ZMod p) h1)
  rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem frob_zmod (x : K(p, ZMod p)) : φ(p, ZMod p) x = x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p (ZMod p)) x
  have h : ∀ c : WittVector p (ZMod p),
      φ(p, ZMod p) (algebraMap (WittVector p (ZMod p)) K(p, ZMod p) c) =
        algebraMap (WittVector p (ZMod p)) K(p, ZMod p) c := fun c => by
    change FractionRing.frobenius p (ZMod p) _ = _
    rw [FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg _ (WittVector.frobenius_zmodp (p := p) c)
  rw [map_div₀, h, h]

theorem Phi_oneDim (m a : ℤ) (x : oneDim p m a) :
    Φ(p, ZMod p) x = (p : K(p, ZMod p)) ^ m • x :=
  (StandardOneDimIsocrystal.frobenius_apply (p := p) (k := ZMod p) m x).trans
    (by rw [frob_zmod]; rfl)

theorem eq_zero_of_one_tmul_eq_zero {V : Type*} [AddCommGroup V] [Module K(p, ZMod p) V] {x : V}
    (h : (1 : K(p, ZMod p)) ⊗ₜ[K(p, ZMod p)] x = 0) : x = 0 := by
  have h' := congrArg (TensorProduct.lid K(p, ZMod p) V) h
  rwa [TensorProduct.lid_tmul, one_smul, map_zero] at h'

theorem iterate_Phi_oneDim_one (a : ℤ) (n : ℕ) (x : oneDim p 1 a) :
    (fun y : oneDim p 1 a => Φ(p, ZMod p) y)^[n] x = (p : K(p, ZMod p)) ^ n • x := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    show Φ(p, ZMod p) ((p : K(p, ZMod p)) ^ n • x) = _
    rw [Phi_oneDim, zpow_one, smul_smul, pow_succ']

/-- `W(𝔽_p) ⊆ K₀[0]` (the unit object) is strongly divisible. -/
theorem isStronglyDivisibleLattice_unit : IsStronglyDivisibleLattice (oneDim p 0 0) (latW p 0) := by
  refine ⟨fun i x hx hfil => ?_, fun y hy => ?_, ⟨Submodule.fg_span_singleton _, ?_⟩⟩
  · rcases i with _ | n
    · simpa [frob_zmod] using hx
    · rw [oneDim_fil_of_lt p 0 0 ((n + 1 : ℕ) : ℤ) (by omega)] at hfil
      rw [eq_zero_of_one_tmul_eq_zero p ((Submodule.mem_bot _).1 hfil), map_zero, smul_zero]
      exact zero_mem _
  · refine ⟨1, fun i => if i = 0 then y else 0, fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte]
        refine ⟨hy, ?_⟩
        exact Submodule.mem_top
      · simp only [hi, ↓reduceIte]
        exact ⟨zero_mem _, by rw [TensorProduct.tmul_zero]; exact zero_mem _⟩
    · simp [frob_zmod]
  · rw [latW, Submodule.span_span_of_tower]
    refine eq_top_iff.2 fun v _ => Submodule.mem_span_singleton.2 ⟨v, ?_⟩
    exact mul_one (M := K(p, ZMod p)) v

/-- In `K₀[0]` with Hodge weight `1` (`Fil¹ = D`, not weakly admissible), `W(𝔽_p)` is not
strongly divisible: `p^{-1} φ(1) ∉ W(𝔽_p)`. -/
theorem not_isStronglyDivisibleLattice_weightOne :
    ¬ IsStronglyDivisibleLattice (oneDim p 0 1) (latW p 0) := by
  rintro ⟨h1, -, -⟩
  have := h1 1 _ (oneV_mem_latW p 0)
    (by rw [oneDim_fil_of_le p 0 1 ((1 : ℕ) : ℤ) (by omega)]; exact Submodule.mem_top)
  rw [Phi_oneDim, mem_latW] at this
  obtain ⟨w, hw⟩ := this
  refine not_exists_algebraMap_eq_inv_p p ⟨w, hw.trans ?_⟩
  change ((p : K(p, ZMod p)) ^ 1)⁻¹ * ((p : K(p, ZMod p)) ^ (0 : ℤ) * 1) = _
  simp

/-- In `K₀[0]` with Hodge weight `-1` (`Fil⁰ = 0`), `W(𝔽_p)` is not strongly divisible:
`Σ_{i ≥ 0} p^{-i} φ(L ∩ Fil^i) = 0 ≠ L`. -/
theorem not_isStronglyDivisibleLattice_weightNegOne :
    ¬ IsStronglyDivisibleLattice (oneDim p 0 (-1)) (latW p 0) := by
  rintro ⟨-, h2, -⟩
  obtain ⟨n, x, hx, hsum⟩ := h2 _ (oneV_mem_latW p 0)
  have hx0 : ∀ i, x i = 0 := fun i => by
    have := (hx i).2
    rw [oneDim_fil_of_lt p 0 (-1) (i : ℤ) (by omega)] at this
    exact eq_zero_of_one_tmul_eq_zero p ((Submodule.mem_bot _).1 this)
  rw [Finset.sum_congr rfl (fun i _ => by rw [hx0 i, map_zero, smul_zero]),
    Finset.sum_const_zero] at hsum
  have h10 : (1 : K(p, ZMod p)) = 0 := hsum
  exact one_ne_zero h10

/-- `W(𝔽_p) ⊆ K₀(1)` (`φ = p`) is connected: `φ^m(L) = p^m L`. -/
theorem isConnectedLattice_slopeOne : IsConnectedLattice (oneDim p 1 0) (latW p 1) := by
  intro m
  refine ⟨m, fun x hx => ?_⟩
  rw [iterate_Phi_oneDim_one, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (WittVector.FractionRing.p_nonzero p (ZMod p))), one_smul]
  exact hx

/-- `W(𝔽_p) ⊆ K₀[0]` (`φ = σ = id`) is not connected. -/
theorem not_isConnectedLattice_unit : ¬ IsConnectedLattice (oneDim p 0 0) (latW p 0) := by
  intro h
  obtain ⟨n, hn⟩ := h 1
  have := hn _ (oneV_mem_latW p 0)
  have hfix : (fun y : oneDim p 0 0 => Φ(p, ZMod p) y) (oneV p 0) = oneV p 0 := by
    beta_reduce
    rw [Phi_oneDim, zpow_zero, one_smul]
  rw [Function.iterate_fixed hfix, pow_one, mem_latW] at this
  obtain ⟨w, hw⟩ := this
  refine not_exists_algebraMap_eq_inv_p p ⟨w, hw.trans ?_⟩
  change (p : K(p, ZMod p))⁻¹ * 1 = _
  exact mul_one _

end Lattice

end FontaineLaffailleSanity
