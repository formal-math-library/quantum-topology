import Canon.NumberTheory.PAdicHodge.FilteredModule
import Canon.NumberTheory.PAdicHodge.Semilinear
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Determinant

set_option backward.isDefEq.respectTransparency.types false

open Module WittVector IsDedekindDomain CategoryTheory FilteredPhiModuleCat
open scoped Isocrystal TensorProduct

noncomputable section

universe u

namespace FilteredModuleSanity

variable (p : ℕ) [Fact p.Prime]

/-- The filtration with a single jump at `h`: `Fil^i = V` for `i ≤ h`, `0` for `i > h`. -/
def jumpFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h i : ℤ) : Submodule K V :=
  if i ≤ h then ⊤ else ⊥

lemma jumpFil_of_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h i : ℤ}
    (hi : i ≤ h) : jumpFil (K := K) (V := V) h i = ⊤ := if_pos hi

lemma jumpFil_of_lt {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {h i : ℤ}
    (hi : h < i) : jumpFil (K := K) (V := V) h i = ⊥ := if_neg (not_le.2 hi)

lemma jumpFil_antitone {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h : ℤ) :
    Antitone (jumpFil (K := K) (V := V) h) := fun i j hij => by
  unfold jumpFil
  split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact absurd (hij.trans h₁) h₂

lemma hodgeNumber_jumpFil {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (h : ℤ) :
    Submodule.hodgeNumber (jumpFil (K := K) (V := V) h) = finrank K V * h := by
  unfold Submodule.hodgeNumber FilteredPhiNModule.tH
  rw [finsum_eq_single _ h]
  · rw [jumpFil_of_le le_rfl, jumpFil_of_lt (lt_add_one h), top_inf_eq, top_inf_eq, finrank_top,
      finrank_bot]
    push_cast
    ring
  · intro i hi
    rcases lt_trichotomy i h with hlt | rfl | hgt
    · rw [jumpFil_of_le hlt.le, jumpFil_of_le (by omega : i + 1 ≤ h)]; simp
    · exact absurd rfl hi
    · rw [jumpFil_of_lt hgt, jumpFil_of_lt (by omega : h < i + 1)]; simp

lemma hodgeNumber_of_finrank_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : ℤ → Submodule K V) (h : finrank K V = 0) :
    Submodule.hodgeNumber F = 0 := by
  have hz : ∀ W : Submodule K V, finrank K W = 0 := fun W =>
    Nat.le_zero.1 (h ▸ Submodule.finrank_le W)
  simp only [Submodule.hodgeNumber, FilteredPhiNModule.tH, hz, Nat.cast_zero, sub_zero, mul_zero,
    finsum_zero]

lemma hodgeNumber_map_of_injective {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (F : ℤ → Submodule K V) (g : V →ₗ[K] V')
    (hg : Function.Injective g) :
    Submodule.hodgeNumber (fun i => (F i).map g) = Submodule.hodgeNumber F := by
  unfold Submodule.hodgeNumber FilteredPhiNModule.tH
  refine finsum_congr fun i => ?_
  rw [top_inf_eq, top_inf_eq, top_inf_eq, top_inf_eq,
    ← (Submodule.equivMapOfInjective g hg (F i)).finrank_eq,
    ← (Submodule.equivMapOfInjective g hg (F (i + 1))).finrank_eq]

lemma hodgeNumber_comap_of_bijective {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (F : ℤ → Submodule K V') (g : V →ₗ[K] V')
    (hg : Function.Bijective g) :
    Submodule.hodgeNumber (fun i => (F i).comap g) = Submodule.hodgeNumber F := by
  have h : (fun i => (F i).comap g) =
      fun i => (F i).map ((LinearEquiv.ofBijective g hg).symm : V' →ₗ[K] V) := by
    funext i
    rw [← Submodule.comap_equiv_eq_map_symm]
    rfl
  rw [h, hodgeNumber_map_of_injective _ _ (LinearEquiv.ofBijective g hg).symm.injective]

lemma baseChange_injective {K₀ K V W : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup V] [Module K₀ V] [AddCommGroup W] [Module K₀ W] (g : V →ₗ[K₀] W)
    (hg : Function.Injective g) : Function.Injective (g.baseChange K) := by
  rw [LinearMap.baseChange_eq_ltensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hg

lemma baseChange_surjective {K₀ K V W : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup V] [Module K₀ V] [AddCommGroup W] [Module K₀ W] (g : V →ₗ[K₀] W)
    (hg : Function.Surjective g) : Function.Surjective (g.baseChange K) := by
  rw [LinearMap.baseChange_eq_ltensor]
  exact LinearMap.lTensor_surjective _ hg

lemma val_p_zpow (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (n : ℤ) :
    (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
      ((p : K(p, k)) ^ n) = WithZero.exp (-n) := by
  have hp : (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).valuation K(p, k)
      (p : K(p, k)) = WithZero.exp (-1 : ℤ) := by
    rw [show (p : K(p, k)) = algebraMap (WittVector p k) K(p, k) (p : WittVector p k) from
      (map_natCast _ _).symm, HeightOneSpectrum.valuation_of_algebraMap]
    exact (IsDiscreteValuationRing.maximalIdeal (WittVector p k)).intValuation_singleton
      (WittVector.irreducible p).ne_zero
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (WittVector.irreducible p))
  rw [map_zpow₀, hp, ← WithZero.exp_zsmul]
  congr 1
  simp

lemma frob_zmod (x : K(p, ZMod p)) : φ(p, ZMod p) x = x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p (ZMod p)) x
  have h : ∀ c : WittVector p (ZMod p),
      φ(p, ZMod p) (algebraMap (WittVector p (ZMod p)) K(p, ZMod p) c) =
        algebraMap (WittVector p (ZMod p)) K(p, ZMod p) c := fun c => by
    change FractionRing.frobenius p (ZMod p) _ = _
    rw [FractionRing.frobenius, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg _ (WittVector.frobenius_zmodp (p := p) c)
  rw [map_div₀, h, h]

/-- Over `𝔽_p`, `φ` is `K₀`-linear. -/
def frobLin (D : Type*) [AddCommGroup D] [Isocrystal p (ZMod p) D] :
    D →ₗ[K(p, ZMod p)] D where
  toFun := Isocrystal.frobenius p (ZMod p) (V := D)
  map_add' := map_add _
  map_smul' c x := by rw [map_smulₛₗ, frob_zmod]; rfl

lemma newtonNumber_eq_det (D : Type*) [AddCommGroup D] [Isocrystal p (ZMod p) D]
    [FiniteDimensional K(p, ZMod p) D] :
    Isocrystal.newtonNumber p (ZMod p) D =
      -WithZero.log ((IsDiscreteValuationRing.maximalIdeal (WittVector p (ZMod p))).valuation
        K(p, ZMod p) (LinearMap.det (frobLin p D))) := by
  have key : (Matrix.of fun i j ↦ (finBasis K(p, ZMod p) D).repr
      (Isocrystal.frobenius p (ZMod p) (V := D) (finBasis K(p, ZMod p) D j)) i) =
      LinearMap.toMatrix (finBasis K(p, ZMod p) D) (finBasis K(p, ZMod p) D) (frobLin p D) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  simp only [Isocrystal.newtonNumber, key, LinearMap.det_toMatrix]

section OneDim

variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p] (K : Type u) [Field K]
  [Algebra K(p, k) K]

instance (m : ℤ) : FiniteDimensional K(p, k) (StandardOneDimIsocrystal p k m) :=
  Module.Finite.self K(p, k)

/-- `K₀(m)` (`φ = p^m σ`) with the Hodge filtration on `K ⊗ K₀(m)` jumping at `a`. -/
def oneDim (m a : ℤ) : FilteredPhiModuleCat p k K where
  carrier := StandardOneDimIsocrystal p k m
  fil := jumpFil a
  antitone := jumpFil_antitone a
  exists_fil_eq_top := ⟨a, jumpFil_of_le le_rfl⟩
  exists_fil_eq_bot := ⟨a + 1, jumpFil_of_lt (lt_add_one a)⟩

lemma oneDim_fil (m a : ℤ) : (oneDim p k K m a).fil = jumpFil a := rfl

lemma finrank_oneDim (m a : ℤ) : finrank K (K ⊗[K(p, k)] oneDim p k K m a) = 1 := by
  rw [Module.finrank_baseChange]; exact Module.finrank_self _

/-- The identity of `K₀(m)`, from the jump at `a` to the jump at `b ≥ a`. -/
def idHom (m : ℤ) {a b : ℤ} (hab : a ≤ b) :
    FilteredPhiModuleCat.Hom (oneDim p k K m a) (oneDim p k K m b) where
  hom := LinearMap.id
  frob_comm _ := rfl
  map_fil i := by
    rw [oneDim_fil, oneDim_fil]
    by_cases hi : i ≤ a
    · rw [jumpFil_of_le (hi.trans hab)]; exact le_top
    · rw [jumpFil_of_lt (not_le.1 hi), Submodule.map_bot]
      exact bot_le

/-- Agreement with the source's laws: the filtration of a filtered `φ`-module is exhaustive
(`⋃ Fil^i = D_K`) and separated (`⋂ Fil^i = 0`). -/
theorem iSup_fil_eq_top_and_iInf_fil_eq_bot (M : FilteredPhiModuleCat p k K) :
    ⨆ i, M.fil i = ⊤ ∧ ⨅ i, M.fil i = ⊥ := by
  obtain ⟨i, hi⟩ := M.exists_fil_eq_top
  obtain ⟨j, hj⟩ := M.exists_fil_eq_bot
  exact ⟨eq_top_iff.2 (by rw [← hi]; exact le_iSup M.fil i),
    eq_bot_iff.2 (by rw [← hj]; exact iInf_le M.fil j)⟩

/-- The identity of `K₀(m)` is a morphism from the Hodge jump `0` up to the jump `1`. -/
theorem exists_hom_id_up (m : ℤ) :
    ∃ f : oneDim p k K m 0 ⟶ oneDim p k K m 1, ∀ d, f.hom d = d :=
  ⟨idHom p k K m zero_le_one, fun _ => rfl⟩

/-- Non-instance: no morphism from the jump `1` down to the jump `0` is the identity on `K₀(m)`
(it would map `Fil^1 = D_K` into `Fil^1 = 0`). -/
theorem not_exists_hom_id_down (m : ℤ) :
    ¬ ∃ f : oneDim p k K m 1 ⟶ oneDim p k K m 0, ∀ d, f.hom d = d := by
  rintro ⟨f, hf⟩
  have hinj : Function.Injective (f.hom.baseChange K) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ fun x y h => by rwa [hf, hf] at h
  have h := f.map_fil 1
  rw [oneDim_fil, oneDim_fil, jumpFil_of_le le_rfl, jumpFil_of_lt zero_lt_one, Submodule.map_top,
    le_bot_iff] at h
  have h2 := LinearMap.finrank_range_of_inj hinj
  rw [h, finrank_bot, finrank_oneDim] at h2
  exact zero_ne_one h2

/-- Test (Brinon–Conrad Example 6.2.1 in `MF^φ_K`): the identity of `K₀(m)` from the jump `0` to
the jump `1` is a bijective morphism that is not strict. -/
theorem not_isStrict_idHom (m : ℤ) :
    ¬ FilteredPhiModuleCat.IsStrict
      (idHom p k K m zero_le_one : oneDim p k K m 0 ⟶ oneDim p k K m 1) := by
  intro h
  have h1 := h 1
  rw [oneDim_fil, oneDim_fil, jumpFil_of_lt zero_lt_one, jumpFil_of_le le_rfl, Submodule.map_bot,
    inf_top_eq] at h1
  have hinj : Function.Injective ((idHom p k K m zero_le_one).hom.baseChange K) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ fun x y h => h
  have h2 := LinearMap.finrank_range_of_inj hinj
  rw [← h1, finrank_bot, finrank_oneDim] at h2
  exact zero_ne_one h2

/-- The identity of any filtered `φ`-module is strict. -/
theorem isStrict_id (M : FilteredPhiModuleCat p k K) : FilteredPhiModuleCat.IsStrict (𝟙 M) := by
  intro i
  change (M.fil i).map (LinearMap.id.baseChange K) =
    LinearMap.range (LinearMap.id.baseChange K) ⊓ M.fil i
  rw [LinearMap.baseChange_id, Submodule.map_id, LinearMap.range_id, top_inf_eq]

/-- The subobject `D' = D` of `K₀(m)` carries the whole filtration: `t_H(D') = a`. -/
theorem hodgeNumber_sub_top (m a : ℤ)
    (hW : (⊤ : Submodule K(p, k) (oneDim p k K m a)).map
      (Isocrystal.frobenius p k (V := oneDim p k K m a) :
        oneDim p k K m a →ₛₗ[φ(p, k)] oneDim p k K m a) = ⊤) :
    Submodule.hodgeNumber ((oneDim p k K m a).sub ⊤ hW).fil = a := by
  have hfil : ((oneDim p k K m a).sub ⊤ hW).fil = jumpFil a := by
    funext i
    show (jumpFil a i : Submodule K (K ⊗[K(p, k)] StandardOneDimIsocrystal p k m)).comap
      ((⊤ : Submodule K(p, k) (StandardOneDimIsocrystal p k m)).subtype.baseChange K) =
        (jumpFil a i : Submodule K
          (K ⊗[K(p, k)] (⊤ : Submodule K(p, k) (StandardOneDimIsocrystal p k m))))
    by_cases hi : i ≤ a
    · rw [jumpFil_of_le hi, jumpFil_of_le hi, Submodule.comap_top]
    · rw [jumpFil_of_lt (not_le.1 hi), jumpFil_of_lt (not_le.1 hi), Submodule.comap_bot,
        LinearMap.ker_eq_bot, LinearMap.baseChange_eq_ltensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hr : finrank K(p, k) ((oneDim p k K m a).sub ⊤ hW) = 1 := by
    show finrank K(p, k) (⊤ : Submodule K(p, k) (StandardOneDimIsocrystal p k m)) = 1
    rw [finrank_top]; exact Module.finrank_self _
  rw [hfil, hodgeNumber_jumpFil, Module.finrank_baseChange, hr]; simp

/-- The zero subobject has `t_H = 0`. -/
theorem hodgeNumber_sub_bot (M : FilteredPhiModuleCat p k K)
    (hW : (⊥ : Submodule K(p, k) M).map
      (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = ⊥) :
    Submodule.hodgeNumber (M.sub ⊥ hW).fil = 0 :=
  hodgeNumber_of_finrank_zero _ (by
    rw [Module.finrank_baseChange]
    show finrank K(p, k) (⊥ : Submodule K(p, k) M) = 0
    simp)

/-- The quotient by the zero sub-isocrystal keeps the Hodge number: `t_H(D/0) = t_H(D)`. -/
theorem hodgeNumber_quot_bot (M : FilteredPhiModuleCat p k K)
    (hW : (⊥ : Submodule K(p, k) M).map
      (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = ⊥) :
    Submodule.hodgeNumber (M.quot ⊥ hW).fil = Submodule.hodgeNumber M.fil :=
  hodgeNumber_map_of_injective M.fil _
    (baseChange_injective _ (LinearMap.ker_eq_bot.1 (Submodule.ker_mkQ ⊥)))

/-- `K₀(m)` with Hodge jump `a`, divided by `0`, still has `t_H = a`. -/
theorem hodgeNumber_quot_bot_oneDim (m a : ℤ)
    (hW : (⊥ : Submodule K(p, k) (oneDim p k K m a)).map
      (Isocrystal.frobenius p k (V := oneDim p k K m a) :
        oneDim p k K m a →ₛₗ[φ(p, k)] oneDim p k K m a) = ⊥) :
    Submodule.hodgeNumber ((oneDim p k K m a).quot ⊥ hW).fil = a := by
  rw [hodgeNumber_quot_bot, oneDim_fil, hodgeNumber_jumpFil, finrank_oneDim]; simp

/-- The quotient by the whole space is zero. -/
theorem finrank_quot_top (M : FilteredPhiModuleCat p k K)
    (hW : (⊤ : Submodule K(p, k) M).map
      (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = ⊤) :
    finrank K(p, k) (M.quot ⊤ hW) = 0 := by
  have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule K(p, k) M)
  rw [finrank_top] at h
  change finrank K(p, k) (M ⧸ (⊤ : Submodule K(p, k) M)) = 0
  omega

variable {p k K} in
/-- The zero morphism `M₁ → M₂`. -/
def zeroHom (M₁ M₂ : FilteredPhiModuleCat p k K) : M₁ ⟶ M₂ where
  hom := 0
  frob_comm _ := by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  map_fil _ := by rw [LinearMap.baseChange_zero, Submodule.map_zero]; exact bot_le

/-- The kernel of the identity is zero. -/
theorem finrank_kernel_id (M : FilteredPhiModuleCat p k K) :
    finrank K(p, k) (kernel (𝟙 M)) = 0 := by
  change finrank K(p, k) (LinearMap.ker (LinearMap.id : M →ₗ[K(p, k)] M)) = 0
  rw [LinearMap.ker_id, finrank_bot]

/-- The kernel of the zero morphism is `M₁` with its own filtration: `t_H(ker 0) = t_H(M₁)`. -/
theorem hodgeNumber_kernel_zero (M₁ M₂ : FilteredPhiModuleCat p k K) :
    Submodule.hodgeNumber (kernel (zeroHom M₁ M₂)).fil = Submodule.hodgeNumber M₁.fil :=
  hodgeNumber_comap_of_bijective M₁.fil _
    ⟨baseChange_injective _ (Submodule.injective_subtype _),
      baseChange_surjective _ fun x => ⟨⟨x, LinearMap.mem_ker.2 rfl⟩, rfl⟩⟩

/-- The cokernel of the identity is zero. -/
theorem finrank_cokernel_id (M : FilteredPhiModuleCat p k K) :
    finrank K(p, k) (cokernel (𝟙 M)) = 0 := by
  change finrank K(p, k) (M ⧸ LinearMap.range (LinearMap.id : M →ₗ[K(p, k)] M)) = 0
  have h₁ := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (LinearMap.id : M →ₗ[K(p, k)] M))
  have h₂ := LinearMap.finrank_range_of_inj (f := (LinearMap.id : M →ₗ[K(p, k)] M))
    fun _ _ h => h
  omega

/-- The cokernel of the zero morphism is `M₂` with its own filtration: `t_H(coker 0) = t_H(M₂)`. -/
theorem hodgeNumber_cokernel_zero (M₁ M₂ : FilteredPhiModuleCat p k K) :
    Submodule.hodgeNumber (cokernel (zeroHom M₁ M₂)).fil = Submodule.hodgeNumber M₂.fil :=
  hodgeNumber_map_of_injective M₂.fil _ (baseChange_injective _ (by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ]; exact LinearMap.range_zero))

/-- The image of the identity carries the filtration of `M`: `t_H(im 𝟙) = t_H(M)`. -/
theorem hodgeNumber_image_id (M : FilteredPhiModuleCat p k K) :
    Submodule.hodgeNumber (image (𝟙 M)).fil = Submodule.hodgeNumber M.fil :=
  hodgeNumber_comap_of_bijective M.fil _
    ⟨baseChange_injective _ (Submodule.injective_subtype _),
      baseChange_surjective _ fun x => ⟨⟨x, LinearMap.mem_range.2 ⟨x, rfl⟩⟩, rfl⟩⟩

/-- The coimage of the identity carries the filtration of `M`: `t_H(coim 𝟙) = t_H(M)`. -/
theorem hodgeNumber_coimage_id (M : FilteredPhiModuleCat p k K) :
    Submodule.hodgeNumber (coimage (𝟙 M)).fil = Submodule.hodgeNumber M.fil :=
  hodgeNumber_map_of_injective M.fil _
    (baseChange_injective _ fun _ _ h => congrArg Subtype.val h)

/-- Test (Brinon–Conrad Example 6.2.1): the image of `𝟙 : K₀(m)[0] → K₀(m)[1]` carries the
subspace filtration of the target, `t_H = 1`. -/
theorem hodgeNumber_image_idHom (m : ℤ) :
    Submodule.hodgeNumber
      (image (idHom p k K m zero_le_one : oneDim p k K m 0 ⟶ oneDim p k K m 1)).fil = 1 := by
  have hb : Function.Bijective
      ((LinearMap.range (idHom p k K m zero_le_one).hom).subtype.baseChange K) :=
    ⟨baseChange_injective _ (Submodule.injective_subtype _),
      baseChange_surjective _ fun x => ⟨⟨x, LinearMap.mem_range.2 ⟨x, rfl⟩⟩, rfl⟩⟩
  refine (hodgeNumber_comap_of_bijective (oneDim p k K m 1).fil _ hb).trans ?_
  rw [oneDim_fil, hodgeNumber_jumpFil, finrank_oneDim]; simp

/-- Test (Brinon–Conrad Example 6.2.1): the coimage of `𝟙 : K₀(m)[0] → K₀(m)[1]` carries the
quotient filtration of the source, `t_H = 0`. -/
theorem hodgeNumber_coimage_idHom (m : ℤ) :
    Submodule.hodgeNumber
      (coimage (idHom p k K m zero_le_one : oneDim p k K m 0 ⟶ oneDim p k K m 1)).fil = 0 :=
  (hodgeNumber_map_of_injective (oneDim p k K m 0).fil _
    (baseChange_injective _ fun _ _ h => congrArg Subtype.val h)).trans
    (by rw [oneDim_fil, hodgeNumber_jumpFil]; simp)

/-- Test (Brinon–Conrad Example 6.2.1): for the non-strict `𝟙 : K₀(m)[0] → K₀(m)[1]`, the
coimage and image filtrations on `f(D₁)` differ, so `coim f → im f` is not an isomorphism. -/
theorem coimage_fil_ne_image_fil_idHom (m : ℤ) :
    (coimage (idHom p k K m zero_le_one : oneDim p k K m 0 ⟶ oneDim p k K m 1)).fil ≠
      (image (idHom p k K m zero_le_one : oneDim p k K m 0 ⟶ oneDim p k K m 1)).fil :=
  fun h => zero_ne_one (((hodgeNumber_coimage_idHom p k K m).symm.trans
    (congrArg Submodule.hodgeNumber h)).trans (hodgeNumber_image_idHom p k K m))

/-- Characterisation: `f` is strict iff the coimage (quotient) and image (subspace) filtrations on
`f(D₁)` coincide, i.e. `coim f → im f` is an isomorphism. -/
theorem isStrict_iff_coimage_fil_eq_image_fil {M₁ M₂ : FilteredPhiModuleCat p k K}
    (f : M₁ ⟶ M₂) : IsStrict f ↔ (coimage f).fil = (image f).fil := by
  have hf : f.hom.baseChange K = (LinearMap.range f.hom).subtype.baseChange K ∘ₗ
      f.hom.rangeRestrict.baseChange K := by
    rw [← LinearMap.baseChange_comp]; rfl
  have hs : Function.Injective ((LinearMap.range f.hom).subtype.baseChange K) :=
    baseChange_injective _ (Submodule.injective_subtype _)
  have hr : LinearMap.range (f.hom.baseChange K) =
      LinearMap.range ((LinearMap.range f.hom).subtype.baseChange K) := by
    rw [hf, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (baseChange_surjective _ f.hom.surjective_rangeRestrict))]
  have key : ∀ i, (M₁.fil i).map (f.hom.baseChange K) =
      ((M₁.fil i).map (f.hom.rangeRestrict.baseChange K)).map
        ((LinearMap.range f.hom).subtype.baseChange K) := fun i => by
    rw [← Submodule.map_comp, hf]
  have key' : ∀ i, LinearMap.range (f.hom.baseChange K) ⊓ M₂.fil i =
      ((M₂.fil i).comap ((LinearMap.range f.hom).subtype.baseChange K)).map
        ((LinearMap.range f.hom).subtype.baseChange K) := fun i => by
    rw [Submodule.map_comap_eq, hr]
  exact ⟨fun h => funext fun i => Submodule.map_injective_of_injective hs
      ((key i).symm.trans ((h i).trans (key' i))),
    fun h i => (key i).trans ((congrArg (Submodule.map _) (congrFun h i)).trans (key' i).symm)⟩

/-- `0 → W → D → D/W → 0` is short exact for every sub-isocrystal `W` (`φ(W) = W`). -/
theorem isShortExact_sub_quot (M : FilteredPhiModuleCat p k K) (W : Submodule K(p, k) M)
    (hW : W.map (Isocrystal.frobenius p k (V := M) : M →ₛₗ[φ(p, k)] M) = W) :
    IsShortExact (sub.ι M W hW) (quot.π M W hW) :=
  ⟨Submodule.injective_subtype W, LinearMap.exact_subtype_mkQ W, Submodule.mkQ_surjective W,
    fun _ => Submodule.map_comap_eq _ _, fun i => by
      change (M.fil i).map (W.mkQ.baseChange K) =
        LinearMap.range (W.mkQ.baseChange K) ⊓ (M.fil i).map (W.mkQ.baseChange K)
      rw [LinearMap.range_eq_top.2 (baseChange_surjective _ W.mkQ_surjective), top_inf_eq]⟩

/-- Non-instance: `0 → ker → K₀(m)[0] → K₀(m)[1] → 0` (the identity) is exact on `K₀`-spaces but
not short exact in `MF^φ_K`, since the identity is not strict. -/
theorem not_isShortExact_kernel_idHom (m : ℤ) :
    ¬ IsShortExact (kernel.ι (idHom p k K m zero_le_one : oneDim p k K m 0 ⟶ oneDim p k K m 1))
      (idHom p k K m zero_le_one : oneDim p k K m 0 ⟶ oneDim p k K m 1) :=
  fun h => not_isStrict_idHom p k K m h.2.2.2.2

/-- Non-instance: `K₀(m) → K₀(m) → K₀(m)` (two identities) is not short exact: `im 𝟙 ≠ ker 𝟙`. -/
theorem not_isShortExact_id_id (m a : ℤ) :
    ¬ IsShortExact (𝟙 (oneDim p k K m a)) (𝟙 (oneDim p k K m a)) := fun h =>
  one_ne_zero (α := K(p, k)) ((h.2.1 (1 : K(p, k))).2 ⟨(1 : K(p, k)), rfl⟩)

/-- The Frobenius of `D₁ ⊗ D₂` is `φ ⊗ φ` on pure tensors. -/
theorem tensor_frobenius_tmul (M₁ M₂ : FilteredPhiModuleCat p k K) (x : M₁) (y : M₂) :
    Isocrystal.frobenius p k (V := M₁.tensor M₂) (x ⊗ₜ[K(p, k)] y) =
      Isocrystal.frobenius p k x ⊗ₜ[K(p, k)] Isocrystal.frobenius p k y := rfl

/-- `K₀(m)` with Hodge jump `a` tensored with `K₀(m')` with jump `b` has its jump at
`a + b` (`Fil^i = Σ_{c+d=i} Fil^c ⊗ Fil^d`). -/
theorem tensor_oneDim_fil (m m' a b : ℤ) :
    ((oneDim p k K m a).tensor (oneDim p k K m' b)).fil = jumpFil (a + b) := by
  funext i
  change Submodule.comap _
    (FilteredPhiNModule.tensorFil (oneDim p k K m a).fil (oneDim p k K m' b).fil i) = _
  by_cases hi : i ≤ a + b
  · have h : FilteredPhiNModule.tensorFil (oneDim p k K m a).fil (oneDim p k K m' b).fil i = ⊤ :=
      eq_top_iff.2 (le_iSup_of_le a (by
        simp only [oneDim_fil]
        rw [jumpFil_of_le le_rfl, jumpFil_of_le (by omega : i - a ≤ b),
          TensorProduct.map₂_mk_top_top_eq_top]))
    rw [h, Submodule.comap_top]
    exact (jumpFil_of_le hi).symm
  · have h : FilteredPhiNModule.tensorFil (oneDim p k K m a).fil (oneDim p k K m' b).fil i = ⊥ :=
      eq_bot_iff.2 (iSup_le fun c => by
        simp only [oneDim_fil]
        rcases le_or_gt c a with hc | hc
        · rw [jumpFil_of_lt (by omega : b < i - c), Submodule.map₂_bot_right]
        · rw [jumpFil_of_lt hc, Submodule.map₂_bot_left])
    rw [h, Submodule.comap_bot, LinearEquiv.ker]
    exact (jumpFil_of_lt (not_le.1 hi)).symm

/-- `t_H(K₀(m)[a] ⊗ K₀(m')[b]) = a + b`. -/
theorem hodgeNumber_tensor_oneDim (m m' a b : ℤ) :
    Submodule.hodgeNumber ((oneDim p k K m a).tensor (oneDim p k K m' b)).fil = a + b := by
  have h₁ : finrank K(p, k) (StandardOneDimIsocrystal p k m) = 1 := Module.finrank_self _
  have h₂ : finrank K(p, k) (StandardOneDimIsocrystal p k m') = 1 := Module.finrank_self _
  rw [tensor_oneDim_fil, hodgeNumber_jumpFil, Module.finrank_baseChange]
  change ((finrank K(p, k)
    (StandardOneDimIsocrystal p k m ⊗[K(p, k)] StandardOneDimIsocrystal p k m') : ℕ) : ℤ) *
      (a + b) = a + b
  rw [Module.finrank_tensorProduct, h₁, h₂]; simp

/-- The unit object is `K₀(0)` with Hodge jump `0`. -/
theorem unit_eq_oneDim : FilteredPhiModuleCat.unit p k K = oneDim p k K 0 0 := rfl

/-- The unit object has `Fil^0 = D_K` and `Fil^1 = 0`. -/
theorem unit_fil : (FilteredPhiModuleCat.unit p k K).fil 0 = ⊤ ∧
    (FilteredPhiModuleCat.unit p k K).fil 1 = ⊥ :=
  by rw [unit_eq_oneDim, oneDim_fil]; exact ⟨jumpFil_of_le le_rfl, jumpFil_of_lt zero_lt_one⟩

/-- Tensoring with the unit object keeps the Hodge jump: `K₀(m)[a] ⊗ K₀[0]` has jump `a`. -/
theorem tensor_unit_fil (m a : ℤ) :
    ((oneDim p k K m a).tensor (FilteredPhiModuleCat.unit p k K)).fil = jumpFil a := by
  rw [unit_eq_oneDim, tensor_oneDim_fil, add_zero]

/-- The dual Frobenius is `ℓ ↦ σ ∘ ℓ ∘ φ⁻¹`: `φ_{D^∨}(ℓ)(φ d) = σ(ℓ(d))`. -/
theorem dual_frobenius_apply (D : Type*) [AddCommGroup D] [Isocrystal p k D]
    (ℓ : Dual K(p, k) D) (d : D) :
    Isocrystal.frobenius p k ℓ (Isocrystal.frobenius p k d) = φ(p, k) (ℓ d) := by
  show FractionRing.frobenius p k (ℓ ((Isocrystal.frobenius p k).symm
    (Isocrystal.frobenius p k d))) = FractionRing.frobenius p k (ℓ d)
  rw [LinearEquiv.symm_apply_apply]

lemma dualFil_jumpFil_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    FilteredPhiNModule.dualFil (jumpFil (K := K) (V := V) 0) 0 = ⊤ := eq_top_iff.2 fun η _ => by
  simp only [FilteredPhiNModule.dualFil, FilteredPhiNModule.homFil, Submodule.mem_iInf,
    Submodule.mem_comap, LinearMap.applyₗ_apply_apply]
  intro j x hx
  by_cases hj : j ≤ 0
  · rw [FilteredPhiNModule.unitFil, if_pos (by omega)]; exact Submodule.mem_top
  · rw [jumpFil_of_lt (not_le.1 hj), Submodule.mem_bot] at hx
    rw [hx, map_zero]; exact zero_mem _

lemma dualFil_jumpFil_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    FilteredPhiNModule.dualFil (jumpFil (K := K) (V := V) 0) 1 = ⊥ := eq_bot_iff.2 fun η hη => by
  simp only [FilteredPhiNModule.dualFil, FilteredPhiNModule.homFil, Submodule.mem_iInf,
    Submodule.mem_comap, LinearMap.applyₗ_apply_apply] at hη
  refine (Submodule.mem_bot K).2 (LinearMap.ext fun x => ?_)
  have := hη 0 x (by rw [jumpFil_of_le le_rfl]; exact Submodule.mem_top)
  rwa [FilteredPhiNModule.unitFil, if_neg (by omega), Submodule.mem_bot] at this

lemma dual_fil (M : FilteredPhiModuleCat p k K) (i : ℤ) :
    M.dual.fil i = (FilteredPhiNModule.dualFil M.fil i).comap
      ((TensorProduct.isBaseChange K(p, k) M K).toDualBaseChange :
        K ⊗[K(p, k)] Dual K(p, k) M →ₗ[K] Dual K (K ⊗[K(p, k)] M)) := rfl

/-- Example: `F[0]^∨ = F[0]` (the shift `1 - i`): the dual of `K₀(m)` with Hodge jump `0` has
`Fil^0 = D_K^∨` and `Fil^1 = 0`. -/
theorem dual_oneDim_fil (m : ℤ) :
    (oneDim p k K m 0).dual.fil 0 = ⊤ ∧ (oneDim p k K m 0).dual.fil 1 = ⊥ := by
  rw [dual_fil, dual_fil, oneDim_fil, dualFil_jumpFil_zero, dualFil_jumpFil_one,
    Submodule.comap_top, Submodule.comap_bot, LinearEquiv.ker]
  exact ⟨rfl, rfl⟩

end OneDim

section WeaklyAdmissible

variable (K : Type) [Field K] [Algebra K(p, ZMod p) K]

lemma newtonNumber_oneDim (m a : ℤ) :
    Isocrystal.newtonNumber p (ZMod p) (oneDim p (ZMod p) K m a) = m := by
  have hf : frobLin p (oneDim p (ZMod p) K m a) = (p : K(p, ZMod p)) ^ m • LinearMap.id :=
    LinearMap.ext fun x => by
      change (p : K(p, ZMod p)) ^ m • φ(p, ZMod p) x = (p : K(p, ZMod p)) ^ m • x
      rw [frob_zmod]; rfl
  have hr : finrank K(p, ZMod p) (oneDim p (ZMod p) K m a) = 1 := Module.finrank_self _
  rw [newtonNumber_eq_det, hf, LinearMap.det_smul, LinearMap.det_id, mul_one, hr, pow_one,
    val_p_zpow, WithZero.log_exp, neg_neg]

lemma newtonNumber_sub_top (m a : ℤ)
    (hW : (⊤ : Submodule K(p, ZMod p) (oneDim p (ZMod p) K m a)).map
      (Isocrystal.frobenius p (ZMod p) (V := oneDim p (ZMod p) K m a) :
        oneDim p (ZMod p) K m a →ₛₗ[φ(p, ZMod p)] oneDim p (ZMod p) K m a) = ⊤) :
    Isocrystal.newtonNumber p (ZMod p) ((oneDim p (ZMod p) K m a).sub ⊤ hW) = m := by
  have hf : frobLin p ((oneDim p (ZMod p) K m a).sub ⊤ hW) =
      (p : K(p, ZMod p)) ^ m • LinearMap.id := LinearMap.ext fun x => Subtype.ext (show
    (p : K(p, ZMod p)) ^ m * φ(p, ZMod p) (Subtype.val x) =
      (p : K(p, ZMod p)) ^ m * (Subtype.val x : K(p, ZMod p))
    by rw [frob_zmod])
  have hr : finrank K(p, ZMod p) ((oneDim p (ZMod p) K m a).sub ⊤ hW) = 1 := by
    show finrank K(p, ZMod p)
      (⊤ : Submodule K(p, ZMod p) (StandardOneDimIsocrystal p (ZMod p) m)) = 1
    rw [finrank_top]; exact Module.finrank_self _
  rw [newtonNumber_eq_det, hf, LinearMap.det_smul, LinearMap.det_id, mul_one, hr, pow_one,
    val_p_zpow, WithZero.log_exp, neg_neg]

lemma newtonNumber_sub_bot (M : FilteredPhiModuleCat p (ZMod p) K)
    (hW : (⊥ : Submodule K(p, ZMod p) M).map
      (Isocrystal.frobenius p (ZMod p) (V := M) : M →ₛₗ[φ(p, ZMod p)] M) = ⊥) :
    Isocrystal.newtonNumber p (ZMod p) (M.sub ⊥ hW) = 0 := by
  have hr : finrank K(p, ZMod p) (M.sub ⊥ hW) = 0 := by
    show finrank K(p, ZMod p) (⊥ : Submodule K(p, ZMod p) M) = 0
    simp
  rw [newtonNumber_eq_det, LinearMap.det_eq_one_of_finrank_eq_zero hr, map_one, WithZero.log_one,
    neg_zero]

/-- Test (rank one, Brinon–Conrad §8.2): `K₀(m)` with Hodge jump `a` is weakly admissible iff
`a = m` (`t_H = a`, `t_N = m`; the only subobjects are `0` and `D`). -/
theorem isWeaklyAdmissible_oneDim_iff (m a : ℤ) :
    (oneDim p (ZMod p) K m a).IsWeaklyAdmissible ↔ a = m := by
  have htot : Submodule.hodgeNumber (oneDim p (ZMod p) K m a).fil = a := by
    rw [oneDim_fil, hodgeNumber_jumpFil, finrank_oneDim]; simp
  constructor
  · rintro ⟨h, -⟩
    rw [htot, newtonNumber_oneDim] at h
    exact h
  · rintro rfl
    refine ⟨by rw [htot, newtonNumber_oneDim], fun W hW => ?_⟩
    have hd : finrank K(p, ZMod p) W ≤ 1 :=
      (Submodule.finrank_le W).trans_eq (Module.finrank_self K(p, ZMod p))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h0 | h1
    · obtain rfl : W = ⊥ := Submodule.finrank_eq_zero.1 h0
      rw [hodgeNumber_sub_bot, newtonNumber_sub_bot]
    · obtain rfl : W = ⊤ :=
        Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_self K(p, ZMod p)).symm)
      rw [hodgeNumber_sub_top, newtonNumber_sub_top]

/-- The unit object `K₀[0]` is weakly admissible (`t_H = t_N = 0`). -/
theorem isWeaklyAdmissible_unit : (FilteredPhiModuleCat.unit p (ZMod p) K).IsWeaklyAdmissible :=
  (isWeaklyAdmissible_oneDim_iff p K 0 0).2 rfl

/-- The product isocrystal `D₁ × D₂` (`φ = φ₁ × φ₂`). -/
instance prodIsocrystal (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (D₁ D₂ : Type*)
    [AddCommGroup D₁] [Isocrystal p k D₁] [AddCommGroup D₂] [Isocrystal p k D₂] :
    Isocrystal p k (D₁ × D₂) where
  toModule := inferInstance
  frob :=
    { toFun := fun x => (Isocrystal.frobenius p k x.1, Isocrystal.frobenius p k x.2)
      invFun := fun x =>
        ((Isocrystal.frobenius p k).symm x.1, (Isocrystal.frobenius p k).symm x.2)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ => Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)
      left_inv := fun _ => Prod.ext (LinearEquiv.symm_apply_apply _ _)
        (LinearEquiv.symm_apply_apply _ _)
      right_inv := fun _ => Prod.ext (LinearEquiv.apply_symm_apply _ _)
        (LinearEquiv.apply_symm_apply _ _) }

/-- `K₀(0) × K₀(1)` over `𝔽_p` (`φ = diag(1, p)`). -/
abbrev rankTwoIso : Type :=
  StandardOneDimIsocrystal p (ZMod p) 0 × StandardOneDimIsocrystal p (ZMod p) 1

/-- `e₀ = (1, 0)`, spanning the slope-`0` line. -/
def e₀ : rankTwoIso p := ((1 : K(p, ZMod p)), (0 : K(p, ZMod p)))

lemma e₀_ne_zero : e₀ p ≠ 0 := fun h => one_ne_zero (α := K(p, ZMod p)) (congrArg Prod.fst h)

lemma frobenius_e₀ : Isocrystal.frobenius p (ZMod p) (e₀ p) = e₀ p := by
  refine Prod.ext ?_ (map_zero _)
  change (p : K(p, ZMod p)) ^ (0 : ℤ) • φ(p, ZMod p) 1 = 1
  rw [zpow_zero, one_smul, map_one]

/-- The `φ`-stable line `W = K₀ · e₀`. -/
def lineW : Submodule K(p, ZMod p) (rankTwoIso p) := K(p, ZMod p) ∙ e₀ p

lemma map_lineW : (lineW p).map (Isocrystal.frobenius p (ZMod p) (V := rankTwoIso p) :
    rankTwoIso p →ₛₗ[φ(p, ZMod p)] rankTwoIso p) = lineW p := by
  rw [lineW, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, frobenius_e₀]

lemma frobenius_mem_lineW (y : rankTwoIso p) (hy : y ∈ lineW p) :
    Isocrystal.frobenius p (ZMod p) y = y := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [map_smulₛₗ, frobenius_e₀, frob_zmod]

/-- `D = K₀(0) × K₀(1)` over `𝔽_p` with `Fil^i = D_K` (`i ≤ 0`), `Fil^1 = K · e₀ = W_K`,
`Fil^i = 0` (`i ≥ 2`); `t_H(D) = t_N(D) = 1`. -/
def rankTwo : FilteredPhiModuleCat p (ZMod p) K where
  carrier := rankTwoIso p
  fil i := if i ≤ 0 then ⊤ else if i = 1 then LinearMap.range ((lineW p).subtype.baseChange K)
    else ⊥
  antitone i j h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
  exists_fil_eq_top := ⟨0, if_pos le_rfl⟩
  exists_fil_eq_bot := ⟨2, by rw [if_neg (by omega), if_neg (by omega)]⟩

lemma hodgeNumber_sub_lineW :
    Submodule.hodgeNumber ((rankTwo p K).sub (lineW p) (map_lineW p)).fil = 1 := by
  have hfil : ((rankTwo p K).sub (lineW p) (map_lineW p)).fil = jumpFil 1 := by
    funext i
    change ((rankTwo p K).fil i).comap ((lineW p).subtype.baseChange K) = _
    by_cases h0 : i ≤ 0
    · change Submodule.comap _ (if i ≤ 0 then _ else _) = _
      rw [if_pos h0, Submodule.comap_top]
      exact (jumpFil_of_le (by omega)).symm
    by_cases h1 : i = 1
    · change Submodule.comap _ (if i ≤ 0 then _ else if i = 1 then _ else _) = _
      rw [if_neg h0, if_pos h1]
      exact (LinearMap.range_le_iff_comap.1 le_rfl).trans (jumpFil_of_le (by omega)).symm
    · change Submodule.comap _ (if i ≤ 0 then _ else if i = 1 then _ else _) = _
      rw [if_neg h0, if_neg h1, Submodule.comap_bot]
      exact (LinearMap.ker_eq_bot.2 (baseChange_injective _ (Submodule.injective_subtype _))).trans
        (jumpFil_of_lt (by omega)).symm
  have hr : finrank K(p, ZMod p) (lineW p) = 1 := finrank_span_singleton (e₀_ne_zero p)
  rw [hfil, hodgeNumber_jumpFil, Module.finrank_baseChange]
  change ((finrank K(p, ZMod p) (lineW p) : ℕ) : ℤ) * 1 = 1
  rw [hr]; simp

lemma newtonNumber_sub_lineW :
    Isocrystal.newtonNumber p (ZMod p) ((rankTwo p K).sub (lineW p) (map_lineW p)) = 0 := by
  have hf : frobLin p ((rankTwo p K).sub (lineW p) (map_lineW p)) = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (frobenius_mem_lineW p x.1 x.2)
  rw [newtonNumber_eq_det, hf, LinearMap.det_id, map_one, WithZero.log_one, neg_zero]

/-- Non-instance (rank two, kills the reversed subobject inequality): `K₀(0) × K₀(1)` over `𝔽_p`
with `Fil^1 = K · e₀` is not weakly admissible, since the `φ`-stable line `W = K₀ · e₀` has
`t_H(W) = 1 > 0 = t_N(W)`. -/
theorem not_isWeaklyAdmissible_rankTwo : ¬ (rankTwo p K).IsWeaklyAdmissible := by
  rintro ⟨-, h⟩
  have h₁ := h (lineW p) (map_lineW p)
  rw [hodgeNumber_sub_lineW, newtonNumber_sub_lineW] at h₁
  exact absurd h₁ (by norm_num)

end WeaklyAdmissible

section ZeroDim

variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p] (K : Type u) [Field K]
  [Algebra K(p, k) K]

lemma newtonNumber_of_finrank_zero (D : Type*) [AddCommGroup D] [Isocrystal p k D]
    [FiniteDimensional K(p, k) D] (h : finrank K(p, k) D = 0) :
    Isocrystal.newtonNumber p k D = 0 := by
  have : IsEmpty (Fin (finrank K(p, k) D)) := by rw [h]; infer_instance
  rw [Isocrystal.newtonNumber, Matrix.det_isEmpty, map_one, WithZero.log_one, neg_zero]

/-- Degenerate case: a zero-dimensional filtered `φ`-module (`dim_{K₀} D = 0`) is weakly
admissible (`t_H = t_N = 0`, and its only subobject is `0`). -/
theorem isWeaklyAdmissible_of_finrank_eq_zero (M : FilteredPhiModuleCat p k K)
    (h : finrank K(p, k) M = 0) : M.IsWeaklyAdmissible := by
  refine ⟨?_, fun W hW => ?_⟩
  · rw [hodgeNumber_of_finrank_zero _ (by rw [Module.finrank_baseChange]; exact h),
      newtonNumber_of_finrank_zero p k _ h]
  · have hW0 : finrank K(p, k) (M.sub W hW) = 0 := by
      show finrank K(p, k) W = 0
      exact Nat.le_zero.1 (h ▸ Submodule.finrank_le W)
    rw [hodgeNumber_of_finrank_zero _ (by rw [Module.finrank_baseChange]; exact hW0),
      newtonNumber_of_finrank_zero p k _ hW0]

end ZeroDim

/-- `ℚ` with the filtration jumping at `a`; `a = 0` is the unit object `ℚ[0]`. -/
def qJump (a : ℤ) : FilteredVectCat ℚ where
  carrier := ℚ
  fil := jumpFil a
  antitone := jumpFil_antitone a
  exhaustive := eq_top_iff.2 ((jumpFil_of_le le_rfl).symm.le.trans (le_iSup (jumpFil a) a))
  separated := eq_bot_iff.2 ((iInf_le (jumpFil a) (a + 1)).trans (jumpFil_of_lt (lt_add_one a)).le)

/-- The unit object `F[0]` (`Fil^0 = F`, `Fil^1 = 0`) is an object of `Fil_F`. -/
theorem exists_unit_object :
    ∃ D : FilteredVectCat ℚ, Module.finrank ℚ D = 1 ∧ D.fil 0 = ⊤ ∧ D.fil 1 = ⊥ :=
  ⟨qJump 0, Module.finrank_self ℚ, jumpFil_of_le (K := ℚ) (V := ℚ) (h := 0) le_rfl,
    jumpFil_of_lt (K := ℚ) (V := ℚ) (h := 0) zero_lt_one⟩

/-- The identity `ℚ[0] → ℚ` with jump `1`, a morphism of `Fil_ℚ`. -/
def idQ : FilteredVectCat.Hom (qJump 0) (qJump 1) where
  hom := LinearMap.id
  map_fil i := by
    by_cases hi : i ≤ 0
    · exact le_top.trans (jumpFil_of_le (K := ℚ) (V := ℚ) (h := 1) (hi.trans zero_le_one)).ge
    · rw [show (qJump 0).fil i = ⊥ from jumpFil_of_lt (K := ℚ) (V := ℚ) (h := 0) (not_le.1 hi),
        Submodule.map_bot]
      exact bot_le

/-- Test (Brinon–Conrad Example 6.2.1): the bijective identity `ℚ[0] → ℚ(jump 1)` is not
strict. -/
theorem not_isStrict_idQ : ¬ FilteredVectCat.IsStrict (idQ : qJump 0 ⟶ qJump 1) := fun h => by
  have h1 := h 1
  rw [show (qJump 0).fil 1 = ⊥ from jumpFil_of_lt (K := ℚ) (V := ℚ) (h := 0) zero_lt_one,
    show (qJump 1).fil 1 = ⊤ from jumpFil_of_le (K := ℚ) (V := ℚ) (h := 1) le_rfl,
    Submodule.map_bot, inf_top_eq] at h1
  have h2 : LinearMap.range idQ.hom = ⊤ := LinearMap.range_id
  have h3 : (⊥ : Submodule ℚ ℚ) = ⊤ := h1.trans h2
  exact bot_ne_top h3

/-- The identity of `ℚ[0]` is strict in `Fil_ℚ`. -/
theorem isStrict_id_qJump : FilteredVectCat.IsStrict (𝟙 (qJump 0)) := fun i => by
  change Submodule.map (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ((qJump 0).fil i) =
    LinearMap.range (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ⊓ (qJump 0).fil i
  rw [Submodule.map_id, LinearMap.range_id, top_inf_eq]

section Inhabitants

/-- `D_cris(ℚ_2(1))` over `K = K₀ = K(2, 𝔽_2)`: the isocrystal `K₀(-1)` (`φ = 2⁻¹ σ`) with Hodge
filtration jumping at `-1` (`Fil^{-1} = D_K`, `Fil^0 = 0`). -/
def cyclotomicTwo : FilteredPhiModuleCat 2 (ZMod 2) K(2, ZMod 2) :=
  oneDim 2 (ZMod 2) K(2, ZMod 2) (-1) (-1)

/-- `D_cris(ℚ_2(1))` is weakly admissible (`t_H = t_N = -1`). -/
theorem cyclotomicTwo_isWeaklyAdmissible : cyclotomicTwo.IsWeaklyAdmissible :=
  (isWeaklyAdmissible_oneDim_iff 2 K(2, ZMod 2) (-1) (-1)).2 rfl

/-- The identity of `K₀(0) = D_cris(ℚ_2)` (Hodge jump `0`) into `K₀(0)` with Hodge jump `1`, over
`K = K₀ = K(2, 𝔽_2)`: a bijective morphism of `MF^φ_K` (Brinon–Conrad Example 6.2.1). -/
def unitToShift : FilteredPhiModuleCat.Hom (oneDim 2 (ZMod 2) K(2, ZMod 2) 0 0)
    (oneDim 2 (ZMod 2) K(2, ZMod 2) 0 1) :=
  idHom 2 (ZMod 2) K(2, ZMod 2) 0 zero_le_one

/-- `unitToShift` is not strict, hence not an isomorphism. -/
theorem not_isStrict_unitToShift :
    ¬ FilteredPhiModuleCat.IsStrict (unitToShift : oneDim 2 (ZMod 2) K(2, ZMod 2) 0 0 ⟶ _) :=
  not_isStrict_idHom 2 (ZMod 2) K(2, ZMod 2) 0

/-- The zero filtered `φ`-module over `K₀ = K(2, 𝔽_2)`: the kernel of the identity of `K₀(0)`. -/
def zeroPhiModule : FilteredPhiModuleCat 2 (ZMod 2) K(2, ZMod 2) :=
  FilteredPhiModuleCat.kernel (𝟙 (oneDim 2 (ZMod 2) K(2, ZMod 2) 0 0))

lemma finrank_zeroPhiModule :
    finrank K(2, ZMod 2) (K(2, ZMod 2) ⊗[K(2, ZMod 2)] zeroPhiModule) = 0 := by
  rw [Module.finrank_baseChange]
  show finrank K(2, ZMod 2) (LinearMap.ker (LinearMap.id :
    StandardOneDimIsocrystal 2 (ZMod 2) 0 →ₗ[K(2, ZMod 2)] _)) = 0
  rw [LinearMap.ker_id, finrank_bot]

/-- Degenerate case at concrete parameters: the zero filtered `φ`-module over `K(2, 𝔽_2)` is weakly
admissible. -/
theorem zeroPhiModule_isWeaklyAdmissible : zeroPhiModule.IsWeaklyAdmissible :=
  isWeaklyAdmissible_of_finrank_eq_zero 2 (ZMod 2) K(2, ZMod 2) _ (by
    show finrank K(2, ZMod 2) (LinearMap.ker (LinearMap.id :
      StandardOneDimIsocrystal 2 (ZMod 2) 0 →ₗ[K(2, ZMod 2)] _)) = 0
    rw [LinearMap.ker_id, finrank_bot])

end Inhabitants

end FilteredModuleSanity
