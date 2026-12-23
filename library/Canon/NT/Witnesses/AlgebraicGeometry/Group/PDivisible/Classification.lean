import Canon.AlgebraicGeometry.Group.PDivisible.Classification
import Canon.AlgebraicGeometry.Group.PDivisible.Classification.Sanity
import Mathlib.RingTheory.WittVector.Teichmuller

open scoped Isocrystal TensorProduct

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.PDivisible.Classification

open WittVector WittVector.ClassificationSanity

section Honda

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p
local notation "σ" => (WittVector.frobenius : WittVector p k →+* WittVector p k)

/-- The rank-one Dieudonné module `W(k)` with `φ_M = pσ` on `M[1/p] = K(p, k)`, of slope `1`. -/
def dieudonneModuleMu : DieudonneModule p k (𝕎 k) :=
  let e := TensorProduct.AlgebraTensorModule.rid (𝕎 k) K(p, k) K(p, k)
  let φ : K(p, k) ≃ᶠˡ[p, k] K(p, k) :=
    (FractionRing.frobenius p k).toSemilinearEquiv.trans
      (LinearEquiv.smulOfNeZero K(p, k) K(p, k) (p : K(p, k))
        (WittVector.FractionRing.p_nonzero p k))
  ⟨inferInstance, inferInstance, (e.trans φ).trans e.symm⟩

/-- `φ_M(1 ⊗ 1) = p (1 ⊗ 1)` on `dieudonneModuleMu`. -/
theorem dieudonneModuleMu_frobenius_one :
    (dieudonneModuleMu p k).frobenius.toEquiv (1 ⊗ₜ 1) =
      (p : K(p, k)) • ((1 : K(p, k)) ⊗ₜ[𝕎 k] (1 : 𝕎 k)) := by
  let e := TensorProduct.AlgebraTensorModule.rid (𝕎 k) K(p, k) K(p, k)
  apply e.injective
  change e (e.symm ((p : K(p, k)) * FractionRing.frobenius p k (e (1 ⊗ₜ 1)))) = _
  rw [e.apply_symm_apply]
  simp [e]

/-- The Honda system of `μ_{p^∞}`: `M = W(k)`, `F = pσ`, `L = M`. -/
def hondaSystemMu : HondaSystem p k (𝕎 k) where
  free := inferInstance
  finite := inferInstance
  hodge := ⊤
  frobenius := pFrob p k
  exists_frobenius_eq_p_smul m := ⟨(frobeniusEquiv p k).symm m, by
    show (p : 𝕎 k) * σ ((frobeniusEquiv p k).symm m) = (p : 𝕎 k) * m
    have hs : σ ((frobeniusEquiv p k).symm m) = m := (frobeniusEquiv p k).apply_symm_apply m
    rw [hs]⟩
  exists_frobenius_eq_sub m := ⟨m, Submodule.mem_top, 0, by rw [map_zero, sub_self]⟩
  mem_p_smul_of_mem_range l _ := fun ⟨x, hx⟩ => ⟨σ x, Submodule.mem_top, hx.symm⟩

/-- The inclusion of the first factor `W(k) → W(k)²`, `x ↦ (x, 0)`, is a morphism of Honda systems
from `μ_{p^∞}` (`F = pσ`, `L = M`) to the split extension `μ_{p^∞} × ℚ_p/ℤ_p`
(`F = (pσ, σ)`, `L = W(k) (1, 0)`). -/
def hondaSystemHomMuProd : (hondaSystemMu p k).Hom (hondaSystemProd p k 0) where
  toLinearMap := LinearMap.inl (𝕎 k) (𝕎 k) (𝕎 k)
  map_frobenius m := Prod.ext rfl (map_zero σ).symm
  map_mem_hodge l _ := Submodule.mem_span_singleton.2 ⟨l, by
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_zero]; rfl⟩

omit [CharP k p] [PerfectRing k p] in
/-- The `W(k)`-action on `Residue k` is through `W(k) → k`. -/
theorem residue_smul (c : 𝕎 k) (m : Residue k) :
    c • m = @id (Residue k) (WittVector.constantCoeff c * @id k m) := rfl

omit [PerfectRing k p] in
/-- `p` kills `Residue k`. -/
theorem residue_p_smul (m : Residue k) : (p : 𝕎 k) • m = 0 := by
  rw [residue_smul, map_natCast, CharP.cast_eq_zero, zero_mul]; rfl

omit [PerfectRing k p] in
/-- `k` is a simple `W(k)`-module. -/
instance : IsSimpleModule (𝕎 k) (Residue k) := by
  have : Nontrivial (Residue k) := inferInstanceAs (Nontrivial k)
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun m hm y => ?_⟩
  obtain ⟨c, hc⟩ := WittVector.constantCoeff_surjective (p := p) (@id k y / @id k m)
  refine ⟨c, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, residue_smul, hc]
  exact div_mul_cancel₀ (@id k y) hm

omit [CharP k p] [PerfectRing k p] in
/-- `k` has finite `W(k)`-length (length `1`). -/
theorem isFiniteLength_residue : IsFiniteLength (𝕎 k) (Residue k) := by
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨inferInstance, inferInstance⟩

omit [PerfectRing k p] in
/-- The `p`-th power map of `k`, `σ`-semilinear on `Residue k`. -/
def frobResidue : Residue k →ₛₗ[σ] Residue k where
  toFun x := @id (Residue k) (@id k x ^ p)
  map_add' x y := add_pow_char (@id k x) (@id k y) p
  map_smul' c x := by
    show (WittVector.constantCoeff c * @id k x) ^ p =
      WittVector.constantCoeff (σ c) * @id k x ^ p
    rw [mul_pow, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.coeff_frobenius_charP]

/-- The finite Honda system of the constant group `ℤ/p`: `M = k`, `F` the `p`-th power map,
`V = 0`, `L = 0`. -/
def finiteHondaSystemZModP : FiniteHondaSystem p k (Residue k) where
  isFiniteLength := isFiniteLength_residue p k
  frobenius := frobResidue p k
  verschiebung := 0
  frobenius_verschiebung m := by
    rw [residue_p_smul, LinearMap.zero_apply, map_zero]
  verschiebung_frobenius m := by
    rw [residue_p_smul, LinearMap.zero_apply]
  hodge := ⊥
  eq_zero_of_verschiebung_eq_zero l hl _ := (Submodule.mem_bot _).1 hl
  exists_frobenius_eq_sub m := ⟨0, zero_mem _, @id (Residue k) ((frobeniusEquiv k p).symm m), by
    show ((frobeniusEquiv k p).symm (@id k m)) ^ p = @id k m - 0
    rw [sub_zero]
    exact (frobeniusEquiv k p).apply_symm_apply (@id k m)⟩
  mem_p_smul_of_mem_range l hl _ :=
    ⟨0, zero_mem _, by rw [(Submodule.mem_bot _).1 hl, smul_zero]⟩

/-- `finiteHondaSystemZModP` is not connected: its `F` is bijective. -/
theorem finiteHondaSystemZModP_not_isConnected :
    ¬ (finiteHondaSystemZModP p k).IsConnected := by
  rintro ⟨N, hN⟩
  have hfix : (finiteHondaSystemZModP p k).frobenius (@id (Residue k) (1 : k)) =
      @id (Residue k) (1 : k) := one_pow (M := k) p
  exact one_ne_zero (α := k) ((Function.iterate_fixed hfix N).symm.trans (hN _))

/-- The constant coefficient of `σ⁻¹(c)` is the `p`-th root of that of `c`. -/
theorem constantCoeff_frobeniusEquiv_symm (c : 𝕎 k) :
    WittVector.constantCoeff ((frobeniusEquiv p k).symm c) =
      (_root_.frobeniusEquiv k p).symm (WittVector.constantCoeff c) := by
  rw [WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
  rfl

/-- The inverse `p`-th power map of `k`, `σ⁻¹`-semilinear on `Residue k`. -/
def frobInvResidue : Residue k →ₛₗ[(frobeniusEquiv p k).symm.toRingHom] Residue k where
  toFun x := @id (Residue k) ((_root_.frobeniusEquiv k p).symm (@id k x))
  map_add' x y := map_add (_root_.frobeniusEquiv k p).symm (@id k x) (@id k y)
  map_smul' c x := by
    show (_root_.frobeniusEquiv k p).symm (WittVector.constantCoeff c * @id k x) =
      WittVector.constantCoeff ((frobeniusEquiv p k).symm c) *
        (_root_.frobeniusEquiv k p).symm (@id k x)
    rw [map_mul, constantCoeff_frobeniusEquiv_symm]

/-- The finite Honda system of `ℤ/p × μ_p`: `M = k × k`, `F = (Frob, 0)`, `V = (0, Frob⁻¹)`,
`L = 0 × k`. -/
def finiteHondaSystemZModPMuP : FiniteHondaSystem p k (Residue k × Residue k) where
  isFiniteLength := by
    rw [isFiniteLength_iff_isNoetherian_isArtinian]
    exact ⟨inferInstance, inferInstance⟩
  frobenius :=
    { toFun x := (frobResidue p k x.1, 0)
      map_add' x y := by
        rw [Prod.fst_add, map_add, Prod.mk_add_mk, add_zero]
      map_smul' c x := by
        rw [Prod.smul_fst, map_smulₛₗ, Prod.smul_mk, smul_zero] }
  verschiebung :=
    { toFun x := (0, frobInvResidue p k x.2)
      map_add' x y := by
        rw [Prod.snd_add, map_add, Prod.mk_add_mk, add_zero]
      map_smul' c x := by
        rw [Prod.smul_snd, map_smulₛₗ, Prod.smul_mk, smul_zero] }
  frobenius_verschiebung m := by
    show ((frobResidue p k) 0, 0) = _
    rw [map_zero, Prod.smul_def, residue_p_smul, residue_p_smul]
  verschiebung_frobenius m := by
    show (0, (frobInvResidue p k) 0) = _
    rw [map_zero, Prod.smul_def, residue_p_smul, residue_p_smul]
  hodge := Submodule.prod ⊥ ⊤
  eq_zero_of_verschiebung_eq_zero l hl hV := by
    have h1 : l.1 = 0 := (Submodule.mem_bot _).1 (Submodule.mem_prod.1 hl).1
    have h2 : frobInvResidue p k l.2 = 0 := congrArg Prod.snd hV
    have h2' : l.2 = 0 :=
      (_root_.frobeniusEquiv k p).symm.injective (h2.trans (map_zero _).symm)
    exact Prod.ext h1 h2'
  exists_frobenius_eq_sub m := ⟨(0, m.2), Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_top⟩,
    (@id (Residue k) ((_root_.frobeniusEquiv k p).symm m.1), 0), by
      refine Prod.ext ?_ ?_
      · show ((_root_.frobeniusEquiv k p).symm (@id k m.1)) ^ p = @id k m.1 - 0
        rw [sub_zero]
        exact (_root_.frobeniusEquiv k p).apply_symm_apply (@id k m.1)
      · show (0 : Residue k) = m.2 - m.2
        rw [sub_self]⟩
  mem_p_smul_of_mem_range l hl := by
    rintro ⟨x, hx⟩
    have h1 : l.1 = 0 := (Submodule.mem_bot _).1 (Submodule.mem_prod.1 hl).1
    have h2 : (0 : Residue k) = l.2 := congrArg Prod.snd hx
    refine ⟨0, zero_mem _, ?_⟩
    rw [smul_zero]
    exact Prod.ext h1 h2.symm

/-- The inclusion `k → k × k`, `x ↦ (x, 0)`, is a morphism of finite Honda systems from `ℤ/p`
(`F = Frob`, `V = 0`, `L = 0`) to `ℤ/p × μ_p`. -/
def finiteHondaSystemHomZModPMuP :
    (finiteHondaSystemZModP p k).Hom (finiteHondaSystemZModPMuP p k) where
  toLinearMap := LinearMap.inl (𝕎 k) (Residue k) (Residue k)
  map_frobenius m := rfl
  map_verschiebung m := by
    show ((0 : Residue k), (0 : Residue k)) = (0, frobInvResidue p k 0)
    rw [map_zero]
  map_mem_hodge l hl := by
    rw [(Submodule.mem_bot _).1 hl, map_zero]
    exact zero_mem _

end Honda

/-- The Dieudonné module of `μ_{2^∞}` over `𝔽₂`: `W(𝔽₂) = ℤ₂` with `φ_M = 2σ`. -/
def dieudonneModuleMuTwo : DieudonneModule 2 (ZMod 2) (WittVector 2 (ZMod 2)) :=
  dieudonneModuleMu 2 (ZMod 2)

/-- The Honda system of `μ_{2^∞}` over `W(𝔽₂)`. -/
def hondaSystemMuTwo : HondaSystem 2 (ZMod 2) (WittVector 2 (ZMod 2)) :=
  hondaSystemMu 2 (ZMod 2)

/-- The finite Honda system of `ℤ/2` over `W(𝔽₂)`. -/
def finiteHondaSystemZModTwo : FiniteHondaSystem 2 (ZMod 2) (Residue (ZMod 2)) :=
  finiteHondaSystemZModP 2 (ZMod 2)

/-- The inclusion of `μ_{2^∞}` into `μ_{2^∞} × ℚ₂/ℤ₂`, a morphism of Honda systems over
`W(𝔽₂)`. -/
def hondaSystemHomMuProdTwo :
    (hondaSystemMu 2 (ZMod 2)).Hom (hondaSystemProd 2 (ZMod 2) 0) :=
  hondaSystemHomMuProd 2 (ZMod 2)

/-- The inclusion of `ℤ/2` into `ℤ/2 × μ_2`, a morphism of finite Honda systems over
`W(𝔽₂)`. -/
def finiteHondaSystemHomZModTwo :
    (finiteHondaSystemZModP 2 (ZMod 2)).Hom (finiteHondaSystemZModPMuP 2 (ZMod 2)) :=
  finiteHondaSystemHomZModPMuP 2 (ZMod 2)

end NT.Witnesses.AlgebraicGeometry.Group.PDivisible.Classification
