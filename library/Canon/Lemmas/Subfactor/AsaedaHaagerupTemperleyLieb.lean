import Canon.Lemmas.Semisimple.AsaedaHaagerupTL
import Canon.Lemmas.Subfactor.EvenRank
import Canon.Lemmas.Subfactor.HaagerupDual

/-!
# The Temperley–Lieb part of the Asaeda–Haagerup count, for a subalgebra

Let `N` be a subalgebra with trivial centre of a complex algebra `M`, with a map `E : M → N` of
bimodules over `N`, a finite dual basis with `∑ j, b j * bs j = r` where `r ^ 2 = 5 r - 2`, and
a trace compatible with `E`, such that the tensor powers of `M` over `N` are semisimple with
positive ranks. If the spaces of maps of bimodules over `N` between the first three tensor
powers of `M` have the dimensions of the Temperley–Lieb algebras, as far as the numbers `1`,
`2`, `14`, `42`, `133` bound them, then the bimodule `M` has the Temperley–Lieb structure in the
class of the even bimodules (`Subfactor.exists_temperleyLieb_isEvenBimodule`).

This is `CategoryTheory.AsaedaHaagerupCount.exists_temperleyLieb` for the Frobenius class of the
even bimodules (`Subfactor.isFrobeniusClass_isEvenBimodule`), with the induction `X ↦ M ⊗_N X`
to the bimodules over `M` and `N` (`Subfactor.isInduction_inductionTop`), the restriction of the
left action from `M` to `N` (`Subfactor.restrictInductionTopIso`) and the right rank over `N`
(`Subfactor.exists_rank_isEvenBimodule`). The space of maps of bimodules from `N` to `M` is not
zero since it contains the inclusion.
-/

open CategoryTheory Limits Module MonoidalCategory

universe u

namespace Subfactor

open CategoryTheory.AsaedaHaagerupCount TensorProduct MulOpposite

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

include hEN hEl hEr hb hbs in
/-- **The Temperley–Lieb part for a subalgebra.** Let `N` be a subalgebra with trivial centre of
a non-zero complex algebra `M`, with a map `E : M → N` of bimodules over `N`, a finite dual
basis `b`, `bs` with `∑ j, b j * bs j = r`, where `r ^ 2 = 5 r - 2`, and a trace `tr` of `M`
with `tr ∘ E = tr` and `tr 1 = 1`, such that the tensor powers of `M` over `N` are semisimple
bimodules over `N` and `N` and over `M` and `N`, with scalar endomorphisms on the simple ones
and positive ranks. If the dimensions of `Hom (N, M)`, `End M`, `End (M ⊗ M)`,
`Hom (M ⊗ M ⊗ M, M ⊗ M)` and `End (M ⊗ M ⊗ M)`, for maps of bimodules over `N` and tensor
products over `N`, are at most `1`, `2`, `14`, `42`, `133`, then `Hom (N, M)` is
one-dimensional and `M ≅ N ⊞ Y`, `Y ⊗ Y ≅ N ⊞ Y ⊞ Z`, `Z ⊗ Y ≅ Y ⊞ Z ⊞ V`,
`Y ⊗ Z ≅ Y ⊞ Z ⊞ V'` for even bimodules `Y`, `Z`, `V`, `V'` with the Temperley–Lieb
structure. -/
theorem exists_temperleyLieb_isEvenBimodule [Nontrivial M]
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N))
    {r : ℝ} (hr : r ^ 2 = 5 * r - 2) (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
    (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
    (htr1 : tr 1 = 1)
    (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (TensorPowerSucc.traceRestrict N tr)
      (TensorPowerSucc N k))
    (h1 : finrank ℂ (𝟙_ (BimodCatB ℂ ↥N) ⟶ inclusionBimodule N) ≤ 1)
    (h2 : finrank ℂ (inclusionBimodule N ⟶ inclusionBimodule N) ≤ 2)
    (h4 : finrank ℂ (inclusionBimodule N ⊗ inclusionBimodule N ⟶
      inclusionBimodule N ⊗ inclusionBimodule N) ≤ 14)
    (h5 : finrank ℂ ((inclusionBimodule N ⊗ inclusionBimodule N) ⊗ inclusionBimodule N ⟶
      inclusionBimodule N ⊗ inclusionBimodule N) ≤ 42)
    (h6 : finrank ℂ ((inclusionBimodule N ⊗ inclusionBimodule N) ⊗ inclusionBimodule N ⟶
      (inclusionBimodule N ⊗ inclusionBimodule N) ⊗ inclusionBimodule N) ≤ 133) :
    finrank ℂ (𝟙_ (BimodCatB ℂ ↥N) ⟶ inclusionBimodule N) = 1 ∧
      ∃ Y Z V V' : BimodCatB ℂ ↥N,
        TemperleyLieb ℂ (IsEvenBimodule N) (inclusionBimodule N) Y Z V V' := by
  have hK := isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN hc
  have h1' : finrank ℂ (𝟙_ (BimodCatB ℂ ↥N) ⟶ inclusionBimodule N) = 1 := by
    refine le_antisymm h1 ?_
    have := hK.finite hK.prop_unit hK.prop_gen
    have hcomm : ∀ n ∈ N, n * (1 : M) = 1 * n := fun n _ => by rw [mul_one, one_mul]
    refine Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.2
      ⟨inclusionBimodule.unitMul (N := N) 1 hcomm, fun h0 => ?_⟩)
    have h3 := congrArg (fun f : 𝟙_ (BimodCatB ℂ ↥N) ⟶ inclusionBimodule N =>
      (inclusionBimodule.equiv N).symm (f.hom (regularBimod.equiv ℂ N 1))) h0
    simp only [inclusionBimodule.unitMul_apply, AddEquiv.symm_apply_apply, OneMemClass.coe_one,
      mul_one] at h3
    exact one_ne_zero (h3.trans (map_zero _))
  refine ⟨h1', ?_⟩
  obtain ⟨ρ, hρiso, hρadd, hρG, hρ1, hρ0⟩ :=
    exists_rank_isEvenBimodule hEN hEr b bs hb hbr tr htr htrE htr1 hX
  let Res : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) ⥤ BimodCatB ℂ ↥N :=
    restrictBimod (topInclusion N) (AlgHom.id ℂ ↥N)
  have hResB : ∀ W W' : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ),
      Nonempty (Res.obj (W ⊞ W') ≅ Res.obj W ⊞ Res.obj W') := fun W W' =>
    have : Res.Additive := inferInstanceAs (ModuleCat.restrictScalars
      (Algebra.TensorProduct.map (topInclusion N) (AlgHom.op (AlgHom.id ℂ ↥N))).toRingHom).Additive
    have := preservesBinaryBiproducts_of_preservesBiproducts Res
    ⟨Res.mapBiprod W W'⟩
  have hI := isInduction_inductionTop hTN
  have hResI : ∀ X : BimodCatB ℂ ↥N, IsEvenBimodule N X →
      Nonempty (Res.obj ((inductionTop N).obj X) ≅ inclusionBimodule N ⊗ X) :=
    fun X _ => ⟨restrictInductionTopIso N X⟩
  exact exists_temperleyLieb hK hI Res hResI hResB ρ hr hρiso hρadd hρG hρ1 hρ0 h1' h2 h4 h5 h6

end Subfactor
