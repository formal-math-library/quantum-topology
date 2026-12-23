import Canon.Lemmas.RingTheory.Filtered.GradedSplitting
import Canon.Lemmas.RingTheory.Filtered.Purity
import Canon.Lemmas.RingTheory.FreeResolutionDual.Syzygy
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite projective resolutions over a filtered ring with regular symbols

When the symbols form a regular ring of bounded dimension, far enough along a filtered free
resolution the symbols split, so the syzygies there are projective. When moreover the weak
inequality with bound `n` holds on the opposite side, the vanishing of the dual homology beyond
`n` splits the resolution back to place `n`: every finitely generated module has a resolution of
length `n` by finitely generated projective modules.
-/

namespace FilteredAlgebra

open Matrix

variable {S : Type*} [CommRing S] [IsNoetherianRing S]

/-- Where the height is at most `q + 1` everywhere, the image at place `q` of an exact sequence
of finite free modules over a regular ring splits. -/
theorem exists_splitting_matrix {rk : ℕ → ℕ}
    {a : ∀ k, Matrix (Fin (rk (k + 1))) (Fin (rk k)) S}
    (ha : ∀ k, LinearMap.range (a (k + 1)).vecMulLinear = LinearMap.ker (a k).vecMulLinear)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    {q : ℕ} (hq : ∀ P : Ideal S, P.IsPrime → P.height ≤ (q + 1 : ℕ)) :
    ∃ P : Matrix (Fin (rk (q + 1))) (Fin (rk (q + 1))) S,
      (∀ v, v ᵥ* a q = 0 → v ᵥ* P = 0) ∧ P * a q = a q := by
  classical
  let I : Ideal S :=
    { carrier := {x | ∃ P : Matrix (Fin (rk (q + 1))) (Fin (rk (q + 1))) S,
        (∀ v, v ᵥ* a q = 0 → v ᵥ* P = 0) ∧ P * a q = x • a q}
      zero_mem' := ⟨0, fun v _ => Matrix.vecMul_zero v, by rw [Matrix.zero_mul, zero_smul]⟩
      add_mem' := fun ⟨P, hP, hPa⟩ ⟨P', hP', hPa'⟩ => ⟨P + P', fun v hv => by
        rw [Matrix.vecMul_add, hP v hv, hP' v hv, add_zero], by
        rw [Matrix.add_mul, hPa, hPa', add_smul]⟩
      smul_mem' := fun c x ⟨P, hP, hPa⟩ => ⟨c • P, fun v hv => by
        rw [Matrix.vecMul_smul, hP v hv, smul_zero], by
        rw [Matrix.smul_mul, hPa, smul_smul, smul_eq_mul]⟩ }
  suffices hI : I = ⊤ by
    obtain ⟨P, hP, hPa⟩ : (1 : S) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨P, hP, by rwa [one_smul] at hPa⟩
  by_contra hne
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
  have hMp : M.IsPrime := hM.isPrime
  have := hreg M
  obtain ⟨c, hc, hdim⟩ := exists_natCast_eq_height (q := M)
  have hcq : c ≤ q + 1 := by
    have := hq M hMp
    rw [hc] at this
    exact_mod_cast this
  let d := localDifferential M a
  have hd : ∀ k, Function.Exact (d (k + 1)) (d k) := exact_localDifferential a ha
  have : Module.Free (Localization.AtPrime M) (LinearMap.range (d q)) :=
    IsRegularLocalRing.free_range hdim d hd hcq
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (d q).rangeRestrict LinearMap.id
    (d q).surjective_rangeRestrict
  set H := g.comp (d q).rangeRestrict with hH
  obtain ⟨w, s, hs, hw⟩ := exists_smul_eq_map M
    fun x : Fin (rk (q + 1)) × Fin (rk (q + 1)) => H (Pi.single x.1 1) x.2
  let W : Matrix (Fin (rk (q + 1))) (Fin (rk (q + 1))) S := Matrix.of fun i j => w (i, j)
  have hWmap : ∀ (x : Fin (rk (q + 1)) → S),
      (fun j => algebraMap S (Localization.AtPrime M) ((x ᵥ* W) j)) =
        algebraMap S (Localization.AtPrime M) s •
          H (fun i => algebraMap S (Localization.AtPrime M) (x i)) := by
    intro x
    funext j
    rw [Pi.smul_apply, smul_eq_mul, pi_eq_sum_univ' (fun i => algebraMap S _ (x i)), map_sum]
    simp only [map_smul, Matrix.vecMul, dotProduct, W, Matrix.of_apply, map_sum, map_mul,
      ← hw, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  obtain ⟨t, ht, htW⟩ := exists_smul_eq_of_map_eq M
    (fun x : Fin (rk (q + 2)) × Fin (rk (q + 1)) => (a (q + 1) * W) x.1 x.2) 0 fun x => by
      rw [show (a (q + 1) * W) x.1 x.2 = (a (q + 1) x.1 ᵥ* W) x.2 from rfl,
        congrFun (hWmap (a (q + 1) x.1)) x.2, Pi.zero_apply, map_zero]
      have : (fun i => algebraMap S (Localization.AtPrime M) (a (q + 1) x.1 i)) =
          d (q + 1) (Pi.single x.1 1) := by
        simp only [d, localDifferential, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
        rfl
      rw [this, hH, LinearMap.comp_apply,
        show (d q).rangeRestrict (d (q + 1) (Pi.single x.1 1)) = 0 from
          Subtype.ext ((hd q).apply_apply_eq_zero _), map_zero, smul_zero, Pi.zero_apply]
  obtain ⟨t', ht', htW'⟩ := exists_smul_eq_of_map_eq M
    (fun x : Fin (rk (q + 1)) × Fin (rk q) => (W * a q) x.1 x.2)
    (fun x => s * a q x.1 x.2) fun x => by
      rw [show (W * a q) x.1 x.2 = (W x.1 ᵥ* a q) x.2 from rfl, map_vecMul_algebraMap,
        show (fun i => algebraMap S (Localization.AtPrime M) (W x.1 i)) =
          algebraMap S (Localization.AtPrime M) s • H (Pi.single x.1 1) from
          funext fun i => (hw (x.1, i)).symm,
        Matrix.smul_vecMul, Pi.smul_apply, map_mul, smul_eq_mul]
      congr 1
      have hfix : d q (H (Pi.single x.1 1)) = d q (Pi.single x.1 1) :=
        congrArg Subtype.val (LinearMap.congr_fun hg ((d q).rangeRestrict (Pi.single x.1 1)))
      simp only [d, localDifferential, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul] at hfix
      rw [hfix]
      rfl
  refine (hIM (show t * (t' * s) ∈ I from ⟨(t * t') • W, fun v hv => ?_, ?_⟩) |>
    fun hmem => (hMp.mem_or_mem hmem).elim ht fun h => (hMp.mem_or_mem h).elim ht' hs)
  · obtain ⟨u, rfl⟩ := (ha q).ge (LinearMap.mem_ker.2 hv : v ∈ LinearMap.ker (a q).vecMulLinear)
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    have h0 : t • (a (q + 1) * W) = 0 := Matrix.ext fun i j => by
      simpa using congrFun htW (i, j)
    rw [Matrix.mul_smul, mul_comm t, mul_smul, h0, smul_zero, Matrix.vecMul_zero]
  · refine Matrix.ext fun i j => ?_
    have hij : t' * (W * a q) i j = t' * (s * a q i j) := by
      simpa [Pi.smul_apply] using congrFun htW' (i, j)
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    linear_combination t * hij

/-- A submodule of a free module on which all functionals extend is a direct summand if it is
finite projective. -/
theorem exists_retraction_of_forall_extends {D : Type*} [Ring D] {ι : Type*}
    (K : Submodule D (ι → D)) [Module.Projective D K] [Module.Finite D K]
    (hext : ∀ φ : K →ₗ[D] D, ∃ ψ : (ι → D) →ₗ[D] D, ψ.comp K.subtype = φ) :
    ∃ ρ : (ι → D) →ₗ[D] K, ρ.comp K.subtype = LinearMap.id := by
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' D K
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  choose ψ hψ using fun j => hext ((LinearMap.proj j).comp σ)
  refine ⟨π.comp (LinearMap.pi ψ), LinearMap.ext fun x => ?_⟩
  have : LinearMap.pi ψ (x : ι → D) = σ x := funext fun j => LinearMap.congr_fun (hψ j) x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, this]
  exact LinearMap.congr_fun hσ x

/-- The quotient by a direct summand of a projective module is projective. -/
theorem projective_quotient_of_retraction {D : Type*} [Ring D] {V : Type*} [AddCommGroup V]
    [Module D V] [Module.Projective D V] (K : Submodule D V) {ρ : V →ₗ[D] K}
    (hρ : ρ.comp K.subtype = LinearMap.id) : Module.Projective D (V ⧸ K) := by
  refine Module.Projective.of_split (K.liftQ (LinearMap.id - K.subtype.comp ρ) fun x hx => ?_)
    K.mkQ (Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_))
  · simpa [sub_eq_zero] using
      (congrArg Subtype.val (LinearMap.congr_fun hρ (⟨x, hx⟩ : K))).symm
  · simp

namespace SymbolRing

variable {D : Type*} [Ring D] (F : SymbolRing D S) {n : ℕ}

/-- The syzygies far along the resolution are projective. -/
theorem projective_stage_sub_of_height_le
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (t : Stage D) {q : ℕ} (hq : ∀ P : Ideal S, P.IsPrime → P.height ≤ (q + 1 : ℕ)) :
    Module.Projective D (F.stage t q).sub := by
  obtain ⟨P, hker, hsec⟩ := exists_splitting_matrix (rk := fun k => (F.stage t k).rank)
    (F.range_symbolDifferential_succ t) hreg hq
  exact (F.isSymbolBasis_differential t q).projective hker hsec

/-- The relations at a stage are finitely generated. -/
theorem finite_stage_sub (t : Stage D) (k : ℕ) : Module.Finite D (F.stage t k).sub := by
  rw [← (F.isSymbolBasis_differential t k).range_vecMulLinear]
  infer_instance

/-- Where the dual homology vanishes, functionals on the relations extend. -/
theorem exists_extension (weak : F.op.HasHeightBound n)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (t : Stage D) {k : ℕ} (hk : n ≤ k) (φ : (F.stage t k).sub →ₗ[D] D) :
    ∃ ψ : (Fin (F.stage t k).rank → D) →ₗ[D] D, ψ.comp (F.stage t k).sub.subtype = φ := by
  classical
  let g : Fin (F.stage t (k + 1)).rank → (F.stage t k).sub :=
    fun j => ⟨F.differential t k j, (F.isSymbolBasis_differential t k).row_mem j⟩
  let v : Fin (F.stage t (k + 1)).rank → Dᵐᵒᵖ := fun j => MulOpposite.op (φ (g j))
  have hv : v ∈ LinearMap.ker (F.dualDifferential t (k + 1)).vecMulLinear := by
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
    funext l
    refine MulOpposite.unop_injective ?_
    have hz : ∑ j, F.differential t (k + 1) l j • g j = 0 := by
      refine Subtype.ext ?_
      have h := congrFun (F.differential_mul_differential t k) l
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, g, ZeroMemClass.coe_zero]
      refine (Eq.trans ?_ h : _ = (0 : Fin (F.stage t k).rank → D))
      funext i
      simp [Matrix.mul_apply, Finset.sum_apply]
    simp only [Matrix.vecMul, dotProduct, dualDifferential, FilteredAlgebra.dualMatrix,
      Matrix.transpose_apply, Matrix.map_apply, v, Finset.unop_sum, MulOpposite.unop_mul,
      MulOpposite.unop_op, Pi.zero_apply, MulOpposite.unop_zero]
    rw [← map_zero φ, ← hz, map_sum]
    exact Finset.sum_congr rfl fun j _ => (φ.map_smul (F.differential t (k + 1) l j) (g j)).symm
  obtain ⟨u, hu⟩ := F.ker_dualDifferential_le_of_le weak hreg t hk hv
  refine ⟨Fintype.linearCombination D fun m => (u m).unop, LinearMap.ext fun x => ?_⟩
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := (F.isSymbolBasis_differential t k).range_vecMulLinear.ge hx
  rw [Matrix.vecMulLinear_apply] at hy
  have hxg : (⟨x, hx⟩ : (F.stage t k).sub) = ∑ j, y j • g j := Subtype.ext (by
    show x = _
    rw [← hy]
    funext i
    simp [g, Matrix.vecMul, dotProduct, Finset.sum_apply])
  rw [hxg, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul]
  congr 1
  have := congrArg MulOpposite.unop (congrFun hu j)
  simpa [v, g, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, dualDifferential,
    FilteredAlgebra.dualMatrix, Fintype.linearCombination_apply] using this

/-- The syzygies are projective from place `n` on. -/
theorem projective_stage_sub (weak : F.op.HasHeightBound n)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    {N : ℕ} (hN : ∀ P : Ideal S, P.IsPrime → P.height ≤ N)
    (t : Stage D) {i : ℕ} (hi : n ≤ i + 1) : Module.Projective D (F.stage t i).sub := by
  suffices key : ∀ (j i : ℕ), n ≤ i + 1 → N ≤ i + 1 + j → Module.Projective D (F.stage t i).sub
    from key N i hi (by omega)
  intro j
  induction j with
  | zero =>
    intro i _ hNi
    exact F.projective_stage_sub_of_height_le hreg t fun P hP =>
      (hN P hP).trans (Nat.cast_le.2 hNi)
  | succ j ih =>
    intro i hi hNi
    have := ih (i + 1) (by omega) (by omega)
    have := F.finite_stage_sub t (i + 1)
    obtain ⟨ρ, hρ⟩ := exists_retraction_of_forall_extends (F.stage t (i + 1)).sub
      (F.exists_extension weak hreg t hi)
    have := projective_quotient_of_retraction (F.stage t (i + 1)).sub hρ
    have hker : LinearMap.ker (F.differential t i).vecMulLinear = (F.stage t (i + 1)).sub := rfl
    refine Module.Projective.of_equiv (((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (F.differential t i).vecMulLinear.quotKerEquivRange).trans
        (LinearEquiv.ofEq _ _ (F.isSymbolBasis_differential t i).range_vecMulLinear))

/-- When the bound is zero the modules themselves are projective. -/
theorem projective_quotient_of_bound_zero (weak : F.op.HasHeightBound 0)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    {N : ℕ} (hN : ∀ P : Ideal S, P.IsPrime → P.height ≤ N) (t : Stage D) :
    Module.Projective D ((Fin t.rank → D) ⧸ t.sub) := by
  have := F.projective_stage_sub weak hreg hN t (i := 0) (Nat.zero_le _)
  have := F.finite_stage_sub t 0
  obtain ⟨ρ, hρ⟩ := exists_retraction_of_forall_extends (F.stage t 0).sub
    (F.exists_extension weak hreg t le_rfl)
  exact projective_quotient_of_retraction (F.stage t 0).sub hρ

end SymbolRing

end FilteredAlgebra
