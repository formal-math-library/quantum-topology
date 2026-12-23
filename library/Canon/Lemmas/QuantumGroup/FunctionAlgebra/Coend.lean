/-
The quantum function algebra as the coend of the fibre functor.
-/
import Canon.QuantumGroup.FunctionAlgebra

/-!
# `O_q(G)` is the coend of the fibre functor

The coend of the forgetful functor `F` from a category of finite-dimensional representations to
the vector spaces is the universal vector space with bilinear maps `F M × (F M)* → W` that are
dinatural in the representation `M`.  The quantum function algebra `O_q(G)` with the matrix
coefficients `(v, φ) ↦ (x ↦ φ (x • v))` is the coend of the forgetful functor of `C_q(G)`, the
category of the finite-dimensional representations of type 1.

* `QuantumGroup.functionAlgebra.coeff_comp`: the matrix coefficients are dinatural.
* `QuantumGroup.functionAlgebra.existsUnique_desc`: every dinatural family factors through the
  matrix coefficients by exactly one linear map.
-/

universe u v w

open WithConv

namespace QuantumGroup.functionAlgebra

/-- The matrix coefficients are dinatural: for a homomorphism `f : M → N` of representations, the
matrix coefficient of `N` at `f v` and `φ` is the one of `M` at `v` and `φ ∘ f`. -/
theorem coeff_comp {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    {M N : Hopf.FDRep k A} {f : M.V →ₗ[k] N.V} (hf : Hopf.IsRepHom M.ρ N.ρ f) (v : M.V)
    (φ : Module.Dual k N.V) : N.coeff (f v) φ = M.coeff v (φ ∘ₗ f) :=
  LinearMap.ext fun x => congrArg φ (hf.apply x v).symm

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (q : kˣ)
  [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- **`O_q(G)` is the coend of the forgetful functor of `C_q(G)`.**  Let `β` be a family of
bilinear maps `β_M : M × M* → W` over the finite-dimensional representations `M` of type 1 that is
dinatural, `β_N (f v, φ) = β_M (v, φ ∘ f)` for every homomorphism of representations `f : M → N`.
Then exactly one linear map `g : O_q(G) → W` has the value `β_M (v, φ)` at the matrix coefficient
`x ↦ φ (x • v)` of every `M`. -/
theorem existsUnique_desc {W : Type w} [AddCommGroup W] [Module k W]
    (β : ∀ M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C)), isTypeOne C q M →
      M.V →ₗ[k] Module.Dual k M.V →ₗ[k] W)
    (hβ : ∀ M N (hM : isTypeOne C q M) (hN : isTypeOne C q N) (f : M.V →ₗ[k] N.V),
      Hopf.IsRepHom M.ρ N.ρ f → ∀ v φ, β N hN (f v) φ = β M hM v (φ ∘ₗ f)) :
    ∃! g : functionAlgebra C q →ₗ[k] W, ∀ M (hM : isTypeOne C q M) v φ,
      g ⟨toConv (M.coeff v φ), Hopf.FDRep.toConv_coeff_mem_coeffSpan hM v φ⟩ = β M hM v φ := by
  classical
  let J := Σ M : {M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C)) // isTypeOne C q M},
    M.1.V × Module.Dual k M.1.V
  let c : J → functionAlgebra C q := fun j => ⟨toConv (j.1.1.coeff j.2.1 j.2.2),
    Hopf.FDRep.toConv_coeff_mem_coeffSpan j.1.2 j.2.1 j.2.2⟩
  let L : (J →₀ k) →ₗ[k] functionAlgebra C q := Finsupp.linearCombination k c
  let B : (J →₀ k) →ₗ[k] W := Finsupp.linearCombination k fun j => β j.1.1 j.1.2 j.2.1 j.2.2
  have hL : Function.Surjective L := by
    have h : Hopf.FDRep.coeffSpan (isTypeOne C q) ≤
        (LinearMap.range L).map (functionAlgebra.subalgebra C q).val.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨M, hM, v, φ, rfl⟩
      exact ⟨c ⟨⟨M, hM⟩, v, φ⟩, ⟨Finsupp.single ⟨⟨M, hM⟩, v, φ⟩ 1,
        (Finsupp.linearCombination_single k 1 _).trans (one_smul k _)⟩, rfl⟩
    intro f
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h f.2
    exact ⟨s, Subtype.ext hs⟩
  have hLB : LinearMap.ker L ≤ LinearMap.ker B := by
    intro s hs
    let V := fun j : s.support => RepModule j.1.1.1.ρ
    let v : ∀ j, V j := fun j => RepModule.of _ (s j.1 • j.1.2.1)
    let N : Submodule (Uq k q (RootDatum.rootLattice C)) (∀ j, V j) := Submodule.span _ {v}
    have hVfin : ∀ j, Module.Finite k (V j) := fun j => inferInstanceAs (Module.Finite k j.1.1.1.V)
    have hN : IsTypeOne q (RootDatum.rootLattice C) N :=
      (isTypeOne_pi_of_forall V fun j => j.1.1.2).submodule hq.out N
    have hNfin : Module.Finite k N :=
      Module.Finite.of_injective (N.subtype.restrictScalars k) N.injective_subtype
    obtain ⟨X, e, he⟩ := Hopf.FDRep.exists_linearEquiv_isRepHom (k := k)
      (A := Uq k q (RootDatum.rootLattice C)) (Algebra.lsmul k k N)
    have hX : isTypeOne C q X :=
      IsTypeOne.of_surjective_linearMap hN (RepModule.equivOfIsRepHom e he).symm.toLinearMap
        (RepModule.equivOfIsRepHom e he).symm.surjective
    let p : ∀ j : s.support, X.V →ₗ[k] j.1.1.1.V := fun j =>
      (RepModule.of _).symm.toLinearMap ∘ₗ LinearMap.proj j ∘ₗ N.subtype.restrictScalars k ∘ₗ
        e.toLinearMap
    have hp : ∀ j, Hopf.IsRepHom X.ρ j.1.1.1.ρ (p j) := fun j u => LinearMap.ext fun x =>
      congrArg (fun y : N => (RepModule.of _).symm (y.1 j)) (he.apply u x)
    let w : X.V := e.symm ⟨v, Submodule.mem_span_singleton_self v⟩
    have hw : ∀ j, p j w = s j.1 • j.1.2.1 := fun j =>
      congrArg (fun y : N => (RepModule.of _).symm (y.1 j)) (e.apply_symm_apply _)
    have h0 : ∑ j : s.support, j.1.2.2 ∘ₗ p j = 0 := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 (e x).2
      have hx : ∀ j, p j x = j.1.1.1.ρ u (s j.1 • j.1.2.1) := fun j =>
        congrArg (fun y : ∀ j, V j => (RepModule.of _).symm (y j)) hu.symm
      let ev : functionAlgebra C q →ₗ[k] k := LinearMap.applyₗ u ∘ₗ
        (WithConv.linearEquiv k (Uq k q (RootDatum.rootLattice C) →ₗ[k] k)).toLinearMap ∘ₗ
          (functionAlgebra.subalgebra C q).val.toLinearMap
      have hs' : ∑ j ∈ s.support, s j • j.2.2 (j.1.1.ρ u j.2.1) = 0 :=
        (Finsupp.apply_linearCombination k ev c s).symm.trans
          ((congrArg ev (LinearMap.mem_ker.1 hs)).trans (map_zero ev))
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, hx, map_smul]
      exact (s.support.sum_coe_sort fun j => s j • j.2.2 (j.1.1.ρ u j.2.1)).trans hs'
    have h1 : B s = ∑ j : s.support, β X hX w (j.1.2.2 ∘ₗ p j) := by
      refine (s.support.sum_coe_sort fun j => s j • β j.1.1 j.1.2 j.2.1 j.2.2).symm.trans
        (Finset.sum_congr rfl fun j _ => ?_)
      rw [← hβ X j.1.1.1 hX j.1.1.2 (p j) (hp j), hw, map_smul, LinearMap.smul_apply]
    rw [LinearMap.mem_ker, h1, ← map_sum, h0, map_zero]
  have hg : ∀ s, (LinearMap.ker L).liftQ B hLB ((L.quotKerEquivOfSurjective hL).symm (L s)) =
      B s := fun s => by
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  refine ⟨(LinearMap.ker L).liftQ B hLB ∘ₗ (L.quotKerEquivOfSurjective hL).symm.toLinearMap,
    fun M hM v φ => ?_, fun g hg' => LinearMap.ext fun f => ?_⟩
  · have h := hg (Finsupp.single ⟨⟨M, hM⟩, v, φ⟩ 1)
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h
    exact h
  · obtain ⟨s, rfl⟩ := hL f
    refine (Finsupp.apply_linearCombination k g c s).trans (Eq.trans ?_ (hg s).symm)
    exact congrArg (fun b => Finsupp.linearCombination k b s)
      (funext fun j => hg' j.1.1 j.1.2 j.2.1 j.2.2)

end QuantumGroup.functionAlgebra
