import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusStalk
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.NearlyAdic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Torsion maps of nearly adic systems

A map from a nearly adic system to another system is killed by a power of `a`, if the map of the
limits is torsion. This holds for maps that commute with endomorphisms without common eigenvalues.

## Main results

* `WebsterWilliamson.IsNearlyAdic.exists_pow_smul_eq_zero`: maps that are torsion on the limits.
* `WebsterWilliamson.IsNearlyAdic.exists_pow_smul_eq_zero_of_withEigenvalue`: maps that commute with
  endomorphisms.
-/

open CategoryTheory Limits Opposite TensorProduct

namespace WebsterWilliamson

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

/-- An element of a module that a flat extension of the scalars kills is a torsion element. -/
theorem exists_smul_eq_zero_of_tmul_eq_zero [Module.Flat O K] {Y : Type*} [AddCommGroup Y]
    [Module O Y] {y : Y} (hy : (1 : K) ⊗ₜ[O] y = 0) : ∃ r : O, r ≠ 0 ∧ r • y = 0 := by
  by_contra! h
  have h₁ := Module.Flat.lTensor_preserves_injective_linearMap (M := K)
    (LinearMap.toSpanSingleton O Y y) ((injective_iff_map_eq_zero _).2 fun r hr ↦
      by_contra fun h₀ ↦ h r h₀ hr)
  have h₂ : (1 : K) ⊗ₜ[O] (1 : O) = 0 := h₁ (by simpa using hy)
  simpa using congr(TensorProduct.rid O K $h₂)

open Module.End in
/-- A map that commutes with endomorphisms maps generalised eigenvectors to generalised
eigenvectors. -/
theorem hasEigenvalue_of_comp_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : Module.End K V} {g : Module.End K W} {a : V →ₗ[K] W}
    (h : a ∘ₗ f = g ∘ₗ a) {μ : K} {x : V} (hx : x ∈ f.maxGenEigenspace μ) (hax : a x ≠ 0) :
    g.HasEigenvalue μ := by
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace ..).1 hx
  have h' : (g - μ • 1) ∘ₗ a = a ∘ₗ (f - μ • 1) := by
    ext v
    simpa using congr($h v).symm
  exact HasUnifEigenvalue.lt (k := ⊤) zero_lt_one ((Submodule.ne_bot_iff _).2
    ⟨a x, (mem_maxGenEigenspace ..).2 ⟨m, (congr($(commute_pow_left_of_commute h' m) x)).trans
      ((congrArg a hm).trans (map_zero a))⟩, hax⟩)

open Module.End in
/-- A map from a finite module with an endomorphism to another module with an endomorphism is
torsion, if they have no common eigenvalues. -/
theorem baseChange_eq_zero_of_hasEigenvalue [IsAlgClosed K] {X Y : Type*} [AddCommGroup X]
    [Module O X] [Module.Finite O X] [AddCommGroup Y] [Module O Y] {f : Module.End O X}
    {g : Module.End O Y} {h : X →ₗ[O] Y} (hfg : h ∘ₗ f = g ∘ₗ h)
    (H : ∀ μ : K, HasEigenvalue (f.baseChange K) μ → ¬ HasEigenvalue (g.baseChange K) μ) :
    h.baseChange K = 0 := by
  have hfg' : h.baseChange K ∘ₗ f.baseChange K = g.baseChange K ∘ₗ h.baseChange K := by
    rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_comp]
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← iSup_maxGenEigenspace_eq_top (f.baseChange K)]
  refine iSup_le fun μ x hx ↦ ?_
  by_contra hx'
  refine H μ (hasEigenvalue_of_comp_eq (a := LinearMap.id) (f := f.baseChange K)
    ((LinearMap.id_comp _).trans (LinearMap.comp_id _).symm) hx fun h₀ ↦ hx' ?_)
      (hasEigenvalue_of_comp_eq hfg' hx hx')
  rw [LinearMap.id_apply] at h₀
  rw [h₀]
  exact zero_mem _

section Systems

variable [IsNoetherianRing O] {a : O}

/-- A map from a nearly adic system is killed by a power of `a`, if all elements in the image of the
map of the limits are. -/
theorem IsNearlyAdic.exists_pow_smul_eq_zero {A B : ℕᵒᵖ ⥤ ModuleCat.{0} O} (hA : IsNearlyAdic a A)
    (f : A ⟶ B) (h : ∀ y, ∃ n, a ^ n • limMap f y = 0) : ∃ c : ℕ, a ^ c • f = 0 := by
  have := hA.finite_limit
  obtain ⟨e, he⟩ := exists_pow_smul_mem a (LinearMap.ker (limMap f).hom)
  obtain ⟨c, hc⟩ := hA.exists_isAdicUpTo
  refine ⟨c + e, NatTrans.ext (funext fun m ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))⟩
  obtain ⟨y, hy⟩ := ((hc m.unop).1 x).2
  obtain ⟨n, hn⟩ := h y
  have h₁ := he n y ((map_smul (limMap f).hom _ _).trans hn)
  have h₂ := (congr($(limMap_π f m) (a ^ e • y))).symm.trans
    ((congrArg (limit.π B m) h₁).trans (map_zero _))
  have h₃ : limit.π A m (a ^ e • y) = a ^ (c + e) • x := by
    rw [map_smul, pow_add, mul_comm, mul_smul]
    exact congrArg (a ^ e • ·) hy
  exact (map_smul (f.app m).hom _ _).symm.trans ((congrArg (f.app m) h₃).symm.trans h₂)

/-- A map from a nearly adic system with an endomorphism to another system with an endomorphism is
killed by a power of `a`, if the limits have no common eigenvalues. -/
theorem IsNearlyAdic.exists_pow_smul_eq_zero_of_withEigenvalue [IsAlgClosed K] [Module.Flat O K]
    (ha : ∀ r : O, r ≠ 0 → ∃ n, r ∣ a ^ n)
    {A B : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))} (hA : IsNearlyAdic a A.a) (f : A ⟶ B)
    (h : ∀ α : K, withEigenvalue α ((mapEndomorphism lim).obj A) →
      ¬ withEigenvalue α ((mapEndomorphism lim).obj B)) : ∃ c : ℕ, a ^ c • f.f = 0 := by
  have := hA.finite_limit
  have h₁ : (limMap f.f).hom.baseChange K = 0 := baseChange_eq_zero_of_hasEigenvalue
    (congrArg ModuleCat.Hom.hom ((mapEndomorphism lim).map f).h).symm h
  refine hA.exists_pow_smul_eq_zero f.f fun y ↦ ?_
  obtain ⟨r, hr, hr'⟩ := exists_smul_eq_zero_of_tmul_eq_zero (K := K) (y := limMap f.f y)
    congr($h₁ (1 ⊗ₜ y))
  obtain ⟨n, s, hs⟩ := ha r hr
  exact ⟨n, by rw [hs, mul_comm, mul_smul, hr', smul_zero]⟩

end Systems

end WebsterWilliamson
