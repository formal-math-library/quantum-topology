import Canon.Subfactor.Index
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finitely generated projective left modules from dual bases

For a subalgebra `N` of an algebra `M`, finite index in the algebraic sense means that `M` is a
finitely generated projective left `N`-module. This file derives that property from a finite
family that reproduces `M` through a left `N`-linear map into `N`, from a finite Jones index, and
along isomorphisms.

## Main results

* `Subfactor.finite_and_projective_of_dualBasis`
* `Subfactor.finite_and_projective_top`
* `Subfactor.finite_and_projective_of_algEquiv`
* `VonNeumannAlgebra.finite_and_projective_comap_of_jonesIndex_ne_top`
-/

namespace Subfactor

variable {R : Type*} [CommRing R] {M : Type*} [Ring M] [Algebra R M]

/-- If `x = ∑ j, E (x * b j) * bs j` for a left `N`-linear map `E` from `M` into `N`, then `M` is
a finitely generated projective left `N`-module. -/
theorem finite_and_projective_of_dualBasis {N : Subalgebra R M} {E : M →ₗ[R] M}
    (hEN : ∀ x, E x ∈ N) (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
    {ι : Type*} [Fintype ι] (b bs : ι → M) (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x) :
    Module.Finite N M ∧ Module.Projective N M := by
  let c : M →ₗ[N] ι → N :=
    { toFun := fun x j => ⟨E (x * b j), hEN _⟩
      map_add' := fun x y => funext fun j => Subtype.ext (by simp [add_mul])
      map_smul' := fun n x => funext fun j => Subtype.ext (by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Subalgebra.coe_mul,
          Subalgebra.smul_def]
        rw [mul_assoc, hEl _ n.2]) }
  have h : (Fintype.linearCombination N bs).comp c = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simpa [Fintype.linearCombination_apply, Subalgebra.smul_def, c] using hbs x
  have hs : Function.Surjective (Fintype.linearCombination N bs) :=
    fun x => ⟨c x, LinearMap.congr_fun h x⟩
  exact ⟨Module.Finite.of_surjective _ hs, Module.Projective.of_split c _ h⟩

/-- An algebra is finitely generated projective over its largest subalgebra. -/
theorem finite_and_projective_top :
    Module.Finite (⊤ : Subalgebra R M) M ∧ Module.Projective (⊤ : Subalgebra R M) M :=
  finite_and_projective_of_dualBasis (E := LinearMap.id) (fun _ => Algebra.mem_top)
    (fun _ _ _ => rfl) (fun _ : Unit => (1 : M)) (fun _ => 1) (fun x => by simp)

/-- Being finitely generated projective over a subalgebra is kept along an isomorphism that
carries the subalgebra onto the other one. -/
theorem finite_and_projective_of_algEquiv {M' : Type*} [Ring M'] [Algebra R M']
    {N : Subalgebra R M} {N' : Subalgebra R M'} (e : M ≃ₐ[R] M')
    (he : ∀ x, x ∈ N ↔ e x ∈ N') (h : Module.Finite N M ∧ Module.Projective N M) :
    Module.Finite N' M' ∧ Module.Projective N' M' := by
  obtain ⟨hf, hp⟩ := h
  obtain ⟨n, f, hfs⟩ := Module.Finite.exists_fin' N M
  obtain ⟨c, hc⟩ := Module.projective_lifting_property f LinearMap.id hfs
  let E : Fin n → M' → N' := fun i x => ⟨e (c (e.symm x) i), (he _).1 (c (e.symm x) i).2⟩
  let c' : M' →ₗ[N'] Fin n → N' :=
    { toFun := fun x i => E i x
      map_add' := fun x y => funext fun i => Subtype.ext (by simp [E])
      map_smul' := fun a x => funext fun i => Subtype.ext (by
        have hm : e.symm (a : M') ∈ N := (he _).2 (by rw [e.apply_symm_apply]; exact a.2)
        have hs : e.symm (a • x) = (⟨e.symm a, hm⟩ : N) • e.symm x := by
          simp [Subalgebra.smul_def]
        change e (c (e.symm (a • x)) i) = a * e (c (e.symm x) i)
        rw [hs, map_smul]
        simp) }
  let g : Fin n → M' := fun i => e (f (Pi.single i 1))
  have h' : (Fintype.linearCombination N' g).comp c' = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have hx : f (c (e.symm x)) = e.symm x := LinearMap.congr_fun hc _
    have hsum : f (c (e.symm x)) = ∑ i, c (e.symm x) i • f (Pi.single i 1) := by
      simp only [← map_smul, ← map_sum]
      congr 1
      exact pi_eq_sum_univ' _
    calc Fintype.linearCombination N' g (c' x)
        = ∑ i, e (c (e.symm x) i : M) * g i := by
          simp [Fintype.linearCombination_apply, Subalgebra.smul_def, c', E]
      _ = e (f (c (e.symm x))) := by simp [hsum, Subalgebra.smul_def, g]
      _ = x := by rw [hx, e.apply_symm_apply]
  have hs : Function.Surjective (Fintype.linearCombination N' g) :=
    fun x => ⟨c' x, LinearMap.congr_fun h' x⟩
  exact ⟨Module.Finite.of_surjective _ hs, Module.Projective.of_split c' _ h'⟩

end Subfactor

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- When the Jones index of `N` in `M` is finite, `M` is a finitely generated projective left
module over the subalgebra of its elements that lie in `N`. -/
theorem finite_and_projective_comap_of_jonesIndex_ne_top {N M : VonNeumannAlgebra H}
    (hNM : N ≤ M) (h : jonesIndex N M ≠ ⊤) :
    Module.Finite (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) M.toSubalgebra ∧
      Module.Projective (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) M.toSubalgebra := by
  simp only [jonesIndex, ne_eq, iInf_eq_top, not_forall] at h
  obtain ⟨n, b, f, τ, ⟨hb, hfN, hfa, hfl, hsum⟩, -⟩ := h
  set S := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra
  let c : M.toSubalgebra →ₗ[S] Fin n → S :=
    { toFun := fun x i => ⟨⟨f i x, hNM (hfN i x x.2)⟩, hfN i x x.2⟩
      map_add' := fun x y => funext fun i => Subtype.ext (Subtype.ext (hfa i x x.2 y y.2))
      map_smul' := fun a x => funext fun i => Subtype.ext (Subtype.ext (hfl i _ a.2 x x.2)) }
  let g : Fin n → M.toSubalgebra := fun i => ⟨b i, hb i⟩
  have h' : (Fintype.linearCombination S g).comp c = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simpa [Fintype.linearCombination_apply, Subalgebra.smul_def, c, g] using hsum x x.2
  have hs : Function.Surjective (Fintype.linearCombination S g) :=
    fun x => ⟨c x, LinearMap.congr_fun h' x⟩
  exact ⟨Module.Finite.of_surjective _ hs, Module.Projective.of_split c _ h'⟩

end VonNeumannAlgebra
