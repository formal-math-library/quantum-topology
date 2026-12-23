import Canon.Lemmas.RingTheory.Flat.CountablyPresented
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Stability
import Mathlib.Data.Finsupp.Encodable

/-!
# Descendability of faithfully flat maps of finite presentation

Let `B` be a faithfully flat finitely presented `A`-algebra and `Q = B ⧸ A`. Then `Q` is flat and
countably presented, so `Q ⊗ Q` has projective dimension at most one. Hence `Q ⊗ Q ⟶ A[2]`
vanishes in the derived category: the square of the fibre of `A ⟶ B` maps to `A` by zero, which
says that `A ⟶ B` is descendable.

* `Module.FaithfullyFlat.flat_quotient_range`: `B ⧸ A` is flat.
* `Module.IsCountablyPresented`: countably many generators and relations.
* `Module.FaithfullyFlat.hasProjectiveDimensionLE_one_quotient_tensor`: the bound.
-/

universe u v

open TensorProduct CategoryTheory

namespace Module

/-- A module is countably presented if it has countably many generators with a countably
generated module of relations. -/
def IsCountablyPresented (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    Prop :=
  ∃ (ι : Type u) (π : (ι →₀ R) →ₗ[R] M), Countable ι ∧ Function.Surjective π ∧
    ∃ s : Set (ι →₀ R), s.Countable ∧ Submodule.span R s = LinearMap.ker π

namespace IsCountablyPresented

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {N : Type*}
  [AddCommGroup N] [Module R N]

/-- The quotient by a countably generated submodule is countably presented. -/
theorem quotient (hM : IsCountablyPresented R M) {p : Submodule R M} {t : Set M}
    (ht : t.Countable) (hp : Submodule.span R t = p) : IsCountablyPresented R (M ⧸ p) := by
  obtain ⟨ι, π, hι, hπ, s, hs, hker⟩ := hM
  refine ⟨ι, p.mkQ ∘ₗ π, hι, (p.mkQ_surjective).comp hπ,
    s ∪ Function.surjInv hπ '' t, hs.union (ht.image _), ?_⟩
  have himage : Submodule.map π (Submodule.span R (Function.surjInv hπ '' t)) = p := by
    rw [Submodule.map_span, ← Set.image_comp, ← hp]
    simp [Function.surjInv_eq hπ]
  rw [Submodule.span_union, hker, LinearMap.ker_comp, Submodule.ker_mkQ, ← himage,
    Submodule.comap_map_eq, sup_comm]

/-- The tensor product of two countably presented modules is countably presented. -/
theorem tensorProduct (hM : IsCountablyPresented R M) (hN : IsCountablyPresented R N) :
    IsCountablyPresented R (M ⊗[R] N) := by
  classical
  obtain ⟨ι, π, hι, hπ, s, hs, hker⟩ := hM
  obtain ⟨κ, ρ, hκ, hρ, t, ht, hker'⟩ := hN
  let e : (ι × κ →₀ R) ≃ₗ[R] (ι →₀ R) ⊗[R] (κ →₀ R) := (finsuppTensorFinsupp' R ι κ).symm
  let bι : ι → ι →₀ R := fun i => Finsupp.single i 1
  let bκ : κ → κ →₀ R := fun j => Finsupp.single j 1
  let S : Set ((ι →₀ R) ⊗[R] (κ →₀ R)) :=
    Set.image2 (· ⊗ₜ ·) s (Set.range bκ) ∪ Set.image2 (· ⊗ₜ ·) (Set.range bι) t
  have hb : ∀ (α : Type u), Submodule.span R (Set.range fun i : α => Finsupp.single i (1 : R)) = ⊤ :=
    fun α => by simpa using (Finsupp.basisSingleOne (R := R) (ι := α)).span_eq
  have hS : Submodule.span R S = LinearMap.ker (TensorProduct.map π ρ) := by
    have hρ' : Function.Exact (LinearMap.ker ρ).subtype ρ := LinearMap.exact_subtype_ker_map ρ
    have hπ' : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
    rw [TensorProduct.map_ker (M := LinearMap.ker π) (M' := LinearMap.ker ρ) hπ' hπ hρ' hρ,
      LinearMap.lTensor_def, LinearMap.rTensor_def, TensorProduct.range_map, TensorProduct.range_map,
      LinearMap.range_id, LinearMap.range_id, Submodule.range_subtype,
      Submodule.range_subtype, ← hker, ← hker', ← hb ι, ← hb κ, Submodule.map₂_span_span,
      Submodule.map₂_span_span, ← Submodule.span_union, Set.union_comm]
    rfl
  refine ⟨ι × κ, TensorProduct.map π ρ ∘ₗ e, inferInstance,
    (TensorProduct.map_surjective hπ hρ).comp e.surjective, e.symm '' S, ?_, ?_⟩
  · exact ((hs.image2 (Set.countable_range _) _).union
      ((Set.countable_range _).image2 ht _)).image _
  · rw [show (e.symm '' S) = e.symm.toLinearMap '' S from rfl, ← Submodule.map_span, hS,
      LinearMap.ker_comp]
    exact Submodule.map_equiv_eq_comap_symm _ _

/-- A finitely presented algebra is countably presented as a module. -/
theorem of_finitePresentation {S : Type v} [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] : IsCountablyPresented R S := by
  obtain ⟨n, f, hf, G, hG⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let b := MvPolynomial.basisMonomials (Fin n) R
  let e : (ULift.{u} (Fin n →₀ ℕ) →₀ R) ≃ₗ[R] MvPolynomial (Fin n) R :=
    (Finsupp.domLCongr Equiv.ulift).trans b.repr.symm
  refine ⟨_, f.toLinearMap ∘ₗ e, inferInstance, hf.comp e.surjective,
    e.symm '' Set.image2 (· * ·) (Set.range b) (G : Set (MvPolynomial (Fin n) R)),
    ((Set.countable_range _).image2 G.finite_toSet.countable _).image _, ?_⟩
  have hker : Submodule.span R (Set.image2 (· * ·) (Set.range b) (G : Set _)) =
      LinearMap.ker f.toLinearMap := by
    have hb : Submodule.span R (Set.range b) = ⊤ := b.span_eq
    refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
    · rintro _ ⟨m, -, g, hg, rfl⟩
      have hfg : f g = 0 := (RingHom.mem_ker (f := f)).1 (hG ▸ Ideal.subset_span hg)
      simp [hfg]
    · have hx' : x ∈ Ideal.span (G : Set (MvPolynomial (Fin n) R)) := hG ▸ hx
      rw [Set.image2_mul, ← Submodule.span_mul_span, hb]
      clear hx
      induction hx' using Submodule.span_induction with
      | mem g hg =>
        have h : (1 : MvPolynomial (Fin n) R) * g ∈ (⊤ : Submodule R (MvPolynomial (Fin n) R)) *
            Submodule.span R (G : Set (MvPolynomial (Fin n) R)) :=
          Submodule.mul_mem_mul Submodule.mem_top (Submodule.subset_span hg)
        rwa [one_mul] at h
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul r x _ hx =>
        have h : r * x ∈ (⊤ : Submodule R (MvPolynomial (Fin n) R)) * (⊤ *
            Submodule.span R (G : Set (MvPolynomial (Fin n) R))) :=
          Submodule.mul_mem_mul Submodule.mem_top hx
        rw [← mul_assoc] at h
        exact SetLike.le_def.1 (mul_le_mul_left le_top _) h
  rw [show ∀ T, (e.symm '' T) = e.symm.toLinearMap '' T from fun _ => rfl,
    ← Submodule.map_span, hker, LinearMap.ker_comp]
  exact Submodule.map_equiv_eq_comap_symm _ _

/-- A countably presented flat module has projective dimension at most one. -/
theorem hasProjectiveDimensionLE_one {M : Type u} [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hM : IsCountablyPresented R M) : HasProjectiveDimensionLE (ModuleCat.of R M) 1 := by
  obtain ⟨ι, π, hι, hπ, s, hs, hker⟩ := hM
  obtain ⟨g, hg⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty 0 s)
  exact Module.Flat.hasProjectiveDimensionLE_one_of_countable hπ g
    (by rw [← hg, Submodule.span_insert_zero, hker])

end IsCountablyPresented

namespace FaithfullyFlat

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B]

/-- For a faithfully flat algebra `B`, the quotient `B ⧸ A` is flat: `A` is pure in `B`. -/
theorem flat_quotient_range :
    Module.Flat A (B ⧸ LinearMap.range (Algebra.linearMap A B)) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ h hh
  set p := LinearMap.range (Algebra.linearMap A B)
  have hone : ∀ {L : Type (max u v)} [AddCommGroup L] [Module A L] (z : B ⊗[A] L),
      p.mkQ.rTensor L z = 0 → ∃ l, z = (1 : B) ⊗ₜ l := by
    intro L _ _ z hz
    obtain ⟨w, rfl⟩ := ((rTensor_exact L (LinearMap.exact_subtype_mkQ p)
      p.mkQ_surjective) z).1 hz
    clear hz
    induction w with
    | zero => exact ⟨0, by simp⟩
    | tmul b l =>
      obtain ⟨a, ha⟩ := b.2
      exact ⟨a • l, by simp [← ha, Algebra.algebraMap_eq_smul_one, smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨l, hl⟩ := hx
      obtain ⟨m, hm⟩ := hy
      exact ⟨l + m, by simp [map_add, hl, hm, tmul_add]⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N p.mkQ_surjective x
  have hcomm : p.mkQ.rTensor P (h.lTensor B y) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      LinearMap.comp_apply, hx]
  obtain ⟨q, hq⟩ := hone _ hcomm
  obtain ⟨n, rfl⟩ : q ∈ LinearMap.range h := by
    rw [← Submodule.Quotient.mk_eq_zero]
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B)
    simp only [TensorProduct.mk_apply, tmul_zero]
    rw [← Submodule.mkQ_apply, ← LinearMap.lTensor_tmul, ← hq, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, (LinearMap.exact_map_mkQ_range h).linearMap_comp_eq_zero,
      LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hy : y = (1 : B) ⊗ₜ n :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := B) h hh
      (hq.trans (LinearMap.lTensor_tmul B h 1 n).symm)
  rw [hy, LinearMap.rTensor_tmul, show p.mkQ 1 = 0 from
    (Submodule.Quotient.mk_eq_zero _).2 ⟨1, (algebraMap A B).map_one⟩, zero_tmul]

/-- For `B` faithfully flat of finite presentation over `A`, the tensor square of `B ⧸ A` has
projective dimension at most one. -/
theorem hasProjectiveDimensionLE_one_quotient_tensor (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B] :
    HasProjectiveDimensionLE (ModuleCat.of A
      ((B ⧸ LinearMap.range (Algebra.linearMap A B)) ⊗[A]
        (B ⧸ LinearMap.range (Algebra.linearMap A B)))) 1 := by
  have := flat_quotient_range A B
  have hQ : IsCountablyPresented A (B ⧸ LinearMap.range (Algebra.linearMap A B)) :=
    (IsCountablyPresented.of_finitePresentation (R := A) (S := B)).quotient
      (Set.countable_singleton (1 : B))
      (by rw [← Submodule.one_eq_span, Submodule.one_eq_range])
  exact (hQ.tensorProduct hQ).hasProjectiveDimensionLE_one

end FaithfullyFlat

end Module
