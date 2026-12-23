import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# Invertible modules descend to subrings

An invertible module over a ring `A` with two generating families is the base change of an
invertible module over any subring that contains finitely many elements of `A`; the descended
module contains both families and each generates it.

## Main results

* `Module.Invertible.exists_descend`: descent to subrings with enough elements.
* `Module.Invertible.injective_of_semilinear`: semilinear maps with spanning image over an
  injective map of rings are injective.
-/

universe u

open TensorProduct

namespace Module.Invertible

variable {A : Type u} [CommRing A] {N : Type u} [AddCommGroup N] [Module A N]

/-- Forms and elements of an invertible module can be exchanged. -/
theorem apply_smul_eq_swap [Module.Invertible A N] (φ : Module.Dual A N) (x y : N) :
    φ x • y = φ y • x := by
  simpa using congrArg (TensorProduct.lid A N)
    (congrArg (φ.rTensor N) (Module.Invertible.tmul_comm (R := A) (m₁ := x) (m₂ := y)))

/-- A semilinear map of invertible modules with spanning image over an injective map of rings is
injective. -/
theorem injective_of_semilinear {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] [Module.Invertible R M] [Module.Invertible A N] {σ : R →+* A}
    (hσ : Function.Injective σ) (f : M →+ N) (hf : ∀ r x, f (r • x) = σ r • f x)
    (hspan : Submodule.span A (Set.range f) = ⊤) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  have h0 : ∀ φ : Module.Dual R M, φ x = 0 := fun φ => hσ <| by
    rw [map_zero]
    have hz : ∀ y : M, σ (φ x) • f y = 0 := fun y => by
      rw [← hf, apply_smul_eq_swap φ x y, hf, hx, smul_zero]
    have hall : ∀ n : N, σ (φ x) • n = 0 := fun n => by
      have hn : n ∈ Submodule.span A (Set.range f) := hspan ▸ Submodule.mem_top
      induction hn using Submodule.span_induction with
      | mem n hn => obtain ⟨y, rfl⟩ := hn; exact hz y
      | zero => exact smul_zero _
      | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
      | smul a b _ hb => rw [smul_comm, hb, smul_zero]
    obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := A) (M := N)).2 1
    have hc : ∀ t, σ (φ x) * contractLeft A N t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul ψ n => rw [contractLeft_apply, ← smul_eq_mul, ← map_smul, hall, map_zero]
      | add a b ha hb => rw [map_add, mul_add, ha, hb, add_zero]
    simpa [ht] using hc t
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := R) (M := M)).2 1
  have hc : ∀ t, contractLeft R M t • x = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul ψ y => rw [contractLeft_apply, apply_smul_eq_swap ψ y x, h0, zero_smul]
    | add a b ha hb => rw [map_add, add_smul, ha, hb, add_zero]
  simpa [ht] using hc t

/-- **An invertible module descends to subrings with enough elements**, with two generating
families generating the descended module. -/
theorem exists_descend [Module.Invertible A N] (T U : Finset N)
    (hT : Submodule.span A (T : Set N) = ⊤) (hU : Submodule.span A (U : Set N) = ⊤) :
    ∃ s : Finset A, ∀ {R : Type u} [CommRing R] (g : R →+* A), Function.Injective g →
      (s : Set A) ⊆ Set.range g →
      ∃ (N' : Type u) (_ : AddCommGroup N') (_ : Module R N') (f : N' →+ N),
        Module.Invertible R N' ∧ (∀ r x, f (r • x) = g r • f x) ∧ Function.Injective f ∧
        (T : Set N) ⊆ Set.range f ∧ (U : Set N) ⊆ Set.range f ∧
        Submodule.span R (f ⁻¹' (T : Set N)) = ⊤ ∧ Submodule.span R (f ⁻¹' (U : Set N)) = ⊤ := by
  classical
  -- forms that give the coordinates in `T`
  obtain ⟨c, hc⟩ := Module.projective_lifting_property
    (Fintype.linearCombination A (fun t : T => (t : N))) LinearMap.id (LinearMap.range_eq_top.1 <|
      (Fintype.range_linearCombination A fun t : T => (t : N)).trans (by
        rw [← hT]; congr 1; exact Subtype.range_val))
  let φ : T → Module.Dual A N := fun t => LinearMap.proj t ∘ₗ c
  have hdual : ∀ x : N, ∑ t : T, φ t x • (t : N) = x := fun x => by
    simpa [φ, Fintype.linearCombination_apply] using LinearMap.congr_fun hc x
  -- the values of the forms generate the ring
  let I : Ideal A := Ideal.span (Set.range fun p : T × T => φ p.1 p.2)
  have hI : ∀ (ψ : Module.Dual A N) (x : N), ψ x ∈ I := fun ψ x => by
    rw [← hdual x, map_sum]
    refine Ideal.sum_mem _ fun t _ => ?_
    rw [map_smul, smul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← hdual (t : N), map_sum]
    exact Ideal.sum_mem _ fun t' _ => by
      rw [map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(t', t), rfl⟩)
  have h1 : (1 : A) ∈ I := by
    obtain ⟨w, hw⟩ := (Module.Invertible.bijective (R := A) (M := N)).2 1
    rw [← hw]
    clear hw
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul ψ x => exact hI ψ x
    | add a b ha hb => rw [map_add]; exact I.add_mem ha hb
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
  have hb : ∀ t : T, ∃ b : U → A, ∑ u : U, b u • (u : N) = (t : N) := fun t =>
    Submodule.mem_span_range_iff_exists_fun A |>.1 (by
      rw [Subtype.range_val]; exact hU ▸ Submodule.mem_top)
  choose b hb using hb
  refine ⟨Finset.univ.image (fun p : T × T => φ p.1 p.2) ∪ Finset.univ.image a ∪
    Finset.univ.image (fun p : T × U => φ p.1 p.2) ∪
    Finset.univ.image (fun p : T × U => b p.1 p.2), fun {R} _ g hg hs => ?_⟩
  simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.union_subset_iff] at hs
  obtain ⟨⟨⟨hsφ, hsa⟩, hsU⟩, hsb⟩ := hs
  let _ : Module R N := Module.compHom N g
  let S : Submodule R N := Submodule.span R (T : Set N)
  have hφS : ∀ (t : T), ∀ x ∈ S, φ t x ∈ Set.range g := fun t x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hsφ ⟨(t, ⟨x, hx⟩), rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨r', hr'⟩ := hy
      exact ⟨r + r', by rw [map_add, map_add, hr, hr']⟩
    | smul r x _ hx =>
      obtain ⟨r', hr'⟩ := hx
      exact ⟨r * r', by rw [map_mul, hr', ← smul_eq_mul, ← map_smul]; rfl⟩
  choose ψ₀ hψ₀ using fun (t : T) (x : S) => hφS t x.1 x.2
  let ψ : T → Module.Dual R S := fun t =>
    { toFun := ψ₀ t
      map_add' := fun x y => hg (by rw [map_add, hψ₀, hψ₀, hψ₀]; exact map_add _ _ _)
      map_smul' := fun r x => hg (by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hψ₀, hψ₀, ← smul_eq_mul, ← map_smul]; rfl) }
  have hψ : ∀ t (x : S), g (ψ t x) = φ t x := hψ₀
  have hTS : ∀ t : T, (t : N) ∈ S := fun t => Submodule.subset_span t.2
  have hUS : ∀ u : U, (u : N) ∈ S := fun u => by
    rw [← hdual (u : N)]
    refine Submodule.sum_mem _ fun t _ => ?_
    obtain ⟨r, hr⟩ := hsU ⟨(t, u), rfl⟩
    rw [show φ t (u : N) = g r from hr.symm]
    exact S.smul_mem r (hTS t)
  choose a₀ ha₀ using fun p : T × T => hsa ⟨p, rfl⟩
  have hsum : ∑ p : T × T, a₀ p • ψ p.1 ⟨p.2, hTS p.2⟩ = 1 := hg (by
    rw [map_sum, map_one, ← ha]
    exact Finset.sum_congr rfl fun p _ => by rw [smul_eq_mul, map_mul, ha₀, hψ])
  have hψswap : ∀ (t : T) (x y : S), ψ t x • y = ψ t y • x := fun t x y => Subtype.ext (by
    change g (ψ t x) • (y : N) = g (ψ t y) • (x : N)
    rw [hψ, hψ]
    exact apply_smul_eq_swap _ _ _)
  let z : Module.Dual R S ⊗[R] S := ∑ p : T × T, a₀ p • ψ p.1 ⊗ₜ ⟨p.2, hTS p.2⟩
  have hz : contractLeft R S z = 1 := by simp [z, contractLeft_apply, ← hsum]
  have key : ∀ w, w = contractLeft R S w • z := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul θ y =>
      rw [contractLeft_apply, Finset.smul_sum]
      conv_lhs => rw [← one_smul R (θ ⊗ₜ[R] y), ← hsum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ => ?_
      have e : ψ p.1 y • θ = θ y • ψ p.1 := LinearMap.ext fun x => by
        have h := congrArg θ (hψswap p.1 y x)
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
        rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, h, mul_comm]
      rw [smul_eq_mul, mul_smul, smul_comm (θ y) (a₀ p),
        show ψ p.1 ⟨p.2, hTS p.2⟩ • θ ⊗ₜ[R] y = θ ⊗ₜ (ψ p.1 ⟨p.2, hTS p.2⟩ • y) from
          (tmul_smul _ _ _).symm, hψswap p.1 _ y, tmul_smul, smul_tmul', e, ← smul_tmul']
    | add v w hv hw => rw [map_add, add_smul, ← hv, ← hw]
  have hinv : Module.Invertible R S := ⟨⟨fun v w h => by rw [key v, key w, h],
    fun r => ⟨r • z, by rw [map_smul, hz, smul_eq_mul, mul_one]⟩⟩⟩
  refine ⟨S, inferInstance, inferInstance, S.subtype.toAddMonoidHom, hinv, fun r x => rfl,
    Subtype.val_injective, fun x hx => ⟨⟨x, hTS ⟨x, hx⟩⟩, rfl⟩,
    fun x hx => ⟨⟨x, hUS ⟨x, hx⟩⟩, rfl⟩, Submodule.span_span_coe_preimage, ?_⟩
  refine top_unique fun x _ => ?_
  have hle : S ≤ (Submodule.span R (Subtype.val ⁻¹' (U : Set N) : Set S)).map S.subtype := by
    refine Submodule.span_le.2 fun t ht => ?_
    change t ∈ (Submodule.span R (Subtype.val ⁻¹' (U : Set N) : Set S)).map S.subtype
    rw [show t = _ from (hb ⟨t, ht⟩).symm]
    refine Submodule.sum_mem _ fun u _ => ?_
    obtain ⟨r, hr⟩ := hsb ⟨(⟨t, ht⟩, u), rfl⟩
    rw [show b ⟨t, ht⟩ u = g r from hr.symm]
    exact ((Submodule.span R (Subtype.val ⁻¹' (U : Set N) : Set S)).map S.subtype).smul_mem r
      ⟨⟨u, hUS u⟩, Submodule.subset_span u.2, rfl⟩
  obtain ⟨y, hy, e⟩ := hle x.2
  obtain rfl : y = x := Subtype.ext e
  exact hy

end Module.Invertible
