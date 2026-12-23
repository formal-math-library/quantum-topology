/-
The homology of a free complex with one arrow.
-/
import Canon.Grid.MinusHomology
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Complexes with one arrow

An endomorphism of the free module on a set `G` that sends one generator `x` to a multiple `p · y`
of another and kills all others has the homology of a direct sum: a copy of the ring for every other
generator and one copy of the ring modulo `p`.

## Main results

* `MixedLemmas.KnotFloer.nonempty_endHomology_equiv_of_single`: this homology.
* `MixedLemmas.KnotFloer.nonempty_endHomology_zero_equiv`: the homology of the zero map.
-/

namespace MixedLemmas.KnotFloer

variable {R G : Type*} [CommRing R]

/-- The homology of the zero map of a module is the module. -/
theorem nonempty_endHomology_zero_equiv {V : Type*} [AddCommGroup V] [Module R V] :
    Nonempty (Grid.endHomology (0 : V →ₗ[R] V) ≃ₗ[R] V) := by
  refine ⟨(Submodule.quotEquivOfEqBot _ ?_).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)⟩
  rw [LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]

variable {x y : G} {p : R} {δ : (G →₀ R) →ₗ[R] (G →₀ R)}

/-- An endomorphism with one arrow `x ↦ p · y` on all elements. -/
theorem apply_eq_of_single (hx : δ (Finsupp.single x 1) = Finsupp.single y p)
    (h0 : ∀ t, t ≠ x → δ (Finsupp.single t 1) = 0) (c : G →₀ R) :
    δ c = Finsupp.single y (c x * p) := by
  have key : δ = (Finsupp.lsingle y ∘ₗ LinearMap.mulRight R p) ∘ₗ Finsupp.lapply x := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    by_cases ht : t = x
    · subst ht
      simp [hx]
    · simp [h0 t ht, Finsupp.single_eq_of_ne (Ne.symm ht)]
  simpa using LinearMap.congr_fun key c

/-- **The homology of a complex with one arrow** `x ↦ p · y`, the scalar `p` not being a zero
divisor: a free summand for every generator off the arrow, and the ring modulo `p`. -/
theorem nonempty_endHomology_equiv_of_single [IsDomain R] (hxy : x ≠ y) (hp : p ≠ 0)
    (hx : δ (Finsupp.single x 1) = Finsupp.single y p)
    (h0 : ∀ t, t ≠ x → δ (Finsupp.single t 1) = 0) :
    Nonempty (Grid.endHomology δ ≃ₗ[R]
      ({t // t ≠ x ∧ t ≠ y} →₀ R) × (R ⧸ Ideal.span {p})) := by
  classical
  have hδ := apply_eq_of_single hx h0
  have hker : ∀ c, c ∈ LinearMap.ker δ ↔ c x = 0 := fun c => by
    rw [LinearMap.mem_ker, hδ, Finsupp.single_eq_zero, mul_eq_zero, or_iff_left hp]
  let f : ↥(LinearMap.ker δ) →ₗ[R] ({t // t ≠ x ∧ t ≠ y} →₀ R) × (R ⧸ Ideal.span {p}) :=
    ((Finsupp.lsubtypeDomain {t | t ≠ x ∧ t ≠ y}).prod
      ((Ideal.span {p}).mkQ ∘ₗ Finsupp.lapply y)) ∘ₗ (LinearMap.ker δ).subtype
  have hf : Function.Surjective f := by
    rintro ⟨e, r⟩
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ r
    have hex : e.extendDomain x = 0 := by simp [Finsupp.extendDomain]
    have hey : e.extendDomain y = 0 := by simp [Finsupp.extendDomain]
    refine ⟨⟨e.extendDomain + Finsupp.single y r, (hker _).2 ?_⟩, Prod.ext ?_ ?_⟩
    · simp [hex, hxy]
    · refine Finsupp.ext fun t => ?_
      have he : e.extendDomain t.1 = e t :=
        DFunLike.congr_fun (Finsupp.subtypeDomain_extendDomain e) t
      exact (congrArg₂ (· + ·) he (Finsupp.single_eq_of_ne t.2.2)).trans (add_zero _)
    · simp [f, hey]
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (f.quotKerEquivOfSurjective hf)⟩
  ext ⟨c, hc⟩
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  constructor
  · rintro ⟨e, he⟩
    obtain rfl : Finsupp.single y (e x * p) = c := (hδ e).symm.trans he
    refine Prod.ext (Finsupp.ext fun t => Finsupp.single_eq_of_ne t.2.2) ?_
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    simpa using Ideal.mul_mem_left _ (e x) (Ideal.mem_span_singleton_self p)
  · intro h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd h))
    refine ⟨Finsupp.single x r, (hδ _).trans (Finsupp.ext fun t => ?_)⟩
    by_cases hty : t = y
    · subst hty
      simpa using hr
    · by_cases htx : t = x
      · subst htx
        simpa [Finsupp.single_eq_of_ne hty] using ((hker c).1 hc).symm
      · exact (Finsupp.single_eq_of_ne hty).trans
          (DFunLike.congr_fun (congrArg Prod.fst h) ⟨t, htx, hty⟩).symm

end MixedLemmas.KnotFloer
