import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Henselian
import Mathlib.RingTheory.Localization.Away.Lemmas

/-!
# Finite algebras over strictly Henselian local rings

A local ring which is finite over a strictly Henselian local ring is strictly Henselian.
-/

universe u v

open IsLocalRing Polynomial

namespace StatementNotions

namespace IsIdempotentElem

variable {S : Type v} [CommRing S] {e : S} {q : Ideal S}

/-- If an idempotent `e` lies outside exactly one maximal ideal `q`, then `q` is the preimage of
every maximal ideal of the quotient by `1 - e`. -/
theorem comap_mk_eq (huniq : ∀ Q : Ideal S, Q.IsMaximal → e ∉ Q → Q = q)
    (Q : Ideal (S ⧸ Ideal.span {1 - e})) (hQ : Q.IsMaximal) :
    Q.comap (Ideal.Quotient.mk _) = q := by
  have hQ' := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (K := Q)
  refine huniq _ hQ' fun h => hQ'.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have h' : 1 - e ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {1 - e})) := by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
    exact Q.zero_mem
  simpa using add_mem h' h

/-- If an idempotent `e` lies outside exactly one maximal ideal, then the quotient by `1 - e` is a
local ring. -/
theorem isLocalRing_quotient (he : IsIdempotentElem e) (hq : q.IsMaximal) (heq : e ∉ q)
    (huniq : ∀ Q : Ideal S, Q.IsMaximal → e ∉ Q → Q = q) :
    IsLocalRing (S ⧸ Ideal.span {1 - e}) := by
  have hle : Ideal.span {1 - e} ≤ q := by
    rw [Ideal.span_singleton_le_iff_mem]
    refine (hq.isPrime.mem_or_mem ?_).resolve_left heq
    rw [mul_sub, mul_one, he.eq, sub_self]
    exact q.zero_mem
  have : Nontrivial (S ⧸ Ideal.span {1 - e}) :=
    Ideal.Quotient.nontrivial_iff.2 fun h => hq.ne_top (top_le_iff.1 (h ▸ hle))
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal (S ⧸ Ideal.span {1 - e})
  exact .of_unique_max_ideal ⟨Q, hQ, fun Q' hQ' => Ideal.comap_injective_of_surjective _
    Ideal.Quotient.mk_surjective ((comap_mk_eq huniq Q' hQ').trans (comap_mk_eq huniq Q hQ).symm)⟩

end IsIdempotentElem

/-- Let `f` be a monic polynomial over a local ring with a simple root in the residue field. If an
idempotent of `E[X]/(f)` isolates the maximal ideal of this root, then the root lifts. -/
theorem IsLocalRing.exists_isRoot_of_isIdempotentElem {E : Type v} [CommRing E] [IsLocalRing E]
    {f : E[X]} (hf : f.Monic) {a₀ : E} (h₁ : f.eval a₀ ∈ maximalIdeal E)
    (h₂ : IsUnit (f.derivative.eval a₀)) {e : AdjoinRoot f} (he : IsIdempotentElem e)
    {q : Ideal (AdjoinRoot f)} (hq : q.IsMaximal) (hqa : AdjoinRoot.root f - AdjoinRoot.of f a₀ ∈ q)
    (heq : e ∉ q) (huniq : ∀ Q : Ideal (AdjoinRoot f), Q.IsMaximal → e ∉ Q → Q = q) :
    ∃ a : E, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal E := by
  have := IsIdempotentElem.isLocalRing_quotient he hq heq huniq
  let T := AdjoinRoot f ⧸ Ideal.span {1 - e}
  have : Module.Free E (AdjoinRoot f) := hf.free_adjoinRoot
  have : Module.Finite E (AdjoinRoot f) := hf.finite_adjoinRoot
  have : Module.Finite E T := .trans (AdjoinRoot f) T
  have : IsLocalization.Away e T := IsLocalization.Away.quotient_of_isIdempotentElem he
  have : Module.Flat (AdjoinRoot f) T := IsLocalization.flat T (.powers e)
  have : Module.Flat E T := .trans E (AdjoinRoot f) T
  have hT : (maximalIdeal T).LiesOver (maximalIdeal E) :=
    ⟨(eq_maximalIdeal (inferInstanceAs ((maximalIdeal T).under E).IsMaximal)).symm⟩
  have := HasEtaleSections.faithfullyFlat_of_liesOver E (maximalIdeal T)
  let x : T := algebraMap (AdjoinRoot f) T (AdjoinRoot.root f)
  have hmk (p : E[X]) : algebraMap (AdjoinRoot f) T (AdjoinRoot.mk f p) = aeval x p := by
    rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
  have hxa : x - algebraMap E T a₀ ∈ maximalIdeal T := by
    rw [← IsIdempotentElem.comap_mk_eq huniq (maximalIdeal T) inferInstance] at hqa
    rw [Ideal.mem_comap, map_sub] at hqa
    exact hqa
  have hxa' : x - algebraMap E T a₀ ∈ (maximalIdeal E).map (algebraMap E T) := by
    obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add (f.map (algebraMap E T))
      (algebraMap E T a₀) (x - algebraMap E T a₀)
    rw [add_sub_cancel, derivative_map, eval_map_algebraMap, eval_map_algebraMap,
      eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval,
      aeval_algebraMap_apply_eq_algebraMap_eval, ← hmk, AdjoinRoot.mk_self, map_zero] at hc
    have hu : IsUnit (c * (x - algebraMap E T a₀) + algebraMap E T (f.derivative.eval a₀)) := by
      rw [← notMem_maximalIdeal]
      intro h
      exact (mem_maximalIdeal _).1 ((Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ c hxa)).1 h)
        (h₂.map (algebraMap E T))
    rw [← Ideal.unit_mul_mem_iff_mem _ hu]
    have h : (c * (x - algebraMap E T a₀) + algebraMap E T (f.derivative.eval a₀)) *
        (x - algebraMap E T a₀) = -algebraMap E T (f.eval a₀) := by
      linear_combination hc
    rw [h, neg_mem_iff]
    exact Ideal.mem_map_of_mem _ h₁
  have hsurj : Function.Surjective (algebraMap E T) := by
    have htop : (⊤ : Submodule E T) ≤ (Algebra.linearMap E T).range := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (Module.finite_def.1 inferInstance)
        (maximalIdeal_le_jacobson ⊥) fun t _ => ?_
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
      have hd := sub_dvd_eval_sub x (algebraMap E T a₀) (p.map (algebraMap E T))
      rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval,
        ← hmk] at hd
      rw [Ideal.smul_top_eq_map]
      refine Submodule.mem_sup.2 ⟨algebraMap E T (p.eval a₀), ⟨_, rfl⟩, _,
        Ideal.mem_of_dvd _ hd hxa', add_sub_cancel _ _⟩
    exact fun t => htop (Submodule.mem_top (x := t))
  obtain ⟨a, ha⟩ := hsurj x
  refine ⟨a, FaithfulSMul.algebraMap_injective E T ?_, ?_⟩
  · rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval, ha, ← hmk, AdjoinRoot.mk_self,
      map_zero]
  · rw [(maximalIdeal T).over_def (maximalIdeal E), Ideal.mem_comap, map_sub, ha]
    exact hxa

namespace HasEtaleSections

variable (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C]

/-- A local ring which is finite over a local ring with étale sections is strictly Henselian. -/
theorem strictlyHenselianLocalRing_of_finite (E : Type v) [CommRing E] [IsLocalRing E] [Algebra C E]
    [Module.Finite C E] : StrictlyHenselianLocalRing E where
  is_henselian f hf a₀ h₁ h₂ := by
    have := hf.finite_adjoinRoot
    have : Module.Finite C (AdjoinRoot f) := .trans E (AdjoinRoot f)
    obtain ⟨n, e, he, h⟩ := exists_completeOrthogonalIdempotents C (AdjoinRoot f)
    let φ : AdjoinRoot f →+* ResidueField E := AdjoinRoot.lift (residue E) (residue E a₀) (by
      rw [eval₂_at_apply]
      exact (residue_eq_zero_iff _).2 h₁)
    have hφ (a : E) : φ (AdjoinRoot.of f a) = residue E a := AdjoinRoot.lift_of _
    have hq : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ fun a => by
      obtain ⟨a, rfl⟩ := residue_surjective a
      exact ⟨_, hφ a⟩
    obtain ⟨i, hi⟩ : ∃ i, e i ∉ RingHom.ker φ := by
      by_contra! hall
      exact hq.ne_top ((Ideal.eq_top_iff_one _).2 (he.complete ▸ sum_mem fun i _ => hall i))
    refine IsLocalRing.exists_isRoot_of_isIdempotentElem hf h₁ h₂ (he.idem i) hq ?_ hi
      fun Q hQ hQi => h i _ _ hQ hq hQi hi
    rw [RingHom.mem_ker, map_sub, hφ, AdjoinRoot.lift_root, sub_self]
  isSepClosed_residueField := by
    have := strictlyHenselianLocalRing C
    have : (maximalIdeal E).LiesOver (maximalIdeal C) :=
      ⟨(eq_maximalIdeal (inferInstanceAs ((maximalIdeal E).under C).IsMaximal)).symm⟩
    have : IsLocalHom (algebraMap C E) := ⟨fun a ha => by
      by_contra h
      have h' : a ∈ maximalIdeal C := h
      rw [(maximalIdeal E).over_def (maximalIdeal C), Ideal.mem_comap] at h'
      exact h' ha⟩
    exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField C)

end HasEtaleSections

end StatementNotions
