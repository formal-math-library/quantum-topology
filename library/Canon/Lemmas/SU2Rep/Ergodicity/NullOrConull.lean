/-
Sets of classes invariant under the squared automorphisms are null or conull.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.FlowInvariance
import Canon.Lemmas.SU2Rep.Ergodicity.MixingTransitive

/-!
# Ergodicity on the representations of a surface group

A measurable set of classes of representations of a surface group in `SU(2)` that is invariant
under the squares of all automorphisms is invariant up to null sets under the twist flows; these
join any two irreducible classes by moves that are smooth with smooth inverses, so the set is null
or conull.

## Main results

* `SU2Rep.IsStandardGenerators.null_or_conull_of_forall_mulAut_sq`
-/

open Matrix MeasureTheory Set WittenVolume
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- A map of classes carries every family with smooth entries to such a family. -/
def PreservesSmoothFamilies (n : ℕ) (Φ : RepSpace Γ → RepSpace Γ) : Prop :=
  ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ),
    (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun w => (ρ w γ).1 p q) V) →
      ∃ σ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ,
        (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun w => (σ w γ).1 p q) V) ∧
          ∀ w ∈ V, RepSpace.mk (σ w) = Φ (RepSpace.mk (ρ w))

/-- Composites preserve smooth families. -/
theorem PreservesSmoothFamilies.comp {n : ℕ} {Φ Ψ : RepSpace Γ → RepSpace Γ}
    (hΦ : PreservesSmoothFamilies n Φ) (hΨ : PreservesSmoothFamilies n Ψ) :
    PreservesSmoothFamilies n (Ψ ∘ Φ) := fun V ρ hρ => by
  obtain ⟨σ, hσ, hσΦ⟩ := hΦ V ρ hρ
  obtain ⟨τ, hτ, hτΨ⟩ := hΨ V σ hσ
  exact ⟨τ, hτ, fun w hw => by rw [hτΨ w hw, hσΦ w hw]; rfl⟩

/-- A map that preserves smooth families lifts to smooth families everywhere. -/
theorem PreservesSmoothFamilies.liftsSmoothly {n : ℕ} {Φ : RepSpace Γ → RepSpace Γ}
    (hΦ : PreservesSmoothFamilies n Φ) : LiftsSmoothly n univ Φ := fun c z hz _ => by
  obtain ⟨σ, hσ, hσΦ⟩ := hΦ c.V c.σ c.contDiffOn
  exact ⟨c.V, σ, c.isOpen_V, hz, hσ, hσΦ⟩

/-- A twist flow at a given time preserves smooth families. -/
theorem IsStandardGenerators.preservesSmoothFamilies_twistClass (hab : IsStandardGenerators a b)
    (n : ℕ) (T : TwistCurve g) (t : ℝ) : PreservesSmoothFamilies n (hab.twistClass T t) :=
  fun _ ρ hρ => ⟨fun w => hab.twistHom T t (ρ w),
    hab.contDiffOn_twistHom T contDiffOn_const hρ, fun _ _ => rfl⟩

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

/-- Joined tuples are joined by a smooth move with a smooth inverse that keeps an invariant set
up to a null set. -/
theorem IsStandardGenerators.exists_move_of_twistReach (hab : IsStandardGenerators a b) (n : ℕ)
    {A : Set (RepSpace Γ)}
    (hA : ∀ T t, hab.twistClass T t ⁻¹' A =ᵐ[liouvilleMeasure g Γ] A)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (h : TwistReach (ρ ∘ standardTuple a b) y) :
    ∃ (σ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (Φ Φ' : RepSpace Γ → RepSpace Γ),
      σ ∘ standardTuple a b = y ∧ Φ (RepSpace.mk ρ) = RepSpace.mk σ ∧ (∀ u, Φ' (Φ u) = u) ∧
      PreservesSmoothFamilies n Φ ∧ PreservesSmoothFamilies n Φ' ∧
      Measure.QuasiMeasurePreserving Φ (liouvilleMeasure g Γ) (liouvilleMeasure g Γ) ∧
      Φ ⁻¹' A =ᵐ[liouvilleMeasure g Γ] A := by
  induction h with
  | refl =>
    exact ⟨ρ, id, id, rfl, rfl, fun _ => rfl, fun _ σ hσ => ⟨σ, hσ, fun _ _ => rfl⟩,
      fun _ σ hσ => ⟨σ, hσ, fun _ _ => rfl⟩, Measure.QuasiMeasurePreserving.id _,
      Filter.EventuallyEq.rfl⟩
  | tail _ hstep ih =>
    obtain ⟨σ, Φ, Φ', rfl, hΦρ, hinv, hs, hs', hq, hAΦ⟩ := ih
    obtain ⟨T, t, rfl⟩ := hstep
    refine ⟨hab.twistHom T t σ, hab.twistClass T t ∘ Φ, Φ' ∘ hab.twistClass T (-t),
      hab.twistHom_comp T t σ, ?_, fun u => ?_,
      hs.comp (hab.preservesSmoothFamilies_twistClass n T t),
      (hab.preservesSmoothFamilies_twistClass n T (-t)).comp hs',
      (hab.quasiMeasurePreserving_twistClass T t).comp hq, (hq.preimage_ae_eq (hA T t)).trans hAΦ⟩
    · rw [Function.comp_apply, hΦρ, hab.twistClass_mk]
    · show Φ' (hab.twistClass T (-t) (hab.twistClass T t (Φ u))) = u
      rw [← hab.twistClass_add, neg_add_cancel, hab.twistClass_zero, hinv]

/-- **Ergodicity.**  A measurable set of classes invariant under the squares of all automorphisms
of a group with standard generators is null or conull for the Liouville measure. -/
theorem IsStandardGenerators.null_or_conull_of_forall_mulAut_sq (hab : IsStandardGenerators a b)
    {A : Set (RepSpace Γ)} (hA : MeasurableSet A)
    (hinv : ∀ (α : MulAut Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ),
      RepSpace.mk (ρ.comp (α * α).toMonoidHom) ∈ A ↔ RepSpace.mk ρ ∈ A) :
    liouvilleMeasure g Γ A = 0 ∨ liouvilleMeasure g Γ Aᶜ = 0 := by
  refine hab.null_or_conull_of_transitive hA hab.isOpen_irreducibleLocus
    (liouvilleMeasure_compl_irreducibleLocus g Γ) ?_
  rintro _ ⟨ρ, rfl, hρ⟩ _ ⟨σ, rfl, hσ⟩
  have hne : ∀ {τ : Γ →* specialUnitaryGroup (Fin 2) ℂ}, IsIrreducible τ →
      ∃ p q, ¬ Commute ((τ ∘ standardTuple a b) p) ((τ ∘ standardTuple a b) q) := fun hτ => by
    have e : ∀ k, ∃ p, standardTuple a b p = Sum.elim a b k := fun k => by
      rcases k with i | i
      exacts [⟨(i, 0), rfl⟩, ⟨(i, 1), rfl⟩]
    obtain ⟨k, l, h⟩ := hab.exists_not_commute hτ
    obtain ⟨p, hp⟩ := e k
    obtain ⟨q, hq⟩ := e l
    refine ⟨p, q, fun hc => h ?_⟩
    rw [← hp, ← hq]
    exact hc.eq
  obtain ⟨τ, Φ, Φ', hτ, hΦρ, hinv', hs, hs', -, hAΦ⟩ := hab.exists_move_of_twistReach (6 * g - 6)
    (hab.twistClass_preimage_ae_eq hA hinv) ρ (twistReach_of_relator_eq
      ((hab.relator_comp_eq_one ρ).trans (hab.relator_comp_eq_one σ).symm) (hne hρ) (hne hσ))
  obtain rfl := hab.hom_ext_tuple hτ
  refine ⟨univ, univ, Φ, Φ', isOpen_univ, isOpen_univ, mem_univ _, mem_univ _, hΦρ,
    fun u _ => hinv' u, hs.liftsSmoothly, hs'.liftsSmoothly, ?_⟩
  exact measure_mono_null (fun u hu => hu.2) (ae_iff.1 (Filter.eventuallyEq_set.1 hAΦ))

end SU2Rep
