/-
The specialisations of the two halves of the De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationRelation

/-!
# The halves of the form and their specialisations

* `wordRel`: the relation between two algebras that a family of pairs and the scalars generate.
* `Uq.genericE_mem_wordRel`, `Uq.genericF_mem_wordRel`: the monomials in the root vectors are
  polynomials in the `E_i`, or in the `F_i`, and specialise as such.
-/

noncomputable section

namespace QuantumGroup

open Subring

section General

variable {J k A A' : Type*} [Field k] [CharZero k] [Ring A] [Algebra (RatFunc ℚ) A] [Ring A']
  [Algebra k A']

/-- The relation between two algebras that pairs of elements and the scalars generate. -/
def wordRel (ζ : kˣ) (e : J → A) (e' : J → A') : Subring (A × A') :=
  closure (Set.range (fun i => (e i, e' i)) ∪
    (fun c : RatFunc ℚ × k => (algebraMap _ _ c.1, algebraMap _ _ c.2)) '' scalarRel k ζ)

variable {ζ : kˣ} {e : J → A} {e' : J → A'}

/-- The generators. -/
theorem mk_mem_wordRel (i : J) : (e i, e' i) ∈ wordRel ζ e e' :=
  subset_closure (Or.inl ⟨i, rfl⟩)

/-- The relation is stable. -/
theorem isStable_wordRel : IsStable (scalarRel k ζ) (wordRel ζ e e') := fun c hc p hp => by
  have h := mul_mem (subset_closure (Or.inr ⟨c, hc, rfl⟩) :
    ((algebraMap _ _ c.1, algebraMap _ _ c.2) : _ × _) ∈ wordRel ζ e e') hp
  rwa [Prod.mk_mul_mk, ← Algebra.smul_def, ← Algebra.smul_def] at h

/-- Two algebra maps that send the generators into a stable relation send all of the relation
into it. -/
theorem map_mem_of_mem_wordRel {B B' : Type*} [Ring B] [Algebra (RatFunc ℚ) B] [Ring B']
    [Algebra k B'] {Γ : Subring (B × B')} (hΓ : IsStable (scalarRel k ζ) Γ)
    (f : A →ₐ[RatFunc ℚ] B) (f' : A' →ₐ[k] B') (h : ∀ i, (f (e i), f' (e' i)) ∈ Γ) {p}
    (hp : p ∈ wordRel ζ e e') : (f p.1, f' p.2) ∈ Γ := by
  suffices h' : wordRel ζ e e' ≤ Γ.comap (f.toRingHom.prodMap f'.toRingHom) from h' hp
  refine closure_le.2 ?_
  rintro _ (⟨i, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact h i
  · have h1 := hΓ c hc 1 (one_mem Γ)
    rw [Prod.fst_one, Prod.snd_one, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one] at h1
    rwa [← f.commutes, ← f'.commutes] at h1

end General

namespace Uq

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k] [CharZero k] {C : CartanDatum I}
  {ζ : kˣ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- Every polynomial in the `E_i` with regular coefficients specialises. -/
theorem exists_mem_wordRel {x : RootLatticeUq C}
    (hx : x ∈ dckPos (scalarRange k ζ) (genericParameter ℚ) C) :
    ∃ u, (x, u) ∈ wordRel ζ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (deConciniKacSpecialization.E k C ζ) := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨_, mk_mem_wordRel i⟩
  | algebraMap r =>
    obtain ⟨_, c, hc, rfl⟩ := r
    exact ⟨_, subset_closure (Or.inr ⟨c, hc, rfl⟩)⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := hz
    exact ⟨u + v, add_mem hu hv⟩
  | mul y z _ _ hy hz =>
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := hz
    exact ⟨u * v, mul_mem hu hv⟩

variable (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ) (hw : C.IsLongestWord w)
include hC hζ hw

/-- The monomials in the root vectors are polynomials in the `E_i` and specialise as such. -/
theorem genericE_mem_wordRel (n : Fin w.length → ℕ) : (genericE C w n, specE C ζ w n) ∈
    wordRel ζ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      (deConciniKacSpecialization.E k C ζ) := by
  have h := genericE_mem_formRel hC hζ w n
  obtain ⟨-, -, ⟨-, hspan⟩, -⟩ := linearIndependent_pbwMonomial (k := RatFunc ℚ) hC
    genericParameter_pow_ne_one hw
  obtain ⟨u, hu⟩ := exists_mem_wordRel (mem_dckPos_of_mem_posPart (isFormRing_scalarRange hζ)
    (fst_mem_dckForm h) (hspan.le (Submodule.subset_span ⟨n, rfl⟩)))
  have hu' : (genericE C w n, u) ∈ formRel C ζ := map_mem_of_mem_wordRel isStable_formRel
    (AlgHom.id _ _) (AlgHom.id _ _) (fun i => subset_closure (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))) hu
  rwa [isSingleValued_specRel.eq (formRel_le_specRel h) (formRel_le_specRel hu')]

/-- Their images under the Chevalley involution are polynomials in the `F_i`. -/
theorem genericF_mem_wordRel (n : Fin w.length → ℕ) :
    (chevalleyHom _ _ _ (genericE C w n), specF C ζ w n) ∈
      wordRel ζ (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (deConciniKacSpecialization.F k C ζ) :=
  map_mem_of_mem_wordRel isStable_wordRel (chevalleyHom _ _ _) (chevalleySpec k C ζ)
    (fun i => by rw [chevalleyHom_E, chevalleySpec_E]; exact mk_mem_wordRel i)
    (genericE_mem_wordRel hC hζ hw n)

end Uq

end QuantumGroup

end
