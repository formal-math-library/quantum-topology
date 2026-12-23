/-
Stable tame isomorphisms as chains of elementary isomorphisms.
-/
import Canon.Lemmas.NgDGA.IntegerTame

/-!
# Chains of elementary isomorphisms

A tame isomorphism of differential graded algebras is a composite of elementary isomorphisms, each
from one algebra to the next. Two algebras are stable tame isomorphic when after finitely many
stabilisations of each there are such isomorphisms.

* `KnotContact.isTameIsomorphism_iff_chain`, `KnotContact.intTame_iff_chain`: **tame isomorphism by
  elementary isomorphisms.**
* `KnotContact.isStableTameIsomorphic_iff_chain`: **stable tame isomorphism by elementary
  isomorphisms.**
-/

open NgDGA

namespace KnotContact

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- An elementary isomorphism is tame. -/
theorem IsElementaryIsomorphism.intTame {deg : X → ℤ} {deg' : Y → ℤ}
    {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y}
    {E : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} (h : IsElementaryIsomorphism deg deg' D D' E) :
    IntTame deg D deg' D' := by
  obtain ⟨⟨σ, x, u, v, hσ, hv, hv', hx, hy⟩, hE⟩ := h
  refine ⟨σ, hσ, [E.comp (rename R σ.symm)], ?_, fun p => by simp [hE]⟩
  rintro _ (_ | ⟨_, ⟨⟩⟩)
  exact ⟨σ x, u, v, hσ x ▸ hv, hv', by simp [hx], fun y hne => by
    simp [hy (σ.symm y) fun h => hne (by simp [← h])]⟩

/-- Elementary automorphisms with the generators renamed. -/
theorem IsElementaryComposite.conj {M : Type*} [AddCommMonoid M] {deg : X → M} {deg' : Y → M}
    {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (h : IsElementaryComposite deg D D' G) {σ : X ≃ Y} (hσ : ∀ x, deg' (σ x) = deg x) :
    IsElementaryComposite deg' ((rename R σ).toLinearMap ∘ₗ D ∘ₗ (rename R σ.symm).toLinearMap)
      ((rename R σ).toLinearMap ∘ₗ D' ∘ₗ (rename R σ.symm).toLinearMap)
      (((rename R σ).comp G).comp (rename R σ.symm)) := by
  let f (s : (FreeAlgebra R X →ₗ[R] FreeAlgebra R X) × (FreeAlgebra R X →ₐ[R] FreeAlgebra R X)) :
      (FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y) × (FreeAlgebra R Y →ₐ[R] FreeAlgebra R Y) :=
    ((rename R σ).toLinearMap ∘ₗ s.1 ∘ₗ (rename R σ.symm).toLinearMap,
      ((rename R σ).comp s.2).comp (rename R σ.symm))
  have h1 : f (D, 1) = ((f (D, 1)).1, 1) := Prod.ext rfl (AlgHom.ext fun p => by simp [f])
  unfold IsElementaryComposite at h ⊢
  refine h1 ▸ h.lift f fun s t ⟨E, ⟨⟨x, u, v, hv, hv', hx, hy⟩, hE⟩, he⟩ =>
    ⟨((rename R σ).comp E).comp (rename R σ.symm), ⟨⟨σ x, u, rename R σ v, ?_,
      rename_mem_adjoin (fun y hy => by simpa using hy) hv', by simp [hx], fun y hne => by
        simp [hy (σ.symm y) fun h => hne (by simp [← h])]⟩, fun p => by simp [f, hE]⟩,
      AlgHom.ext fun p => by simp [f, he]⟩
  rw [hσ]
  exact map_mem_homog (fun y => by simpa [hσ] using ι_mem_homog (R := R) deg' (σ y)) hv

/-- A tame isomorphism followed by an elementary isomorphism is tame. -/
theorem IsTameIsomorphism.comp_elementary {M Z : Type*} [AddCommMonoid M] {deg : X → M}
    {deg' : Y → M} {deg'' : Z → M} {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} {D'' : FreeAlgebra R Z →ₗ[R] FreeAlgebra R Z}
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} {E : FreeAlgebra R Y →ₐ[R] FreeAlgebra R Z}
    (h : IsTameIsomorphism deg deg' D D' F) (hE : IsElementaryIsomorphism deg' deg'' D' D'' E) :
    IsTameIsomorphism deg deg'' D D'' (E.comp F) := by
  obtain ⟨σ, D₀, G, hσ, h₀, hG, rfl⟩ := h
  obtain ⟨⟨τ, y, u, v, hτ, hv, hv', hy, hz⟩, hE⟩ := hE
  have hst : (FreeAlgebra.lift R fun x => FreeAlgebra.ι R ((σ.trans τ) x)) =
      (rename R τ).comp (FreeAlgebra.lift R fun x => FreeAlgebra.ι R (σ x)) := by ext; simp
  refine ⟨σ.trans τ, _, (E.comp (rename R τ.symm)) * ((rename R τ).comp G).comp (rename R τ.symm),
    fun x => by simp [hτ, hσ], fun p => ?_, (hG.conj hτ).tail ⟨E.comp (rename R τ.symm),
      ⟨⟨τ y, u, v, by rwa [hτ], hv', by simp [hy], fun z hne => ?_⟩, fun p => ?_⟩, rfl⟩, ?_⟩
  · rw [hst]
    simp [h₀]
  · simp [hz (τ.symm z) fun h => hne (by simp [← h])]
  · simp [hE]
  · rw [hst]
    exact AlgHom.ext fun p => by simp

/-- **Tame isomorphisms are the composites of elementary isomorphisms**, for algebras with at least
one generator: an elementary isomorphism to the generators of the target is followed by finitely
many elementary isomorphisms between algebras on these. -/
theorem isTameIsomorphism_iff_chain [Nonempty X] {M : Type*} [AddCommMonoid M] {deg : X → M}
    {deg' : Y → M} {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X}
    {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} :
    IsTameIsomorphism deg deg' D D' F ↔ ∃ D₀ E, IsElementaryIsomorphism deg deg' D D₀ E ∧
      Relation.ReflTransGen (fun s t : (FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y) ×
          (FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) =>
        ∃ E', IsElementaryIsomorphism deg' deg' s.1 t.1 E' ∧ t.2 = E'.comp s.2)
          (D₀, E) (D', F) := by
  constructor
  · rintro ⟨σ, D₀, G, hσ, h₀, hG, rfl⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨D₀, _, ⟨⟨σ, x, 1, 0, hσ, zero_mem _, zero_mem _, by simp, fun y _ => by simp⟩, h₀⟩, ?_⟩
    exact Relation.ReflTransGen.lift
      (fun s : (FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y) × (FreeAlgebra R Y →ₐ[R] FreeAlgebra R Y) =>
        (s.1, s.2.comp (FreeAlgebra.lift R fun x => FreeAlgebra.ι R (σ x))))
      (fun s t ⟨E, ⟨⟨y, u, v, hv, hv', hy, hz⟩, hE⟩, h⟩ =>
        ⟨E, ⟨⟨Equiv.refl Y, y, u, v, fun _ => rfl, hv, hv', hy, hz⟩, hE⟩,
          congrArg (AlgHom.comp · _) h⟩) _ _ hG
  · rintro ⟨D₀, E, hE, h⟩
    have hι : FreeAlgebra.lift R (fun x => FreeAlgebra.ι R (Equiv.refl X x)) = AlgHom.id R _ := by
      ext; simp
    have hid : IsTameIsomorphism deg deg D D (AlgHom.id R _) :=
      ⟨Equiv.refl X, D, 1, fun _ => rfl, fun p => by rw [hι]; rfl, .refl, by rw [hι]; rfl⟩
    suffices ∀ s, Relation.ReflTransGen (fun s t : (FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y) ×
        (FreeAlgebra R X →ₐ[R] FreeAlgebra R Y) =>
      ∃ E', IsElementaryIsomorphism deg' deg' s.1 t.1 E' ∧ t.2 = E'.comp s.2) (D₀, E) s →
        IsTameIsomorphism deg deg' D s.1 s.2 from this _ h
    intro s hs
    induction hs with
    | refl => exact hid.comp_elementary hE
    | tail _ hE ih =>
      obtain ⟨E', hE', h⟩ := hE
      exact h ▸ ih.comp_elementary hE'

/-- **Tame isomorphism by elementary isomorphisms**: between algebras with at least one generator,
tame isomorphisms are the composites of elementary isomorphisms. -/
theorem intTame_iff_chain [Nonempty X] {deg : X → ℤ} {deg' : Y → ℤ}
    {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y} :
    IntTame deg D deg' D' ↔ ∃ D₀, (∃ E, IsElementaryIsomorphism deg deg' D D₀ E) ∧
      Relation.ReflTransGen (fun D₁ D₂ => ∃ E, IsElementaryIsomorphism deg' deg' D₁ D₂ E)
        D₀ D' := by
  constructor
  · intro h
    obtain ⟨F, σ, D₀, G, hσ, h₀, hG, -⟩ := intTame_iff.1 h
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨D₀, ⟨_, ⟨σ, x, 1, 0, hσ, zero_mem _, zero_mem _, by simp, fun y _ => by simp⟩, h₀⟩,
      Relation.ReflTransGen.lift Prod.fst (fun s t ⟨E, hE, _⟩ => ?_) _ _ hG⟩
    obtain ⟨⟨y, u, v, hv, hv', hy, hz⟩, hE⟩ := hE
    exact ⟨E, ⟨Equiv.refl Y, y, u, v, fun _ => rfl, hv, hv', hy, hz⟩, hE⟩
  · rintro ⟨D₀, ⟨E, hE⟩, h⟩
    induction h with
    | refl => exact hE.intTame
    | tail _ h ih => exact ih.trans h.choose_spec.intTame

/-- **Stable tame isomorphism by elementary isomorphisms**: after finitely many stabilisations of
each of the two algebras, finitely many elementary isomorphisms lead from the one to the other. -/
theorem isStableTameIsomorphic_iff_chain {deg : X → ℕ} {d : X → FreeAlgebra R X} {deg' : Y → ℕ}
    {d' : Y → FreeAlgebra R Y} : IsStableTameIsomorphic deg d deg' d' ↔
      ∃ (m m' : ℕ) (k : Fin m → ℤ) (k' : Fin m' → ℤ)
        (D : FreeAlgebra R (Y ⊕ (Fin m' ⊕ Fin m')) →ₗ[R] FreeAlgebra R (Y ⊕ (Fin m' ⊕ Fin m'))),
        (∃ E, IsElementaryIsomorphism (stabilisationDegree deg k) (stabilisationDegree deg' k')
          (stabilisation deg d k) D E) ∧
        Relation.ReflTransGen (fun D₁ D₂ => ∃ E, IsElementaryIsomorphism
          (stabilisationDegree deg' k') (stabilisationDegree deg' k') D₁ D₂ E) D
            (stabilisation deg' d' k') := by
  constructor
  · intro h
    obtain ⟨m, m', k, k', h⟩ := isStableTameIsomorphic_iff.1 h
    let j : Fin 1 → ℤ := 0
    refine ⟨m + 1, m' + 1, Sum.elim k j ∘ finSumFinEquiv.symm, Sum.elim k' j ∘ finSumFinEquiv.symm,
      intTame_iff_chain.1 ?_⟩
    rw [stabilisation_eq_intDer, stabilisation_eq_intDer]
    exact (intTame_stab_congr _ _).symm.trans ((intTame_stab_stab k j).symm.trans
      ((h.stab j).trans ((intTame_stab_stab k' j).trans (intTame_stab_congr _ _))))
  · rintro ⟨m, m', k, k', D, ⟨E, hE⟩, h⟩
    refine isStableTameIsomorphic_iff.2 ⟨m, m', k, k', ?_⟩
    rw [← stabilisation_eq_intDer, ← stabilisation_eq_intDer]
    have : Nonempty (X ⊕ (Fin m ⊕ Fin m)) := ⟨hE.1.choose_spec.choose⟩
    exact intTame_iff_chain.2 ⟨D, ⟨E, hE⟩, h⟩

end KnotContact
