import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StrataFunctor

/-!
# Extensions from open cells in triangulated subcategories

The extension of a constant sheaf on a closed stratum from the open cell of a further crossing is an
extension of constant sheaves on closed strata. So it lies in every triangulated subcategory that
contains these.

## Main results

* `WebsterWilliamson.prop_foldr_extension`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson Pretriangulated

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} {O : Type} [CommRing O]
  {P : ObjectProperty (Plus (WeilSheaf (braidStack w k) F O))} [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]

/-- A triangulated subcategory contains the extension of an object from an open substack, if it
contains the object and its restriction to the complement, after a triangulated functor. -/
theorem prop_obj_extension {S : QuotientStack k} {U : OpenPart S} {D : Type*} [Category* D]
    [HasShift D ℤ] [Preadditive D] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {P : ObjectProperty D} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (G : Plus (WeilSheaf S F O) ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] {s : Bool}
    {K : Plus (WeilSheaf S F O)} (h : P (G.obj K)) (h' : P (G.obj ((closedPart F O U s).obj K))) :
    P (G.obj ((extension F O U s).obj K)) := by
  cases s
  · obtain ⟨δ, hδ⟩ := (isLocalisation_extension (extensionByZeroAdjunction F O U)
      (restrictionAdjunction F O U)).1 K
    exact P.ext_of_isTriangulatedClosed₁ _ (G.map_distinguished _ hδ) h h'
  · obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (extensionByZeroAdjunction F O U)
      (restrictionAdjunction F O U)).1 K
    exact P.ext_of_isTriangulatedClosed₃ _ (G.map_distinguished _ hδ) h' h

variable [IsAlgClosed F] [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- A triangulated subcategory that contains the constant sheaves on the closed strata contains
their extensions from the open cells of further crossings. -/
theorem prop_foldr_extension (h : ∀ (S : Finset (Fin w.length)) (u : Oˣ),
      P ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
        (braidStack.letter w k '' S)))) (s : Fin w.length → Bool) {L : List (Fin w.length)}
    (hL : L.Nodup) (u : Oˣ) {S : Finset (Fin w.length)} (hS : ∀ a ∈ L, a ∉ S) :
    P (L.foldr (fun a ↦ (extension F O (braidStack.letter w k a).openPart (s a)).obj)
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
        (braidStack.letter w k '' S)))) := by
  induction L using List.reverseRecOn generalizing u S with
  | nil => exact h S u
  | append_singleton L a ih =>
    obtain ⟨hL, -, ha⟩ := List.nodup_append.1 hL
    obtain ⟨G, _, _, hG⟩ := exists_functor_foldr (H := fun K ↦ K) (fun a ↦
      exists_isTriangulated_extension F O (braidStack.letter w k a).openPart (s a)) L
        ⟨𝟭 _, inferInstance, inferInstance, fun _ ↦ rfl⟩
    have hS' (b) (hb : b ∈ L) : b ∉ insert a S := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨ha b hb a (by simp), hS b (by simp [hb])⟩
    have h₀ (v : Oˣ) {T : Finset (Fin w.length)} (hT : ∀ b ∈ L, b ∉ T) := hG _ ▸ ih hL v hT
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, ← hG]
    refine prop_obj_extension G (h₀ u fun b hb ↦ hS b (by simp [hb])) ?_
    cases s a
    · obtain ⟨e⟩ := nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ O) (scalarAut _ u)
        (braidStack.letter w k '' S) (braidStack.letter w k a) 0
      rw [← Set.image_insert_eq, ← Finset.coe_insert] at e
      exact P.prop_of_iso (G.mapIso ((shiftFunctorZero _ ℤ).symm.app _ ≪≫ e.symm ≪≫
        (closedPart F O (braidStack.letter w k a).openPart false).mapIso
          ((shiftFunctorZero _ ℤ).app _))) (h₀ u hS')
    · let q : Oˣ := Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit
      obtain ⟨e⟩ := nonempty_closedPart_locallyConstantSheaf_iso w F ℓ (k := k) (u := u)
        (v := q * u) (by simp [q]) (hS a (by simp))
      exact P.prop_of_iso (G.mapIso e ≪≫ (G.commShiftIso (-2 : ℤ)).app _).symm
        (P.le_shift (-2) _ (h₀ _ hS'))

end WebsterWilliamson
