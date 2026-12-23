/-
The classes of the forms of diagrams and the weight system they define.
-/
import Canon.Lemmas.RozanskyWitten.Symmetry
import Canon.Lemmas.RozanskyWitten.ConnectionExistence

/-!
# Existence of the weight system

* `RozanskyWitten.exists_symmetricRepresentative`: a symmetric representative of `Θ`.
* `RozanskyWitten.exists_class_weightForm`: the form of a diagram has a class.
* `RozanskyWitten.class_weightForm_unique`: the class depends only on the isomorphism class of the
  diagram.
* `RozanskyWitten.exists_linearMap_of_ihx`: with IHX the classes made of a closed symmetric slot are
  the values of a linear map.
* `RozanskyWitten.exists_isWeightSystem_of_ihx`: with IHX for a symmetric representative, the
  classes define a weight system.
-/

open scoped ContDiff Manifold DirectSum
open Manifold Manifold.DolbeaultCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Φ Φ' : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3}

/-- On a compact manifold `Θ` has a representative with symmetric slots. -/
theorem exists_symmetricRepresentative [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ) :
    ∃ Γ, IsConnectionOneZero Γ ∧ IsSymmetricSlot (slotOfForm (thetaForm σ Γ)) := by
  obtain ⟨Γ, hΓ⟩ := exists_isConnectionOneZero (E := Coord m) (X := X)
  exact exists_symmetric_representative hσ hΓ

/-- On a compact manifold `Θ` has a representative. -/
theorem exists_isThetaRepresentative [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ) : ∃ Φ, IsThetaRepresentative σ Φ := by
  obtain ⟨Γ, hΓ⟩ := exists_isConnectionOneZero (E := Coord m) (X := X)
  exact ⟨_, isThetaRepresentative_thetaForm hσ hΓ⟩

section Ordered

variable {k : ℕ} {H : Type*} [Fintype H] [DecidableEq H] (e : Fin (3 * k) × Fin 2 ≃ H)
  (s : Fin (2 * k) × Fin 3 ≃ H)

omit [Fintype H] [DecidableEq H] in
theorem bijective_slots :
    Function.Bijective fun i : Σ _ : Fin (2 * k), Fin 3 => s (i.1, i.2) :=
  s.bijective.comp (Equiv.sigmaEquivProd _ _).bijective

/-- The signed contraction of a closed slot has a class. -/
theorem exists_class_orderedField (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) 3} (hφ : IsClosedSlot φ) :
    ∃ a, IsClassOf (orderedField σ φ e s) a := by
  obtain ⟨a, ha⟩ := exists_class
    (contractField_mem_antilinearForms (r := fun _ => 3) (s := fun i t => s (i, t)) hσ e.bijective
      (bijective_slots s) fun _ => hφ)
    (dolbeault_contractField (r := fun _ => 3) (s := fun i t => s (i, t)) hσ e.bijective
      (bijective_slots s) fun _ => hφ)
  exact ⟨_, ha.smul _⟩

/-- The signed contractions of two representatives have one class. -/
theorem class_orderedField_eq (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (h : IsThetaRepresentative σ Φ) (h' : IsThetaRepresentative σ Φ')
    {a a' : DolbeaultCohomology (Coord m) X (2 * k)}
    (ha : IsClassOf (orderedField σ (slotOfForm Φ) e s) a)
    (ha' : IsClassOf (orderedField σ (slotOfForm Φ') e s) a') : a = a' := by
  obtain ⟨ψ, hψ, hd⟩ := h'.exists_primitive hσ h
  refine (ha.eq_iff ha').2 ?_
  rw [orderedField, orderedField, ← smul_sub]
  exact Submodule.smul_mem _ _ (contractField_sub_mem_exact hσ e.bijective (bijective_slots s)
    (h'.isClosedSlot hσ) (h.isClosedSlot hσ) hψ hd)

end Ordered

variable {k : ℕ} {D D' : Jacobi.Diagram (Fin (2 * k)) Empty}

/-- The form of a diagram has a class. -/
theorem exists_class_weightForm (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (h : IsThetaRepresentative σ Φ) (c : Choices D) :
    ∃ a, IsClassOf (weightForm σ Φ D c) a := by
  rw [weightForm_eq_orderedField]
  exact exists_class_orderedField c.edge c.vertexSlot hσ (h.isClosedSlot hσ)

/-- The class of the form is the same for all representatives, all orderings and all diagrams
isomorphic with their cyclic orders, if `Θ` has a symmetric representative. -/
theorem class_weightForm_unique_of_symmetric (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m} (hΓ : IsConnectionOneZero Γ)
    (hsym : IsSymmetricSlot (slotOfForm (thetaForm σ Γ))) (hD : D.IsIsomorphicTo D')
    (h : IsThetaRepresentative σ Φ) (h' : IsThetaRepresentative σ Φ') (c : Choices D)
    (c' : Choices D') {a a' : DolbeaultCohomology (Coord m) X (2 * k)}
    (ha : IsClassOf (weightForm σ Φ D c) a) (ha' : IsClassOf (weightForm σ Φ' D' c') a') :
    a = a' := by
  have hs := isThetaRepresentative_thetaForm hσ hΓ
  rw [weightForm_eq_orderedField] at ha ha'
  obtain ⟨b, hb⟩ := exists_class_orderedField c.edge c.vertexSlot hσ (hs.isClosedSlot hσ)
  refine (class_orderedField_eq _ _ hσ h hs ha hb).trans
    (class_orderedField_eq _ _ hσ hs h' ?_ ha')
  rwa [orderedField_eq_of_iso _ hsym hD c c']

/-- The class of the form is the same for all representatives, all orderings and all diagrams
isomorphic with their cyclic orders. -/
theorem class_weightForm_unique [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ) (hD : D.IsIsomorphicTo D')
    (h : IsThetaRepresentative σ Φ) (h' : IsThetaRepresentative σ Φ') (c : Choices D)
    (c' : Choices D') {a a' : DolbeaultCohomology (Coord m) X (2 * k)}
    (ha : IsClassOf (weightForm σ Φ D c) a) (ha' : IsClassOf (weightForm σ Φ' D' c') a') :
    a = a' := by
  obtain ⟨Γ, hΓ, hsym⟩ := exists_symmetricRepresentative (σ := σ) hσ
  exact class_weightForm_unique_of_symmetric hσ hΓ hsym hD h h' c c' ha ha'

/-- Renaming the vertices of a diagram gives an isomorphic one. -/
theorem isIsomorphicTo_relabel {V W : Type*} (D : Jacobi.Diagram V Empty) (e : V ≃ W) :
    D.IsIsomorphicTo (D.relabel e) := by
  refine ⟨e, fun _ => 0, fun x => ?_⟩
  rcases x with ⟨v, i⟩ | x
  · simp only [Sum.map_inl, add_zero, Jacobi.Diagram.relabel_pair_inl]
    rcases D.pair (Sum.inl (v, i)) with y | y
    · rfl
    · exact y.elim
  · exact x.elim

/-- With IHX for a closed symmetric slot, the classes of its signed contractions are the values of a
linear map on the space of diagrams. -/
theorem exists_linearMap_of_ihx (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) 3} (hφ : IsClosedSlot φ)
    (hsym : IsSymmetricSlot φ)
    (hihx : ∀ {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty) {v w : Fin (2 * k)}, v ≠ w →
      D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → ∀ (c : Choices D)
        (c' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))))
        (c'' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))),
      orderedField σ φ c.edge c.vertexSlot - orderedField σ φ c'.edge c'.vertexSlot -
        orderedField σ φ c''.edge c''.vertexSlot ∈ dolbeaultExactForms (Coord m) X (2 * k)) :
    ∃ W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord m) X (2 * k),
      ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) a,
        IsClassOf (orderedField σ φ c.edge c.vertexSlot) a →
          W (Jacobi.Space.of ℂ (2 * k) D) = DirectSum.lof ℂ ℕ _ k a := by
  let V := ⨁ k : ℕ, DolbeaultCohomology (Coord m) X (2 * k)
  let ι := DirectSum.lof ℂ ℕ (fun k : ℕ => DolbeaultCohomology (Coord m) X (2 * k))
  have hc : ∀ {k : ℕ} {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D),
      ∃ a, IsClassOf (orderedField σ φ c.edge c.vertexSlot) a := fun c =>
    exists_class_orderedField c.edge c.vertexSlot hσ hφ
  have key : ∀ n (D : Jacobi.Diagram (Fin n) Empty), ∃ b : V, ∀ k (h : n = 2 * k)
      (c : Choices (h ▸ D)) a, IsClassOf (orderedField σ φ c.edge c.vertexSlot) a → b = ι k a := by
    intro n D
    obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
    obtain ⟨c⟩ := nonempty_choices D
    obtain ⟨a, ha⟩ := hc c
    refine ⟨ι k a, fun k' h c' a' ha' => ?_⟩
    obtain rfl : k = k' := by omega
    rw [orderedField_eq_of_iso _ hsym (isIsomorphicTo_refl D) c c'] at ha'
    rw [(ha.eq_iff ha').2 (by rw [sub_self]; exact Submodule.zero_mem _)]
  choose f hf using key
  have spec : ∀ k (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) a,
      IsClassOf (orderedField σ φ c.edge c.vertexSlot) a → f (2 * k) D = ι k a :=
    fun k D c a ha => hf _ D k rfl c a ha
  refine ⟨Jacobi.Space.lift f (fun n D e => ?_) (fun n D v i j hij => ?_)
    (fun n D v w hvw h => ?_), fun k D c a ha =>
      (Jacobi.Space.lift_of f _ _ _ _ D).trans (spec k D c a ha)⟩
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
    obtain ⟨c⟩ := nonempty_choices D
    obtain ⟨c'⟩ := nonempty_choices (D.relabel e)
    obtain ⟨a, ha⟩ := hc c
    rw [spec k D c a ha, spec k _ c' a]
    rwa [orderedField_eq_of_iso _ hsym (isIsomorphicTo_relabel D e) c c']
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
    obtain ⟨c⟩ := nonempty_choices D
    obtain ⟨c'⟩ := nonempty_choices (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))
    obtain ⟨a, ha⟩ := hc c
    rw [spec k D c a ha, spec k _ c' ((-1 : ℂ) • a) ?_, neg_one_smul, map_neg]
    rw [orderedField_swap_slots _ hsym v hij c c', ← neg_one_smul ℂ]
    exact ha.smul _
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 (even_vertices D)
    obtain ⟨c⟩ := nonempty_choices D
    obtain ⟨c'⟩ := nonempty_choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1))))
    obtain ⟨c''⟩ := nonempty_choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))
    obtain ⟨a, ha⟩ := hc c
    obtain ⟨a', ha'⟩ := hc c'
    obtain ⟨a'', ha''⟩ := hc c''
    rw [spec k D c a ha, spec k _ c' a' ha', spec k _ c'' a'' ha'', ← map_add]
    congr 1
    refine (ha.eq_iff (ha'.add ha'')).2 ?_
    rw [← sub_sub]
    exact hihx D hvw h c c' c''

/-- With IHX for a symmetric representative, the classes of the forms of diagrams define a weight
system.  The manifold need not be compact. -/
theorem exists_isWeightSystem_of_symmetric (hσ : IsNondegenerateHolomorphicTwoForm σ)
    {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m} (hΓ : IsConnectionOneZero Γ)
    (hsym : IsSymmetricSlot (slotOfForm (thetaForm σ Γ)))
    (hihx : ∀ {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty) {v w : Fin (2 * k)}, v ≠ w →
      D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → ∀ (c : Choices D)
        (c' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))))
        (c'' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))),
      orderedField σ (slotOfForm (thetaForm σ Γ)) c.edge c.vertexSlot -
          orderedField σ (slotOfForm (thetaForm σ Γ)) c'.edge c'.vertexSlot -
          orderedField σ (slotOfForm (thetaForm σ Γ)) c''.edge c''.vertexSlot ∈
        dolbeaultExactForms (Coord m) X (2 * k)) :
    ∃ W, IsWeightSystem σ W := by
  have hs := isThetaRepresentative_thetaForm hσ hΓ
  obtain ⟨W, hW⟩ := exists_linearMap_of_ihx hσ (hs.isClosedSlot hσ) hsym hihx
  refine ⟨W, fun k D Φ c hΦ => ?_⟩
  obtain ⟨a, ha⟩ := exists_class_weightForm hσ hΦ c
  obtain ⟨b, hb⟩ := exists_class_orderedField c.edge c.vertexSlot hσ (hs.isClosedSlot hσ)
  refine ⟨a, ha, ?_⟩
  rw [weightForm_eq_orderedField] at ha
  rw [class_orderedField_eq _ _ hσ hΦ hs ha hb]
  exact hW k D c b hb

/-- On a compact manifold, with IHX for every symmetric representative, the classes of the forms of
diagrams define a weight system. -/
theorem exists_isWeightSystem_of_ihx [T2Space X] [CompactSpace X]
    (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hihx : ∀ Γ, IsConnectionOneZero Γ → IsSymmetricSlot (slotOfForm (thetaForm σ Γ)) →
      ∀ {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty) {v w : Fin (2 * k)}, v ≠ w →
      D.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) → ∀ (c : Choices D)
        (c' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))))
        (c'' : Choices (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2))))),
      orderedField σ (slotOfForm (thetaForm σ Γ)) c.edge c.vertexSlot -
          orderedField σ (slotOfForm (thetaForm σ Γ)) c'.edge c'.vertexSlot -
          orderedField σ (slotOfForm (thetaForm σ Γ)) c''.edge c''.vertexSlot ∈
        dolbeaultExactForms (Coord m) X (2 * k)) :
    ∃ W, IsWeightSystem σ W := by
  obtain ⟨Γ, hΓ, hsym⟩ := exists_symmetricRepresentative (σ := σ) hσ
  exact exists_isWeightSystem_of_symmetric hσ hΓ hsym (hihx Γ hΓ hsym)

end RozanskyWitten

end
