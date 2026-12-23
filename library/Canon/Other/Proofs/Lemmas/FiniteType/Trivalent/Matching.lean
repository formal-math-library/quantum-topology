import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.Weight

/-!
# Trivalent graphs as matchings of slots

A trivalent graph with `v` vertices is a matching of the `3 v` slots at its vertices. A function
of these matchings that is unchanged by renumbering the vertices and rotating the slots, changes
sign with the cyclic order at a vertex and satisfies IHX is a linear map on trivalent graphs.

## Main definitions

* `Canon.FiniteType.matchingDiagram`: the trivalent graph of a matching.

## Main results

* `Canon.FiniteType.exists_linearMap_matchingDiagram`: the linear map with given values at the
  matchings.
* `Canon.FiniteType.degreePart_le_span_matchingDiagram`: the matchings span the degree part.
-/

namespace Canon.FiniteType

open JacobiDiagram

variable {v : ℕ}

instance isEmpty_sigma_circles_zero (k : (Skeleton.circles 0).Component → ℕ) :
    IsEmpty ((x : (Skeleton.circles 0).Component) × Fin (k x)) :=
  ⟨fun x => x.1.elim Fin.elim0 Fin.elim0⟩

/-- The trivalent graph whose edges are the pairs of a matching of slots. -/
def matchingDiagram (p : Equiv.Perm (Fin v × Fin 3)) (hp : Function.Involutive p)
    (hne : ∀ a, p a ≠ a) : JacobiDiagram (Skeleton.circles 0) Empty where
  numVertices := v
  numPoints := fun _ => 0
  numLegs := 0
  colour := Fin.elim0
  mate := Sum.map p id
  mate_involutive := by
    rintro (a | a)
    · exact congrArg Sum.inl (hp a)
    · rfl
  mate_ne := by
    rintro (a | a | j) h
    · exact hne a (Sum.inl.inj h)
    · exact isEmptyElim a
    · exact j.elim0

variable (D : JacobiDiagram (Skeleton.circles 0) Empty)

/-- A trivalent graph has no ends but its slots. -/
theorem exists_eq_inl_ends (e : D.Ends) : ∃ a, e = .inl a := by
  rcases e with a | a | j
  · exact ⟨a, rfl⟩
  · exact isEmptyElim a
  · exact (D.colour j).elim

/-- The matching of the slots of a trivalent graph. -/
noncomputable def slotMatching : Equiv.Perm (Fin D.numVertices × Fin 3) :=
  (Equiv.ofBijective Sum.inl ⟨Sum.inl_injective, fun e => by
    obtain ⟨a, rfl⟩ := exists_eq_inl_ends D e
    exact ⟨a, rfl⟩⟩).symm.permCongr (D.mate_involutive.toPerm D.mate)

theorem inl_slotMatching (a : Fin D.numVertices × Fin 3) :
    (.inl (slotMatching D a) : D.Ends) = D.mate (.inl a) := by
  rw [slotMatching, Equiv.permCongr_apply, Equiv.symm_symm]
  exact Equiv.ofBijective_apply_symm_apply Sum.inl _ _

theorem involutive_slotMatching : Function.Involutive (slotMatching D) := fun a =>
  Sum.inl_injective (β := _) (by rw [inl_slotMatching, inl_slotMatching, mate_mate])

theorem slotMatching_ne (a : Fin D.numVertices × Fin 3) : slotMatching D a ≠ a := fun h =>
  D.mate_ne (.inl a) (by rw [← inl_slotMatching, h])

/-- Rewiring by a permutation of the slots conjugates the matching. -/
theorem slotMatching_rewire {g : Equiv.Perm D.Ends} {q : Equiv.Perm (Fin D.numVertices × Fin 3)}
    (h : ∀ a, g (.inl a) = .inl (q a)) :
    slotMatching (D.rewire g) = q.permCongr (slotMatching D) := by
  refine Equiv.ext fun (a : Fin D.numVertices × Fin 3) => Sum.inl.inj
    (β := (x : _) × Fin (D.numPoints x) ⊕ Fin D.numLegs) ?_
  refine (inl_slotMatching (D.rewire g) a).trans ?_
  show g (D.mate (g.symm (.inl a))) = .inl (q (slotMatching D (q.symm a)))
  rw [show g.symm (.inl a) = .inl (q.symm a) by rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply],
    ← inl_slotMatching, h]

/-- The value at a graph with `v` vertices of a function of matchings, zero at other graphs. -/
private noncomputable def matchingValue {M : Type*} [Zero M]
    (f : Equiv.Perm (Fin v × Fin 3) → M) : M :=
  if h : D.numVertices = v then f
      (((finCongr h).prodCongr (Equiv.refl _)).permCongr (slotMatching D))
  else 0

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A function of matchings which is invariant, alternating and satisfies IHX extends linearly to
trivalent graphs. -/
theorem exists_linearMap_matchingDiagram (f : Equiv.Perm (Fin v × Fin 3) → M)
    (hrelabel : ∀ p q : Equiv.Perm (Fin v × Fin 3), Function.Involutive p → (∀ a, p a ≠ a) →
      ∀ (σ : Equiv.Perm (Fin v)) (r : Fin v → Fin 3),
        (∀ a, q (σ a.1, a.2 + r a.1) = (σ (p a).1, (p a).2 + r (p a).1)) → f q = f p)
    (hflip : ∀ p : Equiv.Perm (Fin v × Fin 3), Function.Involutive p → (∀ a, p a ≠ a) →
      ∀ w, f p + f ((Equiv.swap (w, 1) (w, 2)).permCongr p) = 0)
    (hihx : ∀ p : Equiv.Perm (Fin v × Fin 3), Function.Involutive p → (∀ a, p a ≠ a) →
      ∀ u i w j, u ≠ w → p (u, i) = (w, j) →
        ∀ c, c = Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1) →
          f p + f (c.permCongr p) + f ((c * c).permCongr p) = 0) :
    ∃ Ψ : TrivalentSpace R →ₗ[R] M,
      ∀ p hp hne, Ψ (JacobiModule.mk (matchingDiagram p hp hne) trivial) = f p := by
  refine ⟨JacobiModule.lift (fun D => matchingValue D.1 f) <|
    linearCombination_relation_eq_zero isStablePredicate_true _ ?_ ?_ ?_, fun p hp hne => ?_⟩
  · rintro ⟨D, _⟩ ⟨D', _⟩ e
    have hv : D.numVertices = D'.numVertices := by
      simpa using Fintype.card_congr e.vertexEquiv
    show matchingValue D f = matchingValue D' f
    unfold matchingValue
    by_cases h : D.numVertices = v
    · subst h
      rw [dif_pos rfl, dif_pos hv.symm]
      refine (hrelabel _ _ (involutive_slotMatching D) (slotMatching_ne D)
        (e.vertexEquiv.trans (finCongr hv.symm)) e.rotation fun a => ?_).symm
      have key : slotMatching D' (e.vertexEquiv a.1, a.2 + e.rotation a.1) =
          (e.vertexEquiv (slotMatching D a).1,
            (slotMatching D a).2 + e.rotation (slotMatching D a).1) := by
        refine Sum.inl_injective (β := _) ((inl_slotMatching D' _).trans ?_)
        have := e.mate_comm (.inl a)
        rw [← inl_slotMatching] at this
        exact this.symm
      simpa [Equiv.permCongr_apply, Equiv.prodCongr_symm] using
        congrArg ((finCongr hv.symm).prodCongr (Equiv.refl (Fin 3))) key
    · rw [dif_neg h, dif_neg (hv ▸ h)]
  · rintro ⟨D, _⟩ ⟨D', _⟩ w (rfl : D' = D.flipVertex w)
    show matchingValue D f + matchingValue (D.flipVertex w) f = 0
    unfold matchingValue
    by_cases h : D.numVertices = v
    · subst h
      have e := slotMatching_rewire D (q := Equiv.swap (w, 1) (w, 2))
        (g := Equiv.swap (vertexEnd w 1) (vertexEnd w 2)) fun a =>
            Sum.inl_injective.swap_apply _ _ _
      exact (congrArg₂ (· + ·) (dif_pos rfl) (dif_pos rfl)).trans
        ((congrArg (f (slotMatching D) + ·) (congrArg f e)).trans
          (hflip _ (involutive_slotMatching D) (slotMatching_ne D) w))
    · exact (congrArg₂ (· + ·) (dif_neg h) (dif_neg h)).trans (add_zero 0)
  · rintro ⟨D, _⟩ ⟨D₁, _⟩ ⟨D₂, _⟩ u i w j huw he (rfl : D₁ = _) (rfl : D₂ = _)
    show matchingValue D f + matchingValue (D.rewire _) f + matchingValue (D.rewire _) f = 0
    unfold matchingValue
    by_cases h : D.numVertices = v
    · subst h
      have hc : ∀ a, D.ihxCycle u i w j (.inl a) =
          .inl ((Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1)) a) := by
        intro a
        simp only [ihxCycle, vertexEnd, Equiv.Perm.mul_apply, Sum.inl_injective.swap_apply]
      have hp : slotMatching D (u, i) = (w, j) :=
        Sum.inl_injective (β := _) ((inl_slotMatching D _).trans he)
      have e₁ := slotMatching_rewire D hc
      have e₂ := slotMatching_rewire D (g := D.ihxCycle u i w j * D.ihxCycle u i w j)
        (q := (Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1)) *
          (Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1)))
        fun a => ((Equiv.Perm.mul_apply _ _ _).trans (congrArg _ (hc a))).trans (hc _)
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (dif_pos rfl) (dif_pos rfl))
        (dif_pos rfl)).trans <| (congrArg₂ (fun x y => f (slotMatching D) + x + y)
          (congrArg f e₁) (congrArg f e₂)).trans
          (hihx _ (involutive_slotMatching D) (slotMatching_ne D) u i w j huw hp _ rfl)
    · exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (dif_neg h) (dif_neg h)) (dif_neg h)).trans
        (by simp)
  · rw [JacobiModule.lift_mk]
    show matchingValue (matchingDiagram p hp hne) f = f p
    refine (dif_pos rfl).trans (congrArg f (Equiv.ext fun (a : Fin v × Fin 3) => ?_))
    exact Sum.inl.inj (inl_slotMatching (matchingDiagram p hp hne) a)

/-- The graphs of the matchings of `6 n` slots span the trivalent graphs of degree `n`. -/
theorem degreePart_le_span_matchingDiagram (n : ℕ) :
    JacobiModule.degreePart R (fun _ : JacobiDiagram (Skeleton.circles 0) Empty => True) n ≤
      Submodule.span R {x | ∃ (p : Equiv.Perm (Fin (2 * n) × Fin 3)) (hp : Function.Involutive p)
        (hne : ∀ a, p a ≠ a), x = JacobiModule.mk (matchingDiagram p hp hne) trivial} := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨D, h, hD, rfl⟩
  have hv : D.numVertices = 2 * n := by
    have h₁ := D.two_mul_degree
    have : D.numLegs = 0 := by
      by_contra h
      exact (D.colour ⟨0, Nat.pos_of_ne_zero h⟩).elim
    rw [hD, this, Finset.sum_eq_zero (fun x _ => x.elim Fin.elim0 Fin.elim0)] at h₁
    omega
  have key : ∀ k, D.numVertices = k → ∃ (p : Equiv.Perm (Fin k × Fin 3))
      (hp : Function.Involutive p) (hne : ∀ a, p a ≠ a),
        (JacobiModule.mk D h : TrivalentSpace R) =
          JacobiModule.mk (matchingDiagram p hp hne) trivial := by
    rintro _ rfl
    refine ⟨slotMatching D, involutive_slotMatching D, slotMatching_ne D,
      JacobiModule.mk_eq_of_iso _ _
        { vertexEquiv := Equiv.refl _
          rotation := 0
          numPoints_eq := funext fun x => x.elim Fin.elim0 Fin.elim0
          pointPerm := fun x => x.elim Fin.elim0 Fin.elim0
          isRenumbering := ⟨fun x => x.elim0, fun x => x.elim0⟩
          legEquiv := ⟨fun j => (D.colour j).elim, Fin.elim0, fun j => (D.colour j).elim,
            fun j => j.elim0⟩
          colour_comp := fun j => (D.colour j).elim
          mate_comm := fun e => ?_ }⟩
    obtain ⟨a, rfl⟩ := exists_eq_inl_ends D e
    rw [← inl_slotMatching]
    simp [relabelEnd, matchingDiagram]
    rfl
  exact Submodule.subset_span (key _ hv)

end Canon.FiniteType
