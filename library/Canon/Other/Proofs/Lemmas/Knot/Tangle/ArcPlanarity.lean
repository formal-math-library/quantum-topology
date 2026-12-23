import Canon.Other.Proofs.Knot.Tangle.ArcDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SurfaceCycles
import Mathlib.Data.Fintype.EquivFin

/-!
# Planarity of arc diagrams by potentials

A pairing of the marked points of an arc diagram is planar exactly when every cycle of arcs modulo
two bounds a set of faces, the latter given as a function of the marked points.
-/

namespace Canon.ArcCode

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The vertices: holes and rim with marked points. -/
private abbrev Vertex (k : Fin d → ℕ) (l : ℕ) : Type :=
  {i : Fin d // k i ≠ 0} ⊕ PLift (l ≠ 0)

/-- The vertex of a marked point. -/
private def vertexOf : Point k l → Vertex k l :=
  Sum.map (fun y => ⟨y.1, fun h => (y.2.pos.ne' h).elim⟩) fun o => ⟨o.pos.ne'⟩

private theorem vertexOf_turn (x : Point k l) : vertexOf (turn k l x) = vertexOf x := by
  rcases x with ⟨i, j⟩ | o <;> rfl

private theorem vertexOf_surjective : Surjective (vertexOf (k := k) (l := l)) := by
  rintro (⟨i, hi⟩ | ⟨hl⟩)
  · exact ⟨inl ⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩⟩, rfl⟩
  · exact ⟨inr ⟨0, Nat.pos_of_ne_zero hl.down⟩, rfl⟩

private theorem card_vertex : Fintype.card (Vertex k l) = numVertices k l := by
  rw [numVertices, Fintype.card_sum, Fintype.card_subtype]
  by_cases hl : l = 0
  · have : IsEmpty (PLift (l ≠ 0)) := ⟨fun h => h.down hl⟩
    simp [hl]
  · have : Unique (PLift (l ≠ 0)) := { default := ⟨hl⟩, uniq := fun ⟨_⟩ => rfl }
    simp [hl]

private theorem eqvGen_of_vertexOf_eq {p : Point k l → Point k l} {x y : Point k l}
    (h : vertexOf x = vertexOf y) : generatedSetoid p (turn k l) x y := by
  have key : ∀ (n : ℕ) (z : Point k l), generatedSetoid p (turn k l) z ((turn k l : Point k l → _)^[n] z) := by
    intro n
    induction n with
    | zero => exact fun z => .refl _
    | succ n ih =>
      intro z
      rw [iterate_succ_apply']
      exact .trans _ _ _ (ih z) (.rel _ _ (.inr rfl))
  rcases x with ⟨i, j⟩ | o <;> rcases y with ⟨i', j'⟩ | o' <;> simp [vertexOf] at h
  · subst h
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (finRotate (k i))^[n] j = j' := by
      refine ⟨(j' : ℕ) + (k i - j), Fin.ext ?_⟩
      have hpos := j.pos
      have step : ∀ n : ℕ, ((finRotate (k i))^[n] j : ℕ) = (j + n) % k i := by
        intro n
        induction n with
        | zero => simp [Nat.mod_eq_of_lt j.isLt]
        | succ n ih =>
          have hne : NeZero (k i) := ⟨hpos.ne'⟩
          rw [iterate_succ_apply', finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ih,
            Nat.mod_add_mod, add_assoc]
      rw [step, show (j : ℕ) + (j' + (k i - j)) = j' + k i by have := j.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j'.isLt]
    have : ((turn k l : Point k l → _)^[n]) (inl ⟨i, j⟩) = inl ⟨i, (finRotate (k i))^[n] j⟩ := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply' (f := finRotate (k i))]; rfl
    exact this ▸ key n _
  · have hne : NeZero l := ⟨o.pos.ne'⟩
    suffices ∀ (n : ℕ), generatedSetoid p (turn k l) (inr ⟨n % l, Nat.mod_lt _ o.pos⟩)
        (inr ⟨0, o.pos⟩) by
      have h₁ := this o
      have h₂ := this o'
      simp only [Nat.mod_eq_of_lt o.isLt, Nat.mod_eq_of_lt o'.isLt] at h₁ h₂
      exact .trans _ _ _ h₁ (.symm _ _ h₂)
    intro n
    induction n with
    | zero =>
      simp only [Nat.zero_mod]
      exact .refl _
    | succ n ih =>
      refine .trans _ _ _ (.rel _ _ (.inr ?_)) ih
      show inr ((finRotate l).symm _) = _
      refine congrArg inr ((finRotate l).symm_apply_eq.2 (Fin.ext ?_))
      rw [finRotate_apply, Fin.val_add, Fin.val_one']
      simp [Nat.mod_add_mod]

/-- On a planar arc diagram every cycle of arcs modulo two bounds a set of faces. -/
theorem exists_faceFunction (D : ArcCode k l) {g : Point k l → ZMod 2}
    (hg : ∀ x, g (D.arc x) = g x) (hhole : ∀ i, ∑ j, g (inl ⟨i, j⟩) = 0)
    (hrim : ∑ o, g (inr o) = 0) :
    ∃ F : Point k l → ZMod 2,
      (∀ x, F (turn k l x) = F x + g x) ∧ ∀ x, F (D.arc x) = F x + g x := by
  classical
  have hE := D.isPlanar
  rw [IsPlanarPairing, numClassesUnder_eq_card_quotient (f := fun x => turn k l (D.arc x))
      ((turn k l).injective.comp D.arc.injective) injective_id,
    numClassesUnder_eq_card_quotient D.arc.injective (turn k l).injective, ← card_vertex] at hE
  obtain ⟨f, hf⟩ := SurfaceMap.exists_faceBoundary_eq D.arc_arc D.arc_ne (turn k l).injective
    vertexOf_surjective vertexOf_turn hE hg (fun w => by
      rcases w with ⟨i, hi⟩ | h
      · rw [← hhole i, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
        simp [vertexOf]
      · rw [← hrim, Finset.sum_filter, Fintype.sum_sum_type]
        simp [vertexOf])
  refine ⟨fun x => f (Quotient.mk'' x), fun x => ?_, fun x => ?_⟩
  · rw [← hf x, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · have h : (Quotient.mk'' (turn k l (D.arc x)) :
        Quotient (generatedSetoid (turn k l ∘ D.arc) id)) = Quotient.mk'' x :=
      Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    have := hf (D.arc x)
    rw [h, hg x] at this
    rw [← this, add_comm (f (Quotient.mk'' (D.arc x))), ← add_assoc, CharTwo.add_self_eq_zero,
      zero_add]

/-- A pairing on which every cycle of arcs modulo two bounds a set of faces is planar. -/
theorem isPlanarPairing_of_faceFunction {p : Point k l → Point k l} (hp : Involutive p)
    (hne : ∀ x, p x ≠ x)
    (h : ∀ g : Point k l → ZMod 2, (∀ x, g (p x) = g x) → (∀ i, ∑ j, g (inl ⟨i, j⟩) = 0) →
      ∑ o, g (inr o) = 0 →
      ∃ F : Point k l → ZMod 2,
        (∀ x, F (turn k l x) = F x + g x) ∧ ∀ x, F (p x) = F x + g x) :
    IsPlanarPairing k l p := by
  classical
  have hE := SurfaceMap.euler_of_forall_exists_potential hp hne (turn k l).injective
    vertexOf_surjective vertexOf_turn (fun x y => eqvGen_of_vertexOf_eq) fun g hg hsum => by
      refine h g hg (fun i => ?_) ?_
      · by_cases hi : k i = 0
        · have : IsEmpty (Fin (k i)) := by rw [hi]; infer_instance
          simp
        · rw [← hsum (inl ⟨i, hi⟩), Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
          simp [vertexOf]
      · by_cases hl : l = 0
        · have : IsEmpty (Fin l) := by rw [hl]; infer_instance
          simp
        · rw [← hsum (inr ⟨hl⟩), Finset.sum_filter, Fintype.sum_sum_type]
          simp [vertexOf]
  rw [IsPlanarPairing, numClassesUnder_eq_card_quotient (f := fun x => turn k l (p x))
      ((turn k l).injective.comp hp.injective) injective_id,
    numClassesUnder_eq_card_quotient hp.injective (turn k l).injective, ← card_vertex]
  exact hE

end Canon.ArcCode

namespace Canon.SurfaceMap

open Module

variable {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V] {α σ : H → H} {v : H → V}

/-- A map has at most the Euler characteristic of a sphere on each of its pieces. -/
theorem euler_le (hα : α.Involutive) (hne : ∀ x, α x ≠ x) (hσ : σ.Injective)
    (hv : v.Surjective) (hvσ : ∀ x, v (σ x) = v x) :
    2 * Nat.card (Quotient (generatedSetoid (σ ∘ α) id)) + 2 * Fintype.card V ≤
      Fintype.card H + 4 * Nat.card (Quotient (generatedSetoid α σ)) := by
  classical
  have hle : LinearMap.range (faceBoundary α σ) ≤ edgeChains α ⊓ LinearMap.ker (vertexSum v) := by
    rintro _ ⟨f, rfl⟩
    exact faceBoundary_mem_cycles hα hσ hvσ f
  have hdim : finrank (ZMod 2) (edgeChains α ⊓ LinearMap.ker (vertexSum v) : Submodule _ _) +
      finrank (ZMod 2) ((edgeChains α).map (vertexSum v)) ≤ finrank (ZMod 2) (edgeChains α) := by
    have h := LinearMap.finrank_range_add_finrank_ker
      ((vertexSum v).comp (edgeChains α).subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp] at h
    have he : finrank (ZMod 2) ((LinearMap.ker (vertexSum v)).comap (edgeChains α).subtype) =
        finrank (ZMod 2) (edgeChains α ⊓ LinearMap.ker (vertexSum v) : Submodule _ _) := by
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    omega
  have h₁ := finrank_edgeChains hα hne
  have h₂ := card_vertices_le hα hv hvσ
  have h₃ := numFaces_le (α := α) (σ := σ)
  have h₄ := Submodule.finrank_mono hle
  omega

end Canon.SurfaceMap

namespace Canon.ArcCode

open Function

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

end Canon.ArcCode
