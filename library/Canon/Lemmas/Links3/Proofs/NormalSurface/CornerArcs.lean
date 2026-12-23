/-
Normal arcs on the boundary of a tetrahedron and normal multicurves on its triangulation.
-/
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.Links3.CombinatorialMap.NormalMulticurve
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates

/-!
# Normal arcs on the boundary of a tetrahedron

Numbers `A a b` of arcs in the face `a` of a tetrahedron at its corner `b` are corner coordinates
on the triangulated boundary of the tetrahedron, the map `CombinatorialMapB.tetrahedron`. The face
`a` is the one opposite to the vertex `a`.

* `Published3.Links.CornerArcs.isArcBalanced_iff`: the numbers are balanced exactly when they
  satisfy the official matching equations.
* `Published3.Links.CornerArcs.exists_equiv`: the arcs counted by balanced numbers are the arcs of a
  normal multicurve.
* `Published3.Links.CornerArcs.sideWeight_eq_iff`: the numbers of arcs of a state are the only
  corner coordinates with the given numbers of crossings.
-/

namespace Published3.Links.CornerArcs

open CombinatorialMapB Published3.CombinatorialMap NormalSurfaces

/-- The corner of a dart of the tetrahedron: the face on the left of the dart, named by the vertex
opposite to it, and the vertex at which the dart starts. -/
def place (d : Fin 12) : Fin 4 × Fin 4 :=
  (![3, 1, 2, 0] (tetrahedron.face d), tetrahedron.vert d)

/-- The face of a corner is the one opposite to the vertex that names it. -/
theorem vert_ne : ∀ d d', tetrahedron.face d' = tetrahedron.face d →
    tetrahedron.vert d' ≠ (place d).1 := by
  decide

/-- Every corner of a face is that of exactly one dart. -/
theorem existsUnique_place : ∀ a b : Fin 4, a ≠ b → ∃ d, place d = (a, b) ∧
    ∀ d', place d' = (a, b) → d' = d := by
  decide

/-- The next corner of a face is at the end of the dart. -/
theorem place_rot : ∀ d, place (tetrahedron.dual.rot d) =
    ((place d).1, tetrahedron.vert (tetrahedron.flip d)) := by
  decide

/-- The two sides of an edge are the two faces at its ends. -/
theorem exists_dart : ∀ p q c d : Fin 4, p ≠ q ∧ (c ≠ p ∧ c ≠ q) ∧ d ≠ p ∧ d ≠ q → c = d ∨
    ∃ e : Fin 12, place e = (c, p) ∧ place (tetrahedron.flip e) = (d, q) ∨
      place e = (d, p) ∧ place (tetrahedron.flip e) = (c, q) := by
  decide

/-- An edge and the two faces at it. -/
theorem place_ne : ∀ e, (place e).2 ≠ (place (tetrahedron.flip e)).2 ∧
    (place e).1 ≠ (place e).2 ∧ (place e).1 ≠ (place (tetrahedron.flip e)).2 := by
  decide

/-- The number of crossings with a side of a face is the number of arcs at its two ends. -/
theorem sideWeight_eq (A : Fin 4 → Fin 4 → ℕ) (e : Fin 12) :
    sideWeight tetrahedron (fun d => A (place d).1 (place d).2) e =
      A (place e).1 (place e).2 + A (place e).1 (place (tetrahedron.flip e)).2 := by
  rw [sideWeight, place_rot]
  rfl

/-- **The matching equations agree.** Numbers of arcs in the faces of a tetrahedron are balanced
exactly when no face has an arc at the vertex opposite to it and the numbers are corner coordinates
on the boundary of the tetrahedron. -/
theorem isArcBalanced_iff (A : Fin 4 → Fin 4 → ℕ) :
    IsArcBalanced A ↔ (∀ a, A a a = 0) ∧
      (fun d => A (place d).1 (place d).2) ∈ cornerCoordinates tetrahedron := by
  refine and_congr_right fun _ => ⟨fun h e => ?_, fun h p q c d hpq hcp hcq hdp hdq => ?_⟩
  · have h₁ := place_ne e
    have h₂ := place_ne (tetrahedron.flip e)
    rw [tetrahedron.flip_flip] at h₂
    rw [sideWeight_eq, sideWeight_eq, tetrahedron.flip_flip, add_comm]
    exact h _ _ _ _ h₁.1 h₂.2.2 h₂.2.1 h₁.2.1 h₁.2.2
  · obtain rfl | ⟨e, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := exists_dart p q c d ⟨hpq, ⟨hcp, hcq⟩, hdp, hdq⟩
    · rfl
    all_goals
      have h₃ := h e
      rw [sideWeight_eq, sideWeight_eq, tetrahedron.flip_flip, h₁, h₂] at h₃
      simp only at h₃
      omega

/-- **The arcs agree.** If a normal multicurve on the boundary of a tetrahedron has `A a b` arcs in
the face `a` at the corner `b`, then the arcs counted by `A` are its arcs, numbered from the
corner. -/
theorem exists_equiv {A : Fin 4 → Fin 4 → ℕ} (hA : ∀ a, A a a = 0)
    (γ : NormalMulticurve tetrahedron) (h : ∀ d, (γ.arcs d).length = A (place d).1 (place d).2) :
    ∃ e : CornerArc A ≃ Σ d, Fin (γ.arcs d).length,
      ∀ α, place (e α).1 = (α.face, α.corner) ∧ ((e α).2 : ℕ) = α.index := by
  have hne (α : CornerArc A) : α.face ≠ α.corner := fun e => by
    have := α.index_lt
    rw [e, hA] at this
    exact absurd this (Nat.not_lt_zero _)
  choose f hf huniq using fun α : CornerArc A => existsUnique_place α.face α.corner (hne α)
  have hlt (α : CornerArc A) : α.index < (γ.arcs (f α)).length := by
    rw [h, hf]
    exact α.index_lt
  refine ⟨Equiv.ofBijective (fun α => ⟨f α, α.index, hlt α⟩) ⟨fun α β hαβ => ?_, ?_⟩,
    fun α => ⟨hf α, rfl⟩⟩
  · have h₁ := congrArg (fun x => place x.1) hαβ
    have h₂ := congrArg (fun x => (x.2 : ℕ)) hαβ
    simp only [hf, Prod.mk.injEq] at h₁ h₂
    exact CornerArc.ext h₁.1 h₁.2 h₂
  · rintro ⟨d, i, hi⟩
    have hd := (huniq ⟨(place d).1, (place d).2, i, h d ▸ hi⟩ d rfl).symm
    exact ⟨_, Sigma.ext hd ((Fin.heq_ext_iff (congrArg (fun d => (γ.arcs d).length) hd)).2 rfl)⟩

/-- Every balanced family of numbers counts the arcs of a normal multicurve. -/
theorem exists_multicurve {A : Fin 4 → Fin 4 → ℕ} (hA : IsArcBalanced A) :
    ∃ γ : NormalMulticurve tetrahedron, ∀ d, (γ.arcs d).length = A (place d).1 (place d).2 := by
  obtain ⟨γ, hγ⟩ := NormalMulticurve.exists_corners_eq tetrahedron
    ⟨_, ((isArcBalanced_iff A).1 hA).2⟩
  exact ⟨γ, fun d => congrFun (congrArg Subtype.val hγ) d⟩

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- **The numbers of arcs of a state agree.** For a state without returning arcs, the numbers of its
arcs at the corners of a tetrahedron are the only corner coordinates with as many crossings on every
edge as the state has changes there. -/
theorem sideWeight_eq_iff (hQ : Q.HasNoReturn) (t : τ) (w : Fin 12 → ℕ) :
    (∀ e, sideWeight tetrahedron w e =
      Q.switchCount t (tetrahedron.vert e) (tetrahedron.vert (tetrahedron.flip e))) ↔
      w = fun d => Q.arcCount t (place d).1 (place d).2 := by
  have hA (e : Fin 12) : sideWeight tetrahedron (fun d => Q.arcCount t (place d).1 (place d).2) e =
      Q.switchCount t (tetrahedron.vert e) (tetrahedron.vert (tetrahedron.flip e)) := by
    have h := place_ne e
    rw [sideWeight_eq]
    exact (hQ.switchCount_eq h.1 h.2.1 h.2.2).symm
  refine ⟨fun h => funext fun e => ?_, fun h => h ▸ hA⟩
  -- twice a corner coordinate is known from the crossings with the three sides
  have key (v : Fin 12 → ℕ) : 2 * v e + sideWeight tetrahedron v (tetrahedron.dual.rot e) =
      sideWeight tetrahedron v e +
        sideWeight tetrahedron v (tetrahedron.dual.rot (tetrahedron.dual.rot e)) := by
    have h3 : tetrahedron.dual.rot (tetrahedron.dual.rot (tetrahedron.dual.rot e)) = e := by
      revert e
      decide
    simp only [sideWeight, h3]
    omega
  have h₁ := key w
  have h₂ := key fun d => Q.arcCount t (place d).1 (place d).2
  simp only [h, hA] at h₁ h₂
  omega

end Published3.Links.CornerArcs
