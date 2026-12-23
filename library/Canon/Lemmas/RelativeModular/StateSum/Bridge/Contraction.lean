/-
The contraction of a state in the language of systems of 6j-symbols.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Comparison
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Instance
import Canon.Lemmas.RelativeModular.StateSum.SideContraction
import Canon.Lemmas.TuraevViro.EdgeClasses

/-!
# The contraction of a state

The colours of a state give a coloured triangle on each face and a coloured tetrahedron on each
tetrahedron. Whatever dual bases write it, the contraction of the modified 6j-symbols of a state
is the sum over the dual vectors of the coloured triangles of the products of the symbols.

## Main definitions

* `TuraevViro.HTriangulation.edgeColour`: the coloured end of a directed edge.
* `TuraevViro.HTriangulation.slotVector`: the dual vector on a side of a face.
* `TuraevViro.HTriangulation.stateContraction`: the contraction in dual vectors.

## Main results

* `TuraevViro.HTriangulation.sum_faceBases_eq`: all dual bases at the faces give this number.
-/

open CategoryTheory MonoidalCategory StringDiagram
open scoped Manifold

universe w₁ w v u

namespace RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} {𝒞 : G → ObjectProperty C} {X : Set G}

/-- Iterated changes of the first vertex add up modulo three. -/
theorem turnTriangles_iterate (a b : Fin 3) (w : TriangleVectors k 𝒞 X) :
    (turnTriangles k 𝒞 X)^[a] ((turnTriangles k 𝒞 X)^[b] w) =
      (turnTriangles k 𝒞 X)^[(a + b : Fin 3)] w := by
  fin_cases a <;> fin_cases b <;>
    simp [Function.iterate_succ, Function.iterate_zero, turnTriangles_three]

end RelativeModular

noncomputable section

namespace TuraevViro.HTriangulation

open PivotalCategoryB RelativeModular
open TetrahedralLabelling (turn)

/-- At each vertex some first edge has the standard first vertex. -/
theorem exists_standardTurn : ∀ a : Fin 4, ∃ τ : alternatingGroup (Fin 4),
    τ.1 0 = a ∧ τ.1 2 = faceFrame a 0 := by
  decide +kernel

/-- An even permutation may be prescribed at two places. -/
private theorem exists_evenPerm : ∀ p : Equiv.Perm (Fin 4), ∃ σ : alternatingGroup (Fin 4),
    σ.1 0 = p 0 ∧ σ.1 2 = p 2 := by
  decide +kernel

/-- A vector at one first edge extends along the turns, when three turns are the identity. -/
private theorem exists_turn_family {F : alternatingGroup (Fin 4) → Type v}
    (g : ∀ τ, F τ → F (τ * turn)) (hg : ∀ (τ) (φ : F τ), HEq (g _ (g _ (g τ φ))) φ)
    (τ : alternatingGroup (Fin 4)) (φ : F τ) :
    ∃ y : ∀ τ' : alternatingGroup (Fin 4), τ'.1 0 = τ.1 0 → F τ',
      y τ rfl = φ ∧ ∀ τ' h h', y (τ' * turn) h' = g τ' (y τ' h) := by
  have hdec : ∀ τ τ' : alternatingGroup (Fin 4), τ'.1 0 = τ.1 0 →
      τ' = τ ∨ τ' = τ * turn ∨ τ' = τ * turn * turn := by decide +kernel
  have h₁ : ∀ τ : alternatingGroup (Fin 4), τ ≠ τ * turn := by decide +kernel
  have h₂ : ∀ τ : alternatingGroup (Fin 4), τ ≠ τ * turn * turn := by decide +kernel
  have h₃ : ∀ τ : alternatingGroup (Fin 4), τ * turn * turn * turn = τ := by decide +kernel
  let G : Sigma F → Sigma F := fun p => ⟨p.1 * turn, g p.1 p.2⟩
  let s : Sigma F := ⟨τ, φ⟩
  let P : Sigma F → Prop := fun p => p = s ∨ p = G s ∨ p = G (G s)
  have hP : ∀ p q, P p → P q → p.1 = q.1 → p = q := by
    rintro p q (hp | hp | hp) (hq | hq | hq) h <;>
      have e := (congrArg Sigma.fst hp).symm.trans (h.trans (congrArg Sigma.fst hq))
    exacts [hp.trans hq.symm, (h₁ τ e).elim, (h₂ τ e).elim, (h₁ τ e.symm).elim,
      hp.trans hq.symm, (h₁ (τ * turn) e).elim, (h₂ τ e.symm).elim,
      (h₁ (τ * turn) e.symm).elim, hp.trans hq.symm]
  have hex : ∀ τ' : alternatingGroup (Fin 4), τ'.1 0 = τ.1 0 → ∃ z : F τ', P ⟨τ', z⟩ := by
    intro τ' h
    rcases hdec τ τ' h with e | e | e
    · rw [e]
      exact ⟨φ, Or.inl rfl⟩
    · rw [e]
      exact ⟨g τ φ, Or.inr (Or.inl rfl)⟩
    · rw [e]
      exact ⟨g _ (g τ φ), Or.inr (Or.inr rfl)⟩
  choose y hy using hex
  refine ⟨y, ?_, fun τ' h h' => ?_⟩
  · exact sigma_mk_injective (hP _ _ (hy τ rfl) (Or.inl rfl : P ⟨τ, φ⟩) rfl)
  · have hg' : P ⟨τ' * turn, g τ' (y τ' h)⟩ := by
      rcases hy τ' h with e | e | e
      · exact Or.inr (Or.inl (congrArg G e))
      · exact Or.inr (Or.inr (congrArg G e))
      · exact Or.inl ((congrArg G e).trans (Sigma.ext (h₃ τ) (hg τ φ)))
    exact sigma_mk_injective (hP _ _ (hy _ h') hg' rfl)

variable {M : Type*} [TopologicalSpace M] {L : Set M} {H : HTriangulation M L}

variable (H) in
/-- The first edge at the first side of a face with the standard first vertex. -/
def faceRoot (π : H.tri.Tet → Equiv.Perm (Fin 4)) (f : H.tri.Face) : alternatingGroup (Fin 4) :=
  (exists_standardTurn
    ((π (H.tri.side (f, false)).1).symm (H.tri.side (f, false)).2)).choose

/-- The standard first edge is at the first side of the face. -/
theorem side_faceRoot (π : H.tri.Tet → Equiv.Perm (Fin 4)) (f : H.tri.Face) :
    H.tri.side (f, false) =
      ((H.tri.side (f, false)).1, π (H.tri.side (f, false)).1 ((H.faceRoot π f).1 0)) :=
  Prod.ext rfl (by simp [faceRoot, (exists_standardTurn _).choose_spec.1])

/-- The standard first edge has no shift. -/
theorem frameShift_faceRoot (π : H.tri.Tet → Equiv.Perm (Fin 4)) (f : H.tri.Face) :
    frameShift (H.faceRoot π f) = 0 := by
  obtain ⟨h₀, h₂⟩ := (exists_standardTurn
    ((π (H.tri.side (f, false)).1).symm (H.tri.side (f, false)).2)).choose_spec
  unfold frameShift faceRoot
  rw [h₀, if_pos h₂]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {G : Type w₁} {𝒞 : G → ObjectProperty C} {X : Set G} {c : H.tri.Edge → C}
  (hgen : ∀ e, IsGenericSimple k 𝒞 X (c e)) (ε : H.EdgeDirection)

/-- The coloured end of the edge from `a` to `b`; from a vertex to itself some colour. -/
def edgeColour (t : H.tri.Tet) (a b : Fin 4) : GenericEnd k 𝒞 X :=
  if h : a = b then ⟨(c (H.edgeBetween t 0 1 (by decide)), ε.forward t 0 1), hgen _⟩
  else ⟨(c (H.edgeBetween t a b h), ε.forward t a b), hgen _⟩

/-- The colour of the edge between two vertices. -/
theorem edgeColour_val (t : H.tri.Tet) {a b : Fin 4} (h : a ≠ b) :
    (edgeColour hgen ε t a b).1 = (c (H.edgeBetween t a b h), ε.forward t a b) := by
  rw [edgeColour, dif_neg h]

/-- Glued edges have one colour. -/
theorem edgeColour_perm (f : H.tri.Face) {a b : Fin 4} (ha : a ≠ (H.tri.side (f, false)).2)
    (hb : b ≠ (H.tri.side (f, false)).2) (h : a ≠ b) :
    edgeColour hgen ε (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b) =
      edgeColour hgen ε (H.tri.side (f, false)).1 a b :=
  Subtype.ext (by
    rw [edgeColour_val hgen ε _ ((H.tri.perm f).injective.ne h), edgeColour_val hgen ε _ h]
    first
      | exact endBetween_perm c ε f ha hb h
      | (refine Prod.ext (congrArg c (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩).symm)
          (ε.forward_perm f a b ha hb)
         · simp [ha.symm, hb.symm]
         · simp))

variable [MonoidalCategory C] [RightRigidCategory C]

/-- An edge read backwards. -/
theorem edgeColour_swap (t : H.tri.Tet) {a b : Fin 4} (h : a ≠ b) :
    edgeColour hgen ε t b a = (edgeColour hgen ε t a b).flip :=
  Subtype.ext (by
    simp only [GenericEnd.flip, edgeColour_val hgen ε t h, edgeColour_val hgen ε t h.symm]
    first
      | exact (flipEnd_endBetween c ε t h).symm
      | exact Prod.ext (congrArg c (congrArg (H.tri.edge t) (Subtype.ext (Finset.pair_comm b a))))
          (ε.forward_swap t a b h))

variable (π : H.tri.Tet → Equiv.Perm (Fin 4))

/-- The colour of the edge of the standard boundary of a face from its `i`th vertex on. -/
def faceColour (f : H.tri.Face) : Fin 3 → GenericEnd k 𝒞 X :=
  let p := fun i => π (H.tri.side (f, false)).1 ((H.faceRoot π f).1 i)
  ![edgeColour hgen ε (H.tri.side (f, false)).1 (p 2) (p 3),
    edgeColour hgen ε (H.tri.side (f, false)).1 (p 3) (p 1),
    edgeColour hgen ε (H.tri.side (f, false)).1 (p 1) (p 2)]

variable [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [AddCommGroup G]
  {d : C → k} (hC : IsAmbidextrousSpherical k 𝒞 X d)
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} (hπ : H.tri.IsPositiveNumbering o π)

/-- A gluing matches the vertices opposite to the face. -/
private theorem perm_sideVertex (f : H.tri.Face) :
    H.tri.perm f (H.tri.side (f, false)).2 = (H.tri.side (f, true)).2 := by
  first
    | exact H.tri.perm_side f
    | exact H.tri.perm_apply f
    | (simp; done)
    | (revert f
       generalize H.tri = T
       cases T
       intro f
       try simp_all)

/-- The gluing of a face in the numberings, with the first and the last edge exchanged. -/
private def gluedPerm (π : H.tri.Tet → Equiv.Perm (Fin 4)) (f : H.tri.Face)
    (τ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4) :=
  (π (H.tri.side (f, true)).1)⁻¹ * H.tri.perm f * π (H.tri.side (f, false)).1 * τ.1 *
    Equiv.swap 1 2

private theorem apply_gluedPerm (π : H.tri.Tet → Equiv.Perm (Fin 4)) (f : H.tri.Face)
    (τ : alternatingGroup (Fin 4)) (i : Fin 4) :
    π (H.tri.side (f, true)).1 (gluedPerm π f τ i) =
      H.tri.perm f (π (H.tri.side (f, false)).1 (τ.1 (Equiv.swap 1 2 i))) := by
  simp [gluedPerm]

/-- The first edge at the second side of a face that a first edge at the first side meets: the even
permutation with the first vertices of the gluing. -/
private def matchedTurn {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (_hπ : H.tri.IsPositiveNumbering o π) (f : H.tri.Face)
    (τ : alternatingGroup (Fin 4)) : alternatingGroup (Fin 4) :=
  (exists_evenPerm (gluedPerm π f τ)).choose

private theorem matchedTurn_zero {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (f : H.tri.Face) (τ : alternatingGroup (Fin 4)) :
    (matchedTurn hπ f τ).1 0 = gluedPerm π f τ 0 :=
  (exists_evenPerm (gluedPerm π f τ)).choose_spec.1

private theorem matchedTurn_two {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (f : H.tri.Face) (τ : alternatingGroup (Fin 4)) :
    (matchedTurn hπ f τ).1 2 = gluedPerm π f τ 2 :=
  (exists_evenPerm (gluedPerm π f τ)).choose_spec.2

/-- The numbering of a matched first edge, when the gluing is an even permutation `σ`. -/
private theorem apply_matchedTurn {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (f : H.tri.Face)
    (τ σ : alternatingGroup (Fin 4)) (h₀ : σ.1 0 = gluedPerm π f τ 0)
    (h₁ : σ.1 1 = gluedPerm π f τ 1) (h₂ : σ.1 2 = gluedPerm π f τ 2) (i : Fin 4) :
    π (H.tri.side (f, true)).1 ((matchedTurn hπ f τ).1 i) =
      H.tri.perm f (π (H.tri.side (f, false)).1 (τ.1 (Equiv.swap 1 2 i))) := by
  have hσ : matchedTurn hπ f τ = σ :=
    (by decide +kernel : ∀ σ ρ : alternatingGroup (Fin 4), σ.1 0 = ρ.1 0 → σ.1 2 = ρ.1 2 →
      σ = ρ) _ _ ((matchedTurn_zero hπ f τ).trans h₀.symm)
        ((matchedTurn_two hπ f τ).trans h₂.symm)
  have hp : σ.1 = gluedPerm π f τ :=
    (by decide +kernel : ∀ σ ρ : Equiv.Perm (Fin 4), σ 0 = ρ 0 → σ 1 = ρ 1 → σ 2 = ρ 2 →
      σ = ρ) _ _ h₀ h₁ h₂
  rw [hσ, hp]
  exact apply_gluedPerm π f τ i

/-- A matched first edge is at the second side of the face. -/
private theorem side_true_eq {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ : H.tri.IsPositiveNumbering o π) (f : H.tri.Face) {τ : alternatingGroup (Fin 4)}
    (h : H.tri.side (f, false) =
      ((H.tri.side (f, false)).1, π (H.tri.side (f, false)).1 (τ.1 0))) :
    H.tri.side (f, true) = ((H.tri.side (f, true)).1,
      π (H.tri.side (f, true)).1 ((matchedTurn hπ f τ).1 0)) := by
  refine Prod.ext rfl (Eq.trans ?_ ((congrArg (π (H.tri.side (f, true)).1)
    (matchedTurn_zero hπ f τ)).trans (apply_gluedPerm π f τ 0)).symm)
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  exact (perm_sideVertex f).symm.trans (congrArg (H.tri.perm f) (congrArg Prod.snd h))

section Rotation

open FurtherTheory TensorCat

/-- The value of a layer with the piece `f` between the strands `a` and `b`. -/
private abbrev layerMap (a d c b : List C) (f : rowObj d ⟶ rowObj c) :
    rowObj (a ++ (d ++ b)) ⟶ rowObj (a ++ (c ++ b)) :=
  (eqToHom (Eq.refl (rowObj (a ++ (d ++ b))))) ≫
    (((rowAppend a (d ++ b)).hom ≫
      ((rowObj a ◁ ((rowAppend d b).hom ≫ ((f ▷ (rowObj b)) ≫ (rowAppend c b).inv))) ≫
        (rowAppend a (c ++ b)).inv)) ≫
      (eqToHom (Eq.refl (rowObj (a ++ (c ++ b))))))

/-- A cup, a vertex and a cap in three layers are the rotation of the vertex. -/
private theorem layers_eq_rotateFirst {P P' B D : C} (i₁ : ExactPairing P P')
    (i₂ : ExactPairing P' P)
    (u : 𝟙_ C ⟶ P' ⊗ P) (n : P' ⊗ P ⟶ 𝟙_ C) (x : 𝟙_ C ⟶ P ⊗ (B ⊗ D))
    (hu : u = η_ P' P) (hn : n = ε_ P P') :
    Eq (α := 𝟙_ C ⟶ B ⊗ (D ⊗ P))
      (((𝟙 (𝟙_ C) ≫ layerMap [] [] [P', P] [] u) ≫ layerMap [P'] [] [P, B, D] [P] x) ≫
        layerMap [] [P', P] [] [B, D, P] n)
      (Pivotal.rotateFirst P' x) := by
  subst hu hn
  first
    | (dsimp [layerMap, rowAppend, rowObj, Pivotal.rotateFirst, Pivotal.splitFirst]
       monoidal)
    | (simp [layerMap, rowAppend, rowObj, Pivotal.rotateFirst, Pivotal.splitFirst]
       done)
    | (simp [layerMap, rowAppend, rowObj, Pivotal.rotateFirst, Pivotal.splitFirst]
       monoidal)
    | (dsimp [layerMap, rowAppend, rowObj, Pivotal.rotateFirst, Pivotal.splitFirst,
        tensorLeftHomEquiv]
       monoidal)
    | dsimp [layerMap, rowAppend, rowObj, Pivotal.rotateFirst, Pivotal.splitFirst]

attribute [local instance] flipPairing flipPairing'

/-- An end is paired with the flipped end. -/
@[reducible] private def pairingToFlip (e : C × Bool) :
    ExactPairing (PivotalCategoryB.signedEnd id e) (PivotalCategoryB.signedEnd id (flipEnd e)) :=
  inferInstance

/-- The flipped end is paired with the end. -/
@[reducible] private def pairingOfFlip (e : C × Bool) :
    ExactPairing (PivotalCategoryB.signedEnd id (flipEnd e)) (PivotalCategoryB.signedEnd id e) :=
  inferInstance

/-- The rotation of a vertex with three ends. -/
private def rotateEnds (e₁ e₂ e₃ : C × Bool)
    (x : 𝟙_ C ⟶ PivotalCategoryB.signedEnd id e₁ ⊗
      (PivotalCategoryB.signedEnd id e₂ ⊗ PivotalCategoryB.signedEnd id e₃)) :
    𝟙_ C ⟶ PivotalCategoryB.signedEnd id e₂ ⊗
      (PivotalCategoryB.signedEnd id e₃ ⊗ PivotalCategoryB.signedEnd id e₁) :=
  Pivotal.rotateFirst (PivotalCategoryB.signedEnd id (flipEnd e₁)) x

/-- Three rotations are the identity. -/
private theorem rotateEnds_three (e₁ e₂ e₃ : C × Bool)
    (x : 𝟙_ C ⟶ PivotalCategoryB.signedEnd id e₁ ⊗
      (PivotalCategoryB.signedEnd id e₂ ⊗ PivotalCategoryB.signedEnd id e₃)) :
    rotateEnds e₃ e₁ e₂ (rotateEnds e₂ e₃ e₁ (rotateEnds e₁ e₂ e₃ x)) = x := by
  unfold rotateEnds
  refine rotateFirst_rotateFirst_rotateFirst (PivotalCategoryB.signedEnd id (flipEnd e₁))
    (PivotalCategoryB.signedEnd id (flipEnd e₂)) (PivotalCategoryB.signedEnd id (flipEnd e₃))
    ?_ ?_ ?_ x
  all_goals
    first
      | exact endPairing_compatible (by simp) rfl
      | exact endPairing_compatible rfl (by simp)

/-- Bending the first leg of a vertex to the end is the rotation of its vector. -/
private theorem map_bendVertex_eq_rotateEnds (e₁ e₂ e₃ : C × Bool)
    (x : 𝟙_ C ⟶ PivotalCategoryB.signedEnd id e₁ ⊗
      (PivotalCategoryB.signedEnd id e₂ ⊗ PivotalCategoryB.signedEnd id e₃)) :
    Eq (α := 𝟙_ C ⟶ PivotalCategoryB.signedEnd id e₂ ⊗
        (PivotalCategoryB.signedEnd id e₃ ⊗ PivotalCategoryB.signedEnd id e₁))
      ((denote (graphCoupons C)).map
        (bendVertex (graphCoupons C) e₁.1 e₁.2 [e₂, e₃] x) :)
      (rotateEnds e₁ e₂ e₃ x) := by
  obtain ⟨A, s⟩ := e₁
  cases s
  · refine layers_eq_rotateFirst (P := PivotalCategoryB.signedEnd id (A, false))
      (P' := PivotalCategoryB.signedEnd id (flipEnd (A, false)))
      (B := PivotalCategoryB.signedEnd id e₂) (D := PivotalCategoryB.signedEnd id e₃)
      (pairingToFlip (A, false)) (pairingOfFlip (A, false)) _ _ x ?_ ?_
    all_goals
      first
        | rfl
        | simp [PlanarPiece.value, toPlanarPiece, flipPairing, flipPairing']
  · refine layers_eq_rotateFirst (P := PivotalCategoryB.signedEnd id (A, true))
      (P' := PivotalCategoryB.signedEnd id (flipEnd (A, true)))
      (B := PivotalCategoryB.signedEnd id e₂) (D := PivotalCategoryB.signedEnd id e₃)
      (pairingToFlip (A, true)) (pairingOfFlip (A, true)) _ _ x ?_ ?_
    all_goals
      first
        | rfl
        | simp [PlanarPiece.value, toPlanarPiece, flipPairing, flipPairing']

end Rotation

/-- Three turns of a vector are the identity. -/
private theorem cyclicMap_three (ε : H.EdgeDirection)
    (π : H.tri.Tet → Equiv.Perm (Fin 4)) (t : H.tri.Tet) (τ : alternatingGroup (Fin 4))
    (φ : (H.labelling c ε t (π t)).multiplicitySpace τ) :
    HEq ((H.labelling c ε t (π t)).cyclicMap (τ * turn * turn)
      ((H.labelling c ε t (π t)).cyclicMap (τ * turn)
        ((H.labelling c ε t (π t)).cyclicMap τ φ))) φ := by
  let e₁ : alternatingGroup (Fin 4) → C × Bool := fun σ =>
    ((H.labelling c ε t (π t)).ends σ).get ⟨0, (by decide : 0 < 3)⟩
  let e₂ : alternatingGroup (Fin 4) → C × Bool := fun σ =>
    ((H.labelling c ε t (π t)).ends σ).get ⟨1, (by decide : 1 < 3)⟩
  let e₃ : alternatingGroup (Fin 4) → C × Bool := fun σ =>
    ((H.labelling c ε t (π t)).ends σ).get ⟨2, (by decide : 2 < 3)⟩
  have step : ∀ σ (ψ : (H.labelling c ε t (π t)).multiplicitySpace σ),
      (H.labelling c ε t (π t)).cyclicMap σ ψ = rotateEnds (e₁ σ) (e₂ σ) (e₃ σ) ψ :=
    fun σ ψ => map_bendVertex_eq_rotateEnds (e₁ σ) (e₂ σ) (e₃ σ) ψ
  rw [step (τ * turn * turn), step (τ * turn), step τ]
  exact heq_of_eq (rotateEnds_three (e₁ τ) (e₂ τ) (e₃ τ) φ)

/-- The vectors of a basis at a side of a face span each multiplicity space there. -/
private theorem exists_eq_sum_vec
    {ε : H.EdgeDirection} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
    (B : H.FaceBases k 𝒞 X d c ε π) (f : H.tri.Face) {s : Bool} {t : H.tri.Tet}
    {τ : alternatingGroup (Fin 4)} (h : H.tri.side (f, s) = (t, π t (τ.1 0)))
    (φ : (H.labelling c ε t (π t)).multiplicitySpace τ) :
    ∃ a : Fin (B.dim f) → k, φ = ∑ i, a i • B.vec f s i t τ h := by
  obtain ⟨y, hyφ, hys⟩ := exists_turn_family
    (F := fun σ => (H.labelling c ε t (π t)).multiplicitySpace σ)
    (fun σ ψ => (H.labelling c ε t (π t)).cyclicMap σ ψ) (cyclicMap_three ε π t) τ φ
  have ht : ∀ (t' : H.tri.Tet) (τ' : alternatingGroup (Fin 4)),
      H.tri.side (f, s) = (t', π t' (τ'.1 0)) → t = t' :=
    fun _ _ h' => congrArg Prod.fst (h.symm.trans h')
  have h0 : ∀ τ' : alternatingGroup (Fin 4), H.tri.side (f, s) = (t, π t (τ'.1 0)) →
      τ'.1 0 = τ.1 0 :=
    fun _ h' => (π t).injective (congrArg Prod.snd (h'.symm.trans h))
  obtain ⟨x, hx⟩ : ∃ x : H.SideVectors c ε π f s, ∀ (τ' : alternatingGroup (Fin 4))
      (h' : H.tri.side (f, s) = (t, π t (τ'.1 0))), x t τ' h' = y τ' (h0 τ' h') :=
    ⟨fun t' τ' h' => Eq.ndrec (motive := fun r => H.tri.side (f, s) = (r, π r (τ'.1 0)) →
      (H.labelling c ε r (π r)).multiplicitySpace τ') (fun h'' => y τ' (h0 τ' h''))
        (ht t' τ' h') h', fun _ _ => rfl⟩
  obtain ⟨a, ha⟩ := B.span f s x (by
    intro t' τ' h'
    have e := ht t' τ' h'
    subst e
    exact (hx (τ' * turn) h').trans ((hys τ' (h0 τ' h') _).trans
      (congrArg ((H.labelling c ε t (π t)).cyclicMap τ') (hx τ' h').symm)))
  exact ⟨a, hyφ.symm.trans ((hx τ h).symm.trans (ha t τ h))⟩

/-- The number of dual vectors of a face. -/
def faceRank (f : H.tri.Face) : ℕ :=
  triangleRank hC (faceColour hgen ε π f 0) (faceColour hgen ε π f 1) (faceColour hgen ε π f 2)

/-- The dual vectors on the two sides of a face, each at the standard first vertex of its side. -/
def slotVector (f : H.tri.Face) (r : Fin (faceRank hgen ε π hC f)) :
    Bool → TriangleVectors k 𝒞 X
  | false => triangleVec hC _ _ _ r
  | true => (turnTriangles k 𝒞 X)^[(1 - frameShift (matchedTurn hπ f (H.faceRoot π f)) : Fin 3)]
      (triangleCovec hC _ _ _ r)

open Classical in
/-- The contraction of the symbols of the coloured tetrahedra along the faces. -/
def stateContraction : k :=
  ∑ r : ∀ f, Fin (faceRank hgen ε π hC f), ∏ t,
    tetraSymbol hC (fun a b => edgeColour hgen ε t (π t a) (π t b)) fun a =>
      slotVector hgen ε π hC hπ _ (r (H.tri.side.symm (t, π t a)).1)
        (H.tri.side.symm (t, π t a)).2

open Classical in
/-- The contraction of a state by any dual bases at the faces is that by the dual vectors of the
coloured triangles. -/
theorem sum_faceBases_eq (B : H.FaceBases k 𝒞 X d c ε π) :
    (∑ r : ∀ f, Fin (B.dim f), ∏ t,
      (H.labelling c ε t (π t)).modifiedSixJ k (RelativeModular.IsGenericSimple k 𝒞 X) d fun τ =>
        B.vec (H.tri.side.symm (t, π t (τ.1 0))).1 (H.tri.side.symm (t, π t (τ.1 0))).2 (r _) t τ
          (H.tri.side.apply_symm_apply _)) =
      stateContraction hgen ε π hC hπ := by
  set K := fun t a b => edgeColour hgen ε t (π t a) (π t b) with hK
  have hKflip : ∀ t a b, a ≠ b → K t b a = (K t a b).flip := fun t a b h =>
    edgeColour_swap hgen ε t ((π t).injective.ne h)
  have hopp : ∀ a b : Fin 4, a ≠ b → (oppositeEdge a b).1 ≠ (oppositeEdge a b).2 := by
    decide +kernel
  have hedge : ∀ t a b (h : a ≠ b), (H.labelling c ε t (π t)).edgeEnd a b h =
      (K t (oppositeEdge a b).1 (oppositeEdge a b).2).1 := fun t a b h =>
    (edgeColour_val hgen ε t ((π t).injective.ne (hopp a b h))).symm
  have hKends : ∀ t (τ : alternatingGroup (Fin 4)), (H.labelling c ε t (π t)).ends τ =
      [(K t (τ.1 2) (τ.1 3)).1, (K t (τ.1 1) (τ.1 2)).1, (K t (τ.1 3) (τ.1 1)).1] := by
    intro t τ
    have hτ : ∀ (σ : alternatingGroup (Fin 4)) (i j : Fin 4), i ≠ j →
        oppositeEdge (σ.1 i) (σ.1 j) =
          (σ.1 (oppositeEdge i j).1, σ.1 (oppositeEdge i j).2) := by
      decide +kernel
    have he : ∀ i j (h : i ≠ j),
        (H.labelling c ε t (π t)).edgeEnd (τ.1 i) (τ.1 j) (τ.1.injective.ne h) =
          (K t (τ.1 (oppositeEdge i j).1) (τ.1 (oppositeEdge i j).2)).1 := fun i j h =>
      (hedge t _ _ _).trans (by rw [hτ τ i j h])
    first
      | exact congrArg₂ List.cons (he 0 1 (by decide)) (congrArg₂ List.cons (he 0 3 (by decide))
          (congrArg₂ List.cons (he 0 2 (by decide)) rfl))
      | (simp only [TetrahedralLabelling.ends, hedge, hτ τ 0 1 (by decide),
          hτ τ 0 2 (by decide), hτ τ 0 3 (by decide), hτ τ 1 0 (by decide),
          hτ τ 2 0 (by decide), hτ τ 3 0 (by decide), hτ τ 1 2 (by decide),
          hτ τ 2 3 (by decide), hτ τ 3 1 (by decide), hτ τ 2 1 (by decide),
          hτ τ 3 2 (by decide), hτ τ 1 3 (by decide)] <;> rfl)
  by_cases hdim : ∃ f, B.dim f = 0
  · obtain ⟨f₀, hf₀⟩ := hdim
    haveI : IsEmpty (Fin (B.dim f₀)) := ⟨fun i => by have := i.isLt; omega⟩
    haveI : IsEmpty (∀ f, Fin (B.dim f)) := ⟨fun r => isEmptyElim (r f₀)⟩
    have hvec : ∀ r : Fin (faceRank hgen ε π hC f₀),
        triangleVec hC (faceColour hgen ε π f₀ 0) (faceColour hgen ε π f₀ 1)
          (faceColour hgen ε π f₀ 2) r = 0 := by
      intro r
      have hs : triangleVec hC (faceColour hgen ε π f₀ 0) (faceColour hgen ε π f₀ 1)
          (faceColour hgen ε π f₀ 2) r = singleTriangle _ _ _
            (triangleVec hC (faceColour hgen ε π f₀ 0) (faceColour hgen ε π f₀ 1)
              (faceColour hgen ε π f₀ 2) r (faceColour hgen ε π f₀ 0) (faceColour hgen ε π f₀ 1)
              (faceColour hgen ε π f₀ 2)) := (congrArg _ (singleTriangle_self _)).symm
      let T := triangleVec hC (faceColour hgen ε π f₀ 0) (faceColour hgen ε π f₀ 1)
        (faceColour hgen ε π f₀ 2) r (faceColour hgen ε π f₀ 0) (faceColour hgen ε π f₀ 1)
        (faceColour hgen ε π f₀ 2)
      let φ : (H.labelling c ε (H.tri.side (f₀, false)).1
          (π (H.tri.side (f₀, false)).1)).multiplicitySpace (H.faceRoot π f₀) :=
        T ≫ eqToHom (congrArg (fun l => rowObj (endRow id l))
          (hKends (H.tri.side (f₀, false)).1 (H.faceRoot π f₀)).symm)
      obtain ⟨a, ha⟩ := exists_eq_sum_vec B f₀ (side_faceRoot π f₀) φ
      have hT : T = 0 := by
        refine (cancel_mono (eqToHom (congrArg (fun l => rowObj (endRow id l))
          (hKends (H.tri.side (f₀, false)).1 (H.faceRoot π f₀)).symm))).1 ?_
        exact (ha.trans (Fintype.sum_empty _)).trans Limits.zero_comp.symm
      exact hs.trans ((congrArg _ hT).trans (map_zero _))
    unfold stateContraction
    refine (Fintype.sum_empty _).trans (Finset.sum_eq_zero fun r _ =>
      Finset.prod_eq_zero (Finset.mem_univ (H.tri.side (f₀, false)).1) ?_).symm
    have hz : ∀ p : H.tri.Face × Bool, p = (f₀, false) →
        slotVector hgen ε π hC hπ p.1 (r p.1) p.2 = 0 := by
      rintro _ rfl
      exact hvec _
    exact MultilinearMap.map_coord_zero _ ((H.faceRoot π f₀).1 0)
      (hz _ ((Equiv.symm_apply_eq _).2 (side_faceRoot π f₀).symm))
  have hpos : ∀ f, 0 < B.dim f := fun f => Nat.pos_of_ne_zero fun e => hdim ⟨f, e⟩
  have happly : ∀ f i, π (H.tri.side (f, true)).1 ((matchedTurn hπ f (H.faceRoot π f)).1 i) =
      H.tri.perm f (π (H.tri.side (f, false)).1
        ((H.faceRoot π f).1 (Equiv.swap 1 2 i))) := by
    intro f
    obtain ⟨t', τ', h', h₁, h₂, _, _⟩ :=
      B.dual f ⟨0, hpos f⟩ ⟨0, hpos f⟩ _ _ (side_faceRoot π f)
    obtain rfl : t' = (H.tri.side (f, true)).1 := (congrArg Prod.fst h').symm
    refine apply_matchedTurn hπ f (H.faceRoot π f) τ' ?_ ?_ ?_
    · exact ((π (H.tri.side (f, true)).1).injective (congrArg Prod.snd
        (h'.symm.trans (side_true_eq hπ f (side_faceRoot π f))))).trans (matchedTurn_zero hπ f _)
    · refine (π (H.tri.side (f, true)).1).injective (h₁.trans ?_)
      simp [apply_gluedPerm]
    · refine (π (H.tri.side (f, true)).1).injective (h₂.trans ?_)
      simp [apply_gluedPerm]
  let tf := fun f => (H.tri.side (f, false)).1
  let tt := fun f => (H.tri.side (f, true)).1
  let μ := fun f => matchedTurn hπ f (H.faceRoot π f)
  have hμ : ∀ f, H.tri.side (f, true) = (tt f, π (tt f) ((μ f).1 0)) := fun f =>
    side_true_eq hπ f (side_faceRoot π f)
  let cx := fun f => faceColour hgen ε π f 0
  let cy := fun f => faceColour hgen ε π f 1
  let cz := fun f => faceColour hgen ε π f 2
  have hy : ∀ f, K (tt f) ((μ f).1 2) ((μ f).1 3) = (cy f).flip ∧
      K (tt f) ((μ f).1 3) ((μ f).1 1) = (cx f).flip ∧
      K (tt f) ((μ f).1 1) ((μ f).1 2) = (cz f).flip := by
    intro f
    have hne : ∀ i, i ≠ 0 → π (tf f) ((H.faceRoot π f).1 i) ≠ (H.tri.side (f, false)).2 :=
      fun i hi e => hi ((H.faceRoot π f).1.injective
        ((π _).injective (e.trans (congrArg Prod.snd (side_faceRoot π f)))))
    have hne' : ∀ i j, i ≠ j →
        π (tf f) ((H.faceRoot π f).1 i) ≠ π (tf f) ((H.faceRoot π f).1 j) :=
      fun i j h => (π _).injective.ne ((H.faceRoot π f).1.injective.ne h)
    simp only [hK, μ, tt, happly, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 1 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    rw [edgeColour_perm hgen ε f (hne 1 (by decide)) (hne 3 (by decide)) (hne' 1 3 (by decide)),
      edgeColour_perm hgen ε f (hne 3 (by decide)) (hne 2 (by decide)) (hne' 3 2 (by decide)),
      edgeColour_perm hgen ε f (hne 2 (by decide)) (hne 1 (by decide)) (hne' 2 1 (by decide))]
    exact ⟨edgeColour_swap hgen ε _ (hne' 3 1 (by decide)),
      edgeColour_swap hgen ε _ (hne' 2 3 (by decide)),
      edgeColour_swap hgen ε _ (hne' 1 2 (by decide))⟩
  have hμends : ∀ f, (H.labelling c ε (tt f) (π (tt f))).ends (μ f) =
      [(cy f).flip.1, (cz f).flip.1, (cx f).flip.1] := by
    intro f
    rw [hKends, (hy f).1, (hy f).2.1, (hy f).2.2]
  let U := fun f (i : Fin (B.dim f)) => singleTriangle (cx f) (cy f) (cz f)
    (B.vec f false i _ _ (side_faceRoot π f) ≫
      eqToHom (congrArg (fun l => rowObj (endRow id l)) (hKends _ _)))
  let V := fun f (i : Fin (B.dim f)) => singleTriangle (cz f).flip (cy f).flip (cx f).flip
    (turnVector (B.vec f true i _ _ (hμ f) ≫
      eqToHom (congrArg (fun l => rowObj (endRow id l)) (hμends f)) :
        TriangleVector (cy f).flip (cx f).flip (cz f).flip))
  have hturnV : ∀ f i, turnTriangles k 𝒞 X (V f i) (cy f).flip (cx f).flip (cz f).flip =
      B.vec f true i _ _ (hμ f) ≫
        eqToHom (congrArg (fun l => rowObj (endRow id l)) (hμends f)) := by
    intro f i
    change turnVector (turnVector (singleTriangle _ _ _ _ _ _ _)) = _
    rw [singleTriangle_self, turnVector_three]
  have hdual : ∀ f i j, trianglePairing hC (cx f) (cy f) (cz f) (U f i) (V f j) =
      if i = j then 1 else 0 := by
    intro f i j
    obtain ⟨t', τ', h', h₁, h₂, he, hp⟩ := B.dual f i j _ _ (side_faceRoot π f)
    obtain rfl : t' = tt f := (congrArg Prod.fst h').symm
    obtain rfl : τ' = μ f := by
      refine (by decide +kernel : ∀ σ ρ : alternatingGroup (Fin 4), σ.1 0 = ρ.1 0 →
        σ.1 1 = ρ.1 1 → σ.1 2 = ρ.1 2 → σ = ρ) _ _ ?_ ?_ ?_
      · exact (π (tt f)).injective (congrArg Prod.snd (h'.symm.trans (hμ f)))
      · refine (π (tt f)).injective (h₁.trans ?_)
        simp [μ, tt, happly]
      · refine (π (tt f)).injective (h₂.trans ?_)
        simp [μ, tt, happly]
    rw [← hp]
    have hv₀ := hKends (tf f) (H.faceRoot π f)
    simp only [TetrahedralLabelling.ends, List.cons.injEq, and_true] at hv₀
    refine (thetaPairing_eq_trianglePairing hC (cx f) (cy f) (cz f) hv₀.1 hv₀.2.1 hv₀.2.2
      (B.vec f false i _ _ (side_faceRoot π f)) _ (U f i) (V f j) ?_ ?_).symm
    · exact singleTriangle_self _
    · rw [hturnV, Category.assoc, eqToHom_trans]
  have hspan : ∀ f r, ∃ a : Fin (B.dim f) → k,
      triangleCovec hC (cx f) (cy f) (cz f) r = ∑ i, a i • V f i := by
    intro f r
    let T := turnTriangles k 𝒞 X (triangleCovec hC (cx f) (cy f) (cz f) r)
      (cy f).flip (cx f).flip (cz f).flip
    let φ : (H.labelling c ε (tt f) (π (tt f))).multiplicitySpace (μ f) :=
      T ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) (hμends f).symm)
    obtain ⟨a, h'⟩ := exists_eq_sum_vec B f (hμ f) φ
    refine ⟨a, ?_⟩
    have hT : T = ∑ i, a i • ((B.vec f true i _ _ (hμ f) ≫
        eqToHom (congrArg (fun l => rowObj (endRow id l)) (hμends f)) :) :
          TriangleVector (cy f).flip (cx f).flip (cz f).flip) := by
      refine (cancel_mono (eqToHom (congrArg (fun l => rowObj (endRow id l))
        (hμends f).symm))).1 (h'.trans ?_)
      simp [Preadditive.sum_comp, Linear.smul_comp]
    simp only [V, ← map_smul, ← map_sum]
    conv_lhs => rw [show triangleCovec hC (cx f) (cy f) (cz f) r =
      singleTriangle _ _ _ (triangleCovec hC (cx f) (cy f) (cz f) r (cz f).flip (cy f).flip
        (cx f).flip) from (congrArg _ (singleTriangle_self _)).symm]
    refine congrArg _ ?_
    refine (turnVector_three _).symm.trans ((congrArg turnVector hT).trans ?_)
    exact (map_sum (turnEquiv k (A := (cy f).flip.obj) (B := (cz f).flip.obj)
      (D := (cx f).flip.obj)) _ Finset.univ).trans (Finset.sum_congr rfl fun i _ =>
        (turnEquiv k).map_smul _ _)
  let e : H.tri.Face × Bool ≃ H.tri.Tet × Fin 4 :=
    H.tri.side.trans
      ⟨fun p => (p.1, (π p.1).symm p.2), fun p => (p.1, π p.1 p.2),
        fun p => by simp, fun p => by simp⟩
  let rotTrue := fun f (w : TriangleVectors k 𝒞 X) =>
    (turnTriangles k 𝒞 X)^[(1 - frameShift (μ f) : Fin 3)] w
  calc
    _ = ∑ i : ∀ f, Fin (B.dim f), ∏ t, tetraSymbol hC (K t) fun b =>
          bif (e.symm (t, b)).2 then
            rotTrue (e.symm (t, b)).1 (V (e.symm (t, b)).1 (i (e.symm (t, b)).1))
          else U (e.symm (t, b)).1 (i (e.symm (t, b)).1) := by
      refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun t _ => ?_
      refine modifiedSixJ_eq_tetraSymbol hC (hKflip t) (fun a b h => ?_) (fun τ => ?_) _
        fun a => ?_
      · exact hedge t a b h
      · have key : ∀ p p' (h : H.tri.side p = (t, π t (τ.1 0)))
            (h' : H.tri.side p' = (t, π t ((τ * turn).1 0))), p' = p →
            B.vec p'.1 p'.2 (i p'.1) t (τ * turn) h' =
              (H.labelling c ε t (π t)).cyclicMap τ (B.vec p.1 p.2 (i p.1) t τ h) := by
          rintro p _ h h' rfl
          exact B.symmetrized _ _ _ t τ h
        exact key _ _ _ _ (congrArg H.tri.side.symm (by
          first
            | rw [TetrahedralLabelling.turn_mul_apply_zero]
            | exact congrArg (fun x => (t, π t (τ.1 x)))
                (by decide +kernel : turn.1 (0 : Fin 4) = 0)))
      · have key : ∀ p (h : H.tri.side p = (t, π t a)),
            ∃ τ : alternatingGroup (Fin 4), τ.1 0 = a ∧ ∃ h' : H.tri.side p = (t, π t (τ.1 0)),
              B.vec p.1 p.2 (i p.1) t τ h' ≫
                  eqToHom (congrArg (fun l => rowObj (endRow id l)) (hKends t τ)) =
                ((turnTriangles k 𝒞 X)^[frameShift τ]
                  (bif p.2 then rotTrue p.1 (V p.1 (i p.1)) else U p.1 (i p.1)))
                  (K t (τ.1 2) (τ.1 3)) (K t (τ.1 3) (τ.1 1)) (K t (τ.1 1) (τ.1 2)) := by
          rintro ⟨f, _ | _⟩ h
          · obtain rfl : t = tf f := (congrArg Prod.fst h).symm
            refine ⟨H.faceRoot π f,
              (π _).injective (congrArg Prod.snd ((side_faceRoot π f).symm.trans h)),
              side_faceRoot π f, ?_⟩
            rw [frameShift_faceRoot]
            exact (singleTriangle_self _).symm
          · obtain rfl : t = tt f := (congrArg Prod.fst h).symm
            refine ⟨μ f, (π _).injective (congrArg Prod.snd ((hμ f).symm.trans h)), hμ f, ?_⟩
            simp only [cond_true, rotTrue]
            rw [turnTriangles_iterate, add_sub_cancel]
            have hh : ∀ {p q r p' q' r' : GenericEnd k 𝒞 X} (W : TriangleVectors k 𝒞 X)
                (φ : 𝟙_ C ⟶ rowObj (endRow id [p'.1, r'.1, q'.1]))
                (hr : [p'.1, r'.1, q'.1] = [p.1, r.1, q.1]), p = p' → q = q' → r = r' →
                W p' q' r' = φ → φ ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) hr) =
                  W p q r := by
              rintro _ _ _ _ _ _ W φ hr rfl rfl rfl rfl
              exact Category.comp_id _
            rw [← eqToHom_trans (congrArg (fun l => rowObj (endRow id l)) (hμends f))
              (congrArg (fun l => rowObj (endRow id l)) ((hμends f).symm.trans (hKends _ _))),
              ← Category.assoc]
            exact hh _ _ ((hμends f).symm.trans (hKends _ _)) (hy f).1 (hy f).2.1 (hy f).2.2
              (hturnV f (i f))
        obtain ⟨τ, hτ, h', hval⟩ := key (H.tri.side.symm (t, π t a)) (H.tri.side.apply_symm_apply _)
        refine ⟨τ, hτ, hKends t τ, ?_⟩
        have key' : ∀ p (hp : p = H.tri.side.symm (t, π t a))
            (hh : H.tri.side p = (t, π t (τ.1 0))),
            B.vec p.1 p.2 (i p.1) t τ hh = B.vec _ _ (i _) t τ h' := by
          rintro _ rfl hh
          rfl
        rw [key' _ (congrArg H.tri.side.symm (by rw [hτ])) (H.tri.side.apply_symm_apply _)]
        exact hval
    _ = _ := by
      refine (MultilinearMap.sum_prod_eq_of_tensor e (fun t => tetraSymbol hC (K t))
        (fun f r => slotVector hgen ε π hC hπ f r false)
        (fun f r => slotVector hgen ε π hC hπ f r true) U (fun f i => rotTrue f (V f i))
        fun f => ?_).trans ?_
      · have hexp : ∀ i, U f i = ∑ r, trianglePairing hC (cx f) (cy f) (cz f) (U f i)
            (triangleCovec hC (cx f) (cy f) (cz f) r) • triangleVec hC (cx f) (cy f) (cz f) r :=
          fun i => (isAtTriangle_single _).expand hC
        have hlin : ∀ (n : ℕ), ((turnTriangles k 𝒞 X).toLinearMap ^ n :
            TriangleVectors k 𝒞 X →ₗ[k] _) = fun w => (turnTriangles k 𝒞 X)^[n] w :=
          fun n => Module.End.coe_pow _ n
        have hcov : ∀ r, slotVector hgen ε π hC hπ f r true =
            ∑ i, trianglePairing hC (cx f) (cy f) (cz f) (U f i)
              (triangleCovec hC (cx f) (cy f) (cz f) r) • rotTrue f (V f i) := by
          intro r
          simp only [slotVector, rotTrue, μ, ← hlin, ← map_smul, ← map_sum]
          exact congrArg _ (triangleCovec_eq_sum_of_dual hC (U f) (V f) (hdual f) (hspan f r))
        conv_lhs =>
          enter [2, i]
          rw [hexp i, TensorProduct.sum_tmul]
        simp only [hcov, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
        simp only [slotVector]
        exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ => Finset.prod_congr rfl fun t _ =>
          congrArg _ (funext fun b => ?_)
        have hp : ∀ p : H.tri.Face × Bool,
            (bif p.2 then slotVector hgen ε π hC hπ p.1 (r p.1) true
              else slotVector hgen ε π hC hπ p.1 (r p.1) false) =
              slotVector hgen ε π hC hπ p.1 (r p.1) p.2 := by
          rintro ⟨f, _ | _⟩ <;> rfl
        exact hp (H.tri.side.symm (t, π t b))

end TuraevViro.HTriangulation

end
