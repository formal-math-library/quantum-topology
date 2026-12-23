import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Space

/-!
# Working with classes of Jacobi diagrams

The relations, read as identities between classes, and the invariance of a class under permuting
and rotating internal vertices.
-/

namespace Canon.FiniteType

open JacobiDiagram

namespace JacobiDiagram

variable {X : Skeleton} {C : Type*}

/-- The permutation of ends given by a permutation of internal vertices and a rotation at each. -/
def vertexPerm (D : JacobiDiagram X C) (σ : Equiv.Perm (Fin D.numVertices))
    (r : Fin D.numVertices → Fin 3) : Equiv.Perm D.Ends where
  toFun := Sum.map (fun w => (σ w.1, w.2 + r w.1)) id
  invFun := Sum.map (fun w => (σ.symm w.1, w.2 - r (σ.symm w.1))) id
  left_inv a := by rcases a with ⟨w, i⟩ | b <;> simp
  right_inv a := by rcases a with ⟨w, i⟩ | b <;> simp

@[simp]
theorem vertexPerm_apply (D : JacobiDiagram X C) (σ : Equiv.Perm (Fin D.numVertices))
    (r : Fin D.numVertices → Fin 3) (a : D.Ends) :
    D.vertexPerm σ r a = Sum.map (fun w => (σ w.1, w.2 + r w.1)) id a := rfl

/-- Permuting and rotating internal vertices gives an isomorphic diagram. -/
def isoRewireVertexPerm (D : JacobiDiagram X C) (σ : Equiv.Perm (Fin D.numVertices))
    (r : Fin D.numVertices → Fin 3) : D.Iso (D.rewire (D.vertexPerm σ r)) where
  vertexEquiv := σ
  rotation := r
  numPoints_eq := rfl
  pointPerm _ := 1
  isRenumbering := Skeleton.isRenumbering_one _
  legEquiv := Equiv.refl _
  colour_comp _ := rfl
  mate_comm a := by
    have key : ∀ b : D.Ends, relabelEnd σ r (show D.numPoints = D.numPoints from rfl)
        (fun c => (1 : Equiv.Perm (Fin (D.numPoints c)))) (Equiv.refl (Fin D.numLegs)) b =
          D.vertexPerm σ r b := by
      rintro (⟨w, i⟩ | ⟨c, p⟩ | j) <;> rfl
    refine (key _).trans ?_
    rw [← rewire_mate]
    exact congrArg _ (key a).symm

/-- Two diagrams are isomorphic if one parametrisation of the ends fits both after permuting
vertices and legs and rotating vertices. -/
def Iso.ofParamRotate {D D' : JacobiDiagram X C} (σ : Fin D.numVertices ≃ Fin D'.numVertices)
    (r : Fin D.numVertices → Fin 3) (hk : D.numPoints = D'.numPoints)
    (τ : Fin D.numLegs ≃ Fin D'.numLegs) (hc : ∀ j, D'.colour (τ j) = D.colour j) {E : Type}
    (m : E → E) (f : E → D.Ends) (hf : Function.Surjective f) (f' : E → D'.Ends)
    (h : ∀ e, D.mate (f e) = f (m e)) (h' : ∀ e, D'.mate (f' e) = f' (m e))
    (hff : ∀ e, relabelEnd σ r hk (fun x => (1 : Equiv.Perm (Fin (D.numPoints x)))) τ
      (f e) = f' e) : D.Iso D' where
  vertexEquiv := σ
  rotation := r
  numPoints_eq := hk
  pointPerm _ := 1
  isRenumbering := X.isRenumbering_one
  legEquiv := τ
  colour_comp := hc
  mate_comm a := by
    obtain ⟨e, rfl⟩ := hf a
    rw [h, hff, hff, h']

/-- A permutation of the ends that commutes with the pairing changes nothing. -/
theorem rewire_eq_self {D : JacobiDiagram X C} {g : Equiv.Perm D.Ends}
    (h : ∀ a, g (D.mate a) = D.mate (g a)) : D.rewire g = D := by
  refine ext_of_mate rfl (funext fun a => ?_)
  exact (h _).trans (by rw [Equiv.apply_symm_apply])

theorem rewire_rewire (D : JacobiDiagram X C) (g h : Equiv.Perm D.Ends) :
    (D.rewire g).rewire h = D.rewire (h * g) := rfl

end JacobiDiagram

namespace JacobiSpace

variable (R : Type*) [CommRing R] {X : Skeleton} {C : Type*}

/-- The class of a diagram, zero if it has a closed component. -/
noncomputable def cls (D : JacobiDiagram X C) : StarredSpace R X C :=
  classMap R X C (Finsupp.single D 1)

variable {R}

theorem cls_of {D : JacobiDiagram X C} (h : D.HasNoClosedComponent) :
    cls R D = JacobiModule.mk D h :=
  classMap_single h

theorem cls_eq_of_iso {D D' : JacobiDiagram X C} (e : D.Iso D') : cls R D = cls R D' := by
  rw [← sub_eq_zero, cls, cls, ← map_sub]
  exact classMap_eq_zero (Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨D, D', ⟨e⟩, rfl⟩))))

theorem cls_flipVertex (D : JacobiDiagram X C) (w : Fin D.numVertices) :
    cls R (D.flipVertex w) = -cls R D := by
  rw [eq_neg_iff_add_eq_zero, add_comm, cls, cls, ← map_add]
  exact classMap_eq_zero (Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨D, w, rfl⟩))))

theorem cls_ihx (D : JacobiDiagram X C) {u : Fin D.numVertices} {i : Fin 3}
    {w : Fin D.numVertices} {j : Fin 3} (huw : u ≠ w)
    (h : D.mate (vertexEnd u i) = vertexEnd w j) :
    cls R D + cls R (D.rewire (D.ihxCycle u i w j)) +
      cls R (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)) = 0 := by
  simp only [cls, ← map_add]
  exact classMap_eq_zero
    (Submodule.subset_span (Or.inl (Or.inr ⟨D, u, i, w, j, huw, h, rfl⟩)))

theorem cls_stu (T : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < T.numPoints x) :
    cls R (T.mergePoints x p hp) = cls R T - cls R (T.swapPoints x p hp) := by
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm]
  simp only [cls, ← map_sub, ← map_add]
  exact classMap_eq_zero (Submodule.subset_span (Or.inr ⟨T, x, p, hp, rfl⟩))

theorem cls_rewire_vertexPerm (D : JacobiDiagram X C) (σ : Equiv.Perm (Fin D.numVertices))
    (r : Fin D.numVertices → Fin 3) : cls R (D.rewire (D.vertexPerm σ r)) = cls R D :=
  (cls_eq_of_iso (D.isoRewireVertexPerm σ r)).symm

/-- Exchanging two ends at one vertex changes the sign. -/
theorem cls_rewire_swap (D : JacobiDiagram X C) (w : Fin D.numVertices) {a b : Fin 3}
    (hab : a ≠ b) : cls R (D.rewire (Equiv.swap (vertexEnd w a) (vertexEnd w b))) = -cls R D := by
  let t : Fin 3 := -(a + b)
  let g : Equiv.Perm D.Ends := Equiv.swap (vertexEnd w a) (vertexEnd w b)
  let P : Equiv.Perm D.Ends := D.vertexPerm 1 fun u => if u = w then t else 0
  let F : Equiv.Perm D.Ends := Equiv.swap (vertexEnd w 1) (vertexEnd w 2)
  have hg : g = P * F * P⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    have key : ∀ a b i : Fin 3, a ≠ b →
        Equiv.swap a b (i + -(a + b)) = Equiv.swap 1 2 i + -(a + b) := by decide
    refine Equiv.ext fun e => ?_
    have hinj : Function.Injective fun i : Fin 3 => (vertexEnd w i : D.Ends) := fun i j h => by
      simpa using h
    rcases e with ⟨u, i⟩ | e
    · rcases eq_or_ne u w with rfl | hu
      · simp only [g, P, F, t, Equiv.Perm.mul_apply, vertexPerm_apply, Sum.map_inl,
          Equiv.Perm.coe_one, id_eq, if_true]
        rw [hinj.swap_apply, hinj.swap_apply]
        simp only [Sum.map_inl, if_true]
        exact congrArg (fun i : Fin 3 => (vertexEnd u i : D.Ends)) (key a b i hab)
      · simp [g, P, F, Equiv.swap_apply_def, hu]
    · simp [g, P, F, Equiv.swap_apply_def]
  have hinv : cls R (D.rewire P⁻¹) = cls R D := by
    refine (cls_rewire_vertexPerm (D.rewire P⁻¹) 1
      (fun u : Fin D.numVertices => if u = w then t else 0)).symm.trans ?_
    exact congrArg (cls R) ((rewire_rewire D P⁻¹ P).trans (by rw [mul_inv_cancel]; rfl))
  show cls R (D.rewire g) = _
  rw [hg]
  refine (cls_rewire_vertexPerm ((D.rewire P⁻¹).rewire F) 1
    (fun u : Fin D.numVertices => if u = w then t else 0)).trans ?_
  exact (cls_flipVertex (D.rewire P⁻¹) w).trans (congrArg Neg.neg hinv)

end JacobiSpace

end Canon.FiniteType
