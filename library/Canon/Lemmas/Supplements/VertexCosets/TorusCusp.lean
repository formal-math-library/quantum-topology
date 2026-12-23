/-
A generic decoration with a vertex that is fixed by a parabolic element.
-/
import Canon.Lemmas.Supplements.VertexCosets.Labels
import Canon.Lemmas.Supplements.VertexCosets.Plane
import Canon.Ptolemy.LiftedVertex

/-!
# A decoration of a gluing with a torus as vertex link

Three tetrahedra `A B C D`, `A C E D` and `A E B D` round the edge `A D` have six outer faces, which
are glued in pairs with the orders of the vertices kept. All vertices become one, and its link is a
torus. The vectors below at the five vertices have the pairwise determinants that the gluing asks
for. So they give a generic decorated representation, and the loop through the outer faces at `E`
fixes that vertex and has as value a matrix of `N` other than `1`.

Route: the five vectors are the frames.

## Main results

* `Supplements.VertexCosets.TorusCusp.exists_decoration`.
-/

noncomputable section

open Matrix TetrahedralGluing Ptolemy

namespace Supplements.VertexCosets.TorusCusp

/-- The gluing. -/
def gluing : TetrahedralGluing (Fin 3) where
  partner f := ![![(0, 3), (1, 2), (2, 1), (0, 0)], ![(2, 3), (2, 2), (0, 1), (2, 0)],
    ![(1, 3), (0, 2), (1, 1), (1, 0)]] f.1 f.2
  vertexMap f := ![(finRotate 4)⁻¹, Equiv.swap 1 2, Equiv.swap 1 2, finRotate 4] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

lemma gluing_isOrdered : gluing.IsOrdered := by
  unfold TetrahedralGluing.IsOrdered
  decide

/-- The matrix with the given entries. -/
def mat (a b c d : ℂ) (h : a * d - b * c = 1) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![a, b; c, d], (det_fin_two_of a b c d).trans h⟩

/-- Matrices whose first columns are the vectors at `A`, `B`, `C`, `D` and `E`. -/
def vector : Fin 5 → SpecialLinearGroup (Fin 2) ℂ :=
  ![mat 0 (-1) 1 0 (by norm_num), mat (-1 / 2) 0 (-1) (-2) (by norm_num),
    mat 1 0 1 1 (by norm_num), mat (-3 / 2) 0 (-1) (-2 / 3) (by norm_num), 1]

/-- The vertices of the tetrahedra among the five. -/
def corner : Fin 3 → Fin 4 → Fin 5 :=
  ![![0, 1, 2, 3], ![0, 2, 4, 3], ![0, 4, 1, 3]]

/-- The matrices that glue the outer faces. -/
def change : Fin 3 → Fin 4 → SpecialLinearGroup (Fin 2) ℂ :=
  ![![mat (-1) (-1 / 2) 0 (-1) (by norm_num), 1, 1, mat (-1) (1 / 2) 0 (-1) (by norm_num)],
    ![mat 1 1 0 1 (by norm_num), 1, 1, mat 0 (-1) 1 (-3 / 2) (by norm_num)],
    ![mat (-3 / 2) 1 (-1) 0 (by norm_num), 1, 1, mat 1 (-1) 0 1 (by norm_num)]]

lemma change_smul (t : Fin 3) (a i : Fin 4) (hi : i ≠ a) :
    change t a • (vector (corner (gluing.partner (t, a)).1 (gluing.vertexMap (t, a) i)) :
      SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = vector (corner t i) := by
  show ((change t a * vector (corner (gluing.partner (t, a)).1 (gluing.vertexMap (t, a) i)) :
      SpecialLinearGroup (Fin 2) ℂ) : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) = _
  rw [mk_eq_mk_iff]
  show ((change t a).1 * (vector (corner _ _)).1) 0 0 = _ ∧
    ((change t a).1 * (vector (corner _ _)).1) 1 0 = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases t <;> fin_cases a <;> fin_cases i <;> first
    | exact absurd rfl hi
    | (simp [gluing, change, vector, corner, mat, Equiv.swap_apply_def] <;> norm_num)

lemma vector_det_ne_zero (t : Fin 3) (i j : Fin 4) (hij : i < j) :
    ((vector (corner t i))⁻¹ * vector (corner t j) : SpecialLinearGroup (Fin 2) ℂ) 1 0 ≠ 0 := by
  rw [coe_inv_mul]
  fin_cases t <;> fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | (simp [vector, corner, mat] <;> norm_num)

/-- The frames. -/
def frames : gluing.FrameSystem (SpecialLinearGroup (Fin 2) ℂ)
    (SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2) where
  frame t i := vector (corner t i)
  isOrdered := gluing_isOrdered
  exists_match f := ⟨change f.1 f.2, fun i hi => change_smul f.1 f.2 i hi⟩
  free t _ _ hij _ hi hj := eq_one_of_smul_eq
    (q := fun i => (vector (corner t i) : SpecialLinearGroup (Fin 2) ℂ ⧸ unipotentSubgroup 2)) hij
    (fun _ _ h => cosetDet_ne_zero (fun _ => rfl) (vector_det_ne_zero t)
      (by simpa [Finset.sum_add_distrib] using h)) hi hj

/-- The holonomy of the frames. -/
def holonomy : PathTransport ↥(gluing.idealVerticesᶜ) (SpecialLinearGroup (Fin 2) ℂ) where
  toFun γ := frames.primitives.hol γ
  map_trans γ γ' := frames.primitives.hol_trans γ γ'
  map_homotopic h := frames.primitives.hol_eq_of_homotopic h

/-- The base point: the barycentre of the tetrahedron `A C E D`. -/
abbrev base : ↥(gluing.idealVerticesᶜ) := gluing.centre 1

/-- The decorated representation. -/
def decoration : DecoratedRepresentation gluing (ContinuousMap.id _) base 2 :=
  decorationOf holonomy frames (fun _ => congrArg _ (Path.ext rfl)) (MonoidHom.id _) id
    fun _ _ => rfl

/-- The loop round the vertex `E`: from `A C E D` to `A E B D` through the outer faces that are
glued to each other, and back through the common face. -/
def loop : Path base base :=
  (gluing.crossing (1, 0)).trans (gluing.crossing (2, 2))

lemma hol_crossing_eq (t : Fin 3) (a : Fin 4) :
    frames.primitives.hol (gluing.crossing (t, a)) = change t a := by
  rw [hol_crossing frames (t, a) (m := change t a) fun i hi => change_smul t a i hi,
    change_centrePoint, change_centrePoint, inv_one, mul_one, one_mul]

/-- **A decorated cusp.**  A generic decorated representation gives the coset `N` to a vertex that
is fixed by a loop with the value `1 1, 0 1`. -/
theorem exists_decoration :
    ∃ (d : DecoratedRepresentation gluing (ContinuousMap.id ↥(gluing.idealVerticesᶜ)) base 2)
      (v : LiftedVertex gluing (ContinuousMap.id ↥(gluing.idealVerticesᶜ)) base)
      (p : FundamentalGroup ↥(gluing.idealVerticesᶜ) base),
      d.IsGeneric ∧ d.vertexCoset v = (1 : SpecialLinearGroup (Fin 2) ℂ) ∧ p • v = v ∧
        (d.rep p).1 = !![1, 1; 0, 1] := by
  refine ⟨decoration, .mk 1 (.refl _) 2, (FundamentalGroup.fromPath (.mk loop))⁻¹, ?_, ?_, ?_, ?_⟩
  · refine DecoratedRepresentation.isGeneric_iff.2 fun t ξ p hp => ?_
    show cosetDet (fun i => (classTransport holonomy ξ * frames.change (centrePoint t)) •
      frames.frame t i) p ≠ 0
    rw [cosetDet_smul _ hp]
    exact cosetDet_ne_zero (fun _ => rfl) (vector_det_ne_zero t) hp
  · show (classTransport holonomy (.refl base) * frames.change (centrePoint 1)) •
      frames.frame 1 2 = _
    rw [classTransport_refl, change_centrePoint, one_mul, one_smul]
    rfl
  · have h₁ : (LiftedVertex.mk 1 (.refl _) 2 : LiftedVertex gluing (ContinuousMap.id _) base) =
        .mk 2 (.mk (gluing.crossing (1, 0))) 1 :=
      (Quot.sound ⟨0, by decide, rfl⟩ : _ = Quot.mk _ _).trans
        (congrArg (LiftedVertex.mk 2 · 1) (Path.Homotopic.Quotient.refl_trans _))
    have h₂ : (LiftedVertex.mk 2 (.mk (gluing.crossing (1, 0))) 1 :
        LiftedVertex gluing (ContinuousMap.id _) base) = .mk 1 (.mk loop) 2 :=
      Quot.sound ⟨2, by decide, rfl⟩
    refine Eq.trans ?_ (h₁.trans h₂).symm
    refine congrArg (LiftedVertex.mk 1 · 2) ?_
    rw [inv_inv]
    exact Path.Homotopic.Quotient.trans_refl _
  · have h : holonomy.toFun loop = change 1 0 * change 2 2 :=
      (frames.primitives.hol_trans _ _).trans
        (congrArg₂ (· * ·) (hol_crossing_eq 1 0) (hol_crossing_eq 2 2))
    show (classTransport holonomy (FundamentalGroup.toPath
      (FundamentalGroup.fromPath (.mk loop))⁻¹⁻¹)).1 = _
    rw [inv_inv]
    refine (congrArg Subtype.val (h.trans (mul_one _))).trans rfl

end Supplements.VertexCosets.TorusCusp

end
