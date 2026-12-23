import Canon.Lemmas.QuantumTeichmuller.DoubledTetrahedron
import Canon.Published3.Triangulation.Relabelling

/-!
# The double of a tetrahedron with one half renumbered

A positive and a negative tetrahedron glued along their boundaries are a triangulation of the
sphere.  If the vertices `0, 1, 2, 3` of the second one are renamed `2, 3, 0, 1`, an even
permutation, the signs stay, and the side opposite to `i` is glued to the side opposite to `i + 2`,
as in the triangulation of the complement of the figure-eight knot.  But the gluing maps do not keep
the order of the vertices, and the six edges of a tetrahedron are not identified.

## Main results

* `QuantumTeichmuller.DoubledTetrahedron.renumberedDouble`: this triangulation of the sphere.
* `QuantumTeichmuller.DoubledTetrahedron.exists_renumberedHalf`: its signs.
* `QuantumTeichmuller.DoubledTetrahedron.eq_of_renumberedDouble_edge_eq`: its edges.
-/

noncomputable section

open TuraevViro Published3
open scoped Manifold

namespace QuantumTeichmuller.DoubledTetrahedron

/-- The double of a tetrahedron, the vertices of its second half renamed by `i ↦ i + 2`. -/
def renumberedDouble : GluedTetrahedra ↥(Set.range (doublePoint fun _ => False)) :=
  relabelledTriangulation (doubleGlued fun _ => False) (Equiv.refl (Fin 2))
    ![1, Equiv.addRight (2 : Fin 4)]

/-- The side of the first half opposite to `i` is glued to the side of the second half opposite to
`i + 2`. -/
theorem renumberedDouble_side (i : Fin 4) :
    renumberedDouble.side (i, false) = ((0 : Fin 2), i) ∧
      renumberedDouble.side (i, true) = ((1 : Fin 2), i + 2) :=
  ⟨rfl, rfl⟩

/-- The change of the coordinates at the vertices `1`, `2`, `3` when the vertices are renamed by
`i ↦ i + 2`: its linear part. -/
def renumberLinear : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  have h : Function.Involutive fun y : EuclideanSpace ℝ (Fin 3) =>
      (WithLp.toLp 2 ![y 2, -(y 0 + y 1 + y 2), y 0] : EuclideanSpace ℝ (Fin 3)) := fun y => by
    ext i
    fin_cases i <;> simp
  LinearEquiv.toContinuousLinearEquiv <| LinearEquiv.ofInvolutive
    { toFun := fun y => WithLp.toLp 2 ![y 2, -(y 0 + y 1 + y 2), y 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r a => by ext i; fin_cases i <;> simp; ring } h

theorem renumberLinear_apply (y : EuclideanSpace ℝ (Fin 3)) :
    renumberLinear y = WithLp.toLp 2 ![y 2, -(y 0 + y 1 + y 2), y 0] :=
  rfl

theorem det_renumberLinear : LinearMap.det renumberLinear.toLinearEquiv.toLinearMap = 1 := by
  rw [← LinearMap.det_conj _ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)), ← LinearMap.det_toMatrix',
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, renumberLinear_apply]

/-- The first half has the sign `1`, the second `-1`, as maps of the barycentric coordinates at
their vertices `1`, `2`, `3`. -/
theorem exists_renumberedHalf (t : Fin 2) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : truncatedTetrahedron (renumberedDouble.ideal t)),
        (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) →
          g y = (renumberedDouble.homeo (Quot.mk _ ⟨t, x⟩) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      (Manifold.sphereOrientation 3).HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4)
        ((![1, -1] : Fin 2 → ℤ) t) := by
  fin_cases t
  · exact ⟨halfMap (fun _ => False) 0, fun y x hx => halfMap_eq 0 y x hx, halfMap_hasLocalSign 0⟩
  · let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    refine ⟨fun y => halfMap (fun _ => False) 1 (renumberLinear y + c), fun y x hx => ?_, ?_⟩
    · have hs := x.2.1.2
      rw [Fin.sum_univ_four] at hs
      have h1 : (x : Fin 4 → ℝ) 1 = y 0 := hx 0
      have h2 : (x : Fin 4 → ℝ) 2 = y 1 := hx 1
      have h3 : (x : Fin 4 → ℝ) 3 = y 2 := hx 2
      refine halfMap_eq 1 _ ⟨(x : Fin 4 → ℝ) ∘ Equiv.addRight (2 : Fin 4),
        comp_mem_truncatedTetrahedron _ (fun _ h => h) x.2⟩ fun i => ?_
      fin_cases i
      · simpa [renumberLinear_apply, c] using h3
      · have : (x : Fin 4 → ℝ) 0 = -(y 0 + y 1 + y 2) + 1 := by
          rw [← h1, ← h2, ← h3]
          linear_combination hs
        simpa [renumberLinear_apply, c] using this
      · simpa [renumberLinear_apply, c] using h1
    · have e : renumberLinear (WithLp.toLp 2 fun _ => 1 / 4) + c = WithLp.toLp 2 fun _ => 1 / 4 := by
        ext i
        fin_cases i <;> simp [renumberLinear_apply, c]
        norm_num
      have h := halfMap_hasLocalSign (I := fun _ => False) 1
      rw [← e] at h
      simpa using h.comp_linear_add renumberLinear c
        (Or.inl ⟨rfl, by rw [det_renumberLinear]; exact one_pos⟩)

/-- Two edges of the first half are never identified. -/
theorem eq_of_renumberedDouble_edge_eq {s s' : TetEdge}
    (h : renumberedDouble.edge (0 : Fin 2) s = renumberedDouble.edge (0 : Fin 2) s') : s = s' := by
  have key := congrArg (Quot.lift (fun x : Fin 2 × TetEdge =>
    if x.1 = 0 then x.2.1 else x.2.1.image (Equiv.addRight (2 : Fin 4))) ?_) h
  · exact Subtype.ext key
  rintro ⟨u, a⟩ ⟨u', a'⟩ ⟨f, hu, -, hu', ha'⟩
  obtain rfl : u = 0 := hu
  obtain rfl : u' = 1 := hu'
  have ha : a'.1 = a.1.image (Equiv.addRight (2 : Fin 4)) := ha'
  have hs : ∀ b : Finset (Fin 4),
      (b.image (Equiv.addRight (2 : Fin 4))).image (Equiv.addRight (2 : Fin 4)) = b := by decide
  change a.1 = a'.1.image (Equiv.addRight (2 : Fin 4))
  rw [ha, hs]

end QuantumTeichmuller.DoubledTetrahedron

end
