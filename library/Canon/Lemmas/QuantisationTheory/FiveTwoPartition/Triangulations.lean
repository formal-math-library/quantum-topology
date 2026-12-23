import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.HTriangulation
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Ideal
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Tables

/-!
# The triangulations of `5₂`: faces, edges and gauge invariance

The ideal triangulation of the complement of `5₂` has three tetrahedra of one sign `s`, six faces
and three edges; the H-triangulation has a fourth one of sign `-s`, eight faces and five edges,
one of which, that of the knot, is formed by a single edge of the fourth tetrahedron.

## Main results

* `QuantisationTheory.FiveTwo.IsIdealTriangulation.angle_eq_of_isFullyBalanced`
* `QuantisationTheory.FiveTwo.IsIdealTriangulation.isGaugeInvariant`
* `QuantisationTheory.FiveTwo.IsHTriangulation.tendsto_deformation`
-/

noncomputable section

open QuantumTeichmuller TuraevViro Filter
open scoped Real Topology

namespace QuantisationTheory.FiveTwo

/-- The gluings of the sides in the ideal triangulation. -/
def idealPartner : Fin 3 → Fin 4 → Fin 3 × Fin 4 :=
  ![![(2, 3), (2, 2), (1, 3), (1, 0)], ![(0, 3), (2, 0), (2, 1), (0, 2)],
    ![(1, 1), (1, 2), (0, 1), (0, 0)]]

/-- The gluings of the sides in the H-triangulation. -/
def hPartner : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(0, 1), (0, 0), (2, 0), (1, 3)], ![(3, 3), (3, 2), (2, 3), (0, 3)],
    ![(0, 2), (3, 0), (3, 1), (1, 2)], ![(2, 1), (2, 2), (1, 1), (1, 0)]]

/-- The edges of the tetrahedra of the ideal triangulation. -/
def idealEdges : Fin 3 → Fin 6 → Fin 3 :=
  ![![0, 1, 2, 1, 0, 2], ![0, 2, 2, 0, 1, 1], ![1, 0, 2, 2, 2, 1]]

/-- The edges of the tetrahedra of the H-triangulation, `0` being that of the knot. -/
def hEdges : Fin 4 → Fin 6 → Fin 5 :=
  ![![1, 2, 3, 2, 3, 0], ![1, 2, 4, 2, 1, 4], ![1, 4, 4, 1, 3, 3], ![2, 1, 4, 4, 4, 3]]

variable {X : OrderedTriangulation}

/-- `τ` numbers the tetrahedra of a copy of the ideal triangulation, all of sign `s`. -/
structure IsIdealTriangulation (X : OrderedTriangulation) (τ : Fin 3 ≃ X.Tet) (s : ℤˣ) : Prop where
  /-- The signs. -/
  sign_eq : ∀ k, X.sign (τ k) = s
  /-- The gluings. -/
  partner_eq : ∀ k i, X.partner (τ k, i) = (τ (idealPartner k i).1, (idealPartner k i).2)

/-- `τ` numbers the tetrahedra of a copy of the H-triangulation, the first of sign `-s` and the
others of sign `s`. -/
structure IsHTriangulation (X : OrderedTriangulation) (τ : Fin 4 ≃ X.Tet) (s : ℤˣ) : Prop where
  /-- The sign of the first tetrahedron. -/
  sign_zero : X.sign (τ 0) = -s
  /-- The other signs. -/
  sign_succ : ∀ k : Fin 3, X.sign (τ k.succ) = s
  /-- The gluings. -/
  partner_eq : ∀ k i, X.partner (τ k, i) = (τ (hPartner k i).1, (hPartner k i).2)

/-- The gauge invariant combination of the angles of the ideal triangulation. -/
def idealForm (τ : Fin 3 ≃ X.Tet) : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f (τ 0) 0 - f (τ 0) 2 + f (τ 1) 1 - f (τ 2) 0
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' r f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The sum over a pair of opposite edges in the numbering. -/
theorem pairSum_eq (X : OrderedTriangulation) (g : X.Edge → ℝ) (t : X.Tet) (j : Fin 3) :
    X.pairSum g t j = ∑ q, if pairNumber q = j then g (X.edge t (tetEdge q)) else 0 := by
  rw [OrderedTriangulation.pairSum, ← (Equiv.ofBijective tetEdge tetEdge_bijective).sum_comp]
  simp [parameterIndex_tetEdge]

namespace IsIdealTriangulation

variable {τ : Fin 3 ≃ X.Tet} {s : ℤˣ}

/-- The faces. -/
theorem exists_faces (h : IsIdealTriangulation X τ s) :
    ∃ e : Fin 6 ≃ X.Face, ∀ k i, X.face (τ k) i = e (idealFaces k i) :=
  exists_faceEquiv τ h.partner_eq idealFaces (by decide) (by decide) (by decide)

/-- The edges. -/
theorem exists_edges (h : IsIdealTriangulation X τ s) :
    ∃ E : Fin 3 ≃ X.Edge, ∀ k q, X.edge (τ k) (tetEdge q) = E (idealEdges k q) :=
  exists_edgeEquiv τ h.partner_eq (by decide) idealEdges (by decide)
    ![(0, 0), (0, 1), (0, 2)]
    (fun x => (![![(0, 0), (0, 1), (0, 2), (2, 0), (1, 3), (2, 3)],
      ![(0, 0), (0, 2), (2, 2), (0, 0), (0, 1), (0, 3)],
      ![(0, 1), (1, 0), (0, 2), (1, 1), (1, 2), (1, 4)]] :
        Fin 3 → Fin 6 → Fin 3 × Fin 6) x.1 x.2)
    (fun x => (![![0, 0, 0, 2, 2, 3], ![1, 1, 2, 1, 1, 3], ![1, 2, 1, 2, 3, 2]] :
      Fin 3 → Fin 6 → ℕ) x.1 x.2)
    (by decide) (by unfold TableStep; decide)

/-- A fully balanced shape satisfies the two balancing equations. -/
theorem angle_eq_of_isFullyBalanced (h : IsIdealTriangulation X τ s) {α : X.Shape}
    (hα : α.IsFullyBalanced) :
    2 * α.angle (τ 2) 0 = α.angle (τ 0) 0 + α.angle (τ 1) 2 ∧
      α.angle (τ 2) 1 = α.angle (τ 0) 2 + α.angle (τ 1) 1 := by
  obtain ⟨E, hE⟩ := h.exists_edges
  have hs : ∀ k, α.angle (τ k) 0 + α.angle (τ k) 1 + α.angle (τ k) 2 = π := fun k => by
    rw [← α.sum_angle (τ k), Fin.sum_univ_three]
  have w0 := (hα (E 0)).2
  have w1 := (hα (E 1)).2
  rw [weight_eq_sum τ hE] at w0 w1
  simp [Fin.sum_univ_succ, idealEdges, pairNumber] at w0 w1
  constructor <;> linarith [hs 0, hs 1, hs 2]

/-- **Gauge invariance** of the combination of the angles. -/
theorem isGaugeInvariant (h : IsIdealTriangulation X τ s) :
    X.IsGaugeInvariant (idealForm τ) := by
  rintro α β ℓ ℓ' ⟨g, -, hβ, -⟩
  obtain ⟨E, hE⟩ := h.exists_edges
  simp only [idealForm, LinearMap.coe_mk, AddHom.coe_mk, hβ, OrderedTriangulation.cyclicDiff,
    h.sign_eq, pairSum_eq, hE]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) - 1 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) - 1 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) - 1 = 1 from rfl]
  simp [Fin.sum_univ_succ, idealEdges, pairNumber]
  ring

end IsIdealTriangulation

namespace IsHTriangulation

variable {τ : Fin 4 ≃ X.Tet} {s : ℤˣ}

/-- The faces. -/
theorem exists_faces (h : IsHTriangulation X τ s) :
    ∃ e : Fin 8 ≃ X.Face, ∀ k i, X.face (τ k) i = e (hFaces k i) :=
  exists_faceEquiv τ h.partner_eq hFaces (by decide) (by decide) (by decide)

/-- The edges. -/
theorem exists_edges (h : IsHTriangulation X τ s) :
    ∃ E : Fin 5 ≃ X.Edge, ∀ k q, X.edge (τ k) (tetEdge q) = E (hEdges k q) :=
  exists_edgeEquiv τ h.partner_eq (by decide) hEdges (by decide)
    ![(0, 5), (0, 0), (0, 1), (0, 2), (1, 2)]
    (fun x => (![![(0, 0), (0, 1), (0, 2), (0, 1), (0, 2), (0, 5)],
      ![(0, 0), (0, 1), (1, 2), (0, 3), (2, 3), (3, 3)],
      ![(1, 0), (1, 2), (3, 2), (0, 0), (0, 2), (0, 4)],
      ![(1, 1), (1, 4), (1, 2), (2, 1), (2, 2), (2, 4)]] :
        Fin 4 → Fin 6 → Fin 4 × Fin 6) x.1 x.2)
    (fun x => (![![0, 0, 0, 1, 1, 0], ![1, 1, 0, 2, 2, 3], ![2, 1, 2, 1, 1, 2],
      ![2, 3, 1, 2, 3, 2]] : Fin 4 → Fin 6 → ℕ) x.1 x.2)
    (by decide) (by unfold TableStep; decide)

/-- The weight of the edge of the knot is an angle of the first tetrahedron. -/
theorem weight_knot (h : IsHTriangulation X τ s) (α : X.Shape) :
    α.weight (X.edge (τ 0) (tetEdge 5)) = α.angle (τ 0) 0 := by
  obtain ⟨E, hE⟩ := h.exists_edges
  rw [hE, weight_eq_sum τ hE]
  simp [Fin.sum_univ_succ, hEdges, pairNumber]

open Classical in
/-- As the weight of the knot tends to `0` and the others to `2π`, the deformations of the profile
and the angle at the knot tend to `0`. -/
theorem tendsto_deformation (h : IsHTriangulation X τ s) {L : Filter X.Shape}
    (hL : ∀ d, Tendsto (fun α : X.Shape => α.weight d) L
      (𝓝 (Function.update (fun _ : X.Edge => 2 * π) (X.edge (τ 0) (tetEdge 5)) 0 d))) :
    Tendsto (fun α : X.Shape => α.angle (τ 1) 0 / π - α.angle (τ 3) 0 / π) L (𝓝 0) ∧
    Tendsto (fun α : X.Shape => α.angle (τ 2) 2 / π - α.angle (τ 3) 0 / π) L (𝓝 0) ∧
    Tendsto (fun α : X.Shape => α.angle (τ 1) 2 / π +
        (1 - α.angle (τ 2) 0 / π - α.angle (τ 2) 2 / π) -
        (1 - α.angle (τ 3) 0 / π - α.angle (τ 3) 2 / π)) L (𝓝 0) := by
  classical
  obtain ⟨E, hE⟩ := h.exists_edges
  have hne : ∀ c : Fin 5, c ≠ 0 → E c ≠ X.edge (τ 0) (tetEdge 5) := fun c hc => by
    rw [hE]
    exact E.injective.ne hc
  have t0 := hL (X.edge (τ 0) (tetEdge 5))
  have t1 := hL (E 1)
  have t2 := hL (E 2)
  have t3 := hL (E 3)
  rw [Function.update_of_ne (hne 1 (by decide))] at t1
  rw [Function.update_of_ne (hne 2 (by decide))] at t2
  rw [Function.update_of_ne (hne 3 (by decide))] at t3
  rw [Function.update_self] at t0
  have hs : ∀ (α : X.Shape) k, α.angle (τ k) 1 = π - α.angle (τ k) 0 - α.angle (τ k) 2 :=
    fun α k => by
      have := α.sum_angle (τ k)
      rw [Fin.sum_univ_three] at this
      linarith
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have := ((((tendsto_const_nhds (x := 2 * π)).sub t0).sub t2).div_const π)
    simp only [sub_zero, sub_self, zero_div] at this
    refine this.congr fun α => ?_
    rw [h.weight_knot, weight_eq_sum τ hE]
    simp [Fin.sum_univ_succ, hEdges, pairNumber, hs]
    field_simp
    ring
  · have := ((((tendsto_const_nhds (x := 2 * π)).sub t0).sub t3).div_const π)
    simp only [sub_zero, sub_self, zero_div] at this
    refine this.congr fun α => ?_
    rw [h.weight_knot, weight_eq_sum τ hE]
    simp [Fin.sum_univ_succ, hEdges, pairNumber, hs]
    field_simp
    ring
  · have := ((((tendsto_const_nhds (x := 2 * π)).add t0).sub t1).div_const π)
    simp only [add_zero, sub_self, zero_div] at this
    refine this.congr fun α => ?_
    rw [h.weight_knot, weight_eq_sum τ hE]
    simp [Fin.sum_univ_succ, hEdges, pairNumber, hs]
    field_simp
    ring

end IsHTriangulation

end QuantisationTheory.FiveTwo

end
