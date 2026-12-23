/-
Cusps of small ideal triangulations.
-/
import Canon.Lemmas.ThreeDIndex.Models
import Canon.ThreeDIndex.CuspTriangulation

/-!
# The cusps of the small examples

* The classes of cusps and of cusp vertices of the small examples.
* `mem_peripheralBoundaries_iff`: boundaries on the figure-eight cusp have both periods zero.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples
open FigureEightCusp (ofValues)

/-- The figure-eight triangulation has one cusp. -/
def figureEightCuspEquiv : figureEight.Cusp ≃ Fin 1 :=
  quotEquiv (fun _ => 0) (fun _ _ _ => rfl) (fun _ => (false, 0))
    (fun x => if x.1 then ![3, 1, 1, 3] x.2 else ![0, 2, 4, 2] x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- The vertex of the cusp triangulation of the figure-eight knot at a corner, by its number. -/
@[reducible] def vertexNumber (x : Bool × Fin 4 × Fin 4) : Fin 4 :=
  if x.1 then ![![0, 3, 3, 0], ![1, 0, 2, 1], ![1, 0, 0, 0], ![2, 3, 2, 0]] x.2.1 x.2.2
  else ![![0, 0, 1, 1], ![2, 0, 1, 2], ![3, 3, 0, 2], ![3, 0, 0, 0]] x.2.1 x.2.2

/-- Its cusp triangulation has four vertices. -/
def figureEightVertexEquiv : figureEight.CuspVertex ≃ Fin 4 :=
  quotEquiv (fun x => vertexNumber x.1) (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(false, 0, 1), (false, 0, 2), (false, 1, 0), (false, 2, 0)] v, by
      revert v; decide⟩)
    (fun x => if x.1.1 then
      ![![0, 3, 1, 3], ![3, 0, 1, 1], ![1, 1, 0, 1], ![3, 1, 1, 0]] x.1.2.1 x.1.2.2
      else ![![0, 0, 0, 2], ![0, 0, 2, 2], ![0, 2, 0, 2], ![2, 2, 2, 0]] x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The cusp of the oriented double at a vertex of one of the two tetrahedra. -/
@[reducible] def doubleCusp (x : Bool × Fin 4) : Fin 4 :=
  if x.1 then Equiv.swap 0 1 x.2 else x.2

/-- The oriented double has one cusp at each vertex of the tetrahedron. -/
def doubleCuspEquiv : orientedDouble.Cusp ≃ Fin 4 :=
  quotEquiv doubleCusp (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    (fun a => (false, a)) (fun x => if x.1 then 1 else 0)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- Its cusp triangulations have a vertex for each corner of a tetrahedron. -/
def doubleVertexEquiv : orientedDouble.CuspVertex ≃ {x : Fin 4 × Fin 4 // x.1 ≠ x.2} :=
  quotEquiv (fun x => ⟨(doubleCusp (x.1.1, x.1.2.1), doubleCusp (x.1.1, x.1.2.2)), by
      revert x; decide +kernel⟩)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun x => ⟨(false, x.1.1, x.1.2), x.2⟩) (fun x => if x.1.1 then 1 else 0)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

open Finset in
open scoped Classical in
/-- The Euler characteristics of the cusps, read off a numbering of cusps and vertices. -/
theorem forall_two_mul_card_iff {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {κ μ : Type*} [Fintype κ] [DecidableEq μ] (e : T.CuspVertex ≃ κ) (e' : T.Cusp ≃ μ) (g : κ → μ)
    (hg : ∀ x : T.Corner, e' (T.cuspAt x.1.1 x.1.2.1) = g (e (T.vertexAt x))) :
    (∀ h : T.Cusp, 2 * #{v : T.CuspVertex | CuspVertex.cusp T v = h} =
        #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = h}) ↔
      ∀ i : μ, 2 * #{k : κ | g k = i} = #{x : T.Tet × Fin 4 | e' (T.cuspAt x.1 x.2) = i} := by
  have hv : ∀ v, e' (CuspVertex.cusp T v) = g (e v) := Quot.ind hg
  have h₁ : ∀ i, #{v : T.CuspVertex | CuspVertex.cusp T v = e'.symm i} = #{k : κ | g k = i} :=
    fun i => Finset.card_equiv e fun v => by simp [Equiv.eq_symm_apply, hv]
  have h₂ : ∀ i, #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = e'.symm i} =
      #{x : T.Tet × Fin 4 | e' (T.cuspAt x.1 x.2) = i} :=
    fun i => congrArg Finset.card (Finset.filter_congr fun x _ => by simp [Equiv.eq_symm_apply])
  refine ⟨fun H i => ?_, fun H h => ?_⟩
  · rw [← h₁, ← h₂]
    exact H _
  · have := H (e' h)
    rwa [← h₁, ← h₂, Equiv.symm_apply_apply] at this

/-- The number of the cusp at a vertex of a tetrahedron of `twistedDouble`. -/
@[reducible] def twistedDoubleCuspNumber (x : Bool × Fin 4) : Fin 1 :=
  if x.1 then ![0, 0, 0, 0] x.2
    else ![0, 0, 0, 0] x.2

/-- The number of the vertex at a corner of `twistedDouble`. -/
@[reducible] def twistedDoubleVertexNumber (x : Bool × Fin 4 × Fin 4) : Fin 4 :=
  if x.1 then ![![0, 1, 0, 1], ![0, 0, 3, 0], ![1, 2, 0, 3], ![0, 1, 2, 0]] x.2.1 x.2.2
    else ![![0, 0, 1, 0], ![1, 0, 2, 1], ![0, 3, 0, 2], ![1, 0, 3, 0]] x.2.1 x.2.2

/-- The cusps of `twistedDouble`. -/
def twistedDoubleCuspEquiv : twistedDouble.Cusp ≃ Fin 1 :=
  quotEquiv twistedDoubleCuspNumber (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    ![(false, 0)]
    (fun x => if x.1 then ![1, 1, 3, 3] x.2
    else ![0, 2, 2, 2] x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

/-- The vertices of the cusp triangulation of `twistedDouble`. -/
def twistedDoubleVertexEquiv : twistedDouble.CuspVertex ≃ Fin 4 :=
  quotEquiv (fun x => twistedDoubleVertexNumber x.1) (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(false, 0, 1), (false, 0, 2), (false, 1, 2), (false, 2, 1)] v, by
      revert v; decide⟩)
    (fun x => if x.1.1 then ![![0, 1, 1, 1], ![1, 0, 1, 3], ![3, 1, 0, 1], ![3, 3, 1, 0]] x.1.2.1 x.1.2.2
    else ![![0, 0, 0, 2], ![2, 0, 0, 2], ![2, 0, 0, 2], ![4, 4, 2, 0]] x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The number of the cusp at a vertex of a tetrahedron of `nonorientable`. -/
@[reducible] def nonorientableCuspNumber (x : Fin 1 × Fin 4) : Fin 1 :=
  (![
      ![0, 0, 0, 0]] : Fin 1 → Fin 4 → _) x.1 x.2

/-- The number of the vertex at a corner of `nonorientable`. -/
@[reducible] def nonorientableVertexNumber (x : Fin 1 × Fin 4 × Fin 4) : Fin 2 :=
  (![
      ![![0, 0, 0, 1], ![1, 0, 1, 1], ![1, 0, 0, 1], ![0, 0, 0, 0]]] : Fin 1 → Fin 4 → Fin 4 → _) x.1 x.2.1 x.2.2

/-- The cusps of `nonorientable`. -/
def nonorientableCuspEquiv : nonorientable.Cusp ≃ Fin 1 :=
  quotEquiv nonorientableCuspNumber (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    ![(0, 0)]
    (fun x => (![
      ![0, 2, 1, 1]] : Fin 1 → Fin 4 → _) x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

/-- The vertices of the cusp triangulation of `nonorientable`. -/
def nonorientableVertexEquiv : nonorientable.CuspVertex ≃ Fin 2 :=
  quotEquiv (fun x => nonorientableVertexNumber x.1) (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 3)] v, by
      revert v; decide⟩)
    (fun x => (![
      ![![0, 0, 2, 0], ![3, 0, 2, 2], ![1, 1, 0, 1], ![3, 1, 2, 0]]] : Fin 1 → Fin 4 → Fin 4 → _) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The number of the cusp at a vertex of a tetrahedron of `unbalanced`. -/
@[reducible] def unbalancedCuspNumber (x : Fin 3 × Fin 4) : Fin 2 :=
  (![
      ![0, 0, 0, 0], 
      ![1, 1, 1, 1], 
      ![1, 1, 1, 1]] : Fin 3 → Fin 4 → _) x.1 x.2

/-- The number of the vertex at a corner of `unbalanced`. -/
@[reducible] def unbalancedVertexNumber (x : Fin 3 × Fin 4 × Fin 4) : Fin 6 :=
  (![
      ![![0, 0, 0, 1], ![2, 0, 2, 0], ![2, 0, 0, 0], ![3, 2, 2, 0]], 
      ![![0, 4, 5, 5], ![5, 0, 4, 4], ![4, 5, 0, 5], ![4, 5, 4, 0]], 
      ![![0, 5, 4, 5], ![4, 0, 5, 4], ![5, 4, 0, 4], ![4, 5, 5, 0]]] : Fin 3 → Fin 4 → Fin 4 → _) x.1 x.2.1 x.2.2

/-- The cusps of `unbalanced`. -/
def unbalancedCuspEquiv : unbalanced.Cusp ≃ Fin 2 :=
  quotEquiv unbalancedCuspNumber (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    ![(0, 0), (1, 0)]
    (fun x => (![
      ![0, 2, 1, 3], 
      ![0, 2, 1, 2], 
      ![1, 1, 2, 2]] : Fin 3 → Fin 4 → _) x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

/-- The vertices of the cusp triangulation of `unbalanced`. -/
def unbalancedVertexEquiv : unbalanced.CuspVertex ≃ Fin 6 :=
  quotEquiv (fun x => unbalancedVertexNumber x.1) (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 3), (0, 1, 0), (0, 3, 0), (1, 0, 1), (1, 0, 2)] v, by
      revert v; decide⟩)
    (fun x => (![
      ![![0, 0, 1, 0], ![0, 0, 2, 2], ![1, 2, 0, 1], ![0, 2, 1, 0]], 
      ![![0, 0, 0, 4], ![5, 0, 2, 3], ![5, 5, 0, 1], ![3, 2, 4, 0]], 
      ![![0, 4, 1, 3], ![1, 0, 1, 5], ![6, 6, 0, 2], ![4, 2, 3, 0]]] : Fin 3 → Fin 4 → Fin 4 → _) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The number of the cusp at a vertex of a tetrahedron of `foldedTetrahedron`. -/
@[reducible] def foldedTetrahedronCuspNumber (x : Fin 1 × Fin 4) : Fin 1 :=
  (![
      ![0, 0, 0, 0]] : Fin 1 → Fin 4 → _) x.1 x.2

/-- The number of the vertex at a corner of `foldedTetrahedron`. -/
@[reducible] def foldedTetrahedronVertexNumber (x : Fin 1 × Fin 4 × Fin 4) : Fin 4 :=
  (![
      ![![0, 0, 1, 2], ![1, 0, 3, 0], ![0, 2, 0, 1], ![3, 1, 0, 0]]] : Fin 1 → Fin 4 → Fin 4 → _) x.1 x.2.1 x.2.2

/-- The cusps of `foldedTetrahedron`. -/
def foldedTetrahedronCuspEquiv : foldedTetrahedron.Cusp ≃ Fin 1 :=
  quotEquiv foldedTetrahedronCuspNumber (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    ![(0, 0)]
    (fun x => (![
      ![0, 1, 1, 2]] : Fin 1 → Fin 4 → _) x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

/-- The vertices of the cusp triangulation of `foldedTetrahedron`. -/
def foldedTetrahedronVertexEquiv : foldedTetrahedron.CuspVertex ≃ Fin 4 :=
  quotEquiv (fun x => foldedTetrahedronVertexNumber x.1) (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 2)] v, by
      revert v; decide⟩)
    (fun x => (![
      ![![0, 0, 0, 0], ![1, 0, 0, 1], ![1, 1, 0, 1], ![1, 2, 2, 0]]] : Fin 1 → Fin 4 → Fin 4 → _) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

open FigureEightCusp in
/-- The two periods of a cycle on the cusp of the figure-eight knot: its crossings with two
closed transversals. -/
@[reducible] def periods (φ : Bool → Fin 4 → Fin 4 → ℤ) : ℤ × ℤ :=
  (-(φ false 1 0 + φ false 2 0 + φ false 0 2 + φ false 3 2), -φ false 3 0)

/-- The vertex at the first end of a side of the cusp triangulation of the figure-eight knot. -/
@[reducible] def sideStart (t : Bool) (a b : Fin 4) : Fin 4 :=
  if t then ![![0, 3, 0, 3], ![1, 0, 1, 2], ![0, 0, 0, 1], ![2, 2, 3, 0]] a b
  else ![![0, 1, 1, 0], ![2, 0, 2, 1], ![3, 2, 0, 3], ![0, 3, 0, 0]] a b

/-- The vertex at the second end of a side. -/
@[reducible] def sideEnd (t : Bool) (a b : Fin 4) : Fin 4 :=
  if t then ![![0, 0, 3, 3], ![2, 0, 1, 1], ![0, 1, 0, 0], ![3, 2, 2, 0]] a b
  else ![![0, 1, 0, 1], ![1, 0, 2, 2], ![2, 3, 0, 3], ![0, 0, 3, 0]] a b

/-- The flux of a combination of vertex circles of the figure-eight cusp. -/
theorem sideFlux_vertexWeight (u : Fin 4 → ℤ) (t : Bool) (a b : Fin 4) :
    figureEight.sideFlux (figureEight.vertexWeight fun v => u (figureEightVertexEquiv v)) t a b =
      u (sideStart t a b) - u (sideEnd t a b) := by
  have huniq : ∀ π : Equiv.Perm (Fin 4), ∀ t, Equiv.Perm.sign π = 1 →
      vertexNumber (t, π 0, π 2) = sideStart t (π 0) (π 1) ∧
        vertexNumber (t, π 0, π 3) = sideEnd t (π 0) (π 1) := by
    decide +kernel
  have hone : ∀ a b : Fin 4, a ≠ b → ∃ π₀ : Equiv.Perm (Fin 4),
      ({π | Equiv.Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b} : Finset (Equiv.Perm (Fin 4))) = {π₀} := by
    decide +kernel
  have hdiag : ∀ a t, sideStart t a a = sideEnd t a a := by decide
  unfold sideFlux
  rcases eq_or_ne a b with rfl | hne
  · rw [hdiag, sub_self]
    refine Finset.sum_eq_zero fun π hπ => ?_
    obtain ⟨-, -, h0, h1⟩ := Finset.mem_filter.1 hπ
    exact absurd (π.injective (h0.trans h1.symm)) (by decide)
  obtain ⟨π, hπ⟩ := hone a b hne
  have hm : π ∈ ({π} : Finset (Equiv.Perm (Fin 4))) := Finset.mem_singleton_self π
  rw [← hπ] at hm
  rw [hπ, Finset.sum_singleton]
  obtain ⟨-, hs, rfl, rfl⟩ := Finset.mem_filter.1 hm
  have h2 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h3 : π 0 ≠ π 3 := π.injective.ne (by decide)
  simp only [vertexWeight, dif_pos h2, dif_pos h3]
  rw [← (huniq π t hs).1, ← (huniq π t hs).2]
  rfl

/-- Both kinds of cycles are cycles. -/
theorem meridianFlux_mem :
    figureEight.sideFlux meridianWeight ∈ figureEight.peripheralCycles ∧
      figureEight.sideFlux longitudeWeight ∈ figureEight.peripheralCycles :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ _ h => absurd trivial h⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ _ h => absurd trivial h⟩⟩

/-- A cycle on the cusp of the figure-eight knot is a boundary exactly when its periods vanish. -/
theorem mem_peripheralBoundaries_iff (φ : Bool → Fin 4 → Fin 4 → ℤ)
    (hφ : φ ∈ figureEight.peripheralCycles) :
    φ ∈ figureEight.peripheralBoundaries ↔ periods φ = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w : Fin 4 → ℤ, u = fun v => w (figureEightVertexEquiv v) :=
      ⟨u ∘ figureEightVertexEquiv.symm, by simp⟩
    simp only [periods, sideFlux_vertexWeight]
    show ((-((w 2 - w 1) + (w 3 - w 2) + (w 1 - w 0) + (w 0 - w 3)) : ℤ),
      (-(w 0 - w 0) : ℤ)) = (0, 0)
    simp only [Prod.mk.injEq]
    omega
  obtain ⟨h₁, h₂, h₃, -⟩ := hφ
  intro h
  simp only [periods, Prod.mk_eq_zero] at h
  obtain ⟨p₁, p₂⟩ := h
  have d : ∀ t a, φ t a 0 + φ t a 1 + φ t a 2 + φ t a 3 = 0 := fun t a => by
    simpa [Fin.sum_univ_four] using h₂ t a
  have dfalse0 := d false 0
  have zfalse0 := h₁ false 0
  have dfalse1 := d false 1
  have zfalse1 := h₁ false 1
  have dfalse2 := d false 2
  have zfalse2 := h₁ false 2
  have dfalse3 := d false 3
  have zfalse3 := h₁ false 3
  have dtrue0 := d true 0
  have ztrue0 := h₁ true 0
  have dtrue1 := d true 1
  have ztrue1 := h₁ true 1
  have dtrue2 := d true 2
  have ztrue2 := h₁ true 2
  have dtrue3 := d true 3
  have ztrue3 := h₁ true 3
  have e0 : φ true 1 0 = -φ false 1 0 := h₃ (0 : Fin 4) 1 (by decide)
  have e1 : φ true 3 0 = -φ false 2 0 := h₃ (0 : Fin 4) 2 (by decide)
  have e2 : φ true 2 0 = -φ false 3 0 := h₃ (0 : Fin 4) 3 (by decide)
  have e3 : φ true 1 2 = -φ false 0 1 := h₃ (1 : Fin 4) 0 (by decide)
  have e4 : φ true 3 2 = -φ false 2 1 := h₃ (1 : Fin 4) 2 (by decide)
  have e5 : φ true 0 2 = -φ false 3 1 := h₃ (1 : Fin 4) 3 (by decide)
  have e6 : φ true 2 1 = -φ false 0 2 := h₃ (2 : Fin 4) 0 (by decide)
  have e7 : φ true 3 1 = -φ false 1 2 := h₃ (2 : Fin 4) 1 (by decide)
  have e8 : φ true 0 1 = -φ false 3 2 := h₃ (2 : Fin 4) 3 (by decide)
  have e9 : φ true 2 3 = -φ false 0 3 := h₃ (3 : Fin 4) 0 (by decide)
  have e10 : φ true 1 3 = -φ false 1 3 := h₃ (3 : Fin 4) 1 (by decide)
  have e11 : φ true 0 3 = -φ false 2 3 := h₃ (3 : Fin 4) 2 (by decide)
  refine ⟨fun v => ![0, -φ false 0 3, φ false 1 0 - φ false 0 3, φ false 3 1]
    (figureEightVertexEquiv v), ?_⟩
  funext t a b
  show figureEight.sideFlux _ t a b = φ t a b
  rw [sideFlux_vertexWeight _ t a b]
  match t, a, b with
  | false, 0, 0 => exact (show (0 : ℤ) - (0 : ℤ) = φ false 0 0 by omega)
  | false, 0, 1 => exact (show (-φ false 0 3) - (-φ false 0 3) = φ false 0 1 by omega)
  | false, 0, 2 => exact (show (-φ false 0 3) - (0 : ℤ) = φ false 0 2 by omega)
  | false, 0, 3 => exact (show (0 : ℤ) - (-φ false 0 3) = φ false 0 3 by omega)
  | false, 1, 0 => exact (show (φ false 1 0 - φ false 0 3) - (-φ false 0 3) = φ false 1 0 by omega)
  | false, 1, 1 => exact (show (0 : ℤ) - (0 : ℤ) = φ false 1 1 by omega)
  | false, 1, 2 => exact (show (φ false 1 0 - φ false 0 3) - (φ false 1 0 - φ false 0 3) = φ false 1 2 by omega)
  | false, 1, 3 => exact (show (-φ false 0 3) - (φ false 1 0 - φ false 0 3) = φ false 1 3 by omega)
  | false, 2, 0 => exact (show (φ false 3 1) - (φ false 1 0 - φ false 0 3) = φ false 2 0 by omega)
  | false, 2, 1 => exact (show (φ false 1 0 - φ false 0 3) - (φ false 3 1) = φ false 2 1 by omega)
  | false, 2, 2 => exact (show (0 : ℤ) - (0 : ℤ) = φ false 2 2 by omega)
  | false, 2, 3 => exact (show (φ false 3 1) - (φ false 3 1) = φ false 2 3 by omega)
  | false, 3, 0 => exact (show (0 : ℤ) - (0 : ℤ) = φ false 3 0 by omega)
  | false, 3, 1 => exact (show (φ false 3 1) - (0 : ℤ) = φ false 3 1 by omega)
  | false, 3, 2 => exact (show (0 : ℤ) - (φ false 3 1) = φ false 3 2 by omega)
  | false, 3, 3 => exact (show (0 : ℤ) - (0 : ℤ) = φ false 3 3 by omega)
  | true, 0, 0 => exact (show (0 : ℤ) - (0 : ℤ) = φ true 0 0 by omega)
  | true, 0, 1 => exact (show (φ false 3 1) - (0 : ℤ) = φ true 0 1 by omega)
  | true, 0, 2 => exact (show (0 : ℤ) - (φ false 3 1) = φ true 0 2 by omega)
  | true, 0, 3 => exact (show (φ false 3 1) - (φ false 3 1) = φ true 0 3 by omega)
  | true, 1, 0 => exact (show (-φ false 0 3) - (φ false 1 0 - φ false 0 3) = φ true 1 0 by omega)
  | true, 1, 1 => exact (show (0 : ℤ) - (0 : ℤ) = φ true 1 1 by omega)
  | true, 1, 2 => exact (show (-φ false 0 3) - (-φ false 0 3) = φ true 1 2 by omega)
  | true, 1, 3 => exact (show (φ false 1 0 - φ false 0 3) - (-φ false 0 3) = φ true 1 3 by omega)
  | true, 2, 0 => exact (show (0 : ℤ) - (0 : ℤ) = φ true 2 0 by omega)
  | true, 2, 1 => exact (show (0 : ℤ) - (-φ false 0 3) = φ true 2 1 by omega)
  | true, 2, 2 => exact (show (0 : ℤ) - (0 : ℤ) = φ true 2 2 by omega)
  | true, 2, 3 => exact (show (-φ false 0 3) - (0 : ℤ) = φ true 2 3 by omega)
  | true, 3, 0 => exact (show (φ false 1 0 - φ false 0 3) - (φ false 3 1) = φ true 3 0 by omega)
  | true, 3, 1 => exact (show (φ false 1 0 - φ false 0 3) - (φ false 1 0 - φ false 0 3) = φ true 3 1 by omega)
  | true, 3, 2 => exact (show (φ false 3 1) - (φ false 1 0 - φ false 0 3) = φ true 3 2 by omega)
  | true, 3, 3 => exact (show (0 : ℤ) - (0 : ℤ) = φ true 3 3 by omega)

/-- The periods of a boundary vanish. -/
theorem periods_eq_zero_of_mem (φ : Bool → Fin 4 → Fin 4 → ℤ)
    (h : φ ∈ figureEight.peripheralBoundaries) : periods φ = 0 := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w : Fin 4 → ℤ, u = fun v => w (figureEightVertexEquiv v) :=
    ⟨u ∘ figureEightVertexEquiv.symm, by simp⟩
  simp only [periods, sideFlux_vertexWeight]
  show ((-((w 2 - w 1) + (w 3 - w 2) + (w 1 - w 0) + (w 0 - w 3)) : ℤ),
    (-(w 0 - w 0) : ℤ)) = (0, 0)
  simp only [Prod.mk.injEq]
  omega

/-- The two edges of the twisted double. -/
def twistedDoubleEdgeEquiv : twistedDouble.Edge ≃ Fin 2 :=
  quotEquiv (fun x => if x.2.1 = {1, 2} ∨ x.2.1 = {2, 3} then 1 else 0)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(false, ⟨{0, 1}, rfl⟩), (false, ⟨{1, 2}, rfl⟩)]
    (fun x => if x.1 then (if x.2.1 = {0, 3} ∨ x.2.1 = {1, 3} then 3 else 1)
      else if x.2.1 = {0, 1} ∨ x.2.1 = {1, 2} then 0 else if x.2.1 = {1, 3} then 4 else 2)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The two edges of the folded tetrahedron. -/
def foldedEdgeEquiv : foldedTetrahedron.Edge ≃ Fin 2 :=
  quotEquiv (fun x => if x.2.1 = {0, 3} ∨ x.2.1 = {1, 2} then 1 else 0)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![((0 : Fin 1), ⟨{0, 1}, rfl⟩), ((0 : Fin 1), ⟨{0, 3}, rfl⟩)]
    (fun x => if x.2.1 = {0, 1} ∨ x.2.1 = {0, 3} then 0 else if x.2.1 = {2, 3} then 2 else 1)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The edges of the oriented double are those of one tetrahedron. -/
def doubleEdgeEquiv : orientedDouble.Edge ≃ TetEdge :=
  quotEquiv (fun x => if x.1 then ⟨x.2.1.image (Equiv.swap 0 1),
      (Finset.card_image_of_injective _ (Equiv.injective _)).trans x.2.2⟩ else x.2)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    (fun s => (false, s)) (fun x => if x.1 then 1 else 0)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The number of the cusp at a vertex of a tetrahedron of `twoCusped`. -/
@[reducible] def twoCuspedCuspNumber (x : Fin 4 × Fin 4) : Fin 2 :=
  (![
      ![0, 1, 1, 0], 
      ![1, 1, 0, 0], 
      ![1, 0, 0, 1], 
      ![1, 0, 0, 1]] : Fin 4 → Fin 4 → _) x.1 x.2

/-- The number of the vertex at a corner of `twoCusped`. -/
@[reducible] def twoCuspedVertexNumber (x : Fin 4 × Fin 4 × Fin 4) : Fin 8 :=
  (![
      ![![0, 0, 1, 2], ![3, 0, 4, 3], ![5, 6, 0, 3], ![7, 0, 0, 0]], 
      ![![0, 6, 3, 3], ![4, 0, 5, 3], ![0, 1, 0, 7], ![0, 0, 2, 0]], 
      ![![0, 5, 5, 6], ![1, 0, 2, 0], ![1, 7, 0, 1], ![4, 3, 5, 0]], 
      ![![0, 5, 5, 4], ![1, 0, 7, 0], ![1, 2, 0, 1], ![6, 3, 5, 0]]] : Fin 4 → Fin 4 → Fin 4 → _) x.1 x.2.1 x.2.2

/-- The cusps of `twoCusped`. -/
def twoCuspedCuspEquiv : twoCusped.Cusp ≃ Fin 2 :=
  quotEquiv twoCuspedCuspNumber (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    ![(0, 0), (0, 1)]
    (fun x => (![
      ![0, 0, 2, 2], 
      ![1, 1, 3, 1], 
      ![3, 1, 2, 1], 
      ![2, 3, 1, 2]] : Fin 4 → Fin 4 → _) x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

/-- The vertices of the cusp triangulation of `twoCusped`. -/
def twoCuspedVertexEquiv : twoCusped.CuspVertex ≃ Fin 8 :=
  quotEquiv (fun x => twoCuspedVertexNumber x.1) (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 3, 0)] v, by
      revert v; decide⟩)
    (fun x => (![
      ![![0, 0, 0, 0], ![0, 0, 0, 3], ![0, 0, 0, 2], ![0, 3, 2, 0]], 
      ![![0, 1, 4, 1], ![1, 0, 4, 2], ![4, 4, 0, 1], ![1, 2, 1, 0]], 
      ![![0, 1, 2, 1], ![1, 0, 2, 1], ![2, 2, 0, 3], ![1, 1, 3, 0]], 
      ![![0, 3, 2, 2], ![3, 0, 1, 3], ![2, 1, 0, 1], ![2, 3, 1, 0]]] : Fin 4 → Fin 4 → Fin 4 → _) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The position of an edge among the six of a tetrahedron. -/
@[reducible] def edgeCode (s : TetEdge) : Fin 6 :=
  if s.1 = {0, 1} then 0 else if s.1 = {0, 2} then 1 else if s.1 = {0, 3} then 2
    else if s.1 = {1, 2} then 3 else if s.1 = {1, 3} then 4 else 5

/-- The number of an edge of `twoCusped`. -/
@[reducible] def twoCuspedEdgeNumber (x : Fin 4 × TetEdge) : Fin 4 :=
  (![![0, 1, 2, 3, 0, 0], ![3, 0, 0, 1, 0, 2], ![1, 1, 3, 2, 0, 1], ![1, 1, 3, 2, 0, 1]] : Fin 4 → Fin 6 → Fin 4) x.1 (edgeCode x.2)

/-- The edges of `twoCusped`. -/
def twoCuspedEdgeEquiv : twoCusped.Edge ≃ Fin 4 :=
  quotEquiv twoCuspedEdgeNumber (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩), (0, ⟨{0, 2}, rfl⟩), (0, ⟨{0, 3}, rfl⟩), (0, ⟨{1, 2}, rfl⟩)]
    (fun x => (![![0, 0, 0, 0, 3, 2], ![1, 4, 1, 4, 2, 1], ![1, 2, 1, 2, 1, 3], ![3, 2, 2, 1, 3, 1]] : Fin 4 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

end TuraevViro.GluedTetrahedra.IndexExamples

end
