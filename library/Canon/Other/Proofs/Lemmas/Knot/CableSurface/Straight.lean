import Canon.Other.Proofs.Knot.SurfaceRatio
import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Canon.Other.Proofs.Lemmas.Manifold.Torus.LineFamily
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity

/-!
# Straight surfaces

The surfaces that pass from a knot to its cables: surfaces of integral slope `a` with one or two
boundary circles, a product neighbourhood, and a collar of the boundary torus in which the
surface is `θ ^ c = v` for `θ = w u^(-a)` and the neighbourhood moves `θ` at constant speed as far
as half-way to the next circle. Two circles are pushed to opposite sides.
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

/-- The character of the torus that is constant on the lines of slope `a`. -/
def lineAngle (a : ℤ) : C(Torus, Circle) := ⟨fun x => x.1 ^ (-a) * x.2, by fun_prop⟩

/-- A surface of slope `a` in the exterior of a tube, straight near the boundary torus. -/
structure StraightSurface {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} (hτ : IsTube τ)
    (a : ℤ) where
  /-- The surface. -/
  carrier : Set (knotExterior τ)
  /-- The number of boundary circles. -/
  numCircles : ℕ
  numCircles_pos : 0 < numCircles
  numCircles_le : numCircles ≤ 2
  /-- The value of `θ ^ c` on the surface. -/
  value : Circle
  /-- The collar of the boundary torus. -/
  collar : Torus × Ico (0 : ℝ) 1 → knotExterior τ
  isOpenEmbedding_collar : IsOpenEmbedding collar
  collar_zero : ∀ x, collar (x, ⟨0, by simp⟩) = hτ.isTubeFamily.boundaryTorus () x
  collar_mem_iff : ∀ x r, collar (x, r) ∈ carrier ↔ lineAngle a x ^ numCircles = value
  /-- The product neighbourhood. -/
  width : carrier × Ioo (-1 : ℝ) 1 → knotExterior τ
  isOpenEmbedding_width : IsOpenEmbedding width
  width_zero : ∀ x : carrier, width (x, ⟨0, by simp⟩) = x
  /-- The side to which a circle is pushed. -/
  side : Circle → ℝ
  side_eq : ∀ z, z ^ numCircles = value → side z = 1 ∨ side z = -1
  side_ne : ∀ z z', z ^ numCircles = value → z' ^ numCircles = value → z ≠ z' → side z = -side z'
  /-- How far the pushing slides the circles along themselves. -/
  drift : ℝ
  width_collar : ∀ (x : Torus) (r : Ico (0 : ℝ) 1) (t : Ioo (-1 : ℝ) 1)
    (h : lineAngle a x ^ numCircles = value),
    width (⟨collar (x, r), (collar_mem_iff x r).2 h⟩, t) = collar
      ((x.1 * Circle.exp (drift * side (lineAngle a x) * t),
        x.2 * Circle.exp ((a * drift + Real.pi / numCircles) * side (lineAngle a x) * t)), r)
  isClosed_carrier : IsClosed carrier
  isConnected_carrier : IsConnected carrier
  isSurface : IsTopologicalManifoldWithBoundary 2 carrier
  /-- The Euler characteristic. -/
  euler : ℤ
  hasEulerChar : HasEulerChar carrier euler

namespace StraightSurface

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {hτ : IsTube τ} {a : ℤ}
  (S : StraightSurface hτ a)

/-- A path in the surface with ends on its boundary that is homotopic into the boundary torus is
homotopic in the surface into the boundary of the surface. -/
def IsBoundaryInjective : Prop :=
  ∀ (x y : S.carrier) (α : Path x y) (β : Path (x : knotExterior τ) y),
    (∀ t, β t ∈ range (hτ.isTubeFamily.boundaryTorus ())) →
    (α.map continuous_subtype_val).Homotopic β →
    ∃ γ : Path x y,
      (∀ t, (γ t : knotExterior τ) ∈ range (hτ.isTubeFamily.boundaryTorus ())) ∧ α.Homotopic γ

/-- The trace on the boundary torus is the family of lines. -/
theorem preimage_boundaryTorus :
    hτ.isTubeFamily.boundaryTorus () ⁻¹' S.carrier =
      TorusLineFamily.level (S.numCircles * -a) (S.numCircles * 1) S.value := by
  ext x
  rw [mem_preimage, ← S.collar_zero x, S.collar_mem_iff]
  simp only [TorusLineFamily.level, lineAngle, ContinuousMap.coe_mk, mem_ofPred]
  rw [mul_pow, mul_comm _ (-a), zpow_mul, mul_one, zpow_natCast, zpow_natCast]

/-- Each boundary circle has slope `a`. -/
theorem isRepresentedBy (x : Torus) (hx : x ∈ hτ.isTubeFamily.boundaryTorus () ⁻¹' S.carrier) :
    (Slope.ofRat ((a : ℚ) : OnePoint ℚ)).IsRepresentedBy
      (connectedComponentIn (hτ.isTubeFamily.boundaryTorus () ⁻¹' S.carrier) x) := by
  rw [S.preimage_boundaryTorus] at hx ⊢
  have h : IsCoprime (-a) 1 := isCoprime_one_right
  have := TorusLineFamily.isRepresentedBy_component h S.numCircles_pos hx
  convert this using 1
  refine (Slope.ofCoprime_eq_of_range_eq (h := Rat.isCoprime_num_den (a : ℚ))
    (h' := h.neg_right) ?_ :)
  rw [Rat.num_intCast, Rat.den_intCast, Nat.cast_one]
  exact (range_torusCurve_neg _ _).symm

/-- The surface has as many boundary circles as recorded. -/
theorem numBoundaryCircles_eq : numBoundaryCircles hτ S.carrier = S.numCircles := by
  rw [numBoundaryCircles, S.preimage_boundaryTorus]
  exact TorusLineFamily.natCard_connectedComponents isCoprime_one_right S.numCircles_pos

/-- The surface is two-sided. -/
theorem isTwoSided : IsTwoSided S.carrier := ⟨S.width, S.isOpenEmbedding_width, S.width_zero⟩

/-- The surface is flat. -/
theorem isLocallyFlat (p : knotExterior τ) (hp : p ∈ S.carrier) :
    ∃ e : OpenPartialHomeomorph (knotExterior τ) (EuclideanHalfSpace 3),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S.carrier ↔ (e x).1 2 = 0 := by
  obtain ⟨c, hc⟩ := S.isSurface.exists_chart ⟨p, hp⟩
  have : Nonempty (S.carrier × Ioo (-1 : ℝ) 1) := ⟨(⟨p, hp⟩, ⟨0, by simp⟩)⟩
  set w := S.isOpenEmbedding_width.toOpenPartialHomeomorph S.width
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  set j := isOpen_Ioo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ)
  set d := w.symm.trans ((c.prod j).trans halfSpaceProdLine.toOpenPartialHomeomorph)
  have hp0 : S.width (⟨p, hp⟩, ⟨0, by simp⟩) = p := S.width_zero ⟨p, hp⟩
  have hwp : w.symm p = (⟨p, hp⟩, ⟨0, by simp⟩) := by
    conv_lhs => rw [← hp0]
    exact S.isOpenEmbedding_width.toOpenPartialHomeomorph_left_inv
  refine ⟨d, ⟨⟨_, mem_univ _, hp0⟩, ?_⟩,
    fun x hx => ?_⟩
  · show w.symm p ∈ ((c.prod j).trans halfSpaceProdLine.toOpenPartialHomeomorph).source
    rw [hwp]
    exact ⟨⟨hc, mem_univ _⟩, mem_univ _⟩
  · obtain ⟨⟨z, -, rfl⟩, -⟩ := hx
    have hz : w.symm (S.width z) = z := S.isOpenEmbedding_width.toOpenPartialHomeomorph_left_inv
    show _ ↔ (halfSpaceProdLine (c (w.symm (S.width z)).1, ((w.symm (S.width z)).2 : ℝ))).1 2 = 0
    rw [hz, show (halfSpaceProdLine (c z.1, (z.2 : ℝ))).1 2 = z.2 from
      Fin.snoc_last (α := fun _ : Fin 3 => ℝ) (z.2 : ℝ) (WithLp.ofLp (c z.1).1)]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := S.isOpenEmbedding_width.injective (S.width_zero ⟨_, h⟩)
      exact (congrArg (fun y => (y.2 : ℝ)) this).symm
    · have : z.2 = ⟨0, by simp⟩ := Subtype.ext h
      rw [show z = (z.1, ⟨0, by simp⟩) from Prod.ext rfl this, S.width_zero]
      exact z.1.2

end StraightSurface

end Canon.CableSurface

end
