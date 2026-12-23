/-
Figures shown in a slab after a change of the height scale of the embedded space.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.SlabFigure
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube

/-!
# Changing the height scale

A graph shows a figure in the slab between two heights of an embedded space exactly when it shows
the figure in the corresponding slab after the heights have been scaled and shifted.

## Main definitions

* `Links5.RibbonRelation.heightScale`: the affine map of space that changes the heights.

## Main results

* `Links5.RibbonRelation.showsFigure_comp_heightScale`
* `Links5.RibbonRelation.image_heightScale_columnBox`
-/

universe w v u

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation TangleEnd)
open Canon.Skein (IsPositiveEmbedding RibbonPicture RibbonPoint axisAffine axisScale columnBox)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)
open RibbonSkein.OtherBridge

/-- The map of space that multiplies the heights by `κ` and adds `c`. -/
def heightScale (κ c : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  axisAffine ![1, κ, 1] !₂[0, c, 0]

variable {κ c : ℝ}

/-- The coordinates of a point with another height. -/
theorem heightScale_apply (z : EuclideanSpace ℝ (Fin 3)) :
    heightScale κ c z = !₂[z 0, κ * z 1 + c, z 2] := by
  ext i
  fin_cases i <;> simp [heightScale, axisAffine]

/-- Two changes of the heights one after the other. -/
theorem heightScale_heightScale (κ' c' : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    heightScale κ c (heightScale κ' c' z) = heightScale (κ * κ') (κ * c' + c) z := by
  ext i
  fin_cases i <;> simp [heightScale_apply]
  ring

/-- The heights of a slab after a change of the heights. -/
theorem heightScale_slabChart {a b a' b' : ℝ} (ha : κ * a' + c = a) (hb : κ * b' + c = b)
    (p : ℝ × ℝ × ℝ) : heightScale κ c (slabChart a' b' p) = slabChart a b p := by
  subst ha hb
  ext i
  fin_cases i <;> simp [heightScale_apply, slabChart]
  ring

/-- A point is in the column over a slab when its image is. -/
theorem heightScale_mem_columnBox {a b a' b' : ℝ} (hκ : 0 < κ) (ha : κ * a' + c = a)
    (hb : κ * b' + c = b) {z : EuclideanSpace ℝ (Fin 3)} :
    heightScale κ c z ∈ columnBox a b ↔ z ∈ columnBox a' b' := by
  subst ha hb
  simp [columnBox, heightScale_apply, hκ]

/-- The change of the heights that undoes a given one. -/
theorem heightScale_inv (hκ : 0 < κ) (z : EuclideanSpace ℝ (Fin 3)) :
    heightScale κ c (heightScale κ⁻¹ (-κ⁻¹ * c) z) = z := by
  rw [heightScale_heightScale]
  ext i
  fin_cases i <;> simp [heightScale_apply, hκ.ne']

/-- The image of a column under a change of the heights. -/
theorem image_heightScale_columnBox {a b a' b' : ℝ} (hκ : 0 < κ) (ha : κ * a' + c = a)
    (hb : κ * b' + c = b) : heightScale κ c '' columnBox a' b' = columnBox a b :=
  Subset.antisymm (image_subset_iff.2 fun _ hz => (heightScale_mem_columnBox hκ ha hb).2 hz)
    fun z hz => ⟨_, (heightScale_mem_columnBox hκ ha hb).1 ((heightScale_inv hκ z).symm ▸ hz),
      heightScale_inv hκ z⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {a b a' b' : ℝ}

/-- The derivative of a change of the heights. -/
theorem mfderiv_heightScale (z v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) (heightScale κ c) z v : EuclideanSpace ℝ (Fin 3)) =
      !₂[v 0, κ * v 1, v 2] := by
  rw [mfderiv_eq_fderiv]
  refine (congrArg (· v) ((axisScale _).hasFDerivAt.add_const _).fderiv).trans ?_
  ext i
  fin_cases i <;> simp

/-- An embedded space with other heights. -/
theorem isPositiveEmbedding_comp_heightScale (hφ : IsPositiveEmbedding o φ) (hκ : 0 < κ) :
    IsPositiveEmbedding o (φ ∘ heightScale κ c) :=
  hφ.comp_axisAffine (fun i => by fin_cases i <;> simp [hκ]) _

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- A decorated point read after a change of the heights. -/
theorem mapPoint_comp_heightScale (hφ : IsPositiveEmbedding o φ)
    (d : RibbonPoint V (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    (mapPoint (φ ∘ heightScale κ c) d : RibbonPoint V I M) =
      mapPoint φ (movePoint (heightScale κ c) d) := by
  have h : ∀ z, MDifferentiableAt (𝓡 3) (𝓡 3) (heightScale κ c) z := fun z =>
    (((axisScale _).hasFDerivAt.add_const _).differentiableAt).mdifferentiableAt
  have h' : ∀ z, MDifferentiableAt (𝓡 3) I φ z := fun z => hφ.2.1.mdifferentiableAt (by simp)
  exact Prod.ext (tangentMap_comp_at _ (h' _) (h _))
    (Prod.ext (tangentMap_comp_at _ (h' _) (h _)) rfl)

/-- **A figure shown in a slab is shown after a change of the heights.** -/
theorem showsFigure_comp_heightScale (hφ : IsPositiveEmbedding o φ) (hκ : 0 < κ)
    (ha : κ * a' + c = a) (hb : κ * b' + c = b) {F : RibbonGraphB.Figure V}
    (h : ShowsFigure φ a b T F) : ShowsFigure (φ ∘ heightScale κ c) a' b' T F := by
  have hinj : Injective (heightScale κ c) := fun z z' e => by
    ext i
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) e
    fin_cases i <;> simpa [heightScale_apply, hκ.ne'] using this
  have hmem : ∀ d, d ∈ (spacePicture (φ ∘ heightScale κ c) T).ribbons ↔
      movePoint (heightScale κ c) d ∈ (spacePicture φ T).ribbons := fun d => by
    show mapPoint _ d ∈ (RibbonPicture.ofGraph T.1).ribbons ↔
      mapPoint _ _ ∈ (RibbonPicture.ofGraph T.1).ribbons
    rw [mapPoint_comp_heightScale hφ]
  refine ⟨fun k ⟨hk, p, hp⟩ => ?_, fun w hw => ?_, ?_, fun d hd z hz e => ?_⟩
  · obtain ⟨w, hw, hl, ρ, hρ, hρ'⟩ := h.coupon_subset (heightScale κ c ∘ k.1, k.2)
      ⟨hk, p, (heightScale_mem_columnBox hκ ha hb).2 hp⟩
    exact ⟨w, hw, hl, ρ, fun q => hinj ((hρ q).trans (heightScale_slabChart ha hb _).symm), hρ'⟩
  · obtain ⟨k, ⟨hk, p, hp⟩, hl, ρ, hρ, hρ'⟩ := h.coupon_covered w hw
    refine ⟨(heightScale κ⁻¹ (-κ⁻¹ * c) ∘ k.1, k.2), ⟨?_, p, ?_⟩, hl, ρ, fun q => hinj ?_, hρ'⟩
    · show (φ ∘ heightScale κ c ∘ heightScale κ⁻¹ (-κ⁻¹ * c) ∘ k.1, k.2) ∈
        (RibbonPicture.ofGraph T.1).coupons
      rwa [show heightScale κ c ∘ heightScale κ⁻¹ (-κ⁻¹ * c) ∘ k.1 = k.1 from
        funext fun p => heightScale_inv hκ _]
    · exact (heightScale_mem_columnBox hκ ha hb).1 ((heightScale_inv hκ _).symm ▸ hp)
    · exact (heightScale_inv hκ _).trans ((hρ q).trans (heightScale_slabChart ha hb _).symm)
  · rw [restrict_ribbonSet,
      ribbonSet_spacePicture (isPositiveEmbedding_comp_heightScale hφ hκ)]
    have e := h.ribbonSet_eq
    rw [restrict_ribbonSet, ribbonSet_spacePicture hφ] at e
    ext z
    trans heightScale κ c z ∈ strandSet φ T ∩ columnBox a b
    · exact and_congr Iff.rfl (heightScale_mem_columnBox hκ ha hb).symm
    · rw [e]
      exact exists_congr fun y => and_congr Iff.rfl
        ((heightScale_slabChart ha hb y.1).symm.congr_left.trans hinj.eq_iff)
  · obtain ⟨h1, ⟨r, hr, h2⟩, h3⟩ := h.agree _ ((hmem d).1 hd) z hz
      ((congrArg (heightScale κ c) e).trans (heightScale_slabChart ha hb _))
    have hab : b - a = κ * (b' - a') := by rw [← ha, ← hb]; ring
    let D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x y w => Matrix.det (Matrix.of ![x.ofLp, y.ofLp, w.ofLp])
    have key : ∀ v : EuclideanSpace ℝ (Fin 3),
        slabLinear a b z.2.1 = r • (!₂[v 0, κ * v 1, v 2] : EuclideanSpace ℝ (Fin 3)) →
          slabLinear a' b' z.2.1 = r • v := fun v hv => PiLp.ext fun i => by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hv
      fin_cases i
      · simpa using this
      · simp [hab] at this
        exact mul_left_cancel₀ hκ.ne'
          (show κ * ((b' - a') * z.2.1.2.2) = κ * (r * v 1) by linear_combination this)
      · simpa using this
    have key' : ∀ v u : EuclideanSpace ℝ (Fin 3),
        D !₂[v 0, κ * v 1, v 2] !₂[u 0, κ * u 1, u 2] (slabLinear a b z.2.2.1) =
          κ * D v u (slabLinear a' b' z.2.2.1) := fun v u => by
      simp [D, Matrix.det_fin_three, hab]
      ring
    have h2' := key d.direction.2 ((fderiv_slabChart _ _).symm.trans
      (h2.trans (congrArg (r • ·) (mfderiv_heightScale _ d.direction.2))))
    have h3' := lt_of_lt_of_eq h3 ((congr (congr (congrArg D (mfderiv_heightScale _ d.direction.2))
      (mfderiv_heightScale _ d.framed.2)) (fderiv_slabChart _ _)).trans (key' _ _))
    exact ⟨h1, ⟨r, hr, (fderiv_slabChart _ _).trans h2'⟩, lt_of_lt_of_eq
      (pos_of_mul_pos_right h3' hκ.le) (congrArg (D _ _) (fderiv_slabChart _ _).symm)⟩

end Links5.RibbonRelation

end
