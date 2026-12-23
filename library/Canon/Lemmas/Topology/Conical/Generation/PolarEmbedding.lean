/-
Polar maps with a polar inverse are open embeddings of basics.
-/
import Canon.Lemmas.Topology.Conical.Generation.Polar
import Canon.Lemmas.Topology.Conical.BasicEmbeddings

/-!
# Polar embeddings

A polar map of a basic whose data have an inverse, also given by smooth data on an open set of
pairs of a point and a real number, is an open embedding, conically smooth in both directions.

## Main results

* `Topology.Conical.IsPolarInverse.isSmoothOpenEmbedding`.
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology.Conical

variable {E F : Type}

section

variable {u : E × ℝ → F} {w : E × ℝ → ℝ} {u' : F × ℝ → E} {w' : F × ℝ → ℝ}

/-- The polar coordinates of the value of a polar map. -/
theorem polarCoord_polarMap {X : Type} {x : E × OpenCone X} (h : 0 ≤ w (polarCoord x)) :
    polarCoord (polarMap u w x) = (u (polarCoord x), w (polarCoord x) * (polarCoord x).2) := by
  refine Prod.ext rfl ?_
  show ((OpenCone.radius (OpenCone.scale (Real.toNNReal (w (polarCoord x))) x.2) : ℝ≥0) : ℝ) = _
  rw [OpenCone.radius_scale, NNReal.coe_mul, Real.coe_toNNReal _ h]
  rfl

/-- Two polar maps compose to the identity where their data do. -/
theorem polarMap_polarMap_eq {X : Type} {x : E × OpenCone X} (h : 0 < w (polarCoord x))
    (hu : u' (u (polarCoord x), w (polarCoord x) * (polarCoord x).2) = x.1)
    (hw : w' (u (polarCoord x), w (polarCoord x) * (polarCoord x).2) * w (polarCoord x) = 1) :
    polarMap u' w' (polarMap u w x) = x := by
  have hc : polarCoord (polarMap u w x) = _ := polarCoord_polarMap h.le
  refine Prod.ext ?_ ?_
  · show u' (polarCoord (polarMap u w x)) = _
    rw [hc, hu]
  · show OpenCone.scale (Real.toNNReal (w' (polarCoord (polarMap u w x))))
      (OpenCone.scale (Real.toNNReal (w (polarCoord x))) x.2) = x.2
    rw [hc, OpenCone.scale_scale, mul_comm (Real.toNNReal _),
      ← Real.toNNReal_mul h.le, mul_comm, hw, Real.toNNReal_one,
      OpenCone.scale_one]

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The data `(u', w')` on `S` invert the data `(u, w)` of a polar map, at nonnegative radii. -/
structure IsPolarInverse (u : E × ℝ → F) (w : E × ℝ → ℝ) (S : Set (F × ℝ)) (u' : F × ℝ → E)
    (w' : F × ℝ → ℝ) : Prop where
  isOpen : IsOpen S
  contDiff_u : ContDiff ℝ (⊤ : ℕ∞) u
  contDiff_w : ContDiff ℝ (⊤ : ℕ∞) w
  contDiffOn_u' : ContDiffOn ℝ (⊤ : ℕ∞) u' S
  contDiffOn_w' : ContDiffOn ℝ (⊤ : ℕ∞) w' S
  pos : ∀ z, 0 < w z
  pos' : ∀ y ∈ S, 0 < w' y
  mem : ∀ z : E × ℝ, 0 ≤ z.2 → (u z, w z * z.2) ∈ S
  left_inv : ∀ z : E × ℝ, 0 ≤ z.2 →
    u' (u z, w z * z.2) = z.1 ∧ w' (u z, w z * z.2) * w z = 1
  right_inv : ∀ y ∈ S, 0 ≤ y.2 →
    u (u' y, w' y * y.2) = y.1 ∧ w (u' y, w' y * y.2) * w' y = 1

variable {u : E × ℝ → F} {w : E × ℝ → ℝ} {S : Set (F × ℝ)} {u' : F × ℝ → E} {w' : F × ℝ → ℝ}

namespace IsPolarInverse

variable (h : IsPolarInverse u w S u' w')
include h

theorem range_eq {X : Type} :
    range (polarMap u w : E × OpenCone X → F × OpenCone X) = polarCoord ⁻¹' S := by
  refine Subset.antisymm ?_ fun y hy => ⟨polarMap u' w' y,
    polarMap_polarMap_eq (h.pos' _ hy) (h.right_inv _ hy (NNReal.coe_nonneg _)).1
      (h.right_inv _ hy (NNReal.coe_nonneg _)).2⟩
  rintro _ ⟨x, rfl⟩
  rw [mem_preimage, polarCoord_polarMap (h.pos _).le]
  exact h.mem _ (NNReal.coe_nonneg _)

theorem left_inverse {X : Type} (x : E × OpenCone X) :
    polarMap u' w' (polarMap u w x) = x :=
  polarMap_polarMap_eq (h.pos _) (h.left_inv _ (NNReal.coe_nonneg _)).1
    (h.left_inv _ (NNReal.coe_nonneg _)).2

theorem isOpenEmbedding {X : Type} [TopologicalSpace X] [CompactSpace X] :
    IsOpenEmbedding (polarMap u w : E × OpenCone X → F × OpenCone X) := by
  let e : OpenPartialHomeomorph (E × OpenCone X) (F × OpenCone X) :=
    { toFun := polarMap u w
      invFun := polarMap u' w'
      source := univ
      target := polarCoord ⁻¹' S
      map_source' := fun x _ => h.range_eq ▸ mem_range_self x
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => h.left_inverse x
      right_inv' := fun y hy => by
        obtain ⟨x, rfl⟩ := h.range_eq.symm ▸ hy
        exact congrArg (polarMap u w) (h.left_inverse x)
      open_source := isOpen_univ
      open_target := h.isOpen.preimage continuous_polarCoord
      continuousOn_toFun := continuousOn_polarMap h.contDiff_u.continuous.continuousOn
        h.contDiff_w.continuous.continuousOn (mapsTo_univ _ univ)
      continuousOn_invFun := continuousOn_polarMap h.contDiffOn_u'.continuousOn
        h.contDiffOn_w'.continuousOn fun _ hy => hy }
  exact e.isOpenEmbedding rfl

/-- A polar map with a polar inverse is an open embedding of basics, conically smooth in both
directions. -/
theorem isSmoothOpenEmbedding {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    [CompactSpace X.carrier] :
    conicallySmoothLevel.IsSmoothOpenEmbedding a a E F (polarMap u w) ∧
      IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat E X) (StratifiedSpace.basicStrat F X)
        (polarMap u w) := by
  have he := h.isOpenEmbedding (X := X.carrier)
  refine ⟨⟨he, smoothOn_polar a isOpen_univ h.contDiff_u.contDiffOn h.contDiff_w.contDiffOn
    (fun z _ => h.pos z) (mapsTo_univ _ _), fun g hg => ?_⟩,
    he, ⟨⟨_, he.continuous⟩, ContinuousMap.id _, fun z => ?_⟩, rfl, Function.injective_id.injOn⟩
  · refine (smoothOn_polar a h.isOpen h.contDiffOn_u' h.contDiffOn_w' h.pos'
      (U := range (polarMap u w)) fun y hy => show y ∈ polarCoord ⁻¹' S by rwa [← h.range_eq]).congr ?_
    rintro _ ⟨x, rfl⟩
    exact (hg x).trans (h.left_inverse x).symm
  · show X.openConeStrat (OpenCone.scale (Real.toNNReal (w (polarCoord z))) z.2) =
      X.openConeStrat z.2
    rcases OpenCone.eq_apex_or_eq_mk z.2 with hz | ⟨t, y, ht, hz⟩
    · rw [hz, OpenCone.scale_apex]
    · rw [hz]
      show (if Real.toNNReal (w (polarCoord z)) * t = 0 then _ else _) = if t = 0 then _ else _
      rw [if_neg (mul_ne_zero (Real.toNNReal_pos.2 (h.pos _)).ne' ht.ne'), if_neg ht.ne']

end IsPolarInverse

end Topology.Conical
