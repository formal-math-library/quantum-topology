/-
The dual spine of a gluing in its glued space.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors

/-!
# The dual spine in the glued space

In barycentric coordinates the butterfly of a tetrahedron is the set of points whose largest
coordinate is attained twice.  The condition is kept by the gluings, so it cuts a closed set out
of the glued space.
-/

noncomputable section

open Equiv Set Topology

namespace TetrahedralGluing

/-- The largest coordinate is attained at two different places. -/
def IsSpinePoint (y : Fin 4 → ℝ) : Prop :=
  ∃ a b, a ≠ b ∧ y a = y b ∧ ∀ c, y c ≤ y a

/-- The largest coordinate is attained at three different places, all but `d`. -/
def IsTriplePoint (y : Fin 4 → ℝ) : Prop :=
  ∃ d, ∀ k ≠ d, ∀ c, y c ≤ y k

/-- The largest coordinate. -/
def topCoord (y : Fin 4 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty y

/-- Every coordinate is at most the largest. -/
theorem le_topCoord (y : Fin 4 → ℝ) (c : Fin 4) : y c ≤ topCoord y :=
  Finset.le_sup' y (Finset.mem_univ c)

/-- The largest coordinate is determined by its property. -/
theorem topCoord_eq {y : Fin 4 → ℝ} {a : Fin 4} (h : ∀ c, y c ≤ y a) : topCoord y = y a :=
  le_antisymm (Finset.sup'_le _ _ fun c _ => h c) (le_topCoord y a)

/-- The largest coordinate is a continuous function. -/
theorem continuous_topCoord : Continuous topCoord :=
  Continuous.finset_sup'_apply _ fun c _ => continuous_apply c

/-- The coordinate that a point of the butterfly attains twice is the largest. -/
theorem IsSpinePoint.exists_top {y : Fin 4 → ℝ} (h : IsSpinePoint y) :
    ∃ a b, a ≠ b ∧ y a = topCoord y ∧ y b = topCoord y :=
  let ⟨a, b, hab, he, hle⟩ := h
  ⟨a, b, hab, (topCoord_eq hle).symm, he.symm.trans (topCoord_eq hle).symm⟩

/-- The condition does not depend on the names of the coordinates. -/
theorem isSpinePoint_comp (e : Perm (Fin 4)) (y : Fin 4 → ℝ) :
    IsSpinePoint (y ∘ e) ↔ IsSpinePoint y := by
  constructor
  · rintro ⟨a, b, hab, he, hle⟩
    exact ⟨e a, e b, e.injective.ne hab, he, fun c => by simpa using hle (e.symm c)⟩
  · rintro ⟨a, b, hab, he, hle⟩
    exact ⟨e.symm a, e.symm b, e.symm.injective.ne hab, by simpa using he,
      fun c => by simpa using hle (e c)⟩

/-- The points of the butterfly form a closed set. -/
theorem isClosed_setOf_isSpinePoint : IsClosed {y : Fin 4 → ℝ | IsSpinePoint y} := by
  simp only [IsSpinePoint, ofPred_exists, ofPred_and, ofPred_forall]
  refine isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun b => ?_
  exact (isClosed_iInter fun _ => isClosed_const).inter
    ((isClosed_eq (continuous_apply a) (continuous_apply b)).inter
    (isClosed_iInter fun c => isClosed_le (continuous_apply (A := fun _ : Fin 4 => ℝ) c)
      (continuous_apply a)))

universe u

variable {τ : Type u} (G : TetrahedralGluing τ)

/-- Glued points are on or off the butterflies together. -/
theorem isSpinePoint_iff_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) :
    IsSpinePoint p.2 ↔ IsSpinePoint q.2 := by
  obtain ⟨a, -, -, hc⟩ := h
  rw [← isSpinePoint_comp (G.vertexMap (p.1, a)) (q.2 : Fin 4 → ℝ)]
  exact Eq.to_iff (congrArg IsSpinePoint (funext fun c => (hc c).symm))

/-- The union of the butterflies in the glued space. -/
def spineSet : Set G.space :=
  Quot.mk G.Glued '' {p | IsSpinePoint p.2}

/-- Membership in the spine is read in any representative. -/
theorem mk_mem_spineSet_iff (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    Quot.mk G.Glued p ∈ G.spineSet ↔ IsSpinePoint p.2 :=
  ⟨fun ⟨_, hq, h⟩ => mem_of_mk_eq
    (fun _ hr _ hrs => (G.isSpinePoint_iff_of_glued hrs).1 hr) hq h, fun h => ⟨p, h, rfl⟩⟩

/-- The points of the butterflies, before gluing. -/
abbrev SpinePre : Type u :=
  {p : Σ _ : τ, stdSimplex ℝ (Fin 4) // IsSpinePoint p.2}

/-- The image in the spine of a point of a butterfly. -/
def spineMk (p : SpinePre (τ := τ)) : G.spineSet :=
  ⟨Quot.mk G.Glued p.1, p.1, p.2, rfl⟩

/-- The map of the butterflies onto the spine is continuous. -/
theorem continuous_spineMk : Continuous G.spineMk :=
  (isQuotientMap_quot_mk.continuous.comp continuous_subtype_val).subtype_mk _

/-- The map of the butterflies onto the spine is onto. -/
theorem surjective_spineMk : Function.Surjective G.spineMk :=
  fun ⟨_, p, hp, he⟩ => ⟨⟨p, hp⟩, Subtype.ext he⟩

variable [Finite τ]

/-- The butterflies form a compact space. -/
theorem compactSpace_spinePre : CompactSpace (SpinePre (τ := τ)) := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact (s :=
    {p : Σ _ : τ, stdSimplex ℝ (Fin 4) | IsSpinePoint p.2}) ?_)
  exact isClosed_setOf_isSpinePoint.preimage
    (continuous_sigma fun _ => continuous_subtype_val)

/-- The spine is compact. -/
theorem compactSpace_spineSet : CompactSpace G.spineSet :=
  haveI := compactSpace_spinePre (τ := τ)
  G.surjective_spineMk.compactSpace G.continuous_spineMk

/-- The map of the butterflies onto the spine is a quotient map. -/
theorem isQuotientMap_spineMk : IsQuotientMap G.spineMk :=
  haveI := compactSpace_spinePre (τ := τ)
  haveI := G.t2Space_space
  IsQuotientMap.of_compact_t2 G.continuous_spineMk G.surjective_spineMk

end TetrahedralGluing

end
