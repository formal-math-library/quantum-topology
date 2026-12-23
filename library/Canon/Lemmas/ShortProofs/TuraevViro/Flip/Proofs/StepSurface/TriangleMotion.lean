/-
A motion of one triangle as an injective map of the plane.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.PositiveOrdering
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Motions of a triangle read in the plane

A motion of a complex which keeps a triangle and rests on its sides reads in the affine
coordinates of the triangle, continued by the identity, as a homeomorphism of the plane.

## Main results

* `exists_triangle_motion`: the map of the plane.
-/

open Set Function AbstractSimplicialComplex TriangulationB
open scoped Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The closed standard triangle. -/
def closedTriangle : Set E2 :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

variable {n : ℕ}

/-- The affine point with coordinates `t` on the three entries of `w`. -/
def trianglePoint (w : Fin 3 → Fin n) (t : E2) : Fin n → ℝ :=
  FunOnFinite.linearMap ℝ ℝ w (Fin.cons (1 - ∑ i, t i) fun i => t i)

/-- The coordinates of a point at the last two entries of `w`. -/
def triangleCoordinates (w : Fin 3 → Fin n) (z : Fin n → ℝ) : E2 :=
  WithLp.toLp 2 fun i => z (w i.succ)

theorem continuous_trianglePoint (w : Fin 3 → Fin n) : Continuous (trianglePoint w) := by
  refine (FunOnFinite.linearMap ℝ ℝ w).continuous_of_finiteDimensional.comp
    (continuous_pi fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j <;> simp <;> fun_prop

theorem continuous_triangleCoordinates (w : Fin 3 → Fin n) :
    Continuous (triangleCoordinates w) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

variable {w : Fin 3 → Fin n} (hw : Injective w)
include hw

theorem trianglePoint_apply (t : E2) (k : Fin 3) :
    trianglePoint w t (w k) = (Fin.cons (1 - ∑ i, t i) fun i => t i : Fin 3 → ℝ) k := by
  rw [trianglePoint, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single k
    (fun l hl hne => absurd (hw (Finset.mem_filter.1 hl).2) hne) (by simp)]

theorem triangleCoordinates_trianglePoint (t : E2) :
    triangleCoordinates w (trianglePoint w t) = t :=
  PiLp.ext fun i => (trianglePoint_apply hw t i.succ).trans (Fin.cons_succ _ _ i)

theorem trianglePoint_mem {t : E2} (ht : t ∈ closedTriangle) :
    trianglePoint w t ∈ closedFace (Finset.univ.image w) := by
  have h0 : ∀ k, k ∉ Finset.univ.image w → trianglePoint w t k = 0 := fun k hk => by
    rw [trianglePoint, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun l hl =>
      absurd (Finset.mem_image.2 ⟨l, Finset.mem_univ _, (Finset.mem_filter.1 hl).2⟩) hk
  refine ⟨⟨fun k => ?_, ?_⟩, h0⟩
  · by_cases hk : k ∈ Finset.univ.image w
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hk
      rw [trianglePoint_apply hw]
      refine Fin.cases ?_ (fun i => ?_) l
      · simpa using ht.2
      · simpa using ht.1 i
    · rw [h0 k hk]
  · rw [← Fintype.sum_of_injective w hw _ (trianglePoint w t) (fun k hk => h0 k (by simpa using hk))
      fun l => (trianglePoint_apply hw t l).symm, Fin.sum_univ_succ]
    simp

theorem triangleCoordinates_mem {z : Fin n → ℝ} (hz : z ∈ closedFace (Finset.univ.image w)) :
    triangleCoordinates w z ∈ closedTriangle ∧ trianglePoint w (triangleCoordinates w z) = z := by
  have hsum : ∑ l, z (w l) = 1 := (Fintype.sum_of_injective w hw _ z
    (fun i hi => hz.2 i (by simpa using hi)) fun _ => rfl).trans hz.1.2
  rw [Fin.sum_univ_succ] at hsum
  refine ⟨⟨fun i => hz.1.1 _, ?_⟩, funext fun k => ?_⟩
  · show ∑ i : Fin 2, z (w i.succ) ≤ 1
    linarith [hz.1.1 (w 0)]
  by_cases hk : k ∈ Finset.univ.image w
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hk
    rw [trianglePoint_apply hw]
    refine Fin.cases ?_ (fun i => by simp [triangleCoordinates]) l
    simp [triangleCoordinates]
    rw [Fin.sum_univ_two] at hsum
    simp at hsum
    linarith
  · rw [hz.2 k hk, trianglePoint, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun l hl =>
      absurd (Finset.mem_image.2 ⟨l, Finset.mem_univ _, (Finset.mem_filter.1 hl).2⟩) hk

omit hw in
theorem mem_closedTriangle_of_mem {t : E2} (ht : t ∈ openSimplex 2) : t ∈ closedTriangle :=
  ⟨fun i => (ht.1 i).le, ht.2.le⟩

/-- Off the open triangle a weight of its point is zero. -/
theorem exists_trianglePoint_eq_zero {t : E2} (ht : t ∈ closedTriangle)
    (ht' : t ∉ openSimplex 2) : ∃ k, trianglePoint w t (w k) = 0 := by
  by_cases h : ∃ i, t i = 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i.succ, by simpa [trianglePoint_apply hw] using hi⟩
  · push Not at h
    have : ∑ i, t i = 1 := le_antisymm ht.2 (not_lt.1 fun hlt => ht'
      ⟨fun i => (ht.1 i).lt_of_ne (h i).symm, hlt⟩)
    exact ⟨0, by simp [trianglePoint_apply hw, this]⟩

variable {K : AbstractSimplicialComplex (Fin n)}

/-- **The map of the plane.**  A motion which keeps the triangle on `w` and rests on its sides is,
in its coordinates and continued by the identity, an injective map of the plane with every inner
point among its values at inner points. -/
theorem exists_triangle_motion (hwK : Finset.univ.image w ∈ K.faces)
    (hcard : ∀ s ∈ K.faces, s.card ≤ 3) (e : K.stdRealization ≃ₜ K.stdRealization)
    (hkeep : ∀ s ∈ K.faces, ∀ y : K.stdRealization,
      (y : Fin n → ℝ) ∈ closedFace s → (e y : Fin n → ℝ) ∈ closedFace s)
    (hrest : ∀ y : K.stdRealization, (∃ k, (y : Fin n → ℝ) (w k) = 0) → e y = y) :
    ∃ m : E2 → E2, Continuous m ∧ Injective m ∧ (∀ t, t ∉ openSimplex 2 → m t = t) ∧
      (∀ u ∈ openSimplex 2, ∃ q ∈ openSimplex 2, m q = u) ∧
      ∀ (t : openSimplex 2) (y : K.stdRealization),
        (y : Fin n → ℝ) = stdSimplex.map w (barycentric t) →
          m t = triangleCoordinates w (e y) := by
  classical
  set s₀ := Finset.univ.image w
  have hback : ∀ y : K.stdRealization, (y : Fin n → ℝ) ∈ closedFace s₀ →
      (e.symm y : Fin n → ℝ) ∈ closedFace s₀ := fun y hy => by
    by_cases hz : ∃ k, (y : Fin n → ℝ) (w k) = 0
    · rwa [show e.symm y = y by rw [Homeomorph.symm_apply_eq, hrest y hz]]
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 (e.symm y).2
    have hyf := hkeep f hf _ hxf
    rw [e.apply_symm_apply] at hyf
    have hsub : s₀ ⊆ f := fun i hi => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
      exact by_contra fun h => hz ⟨k, hyf.2 _ h⟩
    rwa [Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hw, Finset.card_fin]; exact hcard f hf)]
  let pt : closedTriangle → K.stdRealization := fun t =>
    ⟨trianglePoint w t.1, closedFace_subset_realization K hwK (trianglePoint_mem hw t.2)⟩
  let mo : (K.stdRealization → K.stdRealization) → E2 → E2 := fun g t =>
    if ht : t ∈ closedTriangle then triangleCoordinates w (g (pt ⟨t, ht⟩)) else t
  have hin : ∀ (g : K.stdRealization → K.stdRealization) t (ht : t ∈ closedTriangle),
      mo g t = triangleCoordinates w (g (pt ⟨t, ht⟩)) := fun g t ht => dif_pos ht
  have hsymm : ∀ y : K.stdRealization, (∃ k, (y : Fin n → ℝ) (w k) = 0) → e.symm y = y :=
    fun y hy => by rw [Homeomorph.symm_apply_eq, hrest y hy]
  have hout : ∀ g : K.stdRealization → K.stdRealization,
      (∀ y : K.stdRealization, (∃ k, (y : Fin n → ℝ) (w k) = 0) → g y = y) →
      ∀ t, t ∉ openSimplex 2 → mo g t = t := fun g hg t ht => by
    by_cases htc : t ∈ closedTriangle
    · rw [hin g t htc, hg (pt ⟨t, htc⟩) (exists_trianglePoint_eq_zero hw htc ht)]
      exact triangleCoordinates_trianglePoint hw t
    · exact dif_neg htc
  -- the two maps are inverse
  have hinv : ∀ g g' : K.stdRealization → K.stdRealization,
      (∀ y : K.stdRealization, (y : Fin n → ℝ) ∈ closedFace s₀ →
        (g y : Fin n → ℝ) ∈ closedFace s₀) → (∀ y, g' (g y) = y) →
      ∀ t ∈ closedTriangle, mo g t ∈ closedTriangle ∧ mo g' (mo g t) = t := by
    intro g g' hg hgg t ht
    obtain ⟨hm, hp⟩ := triangleCoordinates_mem hw (hg (pt ⟨t, ht⟩) (trianglePoint_mem hw ht))
    rw [hin g t ht]
    refine ⟨hm, ?_⟩
    rw [hin g' _ hm, show pt ⟨_, hm⟩ = g (pt ⟨t, ht⟩) from Subtype.ext hp, hgg]
    exact triangleCoordinates_trianglePoint hw t
  have hleft := hinv e e.symm (hkeep _ hwK) e.symm_apply_apply
  have hright := hinv e.symm e hback e.apply_symm_apply
  have hc : Continuous (mo e) := by
    have hclosed : IsClosed closedTriangle := by
      rw [closedTriangle, ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const
        (PiLp.continuous_apply 2 _ i)).inter (isClosed_le
          (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i) continuous_const)
    rw [← continuousOn_univ, show (univ : Set E2) = closedTriangle ∪ (openSimplex 2 : Set E2)ᶜ from
      (eq_univ_of_forall fun t => (em (t ∈ openSimplex 2)).imp mem_closedTriangle_of_mem id).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun t ht => hout e hrest t ht)
      hclosed (openSimplex 2).isOpen.isClosed_compl
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_triangleCoordinates w).comp (continuous_subtype_val.comp
      (e.continuous.comp (((continuous_trianglePoint w).comp continuous_subtype_val).subtype_mk
        _)))).congr fun t => (hin e t.1 t.2).symm
  refine ⟨mo e, hc, LeftInverse.injective (g := mo e.symm) fun t => ?_, hout e hrest,
    fun u hu => ?_, fun t y hy => ?_⟩
  · by_cases ht : t ∈ closedTriangle
    · exact (hleft t ht).2
    · have ht' : t ∉ openSimplex 2 := fun h => ht (mem_closedTriangle_of_mem h)
      rw [hout e hrest t ht', hout e.symm hsymm t ht']
  · obtain ⟨-, h⟩ := hright u (mem_closedTriangle_of_mem hu)
    refine ⟨mo e.symm u, by_contra fun hn => hn ?_, h⟩
    rw [hout e hrest _ hn] at h
    rwa [h]
  · rw [hin e _ (mem_closedTriangle_of_mem t.2)]
    exact congrArg (fun z => triangleCoordinates w (e z : Fin n → ℝ)) (Subtype.ext hy.symm)

end ShortProofs.TuraevViroExtended
