/-
The circles of a triangulated surface form a subcomplex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Triangulation.Realization

/-!
# The circles of a triangulated surface

Rescaling the barycentric coordinates by positive factors is a homeomorphism of a realisation onto
itself that moves a point to any point with the same carrier.  A homeomorphism keeps the boundary,
so a simplex with an interior point on the boundary of a surface lies in the boundary.

## Main results

* `ShortProofs.TuraevViroExtended.exists_scaleHomeomorph`
* `ShortProofs.TuraevViroExtended.exists_isCirclePoint_of_onCircles`: a simplex on the circles
  consists of points of the circles.
-/

open Set Topology AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {ι : Type} [Fintype ι]

/-- The coordinates multiplied by positive factors and normalised. -/
def scalePoint (c z : ι → ℝ) : ι → ℝ := fun i => c i * z i / ∑ j, c j * z j

variable {K : AbstractSimplicialComplex ι} {c : ι → ℝ}

/-- Normalised rescaling keeps a realisation. -/
theorem scalePoint_mem (hc : ∀ i, 0 < c i) {z : ι → ℝ} (hz : z ∈ K.stdRealization) :
    0 < ∑ j, c j * z j ∧ scalePoint c z ∈ K.stdRealization := by
  obtain ⟨s, hs, ⟨h0, h1⟩, hs0⟩ := mem_iUnion₂.1 hz
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, z i ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (h1.symm ▸ one_ne_zero)
  have hpos : 0 < ∑ j, c j * z j := Finset.sum_pos' (fun j _ => mul_nonneg (hc j).le (h0 j))
    ⟨i, Finset.mem_univ i, mul_pos (hc i) ((h0 i).lt_of_ne' hi)⟩
  exact ⟨hpos, mem_iUnion₂.2 ⟨s, hs,
    ⟨fun j => div_nonneg (mul_nonneg (hc j).le (h0 j)) hpos.le, by
      simp only [scalePoint, ← Finset.sum_div, div_self hpos.ne']⟩,
    fun j hj => by simp [scalePoint, hs0 j hj]⟩⟩

/-- Rescalings by inverse factors are inverse. -/
theorem scalePoint_scalePoint (hc : ∀ i, 0 < c i) {z : ι → ℝ} (hz : z ∈ K.stdRealization) :
    scalePoint (fun i => (c i)⁻¹) (scalePoint c z) = z := by
  obtain ⟨hpos, -⟩ := scalePoint_mem hc hz
  obtain ⟨s, hs, ⟨-, h1⟩, -⟩ := mem_iUnion₂.1 hz
  have h : ∀ j, (c j)⁻¹ * scalePoint c z j = z j / ∑ k, c k * z k := fun j => by
    rw [scalePoint, ← mul_div_assoc, inv_mul_cancel_left₀ (hc j).ne']
  funext i
  show (c i)⁻¹ * scalePoint c z i / (∑ j, (c j)⁻¹ * scalePoint c z j) = z i
  simp only [h, ← Finset.sum_div, h1]
  field_simp

/-- A point of a realisation goes to any point with the same positive coordinates by a
homeomorphism of the realisation. -/
theorem exists_scaleHomeomorph (x y : K.stdRealization)
    (h : ∀ i, 0 < (x : ι → ℝ) i ↔ 0 < (y : ι → ℝ) i) :
    ∃ g : K.stdRealization ≃ₜ K.stdRealization, g x = y := by
  classical
  let c : ι → ℝ := fun i => if 0 < (x : ι → ℝ) i then (y : ι → ℝ) i / (x : ι → ℝ) i else 1
  have hc : ∀ i, 0 < c i := fun i => by
    simp only [c]
    split_ifs with hi
    exacts [div_pos ((h i).1 hi) hi, one_pos]
  have hc' : ∀ i, 0 < (c i)⁻¹ := fun i => inv_pos.2 (hc i)
  have cont : ∀ d : ι → ℝ, (∀ i, 0 < d i) →
      Continuous fun z : K.stdRealization => scalePoint d z := fun d hd =>
    continuous_pi fun i => (continuous_const.mul
      ((continuous_apply i).comp continuous_subtype_val)).div
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        ((continuous_apply j).comp continuous_subtype_val))
      fun z => (scalePoint_mem hd z.2).1.ne'
  refine ⟨{ toFun := fun z => ⟨_, (scalePoint_mem hc z.2).2⟩
            invFun := fun z => ⟨_, (scalePoint_mem hc' z.2).2⟩
            left_inv := fun z => Subtype.ext (scalePoint_scalePoint hc z.2)
            right_inv := fun z => Subtype.ext (by
              simpa using scalePoint_scalePoint hc' z.2)
            continuous_toFun := (cont c hc).subtype_mk _
            continuous_invFun := (cont _ hc').subtype_mk _ }, Subtype.ext ?_⟩
  have hval : ∀ i, c i * (x : ι → ℝ) i = (y : ι → ℝ) i := fun i => by
    obtain ⟨s, -, ⟨hx0, -⟩, -⟩ := mem_iUnion₂.1 x.2
    obtain ⟨t, -, ⟨hy0, -⟩, -⟩ := mem_iUnion₂.1 y.2
    simp only [c]
    split_ifs with hi
    · rw [div_mul_cancel₀ _ hi.ne']
    · rw [le_antisymm (not_lt.1 hi) (hx0 i), mul_zero]
      exact le_antisymm (hy0 i) (not_lt.1 ((h i).not.1 hi))
  obtain ⟨t, -, ⟨-, hy1⟩, -⟩ := mem_iUnion₂.1 y.2
  funext i
  show c i * (x : ι → ℝ) i / (∑ j, c j * (x : ι → ℝ) j) = _
  simp only [hval, hy1, div_one]

open BordismB TuraevViro

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {κ : Type} {p : κ → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} {T : SurfaceTriangulation reversed S p}

/-- The boundary of a surface out of the empty manifold is its outgoing end. -/
theorem topBoundary_eq_range_outCollar :
    TopManifold.boundary 2 S.carrier =
      range fun y => S.outCollar ((⟨0, le_rfl⟩ : EuclideanHalfSpace 1), y) := by
  rw [TopManifold.boundary_eq_modelBoundary, S.boundary_eq]
  ext z
  constructor
  · rintro (⟨⟨t, e⟩, -, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
    · exact isEmptyElim e
    · refine ⟨y, congrArg (fun t => S.outCollar (t, y)) (Subtype.ext (PiLp.ext fun i => ?_))⟩
      fin_cases i
      exact (ht : t.1 0 = 0).symm
  · rintro ⟨y, rfl⟩
    exact Or.inr ⟨((⟨0, le_rfl⟩ : EuclideanHalfSpace 1), y), by simp, rfl⟩

/-- **A simplex on the circles consists of points of the circles.** -/
theorem exists_isCirclePoint_of_onCircles {a : Finset (Fin T.triangulation.numVertices)}
    (ha : T.OnCircles a) (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : ∀ v, v ∉ a → (x : Fin T.triangulation.numVertices → ℝ) v = 0) :
    ∃ y, T.IsCirclePoint x y := by
  obtain ⟨x₀, y₀, ⟨hx₀, he⟩, hpos⟩ := ha
  classical
  set R := T.triangulation.complex.stdRealization
  set bd := {z : R | T.triangulation.toHomeomorph z ∈ TopManifold.boundary 2 S.carrier} with hbd
  have hclosed : IsClosed bd := by
    rw [hbd, topBoundary_eq_range_outCollar]
    exact (isCompact_range (S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))).isClosed.preimage
        T.triangulation.toHomeomorph.continuous
  have h₀ : (⟨_, hx₀⟩ : R) ∈ bd := by
    rw [hbd, mem_ofPred_eq, topBoundary_eq_range_outCollar, he]
    exact ⟨y₀, rfl⟩
  -- the segment to the given point
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx₀
  have has : a ⊆ s := fun v hv => by_contra fun h => (hpos v hv).ne' (hxs.2 v h)
  have hxs' : (x : Fin T.triangulation.numVertices → ℝ) ∈ closedFace s :=
    ⟨x.2, fun v hv => hx v fun h => hv (has h)⟩
  set c : ℝ → (Fin T.triangulation.numVertices → ℝ) := fun t =>
    (x₀ : Fin T.triangulation.numVertices → ℝ) + t • ((x : Fin T.triangulation.numVertices → ℝ) -
      (x₀ : Fin T.triangulation.numVertices → ℝ))
  have hcmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ R := fun t ht =>
    mem_iUnion₂.2 ⟨s, hs, (convex_closedFace s).add_smul_sub_mem hxs hxs' ht⟩
  let C : Icc (0 : ℝ) 1 → R := fun t => ⟨c t, hcmem t t.2⟩
  have hC : Continuous C := Continuous.subtype_mk (continuous_const.add
    (continuous_subtype_val.smul continuous_const)) _
  have hlt : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < 1 → C t ∈ bd := by
    intro t ht
    obtain ⟨g, hg⟩ := exists_scaleHomeomorph (⟨_, hx₀⟩ : R) (C t) fun v => by
      have h0 : 0 ≤ (x₀ : Fin T.triangulation.numVertices → ℝ) v := x₀.2.1 v
      have h1 : 0 ≤ (x : Fin T.triangulation.numVertices → ℝ) v := x.2.1 v
      show 0 < (x₀ : Fin T.triangulation.numVertices → ℝ) v ↔ 0 < c t v
      simp only [c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rcases h0.lt_or_eq with h | h
      · refine iff_of_true h ?_
        nlinarith [mul_lt_mul_of_pos_right ht h, mul_nonneg t.2.1 h1]
      · have hv : v ∉ a := fun hv => (hpos v hv).ne h
        simp [hx v hv, show (x₀ : Fin T.triangulation.numVertices → ℝ) v = 0 from h.symm]
    let H : S.carrier ≃ₜ S.carrier :=
      (T.triangulation.toHomeomorph.symm.trans g).trans T.triangulation.toHomeomorph
    have hH : H (T.triangulation.toHomeomorph ⟨_, hx₀⟩) = T.triangulation.toHomeomorph (C t) := by
      simp [H, hg]
    obtain ⟨Φ, hΦ, hΦ0⟩ := h₀
    show T.triangulation.toHomeomorph (C t) ∈ TopManifold.boundary 2 S.carrier
    rw [← hH]
    exact ⟨H.symm.toOpenPartialHomeomorph.trans Φ, ⟨trivial, by simpa using hΦ⟩,
      by simpa using hΦ0⟩
  have hone : C ⟨1, zero_le_one, le_rfl⟩ ∈ bd := by
    refine hclosed.closure_subset (mem_closure_of_tendsto
      (f := fun t => C (projIcc 0 1 zero_le_one t)) (b := 𝓝[<] (1 : ℝ)) ?_ ?_)
    · have h := ((hC.comp (continuous_projIcc (h := zero_le_one (α := ℝ)))).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa only [Function.comp_def, projIcc_right] using h
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact hlt _ (by rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]; exact ht.2)
  rw [hbd, mem_ofPred_eq, topBoundary_eq_range_outCollar] at hone
  obtain ⟨y, hy⟩ := hone
  have hx1 : c 1 = (x : Fin T.triangulation.numVertices → ℝ) := by simp [c]
  refine ⟨y, hx1 ▸ hcmem 1 ⟨zero_le_one, le_rfl⟩, (congrArg _ (Subtype.ext hx1.symm)).trans hy.symm⟩

end ShortProofs.TuraevViroExtended
