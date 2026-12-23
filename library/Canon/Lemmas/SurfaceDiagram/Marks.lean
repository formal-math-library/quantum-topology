/-
The two marks of a crossing of a link diagram on a surface.
-/
import Canon.Lemmas.SurfaceDiagram.Basic
import Canon.Lemmas.PlaneIsotopy.CrossPreserving

/-!
# The two marks of a crossing

At a transverse crossing of two arcs on a surface the four corners form two pairs of opposite
corners.  In smooth plane coordinates `e` centred at the crossing, in which the two arcs are the
two coordinate axes, one pair is the union of the first and the third quadrant, where the product
`e q 0 * e q 1` is positive, and the other is the union of the second and the fourth quadrant,
where it is negative.

## Main results

* `Skein.SurfaceDiagram.isCrossingAt_iff_of_isSmoothChart`: the germs that can be marked at the
  crossing are exactly these two, whatever coordinates are used to describe the mark.
* `Skein.SurfaceDiagram.germ_mul_pos_ne_germ_mul_neg`: the two germs are different.
* `Skein.SurfaceDiagram.exists_switch_of_isSmoothChart`: a crossing can be switched, that is,
  the other pair of corners can be marked there.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F]

/-- In plane coordinates centred at `p`, the germ at `p` of the union of the open first and third
quadrants is not the germ of the union of the open second and fourth quadrants. -/
theorem germ_mul_pos_ne_germ_mul_neg {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ e.source) (h0 : e p = 0) :
    ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) ≠
      ((fun q => e q 0 * e q 1 < 0 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  intro h
  refine germ_mul_pos_ne_false hp h0 (germ_eq_iff.2 ?_)
  filter_upwards [germ_eq_iff.1 h] with q hq
  exact ⟨fun hpos => lt_asymm hpos (hq.1 hpos), False.elim⟩

/-- The reflection `(x, y) ↦ (-x, y)` of the plane in the second coordinate axis. -/
noncomputable def reflect : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
    if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

@[simp]
theorem reflect_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : reflect x 0 = -x 0 := by
  simp [reflect]

@[simp]
theorem reflect_apply_one (x : EuclideanSpace ℝ (Fin 2)) : reflect x 1 = x 1 := by
  simp [reflect]

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **The two marks of a crossing.**  Let smooth plane coordinates `e` centred at `p` present the
set `K` as the union of the two coordinate axes.  Then `K` is a crossing near `p` with marked
pair of corners `m` exactly when `m` is the germ of the union of the first and third quadrants
of `e` or the germ of the union of the second and fourth: the coordinates used to describe a
mark differ from `e` by a smooth change of coordinates that preserves the cross, and such a
change preserves the two pairs of opposite quadrants or exchanges them; the reflection of `e` in
the second axis exchanges them. -/
theorem isCrossingAt_iff_of_isSmoothChart {K : Set F} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hp : p ∈ e.source) (hp0 : e p = 0)
    (hK : ∀ q ∈ e.source, (q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0)) {m : Filter.Germ (𝓝 p) Prop} :
    IsCrossingAt K p m ↔
      m = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) ∨
        m = ((fun q => e q 0 * e q 1 < 0 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  constructor
  · intro h
    obtain ⟨e', he', hp', hp0', hK', rfl⟩ := isCrossingAt_iff.1 h
    -- the transition map between the two charts
    set τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
      e.symm ≫ₕ e' with hτ
    have hsymm0 : e.symm 0 = p := by rw [← hp0, e.left_inv hp]
    have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target := hp0 ▸ e.map_source hp
    have hτsrc : ∀ x, x ∈ τ.source ↔ x ∈ e.target ∧ e.symm x ∈ e'.source := by
      intro x
      simp [hτ]
    have hτapp : ∀ x, τ x = e' (e.symm x) := fun x => rfl
    have hτsmooth : ContDiffOn ℝ ∞ τ τ.source := he.contDiffOn_symm_trans he'
    have hτsmooth' : ContDiffOn ℝ ∞ τ.symm τ.target := by
      have := he'.contDiffOn_symm_trans he
      have hsymm : τ.symm = e'.symm ≫ₕ e := by
        rw [hτ, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm]
      rw [← hsymm] at this
      exact this
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ τ.source := (hτsrc 0).2 ⟨h0t, hsymm0 ▸ hp'⟩
    have hτ0 : τ 0 = 0 := by rw [hτapp, hsymm0, hp0']
    have hcross : ∀ x ∈ τ.source, (τ x 0 = 0 ∨ τ x 1 = 0) ↔ (x 0 = 0 ∨ x 1 = 0) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := (hτsrc x).1 hx
      rw [hτapp, ← hK' _ hx2, hK _ (e.map_target hx1), e.right_inv hx1]
    have hc : Filter.Tendsto e (𝓝 p) (𝓝 0) := hp0 ▸ e.continuousAt hp
    rcases PlaneIsotopy.eventually_mul_pos_iff_or τ hτsmooth hτsmooth' h0 hτ0 hcross with h1 | h1
    · left
      rw [germ_eq_iff]
      filter_upwards [hc.eventually h1, e.open_source.mem_nhds hp] with q hq hqs
      rwa [hτapp, e.left_inv hqs] at hq
    · right
      rw [germ_eq_iff]
      filter_upwards [hc.eventually h1, e.open_source.mem_nhds hp] with q hq hqs
      rwa [hτapp, e.left_inv hqs] at hq
  · rintro (rfl | rfl)
    · exact isCrossingAt_iff.2 ⟨e, he, hp, hp0, hK, rfl⟩
    · -- the chart followed by the reflection in the second axis
      refine isCrossingAt_iff.2 ⟨e.transHomeomorph reflect.toContinuousLinearEquiv.toHomeomorph,
        he.transLinear _, hp, ?_, fun q hq => ?_, congrArg _ (funext fun q => propext ?_)⟩
      · show reflect (e p) = 0
        rw [hp0, map_zero]
      · show q ∈ K ↔ reflect (e q) 0 = 0 ∨ reflect (e q) 1 = 0
        rw [reflect_apply_zero, reflect_apply_one, neg_eq_zero]
        exact hK q hq
      · show e q 0 * e q 1 < 0 ↔ 0 < reflect (e q) 0 * reflect (e q) 1
        rw [reflect_apply_zero, reflect_apply_one, neg_mul, neg_pos]

variable {B : Set F}

/-- A crossing of a link diagram can be switched: if smooth plane coordinates `e` centred at `p`
present the curves of the diagram `D` as the two coordinate axes, there is a link diagram with
the same curves and the same marks away from `p` whose marked pair of corners at `p` is the
union of the second and fourth quadrants of `e`. -/
theorem exists_switch_of_isSmoothChart [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hp : p ∈ e.source) (hp0 : e p = 0)
    (hK : ∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)) :
    ∃ D' : SurfaceDiagram B, D'.carrier = D.carrier ∧ (∀ q, q ≠ p → D'.mark q = D.mark q) ∧
      D'.mark p = ((fun q => e q 0 * e q 1 < 0 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  classical
  have hcr : IsCrossingAt D.carrier p
      ((fun q => e q 0 * e q 1 < 0 : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
    (isCrossingAt_iff_of_isSmoothChart he hp hp0 hK).2 (Or.inr rfl)
  set m : (q : F) → Filter.Germ (𝓝 q) Prop := Function.update D.mark p
    ((fun q => e q 0 * e q 1 < 0 : F → Prop) : Filter.Germ (𝓝 p) Prop) with hm
  have hmp : m p = ((fun q => e q 0 * e q 1 < 0 : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
    Function.update_self _ _ _
  have hmq : ∀ q, q ≠ p → m q = D.mark q := fun q hq => Function.update_of_ne hq _ _
  refine ⟨{ carrier := D.carrier
            mark := m
            isCompact_carrier := D.isCompact_carrier
            local_model := fun q hq => ?_
            mark_eq := fun q hq => ?_
            end_mem := D.end_mem }, rfl, hmq, hmp⟩
  · by_cases hqp : q = p
    · subst hqp
      rw [hmp]
      exact Or.inr (Or.inl hcr)
    · rw [hmq q hqp]
      exact D.local_model q hq
  · by_cases hqp : q = p
    · subst hqp
      rw [hmp] at hq
      exact absurd hcr hq
    · rw [hmq q hqp] at hq ⊢
      exact D.mark_eq q hq

end SurfaceDiagram

end Skein
