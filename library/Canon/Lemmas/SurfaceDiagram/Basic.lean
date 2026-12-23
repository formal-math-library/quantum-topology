/-
Link diagrams on a surface: equality, images under homeomorphisms, isotopy is an equivalence.
-/
import Canon.Lemmas.SurfaceDiagram.LocalModels
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Basic facts about link diagrams on a surface

Equality of link diagrams, the germs that record marked corners, the image of a diagram under a
map of the surface, and the fact that isotopy of diagrams is an equivalence relation.

## Main results

* `Skein.SurfaceDiagram.ext'`: a diagram is determined by its curves and its marked corners.
* `Skein.SurfaceDiagram.IsImage`: one diagram is the image of another under a map.
* `Skein.SurfaceDiagram.isotopic_equivalence`: isotopy of diagrams is an equivalence relation.
* `Skein.SurfaceDiagram.quot_mk_eq_iff`: equality of isotopy classes is isotopy.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

section Germ

variable {X : Type*} [TopologicalSpace X]

/-- Two germs of subsets agree exactly when the subsets agree near the point. -/
theorem germ_eq_iff {p : X} {f g : X → Prop} :
    ((f : Filter.Germ (𝓝 p) Prop) = (g : Filter.Germ (𝓝 p) Prop)) ↔ ∀ᶠ q in 𝓝 p, f q ↔ g q := by
  rw [Filter.Germ.coe_eq]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun q => eq_iff_iff)

/-- Every germ of a subset is the germ of a set. -/
theorem exists_germ_eq {p : X} (m : Filter.Germ (𝓝 p) Prop) :
    ∃ N : Set X, m = ((fun q => q ∈ N : X → Prop) : Filter.Germ (𝓝 p) Prop) := by
  induction m using Filter.Germ.inductionOn with
  | _ f => exact ⟨{q | f q}, rfl⟩

/-- The time-`t` map of a homeomorphism of `ℝ × X` that preserves the first coordinate. -/
def timeMap (Φ : (ℝ × X) ≃ₜ (ℝ × X)) (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) : X ≃ₜ X where
  toFun p := (Φ (t, p)).2
  invFun p := (Φ.symm (t, p)).2
  left_inv p := by
    have h : Φ (t, p) = (t, (Φ (t, p)).2) := Prod.ext (hΦ _) rfl
    change (Φ.symm (t, (Φ (t, p)).2)).2 = p
    rw [← h, Φ.symm_apply_apply]
  right_inv p := by
    have h1 : (Φ.symm (t, p)).1 = t := by
      have := hΦ (Φ.symm (t, p))
      rw [Φ.apply_symm_apply] at this
      exact this.symm
    have h : Φ.symm (t, p) = (t, (Φ.symm (t, p)).2) := Prod.ext h1 rfl
    change (Φ (t, (Φ.symm (t, p)).2)).2 = p
    rw [← h, Φ.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem timeMap_apply (Φ : (ℝ × X) ≃ₜ (ℝ × X)) (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) (p : X) :
    timeMap Φ hΦ t p = (Φ (t, p)).2 :=
  rfl

end Germ

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- Two link diagrams with the same curves and the same marked corners are equal. -/
theorem ext' [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (hc : D.carrier = D'.carrier) (hm : D.mark = D'.mark) :
    D = D' := by
  cases D
  cases D'
  simp_all

/-- A crossing of a set lies on the set. -/
theorem IsCrossingAt.mem {K : Set F} {p : F} {m : Filter.Germ (𝓝 p) Prop}
    (h : IsCrossingAt K p m) : p ∈ K := by
  obtain ⟨e, -, hp, h0, him, -⟩ := h
  have : e p ∈ e '' (K ∩ e.source) := by
    rw [him, h0]
    exact ⟨Or.inl rfl, h0 ▸ e.map_source hp⟩
  obtain ⟨q, ⟨hqK, hq⟩, hqp⟩ := this
  rwa [← e.injOn hq hp hqp]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- In plane coordinates centred at `p`, the germ at `p` of the union of the open first and third
quadrants is not the germ of the empty set. -/
theorem germ_mul_pos_ne_false {p : F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ e.source) (h0 : e p = 0) :
    ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) ≠
      ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  intro hm
  rw [germ_eq_iff] at hm
  have h1 : ∀ᶠ x in 𝓝 (e p), x ∈ e.target ∧ ¬ (0 < (e (e.symm x)) 0 * (e (e.symm x)) 1) := by
    have ht : ∀ᶠ x in 𝓝 (e p), x ∈ e.target := e.open_target.mem_nhds (e.map_source hp)
    have hc : Filter.Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      have := e.continuousAt_symm (e.map_source hp)
      rwa [ContinuousAt, e.left_inv hp] at this
    filter_upwards [ht, hc.eventually hm] with x hx hx'
    exact ⟨hx, fun h => hx'.1 h⟩
  rw [h0, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  let x : EuclideanSpace ℝ (Fin 2) := !₂[ε / 2, ε / 2]
  have hx : dist x 0 < ε := by
    rw [dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, x]
    simp only [Real.norm_eq_abs, sq_abs]
    have : Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) < ε := by
      rw [Real.sqrt_lt' hε]
      nlinarith
    simpa using this
  obtain ⟨hxt, hx'⟩ := h1 hx
  rw [e.right_inv hxt] at hx'
  apply hx'
  simp [x, hε]

/-- The marked pair of corners of a crossing is not the germ of the empty set. -/
theorem IsCrossingAt.ne_false {K : Set F} {p : F} {m : Filter.Germ (𝓝 p) Prop}
    (h : IsCrossingAt K p m) : m ≠ ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  obtain ⟨e, -, hp, h0, -, rfl⟩ := h
  exact germ_mul_pos_ne_false hp h0

/-- A link diagram marks nothing at a point that is not one of its crossings. -/
theorem mark_eq_false_of_notMem [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p : F} (hp : p ∉ D.crossings) :
    D.mark p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
  D.mark_eq p hp

/-- A point is a crossing of a link diagram exactly when something is marked there. -/
theorem mem_crossings_iff [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) {p : F} :
    p ∈ D.crossings ↔ D.mark p ≠ ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop) :=
  ⟨fun h => h.ne_false, fun h => by_contra fun hp => h (D.mark_eq p hp)⟩

/-- The crossings of a link diagram lie on the diagram. -/
theorem crossings_subset [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : D.crossings ⊆ D.carrier :=
  fun _ hp => IsCrossingAt.mem hp

/-- The mark at a point, transported along an equality of points. -/
theorem mark_congr [IsManifold (𝓡∂ 2) ∞ F]
    (D : SurfaceDiagram B) {p p' : F} (h : p = p') (f : F → Prop) :
    D.mark p = (f : Filter.Germ (𝓝 p) Prop) ↔ D.mark p' = (f : Filter.Germ (𝓝 p') Prop) := by
  subst h
  rfl

/-- The link diagram `D'` is the image of the link diagram `D` under the map `φ` of the surface:
`φ` carries the curves of `D` onto those of `D'`, and whenever a set represents the mark of `D'`
at the image of a point, its preimage represents the mark of `D` at the point. -/
def IsImage [IsManifold (𝓡∂ 2) ∞ F] (φ : F → F) (D D' : SurfaceDiagram B) : Prop :=
  φ '' D.carrier = D'.carrier ∧
    ∀ (p : F) (N : Set F),
      D'.mark (φ p) = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 (φ p)) Prop) →
      D.mark p = ((fun q => φ q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop)

/-- Two link diagrams are isotopic exactly when the time-one map of an isotopy fixing the marked
points carries one to the other. -/
theorem isotopic_iff [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} :
    D.IsotopicB D' ↔
      ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
        (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧ (∀ t, ∀ b ∈ B, Φ (t, b) = (t, b)) ∧
          IsImage (fun p => (Φ (1, p)).2) D D' :=
  Iff.rfl

theorem IsImage.id [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : IsImage id D D :=
  ⟨image_id _, fun _ _ h => h⟩

theorem IsImage.comp [IsManifold (𝓡∂ 2) ∞ F]
    {φ ψ : F → F} {D D' D'' : SurfaceDiagram B} (h : IsImage φ D D')
    (h' : IsImage ψ D' D'') : IsImage (ψ ∘ φ) D D'' :=
  ⟨by rw [image_comp, h.1, h'.1], fun p N hN => h.2 p (ψ ⁻¹' N) (h'.2 (φ p) N hN)⟩

/-- For a homeomorphism, the marked corners of the image are the images of the marked
corners. -/
theorem IsImage.mark_iff [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₜ F) {D D' : SurfaceDiagram B} (h : IsImage φ D D') (p : F)
    (N : Set F) :
    D'.mark (φ p) = ((fun q => q ∈ N : F → Prop) : Filter.Germ (𝓝 (φ p)) Prop) ↔
      D.mark p = ((fun q => φ q ∈ N : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  refine ⟨h.2 p N, fun hN => ?_⟩
  obtain ⟨N', hN'⟩ := exists_germ_eq (D'.mark (φ p))
  rw [hN']
  have h1 := h.2 p N' hN'
  rw [hN, germ_eq_iff] at h1
  rw [germ_eq_iff]
  have h2 : Filter.Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := φ.symm.continuous.continuousAt (x := φ p)
    rwa [ContinuousAt, φ.symm_apply_apply] at this
  filter_upwards [h2.eventually h1] with x hx
  simpa using hx.symm

theorem IsImage.symm [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₜ F) {D D' : SurfaceDiagram B} (h : IsImage φ D D') :
    IsImage φ.symm D' D := by
  refine ⟨by rw [← h.1, ← image_comp]; simp, fun q N hN => ?_⟩
  obtain ⟨p, rfl⟩ := φ.surjective q
  rw [mark_congr D (φ.symm_apply_apply p)] at hN
  refine (h.mark_iff φ p (φ.symm ⁻¹' N)).2 ?_
  rw [hN, germ_eq_iff]
  exact Filter.Eventually.of_forall fun q => by simp

/-- A point is a crossing of the image of a link diagram under a homeomorphism exactly when it
is the image of a crossing. -/
theorem IsImage.mem_crossings_iff [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₜ F) {D D' : SurfaceDiagram B} (h : IsImage φ D D')
    (p : F) : φ p ∈ D'.crossings ↔ p ∈ D.crossings := by
  rw [SurfaceDiagram.mem_crossings_iff, SurfaceDiagram.mem_crossings_iff, not_iff_not]
  have := h.mark_iff φ p ∅
  simpa using this

theorem IsImage.crossings_eq [IsManifold (𝓡∂ 2) ∞ F]
    (φ : F ≃ₜ F) {D D' : SurfaceDiagram B} (h : IsImage φ D D') :
    D'.crossings = φ '' D.crossings := by
  ext q
  obtain ⟨p, rfl⟩ := φ.surjective q
  rw [h.mem_crossings_iff φ p]
  simp

theorem IsotopicB.refl [IsManifold (𝓡∂ 2) ∞ F] (D : SurfaceDiagram B) : D.IsotopicB D :=
  ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, IsImage.id D⟩

theorem IsotopicB.symm [IsManifold (𝓡∂ 2) ∞ F]
    {D D' : SurfaceDiagram B} (h : D.IsotopicB D') : D'.IsotopicB D := by
  obtain ⟨Φ, h1, h0, hB, him⟩ := h
  have h1' : ∀ x, (Φ.symm x).1 = x.1 := fun x => by
    have := h1 (Φ.symm x)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  refine ⟨Φ.symm, h1', fun p => ?_, fun t b hb => ?_, ?_⟩
  · rw [← h0 p, Φ.symm_apply_apply, h0]
  · rw [← hB t b hb, Φ.symm_apply_apply, hB t b hb]
  · exact IsImage.symm (timeMap Φ.toHomeomorph h1 1) him

theorem IsotopicB.trans [IsManifold (𝓡∂ 2) ∞ F]
    {D D' D'' : SurfaceDiagram B} (h : D.IsotopicB D') (h' : D'.IsotopicB D'') :
    D.IsotopicB D'' := by
  obtain ⟨Φ, h1, h0, hB, him⟩ := h
  obtain ⟨Ψ, k1, k0, kB, kim⟩ := h'
  refine ⟨Φ.trans Ψ, fun x => ?_, fun p => ?_, fun t b hb => ?_, ?_⟩
  · simp [k1, h1]
  · simp [k0, h0]
  · simp [kB t b hb, hB t b hb]
  · have hΦ : ∀ p, Φ (1, p) = (1, (Φ (1, p)).2) := fun p => Prod.ext (h1 _) rfl
    have hfun : (fun p => ((Φ.trans Ψ) (1, p)).2) =
        (fun p => (Ψ (1, p)).2) ∘ fun p => (Φ (1, p)).2 := by
      ext p
      simp only [Function.comp_apply]
      rw [← hΦ]
      rfl
    change IsImage (fun p => ((Φ.trans Ψ) (1, p)).2) D D''
    rw [hfun]
    exact IsImage.comp him kim

theorem isotopic_equivalence [IsManifold (𝓡∂ 2) ∞ F] : Equivalence (IsotopicB (B := B)) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- Two link diagrams have the same isotopy class exactly when they are isotopic. -/
theorem quot_mk_eq_iff [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} :
    Quot.mk IsotopicB D = Quot.mk IsotopicB D' ↔ D.IsotopicB D' := by
  rw [Quot.eq]
  exact isotopic_equivalence.eqvGen_iff

end SurfaceDiagram

end Skein
