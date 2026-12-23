import Canon.CobordismSingularities.Stratum
import Canon.Lemmas.Supplements.CobordismAction.PictureProduct

/-!
# Graphs of framings of relations over the strand region

A relation between positions and points of the strand region is framed by linear maps on all vectors
of space and positions that are injective on its vertical vectors.  The dimension of the space of
these is determined by the number of the equations, and outside of the core it does not depend on
the point of space.  Finitely many disjoint relations form a relation.

## Main definitions

* `Supplements.regionGraph E c z φ`: the graph of the framing `φ` with the label `z`.

## Main results

* `Supplements.IsPictureRelation.finrank_verticalSpace`: the dimension of the vertical vectors.
* `Supplements.IsPictureRelation.mem_regionGraph_of_notMem`: the graph is constant outside of the
  core.
* `Supplements.IsPictureRelation.iUnion`: the union of finitely many disjoint relations.
-/

open Bundle Function Set Filter HigherBord HigherFusion CobordismSingularities
open scoped ContDiff Topology

noncomputable section

namespace Supplements

variable {a b c l : ℕ}

/-- The graph of the framing `φ` with the label `z` of the part of the family `E` in the orthant of
the first `c` coordinates. -/
def regionGraph {j : ℕ} {Z : Type} (E : Set (Total a 3 l)) (c : ℕ) (z : Z)
    (φ : (Fin a → ℝ) → (Fin 3 → ℝ) →
      (Fin a → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 - j))) :
    Set (StratumGraph 3 j Z l) :=
  (fun q => ((q.1.toInf, (extendZero a q.2.1, q.2.2)),
    ⟨WithTopology.toTopology ⊥ z, φ q.1.1 q.1.2.1 q.2⟩)) '' cornerBundle E c

variable {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)} {C : Set (Fin 3 → ℝ)}

/-- Near a point of one of finitely many disjoint closed families their union is this family. -/
theorem eventually_mem_iUnion_iff {ι : Type*} [Finite ι] {E : ι → Set (Total a 3 l)}
    (hE : ∀ v, IsClosed (E v)) (hdisj : Pairwise (onFun Disjoint E)) {v : ι} {x : Total a 3 l}
    (hx : x ∈ E v) : ∀ᶠ y in 𝓝 x, y ∈ ⋃ w, E w ↔ y ∈ E v := by
  filter_upwards [(locallyFinite_of_finite E).iInter_compl_mem_nhds hE x] with y hy
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨v, h⟩⟩
  obtain ⟨w, hw⟩ := mem_iUnion.1 h
  by_cases hwv : v = w
  · exact hwv ▸ hw
  · exact absurd hw (mem_iInter₂.1 hy w (Set.disjoint_left.1 (hdisj hwv) hx))

namespace IsPictureRelation

/-- The union of finitely many disjoint relations is a relation. -/
theorem iUnion {ι : Type*} [Finite ι] {E : ι → Set (Total a 3 l)}
    (hE : ∀ v, IsPictureRelation J θ C (E v) b) (hdisj : Pairwise (onFun Disjoint E))
    (hC : IsClosed C) (hcore : ∀ y ∈ boxFamily J.I, J.InSlab 0 y ∨ J.InSlab 1 y → y.1 ∉ C) :
    IsPictureRelation J θ C (⋃ v, E v) b where
  equation p hp := by
    obtain ⟨v, hv⟩ := mem_iUnion.1 hp
    obtain ⟨H, hH⟩ := (hE v).equation p hv
    exact ⟨H, hH.smooth, (eventually_mem_iUnion_iff (fun v => (hE v).closed) hdisj hv).mp
      (hH.mem_iff.mono fun _ h h' => h'.trans h), hH.surjective, hH.slab⟩
  bounded := by
    rw [image_iUnion]
    exact Bornology.isBounded_iUnion.2 fun v => (hE v).bounded
  closed := isClosed_iUnion_of_finite fun v => (hE v).closed
  isClosed_core := hC
  core := hcore
  constant p hp hpC q hq := by
    obtain ⟨v, hv⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨v, (hE v).constant p hv hpC q hq⟩

variable {E : Set (Total a 3 l)}

/-- The vertical vectors of a relation given by `b` equations form a space of dimension
`a + 3 - b`. -/
theorem finrank_verticalSpace (hE : IsPictureRelation J θ C E b) {x : Total a 3 l} (hx : x ∈ E) :
    Module.finrank ℝ (verticalSpace E x) + b = a + 3 := by
  obtain ⟨H, hH⟩ := hE.equation x hx
  let D : (Fin a → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] Fin b → ℝ :=
    (fderiv ℝ H x.toAmbient).toLinearMap ∘ₗ
      LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin 3 → ℝ) (Fin (l + 1) → ℝ))
  have hker : verticalSpace E x = LinearMap.ker D :=
    Submodule.ext fun w => hH.mem_verticalSpace_iff hx w
  have h := D.finrank_range_add_finrank_ker
  rw [(LinearMap.range_eq_top (f := D)).2 hH.surjective, finrank_top, ← hker] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_prod] at h
  omega

/-- Outside of the core the vertical vectors of a relation do not depend on the point of space. -/
theorem verticalSpace_eq_of_notMem (hE : IsPictureRelation J θ C E b) {x : Total a 3 l}
    (hx : x ∈ E) (hxC : x.2.1 ∉ C) {q : Fin 3 → ℝ} (hq : q ∉ C) :
    verticalSpace E (x.1, q, x.2.2) = verticalSpace E x := by
  have hxq := hE.constant x hx hxC q hq
  obtain ⟨H, hH⟩ := hE.equation _ hxq
  let t : Ambient a 3 l := (0, q - x.2.1, 0)
  have ht : x.toAmbient + t = Total.toAmbient (x.1, q, x.2.2) := by simp [Total.toAmbient, t]
  have hder : fderiv ℝ (fun e => H (e + t)) x.toAmbient =
      fderiv ℝ H (Total.toAmbient (x.1, q, x.2.2)) := by rw [fderiv_comp_add_right, ht]
  have hsurj : ∀ w, ∃ u : (Fin a → ℝ) × (Fin 3 → ℝ), u.2 2 = 0 ∧
      fderiv ℝ (fun e => H (e + t)) x.toAmbient (u.1, u.2, 0) = w := fun w => by
    obtain ⟨u, rfl⟩ := hH.surjective w
    refine ⟨(u.1, 0), rfl, ?_⟩
    rw [hder, show ((u.1, u.2, 0) : Ambient a 3 l) = (u.1, 0, 0) + (0, u.2, 0) by simp, map_add,
      hE.fderiv_eq_zero_of_notMem hxq hq hH, add_zero]
  have hH' : IsRelationAt J θ E (fun e => H (e + t)) x := by
    refine ⟨?_, ?_, fun w => (hsurj w).imp fun u hu => hu.2, fun _ => hsurj⟩
    · have hc : Continuous fun e : Ambient a 3 l => e + t := continuous_add_const t
      refine (hc.continuousAt.eventually (ht.symm ▸ hH.smooth)).mono fun e he => ?_
      exact he.comp e (contDiff_id.add contDiff_const).contDiffAt
    · have hc : ContinuousAt (fun y : Total a 3 l => ((y.1, y.2.1 + (q - x.2.1), y.2.2) :
          Total a 3 l)) x := by fun_prop
      have hC : ∀ p : Total a 3 l, p.2.1 ∉ C → ∀ᶠ y in 𝓝 p, y.2.1 ∉ C := fun p hp =>
        (by fun_prop : Continuous fun y : Total a 3 l => y.2.1).continuousAt.eventually
          (hE.isClosed_core.isOpen_compl.mem_nhds hp)
      have hx' : (x.1, x.2.1 + (q - x.2.1), x.2.2) = (x.1, q, x.2.2) := by simp
      filter_upwards [hc.eventually (hx' ▸ hH.mem_iff), hc.eventually (hC _ (by simpa using hq)),
        hC x hxC] with y hy hy₂ hy₃
      have e : y.toAmbient + t = Total.toAmbient (y.1, y.2.1 + (q - x.2.1), y.2.2) := by
        simp [Total.toAmbient, t]
      rw [e, ← hy]
      exact ⟨fun h => hE.constant y h hy₃ _ hy₂, fun h => hE.constant _ h hy₂ _ hy₃⟩
  ext w
  rw [hH.mem_verticalSpace_iff hxq, hH'.mem_verticalSpace_iff hx, hder]

/-- Outside of the core the graph of a framing does not depend on the point of space when the
framing does not. -/
theorem mem_regionGraph_of_notMem {j : ℕ} {Z : Type} (hE : IsPictureRelation J θ C E b) {z : Z}
    {φ : (Fin a → ℝ) → (Fin 3 → ℝ) →
      (Fin a → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 - j))}
    (hφ : ∀ y, ∀ p ∉ C, ∀ q ∉ C, φ y p = φ y q) {y : StratumGraph 3 j Z l}
    (hy : y ∈ regionGraph E c z φ) (hyC : y.1.1.2.1 ∉ C) {q : Fin 3 → ℝ} (hq : q ∉ C) :
    (((y.1.1.1, (q, y.1.1.2.2)), y.1.2), y.2) ∈ regionGraph E c z φ := by
  obtain ⟨⟨x, v⟩, ⟨⟨hx, hv⟩, hpos⟩, rfl⟩ := hy
  refine ⟨((x.1, q, x.2.2), v), ⟨⟨hE.constant x hx hyC q hq,
    (hE.verticalSpace_eq_of_notMem hx hyC hq).symm ▸ hv⟩, hpos⟩, ?_⟩
  beta_reduce
  rw [hφ x.1 q hq x.2.1 hyC]
  rfl

end IsPictureRelation

end Supplements
