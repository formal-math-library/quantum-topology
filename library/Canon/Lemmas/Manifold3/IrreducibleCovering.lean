/-
Spheres bound balls in quotients by translations of spaces where spheres bound balls.
-/
import Canon.Lemmas.Schoenflies.Bounded
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.Product
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Spheres bounding balls in quotients by translations

Throughout, a *ball* in a space `M` is an embedding of the closed unit ball of `ℝ³` that maps the
open ball `{x | ‖x‖ < 1}` onto an open set, its *boundary sphere* is the image of
`{x | ‖x‖ = 1}`, and a *bicollared sphere* is the image of `sphere 0 1 × {0}` under an open
embedding `c : sphere 0 1 × ℝ → M`.  The statements are written out in these terms, without
reference to any definition of irreducibility, so that they apply to every definition that
unfolds to them.

Let `E` be a real normed space and let `p : E → M` be the quotient of `E` by a discrete group
`Λ` of translations, in the sense of Mathlib's `IsAddQuotientCoveringMap`.  If every bicollared
sphere of `E` bounds a ball, then so does every bicollared sphere of `M`.

The bicollar of a sphere in `M` lifts to `E`, where its middle level bounds a ball.  The
translates of this ball by the nonzero elements of `Λ` are disjoint from it: their boundary
spheres are disjoint, so two of the balls are nested or disjoint, and a bounded set is not
mapped into itself by a nonzero translation.  Hence `p` embeds the ball in `M`.

## Main results

* `Manifold3.subset_or_subset_or_disjoint_of_closure_subset`: two connected open sets with
  connected disjoint boundaries are nested or disjoint, unless they cover the space.
* `Manifold3.not_forall_add_mem_of_isBounded`: a bounded set is not mapped into itself by a
  nonzero translation.
* `Manifold3.forall_add_notMem_closure`: a bounded domain whose boundary is disjoint from its
  translate is disjoint from its translate, closures included.
* `Manifold3.forall_add_notMem_range_of_isEmbedding`: the same for an embedded closed 3-ball with
  open interior.
* `Manifold3.exists_ball_of_bicollar_of_isAddQuotientCoveringMap`: if bicollared spheres of `E`
  bound balls, then so do the bicollared spheres of the quotient of `E` by a discrete group of
  translations.
* `IsAddQuotientCoveringMap.prodMap`: a product of two such quotient maps is one.
* `Manifold3.exists_ball_of_bicollar_torus3`: every bicollared sphere of the 3-torus
  `(S¹ × S¹) × S¹` bounds a ball, by Alexander's theorem in the universal cover.
* `Manifold3.exists_isOpenEmbedding_collar_of_isEmbedding`: in a 3-manifold, with or without
  boundary, a 2-sphere with a closed collar `S × [-1, 1]` is a bicollared sphere in the sense
  above, by invariance of domain.  So in such a manifold the spheres that bound balls, when
  bicollared spheres do, include all two-sided spheres.
-/

open Topology Metric Set

/-- The product of two quotient maps by groups of translations is the quotient map by the product
group. -/
theorem IsAddQuotientCoveringMap.prodMap {E₁ E₂ M₁ M₂ : Type*} [AddGroup E₁] [TopologicalSpace E₁]
    [ContinuousAdd E₁] [AddGroup E₂] [TopologicalSpace E₂] [ContinuousAdd E₂]
    [TopologicalSpace M₁] [TopologicalSpace M₂] {Λ₁ : AddSubgroup E₁} {Λ₂ : AddSubgroup E₂}
    {p₁ : E₁ → M₁} {p₂ : E₂ → M₂} (h₁ : IsAddQuotientCoveringMap p₁ Λ₁)
    (h₂ : IsAddQuotientCoveringMap p₂ Λ₂) :
    IsAddQuotientCoveringMap (Prod.map p₁ p₂) (Λ₁.prod Λ₂) where
  toIsQuotientMap := (h₁.isOpenQuotientMap.prodMap h₂.isOpenQuotientMap).isQuotientMap
  toContinuousConstVAdd := inferInstance
  apply_eq_iff_mem_orbit := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    rw [Prod.map_apply, Prod.map_apply, Prod.ext_iff]
    constructor
    · rintro ⟨e1, e2⟩
      obtain ⟨g₁, hg₁⟩ := h₁.apply_eq_iff_mem_orbit.1 e1
      obtain ⟨g₂, hg₂⟩ := h₂.apply_eq_iff_mem_orbit.1 e2
      exact ⟨⟨(g₁, g₂), ⟨g₁.2, g₂.2⟩⟩, Prod.ext hg₁ hg₂⟩
    · rintro ⟨⟨⟨g₁, g₂⟩, hg⟩, hgab⟩
      have e1 : g₁ + b₁ = a₁ := congrArg Prod.fst hgab
      have e2 : g₂ + b₂ = a₂ := congrArg Prod.snd hgab
      exact ⟨h₁.apply_eq_iff_mem_orbit.2 ⟨⟨g₁, hg.1⟩, e1⟩,
        h₂.apply_eq_iff_mem_orbit.2 ⟨⟨g₂, hg.2⟩, e2⟩⟩
  disjoint := by
    rintro ⟨e₁, e₂⟩
    obtain ⟨U₁, hU₁, hd₁⟩ := h₁.disjoint e₁
    obtain ⟨U₂, hU₂, hd₂⟩ := h₂.disjoint e₂
    refine ⟨U₁ ×ˢ U₂, prod_mem_nhds hU₁ hU₂, ?_⟩
    rintro ⟨⟨g₁, g₂⟩, hg⟩ ⟨_, ⟨⟨u₁, u₂⟩, hu, rfl⟩, hu'⟩
    have hu1 : g₁ + u₁ ∈ U₁ := hu'.1
    have hu2 : g₂ + u₂ ∈ U₂ := hu'.2
    have z1 : (⟨g₁, hg.1⟩ : Λ₁) = 0 := hd₁ ⟨g₁, hg.1⟩ ⟨_, ⟨u₁, hu.1, rfl⟩, hu1⟩
    have z2 : (⟨g₂, hg.2⟩ : Λ₂) = 0 := hd₂ ⟨g₂, hg.2⟩ ⟨_, ⟨u₂, hu.2, rfl⟩, hu2⟩
    have y1 : g₁ = 0 := congrArg Subtype.val z1
    have y2 : g₂ = 0 := congrArg Subtype.val z2
    exact Subtype.ext (Prod.ext y1 y2)

namespace Manifold3

section Nested

variable {X : Type*} [TopologicalSpace X]

/-- Two connected open sets `D`, `D'` of a connected space whose boundaries are contained in
connected, mutually disjoint sets `S`, `S'` are nested or disjoint, unless they cover the whole
space. -/
theorem subset_or_subset_or_disjoint_of_closure_subset [PreconnectedSpace X] {D D' S S' : Set X}
    (hD : IsOpen D) (hD' : IsOpen D') (hDc : IsPreconnected D) (hD'c : IsPreconnected D')
    (hS : IsPreconnected S) (hS' : IsPreconnected S') (hcl : closure D ⊆ D ∪ S)
    (hcl' : closure D' ⊆ D' ∪ S') (hSS' : Disjoint S S') (hne : D.Nonempty)
    (huniv : D ∪ D' ≠ univ) : D ⊆ D' ∨ D' ⊆ D ∨ Disjoint D D' := by
  have key : ∀ {A A' T' : Set X}, IsOpen A' → IsPreconnected A → closure A' ⊆ A' ∪ T' →
      Disjoint T' A → A ⊆ A' ∨ Disjoint A A' := by
    intro A A' T' hA' hAc hclA' hdisj
    have hsub : A ⊆ A' ∪ (closure A')ᶜ := by
      intro x hx
      by_cases hxc : x ∈ closure A'
      · rcases hclA' hxc with h | h
        · exact Or.inl h
        · exact absurd hx (Set.disjoint_left.1 hdisj h)
      · exact Or.inr hxc
    rcases hAc.subset_or_subset hA' isClosed_closure.isOpen_compl
      (Set.disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) hsub with h | h
    · exact Or.inl h
    · exact Or.inr (Set.disjoint_left.2 fun x hx hx' => h hx (subset_closure hx'))
  by_cases h1 : Disjoint S' D
  · rcases key hD' hDc hcl' h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  by_cases h2 : Disjoint S D'
  · rcases key hD hD'c hcl h2 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.symm)
  exfalso
  -- each boundary lies inside the other set, so the union is open and closed
  have sub : ∀ {A T T' : Set X}, IsOpen A → closure A ⊆ A ∪ T → IsPreconnected T' →
      Disjoint T T' → ¬ Disjoint T' A → T' ⊆ A := by
    intro A T T' hA hclA hT'c hTT' hnd
    have hsub : T' ⊆ A ∪ (closure A)ᶜ := by
      intro x hx
      by_cases hxc : x ∈ closure A
      · rcases hclA hxc with h | h
        · exact Or.inl h
        · exact absurd hx (Set.disjoint_left.1 hTT' h)
      · exact Or.inr hxc
    rcases hT'c.subset_or_subset hA isClosed_closure.isOpen_compl
      (Set.disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) hsub with h | h
    · exact h
    · exact absurd (Set.disjoint_left.2 fun x hx hx' => h hx (subset_closure hx')) hnd
  have hS'D : S' ⊆ D := sub hD hcl hS' hSS' h1
  have hSD' : S ⊆ D' := sub hD' hcl' hS hSS'.symm h2
  have hclosed : IsClosed (D ∪ D') := by
    rw [← closure_subset_iff_isClosed, closure_union]
    intro x hx
    rcases hx with hx | hx
    · rcases hcl hx with h | h
      · exact Or.inl h
      · exact Or.inr (hSD' h)
    · rcases hcl' hx with h | h
      · exact Or.inr h
      · exact Or.inl (hS'D h)
  rcases isClopen_iff.1 ⟨hclosed, hD.union hD'⟩ with h | h
  · exact (hne.mono subset_union_left).ne_empty h
  · exact huniv h

end Nested

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty bounded subset of a real normed space is not mapped into itself by a nonzero
translation. -/
theorem not_forall_add_mem_of_isBounded {D : Set E} (hb : Bornology.IsBounded D)
    (hne : D.Nonempty) {v : E} (hv : v ≠ 0) : ¬ ∀ x ∈ D, v + x ∈ D := by
  intro h
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hn : ∀ n : ℕ, (n : ℝ) • v + x ∈ D := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) • v + x = v + ((n : ℝ) • v + x) := by
        rw [Nat.cast_succ, add_smul, one_smul]
        abel
      rw [e]
      exact h _ ih
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨n, hn'⟩ := exists_nat_gt ((C + ‖x‖) / ‖v‖)
  have h1 : ‖(n : ℝ) • v + x‖ ≤ C := hC _ (hn n)
  have h2 : ‖(n : ℝ) • v‖ ≤ ‖(n : ℝ) • v + x‖ + ‖x‖ := by
    have := norm_sub_le ((n : ℝ) • v + x) x
    simpa using this
  rw [norm_smul, Real.norm_natCast] at h2
  rw [div_lt_iff₀ hvpos] at hn'
  linarith

/-- Let `D` be a bounded connected open subset of a real normed space whose boundary is a
connected set `S`.  If a nonzero translation moves `S` off itself, then it moves the closure of
`D` off itself. -/
theorem forall_add_notMem_closure [Nontrivial E] {D S : Set E} {v : E} (hv : v ≠ 0)
    (hD : IsOpen D) (hDc : IsPreconnected D) (hne : D.Nonempty) (hb : Bornology.IsBounded D)
    (hS : IsPreconnected S) (hSD : S ⊆ closure D) (hcl : closure D ⊆ D ∪ S)
    (hSv : ∀ x ∈ S, v + x ∉ S) : ∀ x ∈ closure D, v + x ∉ closure D := by
  let τ : E ≃ₜ E := Homeomorph.addLeft v
  have hτ : ∀ x, τ x = v + x := fun x => rfl
  have hD' : IsOpen (τ '' D) := τ.isOpenMap _ hD
  have hD'c : IsPreconnected (τ '' D) := hDc.image τ τ.continuous.continuousOn
  have hS' : IsPreconnected (τ '' S) := hS.image τ τ.continuous.continuousOn
  have hcl' : closure (τ '' D) ⊆ τ '' D ∪ τ '' S := by
    rw [← τ.image_closure, ← image_union]
    exact image_mono hcl
  have hSS' : Disjoint S (τ '' S) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    exact hSv y hy hx
  have hb' : Bornology.IsBounded (τ '' D) := by
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨‖v‖ + C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff, hτ]
    exact (norm_add_le _ _).trans (by linarith [hC y hy])
  have huniv : D ∪ τ '' D ≠ univ := fun h =>
    NormedSpace.unbounded_univ ℝ E (h ▸ hb.union hb')
  have hdisj : Disjoint D (τ '' D) := by
    rcases subset_or_subset_or_disjoint_of_closure_subset hD hD' hDc hD'c hS hS' hcl hcl' hSS'
      hne huniv with h | h | h
    · exfalso
      refine not_forall_add_mem_of_isBounded hb hne (neg_ne_zero.2 hv) fun x hx => ?_
      obtain ⟨y, hy, hyx⟩ := h hx
      have : -v + x = y := by rw [← hyx, hτ]; abel
      rw [this]
      exact hy
    · exfalso
      exact not_forall_add_mem_of_isBounded hb hne hv fun x hx => h ⟨x, hx, rfl⟩
    · exact h
  intro x hx hvx
  have hvx' : v + x ∈ closure (τ '' D) := by
    rw [← τ.image_closure]
    exact ⟨x, hx, rfl⟩
  rcases hcl hx with hxD | hxS
  · rcases hcl hvx with h | h
    · exact Set.disjoint_left.1 hdisj h ⟨x, hxD, rfl⟩
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (hSD h) _ hD' ⟨x, hxD, rfl⟩
      exact Set.disjoint_left.1 hdisj hz2 hz1
  · rcases hcl hvx with h | h
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hvx' _ hD h
      exact Set.disjoint_left.1 hdisj hz1 hz2
    · exact hSv x hxS h

end Translate

section Ball

/-- The closed unit ball is the union of the open unit ball and the unit sphere; so is its image
under any map. -/
theorem range_eq_image_union_image {Z : Type*}
    (f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → Z) :
    range f = f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} ∪
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
  rw [← image_union, ← image_univ]
  congr 1
  ext x
  simp only [mem_univ, mem_union, true_iff]
  exact lt_or_eq_of_le (mem_closedBall_zero_iff.1 x.2)

/-- The image of the closed unit ball under a continuous map lies in the closure of the image of
the open unit ball. -/
theorem range_subset_closure_image {Z : Type*} [TopologicalSpace Z]
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → Z} (hf : Continuous f) :
    range f ⊆ closure (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
  have hdense : closure {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} = univ := by
    ext x
    simp only [mem_univ, iff_true]
    rw [closure_subtype]
    have h1 : Subtype.val '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} = ball 0 1 := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact mem_ball_zero_iff.2 hz
      · intro hy
        exact ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy, rfl⟩
    rw [h1, closure_ball _ one_ne_zero]
    exact x.2
  rw [← image_univ, ← hdense]
  exact image_closure_subset_closure_image hf

/-- The image of the open unit ball under a continuous map is connected. -/
theorem isPreconnected_image_lt {Z : Type*} [TopologicalSpace Z]
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → Z} (hf : Continuous f) :
    IsPreconnected (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
  have h1 : IsPreconnected {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    have h2 : {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} = Subtype.val ⁻¹' ball 0 1 := by
      ext x
      simp
    rw [h2, ← IsEmbedding.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right ball_subset_closedBall]
    exact (convex_ball 0 1).isPreconnected
  exact h1.image f hf.continuousOn

/-- The image of the unit sphere under a continuous map is connected. -/
theorem isPreconnected_image_eq {Z : Type*} [TopologicalSpace Z]
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → Z} (hf : Continuous f) :
    IsPreconnected (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) := by
  have h1 : IsPreconnected {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    have h2 : {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = Subtype.val ⁻¹' sphere 0 1 := by
      ext x
      simp
    rw [h2, ← IsEmbedding.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right sphere_subset_closedBall]
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      simp only [Fintype.card_fin]
      norm_num
    exact (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  exact h1.image f hf.continuousOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → F}

/-- Let `f` embed the closed unit ball in a real normed space, with open image of the open ball.
A nonzero translation that moves the boundary sphere off itself moves the whole ball off
itself. -/
theorem forall_add_notMem_range_of_isEmbedding [Nontrivial F] (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})) {v : F} (hv : v ≠ 0)
    (hSv : ∀ x ∈ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1},
      v + x ∉ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) :
    ∀ x ∈ range f, v + x ∉ range f := by
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcl : closure (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ⊆
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} ∪
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    rw [← range_eq_image_union_image]
    exact closure_minimal (image_subset_range _ _) (isCompact_range hfc).isClosed
  have hSD : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ⊆
      closure (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) :=
    (image_subset_range _ _).trans (range_subset_closure_image hfc)
  have hne : (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}).Nonempty :=
    ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩
  have hb : Bornology.IsBounded (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) :=
    (isCompact_range hfc).isBounded.subset (image_subset_range _ _)
  intro x hx hvx
  exact forall_add_notMem_closure hv hfo (isPreconnected_image_lt hfc) hne hb
    (isPreconnected_image_eq hfc) hSD hcl hSv x (range_subset_closure_image hfc hx)
    (range_subset_closure_image hfc hvx)

end Ball

section Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- The product of the 2-sphere and the real line is simply connected. -/
theorem simplyConnectedSpace_sphere_prod_real :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact SimplyConnectedSpace.prod

/-- The product of the 2-sphere and the real line is locally path connected. -/
theorem locallyPathConnectedSpace_sphere_prod_real :
    LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := by
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  infer_instance

/-- Spheres bound balls in quotients by translations.  Let `p : E → M` be the quotient map of a
real normed space `E` by a group `Λ` of translations acting properly discontinuously (Mathlib's
`IsAddQuotientCoveringMap`), with `M` Hausdorff.  If every bicollared 2-sphere of `E` bounds a
ball, then so does every bicollared 2-sphere of `M`. -/
theorem exists_ball_of_bicollar_of_isAddQuotientCoveringMap [Nontrivial E] [T2Space M]
    {Λ : AddSubgroup E} {p : E → M} (hp : IsAddQuotientCoveringMap p Λ)
    (hE : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → E, IsOpenEmbedding c →
      ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → E, IsEmbedding f ∧
        IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
          f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0))
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) := by
  have hsc := simplyConnectedSpace_sphere_prod_real
  have hlpc := locallyPathConnectedSpace_sphere_prod_real
  have cov : IsCoveringMap p := hp.isCoveringMap
  -- lift the bicollar
  let a₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  obtain ⟨e₀, he₀⟩ := hp.surjective (c a₀)
  obtain ⟨c', ⟨-, hc'⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨c, hc.continuous⟩ a₀ e₀ he₀
  have hc'p : ∀ a, p (c' a) = c a := fun a => congrFun hc' a
  have hc'inj : Function.Injective c' := fun a b hab =>
    hc.injective (by rw [← hc'p a, ← hc'p b, hab])
  have hc'emb : IsOpenEmbedding c' := by
    refine cov.isLocalHomeomorph.isOpenEmbedding_of_comp ?_ c'.continuous
    have : p ∘ c' = c := hc'
    rw [this]
    exact hc
  -- the lifted sphere bounds a ball `f`
  obtain ⟨f, hf, hfo, hfS⟩ := hE c' hc'emb
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  -- nonzero elements of `Λ` move the closed ball off itself
  have hΛ : ∀ g : Λ, (g : E) ≠ 0 → ∀ x ∈ range f, (g : E) + x ∉ range f := by
    intro g hg
    refine forall_add_notMem_range_of_isEmbedding hf hfo hg ?_
    intro x hx hx'
    rw [hfS] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    have h1 : p ((g : E) + c' (a, 0)) = p (c' (a, 0)) :=
      hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
    have hb' : c' (b, 0) = (g : E) + c' (a, 0) := hb
    have h2 : c (b, 0) = c (a, 0) := by rw [← hc'p, ← hc'p, hb', h1]
    have h3 : b = a := (Prod.ext_iff.1 (hc.injective h2)).1
    rw [h3] at hb'
    exact hg (right_eq_add.1 hb')
  have hinj : Function.Injective (p ∘ f) := by
    intro x y hxy
    have hxy' : p (f x) = p (f y) := hxy
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hxy'
    have hg' : (g : E) + f y = f x := hg
    by_cases h0 : (g : E) = 0
    · rw [h0, zero_add] at hg'
      exact hf.injective hg'.symm
    · exact absurd (hg' ▸ mem_range_self x) (hΛ g h0 (f y) (mem_range_self y))
  refine ⟨p ∘ f, ?_, ?_, ?_⟩
  · exact (Continuous.isClosedEmbedding (hp.continuous.comp hfc) hinj).isEmbedding
  · rw [image_comp]
    exact cov.isLocalHomeomorph.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    congr 1
    funext x
    exact hc'p (x, 0)

/-- Euclidean 3-space is homeomorphic to `(ℝ × ℝ) × ℝ`, through the three coordinates. -/
noncomputable def euclideanHomeomorphProd : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun q := !₂[q.1.1, q.1.2, q.2]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv q := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The covering of the 3-torus `(S¹ × S¹) × S¹` by `(ℝ × ℝ) × ℝ`, as a quotient by the group of
translations by the vectors with coordinates in `2πℤ`. -/
theorem isAddQuotientCoveringMap_torus3 :
    IsAddQuotientCoveringMap
      (Prod.map (Prod.map Circle.exp Circle.exp) Circle.exp :
        (ℝ × ℝ) × ℝ → (Circle × Circle) × Circle)
      (((AddSubgroup.zmultiples (2 * Real.pi)).prod (AddSubgroup.zmultiples (2 * Real.pi))).prod
        (AddSubgroup.zmultiples (2 * Real.pi))) :=
  (IsAddQuotientCoveringMap.prodMap Circle.isAddQuotientCoveringMap_exp
    Circle.isAddQuotientCoveringMap_exp).prodMap Circle.isAddQuotientCoveringMap_exp

/-- Every bicollared 2-sphere of the 3-torus `(S¹ × S¹) × S¹` bounds a ball: its lift to the
universal cover `ℝ³` bounds a ball by Alexander's theorem, and the covering projection embeds
that ball. -/
theorem exists_ball_of_bicollar_torus3
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → (Circle × Circle) × Circle}
    (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → (Circle × Circle) × Circle,
      IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact exists_ball_of_bicollar_of_isAddQuotientCoveringMap isAddQuotientCoveringMap_torus3
    (forall_bicollar_exists_ball_of_homeomorph euclideanHomeomorphProd
      fun _ hc' => Schoenflies.exists_ball_of_bicollar hrank hc') hc

end Descent

section Collar

/-- In a 3-manifold, with or without boundary, a 2-sphere with a closed collar has an open
collar.  Let `M` be a space with charts in the model space `H` of a model with corners on `ℝ³`,
let `S ⊆ M` be homeomorphic to the 2-sphere and let `b : S × [-1, 1] → M` be an embedding with
`b (x, 0) = x`.  Then there is an open embedding `c : sphere 0 1 × ℝ → M` with
`c (sphere 0 1 × {0}) = S`: reparametrise `b` over the open interval, which is homeomorphic to the
line; the resulting injective continuous map is open by invariance of domain. -/
theorem exists_isOpenEmbedding_collar_of_isEmbedding {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {b : S × Icc (-1 : ℝ) 1 → M} (hb : IsEmbedding b)
    (hb0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → b (x, t) = x)
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c ∧
      (range fun x => c (x, 0)) = S := by
  -- the line, squeezed into the interval
  have hmem : ∀ t : ℝ, ((Homeomorph.unitBall t : ball (0 : ℝ) 1) : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    intro t
    have h := (Homeomorph.unitBall t).2
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h
    exact ⟨h.1.le, h.2.le⟩
  let s : ℝ → Icc (-1 : ℝ) 1 := fun t => ⟨(Homeomorph.unitBall t : ball (0 : ℝ) 1), hmem t⟩
  have hs : Continuous s :=
    Continuous.subtype_mk (continuous_subtype_val.comp (Homeomorph.unitBall (E := ℝ)).continuous) _
  have hsinj : Function.Injective s := fun t u h =>
    (Homeomorph.unitBall (E := ℝ)).injective
      (Subtype.ext (congrArg (fun z : Icc (-1 : ℝ) 1 => (z : ℝ)) h))
  have hs0 : ((s 0 : Icc (-1 : ℝ) 1) : ℝ) = 0 := Homeomorph.coe_unitBall_apply_zero
  let c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M := fun p => b (e.symm p.1, s p.2)
  have hc : Continuous c :=
    hb.continuous.comp ((e.symm.continuous.comp continuous_fst).prodMk (hs.comp continuous_snd))
  have hcinj : Function.Injective c := by
    intro p q hpq
    have h := hb.injective hpq
    exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) (hsinj (congrArg Prod.snd h))
  have hopen : IsOpenMap c := by
    obtain ⟨h, -⟩ := RoundSphere.exists_homeomorph_radial (EuclideanSpace ℝ (Fin 3))
    refine Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := I) I.continuous I.injective
      (fun p => ?_) (fun q => ⟨chartAt H q, mem_chart_source H q⟩) hc hcinj
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨p⟩
    exact ⟨((isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp
      h.isOpenEmbedding).toOpenPartialHomeomorph _, mem_univ _⟩
  refine ⟨c, IsOpenEmbedding.of_continuous_injective_isOpenMap hc hcinj hopen, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change b (e.symm x, s 0) ∈ S
    rw [hb0 _ _ hs0]
    exact (e.symm x).2
  · intro hy
    refine ⟨e ⟨y, hy⟩, ?_⟩
    change b (e.symm (e ⟨y, hy⟩), s 0) = y
    rw [hb0 _ _ hs0, e.symm_apply_apply]

end Collar

end Manifold3
