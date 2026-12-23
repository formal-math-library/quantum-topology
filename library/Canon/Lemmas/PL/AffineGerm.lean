/-
Germs of affine maps: selections among finitely many affine maps, and the orientation character
of piecewise-linear embeddings and of coordinate changes.
-/
import Canon.PL.Groupoid
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Affine maps that are selections among finitely many affine maps

Two affine maps between finite-dimensional real normed spaces that agree on a set with nonempty
interior are equal.  Hence, if at each point of such a set one of finitely many pairs of affine
maps agrees, then some pair consists of equal maps; in particular an affine map which is a
selection among finitely many affine maps on such a set is one of them.  The image of a
neighbourhood under a model with corners has nonempty interior, so this applies to coordinate
expressions on manifolds with boundary.

## The orientation character of a piecewise-linear embedding

The main result, `PL.exists_sign_of_injOn_of_selection`, says that an injective continuous map
on a convex set with nonempty interior which is a selection among finitely many affine self-maps
of a finite-dimensional real normed space only uses affine maps whose determinants have one
sign.  `PL.exists_sign_of_injOn_of_selection_model` is the same statement near a point of a model
space with corners.

The proof joins two points in general position, at which the affine maps take pairwise different
values, by a segment in general position: it avoids the coincidence sets of codimension at least
two and the intersections of different coincidence hyperplanes, so that at each of its points
the maps in use agree exactly on one hyperplane (`PL.exists_sign_near_on_line`).  Crossing such a
wall the determinant keeps its sign (`PL.exists_sign_eventually_of_wall`): otherwise a convex
combination of the two linear parts would kill a vector pointing across the wall, and the map
would take the same value at two points on different sides of it.

## Orientation characters of coordinate changes

Hence every member of the piecewise-linear structure groupoid `PL.plGroupoid I` has an
orientation character at each point of its source
(`PL.exists_signedSelection_of_mem_plGroupoid`), which is unique, locally constant and
multiplicative.  For two charts `c`, `e` of a piecewise-linear manifold, `PL.transitionSign I c e x`
is the orientation character of their coordinate change at `x`.  Signs on the charts of an atlas
that are compatible with these characters extend to the maximal piecewise-linear atlas
(`PL.exists_sign_maximalAtlas_of_atlas`).

## Products

The product of two piecewise-linear local homeomorphisms is piecewise linear for the product
model (`PL.prod_mem_plGroupoid`), so a product of piecewise-linear manifolds is one
(`PL.hasGroupoid_prod`), and orientation characters multiply (`PL.signedSelection_prodMap`).
-/

open Set Filter Topology
open scoped Manifold

namespace PL

section Germ

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two distinct affine maps agree only on a set with empty interior. -/
theorem interior_affine_eq_of_ne {a b : E →ᵃ[ℝ] F} (hab : a ≠ b) :
    interior {v | a v = b v} = ∅ := by
  by_contra hne
  have hne' : (interior {v | a v = b v}).Nonempty := nonempty_iff_ne_empty.2 hne
  have hspan : affineSpan ℝ {v | a v = b v} = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hne'.mono (interior_mono (subset_convexHull ℝ _)))
  exact hab (AffineMap.ext_on hspan (fun v hv => hv))

variable [FiniteDimensional ℝ E]

/-- If at every point of a set with nonempty interior the two members of one of finitely many
pairs of affine maps agree, then some pair consists of two equal maps. -/
theorem exists_affine_eq_of_forall_exists_eq (P : Finset ((E →ᵃ[ℝ] F) × (E →ᵃ[ℝ] F)))
    {W : Set E} (hW : (interior W).Nonempty) (h : ∀ v ∈ W, ∃ p ∈ P, p.1 v = p.2 v) :
    ∃ p ∈ P, p.1 = p.2 := by
  classical
  by_contra hP
  have hP' : ∀ p ∈ P, p.1 ≠ p.2 := fun p hp hpp => hP ⟨p, hp, hpp⟩
  have hclosed : ∀ p : (E →ᵃ[ℝ] F) × (E →ᵃ[ℝ] F), IsClosed {v | p.1 v = p.2 v} := fun p =>
    isClosed_eq p.1.continuous_of_finiteDimensional p.2.continuous_of_finiteDimensional
  have key : ∀ B : Finset ((E →ᵃ[ℝ] F) × (E →ᵃ[ℝ] F)), B ⊆ P →
      interior (⋃ p ∈ B, {v | p.1 v = p.2 v}) = ∅ := by
    intro B
    induction B using Finset.induction_on with
    | empty => intro _; simp
    | insert b B hb ih =>
      intro hBP
      have hB : IsClosed (⋃ p ∈ B, {v | p.1 v = p.2 v}) :=
        B.finite_toSet.isClosed_biUnion fun p _ => hclosed p
      rw [Finset.set_biUnion_insert, union_comm, interior_union_isClosed_of_interior_empty hB
        (interior_affine_eq_of_ne (hP' b (hBP (Finset.mem_insert_self b B))))]
      exact ih (fun a ha => hBP (Finset.mem_insert_of_mem ha))
  have hsub : W ⊆ ⋃ p ∈ P, {v | p.1 v = p.2 v} := by
    intro v hv
    obtain ⟨p, hp, hpv⟩ := h v hv
    exact mem_biUnion hp hpv
  have := interior_mono hsub
  rw [key P (Finset.Subset.refl P)] at this
  exact hW.ne_empty (subset_empty_iff.1 this)

/-- If an affine map `T` agrees, at every point of a set with nonempty interior, with one of
finitely many affine maps, then `T` is one of these maps. -/
theorem affineMap_mem_of_forall_exists_eq (T : E →ᵃ[ℝ] F) (A : Finset (E →ᵃ[ℝ] F)) {W : Set E}
    (hW : (interior W).Nonempty) (h : ∀ v ∈ W, ∃ a ∈ A, T v = a v) : T ∈ A := by
  classical
  obtain ⟨p, hp, hpp⟩ := exists_affine_eq_of_forall_exists_eq (A.image fun a => (T, a)) hW
    (fun v hv => by
      obtain ⟨a, ha, hav⟩ := h v hv
      exact ⟨(T, a), Finset.mem_image_of_mem _ ha, hav⟩)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
  have hTa : T = a := hpp
  exact hTa ▸ ha

end Germ

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The image under a model with corners of a neighbourhood of a point of the model space
contains a nonempty open subset of the model vector space. -/
theorem nonempty_interior_image_of_mem_nhds (I : ModelWithCorners ℝ E H) {x : H} {u : Set H}
    (hu : u ∈ 𝓝 x) : (interior (I '' u)).Nonempty := by
  obtain ⟨O, hO, hOu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (I.image_mem_nhdsWithin hu)
  obtain ⟨O', hO'O, hO'open, hxO'⟩ := mem_nhds_iff.1 hO
  have hx : I x ∈ closure (interior (range I)) := I.range_subset_closure_interior (mem_range_self x)
  obtain ⟨v, hvO', hv⟩ := mem_closure_iff.1 hx O' hO'open hxO'
  refine ⟨v, ?_⟩
  have hopen : IsOpen (O' ∩ interior (range I)) := hO'open.inter isOpen_interior
  refine interior_maximal ?_ hopen ⟨hvO', hv⟩
  exact fun w hw => hOu ⟨hO'O hw.1, interior_subset hw.2⟩

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If a map on the model space is, on a neighbourhood `u` of `x`, a selection among the finitely
many affine maps in `A` applied to the model coordinate, and is given near `x` by the single
affine map `T` of the coordinate, then `T` belongs to `A`. -/
theorem affineMap_mem_of_selection_of_eventually_eq (I : ModelWithCorners ℝ E H) {f : H → F}
    {x : H} {u : Set H} (hu : u ∈ 𝓝 x) (A : Finset (E →ᵃ[ℝ] F))
    (hsel : ∀ y ∈ u, ∃ a ∈ A, f y = a (I y)) (T : E →ᵃ[ℝ] F)
    (hT : ∀ᶠ y in 𝓝 x, f y = T (I y)) : T ∈ A := by
  have hu' : u ∩ {y | f y = T (I y)} ∈ 𝓝 x := inter_mem hu hT
  refine affineMap_mem_of_forall_exists_eq T A (nonempty_interior_image_of_mem_nhds I hu') ?_
  rintro v ⟨y, hy, rfl⟩
  obtain ⟨a, ha, hay⟩ := hsel y hy.1
  exact ⟨a, ha, hy.2.symm.trans hay⟩

/-- If a map on the model space is, near `x`, a selection among the affine maps in `A` and also a
selection among the affine maps in `A'`, both applied to the model coordinate, then the two
finite families have a common member. -/
theorem exists_mem_of_selection_of_selection (I : ModelWithCorners ℝ E H) {f : H → F} {x : H}
    {u u' : Set H} (hu : u ∈ 𝓝 x) (hu' : u' ∈ 𝓝 x) (A A' : Finset (E →ᵃ[ℝ] F))
    (hsel : ∀ y ∈ u, ∃ a ∈ A, f y = a (I y)) (hsel' : ∀ y ∈ u', ∃ a ∈ A', f y = a (I y)) :
    ∃ a ∈ A, a ∈ A' := by
  classical
  obtain ⟨p, hp, hpp⟩ := exists_affine_eq_of_forall_exists_eq (A ×ˢ A')
    (nonempty_interior_image_of_mem_nhds I (inter_mem hu hu')) (by
      rintro v ⟨y, hy, rfl⟩
      obtain ⟨a, ha, hay⟩ := hsel y hy.1
      obtain ⟨a', ha', hay'⟩ := hsel' y hy.2
      exact ⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, hay.symm.trans hay'⟩)
  obtain ⟨ha, ha'⟩ := Finset.mem_product.1 hp
  exact ⟨p.1, ha, hpp ▸ ha'⟩

end Model

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The value of an affine map at `y`, developed at `z`. -/
theorem affineMap_apply_eq_linear_sub_add (c : E →ᵃ[ℝ] E) (y z : E) :
    c y = c.linear (y - z) + c z := by
  have h := c.map_vadd z (y - z)
  simp only [vadd_eq_add, sub_add_cancel] at h
  exact h

/-- Two signs of a real number agree. -/
theorem units_eq_of_mul_pos {ε ε' : ℤˣ} {d : ℝ} (h : 0 < ((ε : ℤ) : ℝ) * d)
    (h' : 0 < ((ε' : ℤ) : ℝ) * d) : ε = ε' := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · exfalso
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
      Left.neg_pos_iff] at h h'
    exact lt_asymm h h'
  · exfalso
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
      Left.neg_pos_iff] at h h'
    exact lt_asymm h h'
  · rfl

/-- At a point where the members of `A` take pairwise different values, the sign of the
determinant of the member that `f` uses is determined. -/
theorem sign_eq_of_forall_eq_imp_eq {f : E → E} (A : Finset (E →ᵃ[ℝ] E)) {y : E}
    (hy : ∀ a ∈ A, ∀ b ∈ A, a y = b y → a = b) {ε ε' : ℤˣ}
    (h : ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f y = a y)
    (h' : ∃ a ∈ A, 0 < ((ε' : ℤ) : ℝ) * LinearMap.det a.linear ∧ f y = a y) : ε = ε' := by
  obtain ⟨a, ha, h1, hfa⟩ := h
  obtain ⟨b, hb, h2, hfb⟩ := h'
  obtain rfl : a = b := hy a ha b hb (hfa.symm.trans hfb)
  exact units_eq_of_mul_pos h1 h2

/-- If `w ∉ N₁` and the common part of `N₁` and `N₂` spans the space together with `w`, then
`N₁` is contained in `N₂`. -/
theorem le_of_inf_sup_span_singleton_eq_top {N₁ N₂ : Submodule ℝ E}
    {w : E} (hw : w ∉ N₁) (h : (N₁ ⊓ N₂) ⊔ Submodule.span ℝ {w} = ⊤) : N₁ ≤ N₂ := by
  intro n hn
  have hn' : n ∈ (N₁ ⊓ N₂) ⊔ Submodule.span ℝ {w} := by rw [h]; trivial
  obtain ⟨m, hm, u, hu, rfl⟩ := Submodule.mem_sup.1 hn'
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hu
  have hμw : μ • w ∈ N₁ := by
    have := N₁.sub_mem hn hm.1
    simpa using this
  have hμ : μ = 0 := by
    by_contra hμ
    exact hw (by simpa [smul_smul, inv_mul_cancel₀ hμ] using N₁.smul_mem μ⁻¹ hμw)
  simpa [hμ] using hm.2

/-- A linear functional with a prescribed kernel complementary to a line: if `w ∉ N` and `N`
together with `w` spans the space, some linear functional vanishes exactly on `N` and takes the
value one at `w`. -/
theorem exists_linear_eq_zero_iff_mem {N : Submodule ℝ E} {w : E} (hw : w ∉ N)
    (hsup : N ⊔ Submodule.span ℝ {w} = ⊤) :
    ∃ l : E →ₗ[ℝ] ℝ, l w = 1 ∧ ∀ v, l v = 0 ↔ v ∈ N := by
  obtain ⟨g, hgw, hgN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  have hgN' : ∀ n ∈ N, g n = 0 := by
    intro n hn
    have : g n ∈ N.map g := Submodule.mem_map_of_mem hn
    rw [hgN] at this
    simpa using this
  refine ⟨(g w)⁻¹ • g, by simp [hgw], fun v => ⟨fun hv => ?_, fun hv => by simp [hgN' v hv]⟩⟩
  have hvtop : v ∈ N ⊔ Submodule.span ℝ {w} := by rw [hsup]; trivial
  obtain ⟨n, hn, u, hu, rfl⟩ := Submodule.mem_sup.1 hvtop
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hu
  have : μ = 0 := by
    simp only [LinearMap.smul_apply, map_add, hgN' n hn, map_smul, smul_eq_mul] at hv
    rw [mul_zero, zero_add, inv_mul_cancel₀ hgw, mul_one] at hv
    exact hv
  simpa [this] using hn

/-- If two pairs of affine maps agree at `z`, the differences `s - p`, for `s` in the common part
of their two coincidence sets, lie in the common part of the kernels of the differences of the
linear parts, up to multiples of `z - p`. -/
theorem span_image_sub_le (c d c' d' : E →ᵃ[ℝ] E) (p : E) {z : E} (hz : c z = d z)
    (hz' : c' z = d' z) :
    Submodule.span ℝ ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})) ≤
      (LinearMap.ker (c.linear - d.linear) ⊓ LinearMap.ker (c'.linear - d'.linear)) ⊔
        Submodule.span ℝ {z - p} := by
  rw [Submodule.span_le]
  rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
  have hmem : ∀ a b : E →ᵃ[ℝ] E, a z = b z → a s = b s →
      s - z ∈ LinearMap.ker (a.linear - b.linear) := by
    intro a b hab habs
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rw [affineMap_apply_eq_linear_sub_add a s z, affineMap_apply_eq_linear_sub_add b s z,
      hab] at habs
    exact add_right_cancel habs
  have : (fun s => s - p) s = (s - z) + (z - p) := by
    change s - p = _
    abel
  rw [SetLike.mem_coe, this]
  exact Submodule.add_mem_sup ⟨hmem c d hz hs, hmem c' d' hz' hs'⟩
    (Submodule.mem_span_singleton_self _)

/-- On a line through a point `p` at which the members of `A` take pairwise different values,
only finitely many parameters give points at which two different members of `A` agree. -/
theorem finite_setOf_not_forall_eq_imp_eq_on_line (A : Finset (E →ᵃ[ℝ] E)) {p : E}
    (hp : ∀ a ∈ A, ∀ b ∈ A, a p = b p → a = b) (w : E) :
    {t : ℝ | ¬ ∀ a ∈ A, ∀ b ∈ A, a (p + t • w) = b (p + t • w) → a = b}.Finite := by
  classical
  have hsub : {t : ℝ | ¬ ∀ a ∈ A, ∀ b ∈ A, a (p + t • w) = b (p + t • w) → a = b} ⊆
      ⋃ π ∈ ((A ×ˢ A).filter fun π => π.1 ≠ π.2 : Finset _),
        {t : ℝ | π.1 (p + t • w) = π.2 (p + t • w)} := by
    intro t ht
    simp only [mem_ofPred_eq] at ht
    push Not at ht
    obtain ⟨a, ha, b, hb, hab, hne⟩ := ht
    exact mem_biUnion (x := (a, b))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hne⟩) hab
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun π hπ => ?_).subset hsub
  obtain ⟨hπA, hne⟩ := Finset.mem_filter.1 hπ
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hπA
  refine Set.Subsingleton.finite fun t₁ h₁ t₂ h₂ => ?_
  by_contra htt
  have hlin : ∀ t : ℝ, π.1 (p + t • w) = π.2 (p + t • w) →
      t • (π.1.linear w - π.2.linear w) = π.2 p - π.1 p := by
    intro t h
    rw [affineMap_apply_eq_linear_sub_add π.1 _ p, affineMap_apply_eq_linear_sub_add π.2 _ p,
      add_sub_cancel_left, map_smul, map_smul] at h
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_comm (π.2 p)]
    exact h
  have h12 : (t₁ - t₂) • (π.1.linear w - π.2.linear w) = 0 := by
    rw [sub_smul, hlin t₁ h₁, hlin t₂ h₂, sub_self]
  have hw : π.1.linear w - π.2.linear w = 0 :=
    (smul_eq_zero.1 h12).resolve_left (sub_ne_zero.2 htt)
  have := hlin t₁ h₁
  rw [hw, smul_zero] at this
  exact hne (hp π.1 ha π.2 hb (sub_eq_zero.1 this.symm).symm)

end Algebra

section Rigid

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local rigidity of selections: if `f` is continuous at `y` within `S`, is on `S` a selection
among the finitely many affine maps in `B`, and every member of `B` taking the value `c y` at `y`
is `c`, where `f y = c y`, then `f` agrees with `c` near `y` within `S`. -/
theorem eventually_eq_of_selection_of_forall_eq {f : E → F} {S : Set E} {y : E}
    (hf : ContinuousWithinAt f S y) (B : Finset (E →ᵃ[ℝ] F))
    (hsel : ∀ v ∈ S, ∃ b ∈ B, f v = b v) {c : E →ᵃ[ℝ] F} (hc : f y = c y)
    (hne : ∀ b ∈ B, b y = c y → b = c) : ∀ᶠ v in 𝓝[S] y, f v = c v := by
  have h1 : ∀ b ∈ B, ∀ᶠ v in 𝓝[S] y, b ≠ c → f v ≠ b v := by
    intro b hb
    by_cases hbc : b = c
    · exact Eventually.of_forall fun v h => (h hbc).elim
    · have hby : f y - b y ≠ 0 := by
        rw [hc, sub_ne_zero]
        exact fun h => hbc (hne b hb h.symm)
      have hcont : ContinuousWithinAt (fun v => f v - b v) S y :=
        hf.sub b.continuous_of_finiteDimensional.continuousWithinAt
      filter_upwards [hcont.eventually_ne hby] with v hv _
      exact sub_ne_zero.1 hv
  filter_upwards [(eventually_all_finset B).2 h1, eventually_mem_nhdsWithin] with v hv hvS
  obtain ⟨b, hb, hfb⟩ := hsel v hvS
  by_cases hbc : b = c
  · rw [hfb, hbc]
  · exact absurd hfb (hv b hb hbc)

/-- A continuous selection on a preconnected set among finitely many affine maps that take
pairwise different values at every point of the set is a single one of these maps. -/
theorem eqOn_of_selection_of_isPreconnected {f : E → F} {S : Set E} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (B : Finset (E →ᵃ[ℝ] F)) (hsel : ∀ v ∈ S, ∃ b ∈ B, f v = b v)
    (hne : ∀ v ∈ S, ∀ b ∈ B, ∀ b' ∈ B, b v = b' v → b = b') {c : E →ᵃ[ℝ] F} (hcB : c ∈ B)
    {y : E} (hy : y ∈ S) (hc : f y = c y) : EqOn f c S := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hclopen : IsClopen {v : S | f v = c v} := by
    refine ⟨isClosed_eq (continuousOn_iff_continuous_domRestrict.1 hf)
      (c.continuous_of_finiteDimensional.comp continuous_subtype_val), ?_⟩
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v, hv⟩ (hfv : f v = c v)
    have := eventually_eq_of_selection_of_forall_eq (hf v hv) B hsel hfv
      (fun b hb h => hne v hv b hb c hcB h)
    rw [nhdsWithin_eq_map_subtype_coe hv, eventually_map] at this
    exact this
  have huniv := hclopen.eq_univ ⟨⟨y, hy⟩, hc⟩
  intro v hv
  have : (⟨v, hv⟩ : S) ∈ {v : S | f v = c v} := by rw [huniv]; trivial
  exact this

end Rigid

section Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine self-map that is injective on a neighbourhood of a point has a linear part of
nonzero determinant. -/
theorem det_linear_ne_zero_of_injOn {a : E →ᵃ[ℝ] E} {V : Set E} {y : E} (hV : V ∈ 𝓝 y)
    (hinj : InjOn a V) : LinearMap.det a.linear ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
  have hcont : ContinuousAt (fun t : ℝ => y + t • v) 0 := by fun_prop
  have h0 : (fun t : ℝ => y + t • v) 0 = y := by simp
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ V := hcont (by rwa [h0])
  obtain ⟨t, htV, ht0⟩ : ∃ t : ℝ, y + t • v ∈ V ∧ t ≠ 0 := by
    have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, y + t • v ∈ V ∧ t ≠ 0 :=
      (hmem.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
    exact hne.exists
  have hyV : y ∈ V := mem_of_mem_nhds hV
  have heq : a (y + t • v) = a y := by
    have h := a.map_vadd y (t • v)
    simp only [vadd_eq_add] at h
    rw [add_comm, h, map_smul, LinearMap.mem_ker.1 hv, smul_zero, zero_add]
  have := hinj htV hyV heq
  have htv : t • v = 0 := by simpa using this
  rcases smul_eq_zero.1 htv with h | h
  · exact ht0 h
  · exact hv0 h

/-- If two linear endomorphisms have determinants of opposite signs, some proper convex
combination of them kills a nonzero vector. -/
theorem exists_ne_zero_convex_comb_eq_zero [FiniteDimensional ℝ E] {c d : E →ₗ[ℝ] E}
    (h : LinearMap.det c * LinearMap.det d < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ v : E, v ≠ 0 ∧ (1 - t) • c v + t • d v = 0 := by
  let C : E →L[ℝ] E := LinearMap.toContinuousLinearMap c
  let D : E →L[ℝ] E := LinearMap.toContinuousLinearMap d
  let φ : ℝ → ℝ := fun t => ((1 - t) • C + t • D).det
  have hφ : Continuous φ := by
    have : Continuous fun t : ℝ => (1 - t) • C + t • D := by fun_prop
    exact ContinuousLinearMap.continuous_det.comp this
  have h0 : φ 0 = LinearMap.det c := by simp [φ, C, ContinuousLinearMap.det]
  have h1 : φ 1 = LinearMap.det d := by simp [φ, D, ContinuousLinearMap.det]
  have hmem : (0 : ℝ) ∈ uIcc (φ 0) (φ 1) := by
    rw [h0, h1, mem_uIcc]
    rcases lt_or_gt_of_ne (show LinearMap.det c ≠ 0 by rintro hc; simp [hc] at h) with hc | hc
    · left
      exact ⟨hc.le, by nlinarith⟩
    · right
      exact ⟨by nlinarith, hc.le⟩
  obtain ⟨t, ht, hφt⟩ := intermediate_value_uIcc (hφ.continuousOn) hmem
  rw [uIcc_of_le zero_le_one] at ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [h0] at hφt
    simp [hφt] at h
  have ht1 : t ≠ 1 := by
    rintro rfl
    rw [h1] at hφt
    simp [hφt] at h
  have hdet : LinearMap.det ((1 - t) • c + t • d) = 0 := by
    have : (((1 - t) • C + t • D : E →L[ℝ] E) : E →ₗ[ℝ] E) = (1 - t) • c + t • d := by
      ext v; simp [C, D]
    rw [← this]
    exact hφt
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
  refine ⟨t, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1, v, hv0, ?_⟩
  simpa using LinearMap.mem_ker.1 hv

end Det

section Wall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a point `z`, a continuous selection among finitely many affine maps is a selection among
those of them that take the value `f z` at `z`. -/
theorem eventually_exists_mem_filter_eq {f : E → E} {K : Set E} {z : E} (hK : K ∈ 𝓝 z)
    (hf : ContinuousOn f K) (A : Finset (E →ᵃ[ℝ] E)) (hsel : ∀ y ∈ K, ∃ a ∈ A, f y = a y) :
    ∀ᶠ y in 𝓝 z, ∃ a ∈ A, a z = f z ∧ f y = a y := by
  have hcont : ContinuousAt f z := hf.continuousAt hK
  have h1 : ∀ b ∈ A, ∀ᶠ y in 𝓝 z, b z ≠ f z → f y ≠ b y := by
    intro b _
    by_cases hb : b z = f z
    · exact Eventually.of_forall fun y h => (h hb).elim
    · have hne : f z - b z ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
      have hc : ContinuousAt (fun y => f y - b y) z :=
        hcont.sub b.continuous_of_finiteDimensional.continuousAt
      filter_upwards [hc.eventually_ne hne] with y hy _
      exact sub_ne_zero.1 hy
  filter_upwards [(eventually_all_finset A).2 h1, hK] with y hy hyK
  obtain ⟨a, ha, hfa⟩ := hsel y hyK
  refine ⟨a, ha, ?_, hfa⟩
  by_contra haz
  exact hy a ha haz hfa

/-- Crossing a wall.  Let `f` be continuous and injective near `z` and a selection among the
finitely many affine maps in `A`.  Suppose that any two different members of `A` with the value
`f z` at `z` have linear parts which agree exactly on the hyperplane `N`, and let `w` be a vector
outside `N`.  Then the members of `A` that `f` uses at the points `z + τ • w`, for small `τ ≠ 0`
of either sign, all have determinants of one sign. -/
theorem exists_sign_eventually_of_wall {f : E → E} {K : Set E} {z : E} (hK : K ∈ 𝓝 z)
    (hf : ContinuousOn f K) (hinj : InjOn f K) (A : Finset (E →ᵃ[ℝ] E))
    (hsel : ∀ y ∈ K, ∃ a ∈ A, f y = a y) {N : Submodule ℝ E} {w : E} (hw : w ∉ N)
    (hsup : N ⊔ Submodule.span ℝ {w} = ⊤)
    (hN : ∀ c ∈ A, ∀ d ∈ A, c z = f z → d z = f z → c ≠ d →
      LinearMap.ker (c.linear - d.linear) = N) :
    ∃ ε : ℤˣ, ∀ᶠ τ : ℝ in 𝓝[≠] 0, ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧
      f (z + τ • w) = a (z + τ • w) := by
  classical
  obtain ⟨l, hlw, hlN⟩ := exists_linear_eq_zero_iff_mem hw hsup
  have hlc : Continuous l := l.continuous_of_finiteDimensional
  -- a ball on which `f` is a selection among the maps with the value `f z` at `z`
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_exists_mem_filter_eq hK hf A hsel).and hK)
  set Az : Finset (E →ᵃ[ℝ] E) := A.filter fun a => a z = f z with hAz
  have hselz : ∀ y ∈ Metric.ball z r, ∃ a ∈ Az, f y = a y := by
    intro y hy
    obtain ⟨a, ha, haz, hfa⟩ := (hball y hy).1
    exact ⟨a, Finset.mem_filter.2 ⟨ha, haz⟩, hfa⟩
  have hballK : Metric.ball z r ⊆ K := fun y hy => (hball y hy).2
  -- the two open half balls
  set Bp : Set E := Metric.ball z r ∩ {y | l z < l y} with hBp
  set Bm : Set E := Metric.ball z r ∩ {y | l y < l z} with hBm
  have hBpc : IsPreconnected Bp :=
    ((convex_ball z r).inter (convex_halfSpace_gt l.isLinear (l z))).isPreconnected
  have hBmc : IsPreconnected Bm :=
    ((convex_ball z r).inter (convex_halfSpace_lt l.isLinear (l z))).isPreconnected
  have hBpo : IsOpen Bp := Metric.isOpen_ball.inter (isOpen_lt continuous_const hlc)
  have hBmo : IsOpen Bm := Metric.isOpen_ball.inter (isOpen_lt hlc continuous_const)
  -- off the wall the maps with the value `f z` at `z` take different values
  have hdiff : ∀ y, l y ≠ l z → ∀ c ∈ Az, ∀ d ∈ Az, c y = d y → c = d := by
    intro y hy c hc d hd hcd
    by_contra hne
    obtain ⟨hcA, hcz⟩ := Finset.mem_filter.1 hc
    obtain ⟨hdA, hdz⟩ := Finset.mem_filter.1 hd
    have hker := hN c hcA d hdA hcz hdz hne
    have hmem : y - z ∈ LinearMap.ker (c.linear - d.linear) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      have h1 := affineMap_apply_eq_linear_sub_add c y z
      have h2 := affineMap_apply_eq_linear_sub_add d y z
      rw [h1, h2, hcz, hdz] at hcd
      exact add_right_cancel hcd
    rw [hker, ← hlN, map_sub, sub_eq_zero] at hmem
    exact hy hmem
  -- the points `z + τ • w`
  set δ : ℝ := r / (‖w‖ + 1) with hδ
  have hδ0 : 0 < δ := div_pos hr (by positivity)
  have hpt : ∀ τ : ℝ, |τ| < δ → z + τ • w ∈ Metric.ball z r := by
    intro τ hτ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |τ| * ‖w‖ ≤ |τ| * (‖w‖ + 1) := by gcongr; linarith
    have h2 : |τ| * (‖w‖ + 1) < r := by
      rw [hδ, lt_div_iff₀ (by positivity)] at hτ
      exact hτ
    linarith
  have hl : ∀ τ : ℝ, l (z + τ • w) = l z + τ := by
    intro τ
    rw [map_add, map_smul, hlw, smul_eq_mul, mul_one]
  have hyp : z + (δ / 2) • w ∈ Bp :=
    ⟨hpt _ (by rw [abs_of_pos (by positivity)]; linarith), by
      change l z < l (z + (δ / 2) • w)
      rw [hl]; linarith⟩
  have hym : z + (-(δ / 2)) • w ∈ Bm :=
    ⟨hpt _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith), by
      change l (z + (-(δ / 2)) • w) < l z
      rw [hl]; linarith⟩
  -- `f` is one affine map on each half ball
  obtain ⟨cp, hcp, hfcp⟩ := hselz _ hyp.1
  obtain ⟨cm, hcm, hfcm⟩ := hselz _ hym.1
  have hEp : EqOn f cp Bp :=
    eqOn_of_selection_of_isPreconnected hBpc (hf.mono (inter_subset_left.trans hballK)) Az
      (fun y hy => hselz y hy.1) (fun y hy => hdiff y (ne_of_gt hy.2)) hcp hyp hfcp
  have hEm : EqOn f cm Bm :=
    eqOn_of_selection_of_isPreconnected hBmc (hf.mono (inter_subset_left.trans hballK)) Az
      (fun y hy => hselz y hy.1) (fun y hy => hdiff y (ne_of_lt hy.2)) hcm hym hfcm
  have hdp : LinearMap.det cp.linear ≠ 0 :=
    det_linear_ne_zero_of_injOn (hBpo.mem_nhds hyp) fun x hx y hy hxy =>
      hinj (hballK hx.1) (hballK hy.1) (by rw [hEp hx, hEp hy, hxy])
  have hdm : LinearMap.det cm.linear ≠ 0 :=
    det_linear_ne_zero_of_injOn (hBmo.mem_nhds hym) fun x hx y hy hxy =>
      hinj (hballK hx.1) (hballK hy.1) (by rw [hEm hx, hEm hy, hxy])
  obtain ⟨hcpA, hcpz⟩ := Finset.mem_filter.1 hcp
  obtain ⟨hcmA, hcmz⟩ := Finset.mem_filter.1 hcm
  -- the two determinants have one sign
  have hsign : 0 < LinearMap.det cm.linear * LinearMap.det cp.linear := by
    by_contra hnot
    have hlt : LinearMap.det cm.linear * LinearMap.det cp.linear < 0 :=
      lt_of_le_of_ne (not_lt.1 hnot) (mul_ne_zero hdm hdp)
    obtain ⟨t, ht0, ht1, v, hv0, hv⟩ := exists_ne_zero_convex_comb_eq_zero hlt
    have hne : cm ≠ cp := by
      rintro rfl
      nlinarith [mul_self_nonneg (LinearMap.det cm.linear)]
    have hker := hN cm hcmA cp hcpA hcmz hcpz hne
    have hlv : l v ≠ 0 := by
      intro hlv0
      have hvN : v ∈ LinearMap.ker (cm.linear - cp.linear) := by rw [hker, ← hlN]; exact hlv0
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hvN
      rw [← hvN, ← add_smul, sub_add_cancel, one_smul] at hv
      have hbot : LinearMap.ker cm.linear = ⊥ := by
        by_contra hb
        exact hdm (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hb)
      have : v ∈ LinearMap.ker cm.linear := LinearMap.mem_ker.2 hv
      rw [hbot] at this
      exact hv0 (by simpa using this)
    -- a small multiple `u` of `v` with `l u > 0`
    set v₁ : E := (l v)⁻¹ • v with hv₁
    have hlv₁ : l v₁ = 1 := by rw [hv₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]
    have hv₁0 : v₁ ≠ 0 := smul_ne_zero (inv_ne_zero hlv) hv0
    set s : ℝ := r / (‖v₁‖ + 1) with hs
    have hs0 : 0 < s := div_pos hr (by positivity)
    set u : E := s • v₁ with hu
    have hu0 : u ≠ 0 := smul_ne_zero hs0.ne' hv₁0
    have hlu : l u = s := by rw [hu, map_smul, hlv₁, smul_eq_mul, mul_one]
    have hunorm : ‖u‖ < r := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hs, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v₁]
    have hcomb : (1 - t) • cm.linear u + t • cp.linear u = 0 := by
      rw [hu, hv₁]
      simp only [map_smul]
      rw [smul_comm (1 - t), smul_comm (1 - t), smul_comm t, smul_comm t, ← smul_add, ← smul_add,
        hv, smul_zero, smul_zero]
    have hup : z + t • u ∈ Bp := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0]
        nlinarith [norm_nonneg u]
      · change l z < l (z + t • u)
        rw [map_add, map_smul, hlu, smul_eq_mul]
        nlinarith
    have hum : z + (-(1 - t)) • u ∈ Bm := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos (by linarith)]
        nlinarith [norm_nonneg u]
      · change l (z + (-(1 - t)) • u) < l z
        rw [map_add, map_smul, hlu, smul_eq_mul]
        nlinarith
    have hfp : f (z + t • u) = t • cp.linear u + f z := by
      rw [hEp hup, affineMap_apply_eq_linear_sub_add cp _ z, add_sub_cancel_left, map_smul, hcpz]
    have hfm : f (z + (-(1 - t)) • u) = -((1 - t) • cm.linear u) + f z := by
      rw [hEm hum, affineMap_apply_eq_linear_sub_add cm _ z, add_sub_cancel_left, map_smul, hcmz,
        neg_smul]
    have heq : f (z + t • u) = f (z + (-(1 - t)) • u) := by
      rw [hfp, hfm]
      congr 1
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hcomb
    have := hinj (hballK hup.1) (hballK hum.1) heq
    have h0 : u = 0 := by
      have h1 : t • u = (-(1 - t)) • u := add_left_cancel this
      have h2 : (t - -(1 - t)) • u = 0 := by rw [sub_smul, h1, sub_self]
      have h3 : t - -(1 - t) = (1 : ℝ) := by ring
      rw [h3, one_smul] at h2
      exact h2
    exact hu0 h0
  -- the sign
  obtain ⟨ε, hεp, hεm⟩ : ∃ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * LinearMap.det cp.linear ∧
      0 < ((ε : ℤ) : ℝ) * LinearMap.det cm.linear := by
    rcases lt_or_gt_of_ne hdp with h | h
    · refine ⟨-1, by simpa using h, ?_⟩
      have : LinearMap.det cm.linear < 0 := by nlinarith
      simpa using this
    · refine ⟨1, by simpa using h, ?_⟩
      have : 0 < LinearMap.det cm.linear := by nlinarith
      simpa using this
  refine ⟨ε, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with τ hτ hτ0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
  rcases lt_or_gt_of_ne (show τ ≠ 0 from hτ0) with h | h
  · have hmem : z + τ • w ∈ Bm := ⟨hpt τ hτ, by
      change l (z + τ • w) < l z
      rw [hl]; linarith⟩
    exact ⟨cm, hcmA, hεm, hEm hmem⟩
  · have hmem : z + τ • w ∈ Bp := ⟨hpt τ hτ, by
      change l z < l (z + τ • w)
      rw [hl]; linarith⟩
    exact ⟨cp, hcpA, hεp, hEp hmem⟩

end Wall

section Generic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The points at which any two different members of a finite family of affine maps take
different values form a dense open set. -/
theorem isOpen_and_dense_setOf_forall_eq_imp_eq (A : Finset (E →ᵃ[ℝ] F)) :
    IsOpen {y : E | ∀ a ∈ A, ∀ b ∈ A, a y = b y → a = b} ∧
      Dense {y : E | ∀ a ∈ A, ∀ b ∈ A, a y = b y → a = b} := by
  classical
  have hset : {y : E | ∀ a ∈ A, ∀ b ∈ A, a y = b y → a = b} =
      ⋂ π ∈ (A ×ˢ A : Finset _), {y : E | π.1 y = π.2 y → π.1 = π.2} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_product, and_imp, Prod.forall]
    exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩
  have hopen : ∀ π : (E →ᵃ[ℝ] F) × (E →ᵃ[ℝ] F), IsOpen {y : E | π.1 y = π.2 y → π.1 = π.2} := by
    intro π
    by_cases h : π.1 = π.2
    · simp [h]
    · have : {y : E | π.1 y = π.2 y → π.1 = π.2} = {y : E | π.1 y = π.2 y}ᶜ := by
        ext y; simp [h]
      rw [this]
      exact (isClosed_eq π.1.continuous_of_finiteDimensional
        π.2.continuous_of_finiteDimensional).isOpen_compl
  have hdense : ∀ π : (E →ᵃ[ℝ] F) × (E →ᵃ[ℝ] F),
      Dense {y : E | π.1 y = π.2 y → π.1 = π.2} := by
    intro π
    by_cases h : π.1 = π.2
    · simp [h]
    · have : {y : E | π.1 y = π.2 y → π.1 = π.2} = {y : E | π.1 y = π.2 y}ᶜ := by
        ext y; simp [h]
      rw [this]
      exact interior_eq_empty_iff_dense_compl.1 (interior_affine_eq_of_ne h)
  rw [hset]
  exact ⟨isOpen_biInter_finset fun π _ => hopen π,
    dense_biInter_of_isOpen (fun π _ => hopen π) (Finset.countable_toSet _) fun π _ => hdense π⟩

/-- The points `q` such that `q - p` avoids a given proper subspace form a dense open set. -/
theorem isOpen_and_dense_setOf_sub_notMem (p : E) (D : Submodule ℝ E) :
    IsOpen {q : E | D ≠ ⊤ → q - p ∉ D} ∧ Dense {q : E | D ≠ ⊤ → q - p ∉ D} := by
  by_cases h : D = ⊤
  · simp [h]
  · have hset : {q : E | D ≠ ⊤ → q - p ∉ D} = ((fun q : E => q - p) ⁻¹' (D : Set E))ᶜ := by
      ext q; simp [h]
    have hclosed : IsClosed ((fun q : E => q - p) ⁻¹' (D : Set E)) :=
      D.closed_of_finiteDimensional.preimage (by fun_prop)
    rw [hset]
    refine ⟨hclosed.isOpen_compl, interior_eq_empty_iff_dense_compl.1 ?_⟩
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    have h1 : (fun q : E => q - p) ⁻¹' (D : Set E) = Homeomorph.subRight p ⁻¹' (D : Set E) := rfl
    rw [h1, ← Homeomorph.preimage_interior] at hx
    exact h (D.eq_top_of_nonempty_interior' ⟨_, hx⟩)

end Generic

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near a point `y` at which only one member of `A` takes the value `f y`, an injective
continuous selection `f` among the members of `A` is this member, and its determinant is not
zero: near `y` the map `f` uses affine maps with determinants of one sign. -/
theorem exists_sign_eventually_of_unique {f : E → E} {K : Set E} {y : E} (hK : K ∈ 𝓝 y)
    (hf : ContinuousOn f K) (hinj : InjOn f K) (A : Finset (E →ᵃ[ℝ] E))
    (hsel : ∀ v ∈ K, ∃ a ∈ A, f v = a v)
    (hy : ∀ c ∈ A, ∀ d ∈ A, c y = f y → d y = f y → c = d) :
    ∃ ε : ℤˣ, ∀ᶠ v in 𝓝 y, ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f v = a v := by
  obtain ⟨a, ha, hfa⟩ := hsel y (mem_of_mem_nhds hK)
  have hev : ∀ᶠ v in 𝓝 y, f v = a v := by
    filter_upwards [eventually_exists_mem_filter_eq hK hf A hsel] with v hv
    obtain ⟨b, hb, hby, hfb⟩ := hv
    rw [hfb, hy b hb a ha hby hfa.symm]
  have hdet : LinearMap.det a.linear ≠ 0 :=
    det_linear_ne_zero_of_injOn (inter_mem hev hK) fun x hx x' hx' hxx' =>
      hinj hx.2 hx'.2 (by rw [show f x = a x from hx.1, show f x' = a x' from hx'.1, hxx'])
  rcases lt_or_gt_of_ne hdet with h | h
  · refine ⟨-1, ?_⟩
    filter_upwards [hev] with v hv
    exact ⟨a, ha, by simpa using h, hv⟩
  · refine ⟨1, ?_⟩
    filter_upwards [hev] with v hv
    exact ⟨a, ha, by simpa using h, hv⟩

/-- The local claim on a line in general position.  Let `f` be an injective continuous selection
among the members of `A` near the point `p + t • w` of the line through `p` with direction `w`,
where the members of `A` take pairwise different values at `p`, and `w` avoids the proper
subspaces spanned by the differences `s - p` for `s` in the common part of two coincidence sets
of members of `A`.  Then near the parameter `t` the map `f` uses, at the points of the line where
the members of `A` take pairwise different values, affine maps with determinants of one sign. -/
theorem exists_sign_near_on_line {f : E → E} {K : Set E} (hf : ContinuousOn f K)
    (hinj : InjOn f K) (A : Finset (E →ᵃ[ℝ] E)) (hsel : ∀ v ∈ K, ∃ a ∈ A, f v = a v) {p w : E}
    (hp : ∀ a ∈ A, ∀ b ∈ A, a p = b p → a = b)
    (hgen : ∀ c ∈ A, ∀ d ∈ A, ∀ c' ∈ A, ∀ d' ∈ A,
      Submodule.span ℝ ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})) ≠ ⊤ →
      w ∉ Submodule.span ℝ ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})))
    {t : ℝ} (hK : K ∈ 𝓝 (p + t • w)) :
    ∃ ε : ℤˣ, ∃ δ > 0, ∀ t' : ℝ, |t' - t| < δ →
      (∀ a ∈ A, ∀ b ∈ A, a (p + t' • w) = b (p + t' • w) → a = b) →
      ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f (p + t' • w) = a (p + t' • w) := by
  set z : E := p + t • w with hz
  have hγ : ContinuousAt (fun t' : ℝ => p + t' • w) t := by fun_prop
  by_cases hu : ∀ c ∈ A, ∀ d ∈ A, c z = f z → d z = f z → c = d
  · -- only one member of `A` is used at `z`
    obtain ⟨ε, hε⟩ := exists_sign_eventually_of_unique hK hf hinj A hsel hu
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hγ.eventually hε)
    exact ⟨ε, δ, hδ, fun t' ht' _ => hball (by rwa [Real.dist_eq])⟩
  · -- `z` lies on a wall
    push Not at hu
    obtain ⟨c₀, hc₀, d₀, hd₀, hc₀z, hd₀z, hne₀⟩ := hu
    have ht0 : t ≠ 0 := by
      rintro rfl
      have hzp : z = p := by simp [hz]
      rw [hzp] at hc₀z hd₀z
      exact hne₀ (hp c₀ hc₀ d₀ hd₀ (hc₀z.trans hd₀z.symm))
    have hzp : z - p = t • w := by simp [hz]
    have htop : ∀ c ∈ A, ∀ d ∈ A, ∀ c' ∈ A, ∀ d' ∈ A, c z = d z → c' z = d' z →
        (LinearMap.ker (c.linear - d.linear) ⊓ LinearMap.ker (c'.linear - d'.linear)) ⊔
          Submodule.span ℝ {w} = ⊤ := by
      intro c hc d hd c' hc' d' hd' hcd hcd'
      have hzD : z - p ∈ Submodule.span ℝ
          ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})) :=
        Submodule.subset_span ⟨z, ⟨hcd, hcd'⟩, rfl⟩
      have hwD : w ∈ Submodule.span ℝ
          ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})) := by
        have := Submodule.smul_mem _ t⁻¹ hzD
        rwa [hzp, smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
      have hD : Submodule.span ℝ
          ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})) = ⊤ := by
        by_contra hD
        exact hgen c hc d hd c' hc' d' hd' hD hwD
      rw [eq_top_iff, ← hD]
      refine (span_image_sub_le c d c' d' p hcd hcd').trans (sup_le_sup_left ?_ _)
      rw [Submodule.span_singleton_le_iff_mem, hzp]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
    have hnot : ∀ c ∈ A, ∀ d ∈ A, c z = d z → c ≠ d →
        w ∉ LinearMap.ker (c.linear - d.linear) := by
      intro c hc d hd hcd hne hw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hw
      refine hne (hp c hc d hd ?_)
      have hpz : p - z = (-t) • w := by rw [neg_smul, ← hzp]; abel
      rw [affineMap_apply_eq_linear_sub_add c p z, affineMap_apply_eq_linear_sub_add d p z, hpz,
        map_smul, map_smul, hw, hcd]
    have hw : w ∉ LinearMap.ker (c₀.linear - d₀.linear) :=
      hnot c₀ hc₀ d₀ hd₀ (hc₀z.trans hd₀z.symm) hne₀
    have hsup : LinearMap.ker (c₀.linear - d₀.linear) ⊔ Submodule.span ℝ {w} = ⊤ := by
      have := htop c₀ hc₀ d₀ hd₀ c₀ hc₀ d₀ hd₀ (hc₀z.trans hd₀z.symm) (hc₀z.trans hd₀z.symm)
      rwa [inf_idem] at this
    have hN : ∀ c ∈ A, ∀ d ∈ A, c z = f z → d z = f z → c ≠ d →
        LinearMap.ker (c.linear - d.linear) = LinearMap.ker (c₀.linear - d₀.linear) := by
      intro c hc d hd hcz hdz hne
      have hcd : c z = d z := hcz.trans hdz.symm
      have h1 := htop c hc d hd c₀ hc₀ d₀ hd₀ hcd (hc₀z.trans hd₀z.symm)
      refine le_antisymm (le_of_inf_sup_span_singleton_eq_top (hnot c hc d hd hcd hne) h1) ?_
      rw [inf_comm] at h1
      exact le_of_inf_sup_span_singleton_eq_top hw h1
    obtain ⟨ε, hε⟩ := exists_sign_eventually_of_wall hK hf hinj A hsel hw hsup hN
    rw [eventually_nhdsWithin_iff] at hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hε
    refine ⟨ε, δ, hδ, fun t' ht' hgn => ?_⟩
    have htt : t' ≠ t := by
      rintro rfl
      exact hne₀ (hgn c₀ hc₀ d₀ hd₀ (hc₀z.trans hd₀z.symm))
    have hpt : p + t' • w = z + (t' - t) • w := by rw [hz, sub_smul]; abel
    rw [hpt]
    exact hball (by rwa [Real.dist_eq, sub_zero]) (sub_ne_zero.2 htt)


/-- Along a segment in general position the sign does not change.  Let `f` be an injective
continuous selection among the members of `A` near the segment from `p` to `q`, whose end points
are points at which the members of `A` take pairwise different values, and let `q - p` avoid the
proper subspaces spanned by the differences `s - p` for `s` in the common part of two coincidence
sets of members of `A`.  If `f` uses at `p` a member of `A` whose determinant has the sign `ε`,
then so it does at `q`. -/
theorem sign_eq_on_segment {f : E → E} {K : Set E} (hf : ContinuousOn f K) (hinj : InjOn f K)
    (A : Finset (E →ᵃ[ℝ] E)) (hsel : ∀ v ∈ K, ∃ a ∈ A, f v = a v) {p q : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, K ∈ 𝓝 (p + t • (q - p)))
    (hp : ∀ a ∈ A, ∀ b ∈ A, a p = b p → a = b) (hq : ∀ a ∈ A, ∀ b ∈ A, a q = b q → a = b)
    (hgen : ∀ c ∈ A, ∀ d ∈ A, ∀ c' ∈ A, ∀ d' ∈ A,
      Submodule.span ℝ ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})) ≠ ⊤ →
      q - p ∉ Submodule.span ℝ ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})))
    {ε : ℤˣ} (hε : ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f p = a p) :
    ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f q = a q := by
  set w : E := q - p with hw
  -- parameters near which the sign is `ε` at the points in general position
  set Z : Set ℝ := {t | ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) 1, |t' - t| < δ →
    (∀ a ∈ A, ∀ b ∈ A, a (p + t' • w) = b (p + t' • w) → a = b) →
    ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f (p + t' • w) = a (p + t' • w)}
    with hZ
  -- points in general position are dense on the segment
  have hdense : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ η > 0, ∃ t₂ ∈ Icc (0 : ℝ) 1, |t₂ - t₁| < η ∧
      ∀ a ∈ A, ∀ b ∈ A, a (p + t₂ • w) = b (p + t₂ • w) → a = b := by
    intro t₁ ht₁ η hη
    have hlt : max 0 (t₁ - η) < min 1 (t₁ + η) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith [ht₁.1]⟩, by linarith [ht₁.2], by linarith⟩
    obtain ⟨t₂, ht₂, hgood⟩ := ((Ioo_infinite hlt).sdiff
      (finite_setOf_not_forall_eq_imp_eq_on_line A hp w)).nonempty
    rw [mem_Ioo, max_lt_iff, lt_min_iff] at ht₂
    refine ⟨t₂, ⟨ht₂.1.1.le, ht₂.2.1.le⟩, ?_, ?_⟩
    · rw [abs_lt]
      constructor <;> linarith [ht₂.1.2, ht₂.2.2]
    · simpa using hgood
  have hsub : Icc (0 : ℝ) 1 ⊆ Z := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · -- closedness
      refine closure_subset_iff_isClosed.1 fun t ht => ?_
      have htI : t ∈ Icc (0 : ℝ) 1 :=
        (closure_minimal inter_subset_right isClosed_Icc) ht
      refine ⟨?_, htI⟩
      obtain ⟨ε', δ, hδ, hloc⟩ := exists_sign_near_on_line hf hinj A hsel hp hgen (hseg t htI)
      obtain ⟨t₁, ⟨⟨δ₁, hδ₁, ht₁Z⟩, ht₁I⟩, ht₁⟩ :=
        Metric.mem_closure_iff.1 ht (δ / 2) (by positivity)
      obtain ⟨t₂, ht₂I, ht₂, hgood⟩ := hdense t₁ ht₁I (min δ₁ (δ / 2)) (lt_min hδ₁ (by positivity))
      rw [lt_min_iff] at ht₂
      have h1 := ht₁Z t₂ ht₂I ht₂.1 hgood
      have ht₂t : |t₂ - t| < δ := by
        rw [Real.dist_eq] at ht₁
        have := abs_sub_le t₂ t₁ t
        rw [abs_sub_comm t₁ t] at this
        linarith [ht₂.2]
      have h2 := hloc t₂ ht₂t hgood
      obtain rfl : ε = ε' := sign_eq_of_forall_eq_imp_eq A hgood h1 h2
      exact ⟨δ, hδ, fun t' _ ht' hg => hloc t' ht' hg⟩
    · -- the starting point
      obtain ⟨ε', δ, hδ, hloc⟩ := exists_sign_near_on_line hf hinj A hsel hp hgen
        (hseg 0 (left_mem_Icc.2 zero_le_one))
      have hp0 : p + (0 : ℝ) • w = p := by simp
      have h2 := hloc 0 (by simpa using hδ) (by rw [hp0]; exact hp)
      rw [hp0] at h2
      obtain rfl : ε = ε' := sign_eq_of_forall_eq_imp_eq A hp hε h2
      exact ⟨δ, hδ, fun t' _ ht' hg => hloc t' (by simpa using ht') hg⟩
    · -- openness
      rintro t ⟨⟨δ, hδ, htZ⟩, -⟩
      refine mem_nhdsWithin_of_mem_nhds ?_
      filter_upwards [Metric.ball_mem_nhds t (half_pos hδ)] with t₁ ht₁
      rw [Metric.mem_ball, Real.dist_eq] at ht₁
      refine ⟨δ / 2, half_pos hδ, fun t' ht'I ht' hg => htZ t' ht'I ?_ hg⟩
      have := abs_sub_le t' t₁ t
      linarith
  obtain ⟨δ, hδ, h1⟩ := hsub (right_mem_Icc.2 zero_le_one)
  have hq1 : p + (1 : ℝ) • w = q := by simp [hw]
  have := h1 1 (right_mem_Icc.2 zero_le_one) (by simpa using hδ) (by rw [hq1]; exact hq)
  rwa [hq1] at this


/-- **Piecewise-linear embeddings have an orientation character.**  An injective continuous map
on a convex set with nonempty interior which is a selection among finitely many affine self-maps
of the space is a selection among those of them whose determinants have one fixed sign. -/
theorem exists_sign_of_injOn_of_selection {K : Set E} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {f : E → E} (hf : ContinuousOn f K) (hinj : InjOn f K)
    (A : Finset (E →ᵃ[ℝ] E)) (hsel : ∀ y ∈ K, ∃ a ∈ A, f y = a y) :
    ∃ ε : ℤˣ, ∀ y ∈ K, ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f y = a y := by
  classical
  have hUo : IsOpen (interior K) := isOpen_interior
  have hUK : interior K ⊆ K := interior_subset
  have hUc : Convex ℝ (interior K) := hK.interior
  have hKU : ∀ y ∈ interior K, K ∈ 𝓝 y := fun y hy => mem_interior_iff_mem_nhds.1 hy
  obtain ⟨hGo, hGd⟩ := isOpen_and_dense_setOf_forall_eq_imp_eq A
  set G : Set E := {y | ∀ a ∈ A, ∀ b ∈ A, a y = b y → a = b} with hG
  -- the sign at the points in general position
  have hgood : ∀ y ∈ interior K ∩ G, ∃ ε : ℤˣ, ∀ᶠ v in 𝓝 y,
      ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f v = a v := fun y hy =>
    exists_sign_eventually_of_unique (hKU y hy.1) hf hinj A hsel
      fun c hc d hd hcy hdy => hy.2 c hc d hd (hcy.trans hdy.symm)
  -- two points in general position have the same sign
  have hmain : ∀ p ∈ interior K ∩ G, ∀ q ∈ interior K ∩ G, ∀ ε ε' : ℤˣ,
      (∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ f p = a p) →
      (∃ a ∈ A, 0 < ((ε' : ℤ) : ℝ) * LinearMap.det a.linear ∧ f q = a q) → ε = ε' := by
    intro p hp q hq ε ε' hεp hεq
    obtain ⟨ε'', hev⟩ := hgood q hq
    obtain rfl : ε' = ε'' := sign_eq_of_forall_eq_imp_eq A hq.2 hεq hev.self_of_nhds
    obtain ⟨W, hWsub, hWo, hqW⟩ := mem_nhds_iff.1 hev
    -- a point of `W` in general position as seen from `p`
    set D : (E →ᵃ[ℝ] E) × (E →ᵃ[ℝ] E) × (E →ᵃ[ℝ] E) × (E →ᵃ[ℝ] E) → Submodule ℝ E :=
      fun π => Submodule.span ℝ
        ((fun s => s - p) '' ({s | π.1 s = π.2.1 s} ∩ {s | π.2.2.1 s = π.2.2.2 s})) with hD
    have hOo : IsOpen (⋂ π ∈ (A ×ˢ A ×ˢ A ×ˢ A : Finset _), {x : E | D π ≠ ⊤ → x - p ∉ D π}) :=
      isOpen_biInter_finset fun π _ => (isOpen_and_dense_setOf_sub_notMem p (D π)).1
    have hOd : Dense (⋂ π ∈ (A ×ˢ A ×ˢ A ×ˢ A : Finset _), {x : E | D π ≠ ⊤ → x - p ∉ D π}) :=
      dense_biInter_of_isOpen (fun π _ => (isOpen_and_dense_setOf_sub_notMem p (D π)).1)
        (Finset.countable_toSet _) fun π _ => (isOpen_and_dense_setOf_sub_notMem p (D π)).2
    obtain ⟨x, ⟨hxW, hxU⟩, hxG, hxO⟩ := (hGd.inter_of_isOpen_left hOd hGo).inter_open_nonempty
      (W ∩ interior K) (hWo.inter hUo) ⟨q, hqW, hq.1⟩
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, K ∈ 𝓝 (p + t • (x - p)) := fun t ht =>
      hKU _ (hUc.add_smul_sub_mem hp.1 hxU ht)
    have hgen : ∀ c ∈ A, ∀ d ∈ A, ∀ c' ∈ A, ∀ d' ∈ A,
        Submodule.span ℝ ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})) ≠ ⊤ →
        x - p ∉ Submodule.span ℝ ((fun s => s - p) '' ({s | c s = d s} ∩ {s | c' s = d' s})) := by
      intro c hc d hd c' hc' d' hd'
      exact mem_iInter₂.1 hxO (c, d, c', d') (by simp [hc, hd, hc', hd'])
    exact sign_eq_of_forall_eq_imp_eq A hxG
      (sign_eq_on_segment hf hinj A hsel hseg hp.2 hxG hgen hεp) (hWsub hxW)
  -- the sign of one point in general position is the sign everywhere
  obtain ⟨p₀, hp₀U, hp₀G⟩ := hGd.inter_open_nonempty (interior K) hUo hKi
  obtain ⟨ε, hε⟩ := hgood p₀ ⟨hp₀U, hp₀G⟩
  refine ⟨ε, fun y hy => ?_⟩
  by_contra hnot
  have hcw : ContinuousWithinAt f K y := hf y hy
  have h1 : ∀ a ∈ A, ∀ᶠ v in 𝓝[K] y,
      0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear → f v ≠ a v := by
    intro a ha
    by_cases hdet : 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear
    · have hne : f y - a y ≠ 0 := sub_ne_zero.2 fun h => hnot ⟨a, ha, hdet, h⟩
      have hc : ContinuousWithinAt (fun v => f v - a v) K y :=
        hcw.sub a.continuous_of_finiteDimensional.continuousWithinAt
      filter_upwards [hc.eventually_ne hne] with v hv _
      exact sub_ne_zero.1 hv
    · exact Eventually.of_forall fun v h => (hdet h).elim
  have h2 := (eventually_all_finset A).2 h1
  rw [eventually_nhdsWithin_iff] at h2
  have hcl : y ∈ closure (interior K ∩ G) := by
    have h3 : interior K ⊆ closure (interior K ∩ G) := hGd.open_subset_closure_inter hUo
    have h4 : K ⊆ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hKi]
      exact subset_closure
    exact closure_minimal h3 isClosed_closure (h4 hy)
  obtain ⟨v, hvUG, hv⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually h2).exists
  obtain ⟨ε', hε'⟩ := hgood v hvUG
  have hvs := hε'.self_of_nhds
  obtain rfl := hmain p₀ ⟨hp₀U, hp₀G⟩ v hvUG ε ε' hε.self_of_nhds hvs
  obtain ⟨a, ha, hdet, hfa⟩ := hvs
  exact hv (hUK hvUG.1) a ha hdet hfa


end Sign

section ModelSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The orientation character of a piecewise-linear embedding of a model space with corners: a
map of the model space that is continuous and injective near `x` and, read in the model
coordinate, a selection among the finitely many affine maps in `A`, is near `x` a selection
among those members of `A` whose determinants have one fixed sign. -/
theorem exists_sign_of_injOn_of_selection_model (I : ModelWithCorners ℝ E H) {f : H → H} {x : H}
    {u : Set H} (hu : u ∈ 𝓝 x) (hf : ContinuousOn f u) (hinj : InjOn f u)
    (A : Finset (E →ᵃ[ℝ] E)) (hsel : ∀ y ∈ u, ∃ a ∈ A, I (f y) = a (I y)) :
    ∃ ε : ℤˣ, ∃ v ∈ 𝓝 x, ∀ y ∈ v,
      ∃ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear ∧ I (f y) = a (I y) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (I.image_mem_nhdsWithin hu)
  set K : Set E := Metric.ball (I x) r ∩ range I with hK
  have hKc : Convex ℝ K := (convex_ball _ _).inter I.convex_range
  have hKi : (interior K).Nonempty := by
    have hx : I x ∈ closure (interior (range I)) :=
      I.range_subset_closure_interior (mem_range_self x)
    obtain ⟨v, hvb, hv⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    exact ⟨v, interior_maximal (inter_subset_inter_right _ interior_subset)
      (Metric.isOpen_ball.inter isOpen_interior) ⟨hvb, hv⟩⟩
  -- every point of `K` is the coordinate of a point of `u`
  have hKu : ∀ y ∈ K, I.symm y ∈ u ∧ I (I.symm y) = y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hball hy
    rw [I.left_inv]
    exact ⟨hz, rfl⟩
  have hcont : ContinuousOn (fun y => I (f (I.symm y))) K :=
    I.continuous.comp_continuousOn
      (hf.comp I.continuous_symm.continuousOn fun y hy => (hKu y hy).1)
  have hinjK : InjOn (fun y => I (f (I.symm y))) K := by
    intro y hy y' hy' h
    have h1 := hinj (hKu y hy).1 (hKu y' hy').1 (I.injective h)
    rw [← (hKu y hy).2, ← (hKu y' hy').2, h1]
  have hselK : ∀ y ∈ K, ∃ a ∈ A, (fun y => I (f (I.symm y))) y = a y := by
    intro y hy
    obtain ⟨a, ha, hfa⟩ := hsel _ (hKu y hy).1
    rw [(hKu y hy).2] at hfa
    exact ⟨a, ha, hfa⟩
  obtain ⟨ε, hε⟩ := exists_sign_of_injOn_of_selection hKc hKi hcont hinjK A hselK
  refine ⟨ε, I ⁻¹' Metric.ball (I x) r, I.continuous.continuousAt (Metric.ball_mem_nhds _ hr),
    fun y hy => ?_⟩
  obtain ⟨a, ha, hdet, hfa⟩ := hε (I y) ⟨hy, mem_range_self y⟩
  refine ⟨a, ha, hdet, ?_⟩
  simpa [I.left_inv] using hfa

end ModelSign

section Signed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A map on the model space cannot be, near one point, a selection among affine maps of
determinants of sign `ε` and also one among affine maps of determinants of another sign. -/
theorem sign_unique_of_selection (I : ModelWithCorners ℝ E H) {f : H → E} {x : H} {ε ε' : ℤˣ}
    (h : ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧ ∀ y ∈ u, ∃ a ∈ A, f y = a (I y))
    (h' : ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε' : ℤ) : ℝ) * LinearMap.det a.linear) ∧ ∀ y ∈ u, ∃ a ∈ A, f y = a (I y)) :
    ε = ε' := by
  obtain ⟨u, hu, A, hA, hsel⟩ := h
  obtain ⟨u', hu', A', hA', hsel'⟩ := h'
  obtain ⟨a, ha, ha'⟩ := exists_mem_of_selection_of_selection I hu hu' A A' hsel hsel'
  exact units_eq_of_mul_pos (hA a ha) (hA' a ha')

omit [FiniteDimensional ℝ E] in
/-- Being a selection among affine maps of determinants of one sign depends only on the germ. -/
theorem signedSelection_congr (I : ModelWithCorners ℝ E H) {f g : H → E} {x : H} {ε : ℤˣ}
    (h : ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧ ∀ y ∈ u, ∃ a ∈ A, f y = a (I y))
    (hg : g =ᶠ[𝓝 x] f) :
    ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ y ∈ u, ∃ a ∈ A, g y = a (I y) := by
  obtain ⟨u, hu, A, hA, hsel⟩ := h
  refine ⟨u ∩ {y | g y = f y}, inter_mem hu hg, A, hA, fun y hy => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hsel y hy.1
  exact ⟨a, ha, hy.2.trans hfa⟩

omit [FiniteDimensional ℝ E] in
/-- A selection among affine maps of determinants of one sign near `x` is one near every point
close to `x`. -/
theorem signedSelection_eventually (I : ModelWithCorners ℝ E H) {f : H → E} {x : H} {ε : ℤˣ}
    (h : ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧ ∀ y ∈ u, ∃ a ∈ A, f y = a (I y)) :
    ∀ᶠ z in 𝓝 x, ∃ u ∈ 𝓝 z, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ y ∈ u, ∃ a ∈ A, f y = a (I y) := by
  obtain ⟨u, hu, A, hA, hsel⟩ := h
  filter_upwards [eventually_mem_nhds_iff.2 hu] with z hz
  exact ⟨u, hz, A, hA, hsel⟩

omit [FiniteDimensional ℝ E] in
/-- Signs multiply under composition: if `I ∘ φ` is near `x` a selection among affine maps of
determinants of sign `ε₁`, and `g` is near `φ x` one among affine maps of determinants of sign
`ε₂`, then `g ∘ φ` is near `x` one among affine maps of determinants of sign `ε₁ * ε₂`. -/
theorem signedSelection_comp (I : ModelWithCorners ℝ E H) {φ : H → H} {g : H → E} {x : H}
    {ε₁ ε₂ : ℤˣ}
    (hg : ∃ u ∈ 𝓝 (φ x), ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε₂ : ℤ) : ℝ) * LinearMap.det a.linear) ∧ ∀ y ∈ u, ∃ a ∈ A, g y = a (I y))
    (hφ : ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε₁ : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ y ∈ u, ∃ a ∈ A, (I ∘ φ) y = a (I y))
    (hc : ContinuousAt φ x) :
    ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < (((ε₁ * ε₂ : ℤˣ) : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ y ∈ u, ∃ a ∈ A, (g ∘ φ) y = a (I y) := by
  classical
  obtain ⟨u, hu, A, hA, hselA⟩ := hφ
  obtain ⟨v, hv, B, hB, hselB⟩ := hg
  refine ⟨u ∩ φ ⁻¹' v, inter_mem hu (hc hv), Finset.image₂ (fun b a => b.comp a) B A, ?_,
    fun y hy => ?_⟩
  · intro c hc
    obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc
    have h1 := hA a ha
    have h2 := hB b hb
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    push_cast
    nlinarith [mul_pos h1 h2]
  · obtain ⟨a, ha, hfa⟩ := hselA y hy.1
    obtain ⟨b, hb, hgb⟩ := hselB (φ y) hy.2
    refine ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, ?_⟩
    simp only [Function.comp_apply] at hfa
    simp [hgb, hfa]

/-- A local piecewise-linear homeomorphism of the model space has an orientation character at
every point of its source: near the point it is a selection among finitely many affine maps
whose determinants all have one sign. -/
theorem exists_signedSelection_of_mem_plGroupoid {I : ModelWithCorners ℝ E H}
    {e : OpenPartialHomeomorph H H} (he : e ∈ plGroupoid I) {x : H} (hx : x ∈ e.source) :
    ∃ ε : ℤˣ, ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ y ∈ u, ∃ a ∈ A, (I ∘ e) y = a (I y) := by
  classical
  obtain ⟨u, hu, A, hsel⟩ := he.1 x hx
  obtain ⟨ε, v, hv, hε⟩ := exists_sign_of_injOn_of_selection_model I
    (inter_mem hu (e.open_source.mem_nhds hx)) (e.continuousOn.mono inter_subset_right)
    (e.injOn.mono inter_subset_right) A (fun y hy => hsel y hy.1)
  refine ⟨ε, v, hv, A.filter fun a => 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear,
    fun a ha => (Finset.mem_filter.1 ha).2, fun y hy => ?_⟩
  obtain ⟨a, ha, hdet, hfa⟩ := hε y hy
  exact ⟨a, Finset.mem_filter.2 ⟨ha, hdet⟩, hfa⟩

section Transition

variable {M : Type*} [TopologicalSpace M]

open Classical in
/-- The orientation character at `x` of the coordinate change from the chart `c` to the chart
`e`: the sign `ε` such that the coordinate change is, near `c x`, a selection among finitely many
affine maps whose determinants have the sign `ε`; it is `1` if there is no such sign. -/
noncomputable def transitionSign (I : ModelWithCorners ℝ E H) (c e : OpenPartialHomeomorph M H)
    (x : M) : ℤˣ :=
  if h : ∃ ε : ℤˣ, ∃ u ∈ 𝓝 (c x), ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ y ∈ u, ∃ a ∈ A, (I ∘ (c.symm ≫ₕ e)) y = a (I y)
  then h.choose else 1

/-- A sign of the coordinate change is its orientation character. -/
theorem transitionSign_eq_of (I : ModelWithCorners ℝ E H) {c e : OpenPartialHomeomorph M H}
    {x : M} {ε : ℤˣ}
    (h : ∃ u ∈ 𝓝 (c x), ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ y ∈ u, ∃ a ∈ A, (I ∘ (c.symm ≫ₕ e)) y = a (I y)) :
    transitionSign I c e x = ε := by
  unfold transitionSign
  split_ifs with hex
  · exact sign_unique_of_selection I hex.choose_spec h
  · exact absurd ⟨ε, h⟩ hex

/-- The coordinate change from a chart to itself has the orientation character `1`. -/
theorem transitionSign_self (I : ModelWithCorners ℝ E H) {c : OpenPartialHomeomorph M H} {x : M}
    (hx : x ∈ c.source) : transitionSign I c c x = 1 := by
  refine transitionSign_eq_of I ⟨c.target, c.open_target.mem_nhds (c.map_source hx),
    {AffineMap.id ℝ E}, fun a ha => ?_, fun y hy => ⟨AffineMap.id ℝ E, by simp, ?_⟩⟩
  · rw [Finset.mem_singleton.1 ha]
    simp
  · simp [c.right_inv hy]

variable [ChartedSpace H M]

/-- Between two charts of the maximal piecewise-linear atlas the coordinate change is, near every
point of the overlap, a selection among finitely many affine maps whose determinants have the
sign given by its orientation character. -/
theorem transitionSign_spec {I : ModelWithCorners ℝ E H} {c e : OpenPartialHomeomorph M H}
    (hc : c ∈ (plGroupoid I).maximalAtlas M) (he : e ∈ (plGroupoid I).maximalAtlas M) {x : M}
    (hx : x ∈ c.source ∩ e.source) :
    ∃ u ∈ 𝓝 (c x), ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((transitionSign I c e x : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ y ∈ u, ∃ a ∈ A, (I ∘ (c.symm ≫ₕ e)) y = a (I y) := by
  have hmem : c x ∈ (c.symm ≫ₕ e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c.map_source hx.1, by simpa [c.left_inv hx.1] using hx.2⟩
  have hex := exists_signedSelection_of_mem_plGroupoid
    ((plGroupoid I).compatible_of_mem_maximalAtlas hc he) hmem
  rw [transitionSign, dif_pos hex]
  exact hex.choose_spec

/-- The orientation characters of coordinate changes multiply. -/
theorem transitionSign_mul {I : ModelWithCorners ℝ E H} {c e e' : OpenPartialHomeomorph M H}
    (hc : c ∈ (plGroupoid I).maximalAtlas M) (he : e ∈ (plGroupoid I).maximalAtlas M)
    (he' : e' ∈ (plGroupoid I).maximalAtlas M) {x : M} (hxc : x ∈ c.source) (hxe : x ∈ e.source)
    (hxe' : x ∈ e'.source) :
    transitionSign I c e x * transitionSign I e e' x = transitionSign I c e' x := by
  have h1 := transitionSign_spec hc he ⟨hxc, hxe⟩
  have h2 := transitionSign_spec he he' ⟨hxe, hxe'⟩
  have hmem : c x ∈ (c.symm ≫ₕ e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨c.map_source hxc, by simpa [c.left_inv hxc] using hxe⟩
  have hpt : (c.symm ≫ₕ e) (c x) = e x := by simp [c.left_inv hxc]
  rw [← hpt] at h2
  have h3 := signedSelection_comp I h2 h1 ((c.symm ≫ₕ e).continuousAt hmem)
  refine (transitionSign_eq_of I (signedSelection_congr I h3 ?_)).symm
  filter_upwards [(c.symm ≫ₕ e).open_source.mem_nhds hmem] with q hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  have hq2 : c.symm q ∈ e.source := hq.2
  simp [e.left_inv hq2]

/-- The coordinate change back has the same orientation character. -/
theorem transitionSign_symm {I : ModelWithCorners ℝ E H} {c e : OpenPartialHomeomorph M H}
    (hc : c ∈ (plGroupoid I).maximalAtlas M) (he : e ∈ (plGroupoid I).maximalAtlas M) {x : M}
    (hxc : x ∈ c.source) (hxe : x ∈ e.source) :
    transitionSign I e c x = transitionSign I c e x := by
  have h := transitionSign_mul hc he hc hxc hxe hxc
  rw [transitionSign_self I hxc] at h
  rw [← mul_one (transitionSign I e c x), ← Int.units_mul_self (transitionSign I c e x),
    ← mul_assoc, mul_comm (transitionSign I e c x), h, one_mul]

/-- The orientation character of a coordinate change is locally constant. -/
theorem eventually_transitionSign_eq {I : ModelWithCorners ℝ E H}
    {c e : OpenPartialHomeomorph M H} (hc : c ∈ (plGroupoid I).maximalAtlas M)
    (he : e ∈ (plGroupoid I).maximalAtlas M) {x : M} (hx : x ∈ c.source ∩ e.source) :
    ∀ᶠ y in 𝓝 x, transitionSign I c e y = transitionSign I c e x := by
  have h := signedSelection_eventually I (transitionSign_spec hc he hx)
  filter_upwards [(c.continuousAt hx.1).eventually h] with y hy
  exact transitionSign_eq_of I hy

/-- On a piecewise-linear manifold the charts of the maximal atlas can always be given signs, at
every point, such that every coordinate change has the product of the two signs as its
orientation character: the characters of the coordinate changes from a fixed chart around each
point.  Nothing is said about the dependence of the signs on the point. -/
theorem exists_sign_maximalAtlas (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [HasGroupoid M (plGroupoid I)] :
    ∃ σ : OpenPartialHomeomorph M H → M → ℤˣ,
      ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ e' ∈ (plGroupoid I).maximalAtlas M,
        ∀ x ∈ e.source ∩ e'.source, ∃ u ∈ 𝓝 (e x), ∃ A : Finset (E →ᵃ[ℝ] E),
          (∀ a ∈ A, 0 < (((σ e x * σ e' x : ℤˣ) : ℤ) : ℝ) * LinearMap.det a.linear) ∧
            ∀ y ∈ u, ∃ a ∈ A, (I ∘ (e.symm ≫ₕ e')) y = a (I y) := by
  refine ⟨fun e x => transitionSign I (chartAt H x) e x, fun e he e' he' x hx => ?_⟩
  have hc : chartAt H x ∈ (plGroupoid I).maximalAtlas M :=
    (plGroupoid I).chart_mem_maximalAtlas x
  have hxc : x ∈ (chartAt H x).source := mem_chart_source H x
  have key : transitionSign I (chartAt H x) e x * transitionSign I (chartAt H x) e' x =
      transitionSign I e e' x := by
    rw [← transitionSign_symm hc he hxc hx.1, transitionSign_mul he hc he' hx.1 hxc hx.2]
  rw [key]
  exact transitionSign_spec he he' hx

/-- Signs on the charts of an atlas extend to the maximal atlas.  Let the charts of the atlas of a
piecewise-linear manifold carry signs that are locally constant on the chart domains and such
that each coordinate change of the atlas has the product of the two signs as its orientation
character.  Then the charts of the maximal piecewise-linear atlas carry such signs as well. -/
theorem exists_sign_maximalAtlas_of_atlas (I : ModelWithCorners ℝ E H)
    [HasGroupoid M (plGroupoid I)] (σ : OpenPartialHomeomorph M H → M → ℤˣ)
    (h1 : ∀ e ∈ atlas H M, ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, σ e y = σ e x)
    (h2 : ∀ e ∈ atlas H M, ∀ e' ∈ atlas H M, ∀ x ∈ e.source ∩ e'.source,
      ∃ u ∈ 𝓝 (e x), ∃ A : Finset (E →ᵃ[ℝ] E),
        (∀ a ∈ A, 0 < (((σ e x * σ e' x : ℤˣ) : ℤ) : ℝ) * LinearMap.det a.linear) ∧
          ∀ y ∈ u, ∃ a ∈ A, (I ∘ (e.symm ≫ₕ e')) y = a (I y)) :
    ∃ σ' : OpenPartialHomeomorph M H → M → ℤˣ,
      (∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, σ' e y = σ' e x) ∧
      ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ e' ∈ (plGroupoid I).maximalAtlas M,
        ∀ x ∈ e.source ∩ e'.source, ∃ u ∈ 𝓝 (e x), ∃ A : Finset (E →ᵃ[ℝ] E),
          (∀ a ∈ A, 0 < (((σ' e x * σ' e' x : ℤˣ) : ℤ) : ℝ) * LinearMap.det a.linear) ∧
            ∀ y ∈ u, ∃ a ∈ A, (I ∘ (e.symm ≫ₕ e')) y = a (I y) := by
  have hmax : ∀ x : M, chartAt H x ∈ (plGroupoid I).maximalAtlas M := fun x =>
    (plGroupoid I).chart_mem_maximalAtlas x
  refine ⟨fun e x => σ (chartAt H x) x * transitionSign I (chartAt H x) e x,
    fun e he x hx => ?_, fun e he e' he' x hx => ?_⟩
  · -- local constancy
    have hxc : x ∈ (chartAt H x).source := mem_chart_source H x
    filter_upwards [(chartAt H x).open_source.mem_nhds hxc, e.open_source.mem_nhds hx,
      h1 _ (chart_mem_atlas H x) x hxc, eventually_transitionSign_eq (hmax x) he ⟨hxc, hx⟩]
      with y hyc hye hσ hτ
    have hyc' : y ∈ (chartAt H y).source := mem_chart_source H y
    have hcc' : transitionSign I (chartAt H x) (chartAt H y) y =
        σ (chartAt H x) y * σ (chartAt H y) y :=
      transitionSign_eq_of I (h2 _ (chart_mem_atlas H x) _ (chart_mem_atlas H y) y ⟨hyc, hyc'⟩)
    have hmul := transitionSign_mul (hmax x) (hmax y) he hyc hyc' hye
    rw [← hτ, ← hσ, ← hmul, hcc', ← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul]
  · -- the product of the signs is the orientation character
    have hxc : x ∈ (chartAt H x).source := mem_chart_source H x
    have key : σ (chartAt H x) x * transitionSign I (chartAt H x) e x *
        (σ (chartAt H x) x * transitionSign I (chartAt H x) e' x) = transitionSign I e e' x := by
      rw [← transitionSign_mul he (hmax x) he' hx.1 hxc hx.2,
        transitionSign_symm (hmax x) he hxc hx.1, mul_mul_mul_comm, Int.units_mul_self, one_mul]
    rw [key]
    exact transitionSign_spec he he' hx

end Transition

end Signed

section Prod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']

/-- A product of two maps that are selections among finitely many affine maps near `x` and near
`y` is one near `(x, y)`, in the coordinates of the product model. -/
theorem isAffineSelectionAt_prodMap (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {f : H → H} {g : H' → H'} {x : H} {y : H'}
    (hf : IsAffineSelectionAt I (I ∘ f) x) (hg : IsAffineSelectionAt J (J ∘ g) y) :
    IsAffineSelectionAt (I.prod J) ((I.prod J) ∘ Prod.map f g) ((x, y) : ModelProd H H') := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hf
  obtain ⟨v, hv, B, hB⟩ := hg
  refine ⟨u ×ˢ v, prod_mem_nhds hu hv, Finset.image₂ (fun a b => a.prodMap b) A B, ?_⟩
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  obtain ⟨a, ha, hfa⟩ := hA p hp
  obtain ⟨b, hb, hgb⟩ := hB q hq
  refine ⟨a.prodMap b, Finset.mem_image₂_of_mem ha hb, ?_⟩
  simp only [Function.comp_apply] at hfa hgb
  simp [hfa, hgb]

/-- The product of two piecewise-linear local homeomorphisms is piecewise linear for the product
model. -/
theorem prod_mem_plGroupoid {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {a : OpenPartialHomeomorph H H} {b : OpenPartialHomeomorph H' H'}
    (ha : a ∈ plGroupoid I) (hb : b ∈ plGroupoid J) :
    a.prod b ∈ plGroupoid (I.prod J) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ hx
    exact isAffineSelectionAt_prodMap I J (ha.1 x hx.1) (hb.1 y hx.2)
  · rintro ⟨x, y⟩ hx
    exact isAffineSelectionAt_prodMap I J (ha.2 x hx.1) (hb.2 y hx.2)

/-- The product of two piecewise-linear manifolds is a piecewise-linear manifold for the product
model. -/
theorem hasGroupoid_prod (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type*) [TopologicalSpace M] [ChartedSpace H M] [HasGroupoid M (plGroupoid I)]
    [TopologicalSpace N] [ChartedSpace H' N] [HasGroupoid N (plGroupoid J)] :
    HasGroupoid (M × N) (plGroupoid (I.prod J)) where
  compatible := by
    rintro c c' ⟨e, he, f, hf, rfl⟩ ⟨e', he', f', hf', rfl⟩
    rw [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans]
    exact prod_mem_plGroupoid ((plGroupoid I).compatible he he')
      ((plGroupoid J).compatible hf hf')

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- Orientation characters multiply under products: if `I ∘ f` is near `x` a selection among
affine maps of determinants of sign `ε₁` and `J ∘ g` is near `y` one among affine maps of
determinants of sign `ε₂`, then the product map is near `(x, y)` one among affine maps of
determinants of sign `ε₁ * ε₂`, in the coordinates of the product model. -/
theorem signedSelection_prodMap (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {f : H → H} {g : H' → H'} {x : H} {y : H'} {ε₁ ε₂ : ℤˣ}
    (hf : ∃ u ∈ 𝓝 x, ∃ A : Finset (E →ᵃ[ℝ] E),
      (∀ a ∈ A, 0 < ((ε₁ : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ z ∈ u, ∃ a ∈ A, (I ∘ f) z = a (I z))
    (hg : ∃ u ∈ 𝓝 y, ∃ A : Finset (E' →ᵃ[ℝ] E'),
      (∀ a ∈ A, 0 < ((ε₂ : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ z ∈ u, ∃ a ∈ A, (J ∘ g) z = a (J z)) :
    ∃ u ∈ 𝓝 ((x, y) : ModelProd H H'), ∃ A : Finset ((E × E') →ᵃ[ℝ] (E × E')),
      (∀ a ∈ A, 0 < (((ε₁ * ε₂ : ℤˣ) : ℤ) : ℝ) * LinearMap.det a.linear) ∧
        ∀ z ∈ u, ∃ a ∈ A, ((I.prod J) ∘ Prod.map f g) z = a ((I.prod J) z) := by
  classical
  obtain ⟨u, hu, A, hA, hsA⟩ := hf
  obtain ⟨v, hv, B, hB, hsB⟩ := hg
  refine ⟨u ×ˢ v, prod_mem_nhds hu hv, Finset.image₂ (fun a b => a.prodMap b) A B, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 hc
    have hlin : (a.prodMap b).linear = a.linear.prodMap b.linear := rfl
    rw [hlin, LinearMap.det_prodMap]
    have h : (((ε₁ * ε₂ : ℤˣ) : ℤ) : ℝ) * (LinearMap.det a.linear * LinearMap.det b.linear) =
        (((ε₁ : ℤ) : ℝ) * LinearMap.det a.linear) *
          (((ε₂ : ℤ) : ℝ) * LinearMap.det b.linear) := by
      push_cast
      ring
    rw [h]
    exact mul_pos (hA a ha) (hB b hb)
  · rintro ⟨p, q⟩ ⟨hp, hq⟩
    obtain ⟨a, ha, hfa⟩ := hsA p hp
    obtain ⟨b, hb, hgb⟩ := hsB q hq
    refine ⟨a.prodMap b, Finset.mem_image₂_of_mem ha hb, ?_⟩
    simp only [Function.comp_apply] at hfa hgb
    simp [hfa, hgb]

end Prod

end PL
