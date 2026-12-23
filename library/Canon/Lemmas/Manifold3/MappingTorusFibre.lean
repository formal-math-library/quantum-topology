/-
Mapping tori as 3-manifolds: spheres bound balls, and the fibre is an incompressible two-sided
surface.
-/
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Manifold3.TwoSided

/-!
# Mapping tori: irreducibility and the fibre

Let `q : X × ℝ → M` present `M` as the mapping torus of a homeomorphism `φ` of `X`
(`MappingTorusB.IsPresentation φ q`): `q` is the quotient map by the shifts
`(x, t) ↦ (φ ^ n x, t + n)`.  This file proves two kinds of facts about `M` as a 3-manifold.

## Spheres bound balls

* `Manifold3.disjoint_range_image_of_homeomorph`: an embedded closed ball whose boundary sphere
  is moved off itself by a homeomorphism is moved off itself, unless the two open balls are
  nested or cover the space.
* `Manifold3.exists_ball_of_bicollar_of_isPresentation`: if every bicollared 2-sphere of `X × ℝ`
  bounds a ball, then so does every bicollared 2-sphere of the mapping torus.
* `Manifold3.exists_ball_of_bicollar_torus_prod_real`: every bicollared 2-sphere of
  `(S¹ × S¹) × ℝ` bounds a ball; so the mapping torus of any homeomorphism of the torus is
  irreducible.

## The fibre

The fibre is the subset `range fun x => q (x, 0)` of `M`, a copy of `X`
(`Manifold3.MappingTorusFibre.homeomorph`).  It is compact and connected when `X` is, it has a
bicollar (`isOpenEmbedding_collar`, `isBicollared`, `isTwoSidedRel_empty`, `isTwoSided`), it is
a proper submanifold when `X` is a manifold (`isProperSubmanifold`), it satisfies the loop
condition of incompressibility (`isLoopContractible`), and it bounds no ball unless `X` is
simply connected (`not_boundsBall`).
-/

open Topology Metric Set

namespace Manifold3

section Homeomorph

variable {Z : Type*} [TopologicalSpace Z]
  {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → Z}

/-- Let `f` embed the closed unit ball in a connected Hausdorff space, with open image of the open
ball, and let `τ` be a homeomorphism of the space which moves the boundary sphere off itself.  If
the image of the open ball and its translate by `τ` do not cover the space and neither contains
the other, then `τ` moves the whole ball off itself. -/
theorem disjoint_range_image_of_homeomorph [PreconnectedSpace Z] [T2Space Z] (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})) (τ : Z ≃ₜ Z)
    (hS : Disjoint (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1})
      (τ '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1})))
    (huniv : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} ∪
      τ '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ≠ univ)
    (h1 : ¬ τ '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ⊆
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})
    (h2 : ¬ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} ⊆
      τ '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})) :
    Disjoint (range f) (τ '' range f) := by
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set D := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} with hD
  set S := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} with hS'
  have hrange : range f = D ∪ S := range_eq_image_union_image f
  have hcl : closure D ⊆ D ∪ S := by
    rw [← hrange]
    exact closure_minimal (image_subset_range _ _) (isCompact_range hfc).isClosed
  have hSD : S ⊆ closure D := (image_subset_range _ _).trans (range_subset_closure_image hfc)
  have hne : D.Nonempty := ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩
  have hDc : IsPreconnected D := isPreconnected_image_lt hfc
  have hSc : IsPreconnected S := isPreconnected_image_eq hfc
  have hτD : IsOpen (τ '' D) := τ.isOpenMap _ hfo
  have hτDc : IsPreconnected (τ '' D) := hDc.image τ τ.continuous.continuousOn
  have hτSc : IsPreconnected (τ '' S) := hSc.image τ τ.continuous.continuousOn
  have hcl' : closure (τ '' D) ⊆ τ '' D ∪ τ '' S := by
    rw [← τ.image_closure, ← image_union]
    exact image_mono hcl
  have hdisj : Disjoint D (τ '' D) := by
    rcases subset_or_subset_or_disjoint_of_closure_subset hfo hτD hDc hτDc hSc hτSc hcl hcl' hS
      hne huniv with h | h | h
    · exact absurd h h2
    · exact absurd h h1
    · exact h
  rw [Set.disjoint_left]
  rintro x hx ⟨y, hy, rfl⟩
  rw [hrange] at hx hy
  rcases hy with hyD | hyS
  · rcases hx with hxD | hxS
    · exact Set.disjoint_left.1 hdisj hxD ⟨y, hyD, rfl⟩
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (hSD hxS) _ hτD ⟨y, hyD, rfl⟩
      exact Set.disjoint_left.1 hdisj hz2 hz1
  · rcases hx with hxD | hxS
    · have hτy : τ y ∈ closure (τ '' D) := by
        rw [← τ.image_closure]
        exact ⟨y, hSD hyS, rfl⟩
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hτy _ hfo hxD
      exact Set.disjoint_left.1 hdisj hz1 hz2
    · exact Set.disjoint_left.1 hS hxS ⟨y, hyS, rfl⟩

end Homeomorph


section Descent

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- A nonempty subset of `X × ℝ` with bounded second coordinates is not mapped into itself by a
shift of nonzero index. -/
theorem not_forall_shift_mem_of_abs_snd_le {D : Set (X × ℝ)} (hne : D.Nonempty) {C : ℝ}
    (hC : ∀ a ∈ D, |a.2| ≤ C) {n : ℤ} (hn : n ≠ 0) :
    ¬ ∀ a ∈ D, MappingTorusB.shift φ n a ∈ D := by
  intro h
  obtain ⟨a, ha⟩ := hne
  have hk : ∀ k : ℕ, MappingTorusB.shift φ ((k : ℤ) * n) a ∈ D := by
    intro k
    induction k with
    | zero => simpa [MappingTorusB.shift_zero_apply] using ha
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℤ) * n = n + (k : ℤ) * n := by push_cast; ring
      rw [e, MappingTorusB.shift_add_apply]
      exact h _ ih
  have hn' : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  obtain ⟨k, hk'⟩ := exists_nat_gt ((C + |a.2|) / |(n : ℝ)|)
  have h1 : |(MappingTorusB.shift φ ((k : ℤ) * n) a).2| ≤ C := hC _ (hk k)
  rw [MappingTorusB.shift_apply_snd] at h1
  have h2 : |(((k : ℤ) * n : ℤ) : ℝ)| = (k : ℝ) * |(n : ℝ)| := by
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have h3 : |(((k : ℤ) * n : ℤ) : ℝ)| ≤ |a.2 + (((k : ℤ) * n : ℤ) : ℝ)| + |a.2| := by
    have := abs_sub (a.2 + (((k : ℤ) * n : ℤ) : ℝ)) a.2
    simpa using this
  rw [div_lt_iff₀ hn'] at hk'
  rw [h2] at h3
  linarith

/-- Spheres bound balls in mapping tori.  Let `q : X × ℝ → M` present the Hausdorff space `M` as
the mapping torus of a homeomorphism of a connected Hausdorff space `X`.  If every bicollared
2-sphere of `X × ℝ` bounds a ball, then so does every bicollared 2-sphere of `M`: the sphere
lifts to `X × ℝ`, where it bounds a ball, and no shift of nonzero index moves this ball onto a
ball meeting it, since a shift moves the second coordinate. -/
theorem exists_ball_of_bicollar_of_isPresentation [PreconnectedSpace X] [T2Space X] [T2Space M]
    (h : MappingTorusB.IsPresentation φ q)
    (hE : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X × ℝ, IsOpenEmbedding c →
      ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X × ℝ, IsEmbedding f ∧
        IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
          f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0))
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) := by
  have hsc := simplyConnectedSpace_sphere_prod_real
  have hlpc := locallyPathConnectedSpace_sphere_prod_real
  have cov : IsCoveringMap q := h.isCoveringMap
  -- lift the bicollar
  let a₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  obtain ⟨e₀, he₀⟩ := h.surjective (c a₀)
  obtain ⟨c', ⟨-, hc'⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨c, hc.continuous⟩ a₀ e₀ he₀
  have hc'q : ∀ a, q (c' a) = c a := fun a => congrFun hc' a
  have hc'emb : IsOpenEmbedding c' := by
    refine cov.isLocalHomeomorph.isOpenEmbedding_of_comp ?_ c'.continuous
    have : q ∘ c' = c := hc'
    rw [this]
    exact hc
  -- the lifted sphere bounds a ball `f`
  obtain ⟨f, hf, hfo, hfS⟩ := hE c' hc'emb
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  -- the second coordinate is bounded on the ball
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ a ∈ range f, |a.2| ≤ C := by
    have hcomp : IsCompact (Prod.snd '' range f) := (isCompact_range hfc).image continuous_snd
    obtain ⟨C, hC⟩ := hcomp.isBounded.exists_norm_le
    exact ⟨C, fun a ha => by simpa using hC a.2 ⟨a, ha, rfl⟩⟩
  have hne : (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}).Nonempty :=
    ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩
  have hCD : ∀ a ∈ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}, |a.2| ≤ C :=
    fun a ha => hC a (image_subset_range _ _ ha)
  -- shifts of nonzero index move the ball off itself
  have hshift : ∀ n : ℤ, n ≠ 0 →
      Disjoint (range f) (MappingTorusB.shift φ n '' range f) := by
    intro n hn
    refine disjoint_range_image_of_homeomorph hf hfo (MappingTorusB.shift φ n) ?_ ?_ ?_ ?_
    · rw [Set.disjoint_left, hfS]
      rintro _ ⟨b, rfl⟩ ⟨_, ⟨a, rfl⟩, hab⟩
      have hab' : MappingTorusB.shift φ n (c' (a, 0)) = c' (b, 0) := hab
      have h2 : c (b, 0) = c (a, 0) := by
        rw [← hc'q, ← hc'q, ← hab', h.apply_shift]
      have h3 : b = a := (Prod.ext_iff.1 (hc.injective h2)).1
      rw [h3] at hab'
      exact hn (MappingTorusB.eq_zero_of_shift_apply_eq φ hab')
    · intro huniv
      obtain ⟨a, ha⟩ := hne
      have hmem : (a.1, C + |(n : ℝ)| + 1) ∈ (univ : Set (X × ℝ)) := mem_univ _
      rw [← huniv] at hmem
      rcases hmem with hb | ⟨b, hb, hbe⟩
      · have := hCD _ hb
        have h4 : |C + |(n : ℝ)| + 1| ≤ C := this
        have h5 := le_abs_self (C + |(n : ℝ)| + 1)
        have h6 := abs_nonneg (n : ℝ)
        linarith
      · have h4 := hCD _ hb
        have h5 : b.2 + (n : ℝ) = C + |(n : ℝ)| + 1 := congrArg Prod.snd hbe
        have h6 := le_abs_self (b.2)
        have h7 := le_abs_self (n : ℝ)
        linarith
    · intro hsub
      exact not_forall_shift_mem_of_abs_snd_le (φ := φ) hne hCD hn fun a ha => hsub ⟨a, ha, rfl⟩
    · intro hsub
      refine not_forall_shift_mem_of_abs_snd_le (φ := φ) hne hCD (neg_ne_zero.2 hn) fun a ha => ?_
      obtain ⟨b, hb, hba⟩ := hsub ha
      rw [← hba, MappingTorusB.shift_neg_apply_shift]
      exact hb
  have hinj : Function.Injective (q ∘ f) := by
    intro x y hxy
    have hxy' : q (f x) = q (f y) := hxy
    obtain ⟨n, hn⟩ := h.apply_eq_iff.1 hxy'
    by_cases h0 : n = 0
    · rw [h0, MappingTorusB.shift_zero_apply] at hn
      exact hf.injective hn.symm
    · exact absurd ⟨f x, mem_range_self x, hn.symm⟩
        (fun hmem => Set.disjoint_left.1 (hshift n h0) (mem_range_self y) hmem)
  refine ⟨q ∘ f, ?_, ?_, ?_⟩
  · exact (Continuous.isClosedEmbedding (h.continuous.comp hfc) hinj).isEmbedding
  · rw [image_comp]
    exact cov.isLocalHomeomorph.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    congr 1
    funext x
    exact hc'q (x, 0)

end Descent

section TorusLine

/-- The identity of a topological additive group is the quotient map by the trivial group of
translations. -/
theorem isAddQuotientCoveringMap_id_bot (E : Type*) [AddGroup E] [TopologicalSpace E]
    [ContinuousAdd E] : IsAddQuotientCoveringMap (id : E → E) (⊥ : AddSubgroup E) where
  toIsQuotientMap := IsQuotientMap.id
  toContinuousConstVAdd := inferInstance
  apply_eq_iff_mem_orbit := by
    intro a b
    constructor
    · intro hab
      exact ⟨0, by simpa using hab.symm⟩
    · rintro ⟨⟨g, hg⟩, hgab⟩
      have hg0 : g = 0 := hg
      have : g + b = a := hgab
      simpa [hg0] using this.symm
  disjoint := fun e => ⟨univ, Filter.univ_mem, fun g _ => Subsingleton.elim _ _⟩

/-- The covering of `(S¹ × S¹) × ℝ` by `(ℝ × ℝ) × ℝ`, as a quotient by the group of translations
by the vectors whose first two coordinates lie in `2πℤ` and whose last coordinate is zero. -/
theorem isAddQuotientCoveringMap_torus_prod_real :
    IsAddQuotientCoveringMap
      (Prod.map (Prod.map Circle.exp Circle.exp) id : (ℝ × ℝ) × ℝ → (Circle × Circle) × ℝ)
      (((AddSubgroup.zmultiples (2 * Real.pi)).prod (AddSubgroup.zmultiples (2 * Real.pi))).prod
        (⊥ : AddSubgroup ℝ)) :=
  (IsAddQuotientCoveringMap.prodMap Circle.isAddQuotientCoveringMap_exp
    Circle.isAddQuotientCoveringMap_exp).prodMap (isAddQuotientCoveringMap_id_bot ℝ)

/-- Every bicollared 2-sphere of `(S¹ × S¹) × ℝ` bounds a ball: its lift to the universal cover
`ℝ³` bounds a ball by Alexander's theorem, and the covering projection embeds that ball. -/
theorem exists_ball_of_bicollar_torus_prod_real
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → (Circle × Circle) × ℝ}
    (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → (Circle × Circle) × ℝ,
      IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact exists_ball_of_bicollar_of_isAddQuotientCoveringMap
    isAddQuotientCoveringMap_torus_prod_real
    (forall_bicollar_exists_ball_of_homeomorph euclideanHomeomorphProd
      fun _ hc' => Schoenflies.exists_ball_of_bicollar hrank hc') hc

end TorusLine

/-- A continuous real function on a preconnected set all of whose values are integers is
constant. -/
theorem eq_of_forall_mem_range_intCast {A : Type*} [TopologicalSpace A] {s : Set A}
    (hs : IsPreconnected s) {g : A → ℝ} (hg : ContinuousOn g s)
    (hint : ∀ a ∈ s, ∃ n : ℤ, g a = n) {a b : A} (ha : a ∈ s) (hb : b ∈ s) : g a = g b := by
  have key : ∀ a b : A, a ∈ s → b ∈ s → g a ≤ g b → g a = g b := by
    intro a b ha hb hab
    by_contra hne
    have hlt : g a < g b := lt_of_le_of_ne hab hne
    obtain ⟨n, hn⟩ := hint a ha
    obtain ⟨m, hm⟩ := hint b hb
    have hnm : n < m := by
      have : (n : ℝ) < m := by rw [← hn, ← hm]; exact hlt
      exact_mod_cast this
    have hmid : (n : ℝ) + 1 / 2 ∈ Icc (g a) (g b) := by
      have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      rw [hn, hm]
      constructor <;> linarith
    obtain ⟨c, hc, hgc⟩ := (hs.image g hg).Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hmid
    obtain ⟨l, hl⟩ := hint c hc
    rw [hl] at hgc
    have h2 : (2 : ℝ) * l = 2 * n + 1 := by linarith
    have h3 : (2 : ℤ) * l = 2 * n + 1 := by exact_mod_cast h2
    omega
  rcases le_total (g a) (g b) with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

namespace MappingTorusFibre

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- The fibre of a mapping torus over the base point of the circle has a bicollar: the map
`(x, s) ↦ q (x, arctan s / π)` is an open embedding of `X × ℝ` whose zero level is the fibre. -/
theorem isOpenEmbedding_collar (h : MappingTorusB.IsPresentation φ q) :
    IsOpenEmbedding fun a : X × ℝ => q (a.1, Real.arctan a.2 / Real.pi) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hψ : IsOpenEmbedding fun s : ℝ => Real.arctan s / Real.pi :=
    (Homeomorph.mulRight₀ Real.pi⁻¹ (inv_ne_zero hpi.ne')).isOpenEmbedding.comp
      TorusSlice.isOpenEmbedding_arctan
  have hmem : ∀ s : ℝ, Real.arctan s / Real.pi ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
    intro s
    have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    constructor
    · rw [le_div_iff₀ hpi]
      linarith
    · rw [div_lt_iff₀ hpi]
      linarith
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact h.continuous.comp (continuous_fst.prodMk (hψ.continuous.comp continuous_snd))
  · intro a b hab
    have h3 := h.injOn_Ico (-(1 / 2)) (hmem a.2) (hmem b.2) hab
    exact Prod.ext (Prod.ext_iff.1 h3).1 (hψ.injective (Prod.ext_iff.1 h3).2)
  · exact h.isOpenMap.comp (IsOpenMap.id.prodMap hψ.isOpenMap)

/-- The fibre of a mapping torus over the base point of the circle is two-sided relative to the
empty set. -/
theorem isTwoSidedRel_empty (h : MappingTorusB.IsPresentation φ q) :
    IsTwoSidedRel (∅ : Set M) (range fun x : X => q (x, 0)) := by
  have h1 := isTwoSidedRel_of_isOpenEmbedding_real_of_disjoint (B := (∅ : Set M))
    (isOpenEmbedding_collar h) (by simp)
  simpa using h1

/-- In a mapping torus without boundary points, the fibre over the base point of the circle is a
two-sided subset. -/
theorem isTwoSided (h : MappingTorusB.IsPresentation φ q) (hM : TopManifold.boundary 3 M = ∅) :
    IsTwoSided (range fun x : X => q (x, 0)) :=
  (isTwoSidedRel_empty h).isTwoSided hM

/-- The fibre of a mapping torus over the base point of the circle is a bicollared subset. -/
theorem isBicollared (h : MappingTorusB.IsPresentation φ q) :
    Topology.IsBicollared (Subtype.val : ↥(range fun x : X => q (x, 0)) → M) := by
  have h1 := Slice.isBicollared_subtypeVal_range_collar (isOpenEmbedding_collar h).isEmbedding
  have key : ∀ T : Set M, (range fun x : X => q (x, Real.arctan 0 / Real.pi)) = T →
      Topology.IsBicollared (Subtype.val : ↥T → M) := by
    rintro _ rfl
    exact h1
  exact key _ (by simp)

/-- The fibre of a mapping torus is homeomorphic to the space `X` whose homeomorphism was
suspended. -/
noncomputable def homeomorph (h : MappingTorusB.IsPresentation φ q) :
    X ≃ₜ ↥(range fun x : X => q (x, 0)) :=
  (h.isEmbedding_slice 0).toHomeomorph

/-- The fibre of the mapping torus of a compact space is compact. -/
theorem isCompact [CompactSpace X] (h : MappingTorusB.IsPresentation φ q) :
    IsCompact (range fun x : X => q (x, 0)) :=
  isCompact_range (h.continuous.comp (Continuous.prodMk_left 0))

/-- The fibre of the mapping torus of a connected space is connected. -/
theorem isConnected [ConnectedSpace X] (h : MappingTorusB.IsPresentation φ q) :
    IsConnected (range fun x : X => q (x, 0)) :=
  isConnected_range (h.continuous.comp (Continuous.prodMk_left 0))

/-- The fibre of the mapping torus of a space that is not simply connected bounds no ball, since
the boundary of a ball is a sphere. -/
theorem not_boundsBall (h : MappingTorusB.IsPresentation φ q)
    (hX : ¬ SimplyConnectedSpace X) : ¬ BoundsBall (range fun x : X => q (x, 0)) := by
  intro hb
  obtain ⟨e⟩ := Slice.nonempty_homeomorph_sphere_of_boundsBall hb
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact hX ((homeomorph h).trans e).toHomotopyEquiv.simplyConnectedSpace

/-- The fibre of the mapping torus of a `k`-manifold is a proper `k`-dimensional submanifold of
the mapping torus, provided that it is closed (as it is when `X` is compact and the mapping torus
is Hausdorff). -/
theorem isProperSubmanifold {k : ℕ} (h : MappingTorusB.IsPresentation φ q)
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin k)), x ∈ ψ.source)
    (hclosed : IsClosed (range fun x : X => q (x, 0))) :
    TopManifold.IsProperSubmanifold (k + 1) k (range fun x : X => q (x, 0)) := by
  refine ⟨Nat.le_add_right k 1, hclosed, ?_⟩
  rintro _ ⟨x, rfl⟩
  left
  have hc := isOpenEmbedding_collar h
  have hx : q (x, 0) = (fun a : X × ℝ => q (a.1, Real.arctan a.2 / Real.pi)) (x, 0) := by simp
  change TopManifold.HasFlatChartAt (k + 1) k (range fun x : X => q (x, 0)) (q (x, 0))
  rw [hx]
  apply TopManifold.HasFlatChartAt.of_isOpenEmbedding hc
  have hpre : (fun a : X × ℝ => q (a.1, Real.arctan a.2 / Real.pi)) ⁻¹'
      (range fun x : X => q (x, 0)) = univ ×ˢ {(0 : ℝ)} := by
    ext ⟨z, t⟩
    simp only [mem_preimage, mem_range, mem_prod, mem_univ, mem_singleton_iff, true_and]
    constructor
    · rintro ⟨w, hw⟩
      have hw' : (fun a : X × ℝ => q (a.1, Real.arctan a.2 / Real.pi)) (w, 0) =
          (fun a : X × ℝ => q (a.1, Real.arctan a.2 / Real.pi)) (z, t) := by simpa using hw
      exact (Prod.ext_iff.1 (hc.injective hw')).2.symm
    · rintro rfl
      exact ⟨z, by simp⟩
  rw [hpre]
  obtain ⟨ψ, hψ⟩ := hX x
  exact TopManifold.hasFlatChartAt_prod_singleton ψ
    TopManifold.realEuclidean.toOpenPartialHomeomorph hψ (by simp) TopManifold.realEuclidean_zero



/-- The fibre of a mapping torus over the base point of the circle satisfies the loop condition
of incompressibility: a compressing disc lifts to `X × ℝ`, with boundary in one level
`X × {n}`, and the projection of the lifted disc to that level has the same boundary and lies
over the fibre. -/
theorem isLoopContractible (h : MappingTorusB.IsPresentation φ q) :
    IsLoopContractible (range fun x : X => q (x, 0)) := by
  intro d hd hS
  have hsc : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  have hlpc : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have cov : IsCoveringMap q := h.isCoveringMap
  let a₀ : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  obtain ⟨e₀, he₀⟩ := h.surjective (d a₀)
  obtain ⟨d', ⟨-, hd'⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨d, hd.continuous⟩ a₀ e₀ he₀
  have hd'q : ∀ z, q (d' z) = d z := fun z => congrFun hd' z
  -- on the boundary circle the second coordinate of the lift is an integer
  have hint : ∀ z ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, ∃ n : ℤ, (d' z).2 = n := by
    intro z hz
    have hzS : d z ∈ range fun x : X => q (x, 0) := by
      have : z ∈ d ⁻¹' (range fun x : X => q (x, 0)) := by rw [hS]; exact hz
      exact this
    obtain ⟨x, hx⟩ := hzS
    have hx' : q (x, 0) = q (d' z) := by rw [hd'q]; exact hx
    obtain ⟨n, hn⟩ := h.apply_eq_iff.1 hx'
    refine ⟨n, ?_⟩
    rw [hn, MappingTorusB.shift_apply_snd, zero_add]
  have hconn : IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [← Circle.range_toClosedBall]
    exact isPreconnected_range Circle.toClosedBall.continuous
  let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hz₁ : z₁ ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by simp [z₁]
  obtain ⟨n₀, hn₀⟩ := hint z₁ hz₁
  have hconst : ∀ z ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, (d' z).2 = n₀ := by
    intro z hz
    rw [← hn₀]
    exact eq_of_forall_mem_range_intCast hconn
      (continuous_snd.comp d'.continuous).continuousOn hint hz hz₁
  refine ⟨fun z => q ((d' z).1, (n₀ : ℝ)), ?_, ?_, ?_⟩
  · exact h.continuous.comp ((continuous_fst.comp d'.continuous).prodMk continuous_const)
  · rintro _ ⟨z, rfl⟩
    refine ⟨(φ ^ (-n₀)) (d' z).1, ?_⟩
    have h1 := h.apply_shift (-n₀) ((d' z).1, (n₀ : ℝ))
    rw [MappingTorusB.shift_apply] at h1
    simpa using h1
  · intro z hz
    have h1 : ((d' z).1, (n₀ : ℝ)) = d' z := Prod.ext rfl (hconst z hz).symm
    change q ((d' z).1, (n₀ : ℝ)) = d z
    rw [h1, hd'q]

/-- The fibre of a torus bundle over the circle satisfies the loop condition: the boundary circle
of a compressing disc is null-homotopic in the fibre, a torus, so it bounds a disc there. -/
theorem isLoopIncompressible {φ : Circle × Circle ≃ₜ Circle × Circle}
    {q : (Circle × Circle) × ℝ → M} (h : MappingTorusB.IsPresentation φ q) :
    IsLoopIncompressible (range fun x : Circle × Circle => q (x, 0)) :=
  (isLoopContractible h).isLoopIncompressible_of_torus ⟨(homeomorph h).symm⟩

end MappingTorusFibre

end Manifold3
