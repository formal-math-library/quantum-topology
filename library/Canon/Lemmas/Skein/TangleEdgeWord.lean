/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EdgeWordBasic
import Canon.Lemmas.Skein.Cut.SplittingHom
import Canon.Lemmas.Skein.Cut.SeamGlueStates

/-!
# The words of a glued tangle over the boundary edges

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of the surface `S₀` to each other
(`Surface.IsEdgeGluing`), and let a tangle of `S₀` be the preimage of a tangle of `S`.  The ends
of the tangle of `S₀` over `a` and over `b` are glued in pairs, in the order of their heights, and
its other ends are the ends of the tangle of `S`.  So the lifts of the tangle of `S` with given
states (`Skein.IsSplittingHom.lifts`) can be read off the words of states over the edges: they
are the states of the tangle of `S₀` with the same word over `a` and over `b`, and with the words
of the tangle of `S` over the other edges.

## Main definitions and statements

* `Skein.StatedTangle.edgeWord`: the word of a stated tangle over a boundary edge, with
  `Skein.StatedTangle.edgeWord_eq`, `Skein.StatedTangle.IsotopicB.edgeWord_eq`.
* `Surface.IsEdgeGluing.exists_edgeEndList_eq_map`: the ends over the two glued edges.
* `Surface.IsEdgeGluing.edgeEndList_preimage_eq_map`: the ends over the other edges.
* `Surface.IsEdgeGluing.ofParam_mem_lifts_iff`: the lifts in terms of the states of the ends.
* `Skein.StatedTangle.HasWords`, `Surface.IsEdgeGluing.HasGluedWords`: the conditions on the words
  of a tangle of the glued surface and of a tangle of the cut surface.
* `Surface.IsEdgeGluing.biUnion_lifts`: the lifts of all states of a tangle with given words.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

section Word

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {C : Set S}

/-- The *word over the boundary edge `C`* of a stated tangle of a surface: the states of its
ends over `C`, read upwards.  It does not depend on the parametrisation chosen here
(`Skein.StatedTangle.edgeWord_eq`). -/
noncomputable def StatedTangle.edgeWord (T : StatedSurfaceTangle I S) (C : Set S) : List ℤˣ :=
  Skein.edgeWord C T.2.choose_spec.choose_spec.choose_spec.choose
    T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The stated tangle `T` of a surface *has the words `w`*: over every component `C` of the
boundary its states, read upwards, form the word `w C`. -/
def StatedTangle.HasWords (w : Set S → List ℤˣ) (T : StatedSurfaceTangle I S) : Prop :=
  ∀ x ∈ I.boundary S, T.edgeWord (connectedComponentIn (I.boundary S) x) =
    w (connectedComponentIn (I.boundary S) x)

variable [T2Space S]

/-- **The word over a boundary edge in terms of any parametrisation.** -/
theorem StatedTangle.edgeWord_eq
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (T : StatedSurfaceTangle I S) {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I (I.boundary S) c a)
    {σ : Fin m → Bool → ℤˣ} (he : T.1.2 = bandEnds a σ) :
    T.edgeWord C = Skein.edgeWord C a σ := by
  obtain ⟨h₀, -, he₀⟩ := T.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact edgeWord_eq_of_bandEnds_eq hC h h₀ (he.symm.trans he₀)

/-- Two stated tangles with the same ends and the same states have the same words. -/
theorem StatedTangle.edgeWord_congr
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {T T' : StatedSurfaceTangle I S} (h : T.1.2 = T'.1.2) : T.edgeWord C = T'.edgeWord C := by
  obtain ⟨n, m, c, a, σ, hp, -, he⟩ := T'.2
  rw [T.edgeWord_eq hC hp (h.trans he), T'.edgeWord_eq hC hp he]

/-- **The word over a boundary edge is invariant under isotopy.** -/
theorem StatedTangle.IsotopicB.edgeWord_eq
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {T T' : StatedSurfaceTangle I S} (h : T.IsotopicB T') : T.edgeWord C = T'.edgeWord C := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, hT, hT'⟩ := h
  rw [T.edgeWord_eq hC (hpar 0 ⟨le_rfl, zero_le_one⟩) (congrArg Prod.snd hT),
    T'.edgeWord_eq hC (hpar 1 ⟨zero_le_one, le_rfl⟩) (congrArg Prod.snd hT'),
    Skein.edgeWord, Skein.edgeWord, edgeEndList_eq_of_deformation hC hsm hpar]

end Word

/-! ### Lists of ends that correspond in height -/

section Heights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S' : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S'] [ChartedSpace H S'] {C : Set S} {C' : Set S'} {n m n' m' : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S' × ℝ} {a' : Fin m' → ℝ × ℝ → S' × ℝ}

/-- **Ends over two edges which correspond in height.**  Let `g` send the ends of a tangle over
the boundary edge `C` onto the ends of a tangle over the boundary edge `C'`, of the same surface
or of another one, each end to an end with the same heights.  Then `g` carries the list of the
ends over `C` to the list of the ends over `C'`. -/
theorem edgeEndList_eq_map_of_heights
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (hC' : ∀ x ∈ C', x ∈ I.boundary S' ∧ connectedComponentIn (I.boundary S') x = C')
    (h : IsTangleParam I (I.boundary S) c a) (h' : IsTangleParam I (I.boundary S') c' a')
    {g : Fin m × Bool → Fin m' × Bool}
    (hg : ∀ e, IsEdgeEnd C a e → Prod.snd '' endSegment a' (g e) = Prod.snd '' endSegment a e)
    (hmem : ∀ e', IsEdgeEnd C' a' e' ↔ ∃ e, IsEdgeEnd C a e ∧ g e = e') :
    edgeEndList C' a' = (edgeEndList C a).map g := by
  refine (eq_edgeEndList hC' h' (fun e' => ?_) ?_).symm
  · rw [List.mem_map, hmem]
    simp only [mem_edgeEndList]
  · rw [List.pairwise_map]
    refine (pairwise_edgeEndList hC h).imp_of_mem fun {e₁ e₂} h1 h2 hlt => ?_
    have h1' := mem_edgeEndList.1 h1
    have h2' := mem_edgeEndList.1 h2
    have key : ∀ e, IsEdgeEnd C a e → ∃ p ∈ endSegment a e, p.2 = endHeight a' (g e) :=
      fun e he => by
        have h3 : endHeight a' (g e) ∈ Prod.snd '' endSegment a' (g e) :=
          ⟨_, endMid_mem a' (g e), rfl⟩
        rw [hg e he] at h3
        exact h3
    obtain ⟨p₁, hp₁, e₁'⟩ := key e₁ h1'
    obtain ⟨p₂, hp₂, e₂'⟩ := key e₂ h2'
    rw [← e₁', ← e₂', h.snd_lt_snd_iff_of_connectedComponentIn_eq
      (fun he => by rw [he] at hlt; exact lt_irrefl _ hlt) (h1'.connectedComponentIn_eq hC h2')
      hp₁ hp₂]
    exact hlt

end Heights

end Skein

/-! ### The ends over the two glued edges and over the other edges -/

namespace Surface.IsEdgeGluing

open Skein

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- The first glued edge is a component of the boundary. -/
theorem connectedComponentIn_left (h : IsEdgeGluing o₀ o a b pr) :
    ∀ x ∈ a, x ∈ (𝓡∂ 2).boundary S₀ ∧ connectedComponentIn ((𝓡∂ 2).boundary S₀) x = a := by
  obtain ⟨⟨x₀, hx₀, rfl⟩, -⟩ := h
  exact fun x hx => ⟨connectedComponentIn_subset _ _ hx, (connectedComponentIn_eq hx).symm⟩

/-- The preimage of a boundary component of the glued surface is a boundary component of the
cut surface. -/
theorem connectedComponentIn_preimage (h : IsEdgeGluing o₀ o a b pr) {C : Set S}
    (hC : ∀ x ∈ C, x ∈ (𝓡∂ 2).boundary S ∧ connectedComponentIn ((𝓡∂ 2).boundary S) x = C) :
    ∀ x ∈ pr ⁻¹' C, x ∈ (𝓡∂ 2).boundary S₀ ∧
      connectedComponentIn ((𝓡∂ 2).boundary S₀) x = pr ⁻¹' C := by
  intro x hx
  have hj := h.isCutMap
  have hxb : x ∈ (𝓡∂ 2).boundary S₀ := hj.mem_boundary x (hC _ hx).1
  refine ⟨hxb, Subset.antisymm ?_ ?_⟩
  · rcases hj.image_connectedComponentIn_boundary hxb with hw | hb
    · exact absurd (hC _ hx).1 (Set.disjoint_left.1 hj.disjoint_wall_boundary
        (hw (mem_image_of_mem pr (mem_connectedComponentIn hxb))))
    · rw [(hC _ hx).2] at hb
      exact image_subset_iff.1 hb
  · obtain ⟨g, hg, hgj, hjg, hgb⟩ := hj.exists_section
    have hCW : C ⊆ (pr '' a)ᶜ := fun y hy hw =>
      Set.disjoint_left.1 hj.disjoint_wall_boundary hw (hC y hy).1
    have hpre : pr ⁻¹' C = g '' C := by
      ext z
      constructor
      · exact fun hz => ⟨pr z, hz, hgj z (hCW hz)⟩
      · rintro ⟨y, hy, rfl⟩
        change pr (g y) ∈ C
        rwa [hjg y (hCW hy)]
    have hCp : IsPreconnected C := by
      rw [← (hC _ hx).2]
      exact isPreconnected_connectedComponentIn
    rw [hpre]
    refine (hCp.image g (hg.continuousOn.mono hCW)).subset_connectedComponentIn (hpre ▸ hx) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hgb y (hCW hy)).2 (hC y hy).1

section Ends

variable {n m : ℕ} {c₁ : Fin n → ℝ × ℝ → S₀ × ℝ} {a₁ : Fin m → ℝ × ℝ → S₀ × ℝ}

/-- **The ends over the two glued edges correspond.**  Let a tangle of the cut surface be the
preimage of a set of points of the thickened glued surface.  There is a map `g` which sends each
end over `a` to the end over `b` with the same image, and which carries the list of the ends
over `a` to the list of the ends over `b`. -/
theorem exists_edgeEndList_eq_map (h : IsEdgeGluing o₀ o a b pr)
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₁ a₁) {B : Set (S × ℝ)}
    (hset : bandSystemSet c₁ a₁ = Prod.map pr (id : ℝ → ℝ) ⁻¹' B) :
    ∃ g : Fin m × Bool → Fin m × Bool,
      (∀ e, IsEdgeEnd a a₁ e → IsEdgeEnd b a₁ (g e) ∧
        Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ (g e) =
          Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ e) ∧
      edgeEndList b a₁ = (edgeEndList a a₁).map g := by
  have := h.t2Space_source
  have hdis := Set.disjoint_left.1 h.disjoint
  -- the partner of an end over a glued edge lies over the other one
  have key : ∀ {a b : Set S₀}, IsEdgeGluing o₀ o a b pr → ∀ e, IsEdgeEnd a a₁ e →
      ∃ e', IsEdgeEnd b a₁ e' ∧ Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ e' =
        Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ e := by
    intro a b h e he
    obtain ⟨e', hne, hpr, himg, -⟩ := h.isWallCut.exists_partner_endSegment h₁ hset e
      (mem_image_of_mem pr he)
    refine ⟨e', ?_, himg⟩
    rcases h.eq_or_mem_of_eq hpr with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact absurd h1 hne
    · exact absurd h1 (Set.disjoint_left.1 h.disjoint he)
    · exact h1
  choose! g hgb hg using key h
  refine ⟨g, fun e he => ⟨hgb e he, hg e he⟩, edgeEndList_eq_map_of_heights
    h.connectedComponentIn_left h.symm.connectedComponentIn_left h₁ h₁
    (fun e he => ?_) fun e' => ⟨fun he' => ?_, ?_⟩⟩
  · have h1 := congrArg (image Prod.snd) (hg e he)
    rwa [← image_comp, ← image_comp] at h1
  · obtain ⟨e, he, himg⟩ := key h.symm e' he'
    refine ⟨e, he, ?_⟩
    have h1 : Prod.map pr (id : ℝ → ℝ) (a₁ e'.1 (endParam e'.2, 0)) ∈
        Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ (g e) := by
      rw [hg e he, himg]
      exact mem_image_of_mem _ (endMid_mem a₁ e')
    obtain ⟨q, hq, hqe⟩ := h1
    have hqb : q.1 ∈ b := by
      rw [h₁.fst_eq_of_mem_endSegment hq]
      exact hgb e he
    have h2 : q = a₁ e'.1 (endParam e'.2, 0) :=
      Prod.ext (h.symm.injOn_left hqb he' (congrArg (fun r : S × ℝ => r.1) hqe))
        (congrArg (fun r : S × ℝ => r.2) hqe)
    exact h₁.eq_of_mem_endSegment hq (h2 ▸ endMid_mem a₁ e')
  · rintro ⟨e, he, rfl⟩
    exact hgb e he

variable {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- **The ends over the other edges correspond.**  Let the bands of a tangle of the glued surface
be the image of the bands of a tangle of the cut surface, every end being the image of the end
`f e'`.  Then the ends over the points which go to the boundary of the glued surface are the
ends `f e'`, and for a boundary component `C` of the glued surface `f` carries the list of the
ends over `C` to the list of the ends over the preimage of `C`. -/
theorem edgeEndList_preimage_eq_map (h : IsEdgeGluing o₀ o a b pr)
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₁ a₁)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a')
    (hset : bandSystemSet c' a' = Prod.map pr (id : ℝ → ℝ) '' bandSystemSet c₁ a₁)
    {f : Fin m' × Bool → Fin m × Bool}
    (hf : ∀ e', endSegment a' e' = Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ (f e')) :
    (∀ e, pr (a₁ e.1 (endParam e.2, 0)).1 ∈ (𝓡∂ 2).boundary S ↔ ∃ e', f e' = e) ∧
      ∀ C : Set S, (∀ x ∈ C, x ∈ (𝓡∂ 2).boundary S ∧
          connectedComponentIn ((𝓡∂ 2).boundary S) x = C) →
        edgeEndList (pr ⁻¹' C) a₁ = (edgeEndList C a').map f := by
  have hj := h.isCutMap
  -- the point under an end and the point under its image
  have hbase : ∀ e', pr (a₁ (f e').1 (endParam (f e').2, 0)).1 =
      (a' e'.1 (endParam e'.2, 0)).1 := by
    intro e'
    have h1 : Prod.map pr (id : ℝ → ℝ) (a₁ (f e').1 (endParam (f e').2, 0)) ∈
        endSegment a' e' := by
      rw [hf]
      exact mem_image_of_mem _ (endMid_mem a₁ (f e'))
    exact h'.fst_eq_of_mem_endSegment h1
  have hrange : ∀ e, pr (a₁ e.1 (endParam e.2, 0)).1 ∈ (𝓡∂ 2).boundary S → ∃ e', f e' = e := by
    intro e hb
    have hqb : Prod.map pr (id : ℝ → ℝ) (a₁ e.1 (endParam e.2, 0)) ∈
        bandSystemSet c' a' ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      ⟨hset ▸ mem_image_of_mem _ (h₁.endSegment_subset e (endMid_mem a₁ e)).1,
        (TangleStack.mem_boundary_prod_real_iff
          (p := Prod.map pr (id : ℝ → ℝ) (a₁ e.1 (endParam e.2, 0)))).2 hb⟩
    obtain ⟨e', he'⟩ := h'.exists_mem_endSegment hqb.1 hqb.2
    rw [hf e'] at he'
    obtain ⟨p, hp, hpe⟩ := he'
    have hW : pr (a₁ e.1 (endParam e.2, 0)).1 ∉ pr '' a := fun hw =>
      Set.disjoint_left.1 hj.disjoint_wall_boundary hw hb
    have hpe₁ : pr p.1 = pr (a₁ e.1 (endParam e.2, 0)).1 := congrArg (fun r : S × ℝ => r.1) hpe
    have h2 : p = a₁ e.1 (endParam e.2, 0) :=
      Prod.ext (hj.eq_of_notMem_wall hpe₁ (hpe₁ ▸ hW)) (congrArg (fun r : S × ℝ => r.2) hpe)
    exact ⟨e', h₁.eq_of_mem_endSegment hp (h2 ▸ endMid_mem a₁ e)⟩
  refine ⟨fun e => ⟨hrange e, ?_⟩, fun C hC => ?_⟩
  · rintro ⟨e', rfl⟩
    rw [hbase]
    exact h'.end_mem e'
  refine edgeEndList_eq_map_of_heights hC (h.connectedComponentIn_preimage hC) h' h₁
    (fun e' _ => ?_) fun e => ⟨fun he => ?_, ?_⟩
  · rw [hf e', ← image_comp]
    rfl
  · obtain ⟨e', rfl⟩ := hrange e (hC _ he).1
    refine ⟨e', ?_, rfl⟩
    have he2 : pr (a₁ (f e').1 (endParam (f e').2, 0)).1 ∈ C := he
    rwa [hbase] at he2
  · rintro ⟨e', he', rfl⟩
    change pr (a₁ (f e').1 (endParam (f e').2, 0)).1 ∈ C
    rw [hbase]
    exact he'

/-- **The lifts of a tangle that is glued from a tangle of the cut surface.**  In terms of the
ends: a stated tangle of the cut surface with the bands of the preimage is a lift exactly when
its states are those of the glued tangle on the ends `f e'` and agree on the ends `e` and `g e`
over the two glued edges. -/
theorem ofParam_mem_lifts_iff (h : IsEdgeGluing o₀ o a b pr)
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₁ a₁)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a')
    (hset : bandSystemSet c₁ a₁ = Prod.map pr (id : ℝ → ℝ) ⁻¹' bandSystemSet c' a')
    {g : Fin m × Bool → Fin m × Bool}
    (hg : ∀ e, IsEdgeEnd a a₁ e → IsEdgeEnd b a₁ (g e) ∧
      Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ (g e) =
        Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ e)
    (hgl : edgeEndList b a₁ = (edgeEndList a a₁).map g)
    {f : Fin m' × Bool → Fin m × Bool}
    (hf : ∀ e', endSegment a' e' = Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ (f e'))
    (hfr : ∀ e, pr (a₁ e.1 (endParam e.2, 0)).1 ∈ (𝓡∂ 2).boundary S → ∃ e', f e' = e)
    (σ : Fin m → Bool → ℤˣ) (τ : Fin m' → Bool → ℤˣ) :
    StatedTangle.ofParam h₁ σ ∈ IsSplittingHom.lifts pr (StatedTangle.ofParam h' τ) ↔
      (∀ e', σ (f e').1 (f e').2 = τ e'.1 e'.2) ∧
        ∀ e, IsEdgeEnd a a₁ e → σ (g e).1 (g e).2 = σ e.1 e.2 := by
  have hj := h.isCutMap
  have hst : ∀ {e p l}, p ∈ endSegment a₁ e → (p ∈ bandEnds a₁ σ l ↔ σ e.1 e.2 = l) :=
    fun {e p l} hp => ⟨fun h2 => h₁.label_eq_of_mem_bandEnds hp h2,
      fun h2 => h2 ▸ mem_bandEnds_of_mem_endSegment σ hp⟩
  have hst' : ∀ {e p l}, p ∈ endSegment a' e → (p ∈ bandEnds a' τ l ↔ τ e.1 e.2 = l) :=
    fun {e p l} hp => ⟨fun h2 => h'.label_eq_of_mem_bandEnds hp h2,
      fun h2 => h2 ▸ mem_bandEnds_of_mem_endSegment τ hp⟩
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun e' => ?_, fun e he => ?_⟩
    · have hp : Prod.map pr (id : ℝ → ℝ) (a₁ (f e').1 (endParam (f e').2, 0)) ∈
          endSegment a' e' := by
        rw [hf]
        exact mem_image_of_mem _ (endMid_mem a₁ (f e'))
      have hb : pr (a₁ (f e').1 (endParam (f e').2, 0)).1 ∈ (𝓡∂ 2).boundary S :=
        (TangleStack.mem_boundary_prod_real_iff
          (p := Prod.map pr (id : ℝ → ℝ) (a₁ (f e').1 (endParam (f e').2, 0)))).1
          (h'.endSegment_subset e' hp).2
      have h4 := (h2 () (σ (f e').1 (f e').2) _ hb).1 ((hst (endMid_mem a₁ (f e'))).2 rfl)
      exact ((hst' hp).1 h4).symm
    · have h4 : Prod.map pr (id : ℝ → ℝ) (a₁ e.1 (endParam e.2, 0)) ∈
          Prod.map pr (id : ℝ → ℝ) '' endSegment a₁ (g e) := by
        rw [(hg e he).2]
        exact mem_image_of_mem _ (endMid_mem a₁ e)
      obtain ⟨q, hq, hqe⟩ := h4
      exact (hst hq).1 ((h3 () () _ _ _ (congrArg (fun r : S × ℝ => r.1) hqe)
        (congrArg (fun r : S × ℝ => r.2) hqe)).2 ((hst (endMid_mem a₁ e)).2 rfl))
  · rintro ⟨h2, h3⟩
    -- the states at two points with the same image, the first over `a` and the second over `b`
    have key : ∀ (l : ℤˣ) (p q : S₀ × ℝ), p.1 ∈ a → q.1 ∈ b → pr p.1 = pr q.1 → p.2 = q.2 →
        (p ∈ bandEnds a₁ σ l ↔ q ∈ bandEnds a₁ σ l) := by
      intro l p q hp hq h4 h5
      have h6 : Prod.map pr (id : ℝ → ℝ) p = Prod.map pr (id : ℝ → ℝ) q := Prod.ext h4 h5
      -- the end over `a` through `p`, if there is one, and its partner through `q`
      have h7 : ∀ e, IsEdgeEnd a a₁ e → (p ∈ endSegment a₁ e ↔ q ∈ endSegment a₁ (g e)) := by
        intro e he
        constructor
        · intro hpe
          have h8 := mem_image_of_mem (Prod.map pr (id : ℝ → ℝ)) hpe
          rw [← (hg e he).2] at h8
          obtain ⟨q', hq', hqe⟩ := h8
          have h9 : q' = q := by
            refine Prod.ext (h.symm.injOn_left ?_ hq ?_) ?_
            · rw [h₁.fst_eq_of_mem_endSegment hq']
              exact (hg e he).1
            · exact congrArg (fun r : S × ℝ => r.1) (hqe.trans h6)
            · exact congrArg (fun r : S × ℝ => r.2) (hqe.trans h6)
          exact h9 ▸ hq'
        · intro hqe
          have h8 := mem_image_of_mem (Prod.map pr (id : ℝ → ℝ)) hqe
          rw [(hg e he).2] at h8
          obtain ⟨p', hp', hpe⟩ := h8
          have h9 : p' = p := by
            refine Prod.ext (h.injOn_left ?_ hp ?_) ?_
            · rw [h₁.fst_eq_of_mem_endSegment hp']
              exact he
            · exact congrArg (fun r : S × ℝ => r.1) (hpe.trans h6.symm)
            · exact congrArg (fun r : S × ℝ => r.2) (hpe.trans h6.symm)
          exact h9 ▸ hp'
      constructor
      · intro hpl
        obtain ⟨e, hl, hpe⟩ := mem_bandEnds_iff.1 hpl
        have he : IsEdgeEnd a a₁ e := by
          change (a₁ e.1 (endParam e.2, 0)).1 ∈ a
          rwa [← h₁.fst_eq_of_mem_endSegment hpe]
        exact (hst ((h7 e he).1 hpe)).2 ((h3 e he).trans hl)
      · intro hql
        obtain ⟨e', hl, hqe⟩ := mem_bandEnds_iff.1 hql
        have he' : e' ∈ edgeEndList b a₁ := by
          rw [mem_edgeEndList]
          change (a₁ e'.1 (endParam e'.2, 0)).1 ∈ b
          rwa [← h₁.fst_eq_of_mem_endSegment hqe]
        rw [hgl, List.mem_map] at he'
        obtain ⟨e, he, rfl⟩ := he'
        have he := mem_edgeEndList.1 he
        exact (hst ((h7 e he).2 hqe)).2 ((h3 e he).symm.trans hl)
    refine ⟨fun _ => hset, fun _ l p hp => ?_, fun _ _ l p q h4 h5 => ?_⟩
    · have hpW : pr p.1 ∉ pr '' a := fun hw => Set.disjoint_left.1 hj.disjoint_wall_boundary hw hp
      change p ∈ bandEnds a₁ σ l ↔ Prod.map pr (id : ℝ → ℝ) p ∈ bandEnds a' τ l
      constructor
      · intro hpl
        obtain ⟨e, hl, hpe⟩ := mem_bandEnds_iff.1 hpl
        obtain ⟨e', rfl⟩ := hfr e (by rwa [← h₁.fst_eq_of_mem_endSegment hpe])
        refine (hst' (e := e') ?_).2 ((h2 e').symm.trans hl)
        rw [hf]
        exact mem_image_of_mem _ hpe
      · intro hpl
        obtain ⟨e', hl, hpe⟩ := mem_bandEnds_iff.1 hpl
        have hpe' : Prod.map pr (id : ℝ → ℝ) p ∈ endSegment a' e' := hpe
        rw [hf] at hpe'
        obtain ⟨p', hp', hpp⟩ := hpe'
        have hpp₁ : pr p'.1 = pr p.1 := congrArg (fun r : S × ℝ => r.1) hpp
        have h6 : p' = p := Prod.ext (hj.eq_of_notMem_wall hpp₁ (hpp₁ ▸ hpW))
          (congrArg (fun r : S × ℝ => r.2) hpp)
        exact (hst (h6 ▸ hp')).2 ((h2 e').trans hl)
    · change p ∈ bandEnds a₁ σ l ↔ q ∈ bandEnds a₁ σ l
      rcases h.eq_or_mem_of_eq h4 with h6 | ⟨h6, h7⟩ | ⟨h6, h7⟩
      · rw [Prod.ext h6 h5]
      · exact key l p q h6 h7 h4 h5
      · exact (key l q p h7 h6 h4.symm h5.symm).symm

end Ends

/-! ### The lifts of all states with given words -/

variable (a b pr) in
/-- The stated tangle `U` of the cut surface *has the words `w` after gluing*: it has the same word
over the two glued edges `a` and `b`, and the word `w C` over the preimage of every component `C`
of the boundary of the glued surface. -/
def HasGluedWords (w : Set S → List ℤˣ) (U : StatedSurfaceTangle (𝓡∂ 2) S₀) : Prop :=
  U.edgeWord a = U.edgeWord b ∧ ∀ x ∈ (𝓡∂ 2).boundary S,
    U.edgeWord (pr ⁻¹' connectedComponentIn ((𝓡∂ 2).boundary S) x) =
      w (connectedComponentIn ((𝓡∂ 2).boundary S) x)

/-- **The lifts of the states with given words.**  Let the tangle `K₁` of the cut surface be the
preimage of the tangle `K` of the glued surface, both without regard to labels.  Consider the
states of `K` which have over every boundary component `C` of the glued surface the word `w C`.
Each of them has a lift, no two of them have a common lift, and their lifts are the states of
`K₁` which have the same word over the two glued edges and the word `w C` over the preimage of
every boundary component `C`. -/
theorem biUnion_lifts (h : IsEdgeGluing o₀ o a b pr) {L L₁ : Type*}
    {K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) L}
    {K₁ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) L₁}
    (hK : K₁.1.1 = Prod.map pr (id : ℝ → ℝ) ⁻¹' K.1.1) (w : Set S → List ℤˣ) :
    (⋃ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w},
        IsSplittingHom.lifts pr T) =
      {U : StatedSurfaceTangle (𝓡∂ 2) S₀ | U.1.1 = K₁.1.1 ∧ HasGluedWords a b pr w U} ∧
    (∀ T ∈ {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w},
      (IsSplittingHom.lifts pr T).Nonempty) ∧
    {T : StatedSurfaceTangle (𝓡∂ 2) S | T.1.1 = K.1.1 ∧ T.HasWords w}.PairwiseDisjoint
      (IsSplittingHom.lifts pr) := by
  classical
  have hT₀ := h.t2Space_source
  have hT := h.t2Space
  have hj := h.isCutMap
  obtain ⟨n, m, c₁, a₁, -, h₁, hB₁, -⟩ := K₁.2
  obtain ⟨n', m', c', a', -, h', hB', -⟩ := K.2
  have hset : bandSystemSet c₁ a₁ = Prod.map pr (id : ℝ → ℝ) ⁻¹' bandSystemSet c' a' := by
    rw [← hB₁, ← hB', hK]
  have himg : bandSystemSet c' a' = Prod.map pr (id : ℝ → ℝ) '' bandSystemSet c₁ a₁ := by
    rw [hset, image_preimage_eq _ (hj.surjective.prodMap Function.surjective_id)]
  obtain ⟨g, hg, hgl⟩ := h.exists_edgeEndList_eq_map h₁ hset
  choose f hf using hj.exists_endSegment_eq_image h₁ h' himg
  obtain ⟨hfr, hfl⟩ := h.edgeEndList_preimage_eq_map h₁ h' himg hf
  have hlift := h.ofParam_mem_lifts_iff h₁ h' hset hg hgl hf fun e he => (hfr e).1 he
  -- the boundary components of the glued surface
  have hC : ∀ x, ∀ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x, y ∈ (𝓡∂ 2).boundary S ∧
      connectedComponentIn ((𝓡∂ 2).boundary S) y = connectedComponentIn ((𝓡∂ 2).boundary S) x :=
    fun x y hy => ⟨connectedComponentIn_subset _ _ hy, (connectedComponentIn_eq hy).symm⟩
  -- the words in terms of the states of the ends
  have hwT : ∀ τ : Fin m' → Bool → ℤˣ, (StatedTangle.ofParam h' τ).HasWords w ↔
      ∀ x ∈ (𝓡∂ 2).boundary S,
        (edgeEndList (connectedComponentIn ((𝓡∂ 2).boundary S) x) a').map (fun e => τ e.1 e.2) =
          w (connectedComponentIn ((𝓡∂ 2).boundary S) x) := fun τ =>
    forall₂_congr fun x _ => by
      rw [StatedTangle.edgeWord_eq (hC x) _ h' (σ := τ) rfl]
      rfl
  have hwU : ∀ σ : Fin m → Bool → ℤˣ, HasGluedWords a b pr w (StatedTangle.ofParam h₁ σ) ↔
      (∀ e, IsEdgeEnd a a₁ e → σ (g e).1 (g e).2 = σ e.1 e.2) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S,
        (edgeEndList (connectedComponentIn ((𝓡∂ 2).boundary S) x) a').map
            (fun e => σ (f e).1 (f e).2) =
          w (connectedComponentIn ((𝓡∂ 2).boundary S) x) := fun σ => by
    refine and_congr ?_ (forall₂_congr fun x _ => ?_)
    · rw [StatedTangle.edgeWord_eq h.connectedComponentIn_left _ h₁ (σ := σ) rfl,
        StatedTangle.edgeWord_eq h.symm.connectedComponentIn_left _ h₁ (σ := σ) rfl,
        Skein.edgeWord, Skein.edgeWord, hgl, List.map_map, List.map_inj_left]
      exact forall_congr' fun e => by rw [mem_edgeEndList, eq_comm]; rfl
    · rw [StatedTangle.edgeWord_eq (h.connectedComponentIn_preimage (hC x)) _ h₁ (σ := σ) rfl,
        Skein.edgeWord, hfl _ (hC x), List.map_map]
      rfl
  -- every state is given by the states of the ends
  have hTp : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.1.1 = K.1.1 →
      ∃ τ : Fin m' → Bool → ℤˣ, T = StatedTangle.ofParam h' τ := fun T hTK => by
    obtain ⟨τ, hτ⟩ := T.exists_labels_of_bands_eq h' (hTK.trans hB')
    exact ⟨τ, Subtype.ext (Prod.ext (hTK.trans hB') hτ)⟩
  have hUp : ∀ U : StatedSurfaceTangle (𝓡∂ 2) S₀, U.1.1 = K₁.1.1 →
      ∃ σ : Fin m → Bool → ℤˣ, U = StatedTangle.ofParam h₁ σ := fun U hUK => by
    obtain ⟨σ, hσ⟩ := U.exists_labels_of_bands_eq h₁ (hUK.trans hB₁)
    exact ⟨σ, Subtype.ext (Prod.ext (hUK.trans hB₁) hσ)⟩
  have hTK : ∀ τ : Fin m' → Bool → ℤˣ, (StatedTangle.ofParam h' τ).1.1 = K.1.1 := fun τ => hB'.symm
  have hUK : ∀ σ : Fin m → Bool → ℤˣ, (StatedTangle.ofParam h₁ σ).1.1 = K₁.1.1 := fun σ => hB₁.symm
  have hwf : ∀ (σ : Fin m → Bool → ℤˣ) (τ : Fin m' → Bool → ℤˣ),
      (∀ e', σ (f e').1 (f e').2 = τ e'.1 e'.2) →
      (fun e' => σ (f e').1 (f e').2) = fun e' => τ e'.1 e'.2 := fun σ τ hστ => funext hστ
  refine ⟨?_, ?_, ?_⟩
  · ext U
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨T, ⟨hT1, hT2⟩, hU⟩
      obtain ⟨τ, rfl⟩ := hTp T hT1
      have hU1 : U.1.1 = K₁.1.1 := by rw [hU.1 (), hT1, hK]
      obtain ⟨σ, rfl⟩ := hUp U hU1
      obtain ⟨h2, h3⟩ := (hlift σ τ).1 hU
      refine ⟨hU1, (hwU σ).2 ⟨h3, ?_⟩⟩
      rw [hwf σ τ h2]
      exact (hwT τ).1 hT2
    · rintro ⟨hU1, hU2⟩
      obtain ⟨σ, rfl⟩ := hUp U hU1
      obtain ⟨h3, h4⟩ := (hwU σ).1 hU2
      refine ⟨StatedTangle.ofParam h' fun k e => σ (f (k, e)).1 (f (k, e)).2, ⟨hTK _, (hwT _).2 h4⟩,
        (hlift _ _).2 ⟨fun _ => rfl, h3⟩⟩
  · rintro T ⟨hT1, -⟩
    obtain ⟨τ, rfl⟩ := hTp T hT1
    have hinj : Function.Injective f := by
      intro e₁ e₂ h12
      have h2 := endMid_mem a' e₁
      rw [hf e₁, h12, ← hf e₂] at h2
      exact h'.eq_of_mem_endSegment (endMid_mem a' e₁) h2
    have hnot : ∀ e, pr (a₁ e.1 (endParam e.2, 0)).1 ∈ pr '' a → ¬ ∃ e', f e' = e := fun e he h2 =>
      Set.disjoint_left.1 hj.disjoint_wall_boundary he ((hfr e).2 h2)
    let σ : Fin m → Bool → ℤˣ := fun k e =>
      if hx : ∃ e', f e' = (k, e) then τ hx.choose.1 hx.choose.2 else 1
    refine ⟨StatedTangle.ofParam h₁ σ, (hlift σ τ).2 ⟨fun e' => ?_, fun e he => ?_⟩⟩
    · have hx : ∃ e'', f e'' = ((f e').1, (f e').2) := ⟨e', rfl⟩
      have h2 : hx.choose = e' := hinj hx.choose_spec
      simp only [σ, dif_pos hx, h2]
    · have h2 : ¬ ∃ e', f e' = (e.1, e.2) := hnot e (mem_image_of_mem pr he)
      have h3 : ¬ ∃ e', f e' = ((g e).1, (g e).2) :=
        hnot (g e) (h.image_eq ▸ mem_image_of_mem pr (hg e he).1)
      simp only [σ, dif_neg h2, dif_neg h3]
  · rintro T ⟨hT1, -⟩ T' ⟨hT1', -⟩ hne
    obtain ⟨τ, rfl⟩ := hTp T hT1
    obtain ⟨τ', rfl⟩ := hTp T' hT1'
    refine Set.disjoint_left.2 fun U hU hU' => hne ?_
    have hU1 : U.1.1 = K₁.1.1 := by rw [hU.1 (), hT1, hK]
    obtain ⟨σ, rfl⟩ := hUp U hU1
    have h2 := ((hlift σ τ).1 hU).1
    have h3 := ((hlift σ τ').1 hU').1
    have h4 : τ = τ' := funext fun k => funext fun e => (h2 (k, e)).symm.trans (h3 (k, e))
    rw [h4]

end Surface.IsEdgeGluing
