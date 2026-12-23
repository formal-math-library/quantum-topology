/-
Triangulations of a space that is the union of two triangulated pieces.
-/
import Canon.Lemmas.Triangulation.Linearisation
import Canon.Triangulation.Simplex
import Mathlib.Data.Prod.Lex
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Amalgamated triangulations

Two triangulated spaces `X₀` and `X₁` are mapped injectively into `X`, which they cover, and the
points with a common image are those with equal coordinates at `N` common vertices, whose order is
the same on both sides.  Then `X` has a triangulation that contains both, with a numbering of the
vertices that keeps both orders, and it is of class `C^1` if both are and the maps are immersions.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `TriangulationB.exists_amalgamatedNumbering`: the numbering;
* `TriangulationB.exists_isAmalgam`: the triangulation;
* `TriangulationB.IsAmalgam.isOfClass`: its class.
-/

open Set Function Topology AbstractSimplicialComplex
open scoped Manifold

namespace TriangulationB

/-- Two linear orders that agree on common elements have a common extension. -/
theorem exists_amalgamatedNumbering {N n₀ n₁ : ℕ} (i : Fin N → Fin n₀) (k : Fin N → Fin n₁)
    (hi : Injective i) (h : ∀ u v, i u < i v ↔ k u < k v) :
    ∃ (n : ℕ) (g₀ : Fin n₀ → Fin n) (g₁ : Fin n₁ → Fin n), StrictMono g₀ ∧ StrictMono g₁ ∧
      (∀ u, g₀ (i u) = g₁ (k u)) ∧ (∀ v, v ∈ range g₀ ∨ v ∈ range g₁) ∧
      (∀ a b, g₀ a = g₁ b → ∃ u, i u = a ∧ k u = b) ∧ n + N = n₀ + n₁ := by
  classical
  let cnt₀ : Fin n₀ → ℕ := fun a => (Finset.univ.filter fun u => i u ≤ a).card
  let cnt₁ : Fin n₁ → ℕ := fun b => (Finset.univ.filter fun u => k u ≤ b).card
  let κ₀ : Fin n₀ → ℕ ×ₗ (ℕ ×ₗ ℕ) := fun a =>
    toLex (cnt₀ a, toLex (if a ∈ range i then (0, 0) else (1, (a : ℕ))))
  let κ₁ : Fin n₁ → ℕ ×ₗ (ℕ ×ₗ ℕ) := fun b =>
    toLex (cnt₁ b, toLex (if b ∈ range k then (0, 0) else (2, (b : ℕ))))
  have hm₀ : StrictMono κ₀ := fun a a' haa => by
    have hle : cnt₀ a ≤ cnt₀ a' :=
      Finset.card_le_card fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans haa.le⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨heq, ?_⟩)
    have ha' : a' ∉ range i := by
      rintro ⟨u, rfl⟩
      refine heq.not_lt (Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩)
      · simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans haa.le⟩
      · exact not_le_of_gt haa (Finset.mem_filter.1
          (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ u, le_rfl⟩))).2
    rw [if_neg ha', Prod.Lex.toLex_lt_toLex]
    split_ifs
    exacts [Or.inl one_pos, Or.inr ⟨rfl, haa⟩]
  have hm₁ : StrictMono κ₁ := fun a a' haa => by
    have hle : cnt₁ a ≤ cnt₁ a' :=
      Finset.card_le_card fun u hu => by
        simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans haa.le⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨heq, ?_⟩)
    have ha' : a' ∉ range k := by
      rintro ⟨u, rfl⟩
      refine heq.not_lt (Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩)
      · simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hw.2.trans haa.le⟩
      · exact not_le_of_gt haa (Finset.mem_filter.1
          (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ u, le_rfl⟩))).2
    rw [if_neg ha', Prod.Lex.toLex_lt_toLex]
    split_ifs
    exacts [Or.inl two_pos, Or.inr ⟨rfl, haa⟩]
  have hcomm : ∀ u, κ₀ (i u) = κ₁ (k u) := fun u => by
    have hc : cnt₀ (i u) = cnt₁ (k u) := congrArg Finset.card (Finset.filter_congr fun w _ =>
      not_lt.symm.trans ((not_congr (h u w)).trans not_lt))
    simp only [κ₀, κ₁, hc, mem_range_self, if_true]
  have hinter : ∀ a b, κ₀ a = κ₁ b → ∃ u, i u = a ∧ k u = b := fun a b hab => by
    have h2 := congrArg (fun p => (ofLex (ofLex p).2).1) hab
    by_cases ha : a ∈ range i
    · obtain ⟨u, rfl⟩ := ha
      exact ⟨u, rfl, hm₁.injective ((hcomm u).symm.trans hab)⟩
    · simp only [κ₀, κ₁, ofLex_toLex, if_neg ha] at h2
      split_ifs at h2
      simp at h2
  set S₀ := Finset.univ.image κ₀
  set S₁ := Finset.univ.image κ₁
  set g := ((S₀ ∪ S₁).orderIsoOfFin rfl).symm
  have h₀ : ∀ a, κ₀ a ∈ S₀ ∪ S₁ := fun a => Finset.mem_union_left _ (by simp [S₀])
  have h₁ : ∀ b, κ₁ b ∈ S₀ ∪ S₁ := fun b => Finset.mem_union_right _ (by simp [S₁])
  refine ⟨(S₀ ∪ S₁).card, fun a => g ⟨κ₀ a, h₀ a⟩, fun b => g ⟨κ₁ b, h₁ b⟩,
    fun a a' ha => g.strictMono (hm₀ ha), fun a a' ha => g.strictMono (hm₁ ha),
    fun u => congrArg g (Subtype.ext (hcomm u)), fun v => ?_,
    fun a b hab => hinter a b (congrArg Subtype.val (g.injective hab)), ?_⟩
  · rcases Finset.mem_union.1 (g.symm v).2 with hv | hv <;>
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hv
    · exact Or.inl ⟨a, (congrArg g (Subtype.ext ha)).trans (g.apply_symm_apply v)⟩
    · exact Or.inr ⟨a, (congrArg g (Subtype.ext ha)).trans (g.apply_symm_apply v)⟩
  · have hc : (S₀ ∩ S₁).card = N := by
      rw [show S₀ ∩ S₁ = Finset.univ.image (κ₀ ∘ i) from ?_,
        Finset.card_image_of_injective _ (hm₀.injective.comp hi), Finset.card_univ,
        Fintype.card_fin]
      ext x
      simp only [S₀, S₁, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        comp_apply]
      constructor
      · rintro ⟨⟨a, rfl⟩, b, hb⟩
        obtain ⟨u, rfl, -⟩ := hinter a b hb.symm
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨⟨_, rfl⟩, _, (hcomm u).symm⟩
    have := Finset.card_union_add_card_inter S₀ S₁
    rw [hc, Finset.card_image_of_injective _ hm₀.injective,
      Finset.card_image_of_injective _ hm₁.injective] at this
    simpa using this

variable {X₀ X₁ X : Type*} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X]
  {N : ℕ} {T₀ : TriangulationB X₀} {T₁ : TriangulationB X₁}

/-- The triangulation `T` of `X` is amalgamated from `T₀` and `T₁` by the maps `g₀` and `g₁` of
the vertices over the maps `j₀` and `j₁` of the spaces, along the common vertices `i`, `k`. -/
structure IsAmalgam (T : TriangulationB X) (j₀ : X₀ → X) (j₁ : X₁ → X)
    (i : Fin N → Fin T₀.numVertices) (k : Fin N → Fin T₁.numVertices)
    (g₀ : Fin T₀.numVertices → Fin T.numVertices)
    (g₁ : Fin T₁.numVertices → Fin T.numVertices) : Prop where
  strictMono₀ : StrictMono g₀
  strictMono₁ : StrictMono g₁
  comm : ∀ u, g₀ (i u) = g₁ (k u)
  cover : ∀ v, v ∈ range g₀ ∨ v ∈ range g₁
  inter : ∀ a b, g₀ a = g₁ b → ∃ u, i u = a ∧ k u = b
  card : T.numVertices + N = T₀.numVertices + T₁.numVertices
  mem₀ : ∀ s ∈ T₀.faces, s.image g₀ ∈ T.faces
  mem₁ : ∀ s ∈ T₁.faces, s.image g₁ ∈ T.faces
  exists_mem : ∀ s ∈ T.faces,
    (∃ t ∈ T₀.faces, t.image g₀ = s) ∨ ∃ t ∈ T₁.faces, t.image g₁ = s
  apply₀ : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (g₀ v) = (y : Fin T₀.numVertices → ℝ) v) →
      T.toHomeomorph y' = j₀ (T₀.toHomeomorph y)
  apply₁ : ∀ (y : T₁.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ v, (y' : Fin T.numVertices → ℝ) (g₁ v) = (y : Fin T₁.numVertices → ℝ) v) →
      T.toHomeomorph y' = j₁ (T₁.toHomeomorph y)

section Extend

variable {n m : ℕ} {g : Fin n → Fin m}

/-- Points of a closed face extended by zero along an injection. -/
theorem extend_mem_closedFace (hg : Injective g) {s : Finset (Fin n)} {y : Fin n → ℝ}
    (hy : y ∈ closedFace s) : extend g y 0 ∈ closedFace (s.image g) := by
  refine ⟨⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
  · by_cases ha : ∃ b, g b = a
    · obtain ⟨b, rfl⟩ := ha; rw [hg.extend_apply]; exact hy.1.1 b
    · rw [extend_apply' _ _ _ ha]; exact le_rfl
  · rw [← hy.1.2]
    exact (Fintype.sum_of_injective g hg y _
      (fun a ha => extend_apply' y (0 : Fin m → ℝ) a (by simpa using ha))
      fun b => (hg.extend_apply _ _ b).symm).symm
  · by_cases hb : ∃ b, g b = a
    · obtain ⟨b, rfl⟩ := hb
      rw [hg.extend_apply]
      exact hy.2 b fun h => ha (Finset.mem_image_of_mem g h)
    · rw [extend_apply' _ _ _ hb]; rfl

/-- The restriction of a point of an image face. -/
theorem comp_mem_closedFace_image (hg : Injective g) {s : Finset (Fin n)} {y : Fin m → ℝ}
    (hy : y ∈ closedFace (s.image g)) : y ∘ g ∈ closedFace s ∧ extend g (y ∘ g) 0 = y := by
  have hz : ∀ a, (¬∃ b, g b = a) → y a = 0 := fun a ha =>
    hy.2 a fun h => ha ((Finset.mem_image.1 h).imp fun _ hb => hb.2)
  refine ⟨⟨⟨fun b => hy.1.1 _, ?_⟩, fun b hb => hy.2 _ fun h => ?_⟩, funext fun a => ?_⟩
  · exact (Fintype.sum_of_injective g hg (y ∘ g) y (fun a ha => hz a (by simpa using ha))
      fun _ => rfl).trans hy.1.2
  · obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 h
    exact hb (hg hcb ▸ hc)
  · by_cases ha : ∃ b, g b = a
    · obtain ⟨b, rfl⟩ := ha; rw [hg.extend_apply]; rfl
    · rw [extend_apply' _ _ _ ha, hz a ha]; rfl

/-- The extension by zero is continuous. -/
theorem continuous_extend_zero : Continuous fun y : Fin n → ℝ => extend g y (0 : Fin m → ℝ) := by
  classical
  refine continuous_pi fun a => ?_
  simp only [Function.extend_def]
  by_cases ha : ∃ b, g b = a
  · simp only [ha, dite_true]; exact continuous_apply _
  · simp only [ha, dite_false]; exact continuous_const

/-- A point of the realisation is fixed by coordinates on the range of a map with sum one. -/
theorem eq_extend_of_comp_eq {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : TriangulationB M} {T' : TriangulationB M'} {ι : Fin T.numVertices → Fin T'.numVertices}
    (hι : Injective ι) (y : T.complex.stdRealization) (y' : T'.complex.stdRealization)
    (h : ∀ v, (y' : Fin T'.numVertices → ℝ) (ι v) = (y : Fin T.numVertices → ℝ) v) :
    (y' : Fin T'.numVertices → ℝ) = extend ι (y : Fin T.numVertices → ℝ) 0 := by
  classical
  funext v
  by_cases hv : ∃ a, ι a = v
  · obtain ⟨a, rfl⟩ := hv
    rw [hι.extend_apply, h a]
  · have h1 := realization_subset_stdSimplex _ y'.2
    have h2 := h1.2
    rw [← Finset.sum_add_sum_compl (Finset.univ.image ι),
      Finset.sum_image fun _ _ _ _ h => hι h, Finset.sum_congr rfl fun a _ => h a,
      (realization_subset_stdSimplex _ y.2).2, add_eq_left] at h2
    rw [extend_apply' _ _ _ hv]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h1.1 a).1 h2 v (by simpa using hv)

/-- Coordinates that determine a point of a subcomplex determine its image. -/
theorem apply_eq_of_comp_eq {M M' M'' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace M''] {A : TriangulationB M} {T₀ : TriangulationB M'}
    {T : TriangulationB M''} {ι : Fin A.numVertices → Fin T₀.numVertices}
    {g : Fin T₀.numVertices → Fin T.numVertices} (hg : Injective g) (hι : Injective ι)
    (y : A.complex.stdRealization) (w : T₀.complex.stdRealization)
    (y' : T.complex.stdRealization)
    (hw : ∀ v, (w : Fin T₀.numVertices → ℝ) (ι v) = (y : Fin A.numVertices → ℝ) v)
    (hy : ∀ v, (y' : Fin T.numVertices → ℝ) (g (ι v)) = (y : Fin A.numVertices → ℝ) v)
    (v : Fin T₀.numVertices) :
    (y' : Fin T.numVertices → ℝ) (g v) = (w : Fin T₀.numVertices → ℝ) v := by
  rw [eq_extend_of_comp_eq hι y w hw, eq_extend_of_comp_eq (hg.comp hι) y y' hy]
  by_cases hv : ∃ a, ι a = v
  · obtain ⟨a, rfl⟩ := hv
    exact ((hg.comp hι).extend_apply _ _ a).trans (hι.extend_apply _ _ a).symm
  · rw [extend_apply' _ _ _ hv, extend_apply' (f := g ∘ ι) _ _ _ fun ⟨a, ha⟩ => hv ⟨a, hg ha⟩]
    rfl

/-- A simplex and its image under a monotone map of the vertices over a map of spaces. -/
theorem toSingular_eq_comp {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {T : TriangulationB M} {T' : TriangulationB M'} {g : Fin T.numVertices → Fin T'.numVertices}
    {j : M → M'} (hg : StrictMono g)
    (happly : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ v, (y' : Fin T'.numVertices → ℝ) (g v) = (y : Fin T.numVertices → ℝ) v) →
        T'.toHomeomorph y' = j (T.toHomeomorph y))
    {d : ℕ} (s : T.Simplex d) (s' : T'.Simplex d) (hs : s'.1 = s.1.image g)
    (t : stdSimplex ℝ (Fin (d + 1))) : s'.toSingular t = j (s.toSingular t) := by
  classical
  have hv : g ∘ s.vertex = s'.vertex := Finset.orderEmbOfFin_unique s'.2.2
    (fun a => hs ▸ Finset.mem_image_of_mem g (Finset.orderEmbOfFin_mem _ _ a))
    (hg.comp s.vertex.strictMono)
  refine happly _ _ fun v => ?_
  show (stdSimplex.map s'.vertex t : Fin T'.numVertices → ℝ) (g v) =
    (stdSimplex.map s.vertex t : Fin T.numVertices → ℝ) v
  rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
  rw [← congrFun hv a, comp_apply, hg.injective.eq_iff]

end Extend

/-- **The amalgamated triangulation.** -/
theorem exists_isAmalgam [T2Space X] {j₀ : X₀ → X} {j₁ : X₁ → X} (hc₀ : Continuous j₀)
    (hc₁ : Continuous j₁) (hj₀ : Injective j₀) (hj₁ : Injective j₁)
    (hcov : ∀ y, y ∈ range j₀ ∨ y ∈ range j₁)
    (i : Fin N → Fin T₀.numVertices) (k : Fin N → Fin T₁.numVertices)
    (hi : Injective i) (hk : Injective k) (hord : ∀ u v, i u < i v ↔ k u < k v)
    (hpoint : ∀ (p : T₀.complex.stdRealization) (q : T₁.complex.stdRealization),
      j₀ (T₀.toHomeomorph p) = j₁ (T₁.toHomeomorph q) ↔
        ∃ z : Fin N → ℝ, (p : Fin T₀.numVertices → ℝ) = extend i z 0 ∧
          (q : Fin T₁.numVertices → ℝ) = extend k z 0) :
    ∃ (T : TriangulationB X) (g₀ : Fin T₀.numVertices → Fin T.numVertices)
      (g₁ : Fin T₁.numVertices → Fin T.numVertices), IsAmalgam T j₀ j₁ i k g₀ g₁ := by
  classical
  obtain ⟨n, g₀, g₁, hm₀, hm₁, hcomm, hcv, hint, hn⟩ := exists_amalgamatedNumbering i k hi hord
  let K : AbstractSimplicialComplex (Fin n) :=
    { faces := {s | (∃ t ∈ T₀.faces, t.image g₀ = s) ∨ ∃ t ∈ T₁.faces, t.image g₁ = s}
      isRelLowerSet_faces := by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;>
          refine ⟨(Finset.Nonempty.image ?_ _), fun r hr hne => ?_⟩
        · exact T₀.nonempty_of_mem t ht
        · obtain ⟨r', hr', rfl⟩ := Finset.subset_image_iff.1 hr
          exact Or.inl ⟨r', T₀.down_closed t ht r' hr' (Finset.image_nonempty.1 hne), rfl⟩
        · exact T₁.nonempty_of_mem t ht
        · obtain ⟨r', hr', rfl⟩ := Finset.subset_image_iff.1 hr
          exact Or.inr ⟨r', T₁.down_closed t ht r' hr' (Finset.image_nonempty.1 hne), rfl⟩
      singleton_mem := fun v => (hcv v).imp
        (fun ⟨a, ha⟩ => ⟨{a}, T₀.singleton_mem a, by simp [ha]⟩)
        fun ⟨a, ha⟩ => ⟨{a}, T₁.singleton_mem a, by simp [ha]⟩ }
  have hmem₀ : ∀ p : T₀.complex.stdRealization,
      extend g₀ (p : Fin T₀.numVertices → ℝ) 0 ∈ K.stdRealization := fun p => by
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.1 p.2
    exact closedFace_subset_realization K (s := s.image g₀) (Or.inl ⟨s, hs, rfl⟩)
      (extend_mem_closedFace hm₀.injective hp)
  have hmem₁ : ∀ q : T₁.complex.stdRealization,
      extend g₁ (q : Fin T₁.numVertices → ℝ) 0 ∈ K.stdRealization := fun q => by
    obtain ⟨s, hs, hq⟩ := mem_iUnion₂.1 q.2
    exact closedFace_subset_realization K (s := s.image g₁) (Or.inr ⟨s, hs, rfl⟩)
      (extend_mem_closedFace hm₁.injective hq)
  let ψ : T₀.complex.stdRealization ⊕ T₁.complex.stdRealization → K.stdRealization :=
    Sum.elim (fun p => ⟨_, hmem₀ p⟩) fun q => ⟨_, hmem₁ q⟩
  let ρ : T₀.complex.stdRealization ⊕ T₁.complex.stdRealization → X :=
    Sum.elim (j₀ ∘ T₀.toHomeomorph) (j₁ ∘ T₁.toHomeomorph)
  have hψc : Continuous ψ := continuous_sum_dom.2
    ⟨(continuous_extend_zero.comp continuous_subtype_val).subtype_mk _,
      (continuous_extend_zero.comp continuous_subtype_val).subtype_mk _⟩
  have hρc : Continuous ρ := continuous_sum_dom.2
    ⟨hc₀.comp T₀.toHomeomorph.continuous, hc₁.comp T₁.toHomeomorph.continuous⟩
  have hψs : Surjective ψ := fun y => by
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨h1, h2⟩ := comp_mem_closedFace_image hm₀.injective hy
      exact ⟨Sum.inl ⟨_, closedFace_subset_realization T₀.complex ht h1⟩, Subtype.ext h2⟩
    · obtain ⟨h1, h2⟩ := comp_mem_closedFace_image hm₁.injective hy
      exact ⟨Sum.inr ⟨_, closedFace_subset_realization T₁.complex ht h1⟩, Subtype.ext h2⟩
  have hcross : ∀ (p : T₀.complex.stdRealization) (q : T₁.complex.stdRealization),
      ψ (Sum.inl p) = ψ (Sum.inr q) ↔ ρ (Sum.inl p) = ρ (Sum.inr q) := fun p q => by
    refine Iff.trans ?_ (hpoint p q).symm
    constructor
    · intro h
      have hv := congrArg Subtype.val h
      refine ⟨(p : Fin T₀.numVertices → ℝ) ∘ i, funext fun a => ?_, funext fun b => ?_⟩
      · by_cases ha : ∃ u, i u = a
        · obtain ⟨u, rfl⟩ := ha; rw [hi.extend_apply]; rfl
        · have := congrFun hv (g₀ a)
          simp only [ψ, Sum.elim_inl, Sum.elim_inr, hm₀.injective.extend_apply] at this
          rw [extend_apply' _ _ _ ha, this, extend_apply' _ _ _ fun ⟨b, hb⟩ =>
            ha ((hint a b hb.symm).imp fun _ h => h.1)]
          rfl
      · by_cases hb : ∃ u, k u = b
        · obtain ⟨u, rfl⟩ := hb
          have := congrFun hv (g₁ (k u))
          simp only [ψ, Sum.elim_inl, Sum.elim_inr, hm₁.injective.extend_apply] at this
          rw [hk.extend_apply, ← this, ← hcomm, hm₀.injective.extend_apply]
          rfl
        · have := congrFun hv (g₁ b)
          simp only [ψ, Sum.elim_inl, Sum.elim_inr, hm₁.injective.extend_apply] at this
          rw [extend_apply' _ _ _ hb, ← this, extend_apply' _ _ _ fun ⟨a, ha⟩ =>
            hb ((hint a b ha).imp fun _ h => h.2)]
          rfl
    · rintro ⟨z, hp, hq⟩
      refine Subtype.ext (funext fun v => ?_)
      simp only [ψ, Sum.elim_inl, Sum.elim_inr, hp, hq]
      by_cases hv : ∃ u, g₀ (i u) = v
      · obtain ⟨u, rfl⟩ := hv
        rw [hm₀.injective.extend_apply, hi.extend_apply, hcomm, hm₁.injective.extend_apply,
          hk.extend_apply]
      · have h0 : extend g₀ (extend i z 0) (0 : Fin n → ℝ) v = 0 := by
          by_cases ha : ∃ a, g₀ a = v
          · obtain ⟨a, rfl⟩ := ha
            rw [hm₀.injective.extend_apply, extend_apply' _ _ _ fun ⟨u, hu⟩ => hv ⟨u, by rw [hu]⟩]
            rfl
          · rw [extend_apply' _ _ _ ha]; rfl
        have h1 : extend g₁ (extend k z 0) (0 : Fin n → ℝ) v = 0 := by
          by_cases ha : ∃ a, g₁ a = v
          · obtain ⟨a, rfl⟩ := ha
            rw [hm₁.injective.extend_apply, extend_apply' _ _ _ fun ⟨u, hu⟩ =>
              hv ⟨u, by rw [hcomm, hu]⟩]
            rfl
          · rw [extend_apply' _ _ _ ha]; rfl
        rw [h0, h1]
  have hfib : ∀ a b, ψ a = ψ b ↔ ρ a = ρ b := by
    rintro (p | q) (p' | q')
    · exact ⟨fun h => congrArg ρ (congrArg Sum.inl (Subtype.ext
        (extend_injective hm₀.injective 0 (congrArg Subtype.val h)))),
        fun h => congrArg ψ (congrArg Sum.inl (T₀.toHomeomorph.injective (hj₀ h)))⟩
    · exact hcross p q'
    · exact eq_comm.trans ((hcross p' q).trans eq_comm)
    · exact ⟨fun h => congrArg ρ (congrArg Sum.inr (Subtype.ext
        (extend_injective hm₁.injective 0 (congrArg Subtype.val h)))),
        fun h => congrArg ψ (congrArg Sum.inr (T₁.toHomeomorph.injective (hj₁ h)))⟩
  let φ : K.stdRealization → X := ρ ∘ surjInv hψs
  have hφ : ∀ a, φ (ψ a) = ρ a := fun a => (hfib _ _).1 (surjInv_eq hψs _)
  have hφc : Continuous φ := (hψc.isClosedMap.isQuotientMap hψc hψs).continuous_iff.2
    (hρc.congr fun a => (hφ a).symm)
  have hφb : Bijective φ := by
    refine ⟨fun y y' h => ?_, fun x => ?_⟩
    · rw [← surjInv_eq hψs y, ← surjInv_eq hψs y']
      exact (hfib _ _).2 h
    · rcases hcov x with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨ψ (Sum.inl (T₀.toHomeomorph.symm a)),
          (hφ _).trans (congrArg j₀ (T₀.toHomeomorph.apply_symm_apply a))⟩
      · exact ⟨ψ (Sum.inr (T₁.toHomeomorph.symm a)),
          (hφ _).trans (congrArg j₁ (T₁.toHomeomorph.apply_symm_apply a))⟩
  let e : K.stdRealization ≃ₜ X :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb) hφc
  refine ⟨ofHomeomorph K e, g₀, g₁, hm₀, hm₁, hcomm, hcv, hint, hn,
    fun s hs => Or.inl ⟨s, hs, rfl⟩, fun s hs => Or.inr ⟨s, hs, rfl⟩, fun _ hs => hs,
    fun y y' hy => ?_, fun y y' hy => ?_⟩
  · obtain rfl : y' = ψ (Sum.inl y) :=
      Subtype.ext (eq_extend_of_comp_eq (T' := ofHomeomorph K e) hm₀.injective y y' hy)
    exact hφ _
  · obtain rfl : y' = ψ (Sum.inr y) :=
      Subtype.ext (eq_extend_of_comp_eq (T' := ofHomeomorph K e) hm₁.injective y y' hy)
    exact hφ _

section Class

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

omit [TopologicalSpace X₁] [TopologicalSpace X₀] in
/-- Derivatives within a closed face of one function agree on the directions of the face. -/
theorem mfderivWithin_eq_on_directions [ChartedSpace H X] {n : ℕ} {s : Finset (Fin n)}
    {g : (Fin n → ℝ) → X} {y v : Fin n → ℝ} (hy : y ∈ closedFace s)
    {L L' : (Fin n → ℝ) →L[ℝ] E} (hv : ∀ a, a ∉ s → v a = 0) (hsum : ∑ a, v a = 0)
    (h : HasMFDerivWithinAt 𝓘(ℝ, Fin n → ℝ) I g (closedFace s) y L)
    (h' : HasMFDerivWithinAt 𝓘(ℝ, Fin n → ℝ) I g (closedFace s) y L') : L v = L' v := by
  classical
  have key : ∀ {L : (Fin n → ℝ) →L[ℝ] E},
      HasMFDerivWithinAt 𝓘(ℝ, Fin n → ℝ) I g (closedFace s) y L →
        HasFDerivWithinAt (extChartAt I (g y) ∘ g) L (closedFace s) y := fun {L} h => by
    have h2 := h.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ,
      comp_id, id_eq] at h2
    exact h2
  have hd : ∀ a ∈ s, L (Pi.single a 1 - y) = L' (Pi.single a 1 - y) := fun a ha =>
    fderiv_eq_on_common (key h) (key h') (fun _ _ => rfl) hy hy
      (by rw [add_sub_cancel]; exact single_mem_closedFace ha)
      (by rw [add_sub_cancel]; exact single_mem_closedFace ha)
  have hvs : v = ∑ a ∈ s, v a • (Pi.single a 1 - y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [Finset.sum_subset (Finset.subset_univ s) fun a _ ha => hv a ha, hsum, zero_smul, sub_zero,
      Finset.sum_subset (Finset.subset_univ s) fun a _ ha => by rw [hv a ha, zero_smul]]
    exact pi_eq_sum_univ' v
  rw [hvs, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul, map_smul, hd a ha]

variable {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E H₀}

/-- One of the two pieces of an amalgam gives a chart function of the class. -/
theorem exists_classFun_of_piece [ChartedSpace H₀ X₀] [IsManifold I₀ 1 X₀] [ChartedSpace H X]
    {T : TriangulationB X} {j : X₀ → X} {g : Fin T₀.numVertices → Fin T.numVertices}
    (hg : Injective g) (hj : ContMDiff I₀ I 1 j) (hj' : ∀ p, Injective (mfderiv I₀ I j p))
    (happly : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ v, (y' : Fin T.numVertices → ℝ) (g v) = (y : Fin T₀.numVertices → ℝ) v) →
        T.toHomeomorph y' = j (T₀.toHomeomorph y))
    (hT : T₀.IsOfClass I₀ 1) {t : Finset (Fin T₀.numVertices)} (ht : t ∈ T₀.faces) :
    ∃ G : (Fin T.numVertices → ℝ) → X,
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace (t.image g) →
        G y = T.toHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I 1 G (closedFace (t.image g)) ∧
      ∀ y ∈ closedFace (t.image g), ∀ L,
        HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I G (closedFace (t.image g)) y L →
        ∀ v : Fin T.numVertices → ℝ, (∀ a, a ∉ t.image g → v a = 0) → ∑ a, v a = 0 →
          L v = 0 → v = 0 := by
  classical
  obtain ⟨f, hf, hfs, hfi⟩ := hT.2 t ht
  let P : (Fin T.numVertices → ℝ) →L[ℝ] (Fin T₀.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (g b)
  let Q : (Fin T₀.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    (ExtendByZero.linearMap ℝ g).toContinuousLinearMap
  have hQ : ∀ z, Q z = extend g z 0 := fun z => rfl
  have hPQ : ∀ z, P (Q z) = z := fun z => funext fun b => hg.extend_apply _ _ b
  refine ⟨j ∘ f ∘ P, fun y hy => ?_, ?_, fun y hy L hL v hv hsum h0 => ?_⟩
  · obtain ⟨h1, -⟩ := comp_mem_closedFace_image hg hy
    rw [happly ⟨_, closedFace_subset_realization T₀.complex ht h1⟩ y fun _ => rfl]
    exact congrArg j (hf ⟨_, closedFace_subset_realization T₀.complex ht h1⟩ h1)
  · exact hj.comp_contMDiffOn (hfs.comp P.contMDiff.contMDiffOn
      fun y hy => (comp_mem_closedFace_image hg hy).1)
  · obtain ⟨h1, h2⟩ := comp_mem_closedFace_image hg hy
    have hy₀ : Q (P y) = y := h2
    have hL₀ := ((hfs (P y) h1).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    set L₀ := mfderivWithin 𝓘(ℝ, Fin T₀.numVertices → ℝ) I₀ f (closedFace t) (P y)
    have hA : HasMFDerivWithinAt 𝓘(ℝ, Fin T₀.numVertices → ℝ) I (j ∘ f) (closedFace t) (P y)
        ((mfderiv I₀ I j (f (P y))).comp L₀) :=
      ((hj.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt _ hL₀)
    have hB : HasMFDerivWithinAt 𝓘(ℝ, Fin T₀.numVertices → ℝ) I (j ∘ f) (closedFace t) (P y)
        (L.comp Q) := by
      have := (hy₀.symm ▸ hL).comp (P y) Q.hasMFDerivAt.hasMFDerivWithinAt
        (fun z hz => by rw [mem_preimage, hQ]; exact extend_mem_closedFace hg hz)
      have e : (j ∘ f ∘ P) ∘ Q = j ∘ f := funext fun z => congrArg (j ∘ f) (hPQ z)
      rw [e] at this
      exact this
    have hv₀ : ∀ b, b ∉ t → P v b = 0 := fun b hb => hv _ fun h => hb (by
      obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 h
      exact hg hcb ▸ hc)
    have hvQ : Q (P v) = v := funext fun a => by
      rw [hQ]
      by_cases ha : ∃ b, g b = a
      · obtain ⟨b, rfl⟩ := ha; exact hg.extend_apply _ _ b
      · rw [extend_apply' _ _ _ ha]
        exact (hv a fun h => ha ((Finset.mem_image.1 h).imp fun _ hb => hb.2)).symm
    have hsum₀ : ∑ b, P v b = 0 := (Fintype.sum_of_injective g hg (P v) v
      (fun a ha => hv a fun h => ha ((Finset.mem_image.1 h).imp fun _ hb => hb.2))
      fun _ => rfl).trans hsum
    have he := mfderivWithin_eq_on_directions h1 hv₀ hsum₀ hA hB
    have h3 : L₀ (P v) = 0 := hj' _ ((he.trans ((congrArg L hvQ).trans h0)).trans (map_zero _).symm)
    rw [← hvQ, hfi _ h1 L₀ hL₀ _ hv₀ hsum₀ h3, map_zero]

/-- **The class of an amalgam.** -/
theorem IsAmalgam.isOfClass {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E H₁}
    [ChartedSpace H₀ X₀] [IsManifold I₀ 1 X₀] [ChartedSpace H₁ X₁] [IsManifold I₁ 1 X₁]
    [ChartedSpace H X] [IsManifold I 1 X] {T : TriangulationB X} {j₀ : X₀ → X} {j₁ : X₁ → X}
    {i : Fin N → Fin T₀.numVertices} {k : Fin N → Fin T₁.numVertices}
    {g₀ : Fin T₀.numVertices → Fin T.numVertices} {g₁ : Fin T₁.numVertices → Fin T.numVertices}
    (h : IsAmalgam T j₀ j₁ i k g₀ g₁) (hT₀ : T₀.IsOfClass I₀ 1) (hT₁ : T₁.IsOfClass I₁ 1)
    (hj₀ : ContMDiff I₀ I 1 j₀) (hj₀' : ∀ p, Injective (mfderiv I₀ I j₀ p))
    (hj₁ : ContMDiff I₁ I 1 j₁) (hj₁' : ∀ p, Injective (mfderiv I₁ I j₁ p)) :
    T.IsOfClass I 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  rcases h.exists_mem s hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact exists_classFun_of_piece h.strictMono₀.injective hj₀ hj₀' h.apply₀ hT₀ ht
  · exact exists_classFun_of_piece h.strictMono₁.injective hj₁ hj₁' h.apply₁ hT₁ ht

end Class

end TriangulationB
