/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.StatedDisjointSum
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Tangles of a surface and of a family of summands put together

Let the surface `S₁` contain a summand `ι₀ : S → S₁` and finitely many summands
`ι g : D → S₁`, copies of one surface `D`, all pairwise disjoint (`Skein.IsSummand`).  A
parametrised tangle of `S` and parametrised tangles of `D` without closed components, one for
every `g`, carried into `S₁` by these maps, form together a parametrised tangle of `S₁`: bands
over different summands do not meet, and their ends lie over different components of the
boundary.  The rectangles of the result are numbered by the rectangles of the given tangles,
and its parts over the summands are the given tangles, each end with its label.

## Main statements

* `Skein.connectedComponentIn_ne_of_isClopen`: two points which a set that is both open and
  closed separates lie in different connected components of every set.
* `Skein.IsSummand.exists_isTangleParam_sigma`: the tangle of `S₁` put together from a tangle of
  `S` and tangles of the copies of `D`, and its parts.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

/-- Two points of a set `B` which a set that is both open and closed separates lie in different
connected components of `B`. -/
theorem connectedComponentIn_ne_of_isClopen {X : Type*} [TopologicalSpace X] {B C : Set X}
    (hC : IsClopen C) {x y : X} (hxB : x ∈ B) (hyB : y ∈ B) (hx : x ∈ C) (hy : y ∉ C) :
    connectedComponentIn B x ≠ connectedComponentIn B y := by
  intro h
  have h1 : y ∈ connectedComponentIn B x := h ▸ mem_connectedComponentIn hyB
  exact hy (hC.connectedComponent_subset hx
    (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hxB) h1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {o : Manifold.Orientation I S} {oD : Manifold.Orientation I D}
  {o₁ : Manifold.Orientation I S₁}

/-- **A tangle of a surface and tangles of a family of summands, put together.**  Let
`ι₀ : S → S₁` and `ι g : D → S₁`, for `g` in a finite type, be pairwise disjoint summands of the
surface `S₁`.  A parametrised tangle `(c, a)` of `S` and parametrised tangles `b g` of `D`
without closed components form together a parametrised tangle `(c', a')` of `S₁`; its
rectangles are numbered, through a bijection `Φ`, by the rectangles of `a` and of the `b g`,
each being the image of the rectangle of its number.  For all labels `σ` of the ends, the part
of the stated tangle `(c', a')` over `S` is the tangle `(c, a)`, and its part over the `g`-th
copy of `D` is the tangle `b g`, with the labels of the corresponding ends. -/
theorem IsSummand.exists_isTangleParam_sigma {G : Type*} [Finite G] {L : Type*}
    {ι₀ : S → S₁} {r₀ : S₁ → S} {ι : G → D → S₁} {ret : G → S₁ → D}
    (h₀ : IsSummand o o₁ ι₀ r₀) (hι : ∀ g, IsSummand oD o₁ (ι g) (ret g))
    (hd₀ : ∀ g, Disjoint (range ι₀) (range (ι g)))
    (hd : ∀ g g', g ≠ g' → Disjoint (range (ι g)) (range (ι g')))
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I (I.boundary S) c a) {d : G → ℕ}
    {b : ∀ g, Fin (d g) → ℝ × ℝ → D × ℝ}
    (hb : ∀ g, IsTangleParam I (I.boundary D) (fun i : Fin 0 => i.elim0) (b g)) :
    ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S₁ × ℝ) (a' : Fin m' → ℝ × ℝ → S₁ × ℝ)
      (h' : IsTangleParam I (I.boundary S₁) c' a') (Φ : Fin m' ≃ Fin m ⊕ Σ g, Fin (d g)),
      (∀ k, a' (Φ.symm (Sum.inl k)) = Prod.map ι₀ (id : ℝ → ℝ) ∘ a k) ∧
      (∀ g k, a' (Φ.symm (Sum.inr ⟨g, k⟩)) = Prod.map (ι g) (id : ℝ → ℝ) ∘ b g k) ∧
      ∀ σ : Fin m' → Bool → L,
        (StatedTangle.ofParam h' σ).boundaryPart h₀ =
          StatedTangle.ofParam h (fun k => σ (Φ.symm (Sum.inl k))) ∧
        ∀ g, (StatedTangle.ofParam h' σ).boundaryPart (hι g) =
          StatedTangle.ofParam (hb g) fun k => σ (Φ.symm (Sum.inr ⟨g, k⟩)) := by
  classical
  have := Fintype.ofFinite G
  -- the rectangles of the family, numbered
  obtain ⟨M, ⟨E⟩⟩ : ∃ M, Nonempty (Fin M ≃ Σ g, Fin (d g)) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin M → ℝ × ℝ → S₁ × ℝ,
      ∀ k, B k = Prod.map (ι (E k).1) (id : ℝ → ℝ) ∘ b (E k).1 (E k).2 := ⟨_, fun _ => rfl⟩
  have hBs : ∀ s : Σ g, Fin (d g),
      B (E.symm s) = Prod.map (ι s.1) (id : ℝ → ℝ) ∘ b s.1 s.2 := by
    intro s
    rw [hB, E.apply_symm_apply]
  have hg' := fun g => (hι g).isMarkedEmbedding_boundary.isTangleParam (hb g)
  have hfst : ∀ (g : G) (x : D × ℝ), (Prod.map (ι g) (id : ℝ → ℝ) x).1 ∈ range (ι g) :=
    fun g x => ⟨x.1, rfl⟩
  have hne : ∀ {g g' : G} {x y : D × ℝ},
      Prod.map (ι g) (id : ℝ → ℝ) x = Prod.map (ι g') (id : ℝ → ℝ) y → g = g' := by
    intro g g' x y hxy
    by_contra hgg
    exact disjoint_left.1 (hd g g' hgg) (hfst g x) (hxy ▸ hfst g' y)
  -- the points of the bands of the family
  have hmemB : ∀ q ∈ bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S₁ × ℝ)) B,
      ∃ (g : G) (i : Fin (d g)), ∃ p ∈ bandRect,
        Prod.map (ι g) (id : ℝ → ℝ) (b g i p) = q := by
    rintro q (hq | hq)
    · rw [bandSet_fin_zero] at hq
      exact absurd hq (notMem_empty q)
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨⟨g, i⟩, rfl⟩ := E.symm.surjective k
      exact ⟨g, i, p, hp, by rw [hBs]; rfl⟩
  have hBmem : ∀ (g : G) (i : Fin (d g)), ∀ p ∈ bandRect,
      Prod.map (ι g) (id : ℝ → ℝ) (b g i p) ∈
        bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S₁ × ℝ)) B := by
    intro g i p hp
    refine Or.inr (mem_iUnion.2 ⟨E.symm ⟨g, i⟩, p, hp, ?_⟩)
    rw [hBs]
    rfl
  have hBT : IsTangleParam I (I.boundary S₁) (fun i : Fin 0 => i.elim0) B := by
    refine ⟨⟨isBandFamily_fin_zero _ _, fun k => ?_, fun k p hp => ?_,
      fun k k' p hp p' hp' heq => ?_, fun k p hp => ?_, ?_⟩, fun k t ht s hs => ?_,
      fun k t ht => ?_, fun p hp q hq hpb hqb hcomp hpq => ?_⟩
    · obtain ⟨s, rfl⟩ := E.symm.surjective k
      rw [hBs]
      exact (hg' s.1).1.2.1 s.2
    · obtain ⟨s, rfl⟩ := E.symm.surjective k
      rw [hBs]
      exact (hg' s.1).1.2.2.1 s.2 p hp
    · obtain ⟨⟨g, i⟩, rfl⟩ := E.symm.surjective k
      obtain ⟨⟨g', i'⟩, rfl⟩ := E.symm.surjective k'
      rw [hBs, hBs] at heq
      obtain rfl : g = g' := hne heq
      obtain ⟨rfl, hpp⟩ := (hg' g).1.2.2.2.1 i i' p hp p' hp' heq
      exact ⟨rfl, hpp⟩
    · obtain ⟨s, rfl⟩ := E.symm.surjective k
      rw [hBs]
      exact (hg' s.1).1.2.2.2.2.1 s.2 p hp
    · rw [bandSet_fin_zero]
      exact disjoint_bot_left
    · obtain ⟨s', rfl⟩ := E.symm.surjective k
      rw [hBs]
      exact (hg' s'.1).2.1 s'.2 t ht s hs
    · obtain ⟨s', rfl⟩ := E.symm.surjective k
      rw [hBs]
      exact (hg' s'.1).2.2.1 s'.2 t ht
    · obtain ⟨g, i, x, hx, rfl⟩ := hmemB p hp
      obtain ⟨g', i', x', hx', rfl⟩ := hmemB q hq
      by_cases hgg : g = g'
      · subst hgg
        exact (hg' g).2.2.2 _ (Or.inr (mem_iUnion.2 ⟨i, x, hx, rfl⟩)) _
          (Or.inr (mem_iUnion.2 ⟨i', x', hx', rfl⟩)) hpb hqb hcomp hpq
      · exact absurd hcomp (connectedComponentIn_ne_of_isClopen (hι g).isClopen_range
          (TangleStack.mem_boundary_prod_real_iff.1 hpb)
          (TangleStack.mem_boundary_prod_real_iff.1 hqb) (hfst g _)
          fun hmem => disjoint_left.1 (hd g g' hgg) hmem (hfst g' _))
  have hA := h₀.isMarkedEmbedding_boundary.isTangleParam h
  have hfst₀ : ∀ x : S × ℝ, (Prod.map ι₀ (id : ℝ → ℝ) x).1 ∈ range ι₀ := fun x => ⟨x.1, rfl⟩
  have h' := TangleStack.isTangleParam_append_of_ends hA hBT (by
    rw [TangleStack.bandSystemSet_comp]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, -, rfl⟩ hq
    obtain ⟨g, i, x, -, hx⟩ := hmemB _ hq
    exact disjoint_left.1 (hd₀ g) (hfst₀ p) (hx ▸ hfst g _)) (by
    rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, -, rfl⟩ q hq hpb hqb hcomp
    obtain ⟨g, i, x, -, rfl⟩ := hmemB _ hq
    exact absurd hcomp (connectedComponentIn_ne_of_isClopen h₀.isClopen_range
      (TangleStack.mem_boundary_prod_real_iff.1 hpb)
      (TangleStack.mem_boundary_prod_real_iff.1 hqb) (hfst₀ p)
      fun hmem => disjoint_left.1 (hd₀ g) hmem (hfst g _)))
  obtain ⟨Φ, hΦl, hΦr⟩ : ∃ Φ : Fin (m + M) ≃ Fin m ⊕ Σ g, Fin (d g),
      (∀ k, Φ.symm (Sum.inl k) = Fin.castAdd M k) ∧
        ∀ s, Φ.symm (Sum.inr s) = Fin.natAdd m (E.symm s) :=
    ⟨finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin m)) E), fun _ => rfl,
      fun _ => rfl⟩
  -- the preimages of the bands of the family in the summands
  have hpre₀ : ∀ A : Set (S₁ × ℝ),
      A ⊆ bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S₁ × ℝ)) B →
      Prod.map ι₀ (id : ℝ → ℝ) ⁻¹' A = ∅ := by
    intro A hA'
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨g, i, x, -, hx⟩ := hmemB _ (hA' hp)
    exact disjoint_left.1 (hd₀ g) (hfst₀ p) (hx ▸ hfst g _)
  have hpre : ∀ (g : G) (A : Set (S × ℝ)),
      Prod.map (ι g) (id : ℝ → ℝ) ⁻¹' (Prod.map ι₀ (id : ℝ → ℝ) '' A) = ∅ := by
    intro g A
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨q, -, hq⟩
    exact disjoint_left.1 (hd₀ g) (hfst₀ q) (hq ▸ hfst g p)
  have hendsB : ∀ (τ : Fin M → Bool → L) (l : L),
      bandEnds B τ l ⊆ bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S₁ × ℝ)) B := by
    intro τ l p hp
    obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
    exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)
  have hsplit : ∀ (σ : Fin (m + M) → Bool → L) (l : L),
      bandEnds (Fin.append (fun k => Prod.map ι₀ (id : ℝ → ℝ) ∘ a k) B) σ l =
        Prod.map ι₀ (id : ℝ → ℝ) '' bandEnds a (fun k => σ (Fin.castAdd M k)) l ∪
          bandEnds B (fun k => σ (Fin.natAdd m k)) l := by
    intro σ l
    rw [← TangleStack.bandEnds_comp, ← TangleStack.bandEnds_append, Fin.append_castAdd_natAdd]
  refine ⟨n + 0, m + M, _, _, h', Φ, fun k => ?_, fun g k => ?_, fun σ => ⟨?_, fun g => ?_⟩⟩
  · rw [hΦl, Fin.append_left]
  · rw [hΦr, Fin.append_right, hBs]
  · refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [StatedTangle.boundaryPart_fst]
      simp only [StatedTangle.ofParam_val]
      rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, preimage_union,
        preimage_image_eq _ h₀.injective_prodMap, hpre₀ _ subset_rfl, union_empty]
    · rw [StatedTangle.boundaryPart_snd]
      simp only [StatedTangle.ofParam_val]
      rw [hsplit, preimage_union, preimage_image_eq _ h₀.injective_prodMap,
        hpre₀ _ (hendsB _ l), union_empty]
      simp only [hΦl]
  · refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [StatedTangle.boundaryPart_fst]
      simp only [StatedTangle.ofParam_val]
      rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, preimage_union,
        hpre, empty_union]
      ext x
      constructor
      · intro hx
        obtain ⟨g', i, p, hp, hpx⟩ := hmemB _ hx
        obtain rfl : g' = g := hne hpx
        rw [(hι g').injective_prodMap hpx.symm]
        exact Or.inr (mem_iUnion.2 ⟨i, p, hp, rfl⟩)
      · rintro (hx | hx)
        · rw [bandSet_fin_zero] at hx
          exact absurd hx (notMem_empty x)
        · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
          exact hBmem g i p hp
    · rw [StatedTangle.boundaryPart_snd]
      simp only [StatedTangle.ofParam_val]
      rw [hsplit, preimage_union, hpre, empty_union]
      ext x
      rw [mem_preimage, mem_bandEnds_iff, mem_bandEnds_iff]
      constructor
      · rintro ⟨⟨k, e⟩, hl, s, hs, hx⟩
        obtain ⟨⟨g', i⟩, rfl⟩ := E.symm.surjective k
        rw [hBs] at hx
        obtain rfl : g' = g := hne hx
        refine ⟨(i, e), ?_, s, hs, (hι g').injective_prodMap hx⟩
        rw [hΦr]
        exact hl
      · rintro ⟨⟨i, e⟩, hl, s, hs, rfl⟩
        refine ⟨(E.symm ⟨g, i⟩, e), ?_, s, hs, ?_⟩
        · rw [hΦr] at hl
          exact hl
        · rw [hBs]
          rfl

end Skein
