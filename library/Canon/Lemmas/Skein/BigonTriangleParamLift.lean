/-
Parametrisations of a boundary tangle over an open subset of a surface, and the stated tangles of
the bigon without a point of its right edge read in the bigon.
-/
import Canon.Lemmas.Skein.BigonTriangleExchange
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.TangleIsotopyOpens
import Canon.Lemmas.Skein.TangleParamOpens

/-!
# Parametrisations of a tangle over an open subset

Let `V` be an open subset of a surface `N`.  A parametrisation of a boundary tangle of `N` whose
bands lie over `V` need not take its values in `V × ℝ`: the maps of the closed bands are defined
on the whole plane, and the maps of the bands with ends are only constrained on the rectangle
`[0, 1] × [-1, 1]`.  This file replaces such a parametrisation by one with values in `V × ℝ`
which has the same values on the strips `ℝ × [-1, 1]` and on the rectangle.

For the model triangle `Skein.BigonTriangle.surface`, the strip `[0, 1] × ℝ` without a point of
its right edge, this turns a parametrisation in the strip of a stated tangle of the triangle
into a parametrisation in the triangle, with the same states.

## Main statements

* `Skein.IsTangleParam.exists_thickened_opens`: a parametrisation of a boundary tangle whose
  bands lie over an open subset agrees, on the domains of the bands, with a parametrisation of a
  boundary tangle of the open subset.
* `Skein.BigonTriangle.exists_param_of_incl`: a parametrisation in the strip of a stated tangle
  of the model triangle comes from a parametrisation in the triangle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {V : TopologicalSpace.Opens N}

/-- **Parametrisations over an open subset.**  A parametrisation of a boundary tangle of the
surface `N` whose bands lie over the open subset `V` agrees, on the strips `ℝ × [-1, 1]` of the
closed bands and on the rectangles `[0, 1] × [-1, 1]` of the bands with ends, with a
parametrisation of a boundary tangle of `V`, whose end locus is the part of the end locus in
`V`. -/
theorem IsTangleParam.exists_thickened_opens [Nonempty V] {X : Set N} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → N × ℝ} {a : Fin m → ℝ × ℝ → N × ℝ} (h : IsTangleParam I X c a)
    (hV : ∀ p ∈ bandSystemSet c a, p.1 ∈ V) :
    ∃ (c' : Fin n → ℝ × ℝ → V × ℝ) (a' : Fin m → ℝ × ℝ → V × ℝ),
      IsTangleParam I (Subtype.val ⁻¹' X) c' a' ∧
        (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (((c' i p).1 : N), (c' i p).2) = c i p) ∧
        ∀ j, ∀ p ∈ bandRect, (((a' j p).1 : N), (a' j p).2) = a j p := by
  classical
  -- slightly wider closed bands still lie over the open subset
  have hU : IsOpen {q : N × ℝ | q.1 ∈ V} := V.isOpen.preimage continuous_fst
  obtain ⟨δ, hδ, hδV⟩ := exists_pos_forall_mem_of_isOpen (I := I.prod 𝓘(ℝ, ℝ))
    (F := fun _ => c) (fun i => (h.1.1.1 i).continuous.comp continuous_snd)
    (fun _ _ => h.1.1) hU
    (fun _ _ i s t ht => hV _ (Or.inl ⟨i, s, t, ht, rfl⟩))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hid : ∀ t : ℝ, |t| ≤ 1 → widthClamp δ t = t := fun t ht =>
    widthClamp_of_abs_le hδ (by linarith)
  have hmem : ∀ (i : Fin n) (p : ℝ × ℝ), (c i (p.1, widthClamp δ p.2)).1 ∈ V := fun i p =>
    hδV 0 h0 i p.1 _ (abs_widthClamp_lt hδ p.2)
  -- the clamped closed bands
  have hc₁ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i p => c i (p.1, widthClamp δ p.2) :=
    h.1.1.comp_widthClamp hδ
  have hset : bandSet (fun i (p : ℝ × ℝ) => c i (p.1, widthClamp δ p.2)) = bandSet c := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, by simp only [hid t ht]⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, by simp only [hid t ht]⟩
  have h₁ : IsTangleParam I X (fun i p => c i (p.1, widthClamp δ p.2)) a :=
    h.congr_closed hc₁ hset
  -- a retraction onto the open subset
  let r : N → V := fun x => if hx : x ∈ V then ⟨x, hx⟩ else Classical.arbitrary V
  have hr : ∀ x : N, x ∈ V → ((r x : V) : N) = x := fun x hx => by simp [r, hx]
  have harc : ∀ j, ∀ p ∈ bandRect, (((r (a j p).1 : V) : N), (a j p).2) = a j p :=
    fun j p hp => Prod.ext (hr _ (hV _ (Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)))) rfl
  have h₂ : IsTangleParam I X (fun i p => c i (p.1, widthClamp δ p.2))
      (fun j p => (((r (a j p).1 : V) : N), (a j p).2)) := h₁.congr_arcs harc
  refine ⟨fun i p => (⟨(c i (p.1, widthClamp δ p.2)).1, hmem i p⟩, (c i (p.1, widthClamp δ p.2)).2),
    fun j p => (r (a j p).1, (a j p).2), IsTangleParam.of_thickened_val h₂, fun i p hp => ?_,
    harc⟩
  show c i (p.1, widthClamp δ p.2) = c i p
  rw [hid p.2 (abs_le.2 hp)]

end Opens

namespace BigonTriangle

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface}

/-- **A stated tangle of the model triangle read in the strip.**  A parametrisation in the strip
of a stated tangle of the model triangle agrees, on the strips `ℝ × [-1, 1]` of the closed bands
and on the rectangles `[0, 1] × [-1, 1]` of the bands with ends, with the image of a
parametrisation of the tangle in the triangle, with the same states. -/
theorem exists_param_of_incl
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : incl '' T₁.1.1 = bandSystemSet c a) (hT' : ∀ l, incl '' T₁.1.2 l = bandEnds a σ l) :
    ∃ (c' : Fin n → ℝ × ℝ → surface × ℝ) (a' : Fin m → ℝ × ℝ → surface × ℝ),
      IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) c' a' ∧
        T₁.1 = (bandSystemSet c' a', bandEnds a' σ) ∧
        (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → incl (c' i p) = c i p) ∧
        ∀ j, ∀ p ∈ bandRect, incl (a' j p) = a j p := by
  have hne : Nonempty surface :=
    ⟨toSurface ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), (0 : ℝ))⟩
  have hV : ∀ p ∈ bandSystemSet c a, p.1 ∈ surface := by
    intro p hp
    rw [← hT] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact q.1.2
  obtain ⟨c', a', hpar, hc', ha'⟩ := h.exists_thickened_opens hV
  have hX : (Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) ⁻¹'
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) =
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := by
    ext y
    rw [mem_preimage, mem_boundary_strip_iff, mem_boundary_iff]
  rw [hX] at hpar
  have hB : incl '' bandSystemSet c' a' = bandSystemSet c a := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases hq with ⟨i, s, t, ht, rfl⟩ | hq
      · exact Or.inl ⟨i, s, t, ht, (hc' i (s, t) (abs_le.1 ht)).symm⟩
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact Or.inr (mem_iUnion.2 ⟨j, p, hp, (ha' j p hp).symm⟩)
    · rintro (⟨i, s, t, ht, rfl⟩ | hx)
      · exact ⟨c' i (s, t), Or.inl ⟨i, s, t, ht, rfl⟩, hc' i (s, t) (abs_le.1 ht)⟩
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨a' j p, Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩), ha' j p hp⟩
  have hrect : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl) s hs
    · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have hE : ∀ l, incl '' bandEnds a' σ l = bandEnds a σ l := by
    intro l
    ext x
    constructor
    · rintro ⟨q, ⟨j, s, hs, hq | hq⟩, rfl⟩
      · exact ⟨j, s, hs, Or.inl ⟨hq.1, by
          rw [← hq.2]; exact (ha' j _ (hrect 0 (Or.inl rfl) s hs)).symm⟩⟩
      · exact ⟨j, s, hs, Or.inr ⟨hq.1, by
          rw [← hq.2]; exact (ha' j _ (hrect 1 (Or.inr rfl) s hs)).symm⟩⟩
    · rintro ⟨j, s, hs, hx | hx⟩
      · exact ⟨a' j (0, s), ⟨j, s, hs, Or.inl ⟨hx.1, rfl⟩⟩,
          (ha' j _ (hrect 0 (Or.inl rfl) s hs)).trans hx.2⟩
      · exact ⟨a' j (1, s), ⟨j, s, hs, Or.inr ⟨hx.1, rfl⟩⟩,
          (ha' j _ (hrect 1 (Or.inr rfl) s hs)).trans hx.2⟩
  refine ⟨c', a', hpar, Prod.ext ?_ (funext fun l => ?_), hc', ha'⟩
  · exact incl_injective.image_injective (hT.trans hB.symm)
  · exact incl_injective.image_injective ((hT' l).trans (hE l).symm)

end BigonTriangle

end Skein
