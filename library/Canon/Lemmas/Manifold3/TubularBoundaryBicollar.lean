/-
The bicollar of a sheet of a tubular boundary that the exchange moves off itself.
-/
import Canon.Manifold3.TubularBoundary
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Separation.Hausdorff

/-!
# The bicollar over a separate sheet of a tubular boundary

Let `τ` and `h` be the exchange and the segments of a tubular boundary `D` of a surface
(`Manifold3.IsTubularBoundary`), in a compact Hausdorff space.  If a closed and open part `D₀`
of `D` is moved off itself by `τ`, then `D₀` and `τ D₀` are the two sides of the set `S₀` of the
feet of the points of `D₀`: the segments of `D₀` and of `τ D₀` fit together to a bicollar of
`S₀`.

## Main results

* `Manifold3.TubularBoundary.segment_mem_interior`: the open segments lie in the interior of the
  neighbourhood.
* `Manifold3.TubularBoundary.exists_bicollar`: the bicollar of `S₀`.
-/

open Set Topology unitInterval

namespace Manifold3.TubularBoundary

variable {M : Type*} [TopologicalSpace M] {D : Set M} {τ : D → D} {h : D × unitInterval → M}

/-- The points of a segment other than its end in the frontier `D` lie in the interior of the
neighbourhood swept out by the segments. -/
theorem segment_mem_interior (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hfr : frontier (range h) = D) (x : D) {t : unitInterval} (ht : t ≠ 1) :
    h (x, t) ∈ interior (range h) := by
  by_contra hn
  have hD : h (x, t) ∈ D := by
    have h2 : h (x, t) ∈ frontier (range h) := ⟨subset_closure (mem_range_self _), hn⟩
    rwa [hfr] at h2
  exact ht ((hinj x ⟨_, hD⟩ t 1).1 (h1 ⟨_, hD⟩).symm).1

/-- The feet of the segments lie in the interior of the neighbourhood swept out by the
segments. -/
theorem range_foot_subset_interior (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hfr : frontier (range h) = D) : range (fun x => h (x, 0)) ⊆ interior (range h) := by
  rintro _ ⟨x, rfl⟩
  exact segment_mem_interior h1 hinj hfr x zero_ne_one

/-- **The bicollar over a separate sheet.**  Let `D₀` be a closed and open part of the tubular
boundary `D` that the exchange `τ` moves off itself, and let `S₀` be the set of the feet
`h (x, 0)` of its points.  Then `S₀` has a bicollar in `M`: an embedding `H` of `S₀ × [-1, 1]`
onto a neighbourhood of `S₀` with `H (x, 0) = x`, whose two ends over the foot of a point `x` of
`D₀` are `x` and `τ x`. -/
theorem exists_bicollar [T2Space M] [CompactSpace M] (hD : IsClosed D) (hτ : Continuous τ)
    (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h) (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hn : range (fun x => h (x, 0)) ⊆ interior (range h))
    {D₀ : Set D} (hD₀ : IsClopen D₀) (hdisj : ∀ x ∈ D₀, τ x ∉ D₀) :
    ∃ H : ↥((fun x => h (x, 0)) '' D₀) × Icc (-1 : ℝ) 1 → M, IsEmbedding H ∧
      (∀ (x : ↥((fun x => h (x, 0)) '' D₀)) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → H (x, t) = x) ∧
      range H ∈ 𝓝ˢ ((fun x => h (x, 0)) '' D₀) ∧
      ∀ (x : D) (hx : x ∈ D₀),
        H (⟨h (x, 0), mem_image_of_mem _ hx⟩, ⟨1, by norm_num⟩) = x ∧
          H (⟨h (x, 0), mem_image_of_mem _ hx⟩, ⟨-1, by norm_num⟩) = τ x := by
  classical
  -- the exchange is an involution, and a point and its exchange have the same foot
  have hfoot : ∀ x, h (τ x, 0) = h (x, 0) := fun x =>
    ((hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
  have hττ : ∀ x, τ (τ x) = x := fun x => by
    rcases ((hinj (τ x) x 0 0).1 (hfoot x)).2 with h2 | ⟨-, h2⟩
    · exact absurd h2 (hfix x)
    · exact h2.symm
  -- the foot map is a homeomorphism of `D₀` onto the set `S₀` of its feet
  have hinjOn : InjOn (fun x => h (x, 0)) D₀ := fun x hx y hy hxy => by
    rcases ((hinj x y 0 0).1 hxy).2 with h2 | ⟨-, h2⟩
    · exact h2
    · exact absurd (h2 ▸ hy) (hdisj x hx)
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  have : CompactSpace D₀ := isCompact_iff_compactSpace.mp hD₀.isClosed.isCompact
  have hq : Continuous fun x : D => h (x, 0) := hh.comp (Continuous.prodMk_left 0)
  let e : D₀ ≃ ((fun x => h (x, 0)) '' D₀) := Equiv.Set.imageOfInjOn _ _ hinjOn
  have he : Continuous e := (hq.comp continuous_subtype_val).subtype_mk _
  let E : D₀ ≃ₜ ((fun x => h (x, 0)) '' D₀) := he.homeoOfEquivCompactToT2
  -- the point of `D₀` over a point of `S₀`
  let ρ : ((fun x => h (x, 0)) '' D₀) → D := fun x => (E.symm x : D)
  have hρ : Continuous ρ := continuous_subtype_val.comp E.symm.continuous
  have hρmem : ∀ x, ρ x ∈ D₀ := fun x => (E.symm x).2
  have hρfoot : ∀ x, h (ρ x, 0) = x := fun x => congrArg Subtype.val (E.apply_symm_apply x)
  have hρ' : ∀ (x : D) (hx : x ∈ D₀), ρ ⟨h (x, 0), mem_image_of_mem _ hx⟩ = x := fun x hx =>
    congrArg Subtype.val (E.symm_apply_apply ⟨x, hx⟩)
  -- the bicollar: the segment of `ρ x` on the positive side, of `τ (ρ x)` on the negative side
  let p : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hp : Continuous p := continuous_projIcc
  have hp0 : p 0 = 0 := projIcc_left _
  have hpmem : ∀ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1), p a = ⟨a, ha⟩ := fun a ha =>
    projIcc_of_mem _ ha
  let H : ((fun x => h (x, 0)) '' D₀) × Icc (-1 : ℝ) 1 → M := fun y =>
    if (0 : ℝ) ≤ y.2 then h (ρ y.1, p y.2) else h (τ (ρ y.1), p (-y.2))
  have hHpos : ∀ y : ((fun x => h (x, 0)) '' D₀) × Icc (-1 : ℝ) 1, (0 : ℝ) ≤ y.2 →
      H y = h (ρ y.1, p y.2) := fun y hy => if_pos hy
  have hHneg : ∀ y : ((fun x => h (x, 0)) '' D₀) × Icc (-1 : ℝ) 1, ¬ (0 : ℝ) ≤ y.2 →
      H y = h (τ (ρ y.1), p (-y.2)) := fun y hy => if_neg hy
  have hH : Continuous H := by
    have ht : Continuous fun y : ((fun x => h (x, 0)) '' D₀) × Icc (-1 : ℝ) 1 => (y.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le (hh.comp ((hρ.comp continuous_fst).prodMk (hp.comp ht)))
      (hh.comp (((hτ.comp hρ).comp continuous_fst).prodMk (hp.comp ht.neg))) continuous_const ht
      fun y hy => ?_
    rw [← hy, neg_zero, hp0, hfoot]
  -- two segments meet only as `hinj` says
  have key : ∀ (d d' : D) (a b : ℝ), a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      h (d, p a) = h (d', p b) → a = b ∧ (d = d' ∨ (a = 0 ∧ d' = τ d)) := by
    intro d d' a b ha hb hab
    rw [hpmem a ha, hpmem b hb] at hab
    obtain ⟨h2, h3⟩ := (hinj _ _ _ _).1 hab
    refine ⟨congrArg Subtype.val h2, h3.imp_right fun h4 => ⟨congrArg Subtype.val h4.1, h4.2⟩⟩
  have hρinj : ∀ x x', ρ x = ρ x' → x = x' := fun x x' hxx' =>
    Subtype.ext (by rw [← hρfoot x, ← hρfoot x', hxx'])
  have hHinj : Function.Injective H := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ hxx'
    have hposmem : ∀ s : Icc (-1 : ℝ) 1, (0 : ℝ) ≤ s → (s : ℝ) ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨hs, s.2.2⟩
    have hnegmem : ∀ s : Icc (-1 : ℝ) 1, ¬ (0 : ℝ) ≤ s → -(s : ℝ) ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨by linarith, by linarith [s.2.1]⟩
    by_cases ht : (0 : ℝ) ≤ t <;> by_cases ht' : (0 : ℝ) ≤ t'
    · rw [hHpos _ ht, hHpos _ ht'] at hxx'
      obtain ⟨h2, h3 | ⟨-, h3⟩⟩ := key _ _ _ _ (hposmem t ht) (hposmem t' ht') hxx'
      · exact Prod.ext (hρinj _ _ h3) (Subtype.ext h2)
      · exact absurd (h3 ▸ hρmem x') (hdisj _ (hρmem x))
    · rw [hHpos _ ht, hHneg _ ht'] at hxx'
      obtain ⟨h2, h3 | ⟨h3, -⟩⟩ := key _ _ _ _ (hposmem t ht) (hnegmem t' ht') hxx'
      · exact absurd (h3 ▸ hρmem x) (hdisj _ (hρmem x'))
      · exact absurd (by linarith) ht'
    · rw [hHneg _ ht, hHpos _ ht'] at hxx'
      obtain ⟨h2, h3 | ⟨h3, -⟩⟩ := key _ _ _ _ (hnegmem t ht) (hposmem t' ht') hxx'
      · exact absurd (h3 ▸ hρmem x') (hdisj _ (hρmem x))
      · exact absurd (by linarith) ht
    · rw [hHneg _ ht, hHneg _ ht'] at hxx'
      obtain ⟨h2, h3 | ⟨h3, -⟩⟩ := key _ _ _ _ (hnegmem t ht) (hnegmem t' ht') hxx'
      · have h4 : ρ x = ρ x' := by rw [← hττ (ρ x), ← hττ (ρ x'), h3]
        exact Prod.ext (hρinj _ _ h4) (Subtype.ext (neg_injective h2))
      · exact absurd (by linarith) ht
  have : CompactSpace ((fun x => h (x, 0)) '' D₀) :=
    isCompact_iff_compactSpace.mp (hD₀.isClosed.isCompact.image hq)
  refine ⟨H, (hH.isClosedEmbedding hHinj).isEmbedding, fun x t ht => ?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [hHpos _ ht.ge]
    simp only [ht]
    rw [hp0, hρfoot]
  · -- the image contains the open set of the points of the segments of `D₀` and `τ D₀`
    have hC : IsClosed (h '' ((D₀ ∪ τ ⁻¹' D₀)ᶜ ×ˢ (univ : Set unitInterval))) :=
      hcl _ ((hD₀.isOpen.union (hD₀.isOpen.preimage hτ)).isClosed_compl.prod isClosed_univ)
    refine mem_nhdsSet_iff_exists.2 ⟨interior (range h) \ h '' ((D₀ ∪ τ ⁻¹' D₀)ᶜ ×ˢ univ),
      isOpen_interior.sdiff hC, ?_, ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      refine ⟨hn (mem_range_self d), ?_⟩
      rintro ⟨⟨y, t⟩, ⟨hy, -⟩, hyt⟩
      rcases ((hinj d y 0 t).1 hyt.symm).2 with h2 | ⟨-, h2⟩
      · exact hy (Or.inl (h2 ▸ hd))
      · exact hy (Or.inr (by rw [mem_preimage, h2, hττ]; exact hd))
    · rintro m ⟨hm, hm'⟩
      obtain ⟨⟨y, t⟩, rfl⟩ := interior_subset hm
      have hy : y ∈ D₀ ∪ τ ⁻¹' D₀ := by
        by_contra hy
        exact hm' ⟨(y, t), ⟨hy, mem_univ _⟩, rfl⟩
      rcases hy with hy | hy
      · refine ⟨(⟨h (y, 0), mem_image_of_mem _ hy⟩, ⟨t, by linarith [t.2.1], t.2.2⟩), ?_⟩
        rw [hHpos _ t.2.1, hρ' y hy, hpmem _ t.2]
      · by_cases ht : (t : ℝ) = 0
        · refine ⟨(⟨h (τ y, 0), mem_image_of_mem _ hy⟩, ⟨0, by norm_num⟩), ?_⟩
          rw [hHpos _ le_rfl, hρ' (τ y) hy, hp0, hfoot]
          exact congrArg (fun s => h (y, s)) (Subtype.ext ht.symm)
        · have ht0 : ¬ (0 : ℝ) ≤ -(t : ℝ) := fun h0 => ht (le_antisymm (by linarith) t.2.1)
          refine ⟨(⟨h (τ y, 0), mem_image_of_mem _ hy⟩,
            ⟨-t, by linarith [t.2.2], by linarith [t.2.1]⟩), ?_⟩
          rw [hHneg _ ht0, hρ' (τ y) hy, hττ]
          simp only [neg_neg]
          rw [hpmem _ t.2]
  · rw [hHpos _ zero_le_one, hρ' x hx]
    simp only
    rw [hpmem 1 ⟨zero_le_one, le_rfl⟩]
    exact h1 x
  · have h0 : ¬ (0 : ℝ) ≤ (-1 : ℝ) := by norm_num
    rw [hHneg _ h0, hρ' x hx]
    simp only [neg_neg]
    rw [hpmem 1 ⟨zero_le_one, le_rfl⟩]
    exact h1 (τ x)

end Manifold3.TubularBoundary
