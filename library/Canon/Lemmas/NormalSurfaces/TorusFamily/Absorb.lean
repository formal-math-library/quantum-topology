/-
A band absorbed in a collar.
-/
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# A band absorbed in a collar

Two compact parts `K × [0, 1]` and `K × [1, 2]` of a band attached to a compact set `F` at
`K × {0}` alone: the second is absorbed by halving the heights.  So attaching a band to a space
with a collar changes it only by a homeomorphism, and so does removing the lower half of a collar.

## Main results

* `NormalSurfaces.TorusFamily.exists_homeomorph_union_image`: the absorption.
* `NormalSurfaces.TorusFamily.exists_homeomorph_sdiff_halfBand`: half a band removed.
-/

open Set Function Topology

namespace NormalSurfaces.TorusFamily

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K : Type*} [TopologicalSpace K]
  [CompactSpace K]

omit [T2Space X] in
/-- A closed band over a compact space has compact images. -/
theorem isCompact_image_band {e : K × ℝ → X} (hc : Continuous e) (a b : ℝ) :
    IsCompact (e '' {p | p.2 ∈ Icc a b}) := by
  rw [show {p : K × ℝ | p.2 ∈ Icc a b} = univ ×ˢ Icc a b by ext; simp]
  exact (isCompact_univ.prod isCompact_Icc).image hc

/-- **Absorption**: a band attached at its bottom to a compact set, carried onto its lower half
by a homeomorphism that fixes the set and halves the heights. -/
theorem exists_homeomorph_union_image_halved {F : Set X} (hF : IsCompact F) {e : K × ℝ → X}
    (hc : Continuous e) (hi : InjOn e {p | p.2 ∈ Icc (0 : ℝ) 2})
    (hFe : ∀ p : K × ℝ, p.2 ∈ Icc (0 : ℝ) 2 → (e p ∈ F ↔ p.2 = 0)) :
    ∃ h : ↥(F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 2}) ≃ₜ ↥(F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 1}),
      (∀ x : ↥(F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 2}), (x : X) ∈ F → (h x : X) = x) ∧
        ∀ x : ↥(F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 2}), ∀ p : K × ℝ, p.2 ∈ Icc (0 : ℝ) 2 →
          (x : X) = e p → (h x : X) = e (p.1, p.2 / 2) := by
  let A : Set (K × ℝ) := {p | p.2 ∈ Icc (0 : ℝ) 2}
  have : CompactSpace A := isCompact_iff_compactSpace.1 <| by
    rw [show A = univ ×ˢ Icc (0 : ℝ) 2 by ext; simp [A]]
    exact isCompact_univ.prod isCompact_Icc
  let ea : A → X := A.domRestrict e
  have hei : Injective ea := injOn_iff_injective.1 hi
  let g : X → X := extend ea (fun p => e (p.1.1, p.1.2 / 2)) id
  have hge : ∀ p ∈ A, g (e p) = e (p.1, p.2 / 2) := fun p hp => hei.extend_apply _ _ ⟨p, hp⟩
  have hgF : ∀ x ∈ F, g x = x := fun x hx => by
    by_cases hx' : ∃ p, ea p = x
    · obtain ⟨⟨p, hp⟩, rfl⟩ := hx'
      have h0 : p.2 = 0 := (hFe p hp).1 hx
      exact (hge p hp).trans (congrArg e (Prod.ext rfl (by simp [h0])))
    · exact extend_apply' _ _ _ hx'
  have hhalf : ∀ p ∈ A, (p.1, p.2 / 2) ∈ A := fun p hp =>
    ⟨by linarith [hp.1], by linarith [hp.1, hp.2]⟩
  have hge' : ContinuousOn g (e '' A) := by
    have hce : IsClosedEmbedding ea :=
      (hc.comp continuous_subtype_val).isClosedEmbedding hei
    have hr : e '' A = range ea := (range_domRestrict e A).symm
    rw [hr, continuousOn_iff_continuous_domRestrict]
    refine hce.isEmbedding.toHomeomorph.comp_continuous_iff'.1 ?_
    refine (hc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).div_const 2))).congr fun p => ?_
    exact ((hge p.1 p.2).symm : _)
  have hcont : ContinuousOn g (F ∪ e '' A) :=
    (continuousOn_id.congr hgF).union_of_isClosed hge' hF.isClosed
      (isCompact_image_band hc 0 2).isClosed
  have hmaps : MapsTo g (F ∪ e '' A) (F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 1}) := by
    rintro _ (hx | ⟨p, hp, rfl⟩)
    · exact .inl ((hgF _ hx).symm ▸ hx)
    · exact .inr ⟨_, ⟨by linarith [hp.1], by linarith [hp.2]⟩, (hge p hp).symm⟩
  have hinj : InjOn g (F ∪ e '' A) := by
    have key : ∀ x ∈ F, ∀ p ∈ A, g x = g (e p) → x = e p := fun x hx p hp he => by
      rw [hgF x hx, hge p hp] at he
      have h0 : p.2 / 2 = 0 := (hFe _ (hhalf p hp)).1 (he ▸ hx)
      rw [he]
      exact congrArg e (Prod.ext rfl (by simp only; linarith))
    rintro x hx y hy he
    rcases hx with hx | ⟨p, hp, rfl⟩ <;> rcases hy with hy | ⟨q, hq, rfl⟩
    · rwa [hgF x hx, hgF y hy] at he
    · exact key x hx q hq he
    · exact (key y hy p hp he.symm).symm
    · rw [hge p hp, hge q hq] at he
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hi (hhalf p hp) (hhalf q hq) he)
      exact congrArg e (Prod.ext h1 (by linarith))
  have hsurj : SurjOn g (F ∪ e '' A) (F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 1}) := by
    rintro _ (hy | ⟨p, hp, rfl⟩)
    · exact ⟨_, .inl hy, hgF _ hy⟩
    · have hp2 : ((p.1, 2 * p.2) : K × ℝ) ∈ A := ⟨by linarith [hp.1], by linarith [hp.2]⟩
      exact ⟨_, .inr ⟨_, hp2, rfl⟩, (hge _ hp2).trans (congrArg e (Prod.ext rfl (by simp)))⟩
  have : CompactSpace ↥(F ∪ e '' A) :=
    isCompact_iff_compactSpace.1 (hF.union (isCompact_image_band hc 0 2))
  have hb : Bijective (MapsTo.restrict g _ _ hmaps) :=
    ⟨fun x y he => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val he)),
      fun y => let ⟨x, hx, he⟩ := hsurj y.2; ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
  exact ⟨(show Continuous (Equiv.ofBijective _ hb) from
    hcont.mapsToRestrict hmaps).homeoOfEquivCompactToT2, fun x hx => hgF x hx,
    fun x p hp hxp => (congrArg g hxp).trans (hge p hp)⟩

/-- Absorption, without the heights. -/
theorem exists_homeomorph_union_image {F : Set X} (hF : IsCompact F) {e : K × ℝ → X}
    (hc : Continuous e) (hi : InjOn e {p | p.2 ∈ Icc (0 : ℝ) 2})
    (hFe : ∀ p : K × ℝ, p.2 ∈ Icc (0 : ℝ) 2 → (e p ∈ F ↔ p.2 = 0)) :
    ∃ h : ↥(F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 2}) ≃ₜ ↥(F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 1}),
      ∀ x : ↥(F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 2}), (x : X) ∈ F → (h x : X) = x :=
  let ⟨h, hh, _⟩ := exists_homeomorph_union_image_halved hF hc hi hFe
  ⟨h, hh⟩

/-- **Half a band removed**: a compact set containing the upper half of a band and missing the
rest of it is carried onto the set without the band by a homeomorphism that fixes the part off
the band of width two. -/
theorem exists_homeomorph_sdiff_halfBand {A : Set X} (hA : IsCompact A) {d : K × ℝ → X}
    (hd : IsOpenEmbedding d) (hAd : ∀ p : K × ℝ, p.2 ∈ Icc (-2 : ℝ) 2 → (d p ∈ A ↔ 0 ≤ p.2)) :
    ∃ h : ↥A ≃ₜ ↥(A \ d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}),
      ∀ x : ↥A, (x : X) ∉ d '' {p | p.2 ∈ Ioo (-2 : ℝ) 2} → (h x : X) = x := by
  let F : Set X := A \ d '' {p | p.2 ∈ Ioo (-2 : ℝ) 2}
  have hF : IsCompact F := hA.diff (hd.isOpenMap _ (isOpen_Ioo.preimage continuous_snd))
  let e : K × ℝ → X := fun p => d (p.1, 2 - p.2)
  have he : Continuous e := hd.continuous.comp (by fun_prop)
  have hi : Injective e := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective h)
    exact Prod.ext h1 (by linarith)
  have hmem : ∀ p : K × ℝ, p.2 ∈ Icc (0 : ℝ) 2 → (e p ∈ F ↔ p.2 = 0) := fun p hp => by
    refine ⟨fun h => by_contra fun hne => h.2 ⟨_, ?_, rfl⟩, fun h0 => ⟨(hAd _ ?_).2 ?_, ?_⟩⟩
    · exact ⟨by linarith [hp.2], by linarith [hp.1.lt_of_ne' hne]⟩
    · constructor <;> linarith [hp.1, hp.2]
    · show 0 ≤ 2 - p.2
      linarith [hp.2]
    · rintro ⟨q, hq, hqe⟩
      rw [hd.injective hqe] at hq
      linarith [hq.2, h0]
  obtain ⟨h, hh⟩ := exists_homeomorph_union_image hF he hi.injOn hmem
  have hA' : A = F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 2} := by
    refine subset_antisymm (fun x hx => ?_) (union_subset sdiff_subset ?_)
    · by_cases hxd : x ∈ d '' {p | p.2 ∈ Ioo (-2 : ℝ) 2}
      · obtain ⟨p, hp, rfl⟩ := hxd
        have h0 : 0 ≤ p.2 := (hAd p (Ioo_subset_Icc_self hp)).1 hx
        exact .inr ⟨(p.1, 2 - p.2), ⟨by linarith [hp.2], by linarith⟩, by simp [e]⟩
      · exact .inl ⟨hx, hxd⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hAd _ ⟨by linarith [hp.2], by linarith [hp.1]⟩).2 (by simp only; linarith [hp.2])
  have hA'' : A \ d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} = F ∪ e '' {p | p.2 ∈ Icc (0 : ℝ) 1} := by
    refine subset_antisymm (fun x hx => ?_) (union_subset ?_ ?_)
    · rcases hA'.le hx.1 with hxF | ⟨p, hp, rfl⟩
      · exact .inl hxF
      · refine .inr ⟨p, ⟨hp.1, ?_⟩, rfl⟩
        by_contra hlt
        exact hx.2 ⟨_, ⟨by linarith [hp.2], by linarith⟩, rfl⟩
    · exact fun x hx => ⟨hx.1, fun ⟨p, hp, hpx⟩ =>
        hx.2 ⟨p, ⟨by linarith [hp.1], by linarith [hp.2]⟩, hpx⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(hAd _ ⟨by linarith [hp.2], by linarith [hp.1]⟩).2 (by simp only; linarith [hp.2]),
        fun ⟨q, hq, hqe⟩ => ?_⟩
      rw [hd.injective hqe] at hq
      linarith [hq.2, hp.2]
  refine ⟨((Homeomorph.setCongr hA').trans h).trans (Homeomorph.setCongr hA''.symm),
    fun x hx => ?_⟩
  exact hh _ ⟨x.2, hx⟩

end NormalSurfaces.TorusFamily
