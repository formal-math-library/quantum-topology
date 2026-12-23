import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealArc
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interior and boundary ideal arcs

Every ideal arc is interior or boundary, and none is both. Isotopy of arcs is an equivalence
relation, ambient isotopy implies it, and isotopic arcs have the same ends.
-/

noncomputable section

open scoped Manifold unitInterval Topology
open Set

namespace Port.IdealArc

variable {S : MarkedSurface}

lemma isInterior_or_isBoundary (a : IdealArc S) : a.IsInterior ∨ a.IsBoundary :=
  a.interior_or_boundary.imp (fun h => h.image_subset) fun h => h.image_subset

lemma inner_nonempty (a : IdealArc S) : a.inner.Nonempty :=
  (nonempty_Ioo.2 zero_lt_one).image _

lemma not_isInterior_and_isBoundary (a : IdealArc S) : ¬(a.IsInterior ∧ a.IsBoundary) := by
  rintro ⟨h, h'⟩
  obtain ⟨x, hx⟩ := a.inner_nonempty
  exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h hx) (h' hx)

/-! ### Isotopy -/

/-- Two parametrisations of one open arc differ by a homeomorphism of the parameter interval. -/
lemma exists_reparam {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X} {p q : ℝ → X}
    (hp : ContinuousOn p (Icc 0 1)) (hpi : InjOn p (Ioo 0 1)) (hp₀ : p 0 ∈ M) (hp₁ : p 1 ∈ M)
    (hq : ContinuousOn q (Icc 0 1)) (hqi : InjOn q (Ioo 0 1))
    (hpM : MapsTo p (Ioo 0 1) Mᶜ) (he : p '' Ioo 0 1 = q '' Ioo 0 1) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
      g '' Ioo 0 1 = Ioo 0 1 ∧ InjOn g (Ioo 0 1) ∧
      (g 0 = 0 ∧ g 1 = 1 ∨ g 0 = 1 ∧ g 1 = 0) ∧ ∀ s ∈ Icc (0 : ℝ) 1, p (g s) = q s := by
  classical
  let g₀ : ℝ → ℝ := fun s => Function.invFunOn p (Ioo 0 1) (q s)
  have hex : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, p u = q s :=
    fun s hs => he.symm.subset (mem_image_of_mem q hs)
  have hg : MapsTo g₀ (Ioo 0 1) (Ioo 0 1) := fun s hs => Function.invFunOn_mem (hex s hs)
  have hpg : ∀ s ∈ Ioo (0 : ℝ) 1, p (g₀ s) = q s := fun s hs => Function.invFunOn_eq (hex s hs)
  have hgi : InjOn g₀ (Ioo 0 1) := fun s hs u hu e =>
    hqi hs hu ((hpg s hs).symm.trans ((congrArg p e).trans (hpg u hu)))
  have hgs : SurjOn g₀ (Ioo 0 1) (Ioo 0 1) := fun u hu => by
    obtain ⟨s, hs, hsu⟩ := he.subset (mem_image_of_mem p hu)
    exact ⟨s, hs, hpi (hg hs) hu ((hpg s hs).trans hsu)⟩
  have hgc : ContinuousOn g₀ (Ioo 0 1) := by
    intro s hs
    rw [ContinuousWithinAt, Filter.tendsto_def]
    intro U hU
    obtain ⟨V, hVU, hV, hsV⟩ := mem_nhds_iff.1 hU
    have hK : IsClosed (p '' (Icc 0 1 \ V)) :=
      ((isCompact_Icc.diff hV).image_of_continuousOn (hp.mono sdiff_subset)).isClosed
    have hne : q s ∉ p '' (Icc 0 1 \ V) := by
      rintro ⟨k, ⟨hk, hkV⟩, hks⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hk with rfl | rfl | hk'
      · exact hpM (hg hs) ((hpg s hs).trans hks.symm ▸ hp₀)
      · exact hpM (hg hs) ((hpg s hs).trans hks.symm ▸ hp₁)
      · exact hkV (hpi hk' (hg hs) (hks.trans (hpg s hs).symm) ▸ hsV)
    filter_upwards
      [((hq s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self).preimage_mem_nhdsWithin
      (hK.isOpen_compl.mem_nhds hne), self_mem_nhdsWithin] with u hu hu'
    exact hVU <| by_contra fun h => hu ⟨g₀ u, ⟨Ioo_subset_Icc_self (hg hu'), h⟩, hpg u hu'⟩
  -- with the values `v` at `0` and `w` at `1` the map is continuous on the closed interval
  obtain ⟨v, w, hvw, hc⟩ : ∃ v w : ℝ, (v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0) ∧ ContinuousOn
      (fun s => if s ≤ 0 then v else if 1 ≤ s then w else g₀ s) (Icc 0 1) := by
    have key : ∀ f : ℝ → ℝ, StrictMonoOn f (Ioo 0 1) → MapsTo f (Ioo 0 1) (Ioo 0 1) →
        SurjOn f (Ioo 0 1) (Ioo 0 1) →
        ContinuousOn (fun s => if s ≤ 0 then 0 else if 1 ≤ s then 1 else f s) (Icc 0 1) := by
      intro f hf hfm hfs
      let F : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun s =>
        ⟨if s.1 ≤ 0 then 0 else if 1 ≤ s.1 then 1 else f s.1, by
          split_ifs with h h'
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨zero_le_one, le_rfl⟩
          · exact Ioo_subset_Icc_self (hfm ⟨not_le.1 h, not_le.1 h'⟩)⟩
      have hmono : Monotone F := fun a b hab => by
        have hab' : a.1 ≤ b.1 := hab
        show (if a.1 ≤ 0 then 0 else if 1 ≤ a.1 then 1 else f a.1) ≤
          if b.1 ≤ 0 then 0 else if 1 ≤ b.1 then 1 else f b.1
        split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ <;> try linarith
        · exact (hfm ⟨not_le.1 h₂, not_le.1 h₃⟩).1.le
        · exact (hfm ⟨not_le.1 h₁, not_le.1 h₄⟩).2.le
        · exact hf.monotoneOn ⟨not_le.1 h₁, not_le.1 h₄⟩ ⟨by linarith, by linarith⟩ hab'
      have hsurj : Function.Surjective F := by
        rintro ⟨y, hy⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with rfl | rfl | hy'
        · exact ⟨⟨0, hy⟩, by simp [F]⟩
        · exact ⟨⟨1, hy⟩, by norm_num [F]⟩
        · obtain ⟨s, hs, rfl⟩ := hfs hy'
          exact ⟨⟨s, Ioo_subset_Icc_self hs⟩, Subtype.ext <| by
            simp [F, not_le.2 hs.1, not_le.2 hs.2]⟩
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_subtype_val.comp (hmono.continuous_of_surjective hsurj)
    rcases hgc.strictMonoOn_of_injOn_Ioo zero_lt_one hgi with hm | hm
    · exact ⟨0, 1, .inl ⟨rfl, rfl⟩, key g₀ hm hg hgs⟩
    · have h := key (fun s => 1 - g₀ s)
        (fun a ha b hb hab => by have := hm ha hb hab; linarith)
        (fun s hs => ⟨by linarith [(hg hs).2], by linarith [(hg hs).1]⟩)
        (fun u hu => by
          obtain ⟨s, hs, hsu⟩ := hgs (show 1 - u ∈ Ioo (0 : ℝ) 1 from
            ⟨by linarith [hu.2], by linarith [hu.1]⟩)
          exact ⟨s, hs, by simp [hsu]⟩)
      refine ⟨1, 0, .inr ⟨rfl, rfl⟩, (continuousOn_const (c := (1 : ℝ)).sub h).congr fun s _ => ?_⟩
      simp only [Pi.sub_apply]
      split_ifs <;> ring
  set g : ℝ → ℝ := fun s => if s ≤ 0 then v else if 1 ≤ s then w else g₀ s with hgdef
  have hgg : EqOn g g₀ (Ioo 0 1) := fun s hs => by
    simp [hgdef, not_le.2 hs.1, not_le.2 hs.2]
  have h0 : g 0 = v := if_pos le_rfl
  have h1 : g 1 = w := by simp [hgdef]
  have hm : MapsTo g (Icc 0 1) (Icc 0 1) := fun s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · rw [h0]; rcases hvw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    · rw [h1]; rcases hvw with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
    · exact (hgg hs').symm ▸ Ioo_subset_Icc_self (hg hs')
  refine ⟨g, hc, hm, hgg.image_eq.trans (hgs.image_eq_of_mapsTo hg), hgi.congr hgg.symm,
    by rwa [h0, h1], ?_⟩
  exact EqOn.of_subset_closure (fun s hs => (congrArg p (hgg hs)).trans (hpg s hs))
    (hp.comp hc hm) hq Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset

end Port.IdealArc

end
