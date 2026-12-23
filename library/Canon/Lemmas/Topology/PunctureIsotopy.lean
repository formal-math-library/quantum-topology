/-
Isotopies of the complement of a finite set extend over the set.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Basic

/-!
# Isotopies extend over finitely many punctures

Let `M` be a compact Hausdorff space and `Q` a finite subset each of whose points has arbitrarily
small neighbourhoods that stay preconnected without `Q`, as in a surface.  An isotopy of the
complement of `Q` which starts at the identity, given as a homeomorphism of the cylinder over the
complement that keeps the time, extends by the identity on `Q` to an isotopy of `M`.

## Main results

* `PunctureExtension.exists_isotopy_extending`: the extension.
-/

open Set Filter
open scoped Topology unitInterval

namespace PunctureExtension

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {Q : Set M}

/-- An isotopy of the complement of a finite set, starting at the identity, extends over the set
by the identity. -/
theorem exists_isotopy_extending (hQ : Q.Finite)
    (hsmall : ∀ q ∈ Q, ∀ W ∈ 𝓝 q, ∃ U ∈ 𝓝 q, U ⊆ W ∧ IsPreconnected (U \ Q))
    (F : (I × ↥Qᶜ) ≃ₜ (I × ↥Qᶜ)) (hF : ∀ p, (F p).1 = p.1) (h0 : ∀ x, (F (0, x)).2 = x) :
    ∃ G : I → M ≃ₜ M, Continuous (fun p : I × M => G p.1 p.2) ∧ G 0 = Homeomorph.refl M ∧
      (∀ t, ∀ q ∈ Q, G t q = q) ∧ ∀ t (x : ↥Qᶜ), G t x = (F (t, x)).2 := by
  classical
  let g : I × M → M := fun p => if h : p.2 ∈ Q then p.2 else ((F (p.1, ⟨p.2, h⟩)).2 : M)
  have hgq : ∀ t, ∀ q ∈ Q, g (t, q) = q := fun t q hq => by simp [g, hq]
  have hgx : ∀ t (x : ↥Qᶜ), g (t, (x : M)) = (F (t, x)).2 := fun t x => by
    have hx : (x : M) ∉ Q := x.2
    simp [g, hx]
  have hF' : ∀ t x, F.symm (t, (F (t, x)).2) = (t, x) := fun t x => by
    rw [← show F (t, x) = (t, (F (t, x)).2) from Prod.ext (hF _) rfl, F.symm_apply_apply]
  have hFs : ∀ p, (F.symm p).1 = p.1 := fun p => by
    rw [← hF (F.symm p), F.apply_symm_apply]
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨t₀, x₀⟩ := p
    by_cases hx₀ : x₀ ∈ Q
    · -- at a puncture
      rw [ContinuousAt, hgq t₀ x₀ hx₀]
      intro W₀ hW₀
      have hW₁ : W₀ ∩ (Q \ {x₀})ᶜ ∈ 𝓝 x₀ :=
        inter_mem hW₀ ((hQ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
      obtain ⟨K₀, hK₀, hK₀c, hK₀s⟩ := exists_mem_nhds_isClosed_subset hW₁
      set W : Set M := interior K₀ with hW
      have hcl : closure W ⊆ W₀ ∩ (Q \ {x₀})ᶜ :=
        (closure_minimal interior_subset hK₀c).trans hK₀s
      have hx₀W : x₀ ∈ W := mem_interior_iff_mem_nhds.2 hK₀
      have hfr : frontier W ⊆ Qᶜ := fun y hy hyQ => by
        by_cases hyx : y = x₀
        · exact hy.2 (hyx ▸ (interior_interior (s := K₀)).symm ▸ hx₀W)
        · exact (hcl hy.1).2 ⟨hyQ, hyx⟩
      -- the points ever sent to the frontier
      have hK : IsCompact ((Subtype.val : ↥Qᶜ → M) ⁻¹' frontier W) := by
        refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
        rw [image_preimage_eq_of_subset (Subtype.range_coe ▸ hfr)]
        exact isClosed_frontier.isCompact
      have hC : IsCompact ((fun p : I × ↥Qᶜ => ((F.symm p).2 : M)) ''
          (univ ×ˢ ((Subtype.val : ↥Qᶜ → M) ⁻¹' frontier W))) :=
        (isCompact_univ.prod hK).image (by fun_prop)
      set C := (fun p : I × ↥Qᶜ => ((F.symm p).2 : M)) ''
          (univ ×ˢ ((Subtype.val : ↥Qᶜ → M) ⁻¹' frontier W)) with hCdef
      have hxC : x₀ ∉ C := by
        rintro ⟨p, -, hp⟩
        exact (F.symm p).2.2 ((show ((F.symm p).2 : M) = x₀ from hp).symm ▸ hx₀)
      obtain ⟨U, hU, hUW, hUc⟩ := hsmall x₀ hx₀ (W ∩ Cᶜ)
        (inter_mem (isOpen_interior.mem_nhds hx₀W) (hC.isClosed.isOpen_compl.mem_nhds hxC))
      have hmaps : ∀ t : I, ∀ y ∈ U, g (t, y) ∈ W₀ := by
        intro t y hy
        by_cases hyQ : y ∈ Q
        · rw [hgq t y hyQ]
          exact (hcl (subset_closure (hUW hy).1)).1
        · -- the cylinder over the punctured neighbourhood never meets the frontier
          have hpre : IsPreconnected ((Subtype.val : ↥Qᶜ → M) ⁻¹' U) := by
            rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
              image_preimage_eq_inter_range, Subtype.range_coe, ← Set.sdiff_eq]
            exact hUc
          have himg : IsPreconnected ((fun p : I × ↥Qᶜ => ((F p).2 : M)) ''
              (univ ×ˢ ((Subtype.val : ↥Qᶜ → M) ⁻¹' U))) :=
            (isPreconnected_univ.prod hpre).image _ (by fun_prop)
          have hoff : ∀ p ∈ (univ : Set I) ×ˢ ((Subtype.val : ↥Qᶜ → M) ⁻¹' U),
              ((F p).2 : M) ∉ frontier W := by
            rintro ⟨s, z⟩ ⟨-, hz⟩ hfz
            refine (hUW hz).2 ⟨(s, (F (s, z)).2), ⟨mem_univ _, hfz⟩, ?_⟩
            show ((F.symm (s, (F (s, z)).2)).2 : M) = (z : M)
            rw [hF']
          refine hcl (subset_closure ?_) |>.1
          rw [show g (t, y) = ((F (t, ⟨y, hyQ⟩)).2 : M) from hgx t ⟨y, hyQ⟩]
          refine (himg.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
            (disjoint_compl_right.mono_left subset_closure) ?_ ?_)
              ⟨(t, ⟨y, hyQ⟩), ⟨mem_univ _, hy⟩, rfl⟩
          · rintro _ ⟨p, hp, rfl⟩
            by_contra h
            rw [mem_union, not_or, mem_compl_iff, not_not] at h
            exact hoff p hp ⟨h.2, fun hi => h.1 (interior_subset hi)⟩
          · refine ⟨y, ⟨(0, ⟨y, hyQ⟩), ⟨mem_univ _, hy⟩, ?_⟩, (hUW hy).1⟩
            simp [h0]
      exact mem_map.2 (mem_of_superset (prod_mem_nhds univ_mem hU) fun p hp => hmaps p.1 p.2 hp.2)
    · -- off the punctures
      have hopen : IsOpen (univ ×ˢ Qᶜ : Set (I × M)) := isOpen_univ.prod hQ.isClosed.isOpen_compl
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨mem_univ _, hx₀⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (show Continuous fun p : ↥(univ ×ˢ Qᶜ : Set (I × M)) =>
        ((F (p.1.1, ⟨p.1.2, p.2.2⟩)).2 : M) by fun_prop).congr fun p =>
          (hgx p.1.1 ⟨p.1.2, p.2.2⟩).symm
  have hbij : ∀ t, Function.Bijective fun x => g (t, x) := by
    intro t
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · change g (t, x) = g (t, y) at hxy
      by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
      · rwa [hgq t x hx, hgq t y hy] at hxy
      · rw [hgq t x hx, show g (t, y) = _ from hgx t ⟨y, hy⟩] at hxy
        exact absurd hx (hxy ▸ (F (t, ⟨y, hy⟩)).2.2)
      · rw [hgq t y hy, show g (t, x) = _ from hgx t ⟨x, hx⟩] at hxy
        exact absurd hy (hxy ▸ (F (t, ⟨x, hx⟩)).2.2)
      · rw [show g (t, x) = _ from hgx t ⟨x, hx⟩, show g (t, y) = _ from hgx t ⟨y, hy⟩] at hxy
        have := hF' t ⟨x, hx⟩
        rw [Subtype.ext hxy, hF' t ⟨y, hy⟩] at this
        exact (congrArg (fun p : I × ↥Qᶜ => (p.2 : M)) this).symm
    · by_cases hy : y ∈ Q
      · exact ⟨y, hgq t y hy⟩
      · refine ⟨((F.symm (t, ⟨y, hy⟩)).2 : M), ?_⟩
        show g (t, _) = y
        rw [hgx]
        have h1 : (t, (F.symm (t, ⟨y, hy⟩)).2) = F.symm (t, ⟨y, hy⟩) :=
          Prod.ext (hFs (t, ⟨y, hy⟩)).symm rfl
        rw [h1, F.apply_symm_apply]
  refine ⟨fun t => (show Continuous (Equiv.ofBijective _ (hbij t)) from
    hcont.comp (Continuous.prodMk_right t)).homeoOfEquivCompactToT2, hcont,
    Homeomorph.ext fun x => ?_, fun t q hq => hgq t q hq, fun t x => hgx t x⟩
  show g (0, x) = x
  by_cases hx : x ∈ Q
  · exact hgq 0 x hx
  · rw [show g (0, x) = _ from hgx 0 ⟨x, hx⟩, h0]

end PunctureExtension
