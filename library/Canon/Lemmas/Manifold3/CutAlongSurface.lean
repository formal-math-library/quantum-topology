/-
General properties of a manifold cut along a surface.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Double
import Canon.Manifold3.CutAlongSurface
import Mathlib.Topology.Homotopy.Lifting

/-!
# Properties of a manifold cut along a surface

Let `π : X → M` exhibit `X` as `M` cut along a closed subset `S` of a Hausdorff space.

## Main results

* `Manifold3.IsCutAlongSurface.of_homeomorph`: cutting commutes with homeomorphisms of `M`.
* `Manifold3.IsCutAlongSurface.nonempty_homeomorph_compl`: off the surface nothing is changed.
* `Manifold3.IsCutAlongSurface.dense_compl_preimage`: the unchanged part is dense.
* `Manifold3.IsCutAlongSurface.boundary_eq`: the boundary consists of the part over the surface
  and the part over the boundary of `M`.
* `Manifold3.IsCutAlongSurface.isCoveringMap_preimage`: over the surface `π` is a double covering.
-/

open Set Filter Topology TopManifold

namespace Manifold3.IsCutAlongSurface

variable {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {S : Set M} {π : X → M}

/-- A cutting map followed by a homeomorphism cuts along the image surface. -/
theorem of_homeomorph (e : M ≃ₜ N) {T : Set N} (h : IsCutAlongSurface (e ⁻¹' T) π) :
    IsCutAlongSurface T (e ∘ π) := by
  obtain ⟨hK, hX, hc, hs, hinj, hb, htwo, hloc⟩ := h
  refine ⟨hK, hX, e.continuous.comp hc, e.surjective.comp hs,
    fun x hx y hy hxy => hinj hx hy (e.injective hxy), hb, fun y hy => ?_, fun x => ?_⟩
  · have hpre : (e ∘ π) ⁻¹' {y} = π ⁻¹' {e.symm y} := by
      ext x
      simp [e.eq_symm_apply]
    rw [hpre]
    exact htwo _ (by simpa using hy)
  · obtain ⟨U, hU, hUi⟩ := hloc x
    exact ⟨U, hU, fun a ha b hb hab => hUi ha hb (e.injective hab)⟩

/-- A cut manifold is unchanged off the surface. -/
theorem nonempty_homeomorph_compl [T2Space M] (hπ : IsCutAlongSurface S π) :
    ∃ e : ↥(π ⁻¹' Sᶜ) ≃ₜ ↥Sᶜ, ∀ x, (e x : M) = π x := by
  obtain ⟨hK, -, hc, hs, hinj, -, -, -⟩ := hπ
  have h : IsHomeomorph (Sᶜ.restrictPreimage π) := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hc.restrictPreimage,
      hc.isClosedMap.restrictPreimage _, fun x y hxy => Subtype.ext (hinj x.2 y.2
        (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨x, hx⟩ := hs y
    exact ⟨⟨x, show π x ∈ Sᶜ from hx ▸ y.2⟩, Subtype.ext hx⟩
  exact ⟨h.homeomorph _, fun _ => rfl⟩

/-- The unchanged part of a cut manifold is dense, so a cut manifold completes the complement. -/
theorem dense_compl_preimage (hπ : IsCutAlongSurface S π) : Dense (π ⁻¹' S)ᶜ := by
  obtain ⟨-, hX, -, -, -, hb, -, -⟩ := hπ
  exact (dense_compl_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).mono
    (compl_subset_compl.2 hb)

/-- The boundary of a cut manifold is the part over the surface together with the parabolic
locus, the part over the boundary of the manifold. -/
theorem boundary_eq [T2Space M] (hS : IsClosed S) (hπ : IsCutAlongSurface S π) :
    boundary 3 X = π ⁻¹' S ∪ π ⁻¹' boundary 3 M := by
  obtain ⟨e, he⟩ := nonempty_homeomorph_compl hπ
  obtain ⟨-, -, hc, -, -, hb, -, -⟩ := hπ
  ext x
  by_cases hx : π x ∈ S
  · exact iff_of_true (hb hx) (Or.inl hx)
  · have h := Set.ext_iff.1 (preimage_boundary (n := 3) e) ⟨x, hx⟩
    rw [mem_preimage, boundary_subtype_of_isOpen hS.isOpen_compl, mem_preimage, he,
      boundary_subtype_of_isOpen (hS.isOpen_compl.preimage hc), mem_preimage] at h
    rw [mem_union, mem_preimage, mem_preimage, or_iff_right hx]
    exact h.symm

/-- Over a closed surface a cut manifold is a double covering: these are the two sides. -/
theorem isCoveringMap_preimage [T2Space M] (hS : IsClosed S) (hπ : IsCutAlongSurface S π) :
    IsCoveringMap (S.restrictPreimage π) := by
  obtain ⟨hcpt, hX, hcont, -, -, -, htwo, hloc⟩ := hπ
  have : T2Space X := hX.2.1
  have : CompactSpace (π ⁻¹' S) := isCompact_iff_compactSpace.1 (hS.preimage hcont).isCompact
  have hg : Continuous (S.restrictPreimage π) := hcont.restrictPreimage
  have hopen : IsOpenMap (S.restrictPreimage π) := by
    intro W hW
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hxW, rfl⟩
    obtain ⟨x', hne, hpair⟩ : ∃ x' : π ⁻¹' S, x' ≠ x ∧
        ∀ z : π ⁻¹' S, π z = π x → z = x ∨ z = x' := by
      obtain ⟨a, b, hab, hpre⟩ := Set.ncard_eq_two.1 (htwo _ x.2)
      have hS' : ∀ z ∈ π ⁻¹' {π x}, z ∈ π ⁻¹' S := fun z (hz : π z = π x) => by
        rw [mem_preimage, hz]; exact x.2
      rcases (hpre ▸ (show (x : X) ∈ π ⁻¹' {π x} from rfl) : (x : X) ∈ ({a, b} : Set X))
        with hxa | hxb
      · refine ⟨⟨b, hS' b (hpre ▸ Or.inr rfl)⟩, fun h => hab ?_, fun z hz => ?_⟩
        · rw [← hxa]; exact (congrArg Subtype.val h).symm
        · rcases (hpre ▸ (show (z : X) ∈ π ⁻¹' {π x} from hz) : (z : X) ∈ ({a, b} : Set X))
            with h | h
          exacts [Or.inl (Subtype.ext (h.trans hxa.symm)), Or.inr (Subtype.ext h)]
      · have hxb : (x : X) = b := hxb
        refine ⟨⟨a, hS' a (hpre ▸ Or.inl rfl)⟩, fun h => hab ?_, fun z hz => ?_⟩
        · rw [← hxb]; exact congrArg Subtype.val h
        · rcases (hpre ▸ (show (z : X) ∈ π ⁻¹' {π x} from hz) : (z : X) ∈ ({a, b} : Set X))
            with h | h
          exacts [Or.inr (Subtype.ext h), Or.inl (Subtype.ext (h.trans hxb.symm))]
    obtain ⟨U', hU', hinj'⟩ := hloc x'
    obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation hne.symm
    let W₁ : Set (π ⁻¹' S) := W ∩ A
    let W₂ : Set (π ⁻¹' S) := interior (Subtype.val ⁻¹' U') ∩ B
    have hW₁ : IsOpen W₁ := hW.inter hA
    have hW₂ : IsOpen W₂ := isOpen_interior.inter hB
    have hx₂ : x' ∈ W₂ := ⟨mem_interior_iff_mem_nhds.2
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU'), hxB⟩
    have hcl : IsClosed (S.restrictPreimage π '' (W₁ ∪ W₂)ᶜ) :=
      ((hW₁.union hW₂).isClosed_compl.isCompact.image hg).isClosed
    refine Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds ?_) fun y hy => ?_
    · rintro ⟨z, hz, hzx⟩
      refine hz ?_
      rcases hpair z (congrArg Subtype.val hzx) with rfl | rfl
      exacts [Or.inl ⟨hxW, hxA⟩, Or.inr hx₂]
    · obtain ⟨a, b, hab, hpre⟩ := Set.ncard_eq_two.1 (htwo _ y.2)
      have hmem : ∀ z ∈ π ⁻¹' {(y : M)}, ∃ z' : π ⁻¹' S, (z' : X) = z ∧
          S.restrictPreimage π z' = y ∧ z' ∈ W₁ ∪ W₂ := fun z (hz : π z = y) => by
        refine ⟨⟨z, show π z ∈ S from hz ▸ y.2⟩, rfl, Subtype.ext hz, ?_⟩
        by_contra h
        exact hy ⟨_, h, Subtype.ext hz⟩
      obtain ⟨a', ha', hay, haW⟩ := hmem a (hpre ▸ Or.inl rfl)
      obtain ⟨b', hb', hby, hbW⟩ := hmem b (hpre ▸ Or.inr rfl)
      rcases haW with haW | haW
      · exact ⟨a', haW.1, hay⟩
      rcases hbW with hbW | hbW
      · exact ⟨b', hbW.1, hby⟩
      refine absurd ?_ hab
      rw [← ha', ← hb']
      exact hinj' (mem_preimage.1 (interior_subset (s := Subtype.val ⁻¹' U') haW.1))
        (mem_preimage.1 (interior_subset (s := Subtype.val ⁻¹' U') hbW.1))
        (congrArg Subtype.val (hay.trans hby.symm))
  have hlh : IsLocalHomeomorph (S.restrictPreimage π) := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro x
    obtain ⟨U, hU, hinj⟩ := hloc x
    refine ⟨interior (Subtype.val ⁻¹' U), isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)), ?_⟩
    refine .of_continuous_injective_isOpenMap (hg.comp continuous_subtype_val) ?_
      (hopen.comp isOpen_interior.isOpenMap_subtype_val)
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (Subtype.ext (hinj (mem_preimage.1 (interior_subset (s := Subtype.val ⁻¹' U)
      ha)) (mem_preimage.1 (interior_subset (s := Subtype.val ⁻¹' U) hb))
      (congrArg Subtype.val h)))
  exact isCoveringMap_iff_isCoveringMapOn_univ.2
    (IsCoveringMapOn.of_isLocalHomeomorphOn hg hlh.isLocalHomeomorphOn)

end Manifold3.IsCutAlongSurface
