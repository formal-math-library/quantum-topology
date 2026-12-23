/-
Every structure of blocks on a middle level has framed discs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Standard
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent

/-!
# Framed discs

The standard discs of the level at the value of the potential at the saddle are carried to those
of any blocks on a level between the saddles: by an isotopy across the regular band, which fixes
the cores, and then by the isotopy of the blocks. The standard frame goes along, and so do the
round tori onto which pieces of the level off one of the two standard circles are pushed.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.isFramed_of_middle`: the standard discs, carried over.
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_isFramed`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ}

/-- **Pieces of the middle level off a standard circle** go onto a round torus about a core. -/
theorem exists_round_of_disjoint_disc [CompactSpace M] (B : SeifertBlocks o α β a b) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε)) {K : Set M}
    (hK : IsCompact K) (hKc : IsPreconnected K) (hsub : K ⊆ B.height ε ⁻¹' {midValue})
    (hoff : Disjoint K (B.bottomDisc hg) ∨ Disjoint K (B.topDisc hg)) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧
      ∃ j, h '' K ⊆ B.openTorus j '' {c | ‖c.1‖ = 1} := by
  set L := {x : M | B.height ε x = Sweep.potential Sweep.saddle}
  obtain ⟨e, he⟩ : ∃ e : saddleSurface (Sweep.profile ε) ≃ₜ L,
      ∀ p, (e p : M) = B.pants (Complex.arg (p.1.1 : ℂ), Sweep.saddlePoint p.1.2) :=
    B.exists_homeomorph_middle hε.le hε' hg
  set K₁ : Set L := Subtype.val ⁻¹' K
  have hKL : K ⊆ range (Subtype.val : L → M) := by rwa [Subtype.range_coe]
  have hK₁ : IsCompact K₁ := Topology.IsInducing.subtypeVal.isCompact_preimage' hK hKL
  have hK₁c : IsPreconnected K₁ := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset hKL]
    exact hKc
  set K₂ : Set (Circle × ℂ) := Subtype.val '' (e.symm '' K₁)
  have hK₂ : IsCompact K₂ := (hK₁.image e.symm.continuous).image continuous_subtype_val
  have hK₂c : IsPreconnected K₂ := (hK₁c.image _ e.symm.continuous.continuousOn).image _
    continuous_subtype_val.continuousOn
  have hsurf : K₂ ⊆ saddleSurface (Sweep.profile ε) := by
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  have hpt : ∀ x ∈ K, ∃ p ∈ K₂, B.pants (Complex.arg (p.1 : ℂ), Sweep.saddlePoint p.2) = x :=
    fun x hx => ⟨_, ⟨_, ⟨⟨x, hsub hx⟩, hx, rfl⟩, rfl⟩, by rw [← he, Homeomorph.apply_symm_apply]⟩
  have hback : ∀ p ∈ K₂, InPants p.2 ∧
      B.middlePoint (Complex.arg (p.1 : ℂ) / (2 * Real.pi)) p.2 ∈ K := by
    rintro _ ⟨p, ⟨⟨x, hx⟩, hxK, rfl⟩, rfl⟩
    refine ⟨inPants_of_mem_surface hε hε' (e.symm ⟨x, hx⟩).2, ?_⟩
    rw [middlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← he, Homeomorph.apply_symm_apply]
    exact hxK
  rcases hoff with hD | hD
  · have hseg : ∀ p ∈ K₂, p.2.im ≠ 0 ∨ 1 ≤ |p.2.re| := fun p hp => by
      obtain ⟨hd, hpK⟩ := hback p hp
      by_contra hne
      rw [not_or, not_ne_iff, not_le] at hne
      exact disjoint_left.1 hD hpK ((B.mem_bottomDisc_iff hε hε' hg hd).2
        ⟨hne.1, hne.2, le_of_eq (hsub hpK)⟩)
    obtain ⟨h, hh, hpush⟩ := B.exists_round_of_off_segment hg hK₂ hsurf hseg
    refine ⟨h, hh, 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hpt x hx
    exact hpush p hp
  · have hre : ∀ p ∈ K₂, p.2.re ≠ 0 := fun p hp h0 => by
      obtain ⟨hd, hpK⟩ := hback p hp
      exact disjoint_left.1 hD hpK ((B.mem_topDisc_iff hε hε' hg hd).2
        ⟨h0, le_of_eq (Eq.symm (hsub hpK))⟩)
    obtain ⟨h, hh, i, -, hpush⟩ := B.exists_round_of_re_ne_zero hg hK₂ hK₂c hsurf hre
    refine ⟨h, hh, i, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hpt x hx
    exact hpush p hp

namespace LevelBlocks

variable [CompactSpace M] {L A A' : Set M}

/-- An isotopy that carries the middle level with its sides onto those of the structure, and the
cores to its cores, carries the standard discs to framed ones. -/
theorem isFramed_of_middle (X : LevelBlocks o L A A') {f : M ≃ₜ M}
    (hiso : Homeomorph.IsotopicThrough ⊤ f 1)
    (hL : f '' (X.blocks.height X.ε ⁻¹' {midValue}) = L)
    (hA : f '' (X.blocks.height X.ε ⁻¹' Iic midValue) = A)
    (hA' : f '' (X.blocks.height X.ε ⁻¹' Ici midValue) = A')
    (hcore : ∀ j, X.core j = f '' range fun t => X.blocks.torus j (t, 0)) :
    X.IsFramed (f '' X.blocks.bottomDisc X.small.2) (f '' X.blocks.topDisc X.small.2) := by
  obtain ⟨hε', hg⟩ := X.small
  have hε := X.isSweep.pos
  obtain ⟨⟨hD, hDA, hD0, hDc⟩, hF, hFA, hFc, hsep⟩ :=
    X.blocks.exists_standard_discs hε hε' hg
  set H := X.blocks.height X.ε
  obtain ⟨frame, hchart⟩ := X.blocks.exists_levelFrame hε hε' hg
  have hDs := hD.image f
  rw [hL] at hDs
  have hFs := hF.image f
  rw [hL] at hFs
  have hAD : f '' ((H ⁻¹' Iic midValue) \ X.blocks.bottomDisc hg) =
      A \ f '' X.blocks.bottomDisc hg := by rw [image_sdiff f.injective, hA]
  have hAF : f '' ((H ⁻¹' Ici midValue) \ X.blocks.topDisc hg) =
      A' \ f '' X.blocks.topDisc hg := by rw [image_sdiff f.injective, hA']
  refine ⟨⟨⟨hDs, (image_mono hDA).trans hA.le⟩, ?_, ?_⟩,
    ⟨⟨hFs, (image_mono hFA).trans hA'.le⟩, ?_, fun C hC hCc => ?_⟩, ?_,
    fun K hKL hKk hKp hoff => ?_⟩
  · rw [hcore]
    exact (disjoint_image_iff f.injective).2 hD0
  · exact hAD ▸ hDc.image _ f.continuous.continuousOn
  · rw [hcore, hcore, ← image_union]
    exact (disjoint_image_iff f.injective).2 hFc
  · have hC' : f.symm '' C ⊆ (H ⁻¹' Ici midValue) \ X.blocks.topDisc hg := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hAF.ge (hC hx)
      rwa [f.symm_apply_apply]
    refine (hsep _ hC' (hCc.image _ f.symm.continuous.continuousOn)).imp ?_ ?_ <;>
    · intro hd
      rw [hcore]
      refine disjoint_left.2 fun x hx ⟨y, hy, hyx⟩ => disjoint_left.1 hd ⟨x, hx, ?_⟩ hy
      rw [← hyx, f.symm_apply_apply]
  · obtain ⟨G, hG⟩ := frame.exists_image f
    have : ∃ G : LevelFrame (f '' (H ⁻¹' {midValue})) (f '' (H ⁻¹' Iic midValue))
        (f '' (H ⁻¹' Ici midValue)) (f '' X.blocks.bottomDisc hg) (f '' X.blocks.topDisc hg)
        X.α X.β, ∀ z, G.chart z = f (X.blocks.levelChart hg z) :=
      ⟨G, fun z => by rw [hG, hchart]; rfl⟩
    rw [hL, hA, hA'] at this
    obtain ⟨G, hG⟩ := this
    exact ⟨G, f, hiso, hL, hA, hA', fun z _ => hG z⟩
  · have hback : ∀ S, Disjoint K (f '' S) → Disjoint (f.symm '' K) S := fun S hS =>
      disjoint_left.2 fun z ⟨x, hx, hxz⟩ hz =>
        disjoint_left.1 hS hx ⟨z, hz, by rw [← hxz, f.apply_symm_apply]⟩
    obtain ⟨h, hh, j, hsub⟩ := exists_round_of_disjoint_disc X.blocks hε hε' hg
      (hKk.image f.symm.continuous) (hKp.image _ f.symm.continuous.continuousOn)
      (by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, rfl⟩ := hL.ge (hKL hx); rwa [f.symm_apply_apply])
      (hoff.imp (hback _) (hback _))
    refine ⟨X.map * h * f⁻¹, by simpa using (X.isotopic.mul hh).mul hiso.inv_one, j,
      1, one_pos, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hsub ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩

/-- **Every structure of blocks has framed discs.** -/
theorem exists_isFramed (X : LevelBlocks o L A A') : ∃ D F, X.IsFramed D F := by
  obtain ⟨Φ, hΦ, hlev, hfix⟩ := X.isSweep.exists_middle_eq X.mem
  set f : M ≃ₜ M := Φ.toHomeomorph.trans X.map with hf
  set H := X.blocks.height X.ε
  have himg : ∀ (S T : Set M), (∀ x, Φ x ∈ T ↔ x ∈ S) → f '' S = X.map '' T := by
    intro S T hST
    rw [show f '' S = X.map '' (Φ '' S) from image_comp X.map Φ S]
    congr 1
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hST x).2 hx) fun y hy => ?_
    exact ⟨Φ.symm y, (hST _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply y⟩
  have hL : f '' (H ⁻¹' {midValue}) = L :=
    (himg _ _ fun x => (hlev x).2).trans X.image_level
  have hA : f '' (H ⁻¹' Iic midValue) = A :=
    (himg _ _ fun x => (hlev x).1).trans X.image_bottom
  have hA' : f '' (H ⁻¹' Ici midValue) = A' := by
    refine (himg _ _ fun x => ?_).trans X.image_top
    obtain ⟨h1, h2⟩ := hlev x
    rw [mem_preimage, mem_preimage, mem_Ici, mem_Ici]
    constructor <;> intro h <;> by_contra hlt <;> push Not at hlt
    · have := h2.1 (le_antisymm (h1.2 hlt.le) h)
      exact hlt.ne this
    · exact hlt.ne (h2.2 (le_antisymm (h1.1 hlt.le) h))
  have hcore : ∀ j, X.core j = f '' range fun t => X.blocks.torus j (t, 0) := fun j => by
    have hrange : Φ '' (range fun t => X.blocks.torus j (t, 0)) =
        range fun t => X.blocks.torus j (t, 0) := by
      rw [← range_comp]
      exact congrArg range (funext fun t => hfix j t)
    rw [core, show f '' (range fun t => X.blocks.torus j (t, 0)) =
      X.map '' (Φ '' range fun t => X.blocks.torus j (t, 0)) from image_comp X.map Φ _, hrange]
  have hiso : Homeomorph.IsotopicThrough ⊤ f 1 := by
    rw [show f = X.map * Φ.toHomeomorph from rfl]
    simpa using X.isotopic.mul hΦ
  exact ⟨_, _, X.isFramed_of_middle hiso hL hA hA' hcore⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
