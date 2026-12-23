/-
Blocks moved by an isotopy that keeps the level and both sides.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent

/-!
# Moved blocks

An isotopy of the manifold that keeps the level and both sides moves the blocks on the level to
others with the same gluing, whose cores are isotopic to the old ones. Framed discs are carried
to framed ones of the moved blocks.

## Main definitions

* `Manifold3.SeifertIsotopy.IsSideIsotopy`: an isotopy that keeps the level and both sides.
* `Manifold3.SeifertIsotopy.LevelBlocks.remap`: the moved blocks.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.IsModelFrame.remap`: their frames.
* `Manifold3.SeifertIsotopy.LevelBlocks.IsFramed.remap`: framed discs of the moved blocks.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M]

/-- An end of an isotopy that keeps `L`, `A` and `A'`. -/
structure IsSideIsotopy (L A A' : Set M) (g : M ≃ₜ M) : Prop where
  /-- The map is isotopic to the identity. -/
  isotopic : Homeomorph.IsotopicThrough ⊤ g 1
  /-- The level is kept. -/
  image_level : g '' L = L
  /-- The lower side is kept. -/
  image_bottom : g '' A = A
  /-- The upper side is kept. -/
  image_top : g '' A' = A'

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {L A A' E E' D F : Set M}

namespace LevelBlocks

/-- The blocks moved by an isotopy that keeps the level and both sides. -/
def remap (X : LevelBlocks o L A A') (g : M ≃ₜ M) (hg : IsSideIsotopy L A A' g) :
    LevelBlocks o L A A' :=
  { X with
    map := g * X.map
    isotopic := hg.isotopic.mul_one X.isotopic
    image_level := by
      rw [show ⇑(g * X.map) = ⇑g ∘ ⇑X.map from rfl, image_comp, X.image_level, hg.image_level]
    image_bottom := by
      rw [show ⇑(g * X.map) = ⇑g ∘ ⇑X.map from rfl, image_comp, X.image_bottom, hg.image_bottom]
    image_top := by
      rw [show ⇑(g * X.map) = ⇑g ∘ ⇑X.map from rfl, image_comp, X.image_top, hg.image_top] }

variable {g : M ≃ₜ M}

/-- The cores move along. -/
theorem remap_core (X : LevelBlocks o L A A') (hg : IsSideIsotopy L A A' g) (j : Fin 3) :
    (X.remap g hg).core j = g '' X.core j :=
  image_comp g X.map _

/-- The moved blocks are ready where the given ones are. -/
theorem IsReady.remap {X : LevelBlocks o L A A'} (hX : X.IsReady E E')
    (hg : IsSideIsotopy L A A' g) : (X.remap g hg).IsReady E E' :=
  hX

/-- What lies about a core of the moved blocks lies about one of the given blocks. -/
theorem coresIn_remap (X : LevelBlocks o L A A') (hg : IsSideIsotopy L A A' g) :
    (X.remap g hg).CoresIn X := by
  rintro γ ⟨h, hh, j, r, hr, hsub⟩
  refine ⟨g⁻¹ * h, hg.isotopic.inv_one.mul_one hh, j, r, hr, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hsub (mem_image_of_mem h hx)
  exact ⟨y, hy, by
    show X.map y = g.symm (h x)
    rw [← hyx]
    exact (g.symm_apply_apply _).symm⟩

/-- Frames from the model are carried along, with their charts. -/
theorem IsModelFrame.remap {X : LevelBlocks o L A A'} {Φ : LevelFrame L A A' D F X.α X.β}
    (hΦ : X.IsModelFrame Φ) (hg : IsSideIsotopy L A A' g) :
    ∃ G : LevelFrame L A A' (g '' D) (g '' F) (X.remap g hg).α (X.remap g hg).β,
      (X.remap g hg).IsModelFrame G ∧ ∀ z, G.chart z = g (Φ.chart z) := by
  obtain ⟨hiso, hgL, hgA, hgA'⟩ := hg
  obtain ⟨G, hG⟩ := Φ.exists_image g
  have : ∃ G : LevelFrame (g '' L) (g '' A) (g '' A') (g '' D) (g '' F) X.α X.β,
      ∀ z, G.chart z = g (Φ.chart z) := ⟨G, fun z => by rw [hG]; rfl⟩
  rw [hgL, hgA, hgA'] at this
  obtain ⟨G, hG⟩ := this
  obtain ⟨k, hk, hkL, hkA, hkA', hkc⟩ := hΦ
  refine ⟨G, ⟨g * k, hiso.mul_one hk, ?_, ?_, ?_, fun z hz => by rw [hG, hkc z hz]; rfl⟩, hG⟩ <;>
    rw [show ⇑(g * k) = ⇑g ∘ ⇑k from rfl, image_comp]
  exacts [hkL.symm ▸ hgL, hkA.symm ▸ hgA, hkA'.symm ▸ hgA']

/-- **Framed discs are carried along.** -/
theorem IsFramed.remap {X : LevelBlocks o L A A'} (hDF : X.IsFramed D F)
    (hg : IsSideIsotopy L A A' g) : (X.remap g hg).IsFramed (g '' D) (g '' F) := by
  obtain ⟨⟨⟨hD1, hD2⟩, hD3, hD4⟩, ⟨⟨hF1, hF2⟩, hF3, hF4⟩, ⟨Φ, hΦ⟩, hround⟩ := hDF
  obtain ⟨hiso, hgL, hgA, hgA'⟩ := hg
  have hback : ∀ S T : Set M, Disjoint S (g '' T) → Disjoint (g.symm '' S) T := fun S T hS =>
    disjoint_left.2 fun z ⟨x, hx, hxz⟩ hz =>
      disjoint_left.1 hS hx ⟨z, hz, by rw [← hxz, g.apply_symm_apply]⟩
  refine ⟨⟨⟨hgL ▸ hD1.image g, hgA ▸ image_mono hD2⟩, ?_, ?_⟩,
    ⟨⟨hgL ▸ hF1.image g, hgA' ▸ image_mono hF2⟩, ?_, fun C hC hCp => ?_⟩, ?_,
    fun K hK hKc hKp hd => ?_⟩
  · rw [remap_core]
    exact (disjoint_image_iff g.injective).2 hD3
  · rw [← hgA, ← image_sdiff g.injective]
    exact hD4.image _ g.continuous.continuousOn
  · rw [remap_core, remap_core, ← image_union]
    exact (disjoint_image_iff g.injective).2 hF3
  · have hsub : g.symm '' C ⊆ A' \ F := by
      rintro _ ⟨x, hx, rfl⟩
      have := hC hx
      rw [← hgA', ← image_sdiff g.injective] at this
      obtain ⟨y, hy, rfl⟩ := this
      rwa [g.symm_apply_apply]
    refine (hF4 _ hsub (hCp.image _ g.symm.continuous.continuousOn)).imp ?_ ?_ <;>
    · intro hd
      rw [remap_core]
      refine disjoint_left.2 fun x hx ⟨y, hy, hyx⟩ =>
        disjoint_left.1 hd ⟨x, hx, ?_⟩ hy
      rw [← hyx, g.symm_apply_apply]
  · obtain ⟨G, hG, -⟩ := hΦ.remap ⟨hiso, hgL, hgA, hgA'⟩
    exact ⟨G, hG⟩
  · obtain ⟨h, hh, j, r, hr, hsub⟩ := hround (g.symm '' K)
      (by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, rfl⟩ := hgL.ge (hK hx); rwa [g.symm_apply_apply])
      (hKc.image g.symm.continuous) (hKp.image _ g.symm.continuous.continuousOn)
      (hd.imp (hback K D) (hback K F))
    refine ⟨g * h * g⁻¹, (hiso.mul_one hh).mul_one hiso.inv_one, j, r, hr, ?_⟩
    rw [show ⇑(g * h * g⁻¹) = ⇑g ∘ ⇑h ∘ ⇑g.symm from rfl, image_comp, image_comp]
    refine (image_mono hsub).trans (le_of_eq ?_)
    exact (image_comp g X.map _).symm

end LevelBlocks

end Manifold3.SeifertIsotopy

end
