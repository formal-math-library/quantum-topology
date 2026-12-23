import Canon.Lemmas.Supergeometry.LocalIso

/-!
# Quotients of families of super Euclidean lines

## Main definitions

* `Supermanifold.LineFamily.quotient`: the quotient of a family by a discrete group of isometries,
  which may also act on the parameters.
* `Supermanifold.LineFamily.toQuotient`: the projection to it, an isometry.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.LineFamily

variable {S S' : Supermanifold.{u}} {G X : Type u} [Group G] [TopologicalSpace X] [T2Space X]
  (Y : LineFamily S') (c : Covering Y.total G X) (r : Hom S' S)
  (hr : ∀ s, ∃ V : Opens S'.space, s ∈ V ∧ r.IsOpenEmbeddingOn V)
  (hY : ∀ g, ∃ (b : Hom S' S') (φ : Isometry b Y Y), r.comp b = r ∧ φ.map = c.act g)

/-- The projection of the quotient to the parameters. -/
def quotientProj : Hom c.quotient S :=
  c.desc (r.comp Y.proj) fun g => by
    obtain ⟨b, φ, hb, hφ⟩ := hY g
    rw [← hφ]
    exact (congrArg r.comp φ.proj_comp).trans (congrArg (Hom.comp · Y.proj) hb)

theorem quotientProj_comp : (Y.quotientProj c r hY).comp c.toQuotient = r.comp Y.proj :=
  c.desc_comp _ _

/-- The coordinates on the quotient that are isometric to those of the family. -/
def quotientAtlas : Set (LineChart c.quotient) :=
  {d | d.IsOpenEmbedding (Y.quotientProj c r hY) ∧ ∀ d' ∈ Y.atlas, ∀ y ∈ d'.domain,
    c.toQuotient y ∈ d.domain → d'.IsometricAt Y.proj (d.pullback c.toQuotient) y}

variable {Y c r hY} in
/-- Coordinates on the image of an open set are isometric to those of the family if they are so on
this open set. -/
theorem mem_quotientAtlas {d : LineChart c.quotient}
    (hd : d.IsOpenEmbedding (Y.quotientProj c r hY)) {B : Set Y.total.space}
    (hdB : (d.domain : Set c.quotient.space) = c.toQuotient '' B) {d' : LineChart Y.total}
    (hd' : d' ∈ Y.atlas) (hB : B ⊆ d'.domain)
    (h : ∀ b ∈ B, d'.IsometricAt Y.proj (d.pullback c.toQuotient) b) :
    d ∈ Y.quotientAtlas c r hY := by
  refine ⟨hd, fun d'' hd'' z hz hzd => ?_⟩
  obtain ⟨b, hb, e⟩ := hdB.subset hzd
  obtain ⟨g, rfl⟩ := (c.proj_eq_iff _ _).1 e.symm
  obtain ⟨f, φ, -, hφ⟩ := hY g
  have h₁ := φ.isometricAt d'' hd'' d' hd' z hz (by rw [hφ]; exact hB hb)
  have h₂ := (hφ ▸ h _ hb : d'.IsometricAt Y.proj (d.pullback c.toQuotient) (φ.map z)).map
    φ.proj_comp
  refine h₁.trans ((congrArg (LineChart.IsometricAt Y.proj _ · z) ?_).mp h₂)
  exact congrArg d.pullback ((congrArg c.toQuotient.comp hφ).trans (c.toQuotient_comp_act g))

include hr in
theorem exists_mem_quotientAtlas (x : X) : ∃ d ∈ Y.quotientAtlas c r hY, x ∈ d.domain := by
  obtain ⟨y, rfl⟩ := c.surjective_proj x
  obtain ⟨d', hd', hy⟩ := Y.exists_chart y
  obtain ⟨U, hyU, hU⟩ := c.exists_small y
  obtain ⟨V, hyV, hV⟩ := hr (Y.proj y)
  let B : Opens Y.total.space := U ⊓ (d'.domain ⊓ Opens.comap Y.proj.toContinuousMap V)
  obtain ⟨d, hd, hdB, h⟩ := LineChart.IsOpenEmbedding.exists_descend (Y.quotientProj_comp c r hY)
    (B := B) (c.isOpenEmbeddingOn (Covering.IsSmall.mono hU inf_le_left)) hV (fun x hx => hx.2.2)
    (Y.isOpenEmbedding d' hd') fun x hx => hx.2.1
  exact ⟨d, mem_quotientAtlas hd hdB hd' (fun x hx => hx.2.1) h,
    hdB.superset ⟨y, ⟨hyU, hy, hyV⟩, rfl⟩⟩

/-- The quotient of a family over `S'` by a discrete group of isometries, as a family over the
quotient `S` of `S'`. -/
def quotient : LineFamily S where
  total := c.quotient
  proj := Y.quotientProj c r hY
  atlas := Y.quotientAtlas c r hY
  isOpenEmbedding _ hd := hd.1
  exists_chart := Y.exists_mem_quotientAtlas c r hr hY
  isometricAt d₁ hd₁ d₂ hd₂ x hx₁ hx₂ := by
    obtain ⟨y, rfl⟩ := c.surjective_proj x
    obtain ⟨d', hd', hy⟩ := Y.exists_chart y
    obtain ⟨U, hyU, hU⟩ := c.exists_small y
    obtain ⟨V, hyV, hV⟩ := hr (Y.proj y)
    exact LineChart.IsometricAt.descend (Y.quotientProj_comp c r hY) (c.isOpenEmbeddingOn hU) hV hyU
      hyV ((hd₁.2 d' hd' y hy hx₁).symm.trans (hd₂.2 d' hd' y hy hx₂))

/-- The projection to the quotient. -/
def toQuotient : Isometry r Y (Y.quotient c r hr hY) where
  map := c.toQuotient
  proj_comp := Y.quotientProj_comp c r hY
  isometricAt d' hd' _ hd := hd.2 d' hd'

end Supermanifold.LineFamily

end
