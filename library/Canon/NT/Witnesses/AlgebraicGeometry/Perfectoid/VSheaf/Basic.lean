import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic
import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic.Sanity
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.Topology.Sheaves.CommRingCat

universe u

open CategoryTheory Opposite Topology

namespace NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Basic

/-- The one-point profinite set. -/
abbrev pt : Profinite.{0} := Profinite.of PUnit

/-- The profinite v-site as `PerfdData`: `|S|` is the profinite set `S`, `𝒪(S) = C(S, ℤ)`
(locally constant integer functions), every object is affinoid (quasicompact), and the open
immersions are the open embeddings. Points of `X`, `Y` over one point of `Z` lift through the
one-point space. Non-degenerate: objects have arbitrary nonempty point spaces. -/
def prof : _root_.AlgebraicGeometry.Perfectoid.PerfdData.{1, 0, 0} Profinite.{0} where
  space := Profinite.toTopCat
  ring := Profinite.toTopCat.op ⋙ TopCat.commRingYoneda.obj (TopCommRingCat.of ℤ)
  IsAffinoid _ := True
  openImmersion := fun _ _ f => IsOpenEmbedding f
  isOpenEmbedding _ hf := hf
  compactSpace {X} _ := (inferInstance : CompactSpace X)
  exists_point {X Y Z} f g x y h :=
    ⟨pt, PUnit.unit, CompHausLike.ofHom _ (ContinuousMap.const _ x),
      CompHausLike.ofHom _ (ContinuousMap.const _ y),
      by ext; exact h, rfl, rfl⟩

/-- In the profinite v-site, the two-point space is not covered by the empty sieve. -/
theorem prof_bot_not_mem :
    (⊥ : Sieve (Profinite.of (ULift (Fin 2)))) ∉
      prof.vTopology (Profinite.of (ULift (Fin 2))) :=
  _root_.AlgebraicGeometry.Perfectoid.PerfdData.bot_not_mem_vTopology prof
    (show ULift (Fin 2) from ⟨0⟩)

/-- Untilts in the profinite model over a base `B`, the two-point space, in the role of
`Spa ℤ_p`: `A` is the category of profinite sets over `B`, all perfectoid, and the tilt forgets
the map to `B`. The untilts of `S` are the maps `u : S → B` (`B^♦ = h_B`), with `S♯ = (S, u)` and
`(S♯)♭ = S`; `Spa ℤ_p` is `B` over itself. -/
def untl : _root_.AlgebraicGeometry.Perfectoid.UntiltData.{1, 0, 1} Profinite.{0}
    (Over (Profinite.of (ULift (Fin 2)))) where
  untilt := yoneda.obj (Profinite.of (ULift (Fin 2)))
  sharp :=
    { obj x := Over.mk x.unop.2
      map {x y} f := Over.homMk f.unop.1.unop f.unop.2 }
  IsPerfectoid _ := True
  sharp_mem _ := trivial
  tilt := ObjectProperty.ι _ ⋙ Over.forget _
  tiltIso := Iso.refl _
  exists_untilt S T e :=
    ⟨e.inv ≫ T.obj.hom, ObjectProperty.isoMk _ (Over.isoMk e.symm), e.inv_hom_id⟩
  eq_of_iso S s s' φ h := by
    have h' : φ.hom.hom.left = 𝟙 _ := (Category.comp_id _).symm.trans h
    have hw : φ.hom.hom.left ≫ s' = s := Over.w φ.hom.hom
    rw [h', Category.id_comp] at hw
    exact hw.symm
  spaZp := Over.mk (𝟙 _)
  toSpaZp :=
    { app x := Over.homMk x.unop.2
      naturality x y f := Over.OverMorphism.ext (f.unop.2.trans (Category.comp_id _).symm) }

end NT.Witnesses.AlgebraicGeometry.Perfectoid.VSheaf.Basic
