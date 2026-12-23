import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.Push.TypeMaps
import Canon.MainEquivalence.ConstantType
import Canon.MainEquivalence.PushOff

/-!
# Frames of bundles with a push

Let a bundle for the Borel subgroup on a curve have a push to a bundle with a frame on the disc at a
point. If the line has a frame there, so has the bundle: the type of the push and the line determine
the type of the bundle, and frames lift from the type, as the disc is affine.

## Main result

* `MainEquivalence.nonempty_pointSection_of_push`: such bundles have frames.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.OpenWindow HopfAlgebra.BorelTorus
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open TensorProduct

namespace MainEquivalence

section Types

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}

/-- Points of the push of a bundle and of the line give points of the type of the bundle. -/
theorem TypePush.Push.exists_typePoint (hc' : c'.act = snd _ _) {E : BundlesOfType X π V}
    {b : BundlesOfType X π V₀} (p : t.Push c E b) {T : Over (Spec (CommRingCat.of k))}
    {u : T ⟶ X ⊗ (algSpec (.of k)).obj (op E.right.algebra)} {l : T ⟶ t.line.tot}
    (hl : l ≫ t.line.proj = u ≫ X ◁ (algSpec (.of k)).map E.hom.map.op)
    {x : T ⟶ b.right.torsor.tot}
    (hx : x ≫ b.right.torsor.proj = u ≫ X ◁ (algSpec (.of k)).map p.base.op) :
    ∃ v : T ⟶ V.torsor.tot, v ≫ V.torsor.proj = u ≫ X ◁ (algSpec (.of k)).map E.hom.map.op := by
  have := c'.isMonHom
  have h := SchemeTorsor.isPullback_of_twist t.map.hom_proj (t.map.act_hom.trans
    (congrArg (fun κ => lift (fst _ _ ≫ t.map.hom) κ ≫ V₀.torsor.act)
      (pushCocycle_eq_centralMul hc' t.sec V.torsor)))
  have hq : X ◁ (algSpec (.of k)).map p.base.op ≫ X ◁ (algSpec (.of k)).map b.hom.map.op =
      X ◁ (algSpec (.of k)).map (t.base ≫ E.hom.map).op := by
    rw [← p.map_comp_base]
    exact whiskerLeft_algSpec_comp X _ _
  have hx' : (x ≫ b.toType) ≫ V₀.torsor.proj =
      l ≫ t.line.proj ≫ X ◁ (algSpec (.of k)).map t.base.op := by
    rw [reassoc_of% hl, Category.assoc, b.toType_proj, reassoc_of% hx, hq]
    exact congrArg (u ≫ ·) (whiskerLeft_algSpec_comp X _ _).symm
  refine ⟨h.lift _ l hx' ≫ V.torsor.prodFst t.line, ?_⟩
  rw [Category.assoc, (V.torsor.isPullback_prodFst t.line).w, ← hl, h.lift_snd_assoc]

end Types

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- Bundles for the Borel subgroup with a push have frames where the push has one. -/
theorem nonempty_pointSection_of_push [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {c : Contraction P.borelGroup}
    {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _) {V V₀ : BunPoint X P.torusGroup}
    {t : TypePush c' V V₀} {E : BundlesOfType X (groupMap r) V}
    {b : BundlesOfType X (groupMap r) V₀} (p : t.Push c E b) (F : FramedPoint b.right) {n : ℕ}
    (hs : F.HasOrder (H := H ⧸ P.borel) p.base.hom
      (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) n) :
    Nonempty (PointSection E.right (movedPoint F.point p.base.hom)) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨l, hl, -⟩ := hs
  obtain ⟨v, hv⟩ := p.exists_typePoint hc' (u := pointDiscι (movedPoint F.point p.base.hom))
    (l := inv (seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn p.base.hom)) ≫
      l ≫ t.line.pullbackFst _)
    (x := functionsTestHom X (PointSection.discMap p.base rfl) ≫ F.frame.hom)
    (by rw [Category.assoc, Category.assoc, t.line.pullbackFst_proj, reassoc_of% hl,
      IsIso.inv_hom_id_assoc])
    ((Category.assoc _ _ _).trans (PointSection.discMap_comp p.base rfl F.frame.isDiscToCurve
      (isDiscToCurve_pointDiscι _)))
  obtain ⟨e, he, -⟩ := exists_radical_lift hA hinj hr
    ((inducesTorusTorsor_iff hinj hr).2 ⟨E.toType_proj, E.act_toType⟩) _ _ hv
  exact ⟨e, by
    rw [he]
    exact isDiscToCurve_pointDiscι _⟩

end MainEquivalence

end
