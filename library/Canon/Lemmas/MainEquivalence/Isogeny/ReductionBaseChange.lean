import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ParabolicReduction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies

/-!
# Base change of reductions

A bundle with connection with a compatible reduction to a smaller group has such a reduction after
base change.

Original citation: Giraud, Cohomologie non abélienne.
See more: Freed, Differential geometry, 13.30.

## Main results

* `SatakeTheory.MainEquivalence.exists_torsorMapAlong_baseChange`,
  `SatakeTheory.MainEquivalence.isCompatible_baseChange`: base change of maps of torsors.
* `SatakeTheory.MainEquivalence.exists_reduction_hom`: base change of reductions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsSpectral Opposite
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- **Base change** of maps of torsors along a homomorphism. -/
theorem exists_torsorMapAlong_baseChange {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {Q' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y'}
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'} (w : TorsorMapAlong π Q P)
    (n : MapOver f Q' Q) (m : MapOver f P' P) :
    ∃ w' : TorsorMapAlong π Q' P', w'.hom ≫ m.hom = n.hom ≫ w.hom := by
  have h : (n.hom ≫ w.hom) ≫ P.proj = Q'.proj ≫ f := by
    rw [Category.assoc, w.hom_proj, n.isPullback.w]
  let l := m.isPullback.lift (n.hom ≫ w.hom) Q'.proj h
  have h₁ : l ≫ m.hom = n.hom ≫ w.hom := m.isPullback.lift_fst _ _ _
  have h₂ : l ≫ P'.proj = Q'.proj := m.isPullback.lift_snd _ _ _
  refine ⟨⟨l, h₂, m.isPullback.hom_ext ?_ ?_⟩, h₁⟩
  · rw [Category.assoc, h₁, reassoc_of% n.act_hom, Category.assoc, m.act_hom, w.act_hom,
      comp_lift_assoc, comp_lift_assoc]
    simp [h₁]
  · rw [Category.assoc, h₂, Category.assoc, P'.act_proj, Q'.act_proj, lift_fst_assoc,
      Category.assoc, h₂]

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Base change of maps that are compatible with connections. -/
theorem isCompatible_baseChange {S S' : Over (Spec (CommRingCat.of k))} {f : X ⊗ S' ⟶ X ⊗ S}
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ S)}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    {Q' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ S')}
    {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S')} {w : TorsorMapAlong π Q P}
    {c' : Q.ConnectionAlongFst} {c : P.ConnectionAlongFst} (hw : w.IsCompatible c' c)
    {d' : Q'.ConnectionAlongFst} {d : P'.ConnectionAlongFst} {n : MapOver f Q' Q}
    {m : MapOver f P' P} {g : firstOver X ⊗ S' ⟶ firstOver X ⊗ S}
    {h₂ : g ≫ firstSnd X ▷ S = firstSnd X ▷ S' ≫ f} {h₁ : g ≫ firstFst X ▷ S = firstFst X ▷ S' ≫ f}
    (hn : n.Commutes g h₂ h₁ d'.iso c'.iso) (hm : m.Commutes g h₂ h₁ d.iso c.iso)
    {w' : TorsorMapAlong π Q' P'} (hw' : w'.hom ≫ m.hom = n.hom ≫ w.hom) :
    w'.IsCompatible d' d := by
  refine w'.isCompatible_of_affinePointAlong fun A _ _ x p hp => m.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hw', ← Category.assoc, pointAlong_mapOver _ n hn, w.pointAlong_comp hw,
      pointAlong_mapOver _ m hm]
    exact pointAlong_congr _ _ _ _ rfl (by rw [Category.assoc, Category.assoc, hw'])
  · exact (Category.assoc _ _ _).trans ((congrArg _ w'.hom_proj).trans
      ((pointAlong_proj _ _ _ _).trans (pointAlong_proj _ _ _ _).symm))

/-- **Base change of reductions** of bundles with connection. -/
theorem exists_reduction_hom (a : Reduction π X)
    {B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : a.bundle ⟶ B) :
    ∃ (T : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ (algSpec (.of k)).obj (op B.toBunPoint.algebra))) (c : T.ConnectionAlongFst)
      (w : TorsorMapAlong π T B.toBunPoint.torsor), w.IsCompatible c B.connection ∧
        Nonempty (a.small ⟶ (⟨⟨B.toBunPoint.algebra, T⟩, c⟩ : LocalSystemPoint X _)) := by
  obtain ⟨c, ⟨⟨γ, t⟩, ht⟩, hγ⟩ := exists_baseChange_hom a.small m.toBunHom.map
  obtain rfl : γ = m.toBunHom.map := hγ
  obtain ⟨w, hw⟩ := exists_torsorMapAlong_baseChange a.map t m.toBunHom.torsor
  exact ⟨_, c, w, isCompatible_baseChange a.isCompatible ht m.comm hw, ⟨⟨⟨_, t⟩, ht⟩⟩⟩

end SatakeTheory.MainEquivalence

end
