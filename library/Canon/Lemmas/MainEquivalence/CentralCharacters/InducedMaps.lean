import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps

/-!
# Maps of induced local systems

Let two bundles with connection have reductions to a smaller group.  A map of the reductions extends
to the bundles, and the extension commutes with the connections.

## Main results

* `MainEquivalence.commutes_along`: extensions of maps commute with connections.
* `LanglandsSpectral.Reduction.exists_hom`: maps of reductions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsSpectral
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstFst firstSnd)

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {Y Y' N N' : Over (Spec (CommRingCat.of k))}
  {P' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {Q' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y'}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}

/-- A map along groups that commutes with the inverses of identifications commutes with them. -/
theorem pullback_hom_comp (w : TorsorMapAlong π P' P) {q₂ q₁ : N ⟶ Y}
    {e' : P'.pullback q₂ ≅ P'.pullback q₁} {e : P.pullback q₂ ≅ P.pullback q₁}
    (h : e'.inv.hom ≫ P'.pullbackFst q₂ ≫ w.hom =
      (w.pullback q₁).hom ≫ e.inv.hom ≫ P.pullbackFst q₂) :
    (w.pullback q₂).hom ≫ e.hom.hom = e'.hom.hom ≫ (w.pullback q₁).hom := by
  have h₁ : e'.inv.hom ≫ (w.pullback q₂).hom = (w.pullback q₁).hom ≫ e.inv.hom := by
    apply (P.isPullback_pullbackFst q₂).hom_ext
    · rw [Category.assoc, Category.assoc, w.pullback_fst, h]
    · simp [(w.pullback _).hom_proj]
  have h₂ : e'.hom.hom ≫ e'.inv.hom = 𝟙 _ := TorsorMapAlong.iso_inv_hom_comp e'.symm
  have h₃ := congrArg (e'.hom.hom ≫ · ≫ e.hom.hom) h₁
  simpa only [Category.assoc, reassoc_of% h₂, TorsorMapAlong.iso_inv_hom_comp, Category.comp_id]
    using h₃

/-- **Extensions of maps commute with identifications** if the maps do. -/
theorem commutes_along {f : Y' ⟶ Y} {m : MapOver f Q' P'} {n : MapOver f Q P}
    (v : TorsorMapAlong π Q' Q) (w : TorsorMapAlong π P' P) (h : v.hom ≫ n.hom = m.hom ≫ w.hom)
    {g : N' ⟶ N} {p₂' p₁' : N' ⟶ Y'} {p₂ p₁ : N ⟶ Y} {w₂ : g ≫ p₂ = p₂' ≫ f}
    {w₁ : g ≫ p₁ = p₁' ≫ f} {c' : Q'.pullback p₂' ≅ Q'.pullback p₁'}
    {c : Q.pullback p₂' ≅ Q.pullback p₁'} {e' : P'.pullback p₂ ≅ P'.pullback p₁}
    {e : P.pullback p₂ ≅ P.pullback p₁}
    (hv : (v.pullback p₂').hom ≫ c.hom.hom = c'.hom.hom ≫ (v.pullback p₁').hom)
    (hw : (w.pullback p₂).hom ≫ e.hom.hom = e'.hom.hom ≫ (w.pullback p₁).hom)
    (hm : m.Commutes g w₂ w₁ c' e') : n.Commutes g w₂ w₁ c e := by
  have key {q' : N' ⟶ Y'} {q : N ⟶ Y} (hq : g ≫ q = q' ≫ f) :
      (v.pullback q').hom ≫ (n.pulledBack q' q g hq).hom =
        (m.pulledBack q' q g hq).hom ≫ (w.pullback q).hom := by
    apply (P.isPullback_pullbackFst q).hom_ext
    · simp [w.pullback_fst, reassoc_of% v.pullback_fst, h]
    · simp [(w.pullback _).hom_proj, reassoc_of% (v.pullback _).hom_proj]
  refine hom_ext_along (v.pullback p₂') (m := (MapOver.ofIso c).comp (n.pulledBack p₁' p₁ g w₁))
    (n := (n.pulledBack p₂' p₂ g w₂).comp (MapOver.ofIso e)) ?_
  change (v.pullback p₂').hom ≫ c.hom.hom ≫ _ = (v.pullback p₂').hom ≫ _ ≫ e.hom.hom
  rw [reassoc_of% hv, key, reassoc_of% key, hw, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) hm

/-- A compatible map along groups commutes with the connections. -/
theorem pullback_hom_comp_connection {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {P' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ S)}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)} (w : TorsorMapAlong π P' P)
    {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst} (h : w.IsCompatible c' c) :
    (w.pullback (firstSnd X ▷ S)).hom ≫ c.iso.hom.hom =
      c'.iso.hom.hom ≫ (w.pullback (firstFst X ▷ S)).hom := by
  rw [TorsorMapAlong.IsCompatible, connectionTransport_hom, connectionTransport_hom,
    Category.assoc] at h
  exact pullback_hom_comp w h

end MainEquivalence

/-- **Maps of reductions**: a map of the smaller bundles extends to the bundles. -/
theorem LanglandsSpectral.Reduction.exists_hom {k H H' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {a b : Reduction π X} (n : a.small ⟶ b.small) : ∃ f : a ⟶ b, f.small = n := by
  obtain ⟨t, ht, -⟩ := MainEquivalence.existsUnique_mapAlong b.map a.map n.toBunHom.torsor
  have h := MainEquivalence.commutes_along b.map a.map ht
    (MainEquivalence.pullback_hom_comp_connection b.map b.isCompatible)
    (MainEquivalence.pullback_hom_comp_connection a.map a.isCompatible) n.comm
  let m : a.bundle ⟶ b.bundle := ⟨⟨n.toBunHom.map, t⟩, h⟩
  exact ⟨⟨m, n, rfl, ht.symm⟩, rfl⟩

end
