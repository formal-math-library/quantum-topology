import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ChartRestriction

/-!
# The map of charts along an isomorphism of an inverse image

When a local system on a smaller curve is identified with the inverse image of one on a curve,
over the identity of algebras, the torsor of the latter in a chart maps to that of the former,
scaling the derivation by the ratio of the vector fields.

## Main results

* `LanglandsSpectral.exists_restrictionHom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands
open HopfAlgebra (AffineTorsor)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne Internal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U U' : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] [IsSeparated U'.hom] [SmoothOfRelativeDimension 1 U'.hom]
  {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ U'}
  {jU : U' ⟶ U} {γ : S →ₐ[k] S'} {D : Derivation k S S} {D' : Derivation k S' S'} {e : S'}
  {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (U' ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))}
  {C' : P'.ConnectionAlongFst}
  {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A}
  {r' : AffineRestriction P' (prodChart j' A.toBunPoint.algebra)}
  {δ' : Derivation k r'.torsor.A r'.torsor.A}

/-- A map of charts followed by that of a morphism out of an inverse image. -/
theorem exists_restrictionHom_comp {Q : LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))}
    (m : LocalSystemPoint.restrictObj jU A ⟶ Q)
    {rZ : AffineRestriction (LocalSystemPoint.restrictObj jU A).toBunPoint.torsor
      (prodChart j' A.toBunPoint.algebra)}
    {δZ : Derivation k rZ.torsor.A rZ.torsor.A}
    {rQ : AffineRestriction Q.toBunPoint.torsor (prodChart j' Q.toBunPoint.algebra)}
    {δQ : Derivation k rQ.torsor.A rQ.torsor.A}
    (f : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ)
      r.torsor rZ.torsor)
    (hf : algHomEquivSpec f.toAlgHom ≫ r.point =
      rZ.point ≫ (LocalSystemPoint.restrictMap jU A).hom)
    (hfr : f.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e) δ δZ)
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S'))
      rZ.torsor rQ.torsor)
    (hg : algHomEquivSpec g.toAlgHom ≫ rZ.point = rQ.point ≫ m.toBunHom.torsor.hom)
    (hgr : g.IsRestriction 1 δZ δQ) :
    ∃ F : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom γ) r.torsor rQ.torsor,
      algHomEquivSpec F.toAlgHom ≫ r.point =
          rQ.point ≫ m.toBunHom.torsor.hom ≫ (LocalSystemPoint.restrictMap jU A).hom ∧
        F.IsRestriction (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S')
          ((1 : A.toBunPoint.algebra) ⊗ₜ e)) δ δQ := by
  have hχ : Algebra.TensorProduct.map m.toBunHom.map.hom γ =
      (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S')).comp
        (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ) :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  refine ⟨g.comp f (AlgHom.congr_fun hχ), ?_, fun a => ?_⟩
  · exact algHomEquivSpec_comp_points hf hg
  · show δQ (g.toAlgHom (f.toAlgHom a)) = _ * g.toAlgHom (f.toAlgHom (δ a))
    rw [hgr, map_one, one_mul, hfr, map_mul]
    exact congrArg (· * _) (g.map_algebraMap _)

/-- **The map of the torsors in the charts**, with the ratio of the fields as factor. -/
theorem exists_restrictionHom (w : algHomEquivSpec γ ≫ j = j' ≫ jU)
    (he : ∀ a, D' (γ a) = e * γ (D a))
    (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hA : A.connection.HasDerivation r δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D') δ')
    (hA' : C'.HasDerivation r' δ')
    (m : LocalSystemPoint.restrictObj jU A ⟶ ⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩)
    (hm : m.toBunHom.map = 𝟙 A.toBunPoint.algebra) :
    ∃ F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ)
        r.torsor r'.torsor,
      algHomEquivSpec F.toAlgHom ≫ r.point =
          r'.point ≫ m.toBunHom.torsor.hom ≫ (LocalSystemPoint.restrictMap jU A).hom ∧
        F.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e) δ δ' := by
  obtain ⟨rZ, δZ, hZ, hAZ⟩ :=
    LocalSystemPoint.exists_chartConnection j' D' (LocalSystemPoint.restrictObj jU A)
  obtain ⟨f, hf, hfr⟩ :=
    LocalSystemPoint.exists_hom_isRestriction_restrict A jU w he hδ hA hZ hAZ
  obtain ⟨g, hg, hgr⟩ := LocalSystemPoint.exists_hom_isRestriction
    (Q := ⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩) (r' := r') m hZ hAZ hδ' hA'
  have h := exists_restrictionHom_comp (Q := ⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩) (rQ := r') m f hf
    hfr g hg hgr
  obtain ⟨F, hF, hFr⟩ := h
  have hid : m.toBunHom.map.hom = AlgHom.id k A.toBunPoint.algebra := by rw [hm]; rfl
  have h₁ : ∀ b, Algebra.TensorProduct.map m.toBunHom.map.hom γ b =
      Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ b := fun b =>
    congrArg (fun f : A.toBunPoint.algebra →ₐ[k] A.toBunPoint.algebra =>
      Algebra.TensorProduct.map f γ b) hid
  have h₂ : Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S')
      ((1 : A.toBunPoint.algebra) ⊗ₜ[k] e) = (1 : A.toBunPoint.algebra) ⊗ₜ e :=
    congrArg (fun f : A.toBunPoint.algebra →ₐ[k] A.toBunPoint.algebra => f 1 ⊗ₜ[k] e) hid
  exact ⟨⟨F.toAlgHom, F.isEquivariant,
    fun b => (F.map_algebraMap b).trans (congrArg (algebraMap _ r'.torsor.A) (h₁ b))⟩, hF,
    fun a => (hFr a).trans (congrArg (algebraMap _ r'.torsor.A · * _) h₂)⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
