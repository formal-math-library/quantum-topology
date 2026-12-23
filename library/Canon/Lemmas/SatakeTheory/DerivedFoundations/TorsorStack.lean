import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorStack
import Canon.Lemmas.SatakeTheory.DerivedFoundations.EtaleFactors
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ProductSections
import Canon.Lemmas.SatakeTheory.DerivedFoundations.TorsorProduct

/-!
# Locally trivial torsors form a stack on ordinary algebras

Étale locally trivial torsors under an affine group over a finite product of algebras are the
families of such torsors over the factors.

## Main results

* `SatakeTheory.DerivedFoundations.hasClassicalProductDescent_torsors`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry HopfAlgebra
  HopfAlgebra.AffineTorsor

noncomputable section

namespace SatakeTheory.DerivedFoundations

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A torsor over a finite product whose restrictions to the factors are locally trivial is locally
trivial. -/
theorem isLocallyTrivial_of_pi {ι : Type} [Finite ι] {B : Type u} [CommRing B] [Algebra k B]
    {C : ι → Type u} [∀ i, CommRing (C i)] [∀ i, Algebra k (C i)] {π : ∀ i, B →ₐ[k] C i}
    (hπ : Function.Bijective fun b i ↦ π i b) {U : AffineTorsor k H B}
    {T : ∀ i, AffineTorsor k H (C i)} (e : ∀ i, Hom (π i) U (T i))
    (hT : ∀ i, (T i).IsLocallyTrivial) : U.IsLocallyTrivial := by
  have := Fintype.ofFinite ι
  choose S hS hkS f hf hf' V hV using hT
  have t : ∀ i, Hom (f i) (T i) (V i) := fun i ↦ (hV i).1.some
  have v : ∀ i, Hom (Algebra.ofId k (S i)) (unit k H) (V i) := fun i ↦ (hV i).2.some
  let F : B →ₐ[k] ∀ i, S i := AlgHom.pi fun i ↦ (f i).comp (π i)
  have hπ' : Function.Bijective fun b i ↦ (π i).toRingHom b := hπ
  have hF : F.toRingHom.Etale := etale_of_factors fun i ↦
    RingHom.Etale.stableUnderComposition (π i).toRingHom (f i).toRingHom
      (etale_factor (fun i ↦ (π i).toRingHom) hπ' i) (hf i)
  have hF' : F.toRingHom.FaithfullyFlat := by
    let _ : ∀ i, Algebra (C i) (S i) := fun i ↦ (f i).toRingHom.toAlgebra
    let _ : ∀ i, Algebra B (S i) := fun i ↦ ((f i).toRingHom.comp (π i).toRingHom).toAlgebra
    have : ∀ i, Module.FaithfullyFlat (C i) (S i) := hf'
    exact RingHom.faithfullyFlat_algebraMap_iff.2 (faithfullyFlat_pi hπ fun _ _ ↦ rfl)
  choose q _ using fun i ↦ exists_hom_trivial (H := H) (Pi.evalAlgHom k S i) (v i)
  obtain ⟨m, -, -⟩ := existsUnique_hom_of_pi (π := fun i ↦ Pi.evalAlgHom k S i)
    Function.bijective_id q (w := F) (χ := fun i ↦ (f i).comp (π i)) (fun _ _ ↦ rfl)
    fun i ↦ (t i).comp (e i) fun _ ↦ rfl
  exact ⟨∀ i, S i, inferInstance, inferInstance, F, hF, hF', trivial k H (∀ i, S i), ⟨m⟩,
    ⟨trivialisation k H _⟩⟩

variable (k H)

/-- Maps into a torsor over a finite product are families of maps. -/
theorem hasProductHoms_torsors : HasProductHoms (ClassicalPrestack.torsors k H) := by
  intro n a b c j hj w g hg
  have hg' : ∀ i x, (g i).base.hom x = (j i).base.hom (w.hom x) := fun i x ↦
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hg i)) x
  obtain ⟨m, hm, hu⟩ := existsUnique_hom_of_pi (π := fun i ↦ (j i).base.hom) hj
    (fun i ↦ (j i).map) (w := w.hom) (χ := fun i ↦ (g i).base.hom) hg' fun i ↦ (g i).map
  refine ⟨⟨w, m⟩, ⟨rfl, fun i ↦ LocallyTrivialTorsor.Hom.ext (hg i).symm (hm i)⟩, ?_⟩
  rintro ⟨w', m'⟩ ⟨rfl, hm'⟩
  exact LocallyTrivialTorsor.Hom.ext rfl (congrArg AffineTorsor.Hom.toAlgHom (hu m' fun i ↦
    congrArg (fun h : LocallyTrivialTorsor.Hom a (c i) ↦ h.map.toAlgHom) (hm' i)))

/-- Families of torsors over the factors of a finite product come from a torsor over it. -/
theorem hasProductPoints_torsors : HasProductPoints (ClassicalPrestack.torsors k H) := by
  intro n R c ε hε
  obtain ⟨U, ⟨e⟩⟩ := exists_product (π := fun i ↦ (ε i).hom) hε fun i ↦
    LocallyTrivialTorsor.torsor (c i)
  exact ⟨⟨R, U, isLocallyTrivial_of_pi hε e fun i ↦ LocallyTrivialTorsor.isLocallyTrivial (c i)⟩,
    fun i ↦ ⟨ε i, e i⟩, rfl, fun i ↦ (Category.id_comp (ε i)).symm⟩

/-- **Locally trivial torsors over a finite product of algebras are families of such torsors.** -/
theorem hasClassicalProductDescent_torsors :
    HasClassicalProductDescent (Over.mk (ClassicalPrestack.torsors k H).pointsProjection) :=
  hasClassicalProductDescent_pointsProjection (hasProductHoms_torsors k H)
    (hasProductPoints_torsors k H)

end SatakeTheory.DerivedFoundations
