import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SubmoduleFunctor
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.DiscBand
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.BeilinsonDrinfeld.OrderLattice

/-!
# The functor of admissible lattices

For a group with a generating matrix of coefficients and a normalised integral, the admissible
lattices in `R((t))ⁿ` form a functor of the algebra `R`. Those in a band are the points of a
projective scheme.

## Main definitions

* `HopfAlgebra.MatrixModel.latticeFunctor`: the admissible lattices over the disc.
* `HopfAlgebra.MatrixModel.bandFunctor`: those in a band.

## Main results

* `HopfAlgebra.MatrixModel.exists_bandScheme`: a band is a projective scheme.
-/

noncomputable section

universe u

open CategoryTheory Opposite PowerSeries AlgebraicGeometry RightComodule

namespace SatakePackage.LaurentSeries

open _root_.LaurentSeries

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- Changing coefficients along the identity. -/
theorem mapCoeffAlgHom_id :
    mapCoeffAlgHom (AlgHom.id k R) = AlgHom.id k (LaurentSeries R) :=
  AlgHom.ext fun x ↦ HahnSeries.ext (funext fun j ↦ by simp)

/-- Changing coefficients twice. -/
theorem mapCoeffAlgHom_comp {R' R'' : Type*} [CommRing R'] [Algebra k R'] [CommRing R'']
    [Algebra k R''] (g : R' →ₐ[k] R'') (f : R →ₐ[k] R') :
    mapCoeffAlgHom (g.comp f) = (mapCoeffAlgHom g).comp (mapCoeffAlgHom f) :=
  AlgHom.ext fun x ↦ HahnSeries.ext (funext fun j ↦ by simp)

end SatakePackage.LaurentSeries

namespace SatakePackage.HopfAlgebra

open _root_.HopfAlgebra

open SatakePackage

section MapLattice

variable {k : Type*} [Field k] {S K : Type*} [CommRing S] [CommRing K] [Algebra S K] [Algebra k K]
  {n : ℕ} (Λ : Submodule S (Fin n → K))

/-- The image of a submodule along the identity. -/
theorem mapLattice_id : mapLattice S (AlgHom.id k K) Λ = Λ := by
  refine (congrArg (Submodule.span S) ?_).trans (Submodule.span_eq Λ)
  exact Set.image_id' _

variable {S' K' : Type*} [CommRing S'] [CommRing K'] [Algebra S' K'] [Algebra k K']
  {S'' K'' : Type*} [CommRing S''] [CommRing K''] [Algebra S'' K''] [Algebra k K'']
  {ψ : K →ₐ[k] K'} {ψ' : K' →ₐ[k] K''}
  (hψ' : ∀ s : S', ψ' (algebraMap S' K' s) ∈ (algebraMap S'' K'').range)

include hψ'

/-- The image of a submodule along a composite. -/
theorem mapLattice_mapLattice :
    mapLattice S'' ψ' (mapLattice S' ψ Λ) = mapLattice S'' (ψ'.comp ψ) Λ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, hw, rfl⟩
    change ψ' ∘ w ∈ mapLattice S'' (ψ'.comp ψ) Λ
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨w, hw, rfl⟩ := h; exact comp_mem_mapLattice (ψ'.comp ψ) hw
    | zero => convert zero_mem (mapLattice S'' (ψ'.comp ψ) Λ); exact funext fun _ ↦ map_zero ψ'
    | add a b _ _ ha hb => convert add_mem ha hb; exact funext fun _ ↦ map_add ψ' _ _
    | smul s a _ ha =>
      obtain ⟨t, ht⟩ := hψ' s
      have he : ψ' ∘ (s • a) = t • (ψ' ∘ a) := funext fun i ↦ by
        show ψ' (s • a i) = t • ψ' (a i)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ht]
      exact he ▸ Submodule.smul_mem _ t ha
  · rintro _ ⟨w, hw, rfl⟩
    exact comp_mem_mapLattice ψ' (comp_mem_mapLattice ψ hw)

end MapLattice

namespace MatrixModel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (M : MatrixModel k H)

/-- The admissible lattices over the disc with coefficients in `R`. -/
def IsDiscLattice {R : Type u} [CommRing R] [Algebra k R]
    (Λ : Submodule R⟦X⟧ (Fin M.n → LaurentSeries R)) : Prop :=
  IsFrameLattice Λ ∧ IsAdmissible k M.c Λ

/-- The image of an admissible lattice is admissible. -/
theorem IsDiscLattice.map {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') {Λ : Submodule R⟦X⟧ (Fin M.n → LaurentSeries R)} (h : M.IsDiscLattice Λ) :
    M.IsDiscLattice (mapLattice R'⟦X⟧ (LaurentSeries.mapCoeffAlgHom φ) Λ) := by
  obtain ⟨⟨m, v, ξ, hv, hξ, hres⟩, hadm⟩ := h
  exact ⟨isFrameLattice_mapLattice (LaurentSeries.mapCoeffAlgHom_mem_range φ)
      ⟨m, v, ξ, hv, hξ, hres⟩,
    hadm.map hv hξ hres M.isIntegral M.isComatrix (LaurentSeries.mapCoeffAlgHom_mem_range φ)⟩

/-- The **functor of admissible lattices** in `R((t))ⁿ`. -/
def latticeFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := {Λ : Submodule (R : Type u)⟦X⟧ (Fin M.n → LaurentSeries R) // M.IsDiscLattice Λ}
  map φ := TypeCat.ofHom fun Λ ↦ ⟨_, Λ.2.map M φ.hom⟩
  map_id R := by
    refine ConcreteCategory.hom_ext _ _ fun Λ ↦ Subtype.ext ?_
    show mapLattice _ (LaurentSeries.mapCoeffAlgHom (AlgHom.id k R)) _ = _
    rw [LaurentSeries.mapCoeffAlgHom_id]
    exact mapLattice_id _
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun Λ ↦ Subtype.ext ?_
    show mapLattice _ (LaurentSeries.mapCoeffAlgHom (g.hom.comp f.hom)) _ = _
    rw [LaurentSeries.mapCoeffAlgHom_comp]
    exact (mapLattice_mapLattice _ (LaurentSeries.mapCoeffAlgHom_mem_range g.hom)).symm

/-- The image of a lattice in a band stays in it. -/
theorem inBand_map {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') {N : ℕ} {Λ : M.latticeFunctor.obj R}
    (h : InBand (X : (R : Type u)⟦X⟧) N Λ.1) :
    InBand (X : (R' : Type u)⟦X⟧) N (M.latticeFunctor.map φ Λ).1 :=
  let : Algebra R R' := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (φ.hom.commutes c).symm
  h.mapLattice (X : (R : Type u)⟦X⟧) (DiscBand.coeffHom_algebraMap (k := k))
    (PowerSeries.map_X _)

/-- The admissible lattices in a band, as a subfunctor. -/
def bandSubfunctor (N : ℕ) : Subfunctor M.latticeFunctor where
  obj R := {Λ | InBand (X : (R : Type u)⟦X⟧) N Λ.1}
  map φ _ hΛ := M.inBand_map φ hΛ

/-- The **functor of admissible lattices in a band** `tᴺ R⟦t⟧ⁿ ⊆ Λ ⊆ t⁻ᴺ R⟦t⟧ⁿ`. -/
abbrev bandFunctor (N : ℕ) : CommAlgCat.{u} k ⥤ Type u :=
  (M.bandSubfunctor N).toFunctor

open Grassmannian in
/-- **A band of admissible lattices is a projective scheme.** -/
theorem exists_bandScheme (N : ℕ) : ∃ Z : Over (Spec (CommRingCat.of k)),
    (∀ q : Z ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))), IsProjectiveOver q) ∧
      Nonempty ((Scheme.schemePoints (CommRingCat.of k)).obj Z ≅ M.bandFunctor N) := by
  obtain ⟨Z, q, ⟨m, g, hg, hgq⟩, e, -, henat⟩ := exists_projective_submoduleFunctor
    (ι := ULift.{u} (Fin (2 * N)) × Fin M.n) (p := 𝟙 (Spec (CommRingCat.of k)))
    (fun A _ _ _ P ↦ DiscBand.IsBandCoords A N k M.c P)
    (fun A _ _ x P hP ↦ by
      obtain ⟨Λ, hband, hfr, -, rfl⟩ := hP
      exact (DiscBand.projective_quotient_bandCoords hband hfr).1)
    (fun A _ _ x P _ ↦ DiscBand.exists_ideal_isBandCoords M.isIntegral M.isComatrix P)
  let Zo : Over (Spec (CommRingCat.of k)) := Over.mk (q ≫ 𝟙 _)
  refine ⟨Zo, fun q' ↦ ⟨m, g, hg, hgq.trans ?_⟩, ?_⟩
  · exact ((Category.comp_id _).symm.trans (Over.w q').symm).trans (Category.comp_id _)
  have x₀ : ∀ (A : CommAlgCat.{u} k), BasePoint (𝟙 (Spec (CommRingCat.of k))) A := fun A ↦
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k A)), Category.comp_id _⟩
  have hx : ∀ (A : CommAlgCat.{u} k) (x : BasePoint (𝟙 (Spec (CommRingCat.of k))) A),
      x = x₀ A := fun A x ↦ Subtype.ext (((Category.comp_id _).symm.trans x.2).trans
      ((Category.comp_id _).symm.trans (x₀ A).2).symm)
  let F : ∀ A : CommAlgCat.{u} k, (M.bandFunctor N).obj A →
      ((Scheme.schemePoints (CommRingCat.of k)).obj Zo).obj A := fun A Λ ↦
    let h := (e A).symm ⟨(x₀ A, DiscBand.bandCoords A N Λ.1.1),
      ⟨Λ.1.1, Λ.2, Λ.1.2.1, Λ.1.2.2, rfl⟩⟩
    Over.homMk h.1 h.2
  have hF : ∀ (A : CommAlgCat.{u} k) (Λ : (M.bandFunctor N).obj A) h,
      (e A ⟨(F A Λ).left, h⟩).1.2 = DiscBand.bandCoords A N Λ.1.1 := fun A Λ h ↦
    congrArg (fun xN ↦ xN.1.2) (Equiv.apply_symm_apply (e A) _)
  have hbij : ∀ A, Function.Bijective (F A) := fun A ↦ by
    refine ⟨fun Λ Λ' h ↦ ?_, fun z ↦ ?_⟩
    · have h1 := hF A Λ (Over.w _)
      have h2 := hF A Λ' (Over.w _)
      simp only [h] at h1
      exact Subtype.ext (Subtype.ext (DiscBand.bandCoords_injective Λ.2 Λ'.2 (h1.symm.trans h2)))
    · obtain ⟨Λ, hband, hfr, hadm, hcoords⟩ := (e A ⟨z.left, Over.w z⟩).2
      refine ⟨⟨⟨Λ, hfr, hadm⟩, hband⟩, Over.OverMorphism.ext ?_⟩
      refine congrArg Subtype.val
          ((Equiv.symm_apply_eq (e A)).mpr (?_ : _ = e A ⟨z.left, Over.w z⟩))
      exact Subtype.ext (Prod.ext (hx A _).symm hcoords)
  have hnat : ∀ {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (Λ : (M.bandFunctor N).obj A),
      F B ((M.bandFunctor N).map φ Λ) =
        ((Scheme.schemePoints (CommRingCat.of k)).obj Zo).map φ (F A Λ) := fun {A B} φ Λ ↦ by
    let : Algebra A B := φ.hom.toRingHom.toAlgebra
    have : IsScalarTower k A B := .of_algebraMap_eq fun c ↦ (φ.hom.commutes c).symm
    refine Over.OverMorphism.ext ?_
    have hmap := henat A B ⟨(F A Λ).left, Over.w (F A Λ)⟩
    have hmap' := hmap.trans ((congrArg (extendSubmodule (B : Type u)) (hF A Λ (Over.w _))).trans
      (DiscBand.bandCoords_mapLattice (k := k) Λ.2).symm)
    refine congrArg Subtype.val ((Equiv.symm_apply_eq (e B)).mpr (?_ : _ = e B
      (BasePoint.map (IsScalarTower.toAlgHom k A B) ⟨(F A Λ).left, Over.w (F A Λ)⟩)))
    exact Subtype.ext (Prod.ext (hx B _).symm hmap'.symm)
  refine ⟨(NatIso.ofComponents (fun A ↦ (Equiv.ofBijective _ (hbij A)).toIso) fun {A B} φ ↦
      ?_).symm⟩
  exact ConcreteCategory.hom_ext _ _ fun Λ ↦ hnat φ Λ

end MatrixModel

end SatakePackage.HopfAlgebra

end
