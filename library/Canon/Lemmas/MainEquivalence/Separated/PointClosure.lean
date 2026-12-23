/-
The closure of a point of a scheme with values in an algebra.
-/
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# The closure of a point with values in an algebra

The closure of the image of an affine scheme in a quasi-separated scheme is, on an affine open
subscheme that contains the image, the set of zeros of the functions that vanish on it.

## Main results

* `MainEquivalence.exists_lift_imageι_iff`: the points of the closure on an affine open subscheme.
* `MainEquivalence.exists_closure`: the closure over a base.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace MainEquivalence

/-- Kernels of maps of affine schemes are those of the maps of rings. -/
theorem ker_specMap_le_iff {T C B : CommRingCat.{u}} (φ : T ⟶ C) (F : T ⟶ B) :
    (Spec.map φ).ker ≤ (Spec.map F).ker ↔ RingHom.ker φ.hom ≤ RingHom.ker F.hom := by
  have key : ∀ {D : CommRingCat.{u}} (f : T ⟶ D) (a : Γ(Spec T, ⊤)),
      a ∈ (Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top _⟩ ↔
        f.hom ((Scheme.ΓSpecIso T).hom.hom a) = 0 := fun {D} f a => by
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
    have h := congrArg (fun g => g.hom a) (Scheme.ΓSpecIso_naturality f)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [← h]
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso D).hom).1).symm
  refine ⟨fun h a ha => ?_, fun h => Scheme.IdealSheafData.le_of_isAffine fun a ha => ?_⟩
  · obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso T).hom).2 a
    exact (key F b).1 (h _ ((key φ b).2 ha))
  · exact (key F a).2 (h ((key φ a).1 ha))

/-- **In an affine open subscheme the closure of a map is given by its kernel.** -/
theorem exists_lift_imageι_iff {Y : Scheme.{u}} [QuasiSeparatedSpace Y] {T C B : CommRingCat.{u}}
    (i : Spec T ⟶ Y) [IsOpenImmersion i] (φ : T ⟶ C) (F : T ⟶ B) :
    (∃ w, w ≫ (Spec.map φ ≫ i).imageι = Spec.map F ≫ i) ↔
      RingHom.ker φ.hom ≤ RingHom.ker F.hom := by
  rw [← ker_specMap_le_iff]
  refine ⟨fun ⟨w, hw⟩ => Scheme.IdealSheafData.le_of_isAffine ?_, fun h => ?_⟩
  · have h : (Spec.map φ ≫ i).ker ≤ (Spec.map F ≫ i).ker := by
      rw [← hw, ← (Spec.map φ ≫ i).ker.ker_subschemeι]
      exact Scheme.Hom.le_ker_comp _ _
    have key : ∀ {D : CommRingCat.{u}} (f : T ⟶ D),
        (Spec.map f).ker.ideal ⟨⊤, isAffineOpen_top _⟩ = ((Spec.map f ≫ i).ker.ideal
          ⟨i ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion _⟩).comap
            (i.appIso ⊤).inv.hom := fun {D} f =>
      Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (Spec.map f ≫ i) (Spec.map f) (𝟙 _) i
        (IsPullback.of_vert_isIso_mono ⟨by simp⟩) _
    rw [key, key]
    exact Ideal.comap_mono (h _)
  · refine ⟨IsClosedImmersion.lift _ (Spec.map F ≫ i) ?_, IsClosedImmersion.lift_fac _ _ _⟩
    rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_ker,
      ← Scheme.IdealSheafData.map_ker]
    exact Scheme.IdealSheafData.map_mono i h

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [QuasiSeparatedSpace P.left]
  {C : Type u} [CommRing C] [Algebra k C]

/-- **The closure of a point with values in an algebra**: on an affine open subscheme through which
the point factors it is given by the kernel. -/
theorem exists_closure (q : (Spec (.of C)).asOver (Spec (.of k)) ⟶ P) :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (j : Z ⟶ P), Mono j ∧
      ∀ {T : Type u} [CommRing T] [Algebra k T] (i : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P)
        [IsOpenImmersion i.left] (φ : T →ₐ[k] C), algHomEquivSpec φ ≫ i = q →
        ∀ {B : Type u} [CommRing B] [Algebra k B] (F : T →ₐ[k] B),
          (∃ w, w ≫ j = algHomEquivSpec F ≫ i) ↔ ∀ a, φ a = 0 → F a = 0 := by
  let j : Over.mk (q.left.imageι ≫ P.hom) ⟶ P := Over.homMk q.left.imageι
  have hj : Mono j :=
    have : Mono ((Over.forget _).map j) := inferInstanceAs (Mono q.left.imageι)
    (Over.forget _).mono_of_mono_map this
  refine ⟨_, j, hj, fun {T} _ _ i hi φ hφ {B} _ _ F => ?_⟩
  subst hφ
  let i' : Spec (.of T) ⟶ P.left := i.left
  have : IsOpenImmersion i' := hi
  refine Iff.trans ⟨fun ⟨w, hw⟩ => ⟨w.left, congrArg CommaMorphism.left hw⟩, fun ⟨w, hw⟩ => ?_⟩
    (exists_lift_imageι_iff i' (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom F.toRingHom))
  refine ⟨Over.homMk w ?_, Over.OverMorphism.ext hw⟩
  have h := Over.w (algHomEquivSpec F ≫ i)
  rw [Over.comp_left] at h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.hom) hw).trans h)

end MainEquivalence
