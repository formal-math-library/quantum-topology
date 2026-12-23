import Canon.Lemmas.ClassicalLanglands.Koszul.QuotientArrows
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.SliceArrows

/-!
# Arrows on a slice, naturally

The arrows from a module of rank one to the restrictions of complexes over the differential
operators to a slice are those from the Koszul complex of the operators of the slice to the
complexes, up to translation, naturally in the complexes.

## Main results

* `SatakeTheory.CoarseFunctor.haveSameArrows_derivedPullback`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals DerivedCategory
open CochainComplex.SemifreeResolution (augmentation quasiIso_augmentation_app)
open PointModels (inverseImageComplexes)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback isInverseImageAlong_derivedPullback)

namespace SatakeTheory.CoarseFunctor

attribute [local instance] functionsModule

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A] {m n : ℕ}
  {c : CoordinateSystem k R (Fin n)} {σ : Fin m ↪o Fin n} {c' : CoordinateSystem k A (Fin m)}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Arrows from Koszul complexes to resolutions of complexes** and to their restrictions to a
slice. -/
theorem haveSameArrows_inverseImageComplexes (h : Function.Surjective (algebraMap R A))
    (hker : RingHom.ker (algebraMap R A) = Ideal.span (c.coord '' (Set.range σ)ᶜ))
    (hc' : ∀ i, c'.coord i = algebraMap R A (c.coord (σ i))) (a : Fin n → k) {d d' : ℤ}
    (hd : d + m = d' + n) :
    let S := CochainComplex.SemifreeResolution.functor (differentialOperators k R)
    HaveSameArrows (S ⋙ Q ⋙ shiftFunctor _ d)
      (Koszul.freeObject (sliceOperator c (Set.range σ) a) (commute_sliceOperator _ a))
      ((S ⋙ inverseImageComplexes k R A) ⋙ Q ⋙ shiftFunctor _ d')
      (Koszul.freeObject (sliceOperator c' Set.univ (a ∘ σ)) (commute_sliceOperator _ _)) := by
  intro S
  let s : Finset (Fin n) := (Finset.univ.map σ.toEmbedding)ᶜ
  have hs (i : Fin n) : i ∈ s ↔ i ∉ Set.range σ := by simp [s]
  have h1 (l : Fin n) (hl : l ∉ Set.range σ) : IsScalarTower.toAlgHom k R A (c.coord l) = 0 :=
    hker.ge (Ideal.subset_span (Set.mem_image_of_mem _ hl))
  refine Koszul.haveSameArrows_freeObject σ hs _ _ (fun K l i hi t ht hit x hx => ?_)
    (fun K l => inverseImageUnit A ((S.obj K).X l)) (fun K l => inverseImageUnit_surjective _ h)
    (fun K l x => ?_) (fun K l j x => ?_) (fun K i j x => rfl) (fun K K' u l x => rfl) hd
  · have := projective_semifreeResolution K l
    rw [mem_imageSum_sliceEnd_iff fun i hi => (hs i).1 (ht hi)] at hx ⊢
    refine mem_smul_top_of_mulOperator_coord_smul_mem c (s := t) hit ?_
    rwa [← sliceOperator_of_notMem (a := a) ((hs i).1 hi)]
  · refine (Algebra.one_tmul_eq_zero_iff_of_surjective h x).trans ?_
    rw [mem_imageSum_sliceEnd_iff fun i => (hs i).1, hker,
      show (s : Set (Fin n)) = (Set.range σ)ᶜ from Set.ext hs]
  · exact smul_inverseImageUnit _ (sliceOperator_comp (σ := σ.toEmbedding) h1 hc'
      (fun i => iff_of_true (Set.mem_range_self i) trivial) (fun i => rfl) j) x

variable (c) {A : Type u} [CommRing A] [Algebra k A] {c' : CoordinateSystem k A (Fin m)}
  {f : R →ₐ[k] A}

/-- A module of rank one is the Koszul complex of the annihilators of a generator. -/
theorem nonempty_singleFunctor_iso_freeObject {E : ModuleCat.{u} (differentialOperators k A)}
    {g : E} (hg : ∀ x : E, ∃! r : A, mulOperator (k := k) r • g = x) {b : Fin m → k}
    (hb : ∀ i, c'.derivOperator i • g = algebraMap k (differentialOperators k A) (b i) • g) :
    Nonempty ((singleFunctor _ 0).obj E ≅
      Koszul.freeObject (sliceOperator c' Set.univ b) (commute_sliceOperator _ b)) := by
  have hk (x : k) : c'.differentialFrame.coeff (algebraMap k A x) = algebraMap k _ x :=
    mulOperator.commutes x
  obtain ⟨Ψ, hc, ho, hv⟩ := c'.differentialFrame.exists_frame_smul_eq_zero hg
    (a := fun i => algebraMap k A (b i)) (fun i => (hb i).trans (by rw [hk]))
  have h1 : Ψ.op = sliceOperator c' Set.univ b := funext fun i => (ho i).trans
    ((congrArg (c'.derivOperator i - ·) (hk _)).trans (sliceOperator_of_mem (Set.mem_univ i)).symm)
  obtain ⟨q, hq, hq'⟩ := Ψ.exists_leftInverse
  replace hg (x : E) : ∃! r : A, Ψ.coeff r • g = x := hc ▸ hg x
  obtain ⟨P, hP⟩ := Koszul.exists_projectiveResolution Ψ.op Ψ.op_commute hq hq'
    (fun x => (hg x).exists.imp' Ψ.coeff fun _ h => h) hv
    (fun _ => Ψ.exists_eq_sum_of_smul_eq_zero hg hv)
  have : IsIso (Q.map P.π') := (isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} _) _).2 inferInstance
  have h2 (v) (hv : ∀ i j, Commute (v i) (v j)) (h : Ψ.op = v) :
      Q.obj (P.complex.extend ComplexShape.embeddingDownNat) = Koszul.freeObject v hv := by
    subst h
    rw [hP]
    rfl
  exact ⟨(asIso (Q.map P.π')).symm ≪≫ eqToIso (h2 _ _ h1)⟩

/-- **Arrows on a slice**, naturally in the complexes. -/
theorem haveSameArrows_derivedPullback (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span (c.coord '' (Set.range σ)ᶜ))
    (hc' : ∀ i, c'.coord i = f (c.coord (σ i)))
    {E : ModuleCat.{u} (differentialOperators k A)} {g : E}
    (hg : ∀ x : E, ∃! r : A, mulOperator (k := k) r • g = x) {a : Fin n → k}
    (ha : ∀ i, c'.derivOperator i • g = algebraMap k (differentialOperators k A) (a (σ i)) • g)
    (j : ℤ) :
    HaveSameArrows (derivedPullback f) (((singleFunctor _ 0).obj E)⟦j⟧) (𝟭 _)
      ((Koszul.freeObject (sliceOperator c (Set.range σ) a)
        (commute_sliceOperator _ a))⟦j + m - n⟧) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨e⟩ := isInverseImageAlong_derivedPullback f
  obtain ⟨i⟩ := nonempty_singleFunctor_iso_freeObject hg ha
  let ε := Functor.whiskerRight (augmentation (differentialOperators k R)) Q
  have hε (K) : IsIso (ε.app K) :=
    (isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} (differentialOperators k R)) _).2
      (quasiIso_augmentation_app _ K)
  have := NatIso.isIso_of_isIso_app ε
  have h1 : HaveSameArrows (𝟭 _ ⋙ shiftFunctor _ (n - m - j : ℤ))
      (Koszul.freeObject (sliceOperator c (Set.range σ) a) (commute_sliceOperator _ a))
      (derivedPullback f ⋙ shiftFunctor _ (-j)) ((singleFunctor _ 0).obj E) :=
    .of_localization Q (HomologicalComplex.quasiIso _ _)
      (.trans (.of_iso (Functor.isoWhiskerRight (asIso ε).symm (shiftFunctor _ _)) (.refl _))
        ((haveSameArrows_inverseImageComplexes hf hker hc' a (by omega)).trans
          (.of_iso (Functor.isoWhiskerRight e.symm (shiftFunctor _ (-j))) i.symm)))
  exact ((HaveSameArrows.shift _ _ (neg_add_cancel j)).symm.trans h1.symm).trans
    (.shift _ _ (by omega))

end SatakeTheory.CoarseFunctor

end
