import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PointSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.CouniversalPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ExchangeSection
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TwistedPullback

/-!
# Coefficients as fibres of relative coefficients

The functor that a sheaf `y` on `W` corepresents is the fibre at a point `x` of `T` of the one that
its pullback to `W × T` corepresents over `T`, if pullback from the point to `T` universally has a
left adjoint.

## Main results

* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_coefficient_point`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory SSet Simplicial CartesianMonoidalCategory
open Opposite (op)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}

/-- A functor into a family of sheaves that tensors pullbacks with a sheaf does so in the monoidal
homotopy categories. -/
theorem nonempty_iso_of_twistedPullback {m} (h : (qcohMonoidal hm Z).IsTensorProduct m)
    {f : Z ⟶ T} {K : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {D : SSet.{u + 1}}
    {κ : (QCoh T : SSet.{u + 1}) ⟶ D} {ι : D ⟶ (QCoh Z : SSet.{u + 1})}
    (hκ : AreNaturallyEquivalent (κ ≫ ι) (Tori.twistedPullback hm f m K).hom) :
    Nonempty ((hoFunctor.map κ).toFunctor ⋙ (hoFunctor.map ι).toFunctor ⋙ hoToColours hm Z ≅
      hoToColours hm T ⋙ pullbackColourMap hm f ⋙
        tensorRight ((hoToColours hm Z).obj (hoObj K))) := by
  have := quasicategory_qcoh Z
  have := quasicategory_qcoh T
  obtain ⟨i⟩ := hκ.nonempty_iso_hoFunctor
  obtain ⟨j⟩ := nonempty_tensorRight_iso (C := qcohMonoidal hm Z) h K
  have e₁ := congrArg Cat.Hom.toFunctor (hoFunctor.map_comp κ ι)
  have e₂ := congrArg Cat.Hom.toFunctor
    (hoFunctor.map_comp (underlyingPullback f) (lift (𝟙 _) (SSet.const K) ≫ m))
  exact ⟨Functor.isoWhiskerRight (eqToIso e₁.symm ≪≫ i ≪≫ eqToIso e₂) (hoToColours hm Z) ≪≫
    Functor.isoWhiskerLeft (hoPullback f) j.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Tori.hoToColoursSquare hm f) _ ≪≫
    Functor.associator _ _ _⟩

variable {A B : SSet.{u + 1}} {ιA : A ⟶ (QCoh W : SSet.{u + 1})} {ιB : B ⟶ (QCoh Z : SSet.{u + 1})}
  [(hoFunctor.map ιA).toFunctor.Full] [(hoFunctor.map ιA).toFunctor.Faithful]
  [(hoFunctor.map ιB).toFunctor.Full] [(hoFunctor.map ιB).toFunctor.Faithful]

/-- Coefficients at `y` are kept by pullback from the point, in full subcategories. -/
theorem exists_pointSquare (hT : IsUniversallyLeftAdjointable (toPoint T))
    (hZ : IsIso (prod.lift w p)) {mW mZ} (hW : (qcohMonoidal hm W).IsTensorProduct mW)
    (hZ' : (qcohMonoidal hm Z).IsTensorProduct mZ) {y : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ A}
    (hΨ : AreNaturallyEquivalent (Ψ ≫ ιA) (Tori.twistedPullback hm (toPoint W) mW y).hom)
    {κ : (QCoh T : SSet.{u + 1}) ⟶ B} (hκ : AreNaturallyEquivalent (κ ≫ ιB)
      (Tori.twistedPullback hm p mZ ((underlyingPullback w).app _ y)).hom)
    {a : A ⟶ B} (ha : a ≫ ιB = ιA ≫ underlyingPullback w) :
    ∃ i : hoPullback (toPoint T) ⋙ (hoFunctor.map κ).toFunctor ≅
        (hoFunctor.map Ψ).toFunctor ⋙ (hoFunctor.map a).toFunctor,
      ∀ {E F} {θ : (hoFunctor.map Ψ).toFunctor.obj E ⟶ F},
        (∀ U, Function.Bijective fun φ : U ⟶ E => (hoFunctor.map Ψ).toFunctor.map φ ≫ θ) →
        ∀ U, Function.Bijective fun φ : U ⟶ (hoPullback (toPoint T)).obj E =>
          (hoFunctor.map κ).toFunctor.map φ ≫ i.hom.app E ≫ (hoFunctor.map a).toFunctor.map θ := by
  have hU (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  obtain ⟨i₀, h₀⟩ := exists_couniversalSquare_point hT hZ ((hoToColours hm W).obj (hoObj y))
  obtain ⟨sκ⟩ := nonempty_iso_of_twistedPullback hZ' hκ
  obtain ⟨sΨ⟩ := nonempty_iso_of_twistedPullback hW hΨ
  have e : (hoFunctor.map a).toFunctor ⋙ (hoFunctor.map ιB).toFunctor =
      (hoFunctor.map ιA).toFunctor ⋙ hoPullback w := by
    rw [← Cat.Hom.comp_toFunctor, ← hoFunctor.map_comp, ha, hoFunctor.map_comp]
    rfl
  exact exists_couniversalSquare (Tori.hoToColoursSquare hm (toPoint T)) (sκ ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso
        ((Tori.hoToColoursSquare hm w).app (hoObj y))))) sΨ
    (Functor.isoWhiskerRight (eqToIso e) (hoToColours hm Z) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (hoFunctor.map ιA).toFunctor (Tori.hoToColoursSquare hm w) ≪≫
      (Functor.associator _ _ _).symm) (i' := i₀) fun h => h₀ h

/-- **The coefficient at a compact object is the fibre of its relative coefficient.** -/
theorem areNaturallyEquivalent_coefficient_point (hT : IsUniversallyLeftAdjointable (toPoint T))
    (hZ : IsIso (prod.lift w p)) (x : point k ⟶ T) {mW mZ}
    (hW : (qcohMonoidal hm W).IsTensorProduct mW) (hZ' : (qcohMonoidal hm Z).IsTensorProduct mZ)
    {y : (QCoh W : SSet.{u + 1}) _⦋0⦌} [hA : Quasicategory A] [hB : Quasicategory B]
    {Ψ : underlyingQCat (qcohMonoidal hm (point k)) ⟶ ⟨A, hA⟩} {G}
    (adj : InfinityCat.Adjunction Ψ G)
    (hΨ : AreNaturallyEquivalent (Ψ.hom ≫ ιA) (Tori.twistedPullback hm (toPoint W) mW y).hom)
    {κ : underlyingQCat (qcohMonoidal hm T) ⟶ ⟨B, hB⟩} {R} (adj' : InfinityCat.Adjunction κ R)
    (hκ : AreNaturallyEquivalent (κ.hom ≫ ιB)
      (Tori.twistedPullback hm p mZ ((underlyingPullback w).app _ y)).hom)
    {a : A ⟶ B} (ha : a ≫ ιB = ιA ≫ underlyingPullback w)
    (hB' : ∀ {f g : (QCoh (point k) : SSet.{u + 1}) ⟶ B},
      AreNaturallyEquivalent (f ≫ ιB) (g ≫ ιB) → AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent G.hom (a ≫ R.hom ≫ underlyingPullback x) := by
  have := quasicategory_qcoh W
  have := quasicategory_qcoh Z
  have := quasicategory_qcoh T
  have := quasicategory_qcoh (point k)
  let a' : (⟨A, hA⟩ : SSet.QCat.{u + 1}) ⟶ ⟨B, hB⟩ := ObjectProperty.homMk a
  let P : underlyingQCat (qcohMonoidal hm (point k)) ⟶ underlyingQCat (qcohMonoidal hm T) :=
    ObjectProperty.homMk (underlyingPullback (toPoint T))
  let X : underlyingQCat (qcohMonoidal hm T) ⟶ underlyingQCat (qcohMonoidal hm (point k)) :=
    ObjectProperty.homMk (underlyingPullback x)
  have hx : underlyingPullback (toPoint T) ≫ underlyingPullback x = 𝟙 _ := by
    rw [← underlyingPullback_comp, toPoint_ext (x ≫ toPoint T) (𝟙 _), underlyingPullback_id]
  -- the section
  obtain ⟨s, hs⟩ : ∃ s : W ⟶ Z, s ≫ prod.lift w p = prod.lift (𝟙 W) (toPoint W ≫ x) :=
    ⟨prod.lift (𝟙 W) (toPoint W ≫ x) ≫ inv (prod.lift w p), by simp⟩
  have hsw : underlyingPullback w ≫ underlyingPullback s = 𝟙 _ := by
    rw [← underlyingPullback_comp, ← prod.lift_fst w p, reassoc_of% hs, prod.lift_fst,
      underlyingPullback_id]
  have hsp : s ≫ p = toPoint W ≫ x := by
    rw [← prod.lift_snd w p, reassoc_of% hs, prod.lift_snd]
  have hα : AreNaturallyEquivalent (P.hom ≫ κ.hom) (Ψ.hom ≫ a) := by
    refine hB' ?_
    have h₂ := hΨ.comp_right (underlyingPullback w)
    have h₃ := Tori.areNaturallyEquivalent_twistedPullback_comp hm (f := toPoint W) hW w hZ'
      (O := y) (pullbackClass_sheafClass w y).symm
    rw [toPoint_ext (w ≫ toPoint W) (p ≫ toPoint T)] at h₃
    rw [Category.assoc, Category.assoc, ha]
    refine (hκ.comp_left (underlyingPullback (toPoint T))).trans
      ((congrArg (AreNaturallyEquivalent · _) ?_).mp (h₃.symm.trans h₂.symm))
    exact (congrArg (· ≫ _) (underlyingPullback_comp p (toPoint T))).trans (Category.assoc _ _ _)
  obtain ⟨i, hi⟩ := exists_pointSquare hT hZ hW hZ' hΨ hκ ha
  have hy : (underlyingPullback s).app (op ⦋0⦌) ((underlyingPullback w).app _ y) = y :=
    congrArg (fun φ => φ.app (op ⦋0⦌) y) hsw
  have hc {Q R S V : SSet.{u + 1}} (f : Q ⟶ R) (g : R ⟶ S) (h : S ⟶ V) :
      (hoFunctor.map (f ≫ g ≫ h)).toFunctor = (hoFunctor.map f).toFunctor ⋙
        (hoFunctor.map g).toFunctor ⋙ (hoFunctor.map h).toFunctor := by
    rw [hoFunctor.map_comp, hoFunctor.map_comp]
    rfl
  have h₁ := Tori.areNaturallyEquivalent_twistedPullback_comp hm (f := p) hZ' s hW
    (O := (underlyingPullback w).app _ y) (N := y) (by rw [pullbackClass_sheafClass, hy])
  have h₂ : AreNaturallyEquivalent (κ.hom ≫ ιB ≫ underlyingPullback s)
      (underlyingPullback x ≫ Ψ.hom ≫ ιA) := by
    rw [hsp] at h₁
    refine ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mp
      (hκ.comp_right (underlyingPullback s))).trans (h₁.trans ?_)
    refine ((congrArg (AreNaturallyEquivalent _) ?_).mp (hΨ.comp_left (underlyingPullback x))).symm
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (underlyingPullback_comp (toPoint W) x).symm)
  obtain ⟨ρ⟩ := h₂.nonempty_iso_hoFunctor
  have hε : a ≫ ιB ≫ underlyingPullback s = ιA := by
    rw [← Category.assoc, ha, Category.assoc, hsw, Category.comp_id]
  have hθ F U := (congrArg Function.Bijective (funext fun φ =>
    adj.homotopyCategoryAdjunction.homEquiv_counit (X := U) (Y := F) (g := φ))).mp
      (adj.homotopyCategoryAdjunction.homEquiv U F).symm.bijective
  have e := congrArg (fun f => (hoFunctor.map f).toFunctor) hx
  rw [hoFunctor.map_comp, hoFunctor.map_id] at e
  exact areNaturallyEquivalent_of_isIso_map adj adj' (P := P) (a := a') (x := X)
    (hx ▸ areNaturallyEquivalent_refl _) hα fun α F => isIso_map_homEquiv
      (ι := (hoFunctor.map ιA).toFunctor) (eqToIso e) (eqToIso ((hc _ _ _).symm.trans
        (congrArg (fun f => (hoFunctor.map f).toFunctor) hε)))
      (eqToIso (hc _ _ _).symm ≪≫ ρ ≪≫ eqToIso (hc _ _ _)) (i := i) (hθ F) (hi (hθ F)) α _

end SatakeTheory.CoarseFunctor
