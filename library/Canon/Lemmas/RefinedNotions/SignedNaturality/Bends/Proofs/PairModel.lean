/-
The objects of pairs of handlebodies with signs over one surface of each genus.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.MonoBirth
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.PairComposites
import Canon.Lemmas.RefinedNotions.SignedNaturality.Twists.Proofs.TwistedSums
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairModel

/-!
# The model of a theory of surfaces

Over one surface of each genus a pair of handlebodies with signs has its object in a theory of
surfaces, with the isomorphisms of diffeomorphisms and of bends, and the morphisms of exchanges.
They are a model of a theory of bends.

## Main definitions

* `RefinedNotions.SignedNaturality.SurfaceNecks.bendIso`: the isomorphism of a bend;
* `RefinedNotions.SignedNaturality.SurfaceNecks.pairModel`: the objects over the model surfaces.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding pairModel
open BasedSurface
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {C : Type u} [Category.{v} C]
  {T : SurfaceTheory f C} (B : SurfaceNecks T) (S : ModelStage)

variable (T) in
/-- The object of a pair of handlebodies over a stage. -/
abbrev SurfaceTheory.stageObj (P : SignedPair S.surface) : C := T.pairObj P (S.vertex f P.chern)

variable (T) in
/-- The isomorphism of a diffeomorphism. -/
def SurfaceTheory.stageMap (φ : Diffeo S.surface S.surface) {P P' : SignedPair S.surface}
    (h : P.move φ = P') : T.stageObj S P ≅ T.stageObj S P' :=
  T.pairMap S.k_eq_one S.k_eq_one S.isReadOn_chart S.isReadOn_chart h (S.vertex f P.chern)
    (S.vertex f P'.chern)

variable (T) in
/-- The morphism of an exchange. -/
def SurfaceTheory.stageRight {P Q : SignedPair S.surface} (h : signedPairs.Exchange P Q) :
    T.stageObj S P ⟶ T.stageObj S Q :=
  T.rightHom S.k_eq_one S.isReadOn_chart h (S.vertex f P.chern) (S.vertex f Q.chern)

variable (T) in
/-- The isomorphisms of diffeomorphisms compose. -/
theorem SurfaceTheory.stageMap_trans (φ ψ : Diffeo S.surface S.surface)
    {P P' P'' : SignedPair S.surface} (h : P.move φ = P') (h' : P'.move ψ = P'')
    (h'' : P.move (φ.trans ψ) = P'') :
    T.stageMap S φ h ≪≫ T.stageMap S ψ h' = T.stageMap S (φ.trans ψ) h'' :=
  Iso.ext (T.pairHom_comp S.k_eq_one S.k_eq_one S.k_eq_one S.isReadOn_chart S.isReadOn_chart
    S.isReadOn_chart h h' h'' _ _ _)

variable (T) in
/-- Isotopies act trivially. -/
theorem SurfaceTheory.stageMap_of_isTrivial {φ : Diffeo S.surface S.surface} (hφ : φ.IsTrivial)
    {P : SignedPair S.surface} (h : P.move φ = P) : T.stageMap S φ h = Iso.refl (T.stageObj S P) :=
  Iso.ext ((T.pairHom_of_isTrivial S.k_eq_one S.isReadOn_chart hφ h _ _).trans
    (congrArg Iso.hom ((T.on _ _ _).vertexIso_self _ _ (S.vertex f P.chern))))

variable (T) in
/-- The exchange of a handlebody with itself. -/
theorem SurfaceTheory.stageRight_refl (P : SignedPair S.surface) :
    T.stageRight S (signedPairs.exchange_refl P) = 𝟙 (T.stageObj S P) :=
  (T.rightHom_refl S.k_eq_one S.isReadOn_chart _ _ _).trans
    (congrArg Iso.hom ((T.on _ _ _).vertexIso_self _ _ (S.vertex f P.chern)))

variable (T) in
/-- The exchange of a dual circle after another one. -/
theorem SurfaceTheory.stageRight_bend_sum {P Q : SignedPair S.handle.cut.base}
    (h : signedPairs.Exchange P Q) :
    T.stageRight S.next (signedPairs.exchange_bend_sum S.handle.cut S.handle.dual h) =
      T.stageRight S.next (signedPairs.exchange_bend S.handle.cut S.handle.dual h) ≫
        T.stageRight S.next (signedPairs.exchange_bend_sum S.handle.cut S.handle.dual
          (signedPairs.exchange_refl Q)) :=
  T.rightHom_bend_sum S.next.k_eq_one S.next.isReadOn_chart S.handle.dual h _ _ _

variable (T) in
/-- The exchange of a dual circle before another one. -/
theorem SurfaceTheory.stageRight_bend_sum' {P Q : SignedPair S.handle.cut.base}
    (h : signedPairs.Exchange P Q) :
    T.stageRight S.next (signedPairs.exchange_bend_sum S.handle.cut S.handle.dual h) =
      T.stageRight S.next (signedPairs.exchange_bend_sum S.handle.cut S.handle.dual
        (signedPairs.exchange_refl P)) ≫
          T.stageRight S.next (signedPairs.exchange_sum S.handle.cut h) :=
  T.rightHom_bend_sum' S.next.k_eq_one S.next.isReadOn_chart S.handle.dual h _ _ _

namespace SurfaceNecks

/-- Every pair of a stage has a bend, and it is an isomorphism. -/
theorem exists_isStageBend (P : SignedPair S.surface) : ∃ g : T.stageObj S P ≅ T.stageObj S.next
    (SignedPair.bend S.handle.cut S.handle.dual (P.move S.handle.base)),
      B.IsPairBend (N := S.place) (hc := S.isShrunkCoordinate_half) S.disc S.k_eq_one
        S.isReadOn_chart S.next.isReadOn_chart S.handle.range_cut S.handle.range_dual
        S.handle.base_chart rfl (S.vertex f P.chern) (S.next.vertex f _) g.hom :=
  have h := S.exists_disc.choose_spec.choose_spec
  B.exists_isPairBend S.k_eq_one S.isReadOn_chart S.next.isReadOn_chart S.handle.range_cut
    S.handle.range_dual S.handle.base_chart rfl h.1 h.2 _ _

/-- The isomorphism of a bend. -/
def bendIso (P : SignedPair S.surface) : T.stageObj S P ≅ T.stageObj S.next
    (SignedPair.bend S.handle.cut S.handle.dual (P.move S.handle.base)) :=
  (B.exists_isStageBend S P).choose

/-- Bends and diffeomorphisms. -/
theorem bendIso_map {g : Diffeo S.next.surface S.next.surface} {h : Diffeo S.surface S.surface}
    (hg : S.handle.cut.Induces S.handle.cut g (S.handle.base.symm.trans (h.trans S.handle.base)))
    (he : g '' S.handle.dual.curve.range = S.handle.dual.curve.range) {P P' : SignedPair S.surface}
    (hP : P.move h = P') (hP' : (SignedPair.bend S.handle.cut S.handle.dual
      (P.move S.handle.base)).move g = SignedPair.bend S.handle.cut S.handle.dual
        (P'.move S.handle.base)) :
    B.bendIso S P ≪≫ T.stageMap S.next g hP' = T.stageMap S h hP ≪≫ B.bendIso S P' :=
  have h := S.exists_disc.choose_spec.choose_spec
  Iso.ext (IsPairBend.comp_pairHom h.1 h.2 hP hP' hg.actsAs he
    (B.exists_isStageBend S P).choose_spec (B.exists_isStageBend S P').choose_spec)

/-- Bends and exchanges. -/
theorem bendIso_right {P Q : SignedPair S.surface} (h : signedPairs.Exchange P Q) :
    (B.bendIso S P).hom ≫ T.stageRight S.next (signedPairs.exchange_bend S.handle.cut S.handle.dual
      (signedPairs.exchange_move S.handle.base h)) = T.stageRight S h ≫ (B.bendIso S Q).hom :=
  have h' := S.exists_disc.choose_spec.choose_spec
  IsPairBend.comp_rightHom h'.1 h'.2 h _ (B.exists_isStageBend S P).choose_spec
    (B.exists_isStageBend S Q).choose_spec

/-- Births are monomorphisms. -/
theorem mono_birth (P : SignedPair S.surface) : Mono ((B.bendIso S P).hom ≫ T.stageRight S.next
    (signedPairs.exchange_bend_sum S.handle.cut S.handle.dual
      (signedPairs.exchange_refl (P.move S.handle.base)))) :=
  @mono_comp _ _ _ _ _ (B.bendIso S P).hom inferInstance _
    (B.mono_rightHom_birth (hc := S.isShrunkCoordinate_half) S.k_eq_one S.isReadOn_chart
    S.next.isReadOn_chart S.handle.range_cut S.handle.range_dual S.handle.base_chart
    S.exists_half_disc.choose_spec (P := P) (signedPairs.exchange_bend_sum _ _
      (signedPairs.exchange_refl _)) (S.next.vertex f _) (S.next.vertex f _))

/-- Births and twists along the circle of the handle. -/
theorem birth_twist {P : SignedPair S.surface} {g : Diffeo S.next.surface S.next.surface}
    (hg : S.handle.cut.IsTwist g) (h : (SignedPair.sum S.handle.cut (P.move S.handle.base)).move g =
      SignedPair.sum S.handle.cut (P.move S.handle.base)) :
    ((B.bendIso S P).hom ≫ T.stageRight S.next (signedPairs.exchange_bend_sum S.handle.cut
      S.handle.dual (signedPairs.exchange_refl (P.move S.handle.base)))) ≫
        (T.stageMap S.next g h).hom =
    (B.bendIso S P).hom ≫ T.stageRight S.next (signedPairs.exchange_bend_sum S.handle.cut
      S.handle.dual (signedPairs.exchange_refl (P.move S.handle.base))) :=
  (Category.assoc _ _ _).trans (congrArg ((B.bendIso S P).hom ≫ ·)
    (T.rightHom_comp_pairHom_of_isTwist (hc := S.isShrunkCoordinate_half) S.k_eq_one
      S.isReadOn_chart S.next.isReadOn_chart S.handle.range_cut S.handle.base_chart
      S.exists_half_disc.choose_spec hg h _ (S.next.vertex f _) (S.next.vertex f _)))

variable (T) in
/-- The object of a pair of handlebodies over a model surface. -/
def modelObj : {g : ℕ} → SignedPair (modelSurface g) → C
  | 0, P => (isEmpty_bodyPair.false P.chern).elim
  | g + 1, P => T.stageObj (modelStage g) P

/-- **The objects of pairs of handlebodies** with signs over the model surfaces. -/
def pairModel : ModelTheory signedPairs C where
  surface := modelSurface
  isOfType := isOfType_modelSurface
  cut := modelCut
  dual := modelDual
  base := modelBase
  obj := modelObj T
  map {g} φ P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => T.stageMap (modelStage g) φ h
  map_trans {g} φ ψ P _ _ h h' h'' := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => T.stageMap_trans (modelStage g) φ ψ h h' h''
  map_of_isTrivial {g} _ hφ P h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => T.stageMap_of_isTrivial (modelStage g) hφ h
  bendIso {g} P := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => B.bendIso (modelStage g) P
  bendIso_map {g} _ _ hf he P _ hP hP' := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => B.bendIso_map (modelStage g) hf he hP hP'
  right {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => T.stageRight (modelStage g) h
  right_refl {g} P := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => T.stageRight_refl (modelStage g) P
  right_map {g} _ P _ _ _ h h' hP hQ := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => T.rightHom_comp_pairHom (modelStage g).k_eq_one (modelStage g).k_eq_one
      (modelStage g).isReadOn_chart (modelStage g).isReadOn_chart h h' hP hQ _ _ _ _
  bendIso_right {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => B.bendIso_right (modelStage g) h
  right_bend_sum {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => T.stageRight_bend_sum (modelStage g) h
  right_bend_sum' {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => T.stageRight_bend_sum' (modelStage g) h
  mono_birth {g} P := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => B.mono_birth (modelStage g) P
  birth_twist {g} _ hφ P h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => B.birth_twist (modelStage g) hφ h

end SurfaceNecks

end RefinedNotions.SignedNaturality
