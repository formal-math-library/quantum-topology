import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.TorsorPointFunctor
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsorsSections

/-!
# A torsor from torsors at the points of a scheme

A functor from the points of a separated scheme over algebras to the locally trivial torsors, over
the algebras, is that of the inverse images of one torsor on the scheme.

## Main results

* `LanglandsSpectral.RankOne.exists_pointTorsors_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne _root_.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Infinite k]
  [Algebra.Smooth k H] {Y : Over (Spec (CommRingCat.of k))} [IsSeparated Y.hom]

-- the models are slow to unify

set_option maxHeartbeats 1000000 in
-- the models are slow to unify
/-- **Torsors at the points of a scheme are those of a torsor on it.** -/
theorem exists_pointTorsors_iso (S : SchemePoint Y ⥤ LocallyTrivialTorsor k H)
    (hS : S ⋙ LocallyTrivialTorsor.forget k H =
      CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj Y)) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) (θ : pointTorsors P ⟶ S),
      ∀ a, (LocallyTrivialTorsor.forget k H).map (θ.app a) =
        eqToHom (Functor.congr_obj hS a).symm := by
  have hG := LanglandsStatement.isAffineHom_group (k := k) (H := H)
  choose U hU e he using fun a : SchemePoint Y =>
    LanglandsStatement.exists_iso_of_base_eq (S.obj a) (C := a.1) (Functor.congr_obj hS a).symm
  let M : ∀ {a b : SchemePoint Y} (f : a ⟶ b),
      (⟨a.1, U a, hU a⟩ : LocallyTrivialTorsor k H) ⟶ ⟨b.1, U b, hU b⟩ :=
    fun {a b} f => (e a).hom ≫ S.map f ≫ (e b).inv
  have hbase : ∀ {a b : SchemePoint Y} (f : a ⟶ b), (M f).base = f.1 := fun {a b} f => by
    have hy : (LocallyTrivialTorsor.forget k H).map (e b).inv =
        eqToHom (Functor.congr_obj hS b) := by
      rw [← cancel_epi ((LocallyTrivialTorsor.forget k H).map (e b).hom), ← Functor.map_comp,
        Iso.hom_inv_id, he b]
      simp
    change (LocallyTrivialTorsor.forget k H).map ((e a).hom ≫ S.map f ≫ (e b).inv) = _
    rw [Functor.map_comp, Functor.map_comp, he a, hy,
      show (LocallyTrivialTorsor.forget k H).map (S.map f) = _ from Functor.congr_hom hS f]
    simp
  let φ : ∀ {a b : SchemePoint Y} (f : a ⟶ b),
      HopfAlgebra.AffineTorsor.Hom f.1.hom (U a) (U b) := fun {a b} f =>
    ⟨(M f).map.toAlgHom, (M f).map.isEquivariant, fun s => by
      rw [(M f).map.map_algebraMap, hbase f]⟩
  have hfp : ∀ a, Algebra.FinitePresentation a.1 (U a).A := fun a =>
    have : Algebra.FinitePresentation k H := inferInstance
    (U a).isTorsor.finitePresentation
  let pt : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (_ : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y), SchemePoint Y :=
    fun T _ _ c => ⟨CommAlgCat.of k T, c⟩
  have hfp' : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y),
      Algebra.FinitePresentation T (U (pt T c)).A := fun T _ _ c => hfp (pt T c)
  choose ν hν using fun {T : Type u} (_ : CommRing T) (_ : Algebra k T) {T' : Type u}
      (_ : CommRing T') (_ : Algebra k T') (ψ : T →ₐ[k] T')
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y)
      (c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ Y) (h : algHomEquivSpec ψ ≫ c = c') =>
    (SchemeTorsor.isModel_ofAlgebra (U (pt T c)).isAlgebraCoaction
      (U (pt T c)).isTorsor).exists_mapOver_of_algHom
        (SchemeTorsor.isModel_ofAlgebra (U (pt T' c')).isAlgebraCoaction (U (pt T' c')).isTorsor)
        (j := ψ) (φ (a := pt T c) (b := pt T' c') ⟨CommAlgCat.ofHom ψ, h⟩).toAlgHom
        (φ (a := pt T c) (b := pt T' c') ⟨CommAlgCat.ofHom ψ, h⟩).map_algebraMap
        (φ (a := pt T c) (b := pt T' c') ⟨CommAlgCat.ofHom ψ, h⟩).isEquivariant
  obtain ⟨P, m, hm⟩ := SchemeTorsor.exists_of_affinePoints
    (U := fun T _ _ c => SchemeTorsor.ofAlgebra (U (pt T c)).isAlgebraCoaction
      (U (pt T c)).isTorsor)
    (μ := fun {T T'} i j i' j' ψ c c' h => ν i j i' j' ψ c c' h)
    (fun {T T' T''} i j i' j' i'' j'' ψ ψ' c c' c'' h h' h'' => by
      rw [hν, hν, hν]
      simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
      erw [Category.comp_id, Category.comp_id, Category.comp_id]
      refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec ?_)
      change (M _).map.toAlgHom.comp (M _).map.toAlgHom = (M _).map.toAlgHom
      exact congrArg (fun z => z.map.toAlgHom)
        (show M (a := pt T c) (b := pt T' c') ⟨CommAlgCat.ofHom ψ, h⟩ ≫
            M (a := pt T' c') (b := pt T'' c'') ⟨CommAlgCat.ofHom ψ', h'⟩ =
          M (a := pt T c) (b := pt T'' c'') ⟨CommAlgCat.ofHom (ψ'.comp ψ), h''⟩ by
          simp only [M, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc]
          rfl))
  -- the torsors as restrictions of the torsor
  let m₀ : ∀ a : SchemePoint Y, MapOver (𝟙 _)
      (SchemeTorsor.ofAlgebra (U a).isAlgebraCoaction (U a).isTorsor)
      (P.pullback (affinePoint a)) := fun a =>
    (MapOver.ofPullback P (affinePoint a)).lift (m a.1 (affinePoint a)) (𝟙 _)
      (Category.id_comp _)
  let r : ∀ a : SchemePoint Y, AffineRestriction P (affinePoint a) := fun a =>
    have : IsIso (m₀ a).hom := IsPullback.isIso_fst_of_isIso (m₀ a).isPullback inferInstance
    ⟨U a, (asIso (m₀ a).hom).symm, SchemeTorsor.isModel_of_mapOver (U a) (m₀ a)⟩
  have hr : ∀ a, (r a).point = (m a.1 (affinePoint a)).hom := fun a =>
    MapOver.lift_hom_fst (MapOver.ofPullback P (affinePoint a)) (m a.1 (affinePoint a)) (𝟙 _)
      (Category.id_comp _)
  choose θ hθ using fun a => (pointRestriction P a).exists_hom (r a) (MapOver.idMap P rfl)
    (ψ := AlgHom.id k a.1)
    ((congrArg (· ≫ affinePoint a) algHomEquivSpec_id).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  refine ⟨P, { app := fun a => (⟨𝟙 _, θ a⟩ : (pointTorsors P).obj a ⟶
      (⟨a.1, U a, hU a⟩ : LocallyTrivialTorsor k H)) ≫ (e a).hom
               naturality := fun a b f => ?_ }, fun a => ?_⟩
  · let θb : (pointTorsors P).obj b ⟶ (⟨b.1, U b, hU b⟩ : LocallyTrivialTorsor k H) := ⟨𝟙 _, θ b⟩
    let θa : (pointTorsors P).obj a ⟶ (⟨a.1, U a, hU a⟩ : LocallyTrivialTorsor k H) := ⟨𝟙 _, θ a⟩
    have key : (pointTorsors P).map f ≫ θb = θa ≫ M f := by
      refine LocallyTrivialTorsor.Hom.ext ?_ ?_
      · change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ (M f).base
        rw [hbase f, Category.comp_id, Category.id_comp]
      · let c := (θ b).comp (existsUnique_pointHom P f).exists.choose (χ := f.1.hom) fun _ => rfl
        let c' := (φ f).comp (θ a) (χ := f.1.hom) fun _ => rfl
        change (θ b).toAlgHom.comp _ = (φ f).toAlgHom.comp (θ a).toAlgHom
        refine congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
          ((pointRestriction P a).hom_ext (r b) (φ := c) (φ' := c') ?_)
        have hmm : algHomEquivSpec (φ f).toAlgHom ≫ (m a.1 (affinePoint a)).hom =
            (m b.1 (affinePoint b)).hom := by
          refine Eq.trans ?_ (hm f.1.hom (affinePoint a) (affinePoint b) (map_affinePoint f))
          refine congrArg (· ≫ _) ?_
          refine Eq.trans ?_ (hν _ _ _ _ f.1.hom (affinePoint a) (affinePoint b)
            (map_affinePoint f)).symm
          simp only [Iso.refl_hom, Iso.refl_inv, Category.id_comp]
          exact (Category.comp_id _).symm
        simp only [c, c', HopfAlgebra.AffineTorsor.Hom.comp_toAlgHom, algHomEquivSpec_comp,
          Category.assoc]
        rw [(existsUnique_pointHom P f).exists.choose_spec, hθ a, hθ b, hr a, hr b]
        simp only [show (MapOver.idMap P rfl).hom = 𝟙 P.tot from rfl, Category.comp_id]
        exact hmm.symm
    change (pointTorsors P).map f ≫ θb ≫ (e b).hom = (θa ≫ (e a).hom) ≫ S.map f
    rw [reassoc_of% key]
    simp [M]
  · change (LocallyTrivialTorsor.forget k H).map (_ ≫ (e a).hom) = _
    rw [Functor.map_comp, he]
    exact Category.id_comp _

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
