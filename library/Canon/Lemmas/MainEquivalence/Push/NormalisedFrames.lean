import Canon.Lemmas.MainEquivalence.Chart.NormalisedFrames
import Canon.Lemmas.MainEquivalence.Push.PushClasses
import Canon.Lemmas.MainEquivalence.Push.TypeMaps
import Canon.MainEquivalence.NormalisedPush
import Canon.MainEquivalence.RelativeModification

/-!
# Normalised frames of a bundle and of its push

The frames of a bundle on the disc at a zero of the section are moved by a power of the cocharacter
from those of its push. If the frame of the push is normalised, then so is the type of the frame of
the bundle.

## Main results

* `AlgebraicGeometry.SchemeTorsor.eq_of_puncturedDisc`: points of a torsor on the disc are
  determined on the punctured disc.
* `MainEquivalence.TypePush.IsNormalisedAt.isNormalised_atSource`: normalised frames.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.OpenWindow HopfAlgebra.BorelTorus
open AlgebraicGeometry.SchemeTorsor (MapOver)
open KaehlerDifferential

open scoped MonObj in
/-- Points of a torsor on a disc, over the same point of the base, agree if they do on the punctured
disc. -/
theorem AlgebraicGeometry.SchemeTorsor.eq_of_puncturedDisc {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {Y : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor (hopfGroup k H) Y}
    {A : CommAlgCat.{u} k} {f g : discOver k A ⟶ Q.tot} (h : f ≫ Q.proj = g ≫ Q.proj)
    (h' : puncturedDiscInclusion k A ≫ f = puncturedDiscInclusion k A ≫ g) : f = g := by
  obtain ⟨d, rfl⟩ := Q.exists_lift_comp_act_eq h
  have h₁ : lift f 1 ≫ Q.act = f := Q.action.act_one_point f
  suffices d = 1 by rw [this, h₁]
  have h₂ : puncturedDiscInclusion k A ≫ d = puncturedDiscInclusion k A ≫ 1 :=
    Q.eq_of_lift_comp_act_eq (r := puncturedDiscInclusion k A ≫ f) <| by
      rw [← comp_lift_assoc, ← comp_lift_assoc, ← h', h₁]
  obtain ⟨δ, rfl⟩ := algHomEquivSpec.surjective d
  obtain ⟨ε, hε⟩ := algHomEquivSpec.surjective (1 : discOver k A ⟶ hopfGroup k H)
  rw [← hε] at h₂ ⊢
  have h₃ := algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans
    (h₂.trans (algHomEquivSpec_comp _ _).symm))
  exact congrArg _ (AlgHom.ext fun a => HahnSeries.ofPowerSeries_injective
    (DFunLike.congr_fun h₃ a))

/-- A frame of a bundle that is moved from a frame of the push has the type of the latter. -/
theorem MainEquivalence.PushMap.IsOffMap.comp_eq_comp_prodFst {k B B' : Type u} [Field k]
    [CommRing B] [HopfAlgebra k B] [CommRing B'] [HopfAlgebra k B']
    {c : Contraction (hopfGroup k B)} {c' : Contraction (hopfGroup k B')} (hc' : c'.act = snd _ _)
    {Y Y₀ Z Z₀ V : Over (Spec (CommRingCat.of k))} {E : SchemeTorsor (hopfGroup k B) Y}
    {Q : SchemeTorsor (hopfGroup k B) Y₀} {T : SchemeTorsor (hopfGroup k B') Z}
    {T₀ : SchemeTorsor (hopfGroup k B') Z₀} {K : SchemeTorsor (lineUnits k) Z}
    {s : SectionOfLine K} {f : Y ⟶ Z} {q : Y ⟶ Y₀} {m : PushMap c (s.pullback f) E q Q}
    {v : V ⟶ Y} {o : MapOver v (Q.pullback (v ≫ q)) E} (ho : m.IsOffMap v o) {q₀ : Z ⟶ Z₀}
    (t : PushMap c' s T q₀ T₀) {e : E.tot ⟶ T.tot} (he : e ≫ T.proj = E.proj ≫ f)
    {e₀ : Q.tot ⟶ T₀.tot} {r : (E.prod (K.pullback f)).tot ⟶ (T.prod K).tot}
    (hr₁ : r ≫ T.prodFst K = E.prodFst _ ≫ e)
    (hr₂ : r ≫ T.prodSnd K = E.prodSnd _ ≫ K.pullbackFst f) (hm : m.hom ≫ e₀ = r ≫ t.hom)
    {ν : B →ₐc[k] AddMonoidAlgebra k ℤ} (hν : c.cocharacter = groupMap ν) {A : CommAlgCat.{u} k}
    {ρ : discOver k A ⟶ E.tot} {x : discOver k A ⟶ (T.prod K).tot}
    (hx : x ≫ (T.prod K).proj = (ρ ≫ E.proj) ≫ f) {n : ℕ}
    (hn : lineMonoidEquiv (A := PowerSeries A) (x ≫ T.prodSnd K ≫ s.toFun) = PowerSeries.X ^ n)
    {y : discOver k A ⟶ Q.tot} (hy : y ≫ e₀ = x ≫ t.hom)
    {σ : puncturedDiscOver k A ⟶ (Q.pullback (v ≫ q)).tot}
    (hσ : σ ≫ Q.pullbackFst (v ≫ q) = puncturedDiscInclusion k A ≫ y)
    (h : lift (σ ≫ o.hom) (loopSection k B A (constantLoop k B A
      (AffineGrassmannian.tPow k B ν ^ n))) ≫ E.act = puncturedDiscInclusion k A ≫ ρ) :
    ρ ≫ e = x ≫ T.prodFst K := by
  have := c'.isMonHom
  have hx' : (x ≫ T.prodFst K) ≫ T.proj = (ρ ≫ E.proj) ≫ f := by
    rw [← hx, SchemeTorsor.prod_proj, Category.assoc]
  have hl : (x ≫ T.prodSnd K) ≫ K.proj = (ρ ≫ E.proj) ≫ f := by
    rw [← hx', Category.assoc, Category.assoc, (T.isPullback_prodFst K).w]
  let l := (K.isPullback_pullbackFst f).lift _ _ hl
  have hl₁ : l ≫ K.pullbackFst f = x ≫ T.prodSnd K := IsPullback.lift_fst ..
  have hl₂ : l ≫ (K.pullback f).proj = ρ ≫ E.proj := IsPullback.lift_snd ..
  let z := (E.isPullback_prodFst (K.pullback f)).lift ρ l hl₂.symm
  have hz₁ : z ≫ E.prodFst (K.pullback f) = ρ := IsPullback.lift_fst ..
  have hz₂ : z ≫ E.prodSnd (K.pullback f) = l := IsPullback.lift_snd ..
  refine SchemeTorsor.eq_of_puncturedDisc (by rw [hx', Category.assoc, he, Category.assoc]) ?_
  have h₁ := (ho.lift_loopSection_iff hν (x := z) (n := n) (t := σ) ?_ ?_ 1).2 ?_
  · have H := SchemeTorsor.isPullback_of_twist t.hom_proj (t.act_hom.trans
      (congrArg (fun κ => lift (fst _ _ ≫ t.hom) κ ≫ T₀.act) (pushCocycle_eq_centralMul hc' s T)))
    rw [lift_loopSection_one, hσ] at h₁
    have h₂ : puncturedDiscInclusion k A ≫ z ≫ r = puncturedDiscInclusion k A ≫ x := by
      refine H.hom_ext ?_ ?_
      · simp only [Category.assoc, ← hm, ← hy]
        rw [reassoc_of% h₁]
      · simp only [Category.assoc, hr₂]
        rw [reassoc_of% hz₂, hl₁]
    rw [← reassoc_of% h₂, hr₁, reassoc_of% hz₁]
  · rw [← hn, ← reassoc_of% hl₁, ← hz₂, Category.assoc]
    rfl
  · rw [SchemeTorsor.prod_proj, reassoc_of% hz₁]
    exact o.comp_proj_comp_of_act h
  · rw [one_mul, h, hz₁]

/-- The frame at a framed point on the disc of series, after a change of the algebra. -/
theorem SatakeTheory.MainEquivalence.FramedPoint.comp_seriesFrame {k : Type u} [Field k]
    [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {P : BunPoint X (hopfGroup k H)}
    (F : FramedPoint P) {A : CommAlgCat.{u} k} (φ : P.algebra ⟶ A) :
    puncturedDiscInclusion k A ≫ discOverMap φ ≫ F.seriesFrame =
        seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn φ.hom) ≫ F.band φ.hom ∧
      (discOverMap φ ≫ F.seriesFrame) ≫ P.torsor.proj =
        (seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ.hom) ≫
          pointDiscι (movedPoint F.point φ.hom)) ≫ X ◁ algHomEquivSpec φ.hom := by
  have h : discOverMap φ ≫ F.seriesFrame =
      seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ.hom) ≫
        functionsTestHom X (PointSection.discMap φ rfl) ≫ F.frame.hom := by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ F.frame.hom) (seriesOn_naturality F.isAffineOpen F.isCoordinate _
      (F.isDiscIn φ.hom) (PointSection.discMap φ rfl)).symm
  rw [h]
  constructor
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (seriesOff_comp F.isAffineOpen F.isCoordinate (F.isDiscIn φ.hom)).symm)).trans
        (Category.assoc _ _ _)
  · rw [Category.assoc, Category.assoc, PointSection.discMap_comp _ rfl F.frame.isDiscToCurve
      (isDiscToCurve_pointDiscι _), Category.assoc]
    rfl

namespace MainEquivalence.TypePush

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} {B : Type u} [CommRing B] [HopfAlgebra k B] {π : hopfGroup k B ⟶ P.torusGroup}
  [IsMonHom π] {c : Contraction (hopfGroup k B)} {c' : Contraction P.torusGroup}
  {V V₀ : BunPoint X P.torusGroup}

/-- The base point of the type of a normalised frame. -/
theorem comp_proj {t : TypePush c' V V₀} [IsIso t.base] {E₀ : BundlesOfType X π V₀}
    {G : FramedPoint E₀.right} {x : discOver k E₀.right.algebra ⟶ (V.torsor.prod t.line).tot}
    (hx : x ≫ t.map.hom = G.seriesFrame ≫ E₀.toType) {A : CommAlgCat.{u} k}
    (φ : E₀.right.algebra ⟶ A) {f : V.algebra ⟶ A} (hf : E₀.hom.map ≫ φ = t.base ≫ f) :
    (discOverMap φ ≫ x) ≫ (V.torsor.prod t.line).proj =
      (seriesOn G.isAffineOpen G.isCoordinate (G.isDiscIn φ.hom) ≫
        pointDiscι (movedPoint G.point φ.hom)) ≫ X ◁ (algSpec (.of k)).map f.op := by
  have hq : X ◁ (algSpec (.of k)).map φ.op ≫ X ◁ (algSpec (.of k)).map E₀.hom.map.op =
      X ◁ (algSpec (.of k)).map f.op ≫ X ◁ (algSpec (.of k)).map t.base.op :=
    (whiskerLeft_algSpec_comp X _ _).trans ((congrArg (fun g => X ◁ (algSpec (.of k)).map
      (Quiver.Hom.op g)) hf).trans (whiskerLeft_algSpec_comp X _ _).symm)
  rw [← cancel_mono (X ◁ (algSpec (.of k)).map t.base.op), Category.assoc, ← t.map.hom_proj,
    Category.assoc _ (X ◁ (algSpec (.of k)).map f.op), ← hq]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ X ◁ (algSpec (.of k)).map E₀.hom.map.op)
    (G.comp_seriesFrame φ).2)
  have h₃ := congrArg (discOverMap φ ≫ · ≫ V₀.torsor.proj) hx
  simp only [Category.assoc, E₀.toType_proj] at h₃ ⊢
  exact h₃

/-- The section has the given order at a normalised framed point. -/
theorem IsNormalisedAt.hasOrder {w : TorusFrame F} {η : b.support → Ω[w.curve.A₁⁄k]}
    {v : constantType F ⟶ V} {t : TypePush c' V V₀} [IsIso t.base] {E₀ : BundlesOfType X π V₀}
    {G : FramedPoint E₀.right} {n : ℕ} (hG : t.IsNormalisedAt w η v G n) :
    G.HasOrder (AlgHom.id k _) (t.sec.pullback
      (X ◁ (algSpec (.of k)).map (inv t.base ≫ E₀.hom.map).op)) n := by
  obtain ⟨x, -, hn, hm⟩ := hG
  have h := comp_proj hm (𝟙 _) (f := inv t.base ≫ E₀.hom.map)
    ((Category.comp_id _).trans (IsIso.hom_inv_id_assoc _ _).symm)
  rw [discOverMap_id, Category.id_comp] at h
  have hl := ((Category.assoc _ _ _).trans (congrArg (x ≫ ·)
    (V.torsor.isPullback_prodFst t.line).w.symm)).trans h
  refine ⟨(t.line.isPullback_pullbackFst _).lift _ _ hl, IsPullback.lift_snd _ _ _ hl, ?_⟩
  exact (congrArg (lineMonoidEquiv (A := PowerSeries E₀.right.algebra))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.sec.toFun)
      (IsPullback.lift_fst _ _ _ hl)).trans (Category.assoc _ _ _)))).trans hn

/-- **Frames of a bundle moved from normalised frames of its push** are normalised. -/
theorem IsNormalisedAt.isNormalised_atSource {w : TorusFrame F} {η : b.support → Ω[w.curve.A₁⁄k]}
    {v : constantType F ⟶ V} {t : TypePush c' V V₀} [IsIso t.base] (hc' : c'.act = snd _ _)
    {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀} {p : t.Push c E E₀} {I : Type u}
    [Fintype I] {y : I → (testScheme E₀.right.algebra ⟶ X)}
    {o : MapOver (graphsComplementι (paramTuple y p.base.hom))
      (E₀.right.torsor.pullback (offToBase y p.base.hom)) E.right.torsor}
    (ho : p.map.IsOffMap (graphsComplementι (paramTuple y p.base.hom)) o)
    {G : FramedPoint E₀.right} {n : ℕ} (hG : t.IsNormalisedAt w η v G n)
    {ν : B →ₐc[k] AddMonoidAlgebra k ℤ} (hν : c.cocharacter = groupMap ν)
    {τ : PointSection E.right (movedPoint G.point p.base.hom)}
    (hτ : G.IsMoved (⟨p.base.hom, E.right.torsor, o⟩ : Modification E.right.algebra y
      E₀.right.torsor) (constantLoop k B _ (AffineGrassmannian.tPow k B ν ^ n)) τ) :
    w.IsNormalised η ((G.atSource (⟨p.base.hom, E.right.torsor, o⟩ : Modification E.right.algebra y
      E₀.right.torsor) τ).seriesFrame ≫ E.toType ≫ v.torsor.hom ≫ F.pullbackFst _) := by
  have := c'.isMonHom
  obtain ⟨x, hx, hn, hm⟩ := hG
  obtain ⟨s, hs, hτ⟩ := hτ
  let A := E.right.algebra
  let φ := p.base
  let j := puncturedDiscInclusion k A
  let on := seriesOn G.isAffineOpen G.isCoordinate (G.isDiscIn φ.hom)
  let off := seriesOff G.isAffineOpen G.isCoordinate (G.isDiscIn φ.hom)
  let f : X ⊗ (algSpec (.of k)).obj (op E.right.algebra) ⟶
      X ⊗ (algSpec (.of k)).obj (op V.algebra) := X ◁ (algSpec (.of k)).map E.hom.map.op
  let r : discOver k A ⟶ E.right.torsor.tot := on ≫ τ.hom
  let x' : discOver k A ⟶ (V.torsor.prod t.line).tot := discOverMap φ ≫ x
  obtain ⟨h₁, h₂⟩ := G.comp_seriesFrame φ
  have hr : r ≫ E.right.torsor.proj = on ≫ pointDiscι (movedPoint G.point φ.hom) :=
    (Category.assoc _ _ _).trans (congrArg (on ≫ ·)
      (discToCurve_eq τ.isDiscToCurve (isDiscToCurve_pointDiscι _)))
  have hx' : x' ≫ (V.torsor.prod t.line).proj =
      (on ≫ pointDiscι (movedPoint G.point φ.hom)) ≫ f := comp_proj hm φ p.map_comp_base
  have hoff : off ≫ functionsTestHom X (PointFibre.puncture (pointDisc
      (movedPoint G.point φ.hom))) = j ≫ on := seriesOff_comp _ _ _
  have hτ' : lift ((off ≫ s) ≫ o.hom) (loopSection k B A (constantLoop k B A
      (AffineGrassmannian.tPow k B ν ^ n))) ≫ E.right.torsor.act = j ≫ r := by
    refine Eq.trans ?_ ((congrArg (off ≫ ·) hτ).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ τ.hom) hoff).trans (Category.assoc _ _ _))))
    refine Eq.trans ?_ (comp_lift_assoc _ _ _ _).symm
    exact congrArg₂ (lift · · ≫ E.right.torsor.act) (Category.assoc _ _ _)
      (IsIso.hom_inv_id_assoc _ _).symm
  have hn' : lineMonoidEquiv (A := PowerSeries A) (x' ≫ V.torsor.prodSnd t.line ≫ t.sec.toFun) =
      PowerSeries.X ^ n := by
    refine (congrArg (lineMonoidEquiv (A := PowerSeries A)) (Category.assoc _ _ _)).trans
      ((lineMonoidEquiv_comp (PowerSeries.mapAlgHom φ.hom) _).trans ?_)
    rw [hn, map_pow, PowerSeries.mapAlgHom_apply, PowerSeries.map_X]
  have e : r ≫ E.toType = x' ≫ V.torsor.prodFst t.line :=
    ho.comp_eq_comp_prodFst hc' t.map E.toType_proj (pairMap_fst E) (pairMap_snd E) p.hom_toType hν
      (hx'.trans (congrArg (· ≫ f) hr.symm)) hn' (y := discOverMap φ ≫ G.seriesFrame)
      ((Category.assoc _ _ _).trans ((congrArg (discOverMap φ ≫ ·) hm.symm).trans
        (Category.assoc _ _ _).symm)) (σ := off ≫ s)
      ((Category.assoc _ _ _).trans ((congrArg (off ≫ ·) hs).trans h₁.symm)) hτ'
  have h := hx.map φ
  have h' : discOverMap φ ≫ x ≫ V.torsor.prodFst t.line ≫ v.torsor.hom ≫ F.pullbackFst _ =
      r ≫ E.toType ≫ v.torsor.hom ≫ F.pullbackFst _ := by
    rw [← Category.assoc r, e]
    simp only [x', Category.assoc]
  rw [h'] at h
  exact h

end MainEquivalence.TypePush

end
