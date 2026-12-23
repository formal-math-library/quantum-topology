/-
Joined paths without low discs have one complex and the same changes of the upper circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.JoinedValues
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.NearUpperHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedCurves

/-!
# Changes of the upper circles for joined paths

Let two regular paths over marked surfaces be joined by continuous curves of paths without low discs
for the hat flavour.  Then they have one signed complex.  The changes of the upper circles of the
two paths are equal, up to the identification of the paths of the new circles over the two surfaces.

## Main results

* `RefinedNotions.SignedNaturality.isConstantNear_surfaceComplex`: the complexes.
* `RefinedNotions.SignedNaturality.isConstantNear_upperPathHom`: the morphisms of hat tops.
* `RefinedNotions.SignedNaturality.exists_circleComplex_eq_of_isJoined`: changes of the upper circles.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The complexes** of the paths near paths without low discs are constant. -/
theorem isConstantNear_surfaceComplex {D : PointedDiagram} {W : C(D.Surface, Circle)} {m : Fin D.k}
    {S : Set D.Generator} (H : HasTranslateIsos W m S) (hk : D.k = 1)
    (hS : IsDiscSetting D .hat S) :
    IsConstantNear m fun {X} (r : PathDatum S X) => surfaceComplex D W m S r.2.1 where
  data _ _ := rfl
  curve hP hA h := by
    obtain ⟨Z, hev⟩ := exists_surfaceComplex_near H hk hS hP hA h
    refine ⟨Z, hev.mono fun t ht => ?_⟩
    obtain ⟨O, hO, hopen, hmem⟩ := mem_nhds_iff.1 ht
    refine ⟨O, hopen.mem_nhds hmem, fun r hr => ?_⟩
    obtain ⟨Q, hQ, hQA, -⟩ := exists_isSurfaceRegular_pair r.2.1 r.2.1 (inter_mem
      (hopen.mem_nhds hr) (eventually_surfaceComplex_eq hk hS (r := fun _ => r)
        (isContinuousCurve_const r.2.1) W m).self_of_nhds)
    exact (hQ.2 hQA).symm.trans (hO hQ.1 hQA)

section Joined

variable {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {W : C(M.Surface, Circle)} {i j l : Fin N}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {S₁ : Set (M.Generator i j)}
  {S₃ : Set (M.Generator i l)}
  (HX : ∀ X : MarkedSurface M.Surface, HasChangedHoms (D := markedMulti M X) (sideTwist W {i} X) m
    hij hjl hil (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
  (HM : IsUpperCorner M m S₁ S₃) (hk : M.k = 1)
  (hS : IsClassClosed (M.pair i l hil) S₃) (hord : HasDomainOrder (M.pair i l hil) S₃)

/-- The morphism to a fixed object does not depend on the path of the last pair. -/
theorem upperPathHom_comp_signedTransport {X Y : MarkedSurface M.Surface}
    (r : PathDatum (D := M.pair i j hij) S₁ X) (q q' : PathDatum (D := M.pair i l hil) S₃ X)
    (q₀ : PathDatum (D := M.pair i l hil) S₃ Y) :
    upperPathHom HX HM r q ≫
        (signedTransport (D := M.pair i l hil) W m hk hS hord q q₀).hom =
      upperPathHom HX HM r q' ≫
        (signedTransport (D := M.pair i l hil) W m hk hS hord q' q₀).hom := by
  rw [← upperPathHom_comp_signedPathIso HX HM hk HM.product.top r q q', Category.assoc,
    ← signedTransport_eq_pathIso (D := M.pair i l hil) W m hk hS hord, ← Iso.trans_hom,
    signedTransport_trans]

/-- **Morphisms of hat tops** to a fixed object are constant near paths without low discs. -/
theorem isConstantNear_upperPathHom (q : ∀ X, PathDatum (D := M.pair i l hil) S₃ X)
    {X₀ : MarkedSurface M.Surface} (q₀ : PathDatum (D := M.pair i l hil) S₃ X₀) :
    IsConstantNear (D := M.pair i j hij) (S := S₁) m fun {X} r =>
      sigmaHom (upperPathHom HX HM r (q X) ≫
        (signedTransport (D := M.pair i l hil) W m hk hS hord (q X) q₀).hom) where
  data {A A' X P} h h' := by
    have e := signedPathIso_comp_upperPathHom HX HM hk HM.product.fst ⟨A, P, h⟩ ⟨A', P, h'⟩ (q X)
    have e' : signedPathIso (D := M.pair i j hij) W m hk HM.product.fst ⟨A, P, h⟩ ⟨A', P, h'⟩ =
        Iso.refl _ := HasTranslateIsos.pathIso_eq_refl _ _ _ h h'
    rw [e', Iso.refl_hom, Category.id_comp] at e
    rw [e]
  curve {A c P} hP hA h := by
    obtain ⟨Δ₀⟩ := nonempty_multiAnalyticData (D := M)
    let Δ := withMetric Δ₀ A.metric_mul_I
    obtain ⟨J, hJ⟩ := exists_lowPath_family (A := Δ.pairData i l hil) (p := 3) (S := S₃)
      (by norm_num) ENNReal.ofNat_ne_top hk (fun x hx y h => (hS x y h).1 hx) hord
      hP.isSurfaceFamily 0
    obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff_ball.1 hJ
    obtain ⟨Z, e, he⟩ := exists_upperPathHom_near HX HM (Δ := Δ) rfl hP hA h
      (hJ 0 (Metric.mem_ball_self hδ) id contDiff_id rfl)
    refine ⟨sigmaHom (e ≫ (signedTransport (D := M.pair i l hil) W m hk hS hord
      (⟨_, J 0⟩ : PathDatum (D := M.pair i l hil) S₃ (c 0)) q₀).hom), ?_⟩
    filter_upwards [he, Metric.ball_mem_nhds 0 hδ] with t ⟨O, hO, he⟩ ht
    refine ⟨O, hO, fun r hr => ?_⟩
    obtain ⟨E, hE⟩ := PathTheory.isIdentity_of_mem_ball (F := signedPathTheory (D := M.pair i l hil)
      W m hk hS hord) (hk := hk) (hS := hS) (hord := hord) hJ ht
    refine (congrArg sigmaHom (upperPathHom_comp_signedTransport HX HM hk hS hord ⟨A, r⟩
      (q (c t)) ⟨_, J t⟩ q₀)).trans (sigmaHom_comp_congr (he r hr) ?_)
    have e' := signedTransport_trans (D := M.pair i l hil) W m hk hS hord
      (⟨_, J 0⟩ : PathDatum (D := M.pair i l hil) S₃ (c 0)) ⟨_, J t⟩ q₀
    rw [← e', Iso.trans_hom]
    exact (sigmaHom_eqToIso_comp E _).symm.trans
      (congrArg (fun u => sigmaHom (Iso.hom u ≫ _)) hE.symm)

variable {hk hS hord} in
/-- **Joined paths** have one morphism of hat tops, up to the identification of the paths of the
last pair. -/
theorem eqToHom_comp_upperPathHom_of_isJoined {X Y : MarkedSurface M.Surface}
    {p : PathDatum (D := M.pair i j hij) S₁ X} {p' : PathDatum (D := M.pair i j hij) S₁ Y}
    {h₀ h₁ h₂ h₃} (h : HatDatum.IsJoined (D := M.pair i j hij) (S := S₁) (m := m)
      ⟨X, p.1, p.2.1, h₀, h₁⟩ ⟨Y, p'.1, p'.2.1, h₂, h₃⟩)
    (e : (surfaceComplex (M.pair i j hij) W m S₁ p.2.1).group =
      (surfaceComplex (M.pair i j hij) W m S₁ p'.2.1).group)
    (q : PathDatum (D := M.pair i l hil) S₃ X) (q' : PathDatum (D := M.pair i l hil) S₃ Y) :
    eqToHom e ≫ upperPathHom HX HM p' q' = upperPathHom HX HM p q ≫
      (signedTransport (D := M.pair i l hil) W m hk hS hord q q').hom := by
  let q₀ : ∀ X, PathDatum (D := M.pair i l hil) S₃ X := fun X =>
    ⟨q.1, (nonempty_lowPath (by norm_num) ENNReal.ofNat_ne_top X).some⟩
  obtain ⟨a, ⟨O, hO, ha⟩, O', hO', ha'⟩ :=
    h.exists_hasValueNear (isConstantNear_upperPathHom HX HM hk hS hord q₀ q')
  have e₁ := (ha p.2 (mem_of_mem_nhds hO)).trans (ha' p'.2 (mem_of_mem_nhds hO')).symm
  have e₂ := congrArg sigmaHom (upperPathHom_comp_signedTransport HX HM hk hS hord p (q₀ X) q q')
  have e₃ := congrArg sigmaHom
    (upperPathHom_comp_signedTransport HX HM hk hS hord p' (q₀ Y) q' q')
  obtain ⟨E, hE⟩ := PathTheory.IsIdentity.refl (F := signedPathTheory (D := M.pair i l hil) W m
    hk hS hord) (hk := hk) (hS := hS) (hord := hord) q'
  have e₄ : upperPathHom HX HM p' q' ≫
      (signedTransport (D := M.pair i l hil) W m hk hS hord q' q').hom =
        upperPathHom HX HM p' q' :=
    (congrArg (fun u => upperPathHom HX HM p' q' ≫ Iso.hom u) hE).trans (Category.comp_id _)
  exact (eqToHom_comp_eq_of_sigmaHom_eq (e₂.symm.trans (e₁.trans (e₃.trans
    (congrArg sigmaHom e₄)))) e rfl).trans (Category.comp_id _)

end Joined

section Circle

variable {E : PointedDiagram} (W : C(E.Surface, Circle)) {m : Fin E.k} {S : TupleSystem E}
  {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hx : Crosses a b}
  {Y Z : MarkedSurface E.Surface}

/-- **Joined paths of two families of circles** have one complex, and its identity commutes with all
changes of the upper circles. -/
theorem exists_circleComplex_eq_of_isJoined (hk : E.k = 1)
    (hS : IsDiscSetting (withCircles ha hb hx) .hat {x | x.1 ∈ S a b})
    {p : CirclePath S ha hb hx Y} {q : CirclePath S ha hb hx Z} {h₀ h₁ h₂ h₃}
    (h : HatDatum.IsJoined (D := withCircles ha hb hx) (S := {x | x.1 ∈ S a b}) (m := m)
      ⟨Y, p.1, p.2.1, h₀, h₁⟩ ⟨Z, q.1, q.2.1, h₂, h₃⟩) :
    ∃ e : circleComplex W m p = circleComplex W m q, ∀ {c} {hc : IsDiagramFamily E c} {hx'}
      (H : IsSided m .hat S ![a, b, c] {0} {1, 2}) {hk hS hord} (r : CirclePath S ha hc hx' Y)
      (r' : CirclePath S ha hc hx' Z),
        eqToHom (congrArg ClassComplex.group e) ≫ circleUpperHom W m H q r' =
          circleUpperHom W m H p r ≫ (circleTransport W m hk hS hord r r').hom := by
  obtain ⟨x, ⟨O, hO, hx⟩, O', hO', hx'⟩ := h.exists_hasValueNear (isConstantNear_surfaceComplex
    (hasTranslateIsos (D := withCircles ha hb hx) W hk m hS) hk hS)
  refine ⟨(hx p.2 (mem_of_mem_nhds hO)).trans (hx' q.2 (mem_of_mem_nhds hO')).symm, ?_⟩
  intro c hc hx' H hk hS hord r r'
  have H' := hasCircleHoms_of_isSided W m H
  exact eqToHom_comp_upperPathHom_of_isJoined H'.hasChangedHoms H'.isUpperCorner (p := p)
    (p' := q) h _ r r'

end Circle

end RefinedNotions.SignedNaturality
