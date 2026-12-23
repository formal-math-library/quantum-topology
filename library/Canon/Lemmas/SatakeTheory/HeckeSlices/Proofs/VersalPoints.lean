import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointCover
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SmoothFrames

/-!
# Versal points with a frame on a disc

Smooth locally each bundle on a curve with a square root of a line and a point of the curve comes
from a point over a smooth algebra with a frame on the disc, from which maps lift along thickenings.

## Main results

* `SatakeTheory.HeckeSlices.exists_isVersal`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands.CurveBridge
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open SatakeTheory.OneLabel SatakeTheory.CoarseFunctor

namespace SatakeTheory.HeckeSlices

section CurvePoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K : CommAlgCat.{u} k}
  {V : X.left.Opens}

/-- Values of functions give a point. -/
theorem exists_curveValue_eq (hV : IsAffineOpen V) (φ : Γ(X.left, V) →+* K)
    (hφ : φ.comp (constants X.hom V) = algebraMap k K) :
    ∃ (q : specOver K ⟶ X) (h : ⊤ ≤ q.left ⁻¹ᵁ V), ∀ a, curveValue q h a = φ a := by
  let f : Spec (CommRingCat.of K) ⟶ X.left := Spec.map (CommRingCat.ofHom φ) ≫ hV.fromSpec
  have hf : f ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hV
      (le_top.trans_eq X.hom.preimage_top.symm)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    rw [Category.assoc, ← h, ← Spec.map_comp, ← hφ]
    rfl
  let q : testScheme K ⟶ X := Over.homMk f hf
  have h : ⊤ ≤ q.left ⁻¹ᵁ V := fun x _ ↦
    hV.range_fromSpec.le ⟨Spec.map (CommRingCat.ofHom φ) x, rfl⟩
  refine ⟨q, h, fun a ↦ ?_⟩
  have h₁ := (cancel_mono hV.fromSpec).1 (left_eq_curveValue hV h).symm
  exact congrArg (fun ψ ↦ ψ.hom a) (Spec.map_injective h₁)

end CurvePoint

section Smooth

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] {V : X.Opens}

/-- The functions on an affine open are smooth over the constants. -/
theorem smooth_constants (hV : IsAffineOpen V) : (constants f V).Smooth := by
  have hc : constants f V =
      (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := by
    rw [← CommRingCat.hom_comp]
    congr 1
  rw [hc]
  exact (RingHom.Smooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)).comp
      (f.smooth_appLE (isAffineOpen_top _) hV _)

end Smooth

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {V : X.left.Opens} {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

omit [IsAlgClosed k] [CharZero k] in
/-- Algebras that are smooth over a smooth one are smooth. -/
theorem smooth_of_hom {A B : CommAlgCat.{u} k} (f : A ⟶ B) (hf : f.hom.toRingHom.Smooth)
    (hA : Algebra.Smooth k A) : Algebra.Smooth k B := by
  have h := (RingHom.smooth_algebraMap.2 hA).comp hf
  have e : f.hom.toRingHom.comp (algebraMap k A) = algebraMap k B := f.hom.comp_algebraMap
  rw [e] at h
  exact RingHom.smooth_algebraMap.1 h

omit [CharZero k] [Algebra.FiniteType k H] in
/-- A map of the disc to a bundle over a larger algebra. -/
theorem discOverMap_comp_proj {R W C : CommAlgCat.{u} k}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} {x : specOver R ⟶ X}
    {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {ι : R ⟶ W} {σ : discOver k W ⟶ P.tot}
    (hσ : σ ≫ P.proj = discOverMap ι ≫ seriesDisc hV hs hx) {φ : R ⟶ C} {e : W ⟶ C}
    (h : φ = ι ≫ e) {q : specOver C ⟶ X} (hq : ⊤ ≤ q.left ⁻¹ᵁ V)
    (hxq : algHomEquivSpec φ.hom ≫ x = q) :
    (discOverMap e ≫ σ) ≫ P.proj = seriesDisc hV hs hq ≫ X ◁ algHomEquivSpec φ.hom := by
  rw [seriesDisc_comp hV hs hx hq φ hxq, Category.assoc, hσ, h, discOverMap_comp, Category.assoc]

/-- **A versal point without frames** from a chart of the gerbe. -/
theorem exists_isVersal_zero {b : (squareRootGerbe L).obj}
    (hb : (squareRootGerbe L).HasInfinitesimalLifting b)
    (hsm : Algebra.Smooth k ((squareRootGerbe L).p.obj b)) :
    ∃ a : FramedPoint hV hs (squareRootGerbeProj L), a.IsVersal 0 ∧
      Algebra.Smooth k ((squareRootGerbe L).p.obj a.point) ∧
      ∀ {w : (squareRootGerbe L).obj} (_ : b ⟶ w)
        (x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj w)) ⟶ X),
        ⊤ ≤ x.left ⁻¹ᵁ V → ∃ (w' : (squareRootGerbe L).obj) (l : w ⟶ w') (n : a.point ⟶ w'),
          ((squareRootGerbe L).p.map l).hom.toRingHom.Smooth ∧
          Function.Surjective
            (PrimeSpectrum.comap ((squareRootGerbe L).p.map l).hom.toRingHom) ∧
          algHomEquivSpec (BunPoint.Hom.map ((squareRootGerbeProj L).map l)).hom ≫ x =
            algHomEquivSpec (BunPoint.Hom.map ((squareRootGerbeProj L).map n)).hom ≫
              a.position := by
  let _ : Algebra k Γ(X.left, V) := (constants X.hom V).toAlgebra
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have hO : Algebra.Smooth k Γ(X.left, V) := smooth_constants X.hom hV
  obtain ⟨a₁, n₁, j, hj, hn₁⟩ := (squareRootGerbe L).exists_tensorPoint b Γ(X.left, V)
  obtain ⟨x₁, hx₁, hxj⟩ := exists_curveValue_eq (X := X) (K := a₁.point.algebra) hV j.toRingHom
    j.comp_algebraMap
  obtain ⟨W, ι, hι, hι', σ, hσ⟩ := exists_smooth_discFrame hV hs hx₁ a₁.point.torsor
  obtain ⟨a₂, n₂, e, hn₂⟩ := (squareRootGerbe L).exists_lift_iso a₁ ι
  have hq : ⊤ ≤ (algHomEquivSpec n₂.point.map.hom ≫ x₁).left ⁻¹ᵁ V := top_le_preimage_comp hx₁ _
  have hσ' : (discOverMap e.hom ≫ σ) ≫ a₁.point.torsor.proj =
      seriesDisc hV hs hq ≫ X ◁ algHomEquivSpec n₂.point.map.hom :=
    discOverMap_comp_proj hV hs hσ hn₂ hq rfl
  let a : FramedPoint hV hs (squareRootGerbeProj L) :=
    ⟨a₂, algHomEquivSpec n₂.point.map.hom ≫ x₁, hq, .ofMap n₂.point.torsor hq _ hσ'⟩
  have hpos {w : (squareRootGerbe L).obj} (g : a₂ ⟶ w) {x : specOver w.point.algebra ⟶ X}
      (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
      (h : ∀ o, ((squareRootGerbe L).p.map (n₂ ≫ g)).hom (j o) = curveValue x hx o) :
      algHomEquivSpec g.point.map.hom ≫ a.position = x := by
    refine eq_of_curveValue hV (top_le_preimage_comp hq _) hx fun o ↦ ?_
    rw [← h]
    exact (map_curveValue (comp_position n₂ g x₁) hx₁ _ o).symm.trans
      (congrArg ((squareRootGerbe L).p.map (n₂ ≫ g)).hom (hxj o))
  have hn₂' : ((squareRootGerbe L).p.map n₂).hom.toRingHom.Smooth := by
    rw [hn₂]
    exact hι.comp (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  have hn₂s : Function.Surjective
      (PrimeSpectrum.comap ((squareRootGerbe L).p.map n₂).hom.toRingHom) := by
    rw [hn₂]
    exact (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.1
      (RingHom.FaithfullyFlat.stableUnderComposition _ _
        (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨hι.flat, hι'⟩)
        (.of_bijective (CommAlgCat.algEquivOfIso e).bijective))).2
  refine ⟨a, ?_, smooth_of_hom _ hn₂' (smooth_of_hom _ (hn₁ hO) hsm), ?_⟩
  · intro t t₀ p hp hp' f
    obtain ⟨g₀, hg₀⟩ := hb p.hom hp hp' (n₁ ≫ n₂ ≫ f.hom)
    let β : Γ(X.left, V) →ₐ[k] t.point.point.algebra :=
      { curveValue t.position t.le_preimage with
        commutes' := curveValue_constants _ t.le_preimage }
    obtain ⟨γ, ⟨hγ, hγj⟩, -⟩ := hj ((squareRootGerbe L).p.map g₀) β
    obtain ⟨g₁, hg₁, hng₁⟩ := (squareRootGerbe L).exists_factor n₁ g₀ γ hγ.symm
    have hβ (o) :
        ((squareRootGerbe L).p.map g₁).hom (j o) = curveValue t.position t.le_preimage o := by
      rw [hg₁]
      exact AlgHom.congr_fun hγj o
    have h₁ : g₁ ≫ p.hom = n₂ ≫ f.hom := by
      refine (squareRootGerbe L).hom_ext_of_factor n₁ ?_ (by rw [← Category.assoc, hng₁, hg₀])
      refine (hj ((squareRootGerbe L).p.map (g₀ ≫ p.hom))
        (((squareRootGerbe L).p.map (g₁ ≫ p.hom)).hom.comp j)).unique ⟨?_, rfl⟩ ⟨?_, ?_⟩
      · rw [← Functor.map_comp, ← Category.assoc, hng₁]
      · rw [← Functor.map_comp, hg₀]
      · refine AlgHom.ext fun o ↦ ?_
        have h1 := map_curveValue p.position_comp t.le_preimage t₀.le_preimage o
        have h2 := map_curveValue f.position_comp a.le_preimage t₀.le_preimage o
        have h3 :
            ((squareRootGerbe L).p.map n₂).hom (j o) = curveValue a.position a.le_preimage o :=
          (congrArg ((squareRootGerbe L).p.map n₂).hom (hxj o).symm).trans
            (map_curveValue rfl hx₁ hq o)
        rw [Functor.map_comp, Functor.map_comp]
        refine (congrArg ((squareRootGerbe L).p.map f.hom).hom h3).trans
          (h2.trans (h1.symm.trans ?_))
        exact (congrArg ((squareRootGerbe L).p.map p.hom).hom (hβ o)).symm
    obtain ⟨g₂, hg₂, hgp⟩ := (squareRootGerbe L).exists_smooth_lift hn₂' p.hom hp hp' h₁
    exact ⟨⟨g₂, hpos g₂ t.le_preimage fun o ↦ by rw [hg₂]; exact hβ o, jetι_zero_comp _ _⟩, hgp⟩
  · intro w c x hx
    let β : Γ(X.left, V) →ₐ[k] w.point.algebra :=
      { curveValue x hx with commutes' := curveValue_constants _ hx }
    obtain ⟨γ, ⟨hγ, hγj⟩, -⟩ := hj ((squareRootGerbe L).p.map c) β
    obtain ⟨c₁, hc₁, -⟩ := (squareRootGerbe L).exists_factor n₁ c γ hγ.symm
    obtain ⟨w', l, r, hlr, hl, hl'⟩ := (squareRootGerbe L).exists_pushoutPoint c₁ n₂ hn₂' hn₂s
    refine ⟨w', l, r, hl, hl', (hpos r (top_le_preimage_comp hx _) fun o ↦ ?_).symm⟩
    rw [← hlr, Functor.map_comp, hc₁]
    exact (congrArg ((squareRootGerbe L).p.map l).hom (AlgHom.congr_fun hγj o)).trans
      (map_curveValue rfl hx _ o)

omit hV hs in
/-- **Versal points reach all bundles** with a root and a point of the curve; a map to a point with
a frame may be chosen to keep the frame to finite order. -/
theorem exists_isVersal [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k (A := H)) (N : ℕ)
    (b : (squareRootGerbe L).obj)
    (x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj b)) ⟶ X)
    (p : PrimeSpectrum (BunPoint.algebra ((squareRootGerbeProj L).obj b))) :
    ∃ (V : X.left.Opens) (s : Γ(X.left, V)) (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
      (a : FramedPoint hV hs (squareRootGerbeProj L)) (w : (squareRootGerbe L).obj) (m : b ⟶ w)
      (n : a.point ⟶ w), a.IsVersal N ∧ (∀ ⦃t⦄, a.Hom 0 t → Nonempty (a.Hom N t)) ∧
        Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj a.point)) ∧
        (BunPoint.Hom.map ((squareRootGerbeProj L).map m)).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap
          (BunPoint.Hom.map ((squareRootGerbeProj L).map m)).hom.toRingHom) ∧
        algHomEquivSpec (BunPoint.Hom.map ((squareRootGerbeProj L).map m)).hom ≫ x =
          algHomEquivSpec (BunPoint.Hom.map ((squareRootGerbeProj L).map n)).hom ≫ a.position := by
  obtain ⟨I, a₀, hsm, hlift, hreach⟩ := exists_smooth_gerbeCharts hG X L
  obtain ⟨i, w₀, m₀, ⟨n₀⟩, hm₀, p₀, hp₀⟩ := hreach b p
  let x₀ := algHomEquivSpec (BunPoint.Hom.map ((squareRootGerbeProj L).map m₀)).hom ≫ x
  obtain ⟨V, hxV, hV, s, hs⟩ := exists_isCoordinate X.hom (x₀.left p₀)
  obtain ⟨w₁, m₁, hm₁, ⟨p₁, hp₁⟩, hr₁⟩ := (squareRootGerbe L).exists_smooth_away w₀
    (x₀.left ⁻¹ᵁ V).isOpen hxV
  have hx₁ : ⊤ ≤ (algHomEquivSpec m₁.point.map.hom ≫ x₀).left ⁻¹ᵁ V := fun q _ ↦ hr₁ ⟨q, rfl⟩
  obtain ⟨a, ha, hsa, har⟩ := exists_isVersal_zero hV hs (hlift i) (hsm i)
  obtain ⟨w, l, n, hl, hls, hln⟩ := har (n₀ ≫ m₁) _ hx₁
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  obtain ⟨c, n', r, hc, hcN, hnr, hn', hcp⟩ := a.exists_jets N
  refine ⟨V, s, hV, hs, c, w, m₀ ≫ m₁ ≫ l, r ≫ n, hc ha, fun t g ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, -⟩ := hcN (t := t) ⟨n' ≫ g.hom, (comp_position n' g.hom a.position).trans
      ((congrArg (algHomEquivSpec g.hom.point.map.hom ≫ ·) hcp).trans g.position_comp),
      jetι_zero_comp _ _⟩
    exact ⟨f⟩
  · exact smooth_of_hom _ hn' hsa
  · exact hm₀.comp (hm₁.comp hl)
  · obtain ⟨p₂, rfl⟩ := hls p₁
    exact ⟨p₂, (congrArg _ hp₁).trans hp₀⟩
  · have h1 : algHomEquivSpec r.point.map.hom ≫ c.position = a.position := by
      refine (congrArg (algHomEquivSpec r.point.map.hom ≫ ·) hcp.symm).trans ?_
      refine (comp_position n' r a.position).symm.trans ?_
      rw [hnr]
      exact (congrArg (· ≫ a.position) algHomEquivSpec_id).trans (Category.id_comp _)
    refine (comp_position m₀ (m₁ ≫ l) x).trans ((comp_position m₁ l x₀).trans (hln.trans ?_))
    exact (congrArg (algHomEquivSpec n.point.map.hom ≫ ·) h1).symm.trans
      (comp_position r n c.position).symm

end SatakeTheory.HeckeSlices

end
