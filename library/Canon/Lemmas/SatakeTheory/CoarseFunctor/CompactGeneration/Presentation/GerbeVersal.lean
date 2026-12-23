import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.UniversalGenerator
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Versal

/-!
# The constant Lie algebra of the chart of framed bundles in the gerbe

The chart of framed bundles in the gerbe of square roots carries the universal generator of the root
over the chart of framed bundles. So the derivations along the maps out of it have a constant basis:
the matrices on the frame, the numbers on the generator of the root and the vectors on the
coordinates.

## Main definitions

* `SatakeTheory.CoarseFunctor.Presentation.rootConstants`: the order of the factors.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart.exists_isRootedPoint`: the chart in the gerbe
  over the chart of framed bundles.
* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart.exists_isConstantAlgebra`: the constant Lie
  algebra.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry LanglandsStatement
open LanglandsSpectral (FrameScheme)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SatakeTheory.CoarseFunctor.Presentation

section Chart

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} {Q : FrameScheme C c m a}

variable (Q) in
/-- **The constant Lie algebra of the chart of framed bundles**: the constant matrices on the frame
and the constant vectors on the coordinates. -/
theorem exists_isConstantAlgebra_chartFamily (hc : FDComod.IsComatrix (k := k) c) :
    ∃ θ : Matrix (Fin a) (Fin a) k × (Fin (Nat.card Q.ι) → k) →ₗ⁅k⁆ Atiyah (chartFamily Q),
      IsConstantAlgebra θ ∧ ∀ x, θ x = constantDerivation hc (Hom.id (chartFamily Q)) x := by
  refine ⟨{ (constantDerivation hc (Hom.id (chartFamily Q)) :
    Matrix (Fin a) (Fin a) k × (Fin (Nat.card Q.ι) → k) →ₗ[k] Atiyah (chartFamily Q)) with
      map_lie' := fun {x y} ↦ constantDerivation_lie hc x y }, ?_, fun x ↦ rfl⟩
  intro S _ _ f T' h
  have h₁ := isBaseChange_constantDerivation hc h
  refine (congrArg (IsBaseChange S) (LinearMap.ext fun x ↦ ?_)).mp h₁
  exact (postcomp_constantDerivation hc (Hom.id (chartFamily Q)) h x).symm

end Chart

section Prestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- The point under a chart of the gerbe with a generator `δ` of the root carries the universal
generator `δ²` of the line. -/
theorem IsRootedPoint.existsUnique_line {a : X.obj} {b : SquareRootPoint L} {m : a ⟶ b.point}
    {δ : b.root} (h : IsRootedPoint m δ) {y : X.obj} (f : a ⟶ y) {e : L.module y}
    (he : Submodule.span (X.p.obj y) {e} = ⊤) :
    ∃! g : b.point ⟶ y, m ≫ g = f ∧ L.map g (b.square δ δ) = e := by
  let Q : SquareRootPoint L := .ofGenerator y e he
  have h₁ : Q.square (1 : X.p.obj y) (1 : X.p.obj y) = e :=
    show ((1 : X.p.obj y) * 1) • e = e by rw [one_mul, one_smul]
  obtain ⟨g, ⟨hg, hgδ⟩, hgu⟩ := h.existsUnique (Q := Q) f (1 : X.p.obj y) Ideal.span_singleton_one
  refine ⟨g.point, ⟨hg, (g.map_square δ δ).trans ((congrArg₂ (fun x y ↦ Q.square x y) hgδ
    hgδ).trans h₁)⟩, fun g' ⟨hg', hge'⟩ ↦ ?_⟩
  · obtain ⟨g₁, rfl, hg₁⟩ := exists_hom_of_square_eq (Q := Q) h.span_eq_top g' (h₁.trans hge'.symm)
    exact congrArg SquareRootPoint.Hom.point (hgu g₁ ⟨hg', hg₁⟩)

end Prestack

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- The generator `δ²` of the line in terms of families on the two charts. -/
theorem IsRootedPoint.isUniversal {a : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {b : SquareRootPoint L} {m : a ⟶ b.point} {δ : b.root} (h : IsRootedPoint (L := L) m δ)
    (A : Restriction C a) (B : Restriction C b.point) :
    (lineCocycle B (span_square_self b h.span_eq_top)).IsUniversal (A.arrow B m) := by
  intro d F f u
  obtain ⟨e, D, rfl⟩ := Restriction.exists_obj_eq d
  obtain ⟨F, rfl⟩ := (B.arrow_bijective D).surjective F
  obtain ⟨f, rfl⟩ := (A.arrow_bijective D).surjective f
  have hω := span_square_self b h.span_eq_top
  let v : ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj e : Type u)ˣ := u
  have key : ∀ G : b.point ⟶ e, (lineCocycle B hω).ratio (B.arrow D G) (B.arrow D F) = u ↔
      L.map G (b.square δ δ) = v.1 • L.map F (b.square δ δ) := fun G ↦ by
    refine (iff_of_eq (congrArg (· = (u : D.obj.base)) (lineCocycle_ratio B hω D G F))).trans ?_
    exact ⟨fun h ↦ (lineRatio_smul hω G F).symm.trans (congrArg (· • L.map F (b.square δ δ)) h),
      fun h ↦ (eq_lineRatio hω h.symm).symm⟩
  obtain ⟨G, ⟨hG, hGu⟩, hG'⟩ := h.existsUnique_line f
    ((Submodule.span_singleton_smul_eq v.isUnit _).trans (span_singleton_map_eq_top L hω F))
  refine ⟨B.arrow D G, ⟨(A.arrow_comp B D m G).symm.trans (congrArg _ hG), (key G).2 hGu⟩, ?_⟩
  rintro G' ⟨h₁, h₂⟩
  obtain ⟨G', rfl⟩ := (B.arrow_bijective D).surjective G'
  exact congrArg _ (hG' G' ⟨(A.arrow_bijective D).injective ((A.arrow_comp B D m G').trans h₁),
    (key G').1 h₂⟩)

/-- The chart of framed bundles in the gerbe has the universal generator of the root over the chart
of framed bundles. -/
theorem IsGerbeChart.exists_isRootedPoint {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}
    {Q : FrameScheme C.toTwoChartCurve c m a} {p : SquareRootPoint L} {P : Restriction C p.point}
    {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → p.point.algebra}
    {δ : p.root} (hc : FDComod.IsComatrix (k := k) c) (hp : IsGerbeChart Q P v y δ)
    {w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {W : Restriction C w}
    {v₀ : Fin a → W.family.P₀.rows c × W.family.P₁.rows c} {y₀ : Fin (Nat.card Q.ι) → w.algebra}
    (hW : IsChartPoint Q W v₀ y₀) :
    ∃ μ : w ⟶ p.point, IsRootedPoint (L := L) μ δ ∧ (W.hom P μ).mapPair ∘ v₀ = v ∧
      ∀ i, μ.map.hom (y₀ i) = y i := by
  have h₁ := Q.existsUnique_point hp.surjective_cech hp.isFrame
  obtain ⟨x, hx, -⟩ := h₁
  have h₂ := hW.existsUnique_hom P hp.surjective_cech hp.isFrame hx y (hp.isUnit hx)
  obtain ⟨μ, ⟨hμ, hμy⟩, -⟩ := h₂
  refine ⟨μ, ⟨hp.span_eq_top, fun {Q'} f ε hε ↦ ?_⟩, hμ, hμy⟩
  obtain ⟨Z⟩ : Nonempty (Restriction C Q'.point) := ⟨restriction C Q'.point⟩
  have hZ := (W.hom Z f).surjective_cech hc hW.surjective_cech
  have hv := (W.hom Z f).isFrame hc
    (TwoChartTorsor.surjective_cech_mono hW.surjective_cech (by omega)) hW.isFrame
  have h₃ := Q.existsUnique_point hW.surjective_cech hW.isFrame
  obtain ⟨xw, hxw, -⟩ := h₃
  have hu := (hW.isUnit hxw).map f.map.hom
  rw [map_sum] at hu
  simp only [map_mul] at hu
  have hx₁ := Q.map (W.hom Z f) hxw
  have h₄ := hW.existsUnique_hom Z hZ hv hx₁ (f.map.hom ∘ y₀) hu
  have h₅ := hp.existsUnique_hom Z hZ hv hx₁ (f.map.hom ∘ y₀) hu hε
  obtain ⟨g, ⟨hg, hgy, hgε⟩, hgu⟩ := h₅
  have key : ∀ g : p ⟶ Q', μ ≫ g.point = f ↔ (P.hom Z g.point).mapPair ∘ v =
      (W.hom Z f).mapPair ∘ v₀ ∧ ∀ i, g.point.map.hom (y i) = f.map.hom (y₀ i) := fun g ↦ by
    have h₆ : (W.hom Z (μ ≫ g.point)).mapPair ∘ v₀ = (P.hom Z g.point).mapPair ∘ v :=
      (W.mapPair_hom_comp P Z μ g.point v₀).trans (congrArg _ hμ)
    have h₇ : ∀ i, (μ ≫ g.point).map.hom (y₀ i) = g.point.map.hom (y i) := fun i ↦
      congrArg g.point.map.hom (hμy i)
    refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_⟩, fun h ↦ ?_⟩
    · exact h₆.symm.trans (congrArg (fun f ↦ (W.hom Z f).mapPair ∘ v₀) h)
    · exact (h₇ i).symm.trans (congrArg (fun f ↦ BunPoint.Hom.map f (y₀ i)) h)
    · exact h₄.unique ⟨h₆.trans h.1, fun i ↦ (h₇ i).trans (h.2 i)⟩ ⟨rfl, fun _ ↦ rfl⟩
  exact ⟨g, ⟨(key g).2 ⟨hg, hgy⟩, hgε⟩, fun g' ⟨hg', hgε'⟩ ↦
    hgu g' ⟨((key g').1 hg').1, ((key g').1 hg').2, hgε'⟩⟩

/-- The constants of a chart of the gerbe: a number on the generator `δ` of the root, next to the
first factor, is half of a number on the generator `δ²` of the line, the last factor. -/
def rootConstants (k 𝔤 𝔥 : Type*) [Field k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤] [LieRing 𝔥]
    [LieAlgebra k 𝔥] : ((𝔤 × k) × 𝔥) ≃ₗ⁅k⁆ ((𝔤 × 𝔥) × k) where
  toFun x := ((x.1.1, x.2), 2 * x.1.2)
  map_add' x y := Prod.ext rfl (mul_add 2 x.1.2 y.1.2)
  map_smul' t x := Prod.ext rfl (mul_left_comm 2 t x.1.2)
  map_lie' {x y} := Prod.ext rfl (by
    change 2 * (x.1.2 * y.1.2 - y.1.2 * x.1.2) = 2 * x.1.2 * (2 * y.1.2) - 2 * y.1.2 * (2 * x.1.2)
    ring)
  invFun x := ((x.1.1, 2⁻¹ * x.2), x.1.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The constant Lie algebra of a chart of the gerbe with a generator of the root. -/
theorem IsRootedPoint.exists_isConstantAlgebra [CharZero k]
    {w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {p : SquareRootPoint L}
    {μ : w ⟶ p.point} {δ : p.root} (hμ : IsRootedPoint (L := L) μ δ) (W : Restriction C w)
    (P : Restriction C p.point) {𝔤 𝔥 : Type*} [LieRing 𝔤] [LieAlgebra k 𝔤] [LieRing 𝔥]
    [LieAlgebra k 𝔥] {θ : 𝔤 × 𝔥 →ₗ⁅k⁆ Atiyah W.family} (hθ : IsConstantAlgebra θ) :
    ∃ η : (𝔤 × k) × 𝔥 →ₗ⁅k⁆ Atiyah P.family, IsConstantAlgebra η ∧
      (∀ x, FamilyDerivation.ofTarget (W.hom P μ) (η x) =
        FamilyDerivation.ofSource (W.hom P μ) (θ (x.1.1, x.2))) ∧
      ∀ x, (rootForm P hμ.span_eq_top).1 (η x) = algebraMap k p.point.algebra x.1.2 := by
  obtain ⟨η, hη, hηm, hηρ⟩ := (hμ.isUniversal W P).exists_isConstantAlgebra hθ
  refine ⟨η.comp (rootConstants k 𝔤 𝔥).toLieHom, hη.comp_equiv _, fun x ↦ hηm _, fun x ↦ ?_⟩
  refine (congrArg ((2⁻¹ : k) • ·) (hηρ (rootConstants k 𝔤 𝔥 x))).trans ?_
  change (2⁻¹ : k) • algebraMap k p.point.algebra (2 * x.1.2) = _
  rw [Algebra.smul_def, ← map_mul, inv_mul_cancel_left₀ two_ne_zero]

/-- **The constant Lie algebra of the chart of framed bundles in the gerbe**: the constant matrices
on the frame, numbers on the generator of the root and vectors on the coordinates. -/
theorem IsGerbeChart.exists_isConstantAlgebra [CharZero k] {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ}
    {a : ℕ} {Q : FrameScheme C.toTwoChartCurve c m a} {p : SquareRootPoint L}
    {P : Restriction C p.point} {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c}
    {y : Fin (Nat.card Q.ι) → p.point.algebra} {δ : p.root} (hc : FDComod.IsComatrix (k := k) c)
    (hp : IsGerbeChart Q P v y δ) :
    ∃ θ : (Matrix (Fin a) (Fin a) k × k) × (Fin (Nat.card Q.ι) → k) →ₗ⁅k⁆ Atiyah P.family,
      IsConstantAlgebra θ ∧
      (∀ x, (θ x).mapPair ∘ v =
        P.family.twistFrame c (x.1.1.transpose.map (algebraMap k p.point.algebra)) v) ∧
      (∀ x, (rootForm P hp.span_eq_top).1 (θ x) = algebraMap k p.point.algebra x.1.2) ∧
      ∀ x i, (θ x).base (y i) = algebraMap k p.point.algebra (x.2 i) := by
  have h₁ := hp.exists_isRootedPoint hc (isChartPoint_chartRestriction (Q := Q) hc)
  obtain ⟨μ, hμ, hv, hy⟩ := h₁
  have h₂ := exists_isConstantAlgebra_chartFamily Q hc
  obtain ⟨θ₀, hθ₀, hθ₀'⟩ := h₂
  have h₃ := hμ.exists_isConstantAlgebra (chartRestriction Q) P hθ₀
  obtain ⟨θ, hθ, hθm, hθδ⟩ := h₃
  -- the derivations along the map from the chart of framed bundles
  have h₄ : ∀ x, FamilyDerivation.ofTarget ((chartRestriction Q).hom P μ) (θ x) =
      constantDerivation hc ((chartRestriction Q).hom P μ) (x.1.1, x.2) := fun x ↦
    (hθm x).trans ((congrArg (FamilyDerivation.ofSource _) (hθ₀' _)).trans
      (postcomp_constantDerivation hc (Hom.id (chartFamily Q)) _ _))
  refine ⟨θ, hθ, fun x ↦ ?_, hθδ, fun x i ↦ ?_⟩
  · have h₅ := constantDerivation_mapPair hc ((chartRestriction Q).hom P μ) (x.1.1, x.2)
    have h₆ : (θ x).mapPair ∘ ((chartRestriction Q).hom P μ).mapPair ∘ chartFrame Q =
        P.family.twistFrame c (x.1.1.transpose.map (algebraMap k p.point.algebra))
          (((chartRestriction Q).hom P μ).mapPair ∘ chartFrame Q) := funext fun j ↦
      (congrArg (fun z ↦ z.mapPair (chartFrame Q j)) (h₄ x)).trans (congrFun h₅ j)
    exact hv ▸ h₆
  · have h₅ := constantDerivation_base hc ((chartRestriction Q).hom P μ) (x.1.1, x.2) i
    have h₆ := (congrArg (fun z ↦ z.base (PairingAlgebra.coord _ i)) (h₄ x)).trans h₅
    exact (congrArg (θ x).base (hy i).symm).trans h₆

end SatakeTheory.CoarseFunctor.Presentation
