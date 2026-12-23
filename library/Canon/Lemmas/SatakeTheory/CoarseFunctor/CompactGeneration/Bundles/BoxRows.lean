import Canon.Lemmas.ClassicalLanglands.BunG.Charts.OpenPair
import Canon.Lemmas.LanglandsTheory.DetRatio.DetEval
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SectionRowsMaps
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# Sections of the adjoint bundle on products of opens as rows

The sections of the adjoint bundle of a torsor on `X × Spec R` over the two charts and over the
overlap are the rows of the family of torsors on the charts, compatibly with restriction and with
maps of torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.DetCohomology BeilinsonDrinfeldGrassmannian
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra LanglandsStatement LanglandsSpectral
  LanglandsTheory
open ClassicalLanglands.Picard (TwoChartCover)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor.Bundles

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A] {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  {U : X.left.Opens} (R : Type u) [CommRing R] [Algebra k R]

/-- The chart of the product maps to the product of the opens. -/
theorem prodChart_mem_box (hU : ∀ x, ι.left x ∈ U) (x) :
    (prodChart ι R).left x ∈ box X.hom ((Spec (.of R)).asOver (Spec (.of k))) U ⊤ := by
  refine ⟨?_, trivial⟩
  have h := congrArg (fun f ↦ f.left x) (prodChart_fst ι R)
  exact (congrArg (· ∈ U) h).mpr (hU _)

/-- The chart of the product covers the product of the opens. -/
theorem box_le_opensRange_prodChart (h : IsOpenImmersion (prodChart ι R).left)
    (hU : ∀ x ∈ U, x ∈ Set.range ι.left) :
    box X.hom ((Spec (.of R)).asOver (Spec (.of k))) U ⊤ ≤ (prodChart ι R).left.opensRange := by
  intro x hx
  obtain ⟨y, hy⟩ := hU _ hx.1
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
    ((isPullback_prodChart ι R).map (Over.forget _)) x y hy.symm
  exact ⟨z, hz⟩

section Point

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ}
  (e : Module.Basis (Fin n) k (adjointComodule k H))
  {a b : BunPoint X (hopfGroup k H)} (A : Presentation.Restriction C a)
  (B : Presentation.Restriction C b)

/-- The first chart of the product maps to the first box. -/
theorem chart₀_mem_box (R : Type u) [CommRing R] [Algebra k R] (x) :
    (C.chart₀ R).left x ∈ box X.hom ((Spec (.of R)).asOver (Spec (.of k))) C.U₀ ⊤ :=
  prodChart_mem_box (A := C.toTwoChartCurve.A₀) (ι := C.ι₀) R
    (fun x ↦ C.isAffineOpen₀.range_fromSpec.le ⟨x, rfl⟩) x

/-- The second chart of the product maps to the second box. -/
theorem chart₁_mem_box (R : Type u) [CommRing R] [Algebra k R] (x) :
    (C.chart₁ R).left x ∈ box X.hom ((Spec (.of R)).asOver (Spec (.of k))) C.U₁ ⊤ :=
  prodChart_mem_box (A := C.toTwoChartCurve.A₁) (ι := C.ι₁) R
    (fun x ↦ C.isAffineOpen₁.range_fromSpec.le ⟨x, rfl⟩) x

/-- The overlap of the charts of the product maps to the box of the overlap. -/
theorem overlap_mem_box (R : Type u) [CommRing R] [Algebra k R] (x) :
    (algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ C.chart₀ R).left x ∈
      box X.hom ((Spec (.of R)).asOver (Spec (.of k))) (C.U₀ ⊓ C.U₁) ⊤ := by
  have h {Y Z W : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Z) (g : Z ⟶ W) (x : Y.left) :
      (f ≫ g).left x = g.left (f.left x) := rfl
  have h₀ := chart₀_mem_box (C := C) R
    ((algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k)).left x)
  have h₁ := chart₁_mem_box (C := C) R
    ((algHomEquivSpec ((C.toTwoChartCurve.res₁ R).restrictScalars k)).left x)
  rw [← h] at h₀ h₁
  rw [← (C.isPullback_chart R).w] at h₁
  exact ⟨⟨h₀.1, h₁.1⟩, trivial⟩

/-- The rows of a section over the first box. -/
def rows₀ : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤) →+
    A.family.P₀.rows (adjointCoeff e) :=
  bundleRows A.isRealisation.isBaseChange₀ (chart₀_mem_box a.algebra) e

/-- The rows of a section over the second box. -/
def rows₁ : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤) →+
    A.family.P₁.rows (adjointCoeff e) :=
  bundleRows A.isRealisation.isBaseChange₁ (chart₁_mem_box a.algebra) e

/-- The rows of a section over the box of the overlap. -/
def rows : Γ(pointBundle a, box X.hom (testScheme a.algebra) (C.U₀ ⊓ C.U₁) ⊤) →+
    A.family.P.rows (adjointCoeff e) :=
  bundleRows (A.family.ι₀.isBaseChange.comp A.isRealisation.isBaseChange₀)
    (overlap_mem_box a.algebra) e

theorem bijective_rows₀ : Function.Bijective (rows₀ e A) := by
  have h : IsOpenImmersion (C.chart₀ a.algebra).left := (C.isOpenPair_chart a.algebra).left
  exact bijective_bundleRows _ _ e h
    (box_le_opensRange_prodChart (A := C.toTwoChartCurve.A₀) (ι := C.ι₀) a.algebra h
      C.isAffineOpen₀.range_fromSpec.ge)

theorem bijective_rows₁ : Function.Bijective (rows₁ e A) := by
  have h : IsOpenImmersion (C.chart₁ a.algebra).left := (C.isOpenPair_chart a.algebra).right
  exact bijective_bundleRows _ _ e h
    (box_le_opensRange_prodChart (A := C.toTwoChartCurve.A₁) (ι := C.ι₁) a.algebra h
      C.isAffineOpen₁.range_fromSpec.ge)

theorem bijective_rows : Function.Bijective (rows e A) := by
  have hj := C.isOpenPair_chart a.algebra
  have hp := C.isPullback_chart a.algebra
  refine bijective_bundleRows _ _ e (Chart.isOpenImmersion_inter hj hp) fun x hx ↦ ?_
  rw [box_inf] at hx
  exact (Chart.coe_openLeft_inf_openRight hj hp).le
    ⟨box_le_opensRange_prodChart (A := C.toTwoChartCurve.A₀) (ι := C.ι₀) a.algebra hj.left
      C.isAffineOpen₀.range_fromSpec.ge hx.1,
    box_le_opensRange_prodChart (A := C.toTwoChartCurve.A₁) (ι := C.ι₁) a.algebra hj.right
      C.isAffineOpen₁.range_fromSpec.ge hx.2⟩

/-- The rows of a restriction from the first box. -/
theorem rows_resBox₀ (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤)) :
    rows e A (resBox inf_le_left s) = A.family.ι₀.mapRows (rows₀ e A s) :=
  bundleRows_map _ _ e _ _ A.family.ι₀ rfl (box_mono inf_le_left le_rfl) s

/-- The rows of a restriction from the second box. -/
theorem rows_resBox₁ (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤)) :
    rows e A (resBox inf_le_right s) = A.family.ι₁.mapRows (rows₁ e A s) :=
  bundleRows_map _ _ e _ _ A.family.ι₁ A.isRealisation.comm.symm (box_mono inf_le_right le_rfl) s

/-- The whole spectrum as an affine open. -/
abbrev wholeOpen (R : CommAlgCat.{u} k) : (testScheme R).left.affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

/-- The map of sections over a box along a map of points. -/
def boxMap (φ : a ⟶ b) (U : X.left.Opens) :
    Γ(pointBundle a, box X.hom (testScheme a.algebra) U ⊤) →+
      Γ(pointBundle b, box X.hom (testScheme b.algebra) U ⊤) :=
  pointBoxHom φ (W := wholeOpen a.algebra) (W' := wholeOpen b.algebra) le_top U

/-- The rows of a pulled back section over the first box. -/
theorem rows₀_boxMap (φ : a ⟶ b)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤)) :
    rows₀ e B (boxMap φ C.U₀ s) = (A.hom B φ).hom₀.mapRows (rows₀ e A s) :=
  bundleRows_pullSection _ _ e _ φ.torsor (A.hom B φ).hom₀ (A.hom_spec B φ).1 _
    (box_le_preimage_whisker (testHom φ.map) C.U₀ le_top) s

/-- The rows of a pulled back section over the second box. -/
theorem rows₁_boxMap (φ : a ⟶ b)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤)) :
    rows₁ e B (boxMap φ C.U₁ s) = (A.hom B φ).hom₁.mapRows (rows₁ e A s) :=
  bundleRows_pullSection _ _ e _ φ.torsor (A.hom B φ).hom₁ (A.hom_spec B φ).2 _
    (box_le_preimage_whisker (testHom φ.map) C.U₁ le_top) s

/-- The rows of a pulled back section over the box of the overlap. -/
theorem rows_boxMap (φ : a ⟶ b)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) (C.U₀ ⊓ C.U₁) ⊤)) :
    rows e B (boxMap φ (C.U₀ ⊓ C.U₁) s) = (A.hom B φ).homOverlap.mapRows (rows e A s) := by
  refine bundleRows_pullSection _ _ e _ φ.torsor (A.hom B φ).homOverlap ?_ _
    (box_le_preimage_whisker (testHom φ.map) (C.U₀ ⊓ C.U₁) le_top) s
  have h := (AffineTorsor.Hom.specMap_comm_iff A.family.ι₀ (A.hom B φ).homOverlap (A.hom B φ).hom₀
    B.family.ι₀).1 (A.hom B φ).comm₀
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.map₀) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (A.hom_spec B φ).1).trans
      (Category.assoc _ _ _).symm)))

/-- Scaling of sections over the first box. -/
theorem rows₀_smul (r : a.algebra)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₀ ⊤)) :
    rows₀ e A (openParam a.algebra (wholeOpen a.algebra) r • s) =
      (r ⊗ₜ[k] (1 : C.toTwoChartCurve.A₀)) • rows₀ e A s := by
  refine (bundleRows_smul _ _ e _ s).trans (congrArg (· • rows₀ e A s) ?_)
  refine Eq.trans (congrArg (chartFunction _ _) ?_) (chartFunction_globalScalars
    (prodChart_snd C.ι₀ a.algebra) (chart₀_mem_box a.algebra) r)
  exact ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ _)
    ((Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom r)

/-- Scaling of sections over the second box. -/
theorem rows₁_smul (r : a.algebra)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) C.U₁ ⊤)) :
    rows₁ e A (openParam a.algebra (wholeOpen a.algebra) r • s) =
      (r ⊗ₜ[k] (1 : C.toTwoChartCurve.A₁)) • rows₁ e A s := by
  refine (bundleRows_smul _ _ e _ s).trans (congrArg (· • rows₁ e A s) ?_)
  refine Eq.trans (congrArg (chartFunction _ _) ?_) (chartFunction_globalScalars
    (prodChart_snd C.ι₁ a.algebra) (chart₁_mem_box a.algebra) r)
  exact ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ _)
    ((Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom r)

/-- Scaling of sections over the box of the overlap. -/
theorem rows_smul (r : a.algebra)
    (s : Γ(pointBundle a, box X.hom (testScheme a.algebra) (C.U₀ ⊓ C.U₁) ⊤)) :
    rows e A (openParam a.algebra (wholeOpen a.algebra) r • s) =
      (r ⊗ₜ[k] (1 : C.toTwoChartCurve.A)) • rows e A s := by
  refine (bundleRows_smul _ _ e _ s).trans (congrArg (· • rows e A s) ?_)
  refine (Eq.trans (congrArg (chartFunction _ _) ?_) (chartFunction_globalScalars
    (φ := ((C.toTwoChartCurve.res₀ a.algebra).restrictScalars k).comp
      Algebra.TensorProduct.includeLeft) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (prodChart_snd C.ι₀ a.algebra)).trans (algHomEquivSpec_comp _ _).symm))
    (overlap_mem_box a.algebra) r)).trans ?_
  · exact ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ _)
      ((Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom r)
  · simp

end Point

end SatakeTheory.CoarseFunctor.Bundles
