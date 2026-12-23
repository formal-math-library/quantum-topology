import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.LanglandsStatement.Whittaker.Character
import Canon.Lemmas.MainEquivalence.Chart.FrameTransition
import Canon.Lemmas.MainEquivalence.DeepBundles.AffineSpace
import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.Lemmas.MainEquivalence.Torsors.RationalPlaces
import Canon.Lemmas.MainEquivalence.Torsors.TorusPairs
import Canon.Lemmas.FurtherProofs.SemistableCriterion.DedekindCharts
import Canon.MainEquivalence.GluedAtlas

/-!
# Split pairs without zeros

If the line of a simple root is the canonical bundle, then a differential with values in its dual is
a function, so it has no zeros. This is the case for the torus bundle `ρ(ω)`.

## Main results

* `ClassicalLanglands.CurveBridge.exists_formDivisor_eq`: the divisor of a differential from frames.
* `LanglandsStatement.TorusFrame.IsPair.zeros_eq_zero`: a split pair without zeros.
* `LanglandsStatement.TorusFrame.exists_isPair_of_isRhoTorsor`: the split pair of linear forms.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet TopologicalSpace KaehlerDifferential

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- **The divisor of a differential from frames**: if a line with frames on two open sets is the
canonical bundle, then some differential has the divisor of the first frame. -/
theorem exists_formDivisor_eq {L : X.Modules} (φ : L ≅ Scheme.canonicalBundle f) {U₀ U₁ : X.Opens}
    [Nonempty ↑(U₀ ⊓ U₁)] (hcov : U₀ ⊔ U₁ = ⊤) {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)}
    (he₀ : L.IsTrivializingSection e₀) (he₁ : L.IsTrivializingSection e₁) {u : Γ(X, U₀ ⊓ U₁)}
    (hu : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      u • L.presheaf.map (homOfLE inf_le_left).op e₀) :
    letI := functionFieldAlgebra f
    haveI := isCurveField f
    ∃ η : Ω[X.functionField⁄k], η ≠ 0 ∧ ∀ y : closedPoints X,
      (y.1 ∈ U₀ → CurveField.formDivisor η (toPlace f y) = 0) ∧
      (y.1 ∈ U₁ → CurveField.formDivisor η (toPlace f y) =
        -CurveField.ord (toPlace f y) (X.germToFunctionField (U₀ ⊓ U₁) u)) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  have : Nonempty U₀ := ‹Nonempty ↑(U₀ ⊓ U₁)›.map fun x ↦ ⟨x.1, x.2.1⟩
  have : Nonempty U₁ := ‹Nonempty ↑(U₀ ⊓ U₁)›.map fun x ↦ ⟨x.1, x.2.2⟩
  have hf₀ := isFrame_single_of_isTrivializingSection he₀
  have hf₁ := isFrame_single_of_isTrivializingSection he₁
  have hL : HasLineFrames L := fun x ↦ by
    rcases (show x ∈ U₀ ⊔ U₁ from hcov ▸ trivial) with h | h
    · exact ⟨U₀, h, _, hf₀⟩
    · exact ⟨U₁, h, _, hf₁⟩
  have hv : toFibre L U₀ e₀ ≠ 0 := hf₀.linearIndependent_toFibre.ne_zero 0
  have hv₁ : toFibre L U₁ e₁ ≠ 0 := hf₁.linearIndependent_toFibre.ne_zero 0
  obtain ⟨D, hD⟩ := exists_isDivisorOf f hL hv
  have h₁ : toFibre L U₁ e₁ = X.germToFunctionField (U₀ ⊓ U₁) u • toFibre L U₀ e₀ := by
    rw [← toFibre_res (V := U₀ ⊓ U₁) inf_le_right e₁, hu, toFibre_smul, toFibre_res]
  have hu₀ : X.germToFunctionField (U₀ ⊓ U₁) u ≠ 0 := fun h ↦ hv₁ (by rw [h₁, h, zero_smul])
  have hη := (fibreEquiv φ).map_ne_zero_iff.2 hv
  have hω : omegaFibre f (fibreEquiv φ (toFibre L U₀ e₀)) ≠ 0 := (omegaFibre f).map_ne_zero_iff.2 hη
  have h : D = CurveField.formDivisor (omegaFibre f (fibreEquiv φ (toFibre L U₀ e₀))) :=
    (hD.map φ).eq (hasLineFrames_canonicalBundle f) hη fun P g ↦ by
      rw [mem_lattice_canonicalBundle_iff, map_smul, CurveField.smul_mem_regularForms_iff P hω,
        CurveField.divisorLattice, CurveField.formDivisor_apply]
  refine ⟨_, hω, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · rw [← h, ← hD.ord_eq hf₀ y hy one_ne_zero (one_smul _ _).symm, CurveField.ord_one]
  · rw [← h, ← CurveField.ord_inv]
    exact (hD.ord_eq hf₁ y hy (inv_ne_zero hu₀)
      (by rw [h₁, smul_smul, inv_mul_cancel₀ hu₀, one_smul])).symm

end ClassicalLanglands.CurveBridge

namespace LanglandsStatement.TorusFrame

open ClassicalLanglands CurveField HopfAlgebra SatakeTheory.MainEquivalence TensorProduct
open Multiplicative (ofAdd)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}

/-- **A split pair without zeros**: if the line of a simple root is the canonical bundle, then its
differential has no zeros. -/
theorem IsPair.zeros_eq_zero {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X}
    {w : TorusFrame F} {l : ι → Module.Dual k w.curve.A} {p : RootPair X D b} (hp : w.IsPair l p)
    (i : b.support) (φ : F.associatedBundle (FDComod.character k (D.P.root i)) ≅
      Scheme.canonicalBundle X.hom) (y : Place k (FunctionField X)) : p.zeros i y = 0 := by
  have := CurveBridge.isIntegral X.hom
  have := w.cover.nonempty_inf
  obtain ⟨e₀, e₁, he₀, he₁, h⟩ := w.twoCharts.exists_frames w.cover.isAffineOpen₀
    w.cover.isAffineOpen₁ (w.cover.basicOpen_t ▸ w.cover.isAffineOpen₀.basicOpen w.cover.t) rfl rfl
    (D.P.root i)
  obtain ⟨η, hη, hy⟩ : ∃ η : Ω[FunctionField X⁄k], η ≠ 0 ∧
      ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
        (ratPointImage x ∈ w.cover.U₀ → formDivisor η (FunctionField.place x) = 0) ∧
        (ratPointImage x ∈ w.cover.U₁ → formDivisor η (FunctionField.place x) =
          -ord (FunctionField.place x)
            (FunctionField.ofOverlap w.cover (1 ⊗ₜ w.point (ofAdd (D.P.root i))))) := by
    obtain ⟨η, hη, h⟩ := CurveBridge.exists_formDivisor_eq X.hom φ w.cover.sup_eq_top he₀ he₁ h
    refine ⟨η, hη, fun x ↦ ⟨(h ⟨_, isClosed_singleton_ratPointImage x⟩).1, fun hx ↦
      ((h ⟨_, isClosed_singleton_ratPointImage x⟩).2 hx).trans
        (congrArg (-ord (FunctionField.place x) ·) ?_)⟩⟩
    exact (congrArg (X.left.germToFunctionField (w.cover.U₀ ⊓ w.cover.U₁))
      (one_smul k (w.point (ofAdd (D.P.root i))))).symm
  obtain ⟨g, hg⟩ := exists_smul_eq_of_ne_zero (k := k) hη (p.form i)
  have hg₀ : g ≠ 0 := fun h ↦ p.form_ne_zero i (by rw [← hg, h, zero_smul])
  have key (y : Place k (FunctionField X)) : p.zeros i y = principal g y := by
    obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
    rw [SplitPair.zeros, ← hg, formDivisor_smul hg₀ hη, Finsupp.add_apply, add_assoc,
      add_eq_left]
    by_cases hx : FunctionField.ofOverlap w.cover (w.curve.coord k) ∈ (FunctionField.place x).ring
    · rw [hp.divisor_eq_zero hx, (hy x).1 ((coord_mem_ring_iff w.cover x).1.1 hx)]
      rfl
    · have hx' := (coord_mem_ring_iff w.cover x).2.1
        (((FunctionField.place x).ring.mem_or_inv_mem _).resolve_left hx)
      rw [map_neg, hp.divisor_eq hx, (hy x).2 hx', neg_neg, neg_add_cancel]
  have h₀ := degree_principal (k := k) g
  rw [degree, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ (p.nonneg i y).trans_eq (key y)] at h₀
  rw [key]
  by_contra h
  exact h (h₀ y (Finsupp.mem_support_iff.2 h))

/-- **Linear forms on the first cohomology of the lines of the simple roots** of the torus bundle
`ρ(ω)` are a split pair without zeros. -/
theorem exists_isPair_of_isRhoTorsor [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    {P : HopfAlgebra.Pinning k H Λ} {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
    (hb : P.HasBasedRootDatum D.P b) {w : TorusFrame F} {l : ι → Module.Dual k w.curve.A}
    (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j)) (hl₀ : ∀ j ∈ b.support, l j ≠ 0) :
    ∃ p : RootPair X D b, w.IsPair l p ∧ ∀ i y, p.zeros i y = 0 := by
  have := w.cover.isDedekindDomain₀ k
  have := w.cover.isDedekindDomain₁ k
  obtain ⟨p, h₀, h₁, h⟩ := (isFunctionField_ofOverlap w.cover).exists_splitPair
    (α := fun i : b.support ↦ -D.P.root i) w.point (l := fun i ↦ -l i)
    (fun i ↦ neg_ne_zero.2 (hl₀ i i.2))
    (fun i a ↦ neg_eq_zero.2 (hl i (Submodule.mem_sup_left ⟨a, rfl⟩)))
    (fun i a ↦ neg_eq_zero.2 (hl i (Submodule.mem_sup_right ⟨a, by rw [neg_neg]; rfl⟩)))
  have hp : w.IsPair l p := ⟨fun hy ↦ h₀ _ hy, fun hy m ↦ h₁ _ m hy, h⟩
  refine ⟨p, hp, fun i ↦ hp.zeros_eq_zero i ?_⟩
  have hi : D.P.root i ∈ P.simpleRoots := hb.image_support ▸ Set.mem_image_of_mem _ i.2
  exact (hF (D.P.root i)).some ≪≫ eqToIso (congrArg (integralPower θ)
    (finsum_positiveCoroots_eq_two P hG hi)) ≪≫ (nonempty_integralPower_two_iso θ).some ≪≫ hθω.some

end LanglandsStatement.TorusFrame
