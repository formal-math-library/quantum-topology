import Canon.Lemmas.MainEquivalence.Chart.TwistedGrading
import Canon.Lemmas.MainEquivalence.Covectors.AdjointForms

/-!
# Linear forms on Kodaira–Spencer classes

Lifts of a vector field on the parameters of a family to the two charts differ by a vertical
derivation over the overlap. The covectors of the family are linear forms on these.

## Main results

* `SatakeTheory.CoarseFunctor.IsKodairaSpencer.isLiftDifference`: the two signs of the difference.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.exists_dual`: the linear forms.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] {U : TwoChartTorsor H C R} {F : TwoChartTorsor H C k} {z : R →ₐ[k] k}
  {h : TwoChartTorsor.Hom z U F}

/-- The difference of two lifts has two signs. -/
theorem IsKodairaSpencer.isLiftDifference {D : Derivation k R R} {η : Module.End k F.P}
    (hD : IsKodairaSpencer h D η) {κ : F.P.vertical} (hκ : ∀ a, κ.1 a = -η a) :
    IsLiftDifference h (z.toLinearMap ∘ₗ (D : R →ₗ[k] R)) κ := by
  obtain ⟨d₀, d₁, e₀, e₁, h₀, h₁, he₀, he₁, hr₀, hr₁, hη, hr⟩ := hD
  have hz (A : Type u) [CommRing A] [Algebra k A] :
      (z.toLinearMap ∘ₗ (D : R →ₗ[k] R)).rTensor A =
        (Algebra.TensorProduct.map z (.id k A)).toLinearMap ∘ₗ (D : R →ₗ[k] R).rTensor A :=
    LinearMap.rTensor_comp ..
  have h₀' := h₀.postcomp (g' := h.hom₀) (e := h.hom₀) fun _ ↦ rfl
  have h₁' := h₁.postcomp (g' := h.hom₁) (e := h.hom₁) fun _ ↦ rfl
  have he' := he₀.postcomp (g' := h.homOverlap) (e := h.homOverlap) fun _ ↦ rfl
  rw [← hz] at h₀' h₁' he'
  refine ⟨fun a b ↦ by simp, _, _, _, h₀', h₁', he', fun a ↦ ?_, fun a ↦ ?_⟩
  · exact (congrArg h.map (hr₀ a)).trans (hom_map_ι₀ h _)
  · rw [hκ, ← hom_map_ι₁, hr]
    refine Eq.trans ?_ ((congrArg h.map (hr₁ a)).trans (hom_map_ι₁ h _))
    show h.map (e₀ _) + -h.map _ = _
    rw [← map_neg, ← map_add]
    congr 1
    abel

end SatakeTheory.CoarseFunctor

namespace ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm

open SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C k} (l : AdjointForm T)

/-- **The linear form on Kodaira–Spencer classes** of a covector. -/
theorem exists_dual : ∃ f : Module.Dual k (Module.End k T.P),
    extensions T.ι₀ ⊔ extensions T.ι₁ ≤ LinearMap.ker f ∧
      ∀ (κ : T.P.vertical) (η : Module.End k T.P), (∀ a, κ.1 a = -η a) → f η = l.toFun κ := by
  choose κ hκ using fun η : verticalDerivations T.P ↦
    AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) (-η).2
  have hext {κ κ' : T.P.vertical} (h : ∀ a, κ.1 a = κ'.1 a) : κ = κ' :=
    Subtype.ext (Derivation.ext h)
  let g : verticalDerivations T.P →ₗ[k] k :=
    { toFun η := l.toFun (κ η)
      map_add' η η' := by
        rw [← map_add]
        refine congrArg l.toFun (hext fun a ↦ ?_)
        rw [hκ]
        refine Eq.trans ?_ (congrArg₂ (· + ·) (hκ η a) (hκ η' a)).symm
        exact congrArg (· a) (neg_add (η : Module.End k T.P) η')
      map_smul' c η := by
        rw [RingHom.id_apply, smul_eq_mul, ← l.map_smul]
        refine congrArg l.toFun (hext fun a ↦ ?_)
        rw [hκ]
        refine (smul_neg c (η.1 a)).symm.trans (Eq.trans ?_ (congrArg _ (hκ η a)).symm)
        exact (algebraMap_smul (k ⊗[k] C.A) c (-η.1 a)).symm }
  obtain ⟨f, hf⟩ := g.exists_extend
  have hfκ (κ : T.P.vertical) (η : Module.End k T.P) (h : ∀ a, κ.1 a = -η a) :
      f η = l.toFun κ := by
    have h' : (κ.1 : T.P →ₗ[k ⊗[k] C.A] T.P).restrictScalars k = -η := LinearMap.ext h
    have hη : -η ∈ verticalDerivations T.P :=
      h' ▸ isTorsorDerivation_vertical (AffineTorsor.Hom.id T.P) κ
    refine (LinearMap.congr_fun hf ⟨η, neg_mem_iff.1 hη⟩).trans (congrArg l.toFun (hext fun a ↦ ?_))
    exact (hκ _ a).trans (h a).symm
  refine ⟨f, sup_le ?_ ?_, hfκ⟩
  · rintro η ⟨hη, δ, hδ, h⟩
    obtain ⟨κ₀, hκ₀⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) (neg_mem hδ)
    refine (LinearMap.congr_fun hf ⟨η, hη⟩).trans (l.eq_zero₀ (κ₀ := κ₀) fun a ↦ ?_)
    rw [hκ₀]
    exact (hκ _ _).trans ((congrArg Neg.neg (h a)).trans (map_neg _ _).symm)
  · rintro η ⟨hη, δ, hδ, h⟩
    obtain ⟨κ₁, hκ₁⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) (neg_mem hδ)
    refine (LinearMap.congr_fun hf ⟨η, hη⟩).trans (l.eq_zero₁ (κ₁ := κ₁) fun a ↦ ?_)
    rw [hκ₁]
    exact (hκ _ _).trans ((congrArg Neg.neg (h a)).trans (map_neg _ _).symm)

end ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm
