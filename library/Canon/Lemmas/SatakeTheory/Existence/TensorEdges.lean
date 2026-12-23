import Canon.Lemmas.LanglandsTheory.Family.SectionPushes
import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.SectionTensor
import Canon.Lemmas.SatakeTheory.Existence.TensorValues

/-!
# Tensor products of edges with universal values

In a family on correspondences the tensor product of an edge all of whose values are coCartesian
with an edge that has universal values has universal values, if the pushes to the outputs satisfy
the projection formula.

## Main results

* `SatakeTheory.isUniversalValue_tensor`
* `SatakeTheory.isUniversalEdge_tensor`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} [Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (hq : IsCoCartesianFamily p) {x y : SubOperation π σ} {f : x ⟶ y}

include hq in
/-- The arrow of sections of a section with coCartesian values is universal. -/
theorem isUniversalArrow_valueHom_of_forall {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s) (h : PartTransport ω β f)
    (hc : ∀ e, IsCoCartesianEdge p (s.app (op ⦋1⦌) e)) :
    IsUniversalArrow (PartSections.index ω β p x) (h.valueHom hs) := by
  refine isUniversalArrow_edgeClass (sectionsCategory hq (partSpace.base ω β x))
    (e := h.valueEdge hs) ?_
  have := quasicategory_tensor_NFin B
  refine (hq.1.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_
  have hu := congrArg (fun r => r.app (op ⦋1⦌)
      ((partSpace ω x).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))
    (uncurry_partsValue (partEdge f) h.path h.path_toOperation _ h.path_base hs)
  rw [uncurry_eq_familiesMap] at hu
  exact Eq.mpr (congrArg (IsCoCartesianEdge p) hu) (hc _)

variable (τ : PointwiseTensor p) {z : partPoints ω σ ⟶ Limits.pullback p p}
  (h₁ : IsCorrespondenceSection ω β p σ (z ≫ pullback.fst p p))
  (h₂ : IsCorrespondenceSection ω β p σ (z ≫ pullback.snd p p))
  (ht : IsCorrespondenceSection ω β p σ (z ≫ τ.map)) (hW : leftFibrations (lift ω β))

include hq h₁ h₂ hW in
/-- **Tensor products have universal values** where one factor has coCartesian values and the other
one a universal value. -/
theorem isUniversalValue_tensor (hy : (SubOperation.toFinPtd σ).obj y = FinPtd.of 1)
    (hP : ∃ h : PartTransport ω β f, have := quasicategory_tensor_NFin B
      Hecke.KeepsProjection hq h.target h.target_base)
    (hc : ∀ e, IsCoCartesianEdge p ((z ≫ pullback.fst p p).app (op ⦋1⦌) e))
    (hu : IsUniversalValue h₂ f (𝟙 _)) : IsUniversalValue ht f (𝟙 _) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨h, hP⟩ := hP
  exact ⟨h, isUniversalOver_valueHom_tensor hq τ h₁ h₂ ht h hy hP
    (isUniversalArrow_valueHom_of_forall hq h₁ h hc) (hu.forall_transport h₂ hq.1 hW h)⟩

omit [Quasicategory B] in
/-- Universality of a value only depends on the section. -/
theorem isUniversalValue_congr {s s' : partPoints ω σ ⟶ E} (e : s = s')
    {hs : IsCorrespondenceSection ω β p σ s} {hs' : IsCorrespondenceSection ω β p σ s'}
    {m : FinPtd.{w}} {ψ : (SubOperation.toFinPtd σ).obj y ⟶ m} (hu : IsUniversalValue hs f ψ) :
    IsUniversalValue hs' f ψ := by
  subst e
  exact hu

include hW in
/-- **Tensor products of edges with coCartesian values and edges with universal values** have
universal values. -/
theorem isUniversalEdge_tensor
    (e : (Limits.pullback (correspondenceFamily.proj ω β p)
      (correspondenceFamily.proj ω β p)) _⦋1⦌)
    (hP : ∀ c : Fin (π.obj (((pullback.fst (correspondenceFamily.proj ω β p)
        (correspondenceFamily.proj ω β p)).app _ e).1.obj 1)).card,
      ∃ h : PartTransport ω β (pushHom c), have := quasicategory_tensor_NFin B
        Hecke.KeepsProjection hq h.target h.target_base)
    (h₁ : ∀ a, IsCoCartesianEdge p (((pullback.fst (correspondenceFamily.proj ω β p)
      (correspondenceFamily.proj ω β p)).app _ e).2.1.app (op ⦋1⦌) a))
    (h₂ : IsUniversalEdge ω β p ((pullback.snd (correspondenceFamily.proj ω β p)
      (correspondenceFamily.proj ω β p)).app _ e)) :
    IsUniversalEdge ω β p ((tensor ω β τ hq.1).app _ e) := by
  have key : ∀ (x y : CorrespondenceSimplex ω β p (op ⦋1⦌)) (e : x.1 = y.1),
      (∀ c : Fin (π.obj (x.1.obj 1)).card,
        ∃ h : PartTransport ω β (pushHom c), have := quasicategory_tensor_NFin B
          Hecke.KeepsProjection hq h.target h.target_base) →
      (∀ a, IsCoCartesianEdge p (x.2.1.app (op ⦋1⦌) a)) → IsUniversalEdge ω β p y →
        IsUniversalEdge ω β p ((postcomp ω β τ.map τ.map_comp
          (isCoCartesianEdge_map_pair τ hq.1)).app _ (pairSimplex ω β
            (IsPullback.of_hasPullback p p) rfl (fun _ h h' =>
              isCoCartesianEdge_comp_of_isPullback (IsPullback.of_hasPullback p p) h h')
            x y e)) := by
    rintro ⟨σ, s, hs⟩ ⟨σ', s', hs'⟩ e hP h₁ h₂ c
    obtain rfl : σ = σ' := e
    have e₁ := (IsPullback.of_hasPullback p p).lift_fst s (eqToHom rfl ≫ s')
      (hs.1.trans (secondSection ω β ⟨σ, s, hs⟩ ⟨σ, s', hs'⟩ rfl).1.symm)
    have e₂ := ((IsPullback.of_hasPullback p p).lift_snd s (eqToHom rfl ≫ s')
      (hs.1.trans (secondSection ω β ⟨σ, s, hs⟩ ⟨σ, s', hs'⟩ rfl).1.symm)).trans
        (Category.id_comp _)
    exact isUniversalValue_tensor hq τ ((congrArg (IsCorrespondenceSection ω β p σ) e₁).mpr hs)
      ((congrArg (IsCorrespondenceSection ω β p σ) e₂).mpr hs') _ hW (toFinPtd_endPart c) (hP c)
      (fun a => (congrArg (fun t => IsCoCartesianEdge p (t.app (op ⦋1⦌) a)) e₁).mpr (h₁ a))
      (isUniversalValue_congr e₂.symm (h₂ c))
  exact key _ _ (pairChain ω β e) hP h₁ h₂

end SatakeTheory

end
