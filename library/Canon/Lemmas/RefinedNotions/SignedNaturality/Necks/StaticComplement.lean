/-
Bijective normal forms on the triangle are joined to ones that are constant near the corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.StaticNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldFraming
import Canon.Lemmas.InstantonFloer.RankOneTransport

/-!
# Bijective normal forms and static potentials

If the normal form of a potential on the triangle is bijective, so is that of each nearby one.  So
the potential is joined, through bijective normal forms, to one that is constant near the corners.

## Main results

* `RefinedNotions.SignedNecks.bijOn_of_isFraming`: an operator with an empty framing is bijective.
* `RefinedNotions.SignedNecks.exists_static_segment`: the segment to a static potential.
-/

open Set MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleSections triangleTargets
  triangleForms)

noncomputable section

namespace RefinedNotions.SignedNecks

/-- A map with a framing without vectors and functions is bijective. -/
theorem bijOn_of_isFraming {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {f : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hm : f.m = 0) (hn : f.n = 0) (hD : MapsTo D U0 T0) :
    BijOn D U0 T0 := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := ⟨hm, hn⟩
  have h : ∀ t ∈ T0, ∃! x : U × (Fin 0 → ℝ), x.1 ∈ U0 ∧ Border.extend D ψ Q M x = (t, 0) :=
    fun t ht => hf.2.2.2.2 t ht 0
  have he : ∀ u p t, Border.extend D ψ Q M (u, p) = (t, 0) ↔ D u = t := fun u p t => by
    rw [Prod.ext_iff, and_iff_left (Subsingleton.elim _ _)]
    simp [Border.extend]
  refine ⟨hD, fun u hu v hv huv => ?_, fun t ht => ?_⟩
  · exact congrArg Prod.fst ((h _ (hD hv)).unique (y₁ := (u, 0)) (y₂ := (v, 0))
      ⟨hu, (he _ _ _).2 huv⟩ ⟨hv, (he _ _ _).2 rfl⟩)
  · obtain ⟨⟨u, p⟩, ⟨hu, hup⟩, -⟩ := h t ht
    exact ⟨u, hu, (he _ _ _).1 hup⟩

variable {n : ℕ} {a b c : Fin n → ℝ} {P : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}

/-- The map of the fields `i` and `P` is that of the potential `P`. -/
theorem triangleFieldMap_mulI (hP : IsTrianglePotential a b c P) :
    triangleFieldMap n (fun _ => FloerAnalysis.Gauge.mulI n) P = triangleModelMap n P := by
  refine ContinuousLinearMap.ext fun η => Lp.ext ?_
  filter_upwards [hP.isTriangleField.coeFn_triangleFieldMap η, coeFn_triangleModelMap hP η]
    with x h h'
  exact h.trans h'.symm

/-- **A bijective normal form is joined to a static one** through bijective ones. -/
theorem exists_static_segment (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hP : IsTrianglePotential a b c P)
    (h : BijOn (triangleModelOperator P) (triangleSections n) (triangleTargets n)) :
    ∃ R P₀, IsTrianglePotential a b c P₀ ∧ IsTriangleStaticPotential a b c R P₀ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, BijOn (triangleModelOperator fun x => (1 - τ) • P x + τ • P₀ x)
        (triangleSections n) (triangleTargets n) := by
  set f : StripBorder n := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hf : IsTriangleFraming f P := isFraming_of_bijOn (U0 := triangleSectionSubmodule n)
    (T0 := triangleTargetSubmodule n)
    (isLinearMap_triangleFieldOperator (fun _ => FloerAnalysis.Gauge.mulI n) P) h ⟨rfl, rfl⟩
  obtain ⟨η, hη, hnear⟩ := hP.isTriangleField.exists_isFraming_near (by
    rw [triangleFieldMap_mulI hP]
    exact isFredholm_triangleModelMap hP ha hb hc) hf
  obtain ⟨R, P₀, hP₀, hR, hle⟩ := hP.exists_static_near hη
  refine ⟨R, P₀, hP₀, hR, fun τ hτ => ?_⟩
  have hτP : IsTrianglePotential a b c fun x => (1 - τ) • P x + τ • P₀ x :=
    convex_isTrianglePotential a b c hP hP₀ (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  refine bijOn_of_isFraming (hnear _ _ hτP.isTriangleField fun x hx => ⟨?_, ?_⟩).2 rfl rfl
    fun u hu => triangleFieldOperator_mem_targets hτP.isTriangleField ⟨u, hu⟩
  · rw [sub_self, norm_zero]
    exact hη.le
  · rw [show (1 - τ) • P x + τ • P₀ x - P x = τ • (P₀ x - P x) by module, smul_comm, norm_smul,
      Real.norm_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans (hle x hx)

end RefinedNotions.SignedNecks

end
