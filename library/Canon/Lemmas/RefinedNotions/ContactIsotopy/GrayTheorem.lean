/-
Contact structures on a closed three-manifold are isotopic exactly when an isotopy of the manifold
carries one to the other.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.Manifold3.ContactPullback
import Canon.Lemmas.Manifold3.GrayStability

/-!
# Isotopic contact structures

`Manifold3.IsContactIsotopic` joins two contact structures by a path of contact structures.  By
Gray's theorem this is the same as an isotopy of the closed manifold that starts at the identity
and ends at a diffeomorphism carrying one structure, with its coorientation, to the other.

## Main results

* `RefinedNotions.isContactIsotopic_iff_exists_isotopy`.
-/

open Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

/-- Two linear forms that are positive on the same vectors are positive multiples of each other. -/
theorem eq_smul_of_pos_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E →L[ℝ] ℝ}
    (h : ∀ v, 0 < a v ↔ 0 < b v) {u : E} (hu : a u ≠ 0) :
    0 < b u / a u ∧ ∀ v, b v = b u / a u * a v := by
  have hneg v : a v < 0 ↔ b v < 0 := by simpa using h (-v)
  have hker v (hv : a v = 0) : b v = 0 := by
    rcases lt_trichotomy (b v) 0 with hb | hb | hb
    · exact absurd ((hneg v).2 hb) (by simp [hv])
    · exact hb
    · exact absurd ((h v).2 hb) (by simp [hv])
  refine ⟨?_, fun v => ?_⟩
  · rcases hu.lt_or_gt with h' | h'
    · exact div_pos_of_neg_of_neg ((hneg u).1 h') h'
    · exact div_pos ((h u).1 h') h'
  · have hw := hker (v - (a v / a u) • u) (by simp [hu])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hw
    rw [hw]
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Two smooth one-forms without zeros that are positive on the same vectors differ by a smooth
positive function. -/
theorem exists_smul_eq_of_pos_iff (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (h0 : ∀ x, ∃ v, α x (fun _ => v) ≠ 0)
    (h : ∀ x v, 0 < α x (fun _ => v) ↔ 0 < β x (fun _ => v)) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧ β = fun x => f x • α x := by
  choose u hu using h0
  have key (x : M) : 0 < β x (fun _ => u x) / α x (fun _ => u x) ∧
      ∀ v, β x (fun _ => v) = β x (fun _ => u x) / α x (fun _ => u x) * α x (fun _ => v) :=
    eq_smul_of_pos_iff (a := GrayTrick.toLinear (E := EuclideanSpace ℝ (Fin 3)) (α x))
      (b := GrayTrick.toLinear (E := EuclideanSpace ℝ (Fin 3)) (β x)) (h x) (hu x)
  refine ⟨fun x => β x (fun _ => u x) / α x (fun _ => u x), fun x₀ => ?_, fun x => (key x).1,
    funext fun x => ContinuousAlternatingMap.ext fun v => ?_⟩
  · let e := extChartAt (𝓡 3) x₀
    have hT : e.target ∈ 𝓝 (e x₀) := extChartAt_target_mem_nhds x₀
    let w : EuclideanSpace ℝ (Fin 3) := u x₀
    have hs {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
        (hη : Manifold.IsSmoothForm (𝓡 3) η) :
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
          (fun x => Manifold.formInChartB (𝓡 3) x₀ η (e x) (fun _ => w)) x₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun z => Manifold.formInChartB (𝓡 3) x₀ η z fun _ => w) (e x₀) :=
        Manifold.contDiffAt_form_apply ((hη x₀).contDiffAt hT) fun _ => contDiffAt_const
      exact h1.contMDiffAt.comp x₀ contMDiffAt_extChartAt
    have hne : Manifold.formInChartB (𝓡 3) x₀ α (e x₀) (fun _ => w) ≠ 0 := fun h =>
      hu x₀ ((Manifold.formInChart_self x₀ α _).symm.trans h)
    refine ((hs hβ).div₀ (hs hα) hne).congr_of_eventuallyEq ?_
    filter_upwards [(hs hα).continuousAt.eventually_ne hne,
      extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx hxs
    have hv (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
        Manifold.formInChartB (𝓡 3) x₀ η (e x) (fun _ => w) =
          η x (fun _ => tangentCoordChange (𝓡 3) x₀ x x w) :=
      congrArg (fun y : M => η y fun _ => tangentCoordChange (𝓡 3) x₀ y y w) (e.left_inv hxs)
    rw [hv] at hx
    exact (eq_div_of_mul_eq hx ((key x).2 _).symm).trans (congrArg₂ (· / ·) (hv β) (hv α)).symm
  · rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0)]
    exact (key x).2 (v 0)

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Isotopic contact structures.**  Two positive contact structures on a closed oriented
three-manifold are joined by a path of contact structures exactly when an isotopy of the manifold,
which starts at the identity, ends at a diffeomorphism that carries the first structure to the
second one: its derivative takes the vectors on which `α` is positive, and only these, to vectors
on which `α'` is positive, so it matches the planes and their coorientations. -/
theorem isContactIsotopic_iff_exists_isotopy
    {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold3.IsContactForm o α) (hα' : Manifold3.IsContactForm o α') :
    Manifold3.IsContactIsotopic o α α' ↔ ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ∀ x (v : TangentSpace (𝓡 3) x),
        0 < α x (fun _ => v) ↔ 0 < α' (ψ 1 x) (fun _ => mfderiv (𝓡 3) (𝓡 3) (ψ 1) x v) := by
  refine ⟨fun h => ?_, fun ⟨ψ, hψ, h⟩ => ?_⟩
  · obtain ⟨ψ, hψ, f, -, hf, hp⟩ := Manifold3.exists_isotopy_pullback_eq_smul h
    refine ⟨ψ, hψ, fun x v => ?_⟩
    have hx : α' (ψ 1 x) (fun _ => mfderiv (𝓡 3) (𝓡 3) (ψ 1) x v) = f x * α x (fun _ => v) :=
      congrArg (fun η => η (fun _ => v)) (congrFun hp x)
    rw [hx, mul_pos_iff_of_pos_left (hf x)]
  · have h0 x : ∃ v, α x (fun _ => v) ≠ 0 :=
      (Manifold3.nondegenerate_of_isContactForm hα x).1.imp fun v hv hv' =>
        hv ((congrArg (α x) (funext fun i => by fin_cases i; rfl)).trans hv')
    obtain ⟨f, hf, hf0, hfα⟩ := exists_smul_eq_of_pos_iff hα.1 (hα'.1.pullback (ψ 1).contMDiff) h0 h
    exact FloerTheory.ContactIsotopy.isContactIsotopic_trans
      (hfα ▸ ContactOpenBook.isContactIsotopic_smul hα hf hf0)
      (FloerTheory.ContactIsotopy.isContactIsotopic_symm
        (Manifold3.isContactIsotopic_pullback hψ hα'))

end RefinedNotions
