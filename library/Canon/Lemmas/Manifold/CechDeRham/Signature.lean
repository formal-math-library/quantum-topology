/-
The signature of a four-manifold is that of the wedge pairing of closed two-forms.
-/
import Canon.Lemmas.LinearAlgebra.SignatureDecomposition
import Canon.Lemmas.Manifold.CechDeRham.Evaluation
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SignatureEmpty
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.WedgeAlgebra.AlternatizeWedge
import Canon.Lemmas.SingularCohomology.RealFinite
import Canon.Manifold.ClosedSignature

/-!
# The signature by closed two-forms

Let `P` and `N` be finite-dimensional spaces of closed two-forms on a closed oriented
four-manifold on which the wedge pairing is positive and negative definite, such that every
closed two-form is a sum of members of `P` and `N` and an exact form.  The signature is the
difference of their dimensions: for one fine partition of unity every member is the form of a
cocycle up to an exact form, and the forms of cocycles carry the cup pairing to the wedge pairing.

## Main results

* `CechDeRham.finite_relativeCohomology_two`: the second real cohomology is finite-dimensional.
* `CechDeRham.sigPos_sigNeg_eq_finrank`, the two indices.
* `CechDeRham.signature_eq_finrank_sub_finrank`: the signature.
-/

open Set Metric Module CategoryTheory Simplicial Opposite AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

open Manifold

section Bilinear

variable {E F G K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K]
  [NormedSpace ℝ K] {w : F → G → K} {f : E → F} {g : E → G} {s : Set E}

/-- A continuous bilinear map of smooth maps is smooth. -/
private theorem contDiffOn_bilinear_aux (hw : ∃ B : F →L[ℝ] G →L[ℝ] K, ∀ a b, B a b = w a b)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => w (f x) (g x)) s := by
  obtain ⟨B, hB⟩ := hw
  exact ((B.contDiff.comp_contDiffOn hf).clm_apply hg).congr fun x _ => (hB _ _).symm

/-- The derivative of a continuous bilinear map of differentiable maps. -/
private theorem exists_hasFDerivWithinAt_bilinear_aux
    (hw : ∃ B : F →L[ℝ] G →L[ℝ] K, ∀ a b, B a b = w a b) {x : E} {f' : E →L[ℝ] F} {g' : E →L[ℝ] G}
    (hf : HasFDerivWithinAt f f' s x) (hg : HasFDerivWithinAt g g' s x) :
    ∃ L₁ L₂ : E →L[ℝ] K, HasFDerivWithinAt (fun y => w (f y) (g y)) (L₁ + L₂) s x ∧
      (∀ v, L₁ v = w (f x) (g' v)) ∧ ∀ v, L₂ v = w (f' v) (g x) := by
  obtain ⟨B, hB⟩ := hw
  exact ⟨_, _, (B.hasFDerivWithinAt_of_bilinear hf hg).congr (fun y _ => (hB _ _).symm)
    (hB _ _).symm, fun v => by simp [hB], fun v => by simp [hB]⟩

end Bilinear

open WedgeAlgebra in
/-- The Leibniz rule on a vector space. -/
private theorem extDerivWithin_wedge_aux {p q : ℕ}
    {a : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) [⋀^Fin p]→L[ℝ] ℝ}
    {b : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) [⋀^Fin q]→L[ℝ] ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 4))} {z : EuclideanSpace ℝ (Fin 4)}
    (hda : DifferentiableWithinAt ℝ a s z) (hdb : DifferentiableWithinAt ℝ b s z)
    (hu : UniqueDiffWithinAt ℝ s z) (w : Fin (p + q + 1) → EuclideanSpace ℝ (Fin 4)) :
    extDerivWithin (fun y => wedgeAt (a y) (b y)) s z w =
      wedgeAt (extDerivWithin a s z) (b z) (w ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℝ) ^ p • wedgeAt (a z) (extDerivWithin b s z) w := by
  have hex := exists_hasFDerivWithinAt_bilinear_aux
    (exists_continuousBilinear_wedgeAt (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := p) (q := q))
    hda.hasFDerivWithinAt hdb.hasFDerivWithinAt
  refine Exists.elim hex fun L₁ h => Exists.elim h fun L₂ h' => ?_
  rw [extDerivWithin, h'.1.fderivWithin hu, ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.add_apply, add_comm]
  exact congrArg₂ (· + ·) (alternatizeUncurryFin_wedgeAt_left h'.2.2 w)
    (alternatizeUncurryFin_wedgeAt_right h'.2.1 w)

/-- The integral is additive on smooth forms of top degree. -/
private theorem integral_add_aux {m : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    [CompactSpace M] [T2Space M] [IsManifold (𝓡 (m + 1)) 1 M] [Nonempty M]
    (o : Orientation (𝓡 (m + 1)) M)
    {α β : (x : M) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 (m + 1)) α) (hβ : IsSmoothForm (𝓡 (m + 1)) β) :
    integral (𝓡 (m + 1)) o (α + β) =
      integral (𝓡 (m + 1)) o α + integral (𝓡 (m + 1)) o β := by
  have key : ∀ c : SmoothSimplex (𝓡 (m + 1)) M (m + 1) →₀ ℤ,
      chainIntegral (𝓡 (m + 1)) (α + β) c =
        chainIntegral (𝓡 (m + 1)) α c + chainIntegral (𝓡 (m + 1)) β c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, add_zero]
    | add f g hf hg =>
      rw [map_add, map_add, map_add, hf, hg]
      exact add_add_add_comm _ _ _ _
    | single σ k =>
      have hσ := σ.integral_add hα hβ
      first
        | rw [chainIntegral_single, chainIntegral_single, chainIntegral_single, hσ, mul_add]
        | rw [chainIntegral_single, chainIntegral_single, chainIntegral_single, hσ, smul_add]
        | simp [chainIntegral, hσ, mul_add]
  obtain ⟨c, -, -, hint⟩ := exists_isFundamentalCycle_integral_eq o
  rw [hint _ (hα.add hβ), hint _ hα, hint _ hβ, key]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]

section Wedge

open WedgeAlgebra

omit [T2Space X] [CompactSpace X] in
/-- The wedge product in a chart. -/
private theorem formInChartB_wedge_aux {p q : ℕ}
    (α : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ) (x₀ : X)
    (z : EuclideanSpace ℝ (Fin 4)) :
    formInChartB (𝓡 4) x₀ (wedgeForms α β) z =
      wedgeAt (formInChartB (𝓡 4) x₀ α z) (formInChartB (𝓡 4) x₀ β z) := by
  first
    | exact ContinuousAlternatingMap.ext fun _ => rfl
    | exact (wedgeAt_compContinuousLinearMap (E := EuclideanSpace ℝ (Fin 4))
        (F := EuclideanSpace ℝ (Fin 4)) _ _ _).symm

omit [T2Space X] [CompactSpace X] in
/-- The wedge product of smooth forms is smooth. -/
private theorem isSmoothForm_wedge_aux {p q : ℕ}
    {α : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 4) α)
    (hβ : IsSmoothForm (𝓡 4) β) : IsSmoothForm (𝓡 4) (wedgeForms α β) := fun x₀ =>
  (contDiffOn_bilinear_aux (exists_continuousBilinear_wedgeAt (E := EuclideanSpace ℝ (Fin 4))
    (A := ℝ) (p := p) (q := q)) (hα x₀) (hβ x₀)).congr fun z _ =>
      formInChartB_wedge_aux α β x₀ z

omit [T2Space X] [CompactSpace X] in
/-- The wedge product of two-forms is additive on the left. -/
private theorem wedge_add_left_aux (a a' b : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeForms (a + a') b = wedgeForms a b + wedgeForms a' b := by
  obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt
    (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := 2) (q := 2)
  funext x
  have h := B.map_add₂ (a x) (a' x) (b x)
  exact (hB (a x + a' x) (b x)).symm.trans (h.trans (congrArg₂
    (fun (s t : EuclideanSpace ℝ (Fin 4) [⋀^Fin (2 + 2)]→L[ℝ] ℝ) => s + t)
    (hB (a x) (b x)) (hB (a' x) (b x))))

omit [T2Space X] [CompactSpace X] in
/-- The wedge product of two-forms is additive on the right. -/
private theorem wedge_add_right_aux (a b b' : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeForms a (b + b') = wedgeForms a b + wedgeForms a b' := by
  obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt
    (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := 2) (q := 2)
  funext x
  have h := (B (a x)).map_add (b x) (b' x)
  exact (hB (a x) (b x + b' x)).symm.trans (h.trans (congrArg₂
    (fun (s t : EuclideanSpace ℝ (Fin 4) [⋀^Fin (2 + 2)]→L[ℝ] ℝ) => s + t)
    (hB (a x) (b x)) (hB (a x) (b' x))))

omit [T2Space X] [CompactSpace X] in
/-- The Leibniz rule. -/
private theorem extDeriv_wedge_aux {p q : ℕ}
    {α : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 4) α)
    (hβ : IsSmoothForm (𝓡 4) β) (x : X) (v : Fin (p + q + 1) → TangentSpace (𝓡 4) x) :
    Manifold.extDeriv (𝓡 4) (wedgeForms α β) x v =
      wedgeForms (Manifold.extDeriv (𝓡 4) α) β x
          (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
        (-1 : ℝ) ^ p • wedgeForms α (Manifold.extDeriv (𝓡 4) β) x v := by
  have hu : ∀ y : EuclideanSpace ℝ (Fin 4), UniqueDiffWithinAt ℝ (Set.range (𝓡 4)) y := by
    intro y
    first
      | exact (𝓡 4).uniqueDiffOn y ⟨y, rfl⟩
      | (rw [ModelWithCorners.range_eq_univ]; exact uniqueDiffWithinAt_univ)
  set z := extChartAt (𝓡 4) x x
  set a := formInChartB (𝓡 4) x α
  set b := formInChartB (𝓡 4) x β
  have hfun : formInChartB (𝓡 4) x (wedgeForms α β) = fun y => wedgeAt (a y) (b y) :=
    funext fun y => formInChartB_wedge_aux α β x y
  have hda : DifferentiableWithinAt ℝ a (Set.range (𝓡 4)) z := hα.differentiableWithinAt x
  have hdb : DifferentiableWithinAt ℝ b (Set.range (𝓡 4)) z := hβ.differentiableWithinAt x
  have ea : a z = α x := formInChart_extChartAt_self α x
  have eb : b z = β x := formInChart_extChartAt_self β x
  have key : ∀ w : Fin (p + q + 1) → EuclideanSpace ℝ (Fin 4),
      extDerivWithin (fun y => wedgeAt (a y) (b y)) (Set.range (𝓡 4)) z w =
        wedgeAt (extDerivWithin a (Set.range (𝓡 4)) z) (b z)
            (w ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) +
          (-1 : ℝ) ^ p • wedgeAt (a z) (extDerivWithin b (Set.range (𝓡 4)) z) w :=
    fun w => extDerivWithin_wedge_aux hda hdb (hu z) w
  rw [← hfun, ea, eb] at key
  exact key v

omit [T2Space X] [CompactSpace X] in
/-- The Leibniz rule when the right factor is closed. -/
private theorem extDeriv_wedge_closed_aux {p q : ℕ}
    {α : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 4) α)
    (hβ : IsSmoothForm (𝓡 4) β) (hd : Manifold.extDeriv (𝓡 4) β = 0) (x : X)
    (v : Fin (p + q + 1) → TangentSpace (𝓡 4) x) :
    Manifold.extDeriv (𝓡 4) (wedgeForms α β) x v =
      wedgeForms (Manifold.extDeriv (𝓡 4) α) β x
        (v ∘ ⇑(finCongr (Nat.add_right_comm p 1 q))) := by
  have h0 : wedgeForms α (Manifold.extDeriv (𝓡 4) β) x = 0 := by
    obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt
      (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := p) (q := q + 1)
    rw [hd]
    exact (hB (α x) 0).symm.trans (B (α x)).map_zero
  have e : wedgeForms α (Manifold.extDeriv (𝓡 4) β) x v = 0 := DFunLike.congr_fun h0 v
  refine (extDeriv_wedge_aux hα hβ x v).trans ?_
  rw [e, smul_zero, add_zero]

set_option maxHeartbeats 1000000 in
omit [T2Space X] [CompactSpace X] in
/-- The wedge product of an exact two-form with a closed one is exact. -/
private theorem exists_extDeriv_eq_wedge_left_aux
    {γ : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 4) γ)
    (hβ : IsSmoothForm (𝓡 4) β) (hd : Manifold.extDeriv (𝓡 4) β = 0) :
    ∃ η : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm (𝓡 4) η ∧
      Manifold.extDeriv (𝓡 4) η = wedgeForms (Manifold.extDeriv (𝓡 4) γ) β := by
  refine ⟨wedgeForms γ β, isSmoothForm_wedge_aux hγ hβ,
    funext fun x => ContinuousAlternatingMap.ext fun v => ?_⟩
  have hv : v ∘ ⇑(finCongr (Nat.add_right_comm 1 1 2)) = v := funext fun _ => rfl
  exact (extDeriv_wedge_closed_aux hγ hβ hd x v).trans
    (congrArg (fun u => wedgeForms (Manifold.extDeriv (𝓡 4) γ) β x u) hv)

omit [T2Space X] [CompactSpace X] in
/-- The wedge product of a closed two-form with an exact one is exact. -/
private theorem exists_extDeriv_eq_wedge_right_aux
    {α : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 4) α)
    (hd : Manifold.extDeriv (𝓡 4) α = 0) (hγ : IsSmoothForm (𝓡 4) γ) :
    ∃ η : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm (𝓡 4) η ∧
      Manifold.extDeriv (𝓡 4) η = wedgeForms α (Manifold.extDeriv (𝓡 4) γ) := by
  refine ⟨wedgeForms α γ, isSmoothForm_wedge_aux hα hγ,
    funext fun x => ContinuousAlternatingMap.ext fun v => ?_⟩
  have h := extDeriv_wedge_aux hα hγ x v
  have h0 : wedgeForms (Manifold.extDeriv (𝓡 4) α) γ x = 0 := by
    obtain ⟨B, hB⟩ := exists_continuousBilinear_wedgeAt
      (E := EuclideanSpace ℝ (Fin 4)) (A := ℝ) (p := 2 + 1) (q := 1)
    rw [hd]
    exact (hB 0 (γ x)).symm.trans (B.map_zero₂ (γ x))
  have hz : ∀ u, wedgeForms (Manifold.extDeriv (𝓡 4) α) γ x u = 0 := fun u => by
    have e := DFunLike.congr_fun h0 u
    exact e
  rw [hz, zero_add, neg_one_sq, one_smul] at h
  exact h

variable [IsManifold (𝓡 4) 1 X] [Nonempty X] (o : Orientation (𝓡 4) X)

/-- The wedge of an exact form with a closed form has integral zero. -/
private theorem integral_wedgeForms_extDeriv_left
    {γ : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 4) γ)
    (hβ : IsSmoothForm (𝓡 4) β) (hd : Manifold.extDeriv (𝓡 4) β = 0) :
    integral (𝓡 4) o (wedgeForms (Manifold.extDeriv (𝓡 4) γ) β) = 0 := by
  obtain ⟨η, hη, h⟩ := exists_extDeriv_eq_wedge_left_aux hγ hβ hd
  have h0 := integral_extDeriv_eq_zero o finrank_euclideanSpace_fin.symm hη
  rw [h] at h0
  exact h0

/-- The wedge of a closed form with an exact form has integral zero. -/
private theorem integral_wedgeForms_extDeriv_right
    {α : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 4) α)
    (hd : Manifold.extDeriv (𝓡 4) α = 0) (hγ : IsSmoothForm (𝓡 4) γ) :
    integral (𝓡 4) o (wedgeForms α (Manifold.extDeriv (𝓡 4) γ)) = 0 := by
  obtain ⟨η, hη, h⟩ := exists_extDeriv_eq_wedge_right_aux hα hd hγ
  have h0 := integral_extDeriv_eq_zero o finrank_euclideanSpace_fin.symm hη
  rw [h] at h0
  exact h0

/-- The integral of the square of a closed two-form depends only on the form up to exact forms. -/
private theorem integral_wedgeForms_self_congr
    {α F : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hF : IsSmoothForm (𝓡 4) F)
    (hd : Manifold.extDeriv (𝓡 4) F = 0) (hγ : IsSmoothForm (𝓡 4) γ)
    (hα : α = F + Manifold.extDeriv (𝓡 4) γ) :
    integral (𝓡 4) o (wedgeForms α α) = integral (𝓡 4) o (wedgeForms F F) := by
  have hadd : ∀ {α β : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ},
      IsSmoothForm (𝓡 4) α → IsSmoothForm (𝓡 4) β →
        integral (𝓡 4) o (α + β) = integral (𝓡 4) o α + integral (𝓡 4) o β :=
    fun hα hβ => integral_add_aux (m := 3) o hα hβ
  have hdd : Manifold.extDeriv (𝓡 4) (Manifold.extDeriv (𝓡 4) γ) = 0 := by
    first
      | exact Manifold.extDeriv_extDeriv_eq_zero hγ
      | exact hγ.extDeriv_extDeriv
      | exact funext fun x => Manifold.extDeriv_extDeriv hγ x
      | exact Manifold.extDeriv_extDeriv hγ
  have hs : IsSmoothForm (𝓡 4) α := by
    rw [hα]
    exact hF.add hγ.extDeriv
  have hc : Manifold.extDeriv (𝓡 4) α = 0 := by
    rw [hα, Manifold.extDeriv_add hF hγ.extDeriv, hd, hdd, add_zero]
  have key : ∀ β : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm (𝓡 4) β →
      Manifold.extDeriv (𝓡 4) β = 0 →
        integral (𝓡 4) o (wedgeForms α β) = integral (𝓡 4) o (wedgeForms F β) := by
    intro β hβ hβd
    have h1 := wedge_add_left_aux F (Manifold.extDeriv (𝓡 4) γ) β
    have h2 := hadd (isSmoothForm_wedge_aux hF hβ) (isSmoothForm_wedge_aux hγ.extDeriv hβ)
    have h3 := integral_wedgeForms_extDeriv_left o hγ hβ hβd
    rw [hα]
    exact (congrArg (fun η => integral (𝓡 4) o η) h1).trans (h2.trans (add_eq_left.2 h3))
  have h1 := wedge_add_right_aux F F (Manifold.extDeriv (𝓡 4) γ)
  have h2 := hadd (isSmoothForm_wedge_aux hF hF) (isSmoothForm_wedge_aux hF hγ.extDeriv)
  have h3 := integral_wedgeForms_extDeriv_right o hF hd hγ
  refine (key α hs hc).trans ?_
  rw [hα]
  exact (congrArg (fun η => integral (𝓡 4) o η) h1).trans (h2.trans (add_eq_left.2 h3))

end Wedge

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] in
/-- On a manifold without boundary every cochain is relative to the boundary. -/
theorem mem_relativeCochains_boundary {k : ℕ} (φ : singularCochain X ℝ k) :
    φ ∈ relativeCochains ℝ X ℝ ((𝓡 4).boundary X) k := by
  rw [show (𝓡 4).boundary X = ∅ from ModelWithCorners.Boundaryless.boundary_eq_empty]
  exact LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ k φ)

omit [IsManifold (𝓡 4) ∞ X] in
/-- The second real cohomology of a closed four-manifold is finite-dimensional. -/
theorem finite_relativeCohomology_two :
    Module.Finite ℝ (relativeCohomology ℝ X ℝ ((𝓡 4).boundary X) 2) := by
  rw [show (𝓡 4).boundary X = ∅ from ModelWithCorners.Boundaryless.boundary_eq_empty]
  exact finiteDimensional_relativeCohomology_empty_of_compactSpace (𝓡 4) X 1

omit [T2Space X] in
/-- **Finitely many closed two-forms are forms of cocycles for all fine partitions, linearly.** -/
theorem Retract.exists_lift (R : Retract 4 X)
    (P : Submodule ℝ ((x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)) [FiniteDimensional ℝ P]
    (hP : ∀ α ∈ P, IsSmoothForm (𝓡 4) α ∧ Manifold.extDeriv (𝓡 4) α = 0) :
    ∃ (Φ : P →ₗ[ℝ] relativeCocycles ℝ X ℝ ((𝓡 4).boundary X) 2) (ε : ℝ), 0 < ε ∧
      ∀ (A : Type) [Fintype A] (ρ : A → X → ℝ) (p : A → X), IsPartition (𝓡 4) ρ →
        (∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < ε) →
          ∀ α : P, ∃ γ, IsSmoothForm (𝓡 4) γ ∧
            α.1 = R.form ρ p (Φ α).1 + Manifold.extDeriv (𝓡 4) γ := by
  have : Module.Free ℝ P := Module.Free.of_divisionRing ℝ P
  set b := Module.finBasis ℝ P
  choose φ ε hφ hε hex using fun i => R.exists_cocycle (hP _ (b i).2).1 (hP _ (b i).2).2
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (∀ i, δ ≤ ε i) ∧ 0 < δ :=
    ((Filter.eventually_all.2 fun i => Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iic_mem_nhds (hε i))).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  refine ⟨b.constr ℝ fun i => ⟨φ i, mem_relativeCochains_boundary _, LinearMap.mem_ker.2 (hφ i)⟩,
    δ, hδ0, fun A _ ρ p hρ hp α => ?_⟩
  choose γ hγ hα using fun i => hex i A ρ p hρ fun a x ha => (hp a x ha).trans_le (hδ i)
  refine ⟨∑ i, b.repr α i • γ i, isSmoothForm_sum _ fun i _ => (hγ i).const_smul _, ?_⟩
  rw [extDeriv_sum _ fun i _ => (hγ i).const_smul _, Basis.constr_apply_fintype]
  simp only [Manifold.extDeriv_smul, Basis.equivFun_apply]
  let L : singularCochain X ℝ 2 →ₗ[ℝ] ((x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
    { toFun := R.form ρ p
      map_add' := R.form_add ρ p
      map_smul' := R.form_smul ρ p }
  show _ = L _ + _
  rw [Submodule.coe_sum, map_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← b.sum_repr α, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, ← smul_add, hα i]
  rfl

section Pairing

variable [IsManifold (𝓡 4) 1 X] [Nonempty X] (R : Retract 4 X) (o : Orientation (𝓡 4) X)
  {A : Type} [Fintype A] {ρ : A → X → ℝ} {p : A → X} {δ : ℝ} (hρ : IsPartition (𝓡 4) ρ)
  (hp : ∀ a x, x ∈ tsupport (ρ a) → dist (R.emb x) (R.emb (p a)) < δ) (hδ : 2 * δ ≤ R.radius)
  {z : singularChain X 4} (hz : IsFundamentalCycle o z)
  {Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ ((𝓡 4).boundary X) 2)}
  (hQ : ∀ φ : relativeCocycles ℝ X ℝ ((𝓡 4).boundary X) 2, Q (Submodule.Quotient.mk φ) =
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z)
include hρ hp hδ hz hQ

/-- The intersection form on a class whose form differs from `α` by an exact form. -/
theorem Retract.apply_mk_eq_integral (φ : relativeCocycles ℝ X ℝ ((𝓡 4).boundary X) 2)
    {α : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 4) γ)
    (hα : α = R.form ρ p φ.1 + Manifold.extDeriv (𝓡 4) γ) :
    Q (Submodule.Quotient.mk φ) = integral (𝓡 4) o (wedgeForms α α) := by
  have hd := R.extDeriv_form_eq_zero hρ hp hδ (LinearMap.mem_ker.1 φ.2.2)
  rw [hQ φ, integral_wedgeForms_self_congr o (R.isSmoothForm_form hρ _) hd hγ hα]
  exact (R.integral_wedgeForms_form o hρ hp hδ (LinearMap.mem_ker.1 φ.2.2)
    (LinearMap.mem_ker.1 φ.2.2) hz).symm

/-- A class with exact form is orthogonal to every class. -/
theorem Retract.polar_mk_eq_zero (φ ψ : relativeCocycles ℝ X ℝ ((𝓡 4).boundary X) 2)
    {γ : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 4) γ)
    (hφ : R.form ρ p φ.1 = Manifold.extDeriv (𝓡 4) γ) :
    QuadraticMap.polar Q (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) = 0 := by
  have hψs := R.isSmoothForm_form hρ ψ.1 (p := p)
  have hψd := R.extDeriv_form_eq_zero hρ hp hδ (LinearMap.mem_ker.1 ψ.2.2)
  have h1 := R.apply_mk_eq_integral o hρ hp hδ hz hQ (φ + ψ) (α := R.form ρ p ψ.1) hγ.neg (by
    rw [Submodule.coe_add, form_add, hφ, ← neg_one_smul ℝ γ, Manifold.extDeriv_smul, neg_one_smul]
    abel)
  have h2 := R.apply_mk_eq_integral o hρ hp hδ hz hQ φ (α := 0) hγ.neg (by
    rw [hφ, ← neg_one_smul ℝ γ, Manifold.extDeriv_smul, neg_one_smul]
    abel)
  have h3 := R.apply_mk_eq_integral o hρ hp hδ hz hQ ψ (α := R.form ρ p ψ.1)
    (γ := 0) isSmoothForm_zero (by rw [extDeriv_zero, add_zero])
  have h0 := integral_wedgeForms_extDeriv_left o (γ := 0)
    (β := (0 : (x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ)) isSmoothForm_zero
    isSmoothForm_zero extDeriv_zero
  simp only [extDeriv_zero] at h0
  rw [QuadraticMap.polar, ← Submodule.Quotient.mk_add, h1, h2.trans h0, h3, sub_zero, sub_self]

end Pairing

/-- **The two indices of the cup pairing are the dimensions of a positive and a negative space of
closed two-forms which span modulo exact forms.** -/
theorem sigPos_sigNeg_eq_finrank [IsManifold (𝓡 4) 1 X] [Nonempty X] (o : Orientation (𝓡 4) X)
    {z : singularChain X 4} (hz : IsFundamentalCycle o z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ ((𝓡 4).boundary X) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ ((𝓡 4).boundary X) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z)
    (P N : Submodule ℝ ((x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ))
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]
    (hP : ∀ α ∈ P, IsSmoothForm (𝓡 4) α ∧ Manifold.extDeriv (𝓡 4) α = 0)
    (hN : ∀ α ∈ N, IsSmoothForm (𝓡 4) α ∧ Manifold.extDeriv (𝓡 4) α = 0)
    (hpos : ∀ α ∈ P, α ≠ 0 → 0 < integral (𝓡 4) o (wedgeForms α α))
    (hneg : ∀ α ∈ N, α ≠ 0 → integral (𝓡 4) o (wedgeForms α α) < 0)
    (hspan : ∀ α, IsSmoothForm (𝓡 4) α → Manifold.extDeriv (𝓡 4) α = 0 →
      ∃ a ∈ P, ∃ b ∈ N, ∃ γ, IsSmoothForm (𝓡 4) γ ∧ α = a + b + Manifold.extDeriv (𝓡 4) γ) :
    sigPos Q = finrank ℝ P ∧ sigNeg Q = finrank ℝ N := by
  have := finite_relativeCohomology_two (X := X)
  obtain ⟨R⟩ := Retract.nonempty (n := 4) (M := X)
  obtain ⟨ΦP, εP, hεP, hΦP⟩ := R.exists_lift P hP
  obtain ⟨ΦN, εN, hεN, hΦN⟩ := R.exists_lift N hN
  set δ := min (R.radius / 2) (min εP εN)
  have hδ : 0 < δ := lt_min (half_pos R.radius_pos) (lt_min hεP hεN)
  obtain ⟨A, hA, p, ρ, hρ, hp⟩ := R.exists_isPartition hδ
  have hδR : 2 * δ ≤ R.radius := by linarith [min_le_left (R.radius / 2) (min εP εN)]
  choose γP hγP hαP using hΦP A ρ p hρ fun a x ha => (hp a x ha).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  choose γN hγN hαN using hΦN A ρ p hρ fun a x ha => (hp a x ha).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hWP := fun α : P => R.apply_mk_eq_integral o hρ hp hδR hz hQ (ΦP α) (hγP α) (hαP α)
  have hWN := fun α : N => R.apply_mk_eq_integral o hρ hp hδR hz hQ (ΦN α) (hγN α) (hαN α)
  -- the images in cohomology
  set fP := (Submodule.mkQ _).comp ΦP with hfP
  set fN := (Submodule.mkQ _).comp ΦN with hfN
  have hinjP : Function.Injective fP := (injective_iff_map_eq_zero _).2 fun α hα => by
    by_contra h0
    have h := hpos α.1 α.2 fun h => h0 (Subtype.ext h)
    rw [← hWP α, show Submodule.Quotient.mk (ΦP α) = fP α from rfl, hα, QuadraticMap.map_zero] at h
    exact lt_irrefl _ h
  have hinjN : Function.Injective fN := (injective_iff_map_eq_zero _).2 fun α hα => by
    by_contra h0
    have h := hneg α.1 α.2 fun h => h0 (Subtype.ext h)
    rw [← hWN α, show Submodule.Quotient.mk (ΦN α) = fN α from rfl, hα, QuadraticMap.map_zero] at h
    exact lt_irrefl _ h
  have hP' : ∀ c ∈ LinearMap.range fP, c ≠ 0 → 0 < Q c := by
    rintro _ ⟨α, rfl⟩ h0
    exact (hpos α.1 α.2 fun h => h0 (by rw [show α = 0 from Subtype.ext h, map_zero])).trans_eq
      (hWP α).symm
  have hN' : ∀ c ∈ LinearMap.range fN, c ≠ 0 → Q c < 0 := by
    rintro _ ⟨α, rfl⟩ h0
    exact (hWN α).trans_lt (hneg α.1 α.2 fun h => h0 (by
      rw [show α = 0 from Subtype.ext h, map_zero]))
  have hdec : ∀ c, ∃ a ∈ LinearMap.range fP, ∃ b ∈ LinearMap.range fN,
      ∀ y, QuadraticMap.polar Q (c - a - b) y = 0 := by
    intro c
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨a, ha, b, hb, γ, hγ, hφ⟩ := hspan (R.form ρ p φ.1) (R.isSmoothForm_form hρ _)
      (R.extDeriv_form_eq_zero hρ hp hδR (LinearMap.mem_ker.1 φ.2.2))
    refine ⟨_, ⟨⟨a, ha⟩, rfl⟩, _, ⟨⟨b, hb⟩, rfl⟩, fun y => ?_⟩
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine R.polar_mk_eq_zero o hρ hp hδR hz hQ (φ - ΦP ⟨a, ha⟩ - ΦN ⟨b, hb⟩) ψ
      ((hγ.add (hγP ⟨a, ha⟩)).add (hγN ⟨b, hb⟩)) ?_
    let L : singularCochain X ℝ 2 →ₗ[ℝ] ((x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
      { toFun := R.form ρ p
        map_add' := R.form_add ρ p
        map_smul' := R.form_smul ρ p }
    have e0 : L φ.1 = a + b + Manifold.extDeriv (𝓡 4) γ := hφ
    have e1 : a = L (ΦP ⟨a, ha⟩).1 + Manifold.extDeriv (𝓡 4) (γP ⟨a, ha⟩) := hαP ⟨a, ha⟩
    have e2 : b = L (ΦN ⟨b, hb⟩).1 + Manifold.extDeriv (𝓡 4) (γN ⟨b, hb⟩) := hαN ⟨b, hb⟩
    show L _ = _
    rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, map_sub,
      Manifold.extDeriv_add (hγ.add (hγP _)) (hγN _), Manifold.extDeriv_add hγ (hγP _), e0,
      eq_sub_of_add_eq e1.symm, eq_sub_of_add_eq e2.symm]
    abel
  exact ⟨(QuadraticForm.sigPos_eq_finrank_of_decomposition hP' hN' hdec).trans
      (LinearMap.finrank_range_of_inj hinjP),
    (QuadraticForm.sigNeg_eq_finrank_of_decomposition hP' hN' hdec).trans
      (LinearMap.finrank_range_of_inj hinjN)⟩

/-- **The signature is the difference of the dimensions of a positive and a negative space of
closed two-forms which span modulo exact forms.** -/
theorem signature_eq_finrank_sub_finrank [IsManifold (𝓡 4) 1 X] (o : Orientation (𝓡 4) X)
    (P N : Submodule ℝ ((x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ))
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ N]
    (hP : ∀ α ∈ P, IsSmoothForm (𝓡 4) α ∧ Manifold.extDeriv (𝓡 4) α = 0)
    (hN : ∀ α ∈ N, IsSmoothForm (𝓡 4) α ∧ Manifold.extDeriv (𝓡 4) α = 0)
    (hpos : ∀ α ∈ P, α ≠ 0 → 0 < integral (𝓡 4) o (wedgeForms α α))
    (hneg : ∀ α ∈ N, α ≠ 0 → integral (𝓡 4) o (wedgeForms α α) < 0)
    (hspan : ∀ α, IsSmoothForm (𝓡 4) α → Manifold.extDeriv (𝓡 4) α = 0 →
      ∃ a ∈ P, ∃ b ∈ N, ∃ γ, IsSmoothForm (𝓡 4) γ ∧ α = a + b + Manifold.extDeriv (𝓡 4) γ) :
    signature 1 o = (finrank ℝ P : ℤ) - finrank ℝ N := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 1 + 2 * 1 := finrank_euclideanSpace_fin
  have hs : IsSignature 1 o (signature 1 o) := by
    rw [signature, dif_pos hE]
    exact Exists.choose_spec _
  rcases isEmpty_or_nonempty X with hX | hX
  · have h : ∀ S : Submodule ℝ ((x : X) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ),
        finrank ℝ S = 0 := fun S => finrank_zero_of_subsingleton
    rw [hs.eq_zero_of_isEmpty, h, h, sub_self]
  obtain ⟨z, Q, hz, hQ, hsig⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  rw [hsig]
  obtain ⟨hp, hn⟩ := sigPos_sigNeg_eq_finrank o hz hQ P N hP hN hpos hneg hspan
  rw [hp, hn]

end CechDeRham
