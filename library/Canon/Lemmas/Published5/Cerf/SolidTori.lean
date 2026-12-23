/-
Bounded maps of the plane that are the identity on the unit disc, and solid tori.
-/
import Canon.Published5.Cerf.AttachingLink
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Solid tori and their parametrisations

The values of the parametrisation of a solid torus outside the unit disc mean nothing.  We change
them such that they are near the solid torus, and we add a solid torus to a family.

## Main definitions

* `Published5.Cerf.tame`: a bounded map of the plane that is the identity on the unit disc.
* `Published5.Cerf.AttachingLink.withTubes`: the attaching link with the same level and with given
  solid tori.
* `Published5.Cerf.AttachingLink.tamed`: the attaching link with other values of the
  parametrisations outside the solid tori.
* `Published5.Cerf.AttachingLink.addTube`: the attaching link with one more solid torus.

## Main results

* `Published5.Cerf.IsTubeFamily.tame`: changed parametrisations of solid tori.
* `Published5.Cerf.IsTubeFamily.thin`: thinner solid tori.
* `Published5.Cerf.IsTubeFamily.cons`: a family with one more solid torus.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Published5.Cerf

/-- A map with a differentiable left inverse is immersed. -/
theorem fderiv_injective_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {h : F → E} {p : E}
    (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h (g p)) (hhg : ∀ q, h (g q) = q) :
    Function.Injective (fderiv ℝ g p) := by
  have h1 : HasFDerivAt (fun q => h (g q)) ((fderiv ℝ h (g p)).comp (fderiv ℝ g p)) p :=
    hh.hasFDerivAt.comp p hg.hasFDerivAt
  rw [show (fun q => h (g q)) = id from funext hhg] at h1
  have h2 := h1.unique (hasFDerivAt_id p)
  intro x y hxy
  have h3 : ∀ v, fderiv ℝ h (g p) (fderiv ℝ g p v) = v := fun v => congrArg (fun φ => φ v) h2
  rw [← h3 x, hxy, h3]

/-- The composite of two immersions is an immersion. -/
theorem mfderiv_comp_injective {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : F → M} {g : E → F} {p : E}
    (hφ : MDifferentiableAt 𝓘(ℝ, F) (𝓡 4) φ (g p))
    (hφ' : Function.Injective (mfderiv 𝓘(ℝ, F) (𝓡 4) φ (g p))) (hg : DifferentiableAt ℝ g p)
    (hg' : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) (fun p => φ (g p)) p) := by
  have h : mfderiv 𝓘(ℝ, E) (𝓡 4) (fun p => φ (g p)) p = _ :=
    mfderiv_comp p hφ hg.mdifferentiableAt
  rw [h, mfderiv_eq_fderiv]
  exact hφ'.comp hg'

/-- A smooth map of the plane into the disc of the radius `r` that is the identity on the unit
disc. -/
def tame {r : ℝ} (hr : 1 < r) (w : ℂ) : ℂ := (⟨1, r, one_pos, hr⟩ : ContDiffBump (0 : ℂ)) w • w

section Tame

variable {r : ℝ} (hr : 1 < r)

/-- The bounded map is smooth. -/
theorem contDiff_tame : ContDiff ℝ ∞ (tame hr) := (ContDiffBump.contDiff _).smul contDiff_id

/-- The bounded map is the identity on the unit disc. -/
theorem tame_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) : tame hr w = w := by
  unfold tame
  rw [ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_zero_iff.2 hw), one_smul]

/-- The bounded map is zero outside the disc of the radius `r`. -/
theorem tame_of_le_norm {w : ℂ} (hw : r ≤ ‖w‖) : tame hr w = 0 := by
  unfold tame
  rw [ContDiffBump.zero_of_le_dist _ (by rw [dist_zero_right]; exact hw), zero_smul]

/-- A bound for the bounded map. -/
theorem norm_tame_le (w : ℂ) : ‖tame hr w‖ ≤ r := by
  rcases le_or_gt r ‖w‖ with h | h
  · rw [tame_of_le_norm hr h, norm_zero]
    exact (one_pos.trans hr).le
  · unfold tame
    rw [norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg _)]
    exact (mul_le_mul (ContDiffBump.le_one _) h.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The derivative of the bounded map on the unit disc. -/
theorem hasFDerivAt_tame {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasFDerivAt (tame hr) (ContinuousLinearMap.id ℝ ℂ) w := by
  set b : ContDiffBump (0 : ℂ) := ⟨1, r, one_pos, hr⟩
  have h1 : HasFDerivAt (b : ℂ → ℝ) (0 : ℂ →L[ℝ] ℝ) w := by
    have h2 : fderiv ℝ b w = 0 := by
      refine IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)]
      exact b.le_one
    rw [← h2]
    exact ((b.contDiff (n := 1)).differentiable one_ne_zero w).hasFDerivAt
  refine (h1.smul (hasFDerivAt_id w)).congr_fderiv ?_
  rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)]
  ext
  simp

end Tame

namespace IsTubeFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {h h' : M → ℝ} {n : ℕ} {T : Fin n → ℝ × ℂ → M}

/-- Solid tori in one level are solid tori in another level if that contains them with a
neighbourhood. -/
theorem tame (hT : IsTubeFamily h T) {r : ℝ} (hr : 1 < r)
    (hh' : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ r → h' (T i (t, w)) = 0) :
    IsTubeFamily h' fun i p => T i (p.1, Cerf.tame hr p.2) := by
  refine ⟨fun i => (hT.contMDiff i).comp
    (contMDiff_fst.prodMk ((contDiff_tame hr).contMDiff.comp contMDiff_snd)),
    fun i t w => hT.periodic i t _, fun i p => hh' i _ _ (norm_tame_le hr _),
    fun i t w hw => ?_, fun i j s t w w' hw hw' h => ?_⟩
  · have h1 := hasFDerivAt_tame hr hw
    have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun p => T i (p.1, Cerf.tame hr p.2)) (t, w) =
        _ := mfderiv_comp (t, w) (g := T i) (f := Prod.map id (Cerf.tame hr))
      ((hT.contMDiff i).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap h1.differentiableAt.mdifferentiableAt)
    rw [h2]
    refine (hT.mfderiv_injective i t _
      ((congrArg norm (tame_of_norm_le hr hw)).trans_le hw)).comp ?_
    rw [mfderiv_prodMap mdifferentiableAt_id h1.differentiableAt.mdifferentiableAt, mfderiv_id,
      mfderiv_eq_fderiv, h1.fderiv]
    exact Function.Injective.prodMap Function.injective_id Function.injective_id
  · have h1 : T i (s, Cerf.tame hr w) = T j (t, Cerf.tame hr w') := h
    rw [tame_of_norm_le hr hw, tame_of_norm_le hr hw'] at h1
    exact hT.injective i j s t w w' hw hw' h1

/-- Each of the maps is smooth on the product `ℝ × ℂ` as a vector space. -/
theorem contMDiff_self (hT : IsTubeFamily h T) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (T i) := by
  have h1 := hT.contMDiff i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  exact h1

/-- Each of the maps is immersed at the points of the solid torus, on the product `ℝ × ℂ` as a
vector space. -/
theorem mfderiv_self_injective (hT : IsTubeFamily h T) (i : Fin n) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (T i) p) := by
  have h1 := hT.mfderiv_injective i p.1 p.2 hp
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  exact h1

/-- Thinner solid tori. -/
theorem thin (hT : IsTubeFamily h T) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    IsTubeFamily h fun i p => T i (p.1, r * p.2) := by
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, (r : ℂ) * p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hw' {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖(r : ℂ) * w‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_one₀ hr' (norm_nonneg _) hw
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine ⟨fun i => ?_, fun i t w => hT.periodic i t _, fun i p => hT.apply_eq_zero i _,
    fun i t w hw => ?_, fun i j s t w w' h1 h2 h' => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ fun p : ℝ × ℂ => T i (p.1, r * p.2) :=
      (hT.contMDiff_self i).comp hg.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h1
  · have h1 : Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => (p.1, (r : ℂ) * p.2)) (t, w)) :=
      fderiv_injective_of_leftInverse (h := fun p : ℝ × ℂ => (p.1, p.2 / r))
        (hg.differentiable (by simp) _) (by fun_prop) fun p => by
          simp [mul_div_cancel_left₀ _ hr0]
    have h2 := mfderiv_comp_injective (φ := T i) (p := (t, w))
      ((hT.contMDiff_self i).mdifferentiableAt (by simp)) (hT.mfderiv_self_injective i (hw' hw))
      (hg.differentiable (by simp) _) h1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h2
  · obtain ⟨h3, h4, h5⟩ := hT.injective i j s t _ _ (hw' h1) (hw' h2) h'
    exact ⟨h3, mul_left_cancel₀ hr0 h4, h5⟩

/-- One more solid torus is added to a family. -/
theorem cons (hT : IsTubeFamily h T) {S : ℝ × ℂ → M} (hS : IsTubeFamily h fun _ : Fin 1 => S)
    (hne : ∀ i (s t : ℝ) (w w' : ℂ), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → S (s, w) ≠ T i (t, w')) :
    IsTubeFamily h (Fin.cons S T) := by
  refine And.intro (Fin.cases (hS.contMDiff 0) hT.contMDiff)
    (And.intro (Fin.cases (hS.periodic 0) hT.periodic)
    (And.intro (Fin.cases (hS.apply_eq_zero 0) hT.apply_eq_zero)
    (And.intro (Fin.cases (hS.mfderiv_injective 0) hT.mfderiv_injective) ?_)))
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact fun s t w w' hw hw' h' => ⟨rfl, (hS.injective 0 0 s t w w' hw hw' h').2⟩
  · exact fun s t w w' hw hw' h' => (hne j s t w w' hw hw' h').elim
  · exact fun s t w w' hw hw' h' => (hne i t s w' w hw' hw h'.symm).elim
  · exact fun s t w w' hw hw' h' =>
      (hT.injective i j s t w w' hw hw' h').imp (congrArg Fin.succ) id

end IsTubeFamily

namespace AttachingLink

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The attaching link with the same level and with given solid tori. -/
def withTubes (L : AttachingLink M) {n : ℕ} {T : Fin n → ℝ × ℂ → M} (hT : IsTubeFamily L.cut T) :
    AttachingLink M :=
  { L with numTubes := n, tube := T, isTubeFamily := hT }

/-- The attaching link with the same level and the same solid tori, whose parametrisations are
changed outside the unit disc. -/
def tamed (L : AttachingLink M) : AttachingLink M :=
  L.withTubes (L.isTubeFamily.tame one_lt_two fun i t w _ => L.isTubeFamily.apply_eq_zero i (t, w))

/-- The solid tori are the same. -/
theorem tamed_tube (L : AttachingLink M) (i : Fin L.numTubes) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    L.tamed.tube i (t, w) = L.tube i (t, w) :=
  congrArg (fun w => L.tube i (t, w)) (tame_of_norm_le one_lt_two hw)

/-- The parametrisations are constant on the discs outside the disc of the radius two. -/
theorem tamed_tube_of_two_le (L : AttachingLink M) (i : Fin L.numTubes) (t : ℝ) {w : ℂ}
    (hw : 2 ≤ ‖w‖) : L.tamed.tube i (t, w) = L.tube i (t, 0) :=
  congrArg (fun w => L.tube i (t, w)) (tame_of_le_norm one_lt_two hw)

/-- The attaching link with one more solid torus. -/
def addTube (L : AttachingLink M) {S : ℝ × ℂ → M} (hS : IsTubeFamily L.cut fun _ : Fin 1 => S)
    (hne : ∀ i (s t : ℝ) (w w' : ℂ), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → S (s, w) ≠ L.tube i (t, w')) :
    AttachingLink M :=
  L.withTubes (L.isTubeFamily.cons hS hne)

end AttachingLink

end Published5.Cerf
