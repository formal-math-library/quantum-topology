/-
Changes of the orientation sections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderFraming
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedTrajectory
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy

/-!
# Changes of orientation sections

Rotations of the components of forms and conjugations by gauge transformations are changes of the
orientation sections.

## Main definitions

* `FarTopology.InstantonClosed.gaugeBorderEquiv`: conjugation by a gauge transformation.
* `FarTopology.InstantonClosed.IsRotation.turnBorderEquiv`: the rotation of the components.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign TransportSign)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Evaluations composed with a field of matrices are evaluations. -/
theorem comp_turnPair_mem_evalForms (T : M → Matrix (Fin 3) (Fin 3) ℝ) {q : PairPath M → ℝ}
    (hq : q ∈ evalForms M) : (fun u => q fun t => turnPair T (u t)) ∈ evalForms M := by
  obtain ⟨p, w, rfl⟩ := hq
  refine ⟨p, (w.1, fun k => ∑ a, T p.2 a k • w.2 a), funext fun u => ?_⟩
  simp only [turnPair, matForm, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]

/-- The orientation sections in another frame. -/
theorem turnPair_mem_orientationSubmodule [CompactSpace M] (e e' : OrientedFrame o)
    {u : PairPath M} (hu : u ∈ orientationSubmodule e) :
    (fun t => turnPair (e.transition e') (u t)) ∈ orientationSubmodule e' := by
  obtain ⟨⟨hs, hre⟩, hexp, hgrow⟩ := hu
  exact ⟨⟨isSmoothPairPath_turnPair e e' hs, fun t x => ⟨(hre t x).1, fun a => by
      simp [turnPair, matForm, Fin.sum_univ_three, (hre t x).2]⟩⟩,
    isExpSmall_turnPair (contMDiff_transition e e') hs hexp,
    fun η hη j w => exists_bound_turnPair (contMDiff_transition e e') hs
      (fun _ _ => (Real.exp_pos _).le) j w (hgrow η hη j)⟩

/-- The orientation sections conjugated by a gauge transformation. -/
theorem gaugeConj_mem_orientationSubmodule [CompactSpace M] {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {u : PairPath M} (hu : u ∈ orientationSubmodule e) :
    gaugeConj g u ∈ orientationSubmodule e := by
  obtain ⟨⟨hs, hre⟩, hexp, hgrow⟩ := hu
  have hsg := (star_mem_gaugeGroup hg).1
  have hb := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff (n := ∞)
  have hc : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F →
      IsSmoothFamily fun t x => star (g x) * F t x * g x := fun hF =>
    hb.comp_contMDiff ((hb.comp_contMDiff
      ((hsg.comp contMDiff_snd).prodMk_space hF)).prodMk_space (hg.1.comp contMDiff_snd))
  have hre' : ∀ x (v : ℍ[ℝ]), v.re = 0 → (star (g x) * v * g x).re = 0 := fun x v hv => by
    rw [re_star_mul_mul (star_mul_of_mem_gaugeGroup hg x), hv]
  have heq : gaugeConj g u = fun t =>
      (fun x => star (g x) * (u t).1 x * g x, fun a x => star (g x) * (u t).2 a x * g x) := by
    funext t
    simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg]
  rw [heq]
  exact ⟨⟨⟨hc hs.1, fun a => hc (hs.2 a)⟩,
      fun t x => ⟨hre' x _ (hre t x).1, fun a => hre' x _ ((hre t x).2 a)⟩⟩,
    isExpSmall_mul e hs hsg hg.1 hexp,
    fun η hη j w => exists_bound_mul e hs hsg hg.1 (fun _ _ => (Real.exp_pos _).le) j w
      (hgrow η hη j)⟩

/-- Conjugation by a gauge transformation as a linear equivalence of paths of pairs. -/
def gaugeConjEquiv {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) : PairPath M ≃ₗ[ℝ] PairPath M where
  toFun := gaugeConj g
  invFun := gaugeConj g⁻¹
  map_add' u v := funext fun t => Prod.ext
    (funext fun x => by simp [gaugeConj, mul_add, add_mul])
    (funext fun a => funext fun x => by simp [gaugeConj, mul_add, add_mul])
  map_smul' c u := funext fun t => Prod.ext
    (funext fun x => by simp [gaugeConj])
    (funext fun a => funext fun x => by simp [gaugeConj])
  left_inv u := by
    have h : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hg.2 x
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [gaugeConj, h, mul_assoc]
  right_inv u := by
    have h : ∀ x, g x ≠ 0 := fun x h0 => by simpa [h0] using hg.2 x
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [gaugeConj, h, mul_assoc]

variable [CompactSpace M]

variable (e) in
/-- Conjugation by a gauge transformation as a change of the orientation sections. -/
def gaugeBorderEquiv {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    BorderEquiv (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e : Set (PairPath M)) (evalForms M)
      (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e : Set (PairPath M)) (evalForms M) :=
  have hinv : g⁻¹ ∈ gaugeGroup M := by
    rw [show g⁻¹ = fun x => star (g x) from funext (inv_eq_star_of_mem_gaugeGroup hg)]
    exact star_mem_gaugeGroup hg
  have hmem : ∀ u, gaugeConjEquiv hg u ∈ orientationSubmodule e ↔ u ∈ orientationSubmodule e :=
    fun u => ⟨fun h => by
      have h' := gaugeConj_mem_orientationSubmodule hinv h
      rwa [show gaugeConj g⁻¹ (gaugeConjEquiv hg u) = u from
        (gaugeConjEquiv hg).symm_apply_apply u] at h', gaugeConj_mem_orientationSubmodule hg⟩
  have hform : ∀ {k : M → ℍ[ℝ]}, k ∈ gaugeGroup M → ∀ {q : PairPath M → ℝ}, q ∈ evalForms M →
      (fun u => q (gaugeConj k u)) ∈ evalForms M := by
    rintro k hk _ ⟨p, w, rfl⟩
    refine ⟨p, (k p.2 * w.1 * star (k p.2), fun a => k p.2 * w.2 a * star (k p.2)),
      funext fun u => ?_⟩
    simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hk, Quaternion.inner_def]
    have hre : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
      simp only [Quaternion.re_mul]
      ring
    congr 1
    · simp only [star_mul, star_star, mul_assoc]
      rw [hre (star (k p.2))]
      simp only [mul_assoc]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [star_mul, star_star, mul_assoc]
      rw [hre (star (k p.2))]
      simp only [mul_assoc]
  { unknown := gaugeConjEquiv hg
    rhs := gaugeConjEquiv hg
    mem_unknown := hmem
    mem_rhs := hmem
    mem_form := fun q => ⟨fun h => by
      have h' := hform hg h
      simpa [show ∀ u, (gaugeConjEquiv hg).symm (gaugeConj g u) = u from
        (gaugeConjEquiv hg).symm_apply_apply] using h', hform hinv⟩ }

/-- The push of a border by conjugation is the border transported by it. -/
theorem push_gaugeBorderEquiv {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (b : Border (PairPath M) (PairPath M)) :
    (gaugeBorderEquiv e hg).push b = b.transport (gaugeConj g) (gaugeConj g⁻¹) := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  rfl

/-- The rotation of the components as a change of the orientation sections. -/
def IsRotation.turnBorderEquiv (h : IsRotation e e') :
    BorderEquiv (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e : Set (PairPath M)) (evalForms M)
      (orientationSubmodule e' : Set (PairPath M))
      (orientationSubmodule e' : Set (PairPath M)) (evalForms M) :=
  have hmem : ∀ u : PairPath M,
      (fun t => turnPair (e.transition e') (u t)) ∈ orientationSubmodule e' ↔
        u ∈ orientationSubmodule e :=
    fun u => ⟨fun hu => by simpa [h.turnPair_symm] using turnPair_mem_orientationSubmodule e' e hu,
      turnPair_mem_orientationSubmodule e e'⟩
  let E : PairPath M ≃ₗ[ℝ] PairPath M :=
    { toFun := fun u t => turnPair (e.transition e') (u t)
      invFun := fun u t => turnPair (e'.transition e) (u t)
      map_add' := fun u v => funext fun t => turnPair_add _ (u t) (v t)
      map_smul' := fun c u => funext fun t => turnPair_smul _ (u t) c
      left_inv := fun u => funext fun t => h.turnPair_symm (u t)
      right_inv := fun u => funext fun t => h.symm.turnPair_symm (u t) }
  { unknown := E
    rhs := E
    mem_unknown := hmem
    mem_rhs := hmem
    mem_form := fun q => ⟨fun hq => by
      simpa [E, h.turnPair_symm] using comp_turnPair_mem_evalForms (e.transition e') hq,
      comp_turnPair_mem_evalForms _⟩ }

/-- The rotation acts at each time. -/
theorem IsRotation.turnBorderEquiv_apply (h : IsRotation e e') (u : PairPath M) :
    h.turnBorderEquiv.unknown u = (fun t => turnPair (e.transition e') (u t)) ∧
      h.turnBorderEquiv.rhs u = fun t => turnPair (e.transition e') (u t) :=
  ⟨rfl, rfl⟩

end FarTopology.InstantonClosed

end
