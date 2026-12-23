/-
Lifts of the changes of positive orthonormal frames, and their sign on small triples of points.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.LocalData
import Canon.Lemmas.Manifold.SpincFour.Existence.PositiveFrame
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Frame lifts over fine covers

On a compact oriented Riemannian four-manifold every point `p` gets one of finitely many positive
orthonormal frames and every close pair of points a smooth lift of the change of their frames to
pairs of unit quaternions.  These compose up to a sign on close triples of points, so the sign is
a cocycle on close quadruples, and every cover indexed by close points carries frame lifts with
this sign.

## Main results

* `Manifold.SpincStructureFour.Existence.exists_frameSystem`: the frames and the lifts of pairs.
* `Manifold.SpincStructureFour.Existence.exists_frameLifts`: frame lifts over every fine cover,
  with one sign cocycle on the points.
-/

open Bundle Matrix Module Set Metric
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.Existence

/-- The normalised averages depend smoothly on the first frame, where the average is nonzero. -/
theorem contDiffAt_lift {G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {D : Matrix (Fin 2) (Fin 2) ℂ}
    {F : Fin 4 → Fin 2 → Fin 2 → ℂ}
    (h : 0 < (intertwiner (fun l => Matrix.of (F l)) G D).det.re) (a b : Fin 2) :
    ContDiffAt ℝ ∞ (fun F : Fin 4 → Fin 2 → Fin 2 → ℂ =>
        lift (fun l => Matrix.of (F l)) G D a b) F ∧
      ContDiffAt ℝ ∞ (fun F : Fin 4 → Fin 2 → Fin 2 → ℂ =>
        (Matrix.of (F 0) * lift (fun l => Matrix.of (F l)) G D * (G 0)ᴴ) a b) F := by
  have hF : ∀ l c d, ContDiff ℝ ∞ fun F : Fin 4 → Fin 2 → Fin 2 → ℂ => F l c d := fun l c d =>
    contDiff_apply_apply ℝ ℂ c d |>.comp (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) l)
  have hI : ∀ c d, ContDiff ℝ ∞ fun F : Fin 4 → Fin 2 → Fin 2 → ℂ =>
      intertwiner (fun l => Matrix.of (F l)) G D c d := by
    intro c d
    simp only [intertwiner, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    exact ContDiff.sum fun l _ =>
      (((((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hF l _ _)).mul contDiff_const).add
        (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hF l _ _)).mul contDiff_const)).mul
          contDiff_const).add
      (((((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hF l _ _)).mul contDiff_const).add
        (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hF l _ _)).mul contDiff_const)).mul
          contDiff_const)
  have hd : ContDiff ℝ ∞ fun F : Fin 4 → Fin 2 → Fin 2 → ℂ =>
      (intertwiner (fun l => Matrix.of (F l)) G D).det.re := by
    simp only [Matrix.det_fin_two]
    exact Complex.reCLM.contDiff.comp (((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0)))
  have hL : ∀ c d, ContDiffAt ℝ ∞ (fun F : Fin 4 → Fin 2 → Fin 2 → ℂ =>
      lift (fun l => Matrix.of (F l)) G D c d) F := fun c d => by
    simp only [lift, Matrix.smul_apply]
    exact ((hd.contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul (hI c d).contDiffAt
  refine ⟨hL a b, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact ((((hF 0 a 0).contDiffAt.mul (hL 0 0)).add ((hF 0 a 1).contDiffAt.mul (hL 1 0))).mul
    contDiffAt_const).add
      ((((hF 0 a 0).contDiffAt.mul (hL 0 1)).add ((hF 0 a 1).contDiffAt.mul (hL 1 1))).mul
        contDiffAt_const)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡
    4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡 4)
      x)}
  {o : Orientation (𝓡 4) M} {U U' U'' : Set M}
  {e e' e'' : Fin 4 → (x : M) → TangentSpace (𝓡 4) x} {D D' D'' : Matrix (Fin 2) (Fin 2) ℂ}

/-- The Clifford matrices of the second frame in the first. -/
def frameChange (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M =>
    TangentSpace (𝓡 4) x))
    (e e' : Fin 4 → (x : M) → TangentSpace (𝓡 4) x) (x : M) (l : Fin 4) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  frameClifford g e x (e' l x)

/-- The average at `D` of a change of frames is nonzero. -/
def IsAdmissible (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M =>
    TangentSpace (𝓡 4) x))
    (e e' : Fin 4 → (x : M) → TangentSpace (𝓡 4) x) (D : Matrix (Fin 2) (Fin 2) ℂ) (x : M) :
    Prop :=
  IsQuaternion D ∧ 0 < (intertwiner (frameChange g e e' x) flatFrame D).det.re

/-- The positive lift of a change of frames. -/
def pairPlus (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M =>
    TangentSpace (𝓡 4) x))
    (e e' : Fin 4 → (x : M) → TangentSpace (𝓡 4) x) (D : Matrix (Fin 2) (Fin 2) ℂ) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  lift (frameChange g e e' x) flatFrame D

/-- The negative lift of a change of frames. -/
def pairMinus (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M =>
    TangentSpace (𝓡 4) x))
    (e e' : Fin 4 → (x : M) → TangentSpace (𝓡 4) x) (D : Matrix (Fin 2) (Fin 2) ℂ) (x : M) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  frameChange g e e' x 0 * pairPlus g e e' D x * (flatFrame 0)ᴴ

/-- A frame has standard Clifford matrices. -/
theorem frameChange_self (he : IsPositiveFrame g o U e) {x : M} (hx : x ∈ U) :
    frameChange g e e x = flatFrame := by
  funext l
  exact congrArg flatMatrix (he.frameCoord_self hx l)

/-- The change between two positive frames is a Clifford frame. -/
theorem isCliffordFrameFour_frameChange (he : IsPositiveFrame g o U e)
    (he' : IsPositiveFrame g o U' e') {x : M} (hx : x ∈ U) (hx' : x ∈ U') :
    IsCliffordFrameFour (frameChange g e e' x) := by
  obtain ⟨b, hb, hp⟩ := he'.positive x hx'
  have h := he.isCliffordFrameFour hx (b := b)
    (fun k l => by rw [hb, hb]; exact he'.ortho x hx' k l) hp
  simp only [hb] at h
  exact h

/-- Some average of a change of frames is nonzero. -/
theorem exists_isAdmissible (he : IsPositiveFrame g o U e) (he' : IsPositiveFrame g o U' e')
    {x : M} (hx : x ∈ U) (hx' : x ∈ U') : ∃ D, IsAdmissible g e e' D x := by
  obtain ⟨D, hD, hne⟩ := exists_intertwiner_ne_zero (isCliffordFrameFour_frameChange he he' hx hx')
    isCliffordFrameFour_flatFrame (isQuaternion_flatMatrix _) (isQuaternion_flatMatrix _)
  exact ⟨D, hD, (isQuaternion_intertwiner (fun _ => isQuaternion_flatMatrix _)
    (fun _ => isQuaternion_flatMatrix _) hD).det_re_pos hne⟩

/-- The changes of smooth frames are smooth. -/
theorem contMDiffOn_frameChange (he : IsPositiveFrame g o U e) (he' : IsPositiveFrame g o U' e') :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 4 → Fin 2 → Fin 2 → ℂ) ∞
      (fun x l a b => frameChange g e e' x l a b) (U ∩ U') := by
  rw [contMDiffOn_pi_space]
  intro l
  rw [contMDiffOn_pi_space]
  intro a
  rw [contMDiffOn_pi_space]
  intro b
  have h := (he.contMDiffOn_frameClifford a b).comp ((he'.smooth l).mono inter_subset_right)
    fun _ hx => hx.1
  exact h

/-- Admissibility is an open condition. -/
theorem eventually_isAdmissible (he : IsPositiveFrame g o U e) (he' : IsPositiveFrame g o U' e')
    (hU : IsOpen U) (hU' : IsOpen U') {x : M} (hx : x ∈ U) (hx' : x ∈ U')
    (hD : IsAdmissible g e e' D x) : ∀ᶠ y in 𝓝 x, IsAdmissible g e e' D y := by
  have hc : Continuous fun F : Fin 4 → Fin 2 → Fin 2 → ℂ =>
      (intertwiner (fun l => Matrix.of (F l)) flatFrame D).det.re := by
    simp only [Matrix.det_fin_two, intertwiner, Matrix.sum_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply]
    fun_prop
  have h := hc.continuousAt.comp
    ((contMDiffOn_frameChange he he').continuousOn.continuousAt
      ((hU.inter hU').mem_nhds ⟨hx, hx'⟩))
  filter_upwards [h.eventually (lt_mem_nhds hD.2)] with y hy
  exact ⟨hD.1, hy⟩

section

variable (he : IsPositiveFrame g o U e) (he' : IsPositiveFrame g o U' e')
include he he'

/-- **The lifts of a change of frames**: of determinant one, and compatible with the two
multiplications. -/
theorem pair_lift {x : M} (hx : x ∈ U) (hx' : x ∈ U') (hD : IsAdmissible g e e' D x) :
    ((pairPlus g e e' D x ∈ unitaryGroup (Fin 2) ℂ ∧ (pairPlus g e e' D x).det = 1) ∧
      (pairMinus g e e' D x ∈ unitaryGroup (Fin 2) ℂ ∧ (pairMinus g e e' D x).det = 1)) ∧
      ∀ v, frameClifford g e x v * pairPlus g e e' D x =
        pairMinus g e e' D x * frameClifford g e' x v := by
  have h0 : (frameChange g e e' x 0).det = 1 := by
    rw [frameChange, he.det_frameClifford hx, he'.ortho x hx']
    simp
  have hG0 : (flatFrame 0).det = 1 := by
    rw [flatFrame, det_flatMatrix]
    simp
  obtain ⟨h, hint⟩ := unitary_lift (F := frameChange g e e' x) (G := flatFrame)
    (isCliffordFrameFour_frameChange he he' hx hx') isCliffordFrameFour_flatFrame
    (fun _ => isQuaternion_flatMatrix _) (fun _ => isQuaternion_flatMatrix _) h0 hG0 hD.1 hD.2
  have h' : ∀ l, frameClifford g e x (e' l x) * pairPlus g e e' D x =
      pairMinus g e e' D x * frameClifford g e' x (e' l x) := by
    intro l
    rw [pairMinus, pairPlus]
    have hl := hint l
    conv_lhs at hl => rw [frameChange]
    rw [hl, congrFun (frameChange_self he' hx').symm l]
    rfl
  refine ⟨h, fun v => ?_⟩
  obtain ⟨b, hb, -⟩ := he'.positive x hx'
  rw [← b.sum_repr v, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, hb, h' l]

/-- The lifts are smooth where they are admissible. -/
theorem contMDiffOn_pair {S : Set M} (hS : S ⊆ U ∩ U') (hD : ∀ x ∈ S, IsAdmissible g e e' D x)
    (a b : Fin 2) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => pairPlus g e e' D x a b) S ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => pairMinus g e e' D x a b) S :=
  ⟨fun x hx => (contDiffAt_lift (G := flatFrame) (D := D) (hD x hx).2 a b).1.comp_contMDiffWithinAt
      (f := fun x l a b => frameChange g e e' x l a b)
      (((contMDiffOn_frameChange he he').mono hS) x hx),
    fun x hx => (contDiffAt_lift (G := flatFrame) (D := D) (hD x hx).2 a b).2.comp_contMDiffWithinAt
      (f := fun x l a b => frameChange g e e' x l a b)
      (((contMDiffOn_frameChange he he').mono hS) x hx)⟩

/-- **Lifts compose up to one sign.** -/
theorem pair_mul_eq_or (he'' : IsPositiveFrame g o U'' e'') {x : M} (hx : x ∈ U) (hx' : x ∈ U')
    (hx'' : x ∈ U'') (h₁ : IsAdmissible g e e' D x) (h₂ : IsAdmissible g e' e'' D' x)
    (h₃ : IsAdmissible g e e'' D'' x) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      pairPlus g e e' D x * pairPlus g e' e'' D' x = s • pairPlus g e e'' D'' x ∧
      pairMinus g e e' D x * pairMinus g e' e'' D' x = s • pairMinus g e e'' D'' x := by
  obtain ⟨⟨hP, hM⟩, hc⟩ := pair_lift he he' hx hx' h₁
  obtain ⟨⟨hP', hM'⟩, hc'⟩ := pair_lift he' he'' hx' hx'' h₂
  obtain ⟨⟨hP'', hM''⟩, hc''⟩ := pair_lift he he'' hx hx'' h₃
  set P := pairPlus g e e' D x
  set P' := pairPlus g e' e'' D' x
  set P'' := pairPlus g e e'' D'' x
  set N := pairMinus g e e' D x
  set N' := pairMinus g e' e'' D' x
  set N'' := pairMinus g e e'' D'' x
  have uP : P''ᴴ * P'' = 1 := Matrix.mem_unitaryGroup_iff'.1 hP''.1
  have uN : N''ᴴ * N'' = 1 := Matrix.mem_unitaryGroup_iff'.1 hM''.1
  have uP' : P'' * P''ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hP''.1
  have uN' : N'' * N''ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hM''.1
  have key : ∀ v, frameClifford g e'' x v * (P''ᴴ * (P * P')) =
      (N''ᴴ * (N * N')) * frameClifford g e'' x v := by
    intro v
    have k : frameClifford g e'' x v * P''ᴴ = N''ᴴ * frameClifford g e x v := by
      calc frameClifford g e'' x v * P''ᴴ
          = N''ᴴ * (N'' * frameClifford g e'' x v) * P''ᴴ := by
            rw [← Matrix.mul_assoc N''ᴴ, uN, Matrix.one_mul]
        _ = _ := by
            rw [← hc'' v, Matrix.mul_assoc, Matrix.mul_assoc, uP', Matrix.mul_one]
    rw [← Matrix.mul_assoc, k, Matrix.mul_assoc, ← Matrix.mul_assoc (frameClifford g e x v), hc v,
      Matrix.mul_assoc N, hc' v]
    simp only [Matrix.mul_assoc]
  have hdet : (P''ᴴ * (P * P')).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hP''.2, hP.2, hP'.2]
    simp
  have hflat : ∀ m, flatFrame m * (P''ᴴ * (P * P')) = (N''ᴴ * (N * N')) * flatFrame m := fun m => by
    rw [← frameChange_self he'' hx'']
    exact key _
  have back : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ), A * Aᴴ = 1 → Aᴴ * B = s • 1 →
      B = s • A := fun A B s hA h => by
    rw [← Matrix.one_mul B, ← hA, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]
  rcases eq_or_eq_neg_of_intertwines isCliffordFrameFour_flatFrame hdet hflat with ⟨hx1, hy1⟩ |
    ⟨hx1, hy1⟩
  · exact ⟨1, Or.inl rfl, back _ _ _ uP' (by rw [hx1, one_smul]),
      back _ _ _ uN' (by rw [hy1, one_smul])⟩
  · exact ⟨-1, Or.inr rfl, back _ _ _ uP' (by rw [hx1, neg_one_smul]),
      back _ _ _ uN' (by rw [hy1, neg_one_smul])⟩

/-- **Lifts compose up to a sign which is constant on preconnected sets.** -/
theorem pair_mul_eq (he'' : IsPositiveFrame g o U'' e'') {C : Set M} (hC : IsPreconnected C)
    (hCU : C ⊆ U) (hCU' : C ⊆ U') (hCU'' : C ⊆ U'') (h₁ : ∀ x ∈ C, IsAdmissible g e e' D x)
    (h₂ : ∀ x ∈ C, IsAdmissible g e' e'' D' x) (h₃ : ∀ x ∈ C, IsAdmissible g e e'' D'' x)
    {p : M} (hp : p ∈ C) {s : ℂ}
    (hs : pairPlus g e e' D p * pairPlus g e' e'' D' p = s • pairPlus g e e'' D'' p) :
    ∀ x ∈ C, pairPlus g e e' D x * pairPlus g e' e'' D' x = s • pairPlus g e e'' D'' x ∧
      pairMinus g e e' D x * pairMinus g e' e'' D' x = s • pairMinus g e e'' D'' x := by
  let f : M → ℂ := fun x =>
    ((pairPlus g e e'' D'' x)ᴴ * (pairPlus g e e' D x * pairPlus g e' e'' D' x)) 0 0
  have hval : ∀ x ∈ C, ∀ t : ℂ,
      pairPlus g e e' D x * pairPlus g e' e'' D' x = t • pairPlus g e e'' D'' x → f x = t := by
    intro x hx t ht
    have hu := Matrix.mem_unitaryGroup_iff'.1
      (pair_lift he he'' (hCU hx) (hCU'' hx) (h₃ x hx)).1.1.1
    simp only [f, ht, Matrix.mul_smul, ← star_eq_conjTranspose, hu, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hsq : EqOn (f ^ 2) ((fun _ => (1 : ℂ)) ^ 2) C := fun x hx => by
    obtain ⟨t, ht, hP, -⟩ :=
      pair_mul_eq_or he he' he'' (hCU hx) (hCU' hx) (hCU'' hx) (h₁ x hx) (h₂ x hx) (h₃ x hx)
    rcases ht with rfl | rfl <;> simp [hval x hx _ hP]
  have hf : ContinuousOn f C := by
    have c₁ := fun a b => (contMDiffOn_pair he he' (subset_inter hCU hCU') h₁ a b).1.continuousOn
    have c₂ := fun a b =>
      (contMDiffOn_pair he' he'' (subset_inter hCU' hCU'') h₂ a b).1.continuousOn
    have c₃ := fun a b =>
      (contMDiffOn_pair he he'' (subset_inter hCU hCU'') h₃ a b).1.continuousOn
    refine (((continuous_star.comp_continuousOn (c₃ 0 0)).mul
      (((c₁ 0 0).mul (c₂ 0 0)).add ((c₁ 0 1).mul (c₂ 1 0)))).add
        ((continuous_star.comp_continuousOn (c₃ 1 0)).mul
          (((c₁ 1 0).mul (c₂ 0 0)).add ((c₁ 1 1).mul (c₂ 1 0))))).congr fun x _ => ?_
    simp only [f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Pi.add_apply,
      Pi.mul_apply, Function.comp_apply]
  intro x hx
  obtain ⟨t, -, hP, hN⟩ :=
    pair_mul_eq_or he he' he'' (hCU hx) (hCU' hx) (hCU'' hx) (h₁ x hx) (h₂ x hx) (h₃ x hx)
  suffices t = s from this ▸ ⟨hP, hN⟩
  rw [← hval x hx t hP, ← hval p hp s hs]
  rcases hC.eq_or_eq_neg_of_sq_eq hf continuousOn_const hsq (fun _ => one_ne_zero) with h | h <;>
    simp [h hx, h hp]

end

/-- The frames and the lifts of close pairs: a finite choice of frames, and open sets `W` whose
stars lie in preconnected sets on which all the lifts of pairs of their points are admissible. -/
theorem exists_frameSystem (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (o : Orientation (𝓡 4) M) [T2Space M]
    [CompactSpace M] :
    ∃ (U : M → Set M) (e : M → Fin 4 → (x : M) → TangentSpace (𝓡 4) x)
      (D : M → M → Matrix (Fin 2) (Fin 2) ℂ) (W : M → Set M),
      (∀ p, IsPositiveFrame g o (U p) (e p)) ∧ (∀ p, IsOpen (W p) ∧ p ∈ W p) ∧
      ∀ z, ∃ C, IsPreconnected C ∧ (∀ w, (W w ∩ W z).Nonempty → W w ⊆ C) ∧
        ∀ p ∈ C, C ⊆ U p ∧ ∀ q ∈ C, ∀ x ∈ C, IsAdmissible g (e p) (e q) (D p q) x := by
  classical
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanSpace ℝ (Fin 4)) M
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  choose U e hUo hxU he using fun x : M => exists_isPositiveFrame g o x
  choose K hKn hKc hKU using fun x : M =>
    exists_mem_nhds_isClosed_subset ((hUo x).mem_nhds (hxU x))
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ => hKn x
  choose a ha using fun p : M => mem_iUnion₂.1 (ht (mem_univ p))
  -- admissible averages near every point
  have hloc : ∀ z, ∃ D : M → M → Matrix (Fin 2) (Fin 2) ℂ, ∀ᶠ x in 𝓝 z, ∀ i ∈ t,
      (x ∈ K i → z ∈ K i) ∧ (z ∈ K i → x ∈ U i) ∧
        ∀ j ∈ t, z ∈ K i → z ∈ K j → IsAdmissible g (e i) (e j) (D i j) x := by
    intro z
    have : ∀ i j, ∃ D, z ∈ K i → z ∈ K j → IsAdmissible g (e i) (e j) D z := fun i j => by
      by_cases h : z ∈ K i ∧ z ∈ K j
      · obtain ⟨D, hD⟩ := exists_isAdmissible (he i) (he j) (hKU i h.1) (hKU j h.2)
        exact ⟨D, fun _ _ => hD⟩
      · exact ⟨1, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    choose D hD using this
    refine ⟨D, t.eventually_all.2 fun i _ => .and ?_ (.and ?_ (t.eventually_all.2 fun j _ => ?_))⟩
    · by_cases h : z ∈ K i
      · exact .of_forall fun _ _ => h
      · filter_upwards [(hKc i).isOpen_compl.mem_nhds h] with x hx hx'
        exact absurd hx' hx
    · by_cases h : z ∈ K i
      · filter_upwards [(hUo i).mem_nhds (hKU i h)] with x hx _
        exact hx
      · exact .of_forall fun _ h' => absurd h' h
    · by_cases h : z ∈ K i ∧ z ∈ K j
      · filter_upwards [eventually_isAdmissible (he i) (he j) (hUo i) (hUo j) (hKU i h.1)
          (hKU j h.2) (hD i j h.1 h.2)] with x hx _ _
        exact hx
      · exact .of_forall fun _ h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  choose D hD using hloc
  choose N hN hNo hzN using fun z => _root_.eventually_nhds_iff.1 (hD z)
  obtain ⟨δ, hδ, hδN⟩ := lebesgue_number_lemma_of_metric isCompact_univ hNo
    fun z _ => mem_iUnion.2 ⟨z, hzN z⟩
  choose ζ hζ using fun p : M => hδN p (mem_univ p)
  obtain ⟨δ', hδ', hδC⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun z : M => (isOpen_ball (x := z) (ε := δ / 4)).connectedComponentIn)
    fun z _ => mem_iUnion.2 ⟨z, mem_connectedComponentIn (mem_ball_self (by linarith))⟩
  refine ⟨fun p => U (a p), fun p => e (a p), fun p q => D (ζ p) (a p) (a q),
    fun z => ball z (δ' / 5), fun p => he (a p),
    fun p => ⟨isOpen_ball, mem_ball_self (by linarith)⟩, fun z => ?_⟩
  obtain ⟨c, hc⟩ := hδC z (mem_univ z)
  refine ⟨connectedComponentIn (ball c (δ / 4)) c, isPreconnected_connectedComponentIn, ?_, ?_⟩
  · rintro w ⟨y, hyw, hyz⟩ u hu
    refine hc (mem_ball.2 ?_)
    rw [mem_ball] at hyw hyz hu
    linarith [dist_triangle4 u w y z, dist_comm w y]
  · intro p hp
    have hnear : ∀ x ∈ connectedComponentIn (ball c (δ / 4)) c, x ∈ N (ζ p) := fun x hx => by
      refine hζ p (mem_ball.2 ?_)
      have h₁ := mem_ball.1 (connectedComponentIn_subset _ _ hp)
      have h₂ := mem_ball.1 (connectedComponentIn_subset _ _ hx)
      linarith [dist_triangle x c p, dist_comm c p]
    have hK : ∀ q ∈ connectedComponentIn (ball c (δ / 4)) c, ζ p ∈ K (a q) := fun q hq =>
      ((hN (ζ p) q (hnear q hq)) (a q) (ha q).1).1 (ha q).2
    exact ⟨fun x hx => ((hN (ζ p) x (hnear x hx)) (a p) (ha p).1).2.1 (hK p hp), fun q hq x hx =>
      ((hN (ζ p) x (hnear x hx)) (a p) (ha p).1).2.2 (a q) (ha q).1 (hK p hp) (hK q hq)⟩

/-- Signs multiply as residues modulo two add. -/
theorem neg_one_pow_val_add (u v : ZMod 2) :
    (-1 : ℂ) ^ u.val * (-1) ^ v.val = (-1) ^ (u + v).val := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, ZMod.val_add]

/-- Residues modulo two with equal signs are equal. -/
theorem eq_of_neg_one_pow_val {u v : ZMod 2} (h : (-1 : ℂ) ^ u.val = (-1) ^ v.val) : u = v := by
  fin_cases u <;> fin_cases v <;> first | rfl | (simp [ZMod.val] at h; norm_num at h)

/-- **Frame lifts over fine covers with one sign cocycle.** -/
theorem exists_frameLifts (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x)) (o : Orientation (𝓡 4) M) [T2Space M]
    [CompactSpace M] :
    ∃ (W : M → Set M) (sgn : M → M → M → ZMod 2), (∀ p, IsOpen (W p) ∧ p ∈ W p) ∧
      (∀ z a b c d, a ∈ W z → b ∈ W z → c ∈ W z → d ∈ W z →
        sgn b c d - sgn a c d + sgn a b d - sgn a b c = 0) ∧
      ∀ (ι : Type) (pt : ι → M) (O : ι → Set M), (∀ i, IsOpen (O i)) →
        (∀ i, ∃ z, pt i ∈ W z ∧ O i ⊆ W z) →
        ∃ L : FrameLifts g o ι, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k) := by
  classical
  obtain ⟨U, e, D, W, he, hW, hC⟩ := exists_frameSystem g o
  let P : M → M → M → Matrix (Fin 2) (Fin 2) ℂ := fun p q => pairPlus g (e p) (e q) (D p q)
  let N : M → M → M → Matrix (Fin 2) (Fin 2) ℂ := fun p q => pairMinus g (e p) (e q) (D p q)
  let sgn : M → M → M → ZMod 2 := fun p q r => if P p q p * P q r p = P p r p then 0 else 1
  have hmul : ∀ C, IsPreconnected C →
      (∀ p ∈ C, C ⊆ U p ∧ ∀ q ∈ C, ∀ x ∈ C, IsAdmissible g (e p) (e q) (D p q) x) →
      ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, ∀ x ∈ C,
        P p q x * P q r x = (-1 : ℂ) ^ (sgn p q r).val • P p r x ∧
        N p q x * N q r x = (-1 : ℂ) ^ (sgn p q r).val • N p r x := by
    intro C hCc hCa p hp q hq r hr
    have hUp := (hCa p hp).1
    have hUq := (hCa q hq).1
    have hUr := (hCa r hr).1
    refine pair_mul_eq (he p) (he q) (he r) hCc hUp hUq hUr ((hCa p hp).2 q hq)
      ((hCa q hq).2 r hr) ((hCa p hp).2 r hr) hp ?_
    obtain ⟨s, hs, hP, -⟩ := pair_mul_eq_or (he p) (he q) (he r) (hUp hp) (hUq hp) (hUr hp)
      ((hCa p hp).2 q hq p hp) ((hCa q hq).2 r hr p hp) ((hCa p hp).2 r hr p hp)
    change P p q p * P q r p = s • P p r p at hP
    change P p q p * P q r p = _ • P p r p
    by_cases h : P p q p * P q r p = P p r p
    · simp [sgn, h]
    · rcases hs with rfl | rfl
      · exact absurd (hP.trans (one_smul _ _)) h
      · simpa [sgn, h, ZMod.val_one] using hP
  refine ⟨W, sgn, hW, fun z a b c d ha hb hc hd => ?_, fun ι pt O hO hsmall => ?_⟩
  · obtain ⟨C, hCc, hCW, hCa⟩ := hC z
    have hz : W z ⊆ C := hCW z ⟨z, (hW z).2, (hW z).2⟩
    have habc := (hmul C hCc hCa a (hz ha) b (hz hb) c (hz hc) a (hz ha)).1
    have hacd := (hmul C hCc hCa a (hz ha) c (hz hc) d (hz hd) a (hz ha)).1
    have hbcd := (hmul C hCc hCa b (hz hb) c (hz hc) d (hz hd) a (hz ha)).1
    have habd := (hmul C hCc hCa a (hz ha) b (hz hb) d (hz hd) a (hz ha)).1
    have hne : P a d a ≠ 0 := by
      have hl := pair_lift (he a) (he d) ((hCa a (hz ha)).1 (hz ha)) ((hCa d (hz hd)).1 (hz ha))
        ((hCa a (hz ha)).2 d (hz hd) a (hz ha))
      intro h0
      have h1 : (P a d a).det = 1 := hl.1.1.2
      simp [h0] at h1
    have h := Matrix.mul_assoc (P a b a) (P b c a) (P c d a)
    rw [habc, hbcd, Matrix.smul_mul, Matrix.mul_smul, hacd, habd, smul_smul, smul_smul,
      neg_one_pow_val_add, neg_one_pow_val_add] at h
    have h' := eq_of_neg_one_pow_val (smul_left_injective ℂ hne h)
    generalize sgn a b c = u, sgn a c d = v, sgn b c d = w, sgn a b d = r at h' ⊢
    revert u v w r
    decide
  · have hst : ∀ (y : M), ∃ C, IsPreconnected C ∧
        (∀ p ∈ C, C ⊆ U p ∧ ∀ q ∈ C, ∀ x ∈ C, IsAdmissible g (e p) (e q) (D p q) x) ∧
        ∀ i, y ∈ O i → pt i ∈ C ∧ O i ⊆ C := by
      intro y
      obtain ⟨C, hCc, hCW, hCa⟩ := hC y
      refine ⟨C, hCc, hCa, fun i hi => ?_⟩
      obtain ⟨z, hz, hOz⟩ := hsmall i
      have h := hCW z ⟨y, hOz hi, (hW y).2⟩
      exact ⟨h hz, hOz.trans h⟩
    have hpair : ∀ i j, ∀ x ∈ O i ∩ O j,
        x ∈ U (pt i) ∧ x ∈ U (pt j) ∧
          IsAdmissible g (e (pt i)) (e (pt j)) (D (pt i) (pt j)) x := fun i j x hx => by
      obtain ⟨C, -, hCa, hCO⟩ := hst x
      obtain ⟨hi, hOi⟩ := hCO i hx.1
      obtain ⟨hj, hOj⟩ := hCO j hx.2
      exact ⟨(hCa _ hi).1 (hOi hx.1), (hCa _ hj).1 (hOi hx.1), (hCa _ hi).2 _ hj _ (hOi hx.1)⟩
    have hbase : ∀ i, O i ⊆ U (pt i) := fun i x hx => (hpair i i x ⟨hx, hx⟩).1
    refine ⟨{
      baseSet := O
      isOpen_baseSet := hO
      plus := fun i j => P (pt i) (pt j)
      minus := fun i j => N (pt i) (pt j)
      plus_mem := fun i j x hx =>
        (pair_lift (he _) (he _) (hpair i j x hx).1 (hpair i j x hx).2.1 (hpair i j x hx).2.2).1.1
      minus_mem := fun i j x hx =>
        (pair_lift (he _) (he _) (hpair i j x hx).1 (hpair i j x hx).2.1 (hpair i j x hx).2.2).1.2
      contMDiffOn_plus := fun i j a b => (contMDiffOn_pair (he _) (he _)
        (fun x hx => ⟨(hpair i j x hx).1, (hpair i j x hx).2.1⟩)
        (fun x hx => (hpair i j x hx).2.2) a b).1
      contMDiffOn_minus := fun i j a b => (contMDiffOn_pair (he _) (he _)
        (fun x hx => ⟨(hpair i j x hx).1, (hpair i j x hx).2.1⟩)
        (fun x hx => (hpair i j x hx).2.2) a b).2
      sign := fun i j k => sgn (pt i) (pt j) (pt k)
      plus_mul := fun i j k x hx => ?_
      minus_mul := fun i j k x hx => ?_
      clifford := fun i x => frameClifford g (e (pt i)) x
      contMDiffOn_clifford := fun i a b => ((he (pt i)).contMDiffOn_frameClifford a b).mono
        fun p hp => hbase i hp
      clifford_change := fun i j x hx =>
        (pair_lift (he _) (he _) (hpair i j x hx).1 (hpair i j x hx).2.1 (hpair i j x hx).2.2).2
      conjTranspose_clifford_mul := fun i x hx v => (he _).conjTranspose_mul (hbase i hx) v
      det_clifford := fun i x hx v => (he _).det_frameClifford (hbase i hx) v
      clifford_orientation := fun i x hx b hb hp =>
        (he _).clifford_orientation (hbase i hx) hb hp }, rfl, fun i j k _ => rfl⟩
    all_goals
      obtain ⟨C, hCc, hCa, hCO⟩ := hst x
      obtain ⟨hi, hOi⟩ := hCO i hx.1.1
      obtain ⟨hj, -⟩ := hCO j hx.1.2
      obtain ⟨hk, -⟩ := hCO k hx.2
    · exact (hmul C hCc hCa _ hi _ hj _ hk x (hOi hx.1.1)).1
    · exact (hmul C hCc hCa _ hi _ hj _ hk x (hOi hx.1.1)).2

end Manifold.SpincStructureFour.Existence
