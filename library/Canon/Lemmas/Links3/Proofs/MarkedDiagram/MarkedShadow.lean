import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Diagram.MarkedRealization.LevelLift
import Canon.Lemmas.Diagram.MarkedRealization.Shadow
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Reidemeister.PlaneLines
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Corners
import Canon.Other.Proofs.Knot.Surface.Realisation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame

/-!
# Links drawn by marked diagrams and marked shadows

A diagram with marked pairs of corners draws a link in an oriented interval bundle over the surface
when, along every path in the fibre over a vertex, the marks agree with the orientation
(`Canon.MarkedDiagram.IsRealisation`). This file reads that condition in fibre charts: it holds
exactly when the diagram with marked corners is a marked shadow of the curves of the link
(`Diagram.MarkedDiagram.IsMarkedShadow`).

## Main result

* `Published3.Links.MarkedDiagram.isRealisation_iff_isMarkedShadow`
-/

noncomputable section

open Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Published3.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- In a fibre chart two vectors and a vertical one form a positive frame exactly when the
determinant of the shadows of the first two and the height of the third have the same sign. -/
lemma isPositiveFrame_chart_iff (hE : finrank ℝ E = 3) (h : Skein.Fibred.IsFibreChart o p e ψ)
    (q a b : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    Canon.IsPositiveFrame (o.toOther.orient (ψ q)) (fun k =>
      ![Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q a,
        Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q b,
        Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q !₂[0, 0, z]] (Fin.cast hE k)) ↔
      0 < Diagram.planeDet (Reidemeister.shadowL a) (Reidemeister.shadowL b) * z := by
  obtain ⟨hd, hpos⟩ := (Manifold.Orientation.preservesAt_iff_other _ o ψ q).1 (h.preserves q)
  have h1 := hpos fun k => ![a, b, !₂[0, 0, z]] (Fin.cast finrank_euclideanSpace_fin k)
  have h2 : Canon.frameMap (Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q).toLinearMap hd
      (fun k => ![a, b, !₂[0, 0, z]] (Fin.cast finrank_euclideanSpace_fin k)) = fun k =>
      ![Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q a,
        Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q b,
        Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q !₂[0, 0, z]] (Fin.cast hE k) := by
    funext k
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, Fin.cast hE.symm j = k := ⟨Fin.cast hE k, by simp⟩
    fin_cases j <;> rfl
  rw [h2] at h1
  refine h1.symm.trans ?_
  have e1 : (Manifold.Orientation.euclidean 3).toFun q = Canon.euclideanOrientation 3 :=
    congrFun (congrArg Canon.ManifoldOrientation.orient
      (Manifold.Orientation.toOther_euclidean 3)) q
  rw [e1]
  refine (Canon.isPositiveFrame_euclidean_det _).trans (iff_of_eq (congrArg (0 < ·) ?_))
  rw [Matrix.det_fin_three]
  simp [Diagram.planeDet]
  ring

omit [FiniteDimensional ℝ E] in
/-- The velocity of a path in a fibre is vertical in a fibre chart: it is the velocity of the
height. -/
lemma curveVelocity_fibre (h : Skein.Fibred.IsFibreChart o p e ψ) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {x : F} (hx : ∀ u, p (γ u) = x) {s : ℝ} (hs : γ s ∈ range ψ) :
    DifferentiableAt ℝ (fun u => Skein.Fibred.fibreInv ψ (γ u) 2) s ∧
    (Canon.curveVelocity I γ s : E) =
      Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Skein.Fibred.fibreInv ψ (γ s))
        !₂[0, 0, deriv (fun u => Skein.Fibred.fibreInv ψ (γ u) 2) s] := by
  obtain ⟨h1, h2⟩ := h.deriv_chart_shadow hγ.contMDiffAt hs
  set η : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => Skein.Fibred.fibreInv ψ (γ u) with hη
  have hd : DifferentiableAt ℝ η s := h1.differentiableAt (by simp)
  have h3 : HasDerivAt (fun u => η u 2) (deriv η s 2) s :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      s hd.hasDerivAt
  refine ⟨h3.differentiableAt, ?_⟩
  have h4 : deriv η s = !₂[0, 0, deriv (fun u => η u 2) s] := by
    have h5 : Reidemeister.shadowL (deriv η s) = 0 := by
      rw [← h2]
      simp only [hx, deriv_const]
    rw [h3.deriv]
    ext i
    fin_cases i
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h5
    · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h5
    · simp
  have h6 : (fun u => ψ (η u)) =ᶠ[𝓝 s] γ := by
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)]
      with u hu using h.apply_fibreInv hu
  have h7 := mfderiv_comp s (h.contMDiff.mdifferentiableAt (x := η s) (by simp))
    hd.mdifferentiableAt
  rw [show ψ ∘ η = fun u => ψ (η u) from rfl, h6.mfderiv_eq, mfderiv_eq_fderiv] at h7
  refine (DFunLike.congr_fun h7 (1 : ℝ)).trans ?_
  show Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (η s) (fderiv ℝ η s 1) = _
  rw [fderiv_apply_one_eq_deriv, h4]

omit [FiniteDimensional ℝ E] in
/-- The differential of the base chart at the shadow of a point, applied to the shadow of a vector,
gives the shadow in the fibre chart. -/
lemma differential_chart (h : Skein.Fibred.IsFibreChart o p e ψ)
    (hps : Skein.Fibred.IsSectioned I J p sec) (q a : EuclideanSpace ℝ (Fin 3)) :
    Canon.differential J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (p (ψ q)) (Canon.differential I J p (ψ q)
      (Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q a)) = Reidemeister.shadowL a := by
  have he : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (p (ψ q)) :=
    ((h.contMDiffOn_chart hps).contMDiffAt
      (e.open_source.mem_nhds (h.proj_mem_source q))).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt I J p (ψ q) := hps.contMDiff_proj.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp q he (hp.comp q (h.contMDiff.mdifferentiableAt (x := q) (by simp)))
  rw [mfderiv_comp q hp (h.contMDiff.mdifferentiableAt (x := q) (by simp))] at h1
  have h2 : e ∘ p ∘ ψ = Reidemeister.shadowL := funext h.chart_proj
  rw [h2, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
  exact (DFunLike.congr_fun h1 a).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A path in a fibre of an interval bundle that starts at an interior point and does not stop
between its ends stays in the interior. -/
lemma isInteriorPoint_fibre (hps : Manifold.IsIBundleWithZeroSection I J p sec) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {x : F} (hx : ∀ u, p (γ u) = x) (h0 : I.IsInteriorPoint (γ 0))
    {s : ℝ} (hs : (Canon.curveVelocity I γ s : E) ≠ 0) : I.IsInteriorPoint (γ s) := by
  obtain ⟨T, hb, hT, hTs, -⟩ := hps x
  have hsrc : ∀ u, γ u ∈ T.source := fun u => T.mem_source.2 ((hx u).symm ▸ hb)
  rw [Skein.Fibred.isInteriorPoint_iff_of_trivialization hT hTs (hsrc _)] at h0 ⊢
  refine ⟨by simpa only [hx] using h0.1, ?_⟩
  by_contra hend
  have hT' : ∀ u, ContMDiffAt I (J.prod (𝓡∂ 1)) ∞ T (γ u) := fun u =>
    hT.contMDiffAt (T.open_source.mem_nhds (hsrc u))
  let f : ℝ → unitInterval := fun u => (T (γ u)).2
  have hf : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ f := fun u => contMDiffAt_snd.comp u ((hT' u).comp u (hγ u))
  let g : ℝ → ℝ := fun u => f u
  -- the height is extremal at `s`
  have hext : IsLocalExtr g s := by
    rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc (f s).2 with h | h | h
    · exact Or.inl (Eventually.of_forall fun u => h.le.trans (f u).2.1)
    · exact Or.inr (Eventually.of_forall fun u => (f u).2.2.trans h.ge)
    · exact absurd h hend
  have hval : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : unitInterval → ℝ) := contMDiff_subtypeVal_Icc
  have h1 := mfderiv_comp s (hval.mdifferentiableAt (x := f s) (by simp))
    (hf.mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ) (𝓡∂ 1) f s (1 : ℝ) = 0 := by
    refine (Canon.ManifoldOrientation.bijective_differential_Icc_val (f s)).1 ?_
    refine (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans ?_
    rw [show (Subtype.val : unitInterval → ℝ) ∘ f = g from rfl, mfderiv_eq_fderiv]
    refine (fderiv_apply_one_eq_deriv (f := g)).trans (hext.deriv_eq_zero.trans ?_)
    exact (map_zero _).symm
  have hloc : IsLocalDiffeomorphAt I (J.prod (𝓡∂ 1)) ∞ T (γ s) :=
    ⟨{ toPartialEquiv := T.toPartialEquiv
       open_source := T.open_source
       open_target := T.open_target
       contMDiffOn_toFun := hT
       contMDiffOn_invFun := hTs }, hsrc s, fun _ _ => rfl⟩
  refine hs ((hloc.mfderivToContinuousLinearEquiv (by simp)).injective ?_)
  have h3 := mfderiv_comp s ((hT' s).mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun h3 (1 : ℝ)).symm.trans ?_
  have h4 : T ∘ γ = fun u => (x, f u) :=
    funext fun u => Prod.ext ((T.coe_fst (hsrc u)).trans (hx u)) rfl
  rw [h4, mfderiv_prodMk mdifferentiableAt_const (hf.mdifferentiableAt (by simp)), mfderiv_const]
  refine Eq.trans ?_ (map_zero _).symm
  exact Prod.ext rfl h2

/-- A path in a fibre over the domain of a fibre chart, with lifts of two vectors of the surface,
makes a positive frame exactly when the determinant of the two vectors in the chart has the sign of
the velocity of the height. -/
lemma isPositiveFrame_fibre (hE : finrank ℝ E = 3) (h : Skein.Fibred.IsFibreChart o p e ψ)
    (hps : Skein.Fibred.IsSectioned I J p sec) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) {x : F}
    (hx : ∀ u, p (γ u) = x) {s : ℝ} (hs : γ s ∈ range ψ) {za zb : E} {va vb : E'}
    (ha : Canon.differential I J p (γ s) za = va) (hb : Canon.differential I J p (γ s) zb = vb) :
    Canon.IsPositiveFrame (o.toOther.orient (γ s))
      (fun k => ![za, zb, (Canon.curveVelocity I γ s : E)] (Fin.cast hE k)) ↔
      0 < Diagram.planeDet (Canon.differential J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x va)
        (Canon.differential J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x vb) *
          deriv (fun u => Skein.Fibred.fibreInv ψ (γ u) 2) s := by
  rw [(curveVelocity_fibre h hγ hx hs).2]
  subst ha hb
  rw [← hx s]
  generalize deriv (fun u => Skein.Fibred.fibreInv ψ (γ u) 2) s = z
  generalize γ s = y at hs ⊢
  obtain ⟨q, rfl⟩ := hs
  rw [h.fibreInv_apply]
  have hbij : Bijective (Canon.differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q) :=
    ((Manifold.Orientation.preservesAt_iff_other _ o ψ q).1 (h.preserves q)).bijective
  obtain ⟨a, rfl⟩ := hbij.2 za
  obtain ⟨b, rfl⟩ := hbij.2 zb
  rw [differential_chart h hps, differential_chart h hps]
  exact isPositiveFrame_chart_iff hE h q a b z

/-- A function whose derivative vanishes nowhere between two points changes between them in the
sense of each of its derivatives. -/
lemma deriv_mul_sub_pos {h : ℝ → ℝ} (hd : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ h u)
    (hne : ∀ u ∈ Ioo (0 : ℝ) 1, deriv h u ≠ 0) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < deriv h s * (h 1 - h 0) := by
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope h zero_lt_one
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    fun u hu => (hd u (Ioo_subset_Icc_self hu)).differentiableWithinAt
  rw [sub_zero, div_one] at hc'
  rw [← hc']
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (0 : ℝ) 1)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).hasDerivAt.hasDerivWithinAt) hne with h1 | h1
  · exact mul_pos_of_neg_of_neg (h1 s hs) (h1 c hc)
  · exact mul_pos (h1 s hs) (h1 c hc)

variable [IsManifold J ∞ F] [T2Space F] {n : ℕ}

/-- The velocities of a marked diagram with circles of length one, read in a chart. -/
lemma differential_velocity (D : Diagram.MarkedDiagram J F n)
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source) (i : Fin n) {t : ℝ}
    (ht : D i (angle t) ∈ e.source) :
    Canon.differential J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (D i (angle t))
      (Canon.curveVelocity J ((toPair D).curve i) t) =
      (2 * Real.pi) • deriv (fun u => e (D i u)) (angle t) := by
  rw [D.deriv_chart_eq he i ht]
  refine (congrArg (Canon.differential J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (D i (angle t)))
    (curveVelocity_comp_angle (D.contMDiff i) t)).trans ?_
  exact map_smul _ _ _

/-- **The rule at a vertex.**  Along a path in the fibre over a vertex, from one branch to another,
the marked pair of corners agrees with the orientation exactly when the marked corner makes the
higher branch the upper one in a fibre chart. -/
lemma isMarked_iff_isPositiveFrame_iff (hE : finrank ℝ E = 3) (D : Diagram.MarkedDiagram J F n)
    (h : Skein.Fibred.IsFibreChart o p e ψ) (hps : Skein.Fibred.IsSectioned I J p sec)
    {a b : Fin n × ℝ} (hd : (toPair D).IsDouble a b) (hsrc : D a.1 (angle a.2) ∈ e.source)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hx : ∀ u, p (γ u) = D a.1 (angle a.2))
    (hne : ∀ u ∈ Ioo (0 : ℝ) 1, (Canon.curveVelocity I γ u : E) ≠ 0)
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ range ψ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {za zb : E}
    (ha : Canon.differential I J p (γ s) za = Canon.curveVelocity J ((toPair D).curve a.1) a.2)
    (hb : Canon.differential I J p (γ s) zb = Canon.curveVelocity J ((toPair D).curve b.1) b.2) :
    ((toPair D).IsMarked a b ↔ Canon.IsPositiveFrame (o.toOther.orient (γ s))
      (fun k => ![za, zb, (Canon.curveVelocity I γ s : E)] (Fin.cast hE k))) ↔
      0 < Diagram.planeDet (D.markedDir e a.1 (angle a.2)) (D.markedDir e b.1 (angle b.2)) *
        (Skein.Fibred.chartHeight ψ (γ 1) - Skein.Fibred.chartHeight ψ (γ 0)) := by
  classical
  have he := h.contMDiffOn_chart hps
  have he' := (h.isDiscChart hps).2.1
  have hab : D a.1 (angle a.2) = D b.1 (angle b.2) := hd.1
  have hne' : ¬ Diagram.SameParam a.1 b.1 (angle a.2) (angle b.2) := mt sameParam_angle.1 hd.2
  let f : ℝ → ℝ := fun u => Skein.Fibred.fibreInv ψ (γ u) 2
  have hf : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f u := fun u hu =>
    (curveVelocity_fibre h hγ hx (hr u hu)).1
  have hf' : ∀ u ∈ Ioo (0 : ℝ) 1, deriv f u ≠ 0 := fun u hu h0 => by
    refine hne u hu ((curveVelocity_fibre h hγ hx (hr u (Ioo_subset_Icc_self hu))).2.trans ?_)
    rw [show deriv (fun u => Skein.Fibred.fibreInv ψ (γ u) 2) u = 0 from h0,
      show (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 by ext i; fin_cases i <;> simp, map_zero]
    rfl
  have hmono := deriv_mul_sub_pos hf hf' hs
  have h1 : Canon.differential J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (D a.1 (angle a.2))
      (Canon.curveVelocity J ((toPair D).curve b.1) b.2) =
      (2 * Real.pi) • deriv (fun u => e (D b.1 u)) (angle b.2) := by
    rw [hab]
    exact differential_velocity D he b.1 (hab ▸ hsrc)
  rw [isPositiveFrame_fibre hE h hps hγ hx (hr s (Ioo_subset_Icc_self hs)) ha hb,
    differential_velocity D he a.1 hsrc, h1, h.chartHeight_eq (hr 1 (by simp)),
    h.chartHeight_eq (hr 0 (by simp)), toPair_isMarked_iff, and_iff_right ⟨hab, hd.2⟩]
  have h2 := Diagram.planeDet_ne_zero_of_linearIndependent
    (D.linearIndependent_deriv_chart he he' hab hne' hsrc)
  simp only [Diagram.MarkedDiagram.markedDir, Diagram.MarkedDiagram.aheadSign,
    Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right]
  generalize Diagram.planeDet (deriv (fun u => e (D a.1 u)) (angle a.2))
    (deriv (fun u => e (D b.1 u)) (angle b.2)) = X at h2 ⊢
  have h4 : 0 < 2 * Real.pi * (2 * Real.pi * X) * deriv f s ↔ 0 < X * (f 1 - f 0) := by
    refine pos_iff_pos_of_mul_pos ?_
    have := mul_pos (mul_pos (pow_pos Real.two_pi_pos 2) (pow_two_pos_of_ne_zero h2)) hmono
    linarith
  have h5 : X * (f 1 - f 0) ≠ 0 := mul_ne_zero h2 fun h0 => by simp [h0] at hmono
  have h6 : 0 < -1 * X * (f 1 - f 0) ↔ ¬ 0 < X * (f 1 - f 0) :=
    ⟨fun h => by linarith, fun h => by linarith [lt_of_le_of_ne (not_lt.1 h) h5]⟩
  change (_ ↔ 0 < 2 * Real.pi * (2 * Real.pi * X) * deriv f s) ↔ 0 < _ * (f 1 - f 0)
  rw [h4]
  have h7 : -1 * (-1 * X) = X := by ring
  by_cases hA : D.IsAhead a.1 (angle a.2) <;> by_cases hB : D.IsAhead b.1 (angle b.2) <;>
    simp only [hA, hB, if_true, if_false, true_iff, false_iff, iff_true, iff_false,
      not_true_eq_false, one_mul, h6, h7]

omit [FiniteDimensional ℝ E] in
/-- The curves of a link of bands are smooth. -/
lemma contMDiff_curve (L : Canon.BandLink I M) (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ) I ∞ (L.curve i) :=
  (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp (L.isBandFamily.smooth i)

omit [FiniteDimensional ℝ E] in
/-- The curves of a link of bands, with circles of length `2π`, meet only at equal points of the
circles. -/
lemma sameParam_of_curve_eq (L : Canon.BandLink I M) (ε : Fin n ≃ Fin L.numComponents)
    {k l : Fin n} {u v : ℝ} (h : L.curve (ε k) (turn u) = L.curve (ε l) (turn v)) :
    Diagram.SameParam k l u v := by
  obtain ⟨h1, m, hm⟩ := L.isBandFamily.injective _ _ _ _ h
  simpa only [angle_turn] using sameParam_angle.2
    (show Canon.SameParam (k, turn u) (l, turn v) from ⟨ε.injective h1, m, hm⟩)

/-- **Drawn links and marked shadows.**  A link of bands with vertical band vectors is drawn by a
marked diagram with marked pairs of corners exactly when the diagram with marked corners is a marked
shadow of its curves. -/
theorem isRealisation_iff_isMarkedShadow (hE : finrank ℝ E = 3) (hE' : finrank ℝ E' = 2)
    (hps : Manifold.IsIBundleWithZeroSection I J p sec) (D : Diagram.MarkedDiagram J F n)
    (L : Canon.BandLink I M) (hint : ∀ i t, I.IsInteriorPoint (L.curve i t))
    (hvert : ∀ i t, Canon.differential I J p (L.curve i t) (L.band i t).2 = 0)
    (ε : Fin n ≃ Fin L.numComponents) :
    (toPair D).IsRealisation hE o.toOther p L ε ↔
      D.IsMarkedShadow o p fun i s => L.curve (ε i) (turn s) := by
  have hfib := Skein.Fibred.isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hsec := hps.isSectioned
  constructor
  · rintro ⟨h1, -, h3⟩
    have hproj : ∀ k u, p (L.curve (ε k) (turn u)) = D k u := fun k u =>
      (h1 k (turn u)).trans (congrArg (D k) (angle_turn u))
    refine Diagram.MarkedDiagram.isMarkedShadow_of_forall_exists_chart
      (fun k => (contMDiff_curve L _).comp contMDiff_turn) (fun k u => hint _ _) hproj
      fun i j s t hst hne => ?_
    obtain ⟨s, rfl⟩ : ∃ s', angle s' = s := ⟨turn s, angle_turn s⟩
    obtain ⟨t, rfl⟩ : ∃ t', angle t' = t := ⟨turn t, angle_turn t⟩
    have hd : (toPair D).IsDouble (i, s) (j, t) := ⟨hst, mt sameParam_angle.2 hne⟩
    obtain ⟨e, ψ, hfc, hsrc⟩ := hfib _ (hint (ε i) (turn (angle s)))
    rw [hproj] at hsrc
    refine ⟨e, ψ, hfc, hsrc, ?_⟩
    -- the straight path in the fibre from one branch to the other
    obtain ⟨q, hq⟩ := hfc.mem_range _ (hint (ε i) (turn (angle s))) (by rwa [hproj])
    obtain ⟨q', hq'⟩ := hfc.mem_range _ (hint (ε j) (turn (angle t))) (by rwa [hproj, ← hst])
    have hqq : Reidemeister.shadowL q = Reidemeister.shadowL q' := by
      rw [← hfc.chart_proj, ← hfc.chart_proj, hq, hq', hproj, hproj, hst]
    let Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => q' + u • (q - q')
    have hΓ : ContDiff ℝ ∞ Γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hΓd : ∀ u, HasDerivAt Γ (q - q') u := fun u =>
      (((hasDerivAt_id u).smul_const (q - q')).const_add q').congr_deriv (one_smul ℝ _)
    have hx : ∀ u, p (ψ (Γ u)) = D i (angle s) := fun u => by
      have h4 : Reidemeister.shadowL (Γ u) = Reidemeister.shadowL q := by
        simp only [Γ, map_add, map_smul, map_sub, hqq, sub_self, smul_zero, add_zero]
      refine e.injOn (hfc.proj_mem_source _) hsrc ?_
      rw [hfc.chart_proj, h4, ← hfc.chart_proj, hq, hproj]
    have hne' : q - q' ≠ 0 := fun h0 => hne
      (sameParam_of_curve_eq L ε (by rw [← hq, ← hq', sub_eq_zero.1 h0]))
    have hvel : ∀ u, (Canon.curveVelocity I (fun u => ψ (Γ u)) u : E) ≠ 0 := fun u h0 => by
      have h4 := (hfc.injective_mfderiv_comp_iff (hΓd u).differentiableAt).2
        (by rw [(hΓd u).deriv]; exact hne')
      have h5 : (1 : ℝ) = 0 := h4 (h0.trans (map_zero _).symm)
      exact one_ne_zero h5
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨T, hT, hTs, hTs', -⟩ := hps (p (ψ (Γ (1 / 2))))
    have hsurj := Skein.Fibred.surjective_mfderiv_proj_of_trivialization hTs hTs'
      (T.mem_source.2 hT) (hfc.isInteriorPoint _)
    obtain ⟨za, ha⟩ := hsurj (Canon.curveVelocity J ((toPair D).curve i) s : E')
    obtain ⟨zb, hb⟩ := hsurj (Canon.curveVelocity J ((toPair D).curve j) t : E')
    have e0 : ψ (Γ 0) = L.curve (ε j) t := by
      rw [turn_angle] at hq'
      simp [Γ, hq']
    have e1 : ψ (Γ 1) = L.curve (ε i) s := by
      rw [turn_angle] at hq
      simp [Γ, hq]
    have key := (isMarked_iff_isPositiveFrame_iff hE D hfc hsec hd hsrc
      (hfc.contMDiff.comp hΓ.contMDiff) hx (fun u _ => hvel u) (fun u _ => mem_range_self _) hhalf
      ha hb).1 (h3 (i, s) (j, t) hd (fun u => ψ (Γ u)) (hfc.contMDiff.comp hΓ.contMDiff) hx
        (fun u _ => hvel u) e0 e1 _ hhalf za zb ha hb)
    simp only [turn_angle]
    rw [← e0, ← e1]
    exact key
  · intro h
    refine ⟨fun i t => ?_, fun i t => hvert _ _,
      fun a b hd γ hγ hx hne h0 h1 s hs za zb ha hb => ?_⟩
    · have := h.1 i (angle t)
      simp only [turn_angle] at this
      exact this
    have h0' : I.IsInteriorPoint (γ 0) := h0 ▸ hint _ _
    have h1' : I.IsInteriorPoint (γ 1) := h1 ▸ hint _ _
    obtain ⟨e, ψ, hfc, hsrc⟩ := hfib _ h0'
    have hx' : ∀ u, p (γ u) = D a.1 (angle a.2) := hx
    rw [hx'] at hsrc
    have hr : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ range ψ := by
      intro u hu
      refine hfc.mem_range _ ?_ (by rwa [hx'])
      rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu
      · exact h0'
      · exact h1'
      · exact isInteriorPoint_fibre hps hγ hx' h0' (hne u hu)
    refine (isMarked_iff_isPositiveFrame_iff hE D hfc hsec hd hsrc hγ hx' hne hr hs ha hb).2 ?_
    have key := h.planeDet_mul_chartHeight_sub_pos (fun k u => hint _ _)
      (fun _ _ _ _ => sameParam_of_curve_eq L ε) hfc hd.1
      (mt sameParam_angle.1 hd.2) hsrc
    simp only [turn_angle] at key
    rw [h0, h1]
    exact key

end Published3.Links.MarkedDiagram
