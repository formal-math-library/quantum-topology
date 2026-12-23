/-
Gauge fixings by image charges on the pieces of a gluing.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.GaugeFixing
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamImmersion

/-!
# Image charges on the pieces of a gluing

A piece of a glued manifold is immersed through its folding map by an immersion of the glued
manifold that is `es + t ν` near the seam.  There the image of a point is `es - t ν`; at the other
components of the boundary any reflected map serves.  Such a map gives a gauge fixing by image
charges with representatives constant along a collar.

## Main results

* `QuantisationTheory.BVBFV.isReflectedPair_of_reflection`: a reflected map gives image charges.
* `QuantisationTheory.BVBFV.exists_pieceImageMap`: the image map of a piece.
* `QuantisationTheory.BVBFV.exists_boundaryRetraction_extending`: collars with given germs.
* `QuantisationTheory.BVBFV.exists_pieceGaugeFixing`: the gauge fixing of a piece.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Manifold BVBFV
open FieldTheoryResults.BVBFV (IsReflectedPair exists_reflectedMap eq_and_apply_zero_eq_zero_of_reflection)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {Q P : PolarisedManifold n} {N : ℕ}

/-- A map with the boundary values of an immersion and its differential there after a reflection
in the boundary gives image charges in both orders. -/
theorem isReflectedPair_of_reflection (B : AngularForm.Data (𝓡∂ (n + 1)) Q.M N)
    {er : Q.M → EuclideanSpace ℝ (Fin N)}
    (h : ∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint z → er z = B.e z ∧
      ∃ μ : EuclideanSpace ℝ (Fin (n + 1)), μ 0 = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        mvfderiv (𝓡∂ (n + 1)) er z v = mvfderiv (𝓡∂ (n + 1)) B.e z (v - (2 * v 0) • μ)) :
    IsReflectedPair B er B.e ∧ IsReflectedPair B B.e er := by
  have key : ∀ z (a b : EuclideanSpace ℝ (Fin (n + 1))),
      B.proj z (mvfderiv (𝓡∂ (n + 1)) B.e z a - mvfderiv (𝓡∂ (n + 1)) B.e z b) = 0 → a = b :=
    fun z a b hab => by
      refine B.injective_mfderiv z (sub_eq_zero.1 ?_)
      rwa [show mvfderiv (𝓡∂ (n + 1)) B.e z a - mvfderiv (𝓡∂ (n + 1)) B.e z b =
        AngularForm.derivAt (𝓡∂ (n + 1)) B.e z (a - b) from
          (map_sub (AngularForm.derivAt (𝓡∂ (n + 1)) B.e z) a b).symm, B.proj_mfderiv,
        map_sub] at hab
  refine ⟨⟨fun z hz => (h z hz).1, fun z hz v w hv hw h0 => ?_⟩,
    fun z hz => (h z hz).1.symm, fun z hz v w hv hw h0 => ?_⟩
  · obtain ⟨-, μ, hμ, hd⟩ := h z hz
    rw [hd] at h0
    exact eq_and_apply_zero_eq_zero_of_reflection hμ hv hw (key z _ _ h0).symm
  · obtain ⟨-, μ, hμ, hd⟩ := h z hz
    rw [hd] at h0
    obtain ⟨rfl, hw0⟩ := eq_and_apply_zero_eq_zero_of_reflection hμ hw hv (key z _ _ h0)
    exact ⟨rfl, hw0⟩

variable {A : AngularForm.Data (𝓡∂ (n + 1)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {W : Set P.M}
  (hW : SeamRegularisation.IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
  {f : Q.M → P.M} (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
  (hfd : ∀ x, Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x)) {K : Set Q.N} (hK : IsClopen K)
  (hKW : ∀ z ∈ K, f (Q.incl z) ∈ W ∧ t (f (Q.incl z)) = 0)

include hW heW hf hfd hK hKW in
/-- **The image map of a piece.**  It is `es - t ν` near the part at the seam, and at every
boundary point a reflection of the immersion. -/
theorem exists_pieceImageMap :
    ∃ er : Q.M → EuclideanSpace ℝ (Fin N),
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ er ∧
      (∀ z ∈ K, er =ᶠ[𝓝 (Q.incl z)] fun y => es (f y) - t (f y) • ν) ∧
      ∀ z, (𝓡∂ (n + 1)).IsBoundaryPoint z → er z = A.e (f z) ∧
        ∃ μ : EuclideanSpace ℝ (Fin (n + 1)), μ 0 = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
          mvfderiv (𝓡∂ (n + 1)) er z v =
            mvfderiv (𝓡∂ (n + 1)) (A.e ∘ f) z (v - (2 * v 0) • μ) := by
  set I := 𝓡∂ (n + 1)
  obtain ⟨e', he's, he'b, he'd⟩ := exists_reflectedMap (A.contMDiff_e.comp hf)
  have hcl : ∀ S : Set Q.N, IsClosed S → IsClosed (Q.incl '' S) := fun S hS =>
    (hS.isCompact.image Q.smooth_incl.continuous).isClosed
  have hdisj : Disjoint (Q.incl '' K) (Q.incl '' Kᶜ) :=
    (disjoint_image_iff (injective_incl Q)).2 disjoint_compl_right
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞))
    (hcl _ hK.compl.isClosed) (hcl _ hK.isClosed) hdisj.symm
  set es' : Q.M → (EuclideanSpace ℝ (Fin N)) := es ∘ f
  set τ : Q.M → ℝ := t ∘ f
  have hess : ContMDiff I 𝓘(ℝ, (EuclideanSpace ℝ (Fin N))) ∞ es' := hW.contMDiff_horizontal.comp hf
  have hτs : ContMDiff I 𝓘(ℝ) ∞ τ := hW.contMDiff_height.comp hf
  set sv : Q.M → (EuclideanSpace ℝ (Fin N)) := fun y => es' y - τ y • ν
  have hsv : ContMDiff I 𝓘(ℝ, (EuclideanSpace ℝ (Fin N))) ∞ sv := hess.sub (hτs.smul
      contMDiff_const)
  set er : Q.M → (EuclideanSpace ℝ (Fin N)) := fun y => ψ y • sv y + (1 - ψ y) • e' y
  have hnK : ∀ z ∈ K, er =ᶠ[𝓝 (Q.incl z)] sv := fun z hz => by
    filter_upwards [hψ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem Q.incl hz))] with y hy
    simp [er, hy]
  refine ⟨er, (ψ.contMDiff.smul hsv).add ((contMDiff_const.sub ψ.contMDiff).smul he's), hnK,
    fun z hz => ?_⟩
  obtain ⟨w, rfl⟩ : z ∈ range Q.incl := by rw [Q.isBoundary.2.2.1]; exact hz
  by_cases hwK : w ∈ K
  · obtain ⟨hfW, ht0⟩ := hKW w hwK
    have hfn : f ⁻¹' W ∈ 𝓝 (Q.incl w) :=
      hf.continuous.continuousAt.preimage_mem_nhds (hW.isOpen.mem_nhds hfW)
    have hval : er (Q.incl w) = A.e (f (Q.incl w)) := by
      rw [(hnK w hwK).self_of_nhds, heW _ hfW]
      show es (f (Q.incl w)) - t (f (Q.incl w)) • ν = _
      rw [ht0, zero_smul, sub_zero, add_zero]
    have hτ0 : ∀ᶠ y in 𝓝 (Q.incl w), I.IsBoundaryPoint y → τ y = 0 := by
      filter_upwards [(hcl _ hK.compl.isClosed).isOpen_compl.mem_nhds
        (disjoint_left.1 hdisj (mem_image_of_mem Q.incl hwK))] with y hy hyb
      obtain ⟨z, rfl⟩ : y ∈ range Q.incl := by rw [Q.isBoundary.2.2.1]; exact hyb
      exact (hKW z (by_contra fun h => hy (mem_image_of_mem Q.incl h))).2
    set z := Q.incl w
    have hτv := mvfderiv_eq_smul_of_eq_zero_on_boundary (isBoundaryPoint_incl Q w)
      (hτs.mdifferentiableAt (by simp)) hτ0
    have hAv : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), mvfderiv I (A.e ∘ f) z v =
        mvfderiv I es' z v + mvfderiv I τ z v • ν := fun v => by
      have hev : A.e ∘ f =ᶠ[𝓝 z] es' + fun y => τ y • ν :=
        eventually_of_mem hfn fun y hy => heW _ hy
      simp only [mvfderiv]
      rw [hev.mfderiv_eq]
      refine (DFunLike.congr_fun (mvfderiv_add (I := I) (hess.mdifferentiableAt (by simp))
        ((hτs.smul contMDiff_const).mdifferentiableAt (by simp))) v).trans ?_
      refine congrArg (fun b : (EuclideanSpace ℝ (Fin N)) => mvfderiv I es' z v + b) ?_
      refine (DFunLike.congr_fun (mvfderiv_smul (hτs.mdifferentiableAt (by simp))
        (mdifferentiableAt_const (c := ν))) v).trans ?_
      rw [mvfderiv_const]
      simp
      rfl
    have hort : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), ⟪ν, mvfderiv I es' z v⟫ = 0 := fun v => by
      have hev : (innerSL ℝ ν) ∘ es' =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        eventually_of_mem hfn fun y hy => hW.inner_horizontal _ hy
      have h1 := mfderiv_comp z ((innerSL ℝ ν).contMDiff.mdifferentiableAt (n := ∞) (by simp))
        (hess.mdifferentiableAt (by simp))
      rw [hev.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
      exact (DFunLike.congr_fun h1 v).symm
    obtain ⟨u, hu⟩ := hW.mem_range (f z) hfW
    obtain ⟨u', hu'⟩ : ∃ u' : EuclideanSpace ℝ (Fin (n + 1)), mfderiv I I f z u' = u :=
      (hfd z).2 u
    set Dz : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      mvfderiv I (A.e ∘ f) z with hDz
    have hνu : Dz u' = ν := by
      refine (DFunLike.congr_fun (mfderiv_comp z (A.contMDiff_e.mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp))) u').trans ?_
      show AngularForm.derivAt I A.e (f z) (mfderiv I I f z u') = ν
      rw [hu']
      exact hu
    have hτu : mvfderiv I τ z u' = 1 := by
      have h1 : ⟪ν, mvfderiv I es' z u' + mvfderiv I τ z u' • ν⟫ = ⟪ν, ν⟫ :=
        congrArg (fun a => ⟪ν, a⟫) ((hAv u').symm.trans hνu)
      rw [inner_add_right, hort u', zero_add, inner_smul_right, real_inner_self_eq_norm_sq,
        hW.norm_normal] at h1
      simpa using h1
    set c := mvfderiv I τ z (EuclideanSpace.single 0 1)
    have hc : u' 0 * c = 1 := (hτv u').symm.trans hτu
    refine ⟨hval, c • u', ?_, fun v => ?_⟩
    · show c * u' 0 = 1
      rw [mul_comm, hc]
    · have h1 : mvfderiv I er z v = mvfderiv I es' z v - mvfderiv I τ z v • ν := by
        simp only [mvfderiv]
        rw [(hnK w hwK).mfderiv_eq]
        refine (DFunLike.congr_fun (mvfderiv_sub (I := I) (hess.mdifferentiableAt (by simp))
          ((hτs.smul contMDiff_const).mdifferentiableAt (by simp))) v).trans ?_
        refine congrArg (fun b : EuclideanSpace ℝ (Fin N) => mvfderiv I es' z v - b) ?_
        refine (DFunLike.congr_fun (mvfderiv_smul (hτs.mdifferentiableAt (by simp))
          (mdifferentiableAt_const (c := ν))) v).trans ?_
        rw [mvfderiv_const]
        simp
        rfl
      refine h1.trans ?_
      show _ = Dz (v - (2 * v 0) • c • u')
      have hv : Dz v = mvfderiv I es' z v + mvfderiv I τ z v • ν := hAv v
      rw [map_sub, map_smul, map_smul, hνu, hv, hτv v, smul_eq_mul]
      module
  · have hev : er =ᶠ[𝓝 (Q.incl w)] e' := by
      filter_upwards [hψ0.filter_mono (nhds_le_nhdsSet (mem_image_of_mem Q.incl hwK))] with y hy
      simp [er, hy]
    refine ⟨hev.self_of_nhds.trans (he'b _ hz), ?_⟩
    obtain ⟨μ, hμ, hd⟩ := he'd _ hz
    refine ⟨μ, hμ, fun v => ?_⟩
    rw [show mvfderiv I er (Q.incl w) = mvfderiv I e' (Q.incl w) by
      simp only [mvfderiv, hev.mfderiv_eq]; rfl]
    exact hd v

omit hW heW in
/-- The data pulled back by a local diffeomorphism, with the orientation of its source. -/
theorem exists_pullbackData (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hfd : ∀ x, Bijective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x)) :
    ∃ B : AngularForm.Data (𝓡∂ (n + 1)) Q.M N,
      B.e = A.e ∘ f ∧ B.s = A.s ∘ f ∧ B.g = A.g ∧ B.orientation = Q.orientation :=
  ⟨{ e := A.e ∘ f, s := A.s ∘ f
     contMDiff_e := A.contMDiff_e.comp hf, contMDiff_s := A.contMDiff_s.comp hf
     injective_mfderiv := fun y => by
       rw [mfderiv_comp y (A.contMDiff_e.mdifferentiableAt (by simp))
         (hf.mdifferentiableAt (by simp))]
       exact (A.injective_mfderiv (f y)).comp (hfd y).1
     orientation := Q.orientation, g := A.g, contDiff_g := A.contDiff_g, ε := A.ε
     support_g := A.support_g, integral_g := A.integral_g }, rfl, rfl, rfl, rfl⟩

/-- The boundary of a polarised manifold is a retract of an open set around it. -/
theorem exists_boundaryRetraction (Q : PolarisedManifold n) :
    ∃ (r : Q.M → Q.M) (U : Set Q.M), IsOpen U ∧
      (∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U) ∧
      (∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r x) ∧
      (∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (r x)) ∧
      ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → r y = y := by
  have hb : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ range Q.incl := fun y hy => by
    rw [Q.isBoundary.2.2.1]; exact hy
  rcases isEmpty_or_nonempty Q.N with hN | hN
  · exact ⟨id, ∅, isOpen_empty, fun y hy => (hN.false (hb y hy).choose).elim, by simp, by simp,
      fun y _ => rfl⟩
  obtain ⟨U, p, hU, hbU, hp, hpe⟩ := Manifold.exists_retraction_of_injective_immersion
    Q.smooth_incl (injective_incl Q) Q.isBoundary.2.2.2.1
  refine ⟨Q.incl ∘ p, U, hU, fun y hy => hbU (hb y hy),
    fun x hx => (Q.smooth_incl _).comp x (hp.contMDiffAt (hU.mem_nhds hx)),
    fun x _ => isBoundaryPoint_incl Q (p x), fun y hy => ?_⟩
  obtain ⟨w, rfl⟩ := hb y hy
  exact congrArg Q.incl (hpe w)

omit hW heW in
/-- A retraction given near some components of the boundary extends to one near all of it. -/
theorem exists_boundaryRetraction_extending (Q : PolarisedManifold n) {K : Set Q.N}
    (hK : IsClopen K) {O : Set Q.M} (hO : IsOpen O) (hKO : Q.incl '' K ⊆ O) {q : Q.M → Q.M}
    (hq : ∀ x ∈ O, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ q x)
    (hqb : ∀ x ∈ O, (𝓡∂ (n + 1)).IsBoundaryPoint (q x))
    (hqf : ∀ z ∈ K, q (Q.incl z) = Q.incl z) :
    ∃ (r : Q.M → Q.M) (U : Set Q.M), IsOpen U ∧
      (∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U) ∧
      (∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r x) ∧
      (∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (r x)) ∧
      (∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → r y = y) ∧
      ∀ z ∈ K, r =ᶠ[𝓝 (Q.incl z)] q := by
  classical
  obtain ⟨r₀, U₀, hU₀, hbU₀, hr₀, hrb₀, hfix₀⟩ := exists_boundaryRetraction Q
  have hcl : ∀ S : Set Q.N, IsClosed S → IsClosed (Q.incl '' S) := fun S hS =>
    (hS.isCompact.image Q.smooth_incl.continuous).isClosed
  obtain ⟨OA, OB, hOA, hOB, hKA, hKB, hd⟩ := normal_separation (hcl K hK.isClosed)
    (hcl Kᶜ hK.compl.isClosed) ((disjoint_image_iff (injective_incl Q)).2 disjoint_compl_right)
  refine ⟨fun y => if y ∈ OA then q y else r₀ y, (OA ∩ O) ∪ (OB ∩ U₀),
    (hOA.inter hO).union (hOB.inter hU₀), fun y hy => ?_, fun x hx => ?_, fun x hx => ?_,
    fun y hy => ?_, fun z hz => ?_⟩
  · obtain ⟨z, rfl⟩ : y ∈ range Q.incl := by rw [Q.isBoundary.2.2.1]; exact hy
    by_cases hz : z ∈ K
    · exact Or.inl ⟨hKA ⟨z, hz, rfl⟩, hKO ⟨z, hz, rfl⟩⟩
    · exact Or.inr ⟨hKB ⟨z, hz, rfl⟩, hbU₀ _ hy⟩
  · rcases hx with ⟨hA, hx⟩ | ⟨hB, hx⟩
    · exact (hq x hx).congr_of_eventuallyEq
        (eventually_of_mem (hOA.mem_nhds hA) fun y hy => if_pos hy)
    · exact (hr₀ x hx).congr_of_eventuallyEq
        (eventually_of_mem (hOB.mem_nhds hB) fun y hy => if_neg (disjoint_right.1 hd hy))
  · rcases hx with ⟨hA, hx⟩ | ⟨hB, hx⟩
    · simp only [if_pos hA, hqb x hx]
    · simp only [if_neg (disjoint_right.1 hd hB), hrb₀ x hx]
  · obtain ⟨z, rfl⟩ : y ∈ range Q.incl := by rw [Q.isBoundary.2.2.1]; exact hy
    by_cases hz : z ∈ K
    · simp only [if_pos (hKA ⟨z, hz, rfl⟩ : Q.incl z ∈ OA), hqf z hz]
    · simp only [if_neg (disjoint_right.1 hd (hKB ⟨z, hz, rfl⟩)), hfix₀ _ hy]
  · exact eventually_of_mem (hOA.mem_nhds (hKA ⟨z, hz, rfl⟩)) fun y hy => if_pos hy

include hW heW hf hfd hK hKW in
-- the statement lists all the data, and every step of the proof elaborates against it
set_option maxHeartbeats 400000 in
/-- **The gauge fixing of a piece.**  Its propagator is near the boundary the mean of the charge
minus that of the image, up to one smooth form, for data pulled back from the glued manifold with
the image `es - t ν` at the seam; its representatives are constant along a given collar. -/
theorem exists_pieceGaugeFixing {r : Q.M → Q.M} {U : Set Q.M} (hU : IsOpen U)
    (hbU : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U)
    (hr : ∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r x)
    (hrb : ∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (r x))
    (hfix : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → r y = y) :
    ∃ (B : AngularForm.Data (𝓡∂ (n + 1)) Q.M N) (er : Q.M → EuclideanSpace ℝ (Fin N))
      (gf : GaugeFixing Q) (γ : Q.PairForm n) (WA WB : Set (Q.M × Q.M)),
      (B.e = A.e ∘ f ∧ B.s = A.s ∘ f ∧ B.g = A.g ∧ B.orientation = Q.orientation) ∧
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ er ∧
      (∀ z ∈ K, er =ᶠ[𝓝 (Q.incl z)] fun y => es (f y) - t (f y) • ν) ∧
      (IsSymmetricUpToSmooth gf.propagator ∧
        IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧ VanishesOnParts Q univ γ) ∧
      (∀ p x, (∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (gf.repA p x).1.1 y = 0) ∧
        ∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (gf.repA p x).1.1 y =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r (gf.repA p x).1.1 y) ∧
      (∀ p x, (∀ z ∈ Q.incl '' Q.bPart, ∀ᶠ y in 𝓝 z, (gf.repB p x).1.1 y = 0) ∧
        ∀ z ∈ Q.incl '' Q.aPart, ∀ᶠ y in 𝓝 z, (gf.repB p x).1.1 y =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r (gf.repB p x).1.1 y) ∧
      (IsOpen WA ∧ (∀ z ∈ Q.aPart, (Q.incl z, Q.incl z) ∈ WA) ∧ ∀ q ∈ WA, gf.propagator q =
        meanPullback B B.e B.e q - meanPullback B er B.e q - γ q) ∧
      IsOpen WB ∧ (∀ z ∈ Q.bPart, (Q.incl z, Q.incl z) ∈ WB) ∧ ∀ q ∈ WB, gf.propagator q =
        meanPullback B B.e B.e q - meanPullback B B.e er q - γ q := by
  obtain ⟨er, hers, herK, herb⟩ := exists_pieceImageMap hW heW hf hfd hK hKW
  obtain ⟨B, hBe, hBs, hBg, hBo⟩ := exists_pullbackData A hf hfd
  obtain ⟨hA, hB⟩ := isReflectedPair_of_reflection B (er := er) (by rw [hBe]; exact herb)
  obtain ⟨gf, γ, WA, WB, hsym, hγ, hγv, hrA, hrB, hWA, hWB⟩ :=
    exists_imageGaugeFixing B hBo hers hA hB hU hbU hr hrb hfix
  exact ⟨B, er, gf, γ, WA, WB, ⟨hBe, hBs, hBg, hBo⟩, hers, herK, ⟨hsym, hγ, hγv⟩, hrA, hrB,
    hWA, hWB⟩

end QuantisationTheory.BVBFV
