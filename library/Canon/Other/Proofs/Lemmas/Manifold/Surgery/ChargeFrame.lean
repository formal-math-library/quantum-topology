import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FrameLinkingParity
import Canon.Other.Proofs.Manifold.Surgery.Charge
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The frame of adapted fields in the exterior

Read in space through the exterior map, adapted fields give a frame of two independent vectors off
the link and the oriented circles of zeros. Along a small circle around any of the zeros it is
odd, so the parity of the frame on a loop is the sum of a term for each component of the link and
of the linking numbers with the circles of zeros.

## Main results

* `Canon.Link.IsChargeField.exists_frameParity_eq`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A nonzero vector of space is the first of a positive triple. -/
lemma exists_tripleProduct_pos {c : EuclideanSpace ℝ (Fin 3)} (hc : c ≠ 0) :
    ∃ a b, 0 < tripleProduct c a b := by
  have key : ∃ a b, tripleProduct c a b ≠ 0 := by
    by_contra! key
    have k0 := key (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
    have k1 := key (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1)
    have k2 := key (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    simp [tripleProduct, Matrix.det_fin_three] at k0 k1 k2
    refine hc ?_
    ext i
    fin_cases i <;> assumption
  obtain ⟨a, b, h⟩ := key
  rcases h.lt_or_gt with h | h
  · exact ⟨b, a, by simp [tripleProduct, Matrix.det_fin_three] at h ⊢; linarith⟩
  · exact ⟨a, b, h⟩

/-- A section read in space through a map with invertible differential. -/
def pullVector (f : EuclideanSpace ℝ (Fin 3) → M) (s : ∀ x : M, TangentSpace (𝓡 3) x)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (differential (𝓡 3) (𝓡 3) f x).inverse (s (f x))

variable {f : EuclideanSpace ℝ (Fin 3) → M} {s : ∀ x : M, TangentSpace (𝓡 3) x}
  {x : EuclideanSpace ℝ (Fin 3)}

omit [IsManifold (𝓡 3) ∞ M] in
lemma differential_pullVector (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) :
    differential (𝓡 3) (𝓡 3) f x (pullVector f s x) = (s (f x) : EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearMap.IsInvertible.self_apply_inverse
    ⟨ContinuousLinearEquiv.ofBijective (differential (𝓡 3) (𝓡 3) f x)
      (LinearMap.ker_eq_bot.2 (bijective_differential hf (by simp)).1)
      (LinearMap.range_eq_top.2 (bijective_differential hf (by simp)).2), rfl⟩ _

omit [IsManifold (𝓡 3) ∞ M] in
lemma pullVector_eq_of_differential (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    {v : EuclideanSpace ℝ (Fin 3)}
    (h : differential (𝓡 3) (𝓡 3) f x v = (s (f x) : EuclideanSpace ℝ (Fin 3))) :
    pullVector f s x = v :=
  (bijective_differential hf (by simp)).1 ((differential_pullVector hf).trans h.symm)

/-- A continuous family of vectors at points of a local diffeomorphism is read continuously in
space. -/
lemma continuousAt_inverse_differential {Z : Type*} [TopologicalSpace Z]
    {y : Z → EuclideanSpace ℝ (Fin 3)} {W : Z → TangentBundle (𝓡 3) M} {z : Z}
    (hy : ContinuousAt y z) (hW : ContinuousAt W z) (hproj : ∀ a, (W a).proj = f (y a))
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (y z)) :
    ContinuousAt (fun a => (differential (𝓡 3) (𝓡 3) f (y a)).inverse (W a).2) z := by
  obtain ⟨Φ, hx, he⟩ := hf
  have ht : ContinuousOn (tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target)
      (Bundle.TotalSpace.proj ⁻¹' Φ.target) :=
    Φ.symm.contMDiffOn_toFun.continuousOn_tangentMapWithin (by simp) Φ.open_target.uniqueMDiffOn
  have hmem : (W z).proj ∈ Φ.target := by rw [hproj, he hx]; exact Φ.map_source hx
  have hc : ContinuousAt (fun a => (tangentBundleModelSpaceHomeomorph (𝓡 3)
      (tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target (W a))).2) z := by
    refine continuous_snd.continuousAt.comp
      ((Homeomorph.continuous _).continuousAt.comp ?_)
    exact ContinuousAt.comp (g := tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target)
      (ht.continuousAt ((Φ.open_target.preimage
        (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)))).mem_nhds
          hmem)) hW
  refine hc.congr ?_
  filter_upwards [hy.preimage_mem_nhds (Φ.open_source.mem_nhds hx)] with a ha
  have hfy : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (y a) := ⟨Φ, ha, he⟩
  have hyt : f (y a) ∈ Φ.target := he ha ▸ Φ.map_source ha
  have hd := Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hyt)
  have hid : Φ.symm ∘ f =ᶠ[𝓝 (y a)] id := by
    filter_upwards [Φ.open_source.mem_nhds ha] with x hx'
    show Φ.symm (f x) = x
    rw [he hx']
    exact Φ.left_inv hx'
  have hcomp := differential_comp (I := 𝓡 3) (J := 𝓡 3) (K := 𝓡 3) (g := Φ.symm) (f := f)
    (hd.mdifferentiableAt (by simp)) (hfy.contMDiffAt.mdifferentiableAt (by simp))
  have hone : differential (𝓡 3) (𝓡 3) (Φ.symm ∘ f) (y a) = ContinuousLinearMap.id ℝ _ :=
    (hid.mfderiv_eq).trans mfderiv_id
  show (mfderivWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target (W a).proj (W a).2 :
    EuclideanSpace ℝ (Fin 3)) = (differential (𝓡 3) (𝓡 3) f (y a)).inverse (W a).2
  rw [hproj, mfderivWithin_of_isOpen Φ.open_target hyt]
  have hinv : differential (𝓡 3) (𝓡 3) f (y a)
      ((differential (𝓡 3) (𝓡 3) f (y a)).inverse (W a).2) = (W a).2 :=
    differential_pullVector (s := fun _ => (W a).2) hfy
  have := DFunLike.congr_fun (hone.symm.trans hcomp)
    ((differential (𝓡 3) (𝓡 3) f (y a)).inverse (W a).2)
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hinv] at this
  exact this.symm

/-- A continuous section read in space is continuous where the map is a local diffeomorphism. -/
lemma continuousAt_pullVector (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hs : Continuous fun q => (⟨q, s q⟩ : TangentBundle (𝓡 3) M)) :
    ContinuousAt (pullVector f s) x :=
  continuousAt_inverse_differential continuousAt_id
    (hs.continuousAt.comp hf.contMDiffAt.continuousAt) (fun _ => rfl) hf

/-- An open set containing a compact family of frames contains the segments near it. -/
lemma exists_pos_linearIndependent_of_near {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {v : EuclideanSpace ℝ (Fin 3)} {B : X → EuclideanSpace ℝ (Fin 3)} (hB : Continuous B)
    (h : ∀ x, LinearIndependent ℝ ![v, B x]) :
    ∃ δ > 0, ∀ x a b, ‖a - v‖ < δ → ‖b - B x‖ < δ → LinearIndependent ℝ ![a, b] := by
  let G : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      Fin 2 → EuclideanSpace ℝ (Fin 3) := fun q => ![q.1, q.2]
  have hG : Continuous G := continuous_pi fun i => by
    fin_cases i
    exacts [continuous_fst, continuous_snd]
  have hO : IsOpen {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
      LinearIndependent ℝ (G q)} := IsOpen.preimage hG isOpen_setOfPred_linearIndependent
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range (show Continuous fun x => (v, B x) from
    continuous_const.prodMk hB)).exists_thickening_subset_open hO (range_subset_iff.2 h)
  refine ⟨δ, hδ, fun x a b ha hb => ?_⟩
  have hd : dist (a, b) (v, B x) < δ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt ha hb
  have := hsub (mem_thickening_iff.2 ⟨(v, B x), mem_range_self x, hd⟩)
  exact this

lemma zmod_two_eq_one_of_mul {q n : ZMod 2} (h : q * n = 1) : q = 1 := by
  revert q n
  decide

/-- Near a transverse zero `p` of `b` a small circle in the normal plane has an odd frame
`(a, b)`. -/
theorem exists_smallCircle_odd {a b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (ha : ContinuousAt a p) (hb : HasFDerivAt b D p) (hb0 : b p = 0)
    (h3 : LinearIndependent ℝ ![a p, D e₁, D e₂]) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : U ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧
      (∀ (u : unitInterval) (z : Circle),
        p + ((u : ℝ) * r) • ((z : ℂ).re • e₁ + (z : ℂ).im • e₂) ∈ U) ∧
      (∀ z : Circle, b (p + r • ((z : ℂ).re • e₁ + (z : ℂ).im • e₂)) ≠ 0) ∧
      ∀ (A B : C(Circle, EuclideanSpace ℝ (Fin 3))) (h : ∀ z, LinearIndependent ℝ ![A z, B z]),
        (∀ z, A z = a (p + r • ((z : ℂ).re • e₁ + (z : ℂ).im • e₂))) →
        (∀ z, B z = b (p + r • ((z : ℂ).re • e₁ + (z : ℂ).im • e₂))) →
          frameParity A B h (loopHomologyClass (ContinuousMap.id Circle)) = 1 := by
  let e : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => (z : ℂ).re • e₁ + (z : ℂ).im • e₂, by fun_prop⟩
  show ∃ r : ℝ, 0 < r ∧ (∀ (u : unitInterval) z, p + ((u : ℝ) * r) • e z ∈ U) ∧
    (∀ z, b (p + r • e z) ≠ 0) ∧ ∀ A B h, (∀ z, A z = a (p + r • e z)) →
      (∀ z, B z = b (p + r • e z)) → frameParity A B h _ = 1
  have hind : ∀ z : Circle, LinearIndependent ℝ ![a p, D (e z)] := fun z =>
    LinearIndependent.pair_iff.2 fun r r' hrr => by
      simp only [e, ContinuousMap.coe_mk, map_add, map_smul, smul_add, smul_smul] at hrr
      have h0 := Fintype.linearIndependent_iff.1 h3 ![r, r' * (z : ℂ).re, r' * (z : ℂ).im]
        (by simpa [Fin.sum_univ_three, add_assoc] using hrr)
      refine ⟨by simpa using h0 0, by_contra fun hr' => z.coe_ne_zero (Complex.ext ?_ ?_)⟩
      · simpa [hr'] using h0 1
      · simpa [hr'] using h0 2
  obtain ⟨δ, hδ, hnear⟩ := exists_pos_linearIndependent_of_near
    (B := fun z => D (e z)) (D.continuous.comp e.continuous) hind
  set R := ‖e₁‖ + ‖e₂‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have he' : ∀ z, ‖e z‖ ≤ R := fun z => by
    refine (norm_add_le _ _).trans ?_
    have h1 : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)
    have h2 : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z)
    simp only [norm_smul, Real.norm_eq_abs, hR]
    nlinarith [norm_nonneg e₁, norm_nonneg e₂]
  have hev : ∀ᶠ y in 𝓝 p, ‖b y - D (y - p)‖ ≤ δ / (2 * R) * ‖y - p‖ ∧ ‖a y - a p‖ < δ ∧
      y ∈ U := by
    refine Eventually.and ?_ (Eventually.and ?_ hU)
    · simpa [hb0] using hb.isLittleO.def (c := δ / (2 * R)) (by positivity)
    · exact (Metric.tendsto_nhds.1 ha δ hδ).mono fun y hy => by rwa [← dist_eq_norm]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 < r ∧ r * R < ρ :=
    ⟨ρ / (2 * R), by positivity, by field_simp; linarith⟩
  have hin : ∀ (u : unitInterval) z, dist (p + ((u : ℝ) * r) • e z) p < ρ := fun u z => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg u.2.1 hr0.le)]
    calc (u : ℝ) * r * ‖e z‖ ≤ 1 * r * R := by gcongr; exacts [u.2.2, he' z]
      _ < ρ := by rwa [one_mul]
  have hb1 : ∀ z, ‖r⁻¹ • b (p + r • e z) - D (e z)‖ < δ := fun z => by
    have h := (hball (show dist (p + r • e z) p < ρ by simpa using hin 1 z)).1
    rw [add_sub_cancel_left, map_smul] at h
    rw [show r⁻¹ • b (p + r • e z) - D (e z) = r⁻¹ • (b (p + r • e z) - r • D (e z)) by
      rw [smul_sub, inv_smul_smul₀ hr0.ne'], norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0]
    calc r⁻¹ * ‖b (p + r • e z) - r • D (e z)‖ ≤ r⁻¹ * (δ / (2 * R) * ‖r • e z‖) := by gcongr
      _ = δ / (2 * R) * ‖e z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]; field_simp
      _ ≤ δ / (2 * R) * R := by gcongr; exact he' z
      _ < δ := by field_simp; linarith
  refine ⟨r, hr0, fun u z => (hball (hin u z)).2.2, fun z h0 => ?_, fun A B h hA hB => ?_⟩
  · have hn : ‖D (e z)‖ < δ := by simpa [h0] using hb1 z
    exact (hnear z (a p) 0 (by simpa using hδ) (by simpa using hn)).ne_zero 1 (by simp)
  let B' : C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => r⁻¹ • B z, by fun_prop⟩
  let A₀ : C(Circle, EuclideanSpace ℝ (Fin 3)) := ContinuousMap.const _ (a p)
  let B₀ : C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => D (e z), D.continuous.comp e.continuous⟩
  have hpair : ∀ {x y : EuclideanSpace ℝ (Fin 3)} {m : ℝ}, m ≠ 0 →
      LinearIndependent ℝ ![x, y] → LinearIndependent ℝ ![x, m • y] := fun hm h =>
    LinearIndependent.pair_iff.2 fun s t hst => by
      rw [smul_smul] at hst
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ hst
      exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hm⟩
  have hB' : ∀ z, LinearIndependent ℝ ![A z, B' z] := fun z => by
    rw [show B' z = r⁻¹ • B z from rfl]; exact hpair (inv_ne_zero hr0.ne') (h z)
  have h1 : frameParity A B h = frameParity A B' hB' :=
    frameParity_eq_of_homotopy h hB' fun u z => by
      have hm : 0 < 1 - (u : ℝ) + (u : ℝ) * r⁻¹ := by
        rcases u.2.1.eq_or_lt with h' | h'
        · rw [← h']; norm_num
        · nlinarith [u.2.2, mul_pos h' (inv_pos.2 hr0)]
      have e1 : (1 - (u : ℝ)) • A z + (u : ℝ) • A z = A z := by module
      have e2 : (1 - (u : ℝ)) • B z + (u : ℝ) • B' z = (1 - (u : ℝ) + (u : ℝ) * r⁻¹) • B z := by
        show (1 - (u : ℝ)) • B z + (u : ℝ) • r⁻¹ • B z = _
        module
      rw [e1, e2]
      exact hpair hm.ne' (h z)
  have hind₀ : ∀ z, LinearIndependent ℝ ![A₀ z, B₀ z] := fun z => by
    rw [show A₀ z = a p from rfl, show B₀ z = D (e z) from rfl]; exact hind z
  have h2 : frameParity A B' hB' = frameParity A₀ B₀ hind₀ :=
    frameParity_eq_of_homotopy hB' hind₀ fun u z => by
      have hseg : ∀ {x y : EuclideanSpace ℝ (Fin 3)}, ‖x - y‖ < δ →
          ‖(1 - (u : ℝ)) • x + (u : ℝ) • y - y‖ < δ := fun {x y} hxy => by
        rw [show (1 - (u : ℝ)) • x + (u : ℝ) • y - y = (1 - (u : ℝ)) • (x - y) by module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [u.2.2])]
        nlinarith [norm_nonneg (x - y), u.2.1]
      refine hnear z _ _ (hseg ?_) (hseg ?_)
      · show ‖A z - a p‖ < δ
        rw [hA]
        exact (hball (show dist (p + r • e z) p < ρ by simpa using hin 1 z)).2.1
      · show ‖r⁻¹ • B z - D (e z)‖ < δ
        rw [hB]
        exact hb1 z
  rw [h1, h2]
  exact frameParity_eq_one_of_linear A₀ B₀ (A := D e₁) (B := D e₂) (fun _ => rfl)
    (fun z => by simp [B₀, e]) hind₀

/-- A circle shrinking to a point off a loop does not link it. -/
theorem linkingNumber_eq_zero_of_shrinking {p : EuclideanSpace ℝ (Fin 3)}
    {v δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : ContDiff ℝ ∞ v) (hvp : Periodic v 1)
    (hav : ∀ (u : unitInterval) s t, p + (u : ℝ) • v s ≠ δ t)
    (h : AreDisjointLoops (fun t => p + v t) δ) : Canon.linkingNumber h = 0 := by
  let Γ : unitInterval → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => p + (u : ℝ) • v t
  have hΓ : ∀ u : unitInterval, AreDisjointLoops (Γ u) δ := fun u =>
    ⟨(contDiff_const.add (hv.const_smul _)).of_le (by simp), h.contDiff_right,
      fun t => by simp [Γ, hvp t], h.periodic_right, hav u⟩
  have hd : Continuous fun q : unitInterval × ℝ => deriv (Γ q.1) q.2 := by
    have e : (fun q : unitInterval × ℝ => deriv (Γ q.1) q.2) = fun q => (q.1 : ℝ) • deriv v q.2 :=
      funext fun q =>
        (((hv.differentiable (by simp) q.2).hasDerivAt.const_smul (q.1 : ℝ)).const_add p).deriv
    rw [e]
    exact (continuous_subtype_val.comp continuous_fst).smul
      ((hv.continuous_deriv (by simp)).comp continuous_snd)
  refine linkingNumber_eq_of_eq_intCast _ ?_
  have := gaussLinkingIntegral_eq_of_homotopy (Γ := Γ) (Δ := fun _ => δ)
    (continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      (hv.continuous.comp continuous_snd))) hd
    (h.contDiff_right.continuous.comp continuous_snd)
    ((h.contDiff_right.continuous_deriv le_rfl).comp continuous_snd) hΓ 1 0
  rw [show (fun t => p + v t) = Γ 1 by funext t; simp [Γ], this,
    show Γ 0 = fun _ => p by funext t; simp [Γ]]
  simp [gaussLinkingIntegral, Matrix.det_fin_three]

/-- The parity of a frame of the circle on the class of the circle. -/
lemma frameParity_loopHomologyClass_id (A B : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (h : ∀ z, LinearIndependent ℝ ![A z, B z]) :
    frameParity A B h (loopHomologyClass (ContinuousMap.id Circle)) =
      SpinBall.parity (loopHomologyClass (spacePairMap A B h)) := by
  rw [frameParity_loopHomologyClass]
  rfl

namespace Link

variable {L C : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
  {w : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The union of a link and a link off it. -/
def withLocus (L C : Link) (h : ∀ j t, C.curve j t ∉ L.image) : Link where
  numComponents := L.numComponents + C.numComponents
  curve := Fin.append L.curve C.curve
  smooth i := i.addCases (fun i => by simpa using L.smooth i) fun j => by simpa using C.smooth j
  periodic i := i.addCases (fun i => by simpa using L.periodic i) fun j => by
    simpa using C.periodic j
  deriv_ne_zero i := i.addCases (fun i t => by simpa using L.deriv_ne_zero i t) fun j t => by
    simpa using C.deriv_ne_zero j t
  eq_imp i k s t := by
    induction i using Fin.addCases with
    | left i =>
      induction k using Fin.addCases with
      | left k =>
        simp only [Fin.append_left]
        exact fun e => ⟨congrArg _ (L.eq_imp i k s t e).1, (L.eq_imp i k s t e).2⟩
      | right k =>
        simp only [Fin.append_left, Fin.append_right]
        exact fun e => (h k t (mem_iUnion.2 ⟨i, s, e⟩)).elim
    | right i =>
      induction k using Fin.addCases with
      | left k =>
        simp only [Fin.append_left, Fin.append_right]
        exact fun e => (h i s (mem_iUnion.2 ⟨k, t, e.symm⟩)).elim
      | right k =>
        simp only [Fin.append_right]
        exact fun e => ⟨congrArg _ (C.eq_imp i k s t e).1, (C.eq_imp i k s t e).2⟩

lemma mem_image_withLocus (h : ∀ j t, C.curve j t ∉ L.image) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (L.withLocus C h).image ↔ x ∈ L.image ∨ x ∈ C.image := by
  simp only [image, mem_iUnion, mem_range]
  refine ⟨fun ⟨i, hi⟩ => ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => left; exact ⟨i, by simpa [withLocus] using hi⟩
    | right i => right; exact ⟨i, by simpa [withLocus] using hi⟩
  · rintro (⟨i, t, hi⟩ | ⟨i, t, hi⟩)
    · exact ⟨i.castAdd _, t, by simpa [withLocus] using hi⟩
    · exact ⟨i.natAdd _, t, by simpa [withLocus] using hi⟩

lemma withLocus_curve_castAdd (h : ∀ j t, C.curve j t ∉ L.image) (i : Fin L.numComponents) :
    (L.withLocus C h).curve (Fin.castAdd C.numComponents i) = L.curve i :=
  Fin.append_left ..

lemma withLocus_curve_natAdd (h : ∀ j t, C.curve j t ∉ L.image) (j : Fin C.numComponents) :
    (L.withLocus C h).curve (Fin.natAdd L.numComponents j) = C.curve j :=
  Fin.append_right ..

/-- Off the link the exterior map is a local diffeomorphism of space. -/
lemma IsSurgeryGluing.isLocalDiffeomorphAt_exterior (hg : L.IsSurgeryGluing o τ ψ σ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ L.image) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x :=
  (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp (P := M) (K := 𝓡 3)
    (hg.exterior_localDiffeomorph _ (by
      rintro ⟨y, hy, e⟩; exact hx (toSphereThree_injective e ▸ hy)))

/-- Off the link and the zeros the vectors of adapted fields are independent. -/
lemma IsChargeField.linearIndependent_pullVector (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ L.image)
    (hxC : x ∉ C.image) :
    LinearIndependent ℝ ![pullVector (ψ ∘ toSphereThree) (fun q => v q) x,
      pullVector (ψ ∘ toSphereThree) w x] := by
  have hm : ∀ {y}, y ∉ L.image → toSphereThree y ∉ L.sphereImage :=
    fun hy => by rintro ⟨z, hz, e⟩; exact hy (toSphereThree_injective e ▸ hz)
  have hli := hc.2.2.2.2.2.1 (ψ (toSphereThree x))
    (fun i t e => hg.core_notMem i t ⟨_, hm hx, e⟩) fun j t e =>
      hxC (mem_iUnion.2 ⟨j, t, (toSphereThree_injective
        (hg.exterior_injective (hm hx) (hm (hc.2.2.2.1 j t)) e)).symm⟩)
  refine LinearIndependent.of_comp
    (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x).toLinearMap ?_
  have e : ⇑(differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x).toLinearMap ∘
      ![pullVector (ψ ∘ toSphereThree) (fun q => v q) x, pullVector (ψ ∘ toSphereThree) w x] =
      ![(v (ψ (toSphereThree x)) : EuclideanSpace ℝ (Fin 3)),
        (w (ψ (toSphereThree x)) : EuclideanSpace ℝ (Fin 3))] := funext fun i => by
    fin_cases i <;> exact differential_pullVector (hg.isLocalDiffeomorphAt_exterior hx)
  rw [e]
  exact hli

/-- The frame of adapted fields off the link and the zeros. -/
def IsChargeField.frame (hg : L.IsSurgeryGluing o τ ψ σ) (hc : L.IsChargeField τ ψ σ v w C) :
    singularHomology 1 ↥(L.withLocus C hc.2.2.2.1).complement →+ ZMod 2 :=
  frameParity
    ⟨fun x => pullVector (ψ ∘ toSphereThree) (fun q => v q) x,
      continuous_iff_continuousAt.2 fun x => (continuousAt_pullVector
        (hg.isLocalDiffeomorphAt_exterior fun e => x.2 ((mem_image_withLocus _).2 (.inl e)))
        v.continuous_toFun).comp continuousAt_subtype_val⟩
    ⟨fun x => pullVector (ψ ∘ toSphereThree) w x,
      continuous_iff_continuousAt.2 fun x => (continuousAt_pullVector
        (hg.isLocalDiffeomorphAt_exterior fun e => x.2 ((mem_image_withLocus _).2 (.inl e)))
        hc.1).comp continuousAt_subtype_val⟩
    fun x => hc.linearIndependent_pullVector hg (fun e => x.2 ((mem_image_withLocus _).2 (.inl e)))
      fun e => x.2 ((mem_image_withLocus _).2 (.inr e))

/-- About each circle of zeros a small circle with an odd frame links nothing else. -/
theorem IsChargeField.exists_meridian_odd (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (j : Fin C.numComponents) :
    ∃ (c : C(Circle, ↥(L.withLocus C hc.2.2.2.1).complement))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hγ : ∀ i, AreDisjointLoops γ ((L.withLocus C hc.2.2.2.1).curve i)),
      (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t) ∧
        hc.frame hg (loopHomologyClass c) = 1 ∧
        ∀ i, i ≠ Fin.natAdd L.numComponents j → Canon.linkingNumber (hγ i) = 0 := by
  set p := C.curve j 0
  have hpL := hc.2.2.2.1 j 0
  have hfp := hg.isLocalDiffeomorphAt_exterior hpL
  obtain ⟨v₀, W, hv₀, hW, hWd, hpos⟩ := hc.2.2.2.2.2.2 j 0
  set a := pullVector (ψ ∘ toSphereThree) fun q => v q
  set b := pullVector (ψ ∘ toSphereThree) w
  have hap : a p = v₀ := pullVector_eq_of_differential hfp hv₀
  have hbp : b p = 0 := pullVector_eq_of_differential hfp (by
    rw [map_zero]; exact (hc.2.2.2.2.1 j 0).symm)
  have hLn : ∀ᶠ y in 𝓝 p, y ∉ L.image :=
    L.isCompact_image.isClosed.isOpen_compl.mem_nhds hpL
  have hbW : b =ᶠ[𝓝 p] W := by
    filter_upwards [hW, hLn] with y hy hyL
    exact pullVector_eq_of_differential (hg.isLocalDiffeomorphAt_exterior hyL) hy
  obtain ⟨e₁, e₂, he⟩ := exists_tripleProduct_pos (C.deriv_ne_zero j 0)
  have hdet := hpos e₁ e₂ he
  have h3 : LinearIndependent ℝ ![a p, fderiv ℝ W p e₁, fderiv ℝ W p e₂] := by
    rw [hap]
    refine LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ?_
    have e : ⇑(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘
        ![v₀, fderiv ℝ W p e₁, fderiv ℝ W p e₂] =
        fun i => Matrix.of ![v₀.ofLp, (fderiv ℝ W p e₁).ofLp, (fderiv ℝ W p e₂).ofLp] i :=
      funext fun i => by fin_cases i <;> rfl
    rw [e]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hdet.ne'
  have hU : ∀ᶠ y in 𝓝 p, y ∉ L.image ∧
      ∀ i : Fin C.numComponents, i ≠ j → y ∉ range (C.curve i) := by
    refine hLn.and (eventually_all.2 fun i => ?_)
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun y h => absurd rfl h
    · have hcl : IsClosed (range (C.curve i)) :=
        ((C.periodic i).compact_of_continuous one_ne_zero (C.smooth i).continuous).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨t, ht⟩ => hij (C.eq_imp i j t 0 ht).1]
        with y hy _ using hy
  obtain ⟨r, -, hin, hne, hpar⟩ := exists_smallCircle_odd
    (continuousAt_pullVector hfp v.continuous_toFun)
    (hWd.hasFDerivAt.congr_of_eventuallyEq hbW) hbp h3 hU
  have hin1 : ∀ z : Circle, p + r • ((z : ℂ).re • e₁ + (z : ℂ).im • e₂) ∉ L.image := fun z => by
    simpa using (hin 1 z).1
  have hinC : ∀ z : Circle, p + r • ((z : ℂ).re • e₁ + (z : ℂ).im • e₂) ∉ C.image := fun z h => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    refine hne z ?_
    rw [← ht]
    exact pullVector_eq_of_differential (hg.isLocalDiffeomorphAt_exterior (hc.2.2.2.1 i t))
      (by rw [map_zero]; exact (hc.2.2.2.2.1 i t).symm)
  let c : C(Circle, ↥(L.withLocus C hc.2.2.2.1).complement) :=
    ⟨fun z => ⟨p + r • ((z : ℂ).re • e₁ + (z : ℂ).im • e₂),
      fun h => ((mem_image_withLocus _).1 h).elim (hin1 z) (hinC z)⟩,
      (by fun_prop : Continuous fun z : Circle =>
        p + r • ((z : ℂ).re • e₁ + (z : ℂ).im • e₂)).subtype_mk _⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => r • (Real.cos (2 * π * t) • e₁ + Real.sin (2 * π * t) • e₂)
  have hu : ContDiff ℝ ∞ u := by fun_prop
  have hup : Periodic u 1 := fun t => by simp [u, mul_add, mul_one]
  have hcu : ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = p + u t :=
    fun t => by
      show p + r • (((Circle.exp (2 * π * t) : ℂ)).re • e₁ + _) = _
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, u]
  have hγ : ∀ i, AreDisjointLoops (fun t => p + u t) ((L.withLocus C hc.2.2.2.1).curve i) :=
    fun i => ⟨(contDiff_const.add hu).of_le (by simp),
      ((L.withLocus C hc.2.2.2.1).smooth i).of_le (by simp), fun t => by simp [hup t],
      (L.withLocus C hc.2.2.2.1).periodic i, fun s t h => (c (Circle.exp (2 * π * s))).2
        (by rw [hcu, h]; exact mem_iUnion.2 ⟨i, t, rfl⟩)⟩
  refine ⟨c, fun t => p + u t, hγ, hcu, ?_,
    fun i hi => linkingNumber_eq_zero_of_shrinking hu hup (fun m s t h => ?_) (hγ i)⟩
  · rw [IsChargeField.frame, frameParity_loopHomologyClass]
    exact (frameParity_loopHomologyClass_id _ _ _).symm.trans
      (hpar _ _ _ (fun _ => rfl) fun _ => rfl)
  · have hm : p + ((m : ℝ) * r) • ((Circle.exp (2 * π * s) : ℂ).re • e₁ +
        (Circle.exp (2 * π * s) : ℂ).im • e₂) = (L.withLocus C hc.2.2.2.1).curve i t := by
      rw [← h]
      simp only [u, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        smul_smul]
    have hd := hin m (Circle.exp (2 * π * s))
    rw [hm] at hd
    induction i using Fin.addCases with
    | left i => exact hd.1 (mem_iUnion.2 ⟨i, t, (congrFun (withLocus_curve_castAdd _ i) t).symm⟩)
    | right i =>
      exact hd.2 i (fun e => hi (congrArg _ e)) ⟨t, (congrFun (withLocus_curve_natAdd _ i) t).symm⟩

/-- The parity of the frame on a loop is a combination of the linking numbers with the components
of the link, and of the linking numbers with the circles of zeros with coefficient one. -/
theorem IsChargeField.exists_frameParity_eq (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) :
    ∃ k : Fin L.numComponents → ZMod 2,
      ∀ (c : C(Circle, ↥(L.withLocus C hc.2.2.2.1).complement))
        (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hL : ∀ i, AreDisjointLoops γ (L.curve i))
        (hC : ∀ j, AreDisjointLoops γ (C.curve j)),
        (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 3)) = γ t) →
          hc.frame hg (loopHomologyClass c) =
            ∑ i, k i * (Canon.linkingNumber (hL i) : ZMod 2) +
              ∑ j, (Canon.linkingNumber (hC j) : ZMod 2) := by
  obtain ⟨k, hk⟩ := (L.withLocus C hc.2.2.2.1).exists_eq_sum_linkingNumber (hc.frame hg)
  have hone : ∀ j : Fin C.numComponents, k (Fin.natAdd L.numComponents j) = 1 := fun j => by
    obtain ⟨c, γ, hγ, hcγ, hodd, hzero⟩ := hc.exists_meridian_odd hg j
    have hval := hk c γ hγ hcγ
    have hsum := hval.symm.trans hodd
    exact zmod_two_eq_one_of_mul (((Finset.sum_eq_single
      (f := fun i => k i * (Canon.linkingNumber (hγ i) : ZMod 2))
      (Fin.natAdd L.numComponents j) (fun i _ hi => by rw [hzero i hi]; simp)
      (fun h => absurd (Finset.mem_univ _) h))).symm.trans hsum)
  refine ⟨fun i => k (Fin.castAdd C.numComponents i), fun c γ hL hC hγ => ?_⟩
  have hγJ : ∀ i, AreDisjointLoops γ ((L.withLocus C hc.2.2.2.1).curve i) :=
    Fin.addCases (fun i => by rw [withLocus_curve_castAdd]; exact hL i) fun j => by
      rw [withLocus_curve_natAdd]; exact hC j
  rw [hk c γ hγJ hγ]
  refine (Fin.sum_univ_add _).trans (congrArg₂ _ ?_ ?_) <;>
    refine Finset.sum_congr rfl fun i _ => ?_
  · simp only [withLocus_curve_castAdd]
  · simp only [hone, withLocus_curve_natAdd, one_mul]

end Link

end Canon

end
