import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.ProductFactorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.ModelFlow

/-!
# Collars of compact regular levels in space

The compact zero set of a regular function on space is a closed surface, and the flow of a cut-off
of the gradient carries its product with the line onto a neighbourhood, with the negative times
exactly where the function is negative. Oriented so that this collar is positive, it is the
frontier of a side with a collar.

## Main definitions

* `RegularFunction.lowSide f`: the points where the function is negative;
* `RegularFunction.LevelCollar f`: a collar of the zero set along which the sign changes.

## Main results

* `RegularFunction.nonempty_levelCollar`: a compact zero set has one;
* `RegularFunction.LevelCollar.isSideCollar`: it is a collar of the low side.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.RegularFunction

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable (f : RegularFunction)

/-- The points where the function is negative. -/
def lowSide : Set (EuclideanSpace ℝ (Fin 3)) := {x | f.toFun x < 0}

/-- The low side is open. -/
theorem isOpen_lowSide : IsOpen f.lowSide := isOpen_lt f.contDiff.continuous continuous_const

/-- The frontier of the low side is the zero set. -/
theorem frontier_lowSide : frontier f.lowSide = range (incl (f := f)) := by
  have hr : range (incl (f := f)) = {x | f.toFun x = 0} :=
    Subset.antisymm (range_subset_iff.2 toFun_incl) fun x hx => ⟨⟨x, hx⟩, rfl⟩
  rw [hr]
  refine Subset.antisymm (frontier_lt_subset_eq f.contDiff.continuous continuous_const) ?_
  intro x (hx : f.toFun x = 0)
  rw [f.isOpen_lowSide.frontier_eq]
  refine ⟨?_, by simp [lowSide, hx]⟩
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f.toFun x v ≠ 0 := by
    by_contra! h
    exact f.fderiv_ne_zero x hx (ContinuousLinearMap.ext h)
  set w := -(fderiv ℝ f.toFun x v) • v
  have hd : HasDerivAt (fun s : ℝ => f.toFun (x + s • w)) (-(fderiv ℝ f.toFun x v) ^ 2) 0 := by
    have := (show HasFDerivAt f.toFun (fderiv ℝ f.toFun x) (x + (0 : ℝ) • w) by
      simpa using (f.contDiff.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
    simpa [w, sq, comp_def] using this
  have hev := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (eventually_lt_nhds (show -(fderiv ℝ f.toFun x v) ^ 2 < 0 by
      have := sq_pos_of_ne_zero hv; linarith))
  refine mem_closure_of_tendsto (f := fun s : ℝ => x + s • w) (b := 𝓝[>] 0) ?_ ?_
  · have hc : Continuous fun s : ℝ => x + s • w := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
  rw [slope_def_field, show f.toFun (x + (0 : ℝ) • w) = 0 by simpa using hx, sub_zero,
    sub_zero] at hs
  exact ((div_neg_iff.1 hs).resolve_left fun h => by linarith [h.2]).1

/-- Where the function is positive is outside the closed low side. -/
theorem setOf_pos_subset : {x | 0 < f.toFun x} ⊆ (closure f.lowSide)ᶜ := by
  intro x (hx : 0 < f.toFun x) h
  have h' : f.toFun x ≤ 0 := closure_lt_subset_le f.contDiff.continuous continuous_const h
  exact h'.not_gt hx

/-- A collar of the zero set along which the function changes sign. -/
structure LevelCollar where
  /-- The collar. -/
  toFun : f.ZeroSet × ℝ → EuclideanSpace ℝ (Fin 3)
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ toFun
  injective : Injective toFun
  apply_zero : ∀ p, toFun (p, 0) = incl p
  neg_iff : ∀ p t, f.toFun (toFun (p, t)) < 0 ↔ t < 0
  pos_iff : ∀ p t, 0 < f.toFun (toFun (p, t)) ↔ 0 < t

/-- A bounded zero set has a collar. -/
theorem nonempty_levelCollar (hb : Bornology.IsBounded {x | f.toFun x = 0}) :
    Nonempty f.LevelCollar := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : E3)
  let χ : ContDiffBump (0 : E3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let G : E3 → E3 := fun x => ∑ i : Fin 3, fderiv ℝ f.toFun x (EuclideanSpace.single i 1) •
    EuclideanSpace.single i 1
  let W : E3 → E3 := fun x => χ x • G x
  have hD : ContDiff ℝ ∞ (fderiv ℝ f.toFun) := f.contDiff.fderiv_right le_rfl
  have hW : ContDiff ℝ ∞ W := χ.contDiff.smul
    (ContDiff.sum fun i _ => (hD.clm_apply contDiff_const).smul contDiff_const)
  have hWc : HasCompactSupport W := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hW.lipschitzWith_of_hasCompactSupport hWc (by simp)
  obtain ⟨C, hC⟩ := hW.continuous.bounded_above_of_compact_support hWc
  obtain ⟨Φ, hΦ, h0, hadd, hd⟩ := exists_smoothFlow hK (L := C.toNNReal)
    (fun x => (hC x).trans (Real.le_coe_toNNReal _)) hW
  have hpos : ∀ x, f.toFun x = 0 → 0 < fderiv ℝ f.toFun x (W x) := fun x hx => by
    have hχ : χ x = 1 := χ.one_of_mem_closedBall (mem_closedBall.2 (by
      have := mem_ball.1 (hR hx)
      linarith [le_abs_self R]))
    simp only [W, G, hχ, one_smul, map_sum, map_smul, smul_eq_mul]
    obtain ⟨i, hi⟩ : ∃ i, fderiv ℝ f.toFun x (EuclideanSpace.single i 1) ≠ 0 := by
      by_contra! h
      refine f.fderiv_ne_zero x hx (ContinuousLinearMap.coe_injective ?_)
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => by simpa using h i
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  have hg : ∀ x t, HasDerivAt (fun u => f.toFun (Φ u x))
      (fderiv ℝ f.toFun (Φ t x) (W (Φ t x))) t := fun x t =>
    (f.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd x t)
  have hup : ∀ x s t, 0 ≤ f.toFun (Φ s x) → s < t → 0 < f.toFun (Φ t x) := fun x s t hs hst =>
    pos_of_hasDerivAt_pos_of_zero (hg x) (fun u hu => hpos _ hu) hs hst
  have hdown : ∀ x s t, f.toFun (Φ t x) ≤ 0 → s < t → f.toFun (Φ s x) < 0 := fun x s t ht hst =>
    not_le.1 fun h => absurd (hup x s t h hst) (not_lt.2 ht)
  set c : f.ZeroSet × ℝ → E3 := fun z => Φ z.2 (incl z.1) with hcdef
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c :=
    hΦ.contMDiff.comp (contMDiff_snd.prodMk_space (contMDiff_incl.comp contMDiff_fst))
  have hzero : ∀ p : f.ZeroSet, f.toFun (Φ 0 (incl p)) = 0 := fun p => by rw [h0, toFun_incl]
  have hsign : ∀ (p : f.ZeroSet) (t : ℝ), (f.toFun (c (p, t)) < 0 ↔ t < 0) ∧
      (0 < f.toFun (c (p, t)) ↔ 0 < t) := by
    intro p t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have := hdown _ t 0 (hzero p).le ht
      exact ⟨iff_of_true this ht, iff_of_false this.not_gt ht.not_gt⟩
    · simp [hcdef, hzero p]
    · have := hup _ 0 t (hzero p).ge ht
      exact ⟨iff_of_false this.not_gt ht.not_gt, iff_of_true this ht⟩
  have hinj : Injective c := by
    rintro ⟨p, s⟩ ⟨q, t⟩ h
    have h' : Φ (s - t) (incl p) = incl q := by
      rw [show s - t = -t + s by ring, hadd, show Φ s (incl p) = Φ t (incl q) from h, ← hadd,
        neg_add_cancel, h0]
    have hz : f.toFun (c (p, s - t)) = 0 := by
      show f.toFun (Φ (s - t) (incl p)) = 0
      rw [h', toFun_incl]
    have hst : s - t = 0 := le_antisymm
      (not_lt.1 fun hl => ((hsign p _).2.2 hl).ne' hz)
      (not_lt.1 fun hl => ((hsign p _).1.2 hl).ne hz)
    rw [hst, h0] at h'
    exact Prod.ext (isEmbedding_incl.injective h') (by linarith)
  have hshift : ∀ (p : f.ZeroSet) (t : ℝ),
      Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, 0)) →
      Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, t)) := by
    intro p t h
    let back : (f.ZeroSet × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (f.ZeroSet × ℝ) :=
      { toFun := fun z => (z.1, z.2 - t)
        invFun := fun z => (z.1, z.2 + t)
        left_inv := fun z => by simp
        right_inv := fun z => by simp
        contMDiff_toFun := contMDiff_fst.prodMk
          ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)
        contMDiff_invFun := contMDiff_fst.prodMk
          ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd) }
    let time : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
      { toFun := Φ t
        invFun := Φ (-t)
        left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
        right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
        contMDiff_toFun := (hΦ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
        contMDiff_invFun := (hΦ.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
    have hb : back (p, t) = (p, 0) := Prod.ext rfl (sub_self t)
    have hce : c = time ∘ c ∘ back := funext fun z => by
      show Φ z.2 (incl z.1) = Φ t (Φ (z.2 - t) (incl z.1))
      rw [← hadd, add_sub_cancel]
    have hl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ back :=
      back.isLocalDiffeomorph
    have e1 : differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, t) =
        (differential (𝓡 3) (𝓡 3) time (c (back (p, t)))).comp
          ((differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (back (p, t))).comp
            (differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) back (p, t))) := by
      conv_lhs => rw [hce]
      rw [differential_comp (time.mdifferentiable (by simp) _)
          ((hc.mdifferentiableAt (by simp)).comp _ (back.mdifferentiable (by simp) _)),
        differential_comp (hc.mdifferentiableAt (by simp)) (back.mdifferentiable (by simp) _)]
      rfl
    show Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, t))
    rw [e1, hb]
    refine (bijective_differential (time.isLocalDiffeomorph _) (by simp)).comp ?_
    exact Bijective.comp (g := differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, 0)) h
      (bijective_differential (hl _) (by simp))
  have hbase : ∀ p : f.ZeroSet, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, 0)) := by
    intro p
    have hs : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun s => Φ s (incl p)) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (W (incl p))) := by
      have := (hd (incl p) 0).hasFDerivAt.hasMFDerivAt
      rw [h0] at this
      exact this
    have hp : (fun q : f.ZeroSet => c (q, 0)) = incl := funext fun q => h0 _
    have key : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ, mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, 0) v =
        differential (𝓡 2) (𝓡 3) (incl (f := f)) p v.1 + v.2 • W (incl p) := by
      intro v
      rw [mfderiv_prod_eq_add (hc.mdifferentiableAt (by simp))]
      have e1 : mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (fun z : f.ZeroSet × ℝ => c (z.1, 0)) (p, 0) =
          (differential (𝓡 2) (𝓡 3) (incl (f := f)) p).comp (ContinuousLinearMap.fst ℝ _ ℝ) :=
        ((contMDiff_incl.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt.comp
          ((p, 0) : f.ZeroSet × ℝ) (hasMFDerivAt_fst _)).congr_of_eventuallyEq
          (.of_forall fun z => congrFun hp z.1) |>.mfderiv
      have e2 : mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (fun z : f.ZeroSet × ℝ => c (p, z.2)) (p, 0) =
          (ContinuousLinearMap.toSpanSingleton ℝ (W (incl p))).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
        (hs.comp ((p, 0) : f.ZeroSet × ℝ) (hasMFDerivAt_snd _)).mfderiv
      rw [e1, e2]
      rfl
    have hkill : ∀ u, fderiv ℝ f.toFun (incl p)
      (differential (𝓡 2) (𝓡 3) (incl (f := f)) p u) = 0 := by
      intro u
      have h := mfderiv_comp p
        ((f.contDiff.contMDiff).mdifferentiableAt (x := incl p) (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        (contMDiff_incl.mdifferentiableAt (by simp))
      rw [show f.toFun ∘ incl = fun _ : f.ZeroSet => (0 : ℝ) from funext toFun_incl,
        mfderiv_const, mfderiv_eq_fderiv] at h
      exact (DFunLike.congr_fun h u).symm
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] E3 := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c (p, 0)
    have key' : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ, D v =
        differential (𝓡 2) (𝓡 3) (incl (f := f)) p v.1 + v.2 • W (incl p) := key
    have hi : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [key' v] at hv
      have h2 : v.2 = 0 := by
        have := congrArg (fderiv ℝ f.toFun (incl p)) hv
        rw [map_add, map_smul, map_zero, hkill, zero_add, smul_eq_mul] at this
        exact (mul_eq_zero.1 this).resolve_right (hpos _ (toFun_incl p)).ne'
      rw [h2, zero_smul, add_zero] at hv
      exact Prod.ext (injective_differential_incl p (hv.trans (map_zero _).symm)) h2
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp)).1 hi⟩
  exact ⟨⟨c, isLocalDiffeomorph_of_bijective_mfderiv hc fun z => hshift z.1 z.2 (hbase z.1),
    hinj, fun p => h0 _, fun p t => (hsign p t).1, fun p t => (hsign p t).2⟩⟩

namespace LevelCollar

variable {f} (C : f.LevelCollar)

/-- The collar as a collar of layers. -/
def layerCollar : LayerCollar f.ZeroSet := ⟨C.toFun, C.isLocalDiffeomorph, C.injective⟩

/-- The collar is a collar of the low side. -/
theorem isSideCollar : IsSideCollar C.toFun f.lowSide where
  isLocalDiffeomorph := C.isLocalDiffeomorph
  injective := C.injective
  mem_iff := C.neg_iff
  isOpen := f.isOpen_lowSide
  frontier_eq := by
    rw [f.frontier_lowSide]
    ext x
    simp [C.apply_zero]

/-- The levels at zero are the points of the zero set. -/
theorem image_zero (S : Set f.ZeroSet) : (fun p => C.toFun (p, 0)) '' S = incl '' S :=
  image_congr fun p _ => C.apply_zero p

/-- The orientation of the zero set for which the collar is positive. -/
theorem exists_orientation : ∃ o : ManifoldOrientation (𝓡 2) f.ZeroSet,
    IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3)
      C.toFun := by
  have hbij : ∀ z, Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C.toFun z) := fun z =>
    bijective_differential (C.isLocalDiffeomorph z) (by simp)
  set O := (standardOrientation 3).comap C.toFun
    (C.isLocalDiffeomorph.contMDiff.of_le (by simp)) hbij
  obtain ⟨o, ho⟩ := ManifoldOrientation.exists_prod_eq ManifoldOrientation.real (0 : ℝ)
    (fun s t u => by
      rw [tangentCoordChange, tangentBundleCore_coordChange_model_space])
    (fun _ => rfl) O
  refine ⟨o, ?_⟩
  rw [ho]
  exact ManifoldOrientation.isOrientationPreserving_comap _ _ _ _

end LevelCollar

end Canon.RegularFunction
