/-
A tube around an embedded square of space and its contraction, for the isotopy of upright squares
in a tilted cube.
-/
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze
import Canon.Lemmas.RibbonGraph.Surface.TurnOnto
import Canon.Lemmas.RibbonGraph.Surface.MotionStep
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Contracting an embedded square

An embedded square of space extends to an embedded box by a normal field. In the coordinates of
the box a squeeze contracts the square into itself towards its centre, and so does the map of
space that is the squeeze there and the identity elsewhere.

## Main statements

* `RibbonGraphB.exists_squareShrink`: the contraction.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The vector product in space. -/
def spaceCross (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

/-- The contraction of the plane towards the centre of the unit square by the fraction `m`. -/
def squareContract (m : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((1 : ℝ) / 2, (1 : ℝ) / 2) + (1 - m) • (q - ((1 : ℝ) / 2, (1 : ℝ) / 2))

/-- The contraction keeps the unit square. -/
theorem squareContract_mem {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    squareContract m q ∈ unitSquare := by
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [squareContract, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
    nlinarith [hm.1, hm.2]

/-- The square of coordinates, at the height zero. -/
def flatSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1, q.2, 0)

/-- A number clamped to `[0, 1]` lies there. -/
theorem clamp_mem (t : ℝ) : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Clamping to `[0, 1]` moves a number of `[-δ, 1 + δ]` by at most `δ`. -/
theorem abs_sub_clamp_le {δ t : ℝ} (hδ : 0 ≤ δ) (h0 : -δ ≤ t) (h1 : t ≤ 1 + δ) :
    |t - max 0 (min 1 t)| ≤ δ := by
  rw [abs_le]
  rcases le_total t 1 with a | a
  · rw [min_eq_right a]
    rcases le_total t 0 with b | b
    · rw [max_eq_left b]
      constructor <;> linarith
    · rw [max_eq_right b]
      constructor <;> linarith
  · rw [min_eq_left a, max_eq_right zero_le_one]
    constructor <;> linarith

/-- A smooth map of space has a smooth local inverse where it keeps the orientation. -/
theorem exists_localInverse_space {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) {x : ℝ × ℝ × ℝ}
    (hdet : 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1))) :
    ∃ P : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), x ∈ P.source ∧
      (∀ z ∈ P.source, P z = Φ z) ∧ ContDiffAt ℝ ∞ P.symm (Φ x) := by
  set e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ x).toLinearMap
    (injective_of_det3_pos _ hdet)).toContinuousLinearEquiv
  have he : (e : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ Φ x := ContinuousLinearMap.ext fun v => rfl
  have hfd : HasFDerivAt Φ (e : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) x := by
    rw [he]
    exact (hΦ.differentiable (by simp) x).hasFDerivAt
  exact ⟨hΦ.contDiffAt.toOpenPartialHomeomorph Φ hfd (by simp),
    hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp), fun z _ => rfl,
    hΦ.contDiffAt.to_localInverse hfd (by simp)⟩

section RelativeMap

variable {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V L : Set (ℝ × ℝ × ℝ)} (hΦ : ContDiff ℝ ∞ Φ) (hV : IsOpen V)
  (hΦi : InjOn Φ V) (hΦd : ∀ x ∈ V, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
    (fderiv ℝ Φ x (0, 0, 1))) (hLc : IsCompact L) (hLV : L ⊆ V)

include hΦ hV hΦi hΦd hLc hLV in
/-- A family carried by an embedded open set of space is smooth. -/
theorem contDiff_relativeMap_space {g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ × ℝ => g w.1 w.2) (hgfix : ∀ m, ∀ x ∉ L, g m x = x) :
    ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ × ℝ => relativeMap Φ (fun x => Φ (g w.1 x)) V w.2 := by
  have hclosed : IsClosed (Φ '' L) := (hLc.image hΦ.continuous).isClosed
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w.2 ∈ Φ '' L
  · obtain ⟨x, hx, hxw⟩ := hw
    obtain ⟨P, hxP, hPΦ, hPs⟩ := exists_localInverse_space hΦ (hΦd x (hLV hx))
    have hwt : w.2 ∈ P.target ∩ P.symm ⁻¹' V := by
      rw [← hxw, ← hPΦ x hxP]
      refine ⟨P.map_source hxP, ?_⟩
      show P.symm (P x) ∈ V
      rw [P.left_inv hxP]
      exact hLV hx
    have h1 : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ × ℝ × ℝ => Φ (g u.1 (P.symm u.2))) w := by
      rw [hxw] at hPs
      exact (hΦ.comp hg).contDiffAt.comp w (contDiffAt_fst.prodMk (hPs.comp w contDiffAt_snd))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [((P.isOpen_inter_preimage_symm hV).preimage continuous_snd).mem_nhds hwt]
      with u hu
    conv_lhs => rw [← P.right_inv hu.1, hPΦ _ (P.map_target hu.1)]
    exact relativeMap_apply hΦi hu.2
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hclosed.isOpen_compl.preimage continuous_snd).mem_nhds hw] with u hu
    exact relativeMap_eq_self (fun z _ hz => by rw [hgfix u.1 z hz]) hu

include hΦi hLV in
/-- A map carried by an embedded set of space is injective. -/
theorem relativeMap_injective_space {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hgi : Function.Injective g)
    (hgV : MapsTo g V V) (hgfix : ∀ x ∉ L, g x = x) :
    Function.Injective (relativeMap Φ (fun x => Φ (g x)) V) := by
  intro y y' h
  have hout : ∀ z ∉ Φ '' V, relativeMap Φ (fun x => Φ (g x)) V z = z := fun z hz =>
    relativeMap_eq_self (fun x _ hx => by rw [hgfix x hx]) fun hL => hz (image_mono hLV hL)
  by_cases hy : y ∈ Φ '' V <;> by_cases hy' : y' ∈ Φ '' V
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨x', hx', rfl⟩ := hy'
    rw [relativeMap_apply hΦi hx, relativeMap_apply hΦi hx'] at h
    rw [hgi (hΦi (hgV hx) (hgV hx') h)]
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [relativeMap_apply hΦi hx, hout _ hy'] at h
    exact absurd ⟨_, hgV hx, h⟩ hy'
  · obtain ⟨x', hx', rfl⟩ := hy'
    rw [relativeMap_apply hΦi hx', hout _ hy] at h
    exact absurd ⟨_, hgV hx', h.symm⟩ hy
  · rwa [hout _ hy, hout _ hy'] at h

include hΦ hV hΦi hΦd hLc hLV in
/-- A map carried by an embedded open set of space keeps the orientation when it does there. -/
theorem det3_relativeMap_pos {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hgfix : ∀ x ∉ L, g x = x)
    (hg : ContDiff ℝ ∞ g) (hgV : MapsTo g V V)
    (hsm : ContDiff ℝ ∞ (relativeMap Φ (fun x => Φ (g x)) V))
    (hgd : ∀ x, 0 < det3 (fderiv ℝ g x (1, 0, 0)) (fderiv ℝ g x (0, 1, 0))
      (fderiv ℝ g x (0, 0, 1))) (y : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (relativeMap Φ (fun x => Φ (g x)) V) y (1, 0, 0))
      (fderiv ℝ (relativeMap Φ (fun x => Φ (g x)) V) y (0, 1, 0))
      (fderiv ℝ (relativeMap Φ (fun x => Φ (g x)) V) y (0, 0, 1)) := by
  set S := relativeMap Φ (fun x => Φ (g x)) V with hS
  by_cases hy : y ∈ Φ '' L
  · obtain ⟨x, hx, rfl⟩ := hy
    have hxV := hLV hx
    have hev : (fun z => S (Φ z)) =ᶠ[𝓝 x] fun z => Φ (g z) :=
      Filter.eventually_of_mem (hV.mem_nhds hxV) fun z hz =>
        relativeMap_apply (Θ := fun x => Φ (g x)) hΦi hz
    have hd := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_comp x (hsm.differentiable (by simp) _) (hΦ.differentiable (by simp) x),
      fderiv_fun_comp x (hΦ.differentiable (by simp) (g x)) (hg.differentiable (by simp) x)] at hd
    have e := fun v => congrArg (fun T => T v) hd
    simp only [ContinuousLinearMap.comp_apply] at e
    have hprod := det3_map (fderiv ℝ S (Φ x)) (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1))
    rw [e, e, e, det3_map] at hprod
    exact pos_of_mul_pos_left (hprod ▸ mul_pos (hΦd _ (hgV hxV)) (hgd x)) (hΦd x hxV).le
  · have hev : S =ᶠ[𝓝 y] id :=
      Filter.eventually_of_mem ((hLc.image hΦ.continuous).isClosed.isOpen_compl.mem_nhds hy)
        fun z hz => relativeMap_eq_self (fun x _ hx => by rw [hgfix x hx]) hz
    rw [hev.fderiv_eq, fderiv_id]
    simp [det3]

end RelativeMap

/-- An embedded square extends to an embedded tube inside an open set around it. -/
theorem exists_squareTube {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (himm : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q)) (hinj : InjOn κ unitSquare)
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hsub : κ '' unitSquare ⊆ O) :
    ∃ (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ)), ContDiff ℝ ∞ Φ ∧ IsOpen V ∧
      (∀ q ∈ unitSquare, flatSquare q ∈ V) ∧ InjOn Φ V ∧ MapsTo Φ V O ∧
      (∀ x ∈ V, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
        (fderiv ℝ Φ x (0, 0, 1))) ∧
      ∀ q, Φ (flatSquare q) = κ q := by
  set N : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => spaceCross (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1))
    with hN
  have hd : ∀ u : ℝ × ℝ, ContDiff ℝ ∞ fun q => fderiv ℝ κ q u := fun u =>
    (hκ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hNs : ContDiff ℝ ∞ N := by
    have h1 := hd (1, 0)
    have h2 := hd (0, 1)
    exact ((h1.snd.fst.mul h2.snd.snd).sub (h1.snd.snd.mul h2.snd.fst)).prodMk
      (((h1.snd.snd.mul h2.fst).sub (h1.fst.mul h2.snd.snd)).prodMk
        ((h1.fst.mul h2.snd.fst).sub (h1.snd.fst.mul h2.fst)))
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => κ (x.1, x.2.1) + x.2.2 • N (x.1, x.2.1) with hΦ
  have hpr : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hΦs : ContDiff ℝ ∞ Φ :=
    (hκ.comp hpr).add ((contDiff_snd.comp contDiff_snd).smul (hNs.comp hpr))
  have hflat : ∀ q, Φ (flatSquare q) = κ q := fun q => by simp [hΦ, flatSquare]
  -- at the square the differential keeps the orientation
  set K : Set (ℝ × ℝ × ℝ) := flatSquare '' unitSquare with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hdet : ∀ x ∈ K, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
      (fderiv ℝ Φ x (0, 0, 1)) := by
    rintro _ ⟨q, hq, rfl⟩
    have hκd : DifferentiableAt ℝ κ ((flatSquare q).1, (flatSquare q).2.1) :=
      (hκ.differentiable (by simp)).differentiableAt
    have hNd : DifferentiableAt ℝ N ((flatSquare q).1, (flatSquare q).2.1) :=
      (hNs.differentiable (by simp)).differentiableAt
    set P : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hP
    have hz : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (flatSquare q) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => κ (x.1, x.2.1)) _ (flatSquare q) :=
      HasFDerivAt.comp (g := κ) (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (flatSquare q)
        hκd.hasFDerivAt P.hasFDerivAt
    have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => N (x.1, x.2.1)) _ (flatSquare q) :=
      HasFDerivAt.comp (g := N) (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (flatSquare q)
        hNd.hasFDerivAt P.hasFDerivAt
    have h : HasFDerivAt Φ _ (flatSquare q) := h1.add (hz.smul h2)
    rw [h.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, hP,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      flatSquare, zero_smul, zero_add, add_zero, one_smul,
      show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero]
    set u := fderiv ℝ κ q (1, 0) with hu
    set v := fderiv ℝ κ q (0, 1) with hv
    have e : det3 u v (N q) = pairing (spaceCross u v) (spaceCross u v) := by
      simp [hN, ← hu, ← hv, det3, pairing, spaceCross]
      ring
    rw [e]
    refine pairing_self_pos fun h0 => ?_
    simp only [spaceCross, Prod.mk_eq_zero] at h0
    obtain ⟨h1, h2, h3⟩ := h0
    have hlin : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have : fderiv ℝ κ q (a, b) = fderiv ℝ κ q 0 := by
        rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul,
          map_zero]
        exact hab
      simpa using himm q hq this
    have hv0 : v ≠ 0 := fun e => by simpa using hlin 0 1 (by rw [e]; simp)
    refine hv0 (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (hlin v.1 (-u.1) (by ext <;> simp <;> linarith)).1
    · exact (hlin v.2.1 (-u.2.1) (by ext <;> simp <;> linarith)).1
    · exact (hlin v.2.2 (-u.2.2) (by ext <;> simp <;> linarith)).1
  -- an open set where the tube is embedded
  obtain ⟨V₀, hV₀, hKV₀, hinjV⟩ : ∃ V₀, IsOpen V₀ ∧ K ⊆ V₀ ∧ InjOn Φ V₀ := by
    refine InjOn.exists_isOpen_superset (f := Φ) ?_ hKc
      (fun x _ => hΦs.continuous.continuousAt) fun x hx => ?_
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      rw [hflat, hflat] at h
      rw [hinj ha hb h]
    · obtain ⟨P, hxP, hPΦ, -⟩ := exists_localInverse_space hΦs (hdet x hx)
      exact ⟨P.source, P.open_source.mem_nhds hxP, fun a ha b hb hab =>
        P.injOn ha hb (by rw [hPΦ a ha, hPΦ b hb, hab])⟩
  set D : Set (ℝ × ℝ × ℝ) := {x | 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
    (fderiv ℝ Φ x (0, 0, 1))} with hD
  have hDo : IsOpen D := by
    have hc : ∀ u : ℝ × ℝ × ℝ, Continuous fun x => fderiv ℝ Φ x u := fun u =>
      (hΦs.continuous_fderiv (by simp)).clm_apply continuous_const
    refine isOpen_lt continuous_const ?_
    unfold det3
    have := hc (1, 0, 0)
    have := hc (0, 1, 0)
    have := hc (0, 0, 1)
    fun_prop
  refine ⟨Φ, V₀ ∩ D ∩ Φ ⁻¹' O, hΦs, (hV₀.inter hDo).inter (hO.preimage hΦs.continuous),
    fun q hq => ⟨⟨hKV₀ ⟨q, hq, rfl⟩, hdet _ ⟨q, hq, rfl⟩⟩, ?_⟩, hinjV.mono fun x hx => hx.1.1,
    fun x hx => hx.2, fun x hx => hx.1.2, hflat⟩
  show Φ (flatSquare q) ∈ O
  rw [hflat]
  exact hsub ⟨q, hq, rfl⟩

/-- **Contracting an embedded square.** A smooth family of maps of space, the identity outside a
compact subset of a given open set around an embedded square, moves the point of parameter `q`
of the square to the one of parameter `squareContract m q` at each `m` in `[0, 1)`, is injective
and keeps the orientation there, and is the identity at `m = 0`. -/
theorem exists_squareShrink {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (himm : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q)) (hinj : InjOn κ unitSquare)
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hsub : κ '' unitSquare ⊆ O) :
    ∃ (S : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ => S w.1 w.2) ∧ IsCompact K ∧ K ⊆ O ∧
      κ '' unitSquare ⊆ K ∧ (∀ m, ∀ y ∉ K, S m y = y) ∧ S 0 = id ∧
      (∀ m ∈ Ico (0 : ℝ) 1, Function.Injective (S m) ∧ ∀ y,
        0 < det3 (fderiv ℝ (S m) y (1, 0, 0)) (fderiv ℝ (S m) y (0, 1, 0))
          (fderiv ℝ (S m) y (0, 0, 1))) ∧
      ∀ m ∈ Ico (0 : ℝ) 1, ∀ q ∈ unitSquare, S m (κ q) = κ (squareContract m q) := by
  obtain ⟨Φ, V, hΦ, hV, hflatV, hΦi, hΦO, hΦd, hflat⟩ := exists_squareTube hκ himm hinj hO hsub
  -- a box in the tube
  obtain ⟨η, hη, hbox⟩ : ∃ η > 0,
      Icc (((0 : ℝ), (0 : ℝ), (0 : ℝ)) - (η, η, η)) ((1, 1, 0) + (η, η, η)) ⊆ V := by
    have hK : IsCompact (flatSquare '' unitSquare) := (isCompact_Icc.prod isCompact_Icc).image
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    obtain ⟨δ, hδ, hsubV⟩ := hK.exists_cthickening_subset_open hV (by
      rintro _ ⟨q, hq, rfl⟩
      exact hflatV q hq)
    refine ⟨δ, hδ, fun x hx => hsubV ?_⟩
    obtain ⟨⟨x1, x2, x3⟩, u1, u2, u3⟩ := hx
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at x1 x2 x3 u1 u2 u3
    refine Metric.mem_cthickening_of_dist_le x
      (flatSquare (max 0 (min 1 x.1), max 0 (min 1 x.2.1))) δ _ ⟨_, ⟨clamp_mem _, clamp_mem _⟩,
        rfl⟩ ?_
    simp only [flatSquare, Prod.dist_eq, Real.dist_eq, max_le_iff, sub_zero]
    exact ⟨abs_sub_clamp_le hδ.le (by linarith) u1, abs_sub_clamp_le hδ.le (by linarith) u2,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  set L : Set (ℝ × ℝ × ℝ) :=
    Icc (((0 : ℝ), (0 : ℝ), (0 : ℝ)) - (η, η, η)) ((1, 1, 0) + (η, η, η)) with hL
  set g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun m =>
    boxSqueeze η (0, 0, 0) (1, 1, 0) (1 / 2, 1 / 2, 0) m with hg
  have hgs : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ × ℝ => g w.1 w.2 := contDiff_boxSqueeze η _ _ _
  have hgfix : ∀ m, ∀ x ∉ L, g m x = x := fun m x hx => by
    refine boxSqueeze_eq_self hη fun hw => hx ?_
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hw
    exact ⟨⟨h1.le, h3.le, h5.le⟩, h2.le, h4.le, h6.le⟩
  have hac : (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 0 := by norm_num
  have hcb : (1 / 2 : ℝ) ≤ 1 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 := by norm_num
  have hgi : ∀ m ∈ Ico (0 : ℝ) 1, Function.Injective (g m) := fun m hm =>
    boxSqueeze_injective hη (a := (0, 0, 0)) (b := (1, 1, 0)) (c := (1 / 2, 1 / 2, 0)) hac hcb hm
  set S : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun m => relativeMap Φ (fun x => Φ (g m x)) V with hS
  have hSfix : ∀ m, ∀ y ∉ Φ '' L, S m y = y := fun m y hy =>
    relativeMap_eq_self (fun x _ hx => by rw [hgfix m x hx]) hy
  have hSapp : ∀ m, ∀ x ∈ V, S m (Φ x) = Φ (g m x) := fun m x hx => relativeMap_apply hΦi hx
  have hgV : ∀ m ∈ Ico (0 : ℝ) 1, MapsTo (g m) V V := fun m hm x hx => by
    by_contra hout
    have e := hgi m hm (hgfix m (g m x) fun h => hout (hbox h))
    rw [e] at hout
    exact hout hx
  have hLc : IsCompact L := isCompact_Icc
  have hclosed : IsClosed (Φ '' L) := (hLc.image hΦ.continuous).isClosed
  have hsm : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ × ℝ => S w.1 w.2 :=
    contDiff_relativeMap_space hΦ hV hΦi hΦd hLc hbox hgs hgfix
  refine ⟨S, Φ '' L, hsm, hLc.image hΦ.continuous,
    image_subset_iff.2 fun x hx => hΦO (hbox hx), ?_, hSfix, ?_, fun m hm => ⟨?_, fun y => ?_⟩,
    fun m hm q hq => ?_⟩
  · rintro _ ⟨q, ⟨⟨q1, q2⟩, q3, q4⟩, rfl⟩
    refine ⟨flatSquare q, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, hflat q⟩ <;>
      simp [flatSquare] <;> linarith
  · funext y
    by_cases hy : y ∈ Φ '' L
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hSapp 0 x (hbox hx)]
      simp [hg, boxSqueeze_zero]
    · exact hSfix 0 y hy
  · exact relativeMap_injective_space hΦi hbox (hgi m hm) (hgV m hm) (hgfix m)
  · exact det3_relativeMap_pos hΦ hV hΦi hΦd hLc hbox (hgfix m)
      (contDiff_boxSqueeze_right η _ _ _ m) (hgV m hm)
      ((hsm.comp (contDiff_const.prodMk contDiff_id)))
      (det3_fderiv_boxSqueeze_pos hη (a := (0, 0, 0)) (b := (1, 1, 0)) (c := (1 / 2, 1 / 2, 0))
        hac hcb hm) y
  · have hm' := boxSqueeze_eq hη (a := (0, 0, 0)) (b := (1, 1, 0)) (c := (1 / 2, 1 / 2, 0)) hac hcb
      hm (x := flatSquare q) hq.1 hq.2 ⟨le_rfl, le_rfl⟩
    rw [← hflat q, hSapp m _ (hflatV q hq)]
    simp only [hg, hm']
    rw [← hflat]
    congr 1
    ext <;> simp [flatSquare, squareContract]

end RibbonGraphB

end
