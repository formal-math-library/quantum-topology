import Canon.Other.Proofs.KnotPolynomial.SeifertMatrix
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Collar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Carrier
import Canon.Other.Proofs.Lemmas.Knot.GenusRank.Carrier
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Subpath

/-!
# Continuously differentiable loops on a Seifert surface

Around each of its points a Seifert surface is the preimage of a convex piece of a plane under a
change of coordinates with continuously differentiable inverse. Hence every loop on it is
homotopic to a continuously differentiable one, and a basis of the first homology gives a
Seifert matrix.

## Main results

* `Canon.SeifertSurface.exists_simplyConnected_nhds`
* `Canon.SeifertSurface.exists_contDiff_loopClass`
* `Canon.SeifertSurface.exists_isSeifertMatrix_of_free`
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology
open Set Filter Real

namespace Canon

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- Euclidean three-space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- Coordinates in which a surface cut out by `f = 0` and `0 ≤ h`, with the derivatives of `f` and
`h` independent at a point of it, is a convex piece of a plane, inside any neighbourhood of the
point. -/
lemma exists_convex_chart_aux {V S O : Set Space} {f h : Space → ℝ} {x n w : Space}
    (hV : IsOpen V) (hxV : x ∈ V) (hS : ∀ y ∈ V, y ∈ S ↔ f y = 0 ∧ 0 ≤ h y)
    (hf : ContDiffOn ℝ ∞ f V) (hh : ContDiffOn ℝ ∞ h V) (hn : fderiv ℝ f x n ≠ 0)
    (hw : fderiv ℝ f x w = 0) (hw' : fderiv ℝ h x w ≠ 0) (hO : O ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph Space Space, x ∈ e.source ∧ e.source ⊆ O ∧
      Convex ℝ (e '' (S ∩ e.source)) ∧ ∀ z ∈ e.target, ContDiffAt ℝ 1 e.symm z := by
  set φ₁ := fderiv ℝ f x with hφ₁
  set φ₂ := fderiv ℝ h x with hφ₂
  set P : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space - φ₁.smulRight ((φ₁ n)⁻¹ • n) -
    ((φ₂ w)⁻¹ • (φ₂ - (φ₂ n / φ₁ n) • φ₁)).smulRight w with hP
  have hP₁ : ∀ v, φ₁ (P v) = 0 := fun v => by
    simp [hP, hw]; field_simp; ring
  have hP₂ : ∀ v, φ₂ (P v) = 0 := fun v => by
    simp [hP]; field_simp; ring
  set Φ : Space → Space := fun y => P (y - x) + f y • n + h y • w with hΦ
  have hΦc : ContDiffOn ℝ ∞ Φ V :=
    ((P.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.add
      (hf.smul contDiffOn_const)).add (hh.smul contDiffOn_const)
  have hd : HasFDerivAt Φ (P + φ₁.smulRight n + φ₂.smulRight w) x := by
    refine ((P.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).add
      (((hf.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt.smul_const n)).add
      (((hh.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt.smul_const w)
  have hinj : Function.Injective (P + φ₁.smulRight n + φ₂.smulRight w) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    simp only [add_apply, ContinuousLinearMap.smulRight_apply] at hv
    have h1 : φ₁ v = 0 := by
      have := congrArg φ₁ hv
      simpa [hP₁, hw, hn] using this
    have h2 : φ₂ v = 0 := by
      have := congrArg φ₂ hv
      simpa [hP₂, h1, hw'] using this
    simpa [hP, h1, h2] using hv
  let A : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (P + φ₁.smulRight n + φ₂.smulRight w).toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩)
  have hA : HasFDerivAt Φ (A : Space →L[ℝ] Space) x := by
    rw [show (A : Space →L[ℝ] Space) = P + φ₁.smulRight n + φ₂.smulRight w from
      ContinuousLinearMap.ext fun v => rfl]
    exact hd
  have hΦx : ContDiffAt ℝ ∞ Φ x := hΦc.contDiffAt (hV.mem_nhds hxV)
  let e₀ := hΦx.toOpenPartialHomeomorph Φ hA (by simp)
  have hinv : ∀ᶠ y in 𝓝 x, fderiv ℝ Φ y ∈ range ((↑) : (Space ≃L[ℝ] Space) → Space →L[ℝ] Space) :=
    ((hΦc.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hxV))
      |>.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A, hA.fderiv.symm⟩)
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hV.mem_nhds hxV) hO) hinv)
  let e₁ := e₀.restrOpen W hW
  have hx₁ : x ∈ e₁.source := ⟨hΦx.mem_toOpenPartialHomeomorph_source hA (by simp), hxW⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e₁.open_target (Φ x) (e₁.map_source hx₁)
  let e : OpenPartialHomeomorph Space Space := (e₁.symm.restrOpen _ (Metric.isOpen_ball (x := Φ x) (ε := r))).symm
  have hsrc : ∀ y, y ∈ e.source → (y ∈ V ∧ y ∈ O) ∧
      fderiv ℝ Φ y ∈ range ((↑) : (Space ≃L[ℝ] Space) → Space →L[ℝ] Space) := fun y hy => by
    have hy' : y ∈ e₁.source := (show y ∈ e₁.source ∩ e₁ ⁻¹' Metric.ball (Φ x) r from by
      simpa [e] using hy).1
    exact hWsub hy'.2
  have htgt : e.target = Metric.ball (Φ x) r := by
    change e₁.target ∩ Metric.ball (Φ x) r = _
    exact inter_eq_right.2 hball
  have he : ∀ y, e y = Φ y := fun y => rfl
  have hfh : ∀ y, φ₁ (Φ y) = f y * φ₁ n ∧ φ₂ (Φ y) = f y * φ₂ n + h y * φ₂ w := fun y => by
    simp [hΦ, hP₁, hP₂, hw, -map_sub]
  refine ⟨e, ?_, fun y hy => (hsrc y hy).1.2, ?_, fun z hz => ?_⟩
  · simpa [e] using ⟨hx₁, show Φ x ∈ Metric.ball (Φ x) r from Metric.mem_ball_self hr⟩
  · have himage : e '' (S ∩ e.source) =
        Metric.ball (Φ x) r ∩ ({z | φ₁ z = 0} ∩ {z | 0 ≤ ((φ₂ w)⁻¹ • φ₂) z}) := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyS, hy⟩, rfl⟩
        obtain ⟨hfy, hhy⟩ := (hS y (hsrc y hy).1.1).1 hyS
        refine ⟨htgt ▸ e.map_source hy, ?_, ?_⟩
        · simp [he, (hfh y).1, hfy]
        · simp only [mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, he,
            (hfh y).2, hfy, zero_mul, zero_add]
          rwa [mul_comm (h y), inv_mul_cancel_left₀ hw']
      · rintro ⟨hz, h1, h2⟩
        rw [← htgt] at hz
        obtain ⟨hy, hyz⟩ := And.intro (e.map_target hz) (e.right_inv hz)
        refine ⟨e.symm z, ⟨(hS _ (hsrc _ hy).1.1).2 ?_, hy⟩, hyz⟩
        rw [← hyz, he] at h1 h2
        have hfy : f (e.symm z) = 0 := by
          have := (hfh (e.symm z)).1
          rw [show φ₁ (Φ (e.symm z)) = 0 from h1] at this
          exact (mul_eq_zero.1 this.symm).resolve_right hn
        refine ⟨hfy, ?_⟩
        simpa [(hfh _).2, hfy, mul_comm (h _), inv_mul_cancel_left₀ hw'] using h2
    rw [himage]
    exact (convex_ball _ _).inter ((convex_hyperplane φ₁.isBoundedLinearMap.toIsLinearMap 0).inter
      (convex_halfSpace_ge ((φ₂ w)⁻¹ • φ₂).isBoundedLinearMap.toIsLinearMap 0))
  · obtain ⟨⟨hyV, -⟩, B, hB⟩ := hsrc _ (e.map_target hz)
    have hc := hΦc.contDiffAt (hV.mem_nhds hyV)
    exact e.contDiffAt_symm hz (f₀' := B) (hB ▸ (hc.differentiableAt (by simp)).hasFDerivAt)
      (hc.of_le (by simp))

/-- Around each of its points, inside any neighbourhood, a Seifert surface has coordinates in
which it is convex, with continuously differentiable inverse. -/
theorem exists_convex_chart {x : Space} (hx : x ∈ F.carrier) {O : Set Space} (hO : O ∈ 𝓝 x) :
    ∃ e : OpenPartialHomeomorph Space Space, x ∈ e.source ∧ e.source ⊆ O ∧
      Convex ℝ (e '' (F.carrier ∩ e.source)) ∧ ∀ z ∈ e.target, ContDiffAt ℝ 1 e.symm z := by
  obtain ⟨V, hV, hxV, f, h, hf, hh, hcar, himg, hn, hw⟩ := F.exists_adapted_chart hx
  have hS : ∀ y ∈ V, y ∈ F.carrier ↔ f y = 0 ∧ 0 ≤ h y := fun y hy =>
    ⟨fun hyc => ((Set.ext_iff.1 hcar y).1 ⟨hyc, hy⟩).2,
      fun h' => ((Set.ext_iff.1 hcar y).2 ⟨hy, h'⟩).1⟩
  obtain ⟨hfx, hhx⟩ := (hS x hxV).1 hx
  have hdn := (hn x ⟨hx, hxV⟩).1.ne'
  rcases hhx.eq_or_lt with h0 | h0
  · obtain ⟨w, hw1, hw2⟩ := hw x ⟨((Set.ext_iff.1 himg x).2 ⟨hxV, hfx, h0.symm⟩).1, hxV⟩
    exact exists_convex_chart_aux hV hxV hS hf hh hdn hw1 hw2.ne' hO
  · obtain ⟨w, hwk, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := (fderiv ℝ f x).toLinearMap) (by simp))
    set k : Space → ℝ := fun y => ⟪w, y - x⟫ + 1 with hk
    have hkc : ContDiff ℝ ∞ k := (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).add
      contDiff_const
    have hV' : IsOpen (V ∩ h ⁻¹' Ioi 0 ∩ k ⁻¹' Ioi 0) :=
      (hh.continuousOn.isOpen_inter_preimage hV isOpen_Ioi).inter
        (isOpen_Ioi.preimage hkc.continuous)
    have hd : fderiv ℝ k x w = ⟪w, w⟫ := by
      have : HasFDerivAt k (innerSL ℝ w) x := by
        simpa [hk] using (((innerSL ℝ w).hasFDerivAt).comp x
          ((hasFDerivAt_id x).sub_const x)).add_const (1 : ℝ)
      rw [this.fderiv]
      rfl
    refine exists_convex_chart_aux hV' ⟨⟨hxV, h0⟩, by simp [hk]⟩ (h := k) (fun y hy => ?_)
      (hf.mono fun y hy => hy.1.1) hkc.contDiffOn hdn (w := w) hwk
      (by rw [hd]; exact inner_self_ne_zero.2 hw0) hO
    rw [hS y hy.1.1]
    exact and_congr_right fun _ => iff_of_true (le_of_lt hy.1.2) (le_of_lt hy.2)

/-- A path on a Seifert surface is homotopic to a continuously differentiable one that stands
still at both ends. -/
def HasContDiffPath {a b : F.carrier} (p : Path a b) : Prop :=
  ∃ γ : ℝ → Space, ContDiff ℝ 1 γ ∧ (∀ t ≤ 0, γ t = a) ∧ (∀ t, 1 ≤ t → γ t = b) ∧
    ∃ q : Path a b, (∀ t : unitInterval, (q t : Space) = γ t) ∧ p.Homotopic q

variable {F}

/-- The constant path is continuously differentiable. -/
lemma hasContDiffPath_refl (a : F.carrier) : F.HasContDiffPath (Path.refl a) :=
  ⟨fun _ => a, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, Path.refl a, fun _ => rfl,
    .refl _⟩

/-- The property depends only on the homotopy class. -/
lemma HasContDiffPath.of_homotopic {a b : F.carrier} {p p' : Path a b} (h : F.HasContDiffPath p)
    (hp : p.Homotopic p') : F.HasContDiffPath p' := by
  obtain ⟨γ, hγ, h0, h1, q, hq, hpq⟩ := h
  exact ⟨γ, hγ, h0, h1, q, hq, hp.symm.trans hpq⟩

/-- Two such paths can be joined, as each stands still at its ends. -/
lemma HasContDiffPath.trans {a b c : F.carrier} {p : Path a b} {p' : Path b c}
    (h : F.HasContDiffPath p) (h' : F.HasContDiffPath p') : F.HasContDiffPath (p.trans p') := by
  obtain ⟨γ, hγ, h0, h1, q, hq, hpq⟩ := h
  obtain ⟨γ', hγ', h0', h1', q', hq', hpq'⟩ := h'
  refine ⟨fun t => γ (2 * t) + γ' (2 * t - 1) - b,
    ((hγ.comp (contDiff_const.mul contDiff_id)).add
      (hγ'.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const,
    fun t ht => ?_, fun t ht => ?_, q.trans q', fun t => ?_, hpq.hcomp hpq'⟩
  · simp [h0 (2 * t) (by linarith), h0' (2 * t - 1) (by linarith)]
  · simp [h1 (2 * t) (by linarith), h1' (2 * t - 1) (by linarith)]
  · simp only [Path.trans_apply]
    split_ifs with ht
    · rw [hq, h0' (2 * (t : ℝ) - 1) (by linarith)]
      simp
    · rw [hq', h1 (2 * (t : ℝ)) (by linarith)]
      simp

variable (F)

/-- Every point of a Seifert surface has arbitrarily small simply connected open neighbourhoods in
which every path is homotopic to a continuously differentiable one. -/
theorem exists_simplyConnected_nhds (x : F.carrier) {O : Set F.carrier} (hO : O ∈ 𝓝 x) :
    ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U ∧
      ∀ (a b : F.carrier) (p : Path a b), (∀ t, p t ∈ U) → F.HasContDiffPath p := by
  obtain ⟨O', hO', hsub⟩ := mem_nhds_subtype _ x O |>.1 hO
  obtain ⟨e, hxe, heO, hconv, hsymm⟩ := F.exists_convex_chart x.2 hO'
  set U : Set F.carrier := Subtype.val ⁻¹' e.source
  set C := e '' (F.carrier ∩ e.source)
  have hC : ∀ z ∈ C, z ∈ e.target ∧ e.symm z ∈ F.carrier ∩ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨e.map_source hy.2, by rwa [e.left_inv hy.2]⟩
  let Ψ : U ≃ₜ C :=
    { toFun := fun y => ⟨e (y.1 : Space), _, ⟨y.1.2, y.2⟩, rfl⟩
      invFun := fun z => ⟨⟨e.symm (z : Space), (hC z z.2).2.1⟩, (hC z z.2).2.2⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (e.left_inv y.2))
      right_inv := fun z => Subtype.ext (e.right_inv (hC z z.2).1)
      continuous_toFun := (e.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2).subtype_mk _
      continuous_invFun := ((e.continuousOn_symm.comp_continuous continuous_subtype_val
        fun z => (hC z z.2).1).subtype_mk _).subtype_mk _ }
  have : ContractibleSpace C := hconv.contractibleSpace ⟨_, _, ⟨x.2, hxe⟩, rfl⟩
  have hsc : SimplyConnectedSpace U :=
    have := Ψ.contractibleSpace
    inferInstance
  refine ⟨U, fun y hy => hsub (heO hy), e.open_source.preimage continuous_subtype_val, hxe, hsc,
    fun a b p hp => ?_⟩
  have ha : a ∈ U := p.source ▸ hp 0
  have hb : b ∈ U := p.target ▸ hp 1
  let c : ℝ → Space := fun t =>
    (1 - smoothTransition t) • e (a : Space) + smoothTransition t • e (b : Space)
  have hc : ∀ t, c t ∈ C := fun t =>
    hconv ⟨a, ⟨a.2, ha⟩, rfl⟩ ⟨b, ⟨b.2, hb⟩, rfl⟩ (sub_nonneg.2 (smoothTransition.le_one t))
      (smoothTransition.nonneg t) (by ring)
  have hcd : ContDiff ℝ 1 c :=
    ((contDiff_const.sub smoothTransition.contDiff).smul contDiff_const).add
      (smoothTransition.contDiff.smul contDiff_const)
  have h0 : ∀ t ≤ 0, e.symm (c t) = a := fun t ht => by
    simp [c, smoothTransition.zero_of_nonpos ht, e.left_inv ha]
  have h1 : ∀ t, 1 ≤ t → e.symm (c t) = b := fun t ht => by
    simp [c, smoothTransition.one_of_one_le ht, e.left_inv hb]
  let q : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    { toFun := fun t => Ψ.symm ⟨c t, hc t⟩
      continuous_toFun := Ψ.symm.continuous.comp
        ((hcd.continuous.comp continuous_subtype_val).subtype_mk _)
      source' := Subtype.ext (Subtype.ext (h0 _ le_rfl))
      target' := Subtype.ext (Subtype.ext (h1 _ le_rfl)) }
  let p' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  exact ⟨fun t => e.symm (c t),
    contDiff_iff_contDiffAt.2 fun t => (hsymm _ (hC _ (hc t)).1).comp t hcd.contDiffAt, h0, h1,
    q.map continuous_subtype_val, fun t => rfl,
    (Path.ext rfl : p'.map continuous_subtype_val = p) ▸
      (SimplyConnectedSpace.paths_homotopic p' q).map ⟨Subtype.val, continuous_subtype_val⟩⟩

/-- Every path on a Seifert surface is homotopic to a continuously differentiable one. -/
theorem hasContDiffPath {x y : F.carrier} (p : Path x y) : F.HasContDiffPath p := by
  choose U hUO hU hxU hsc hpath using fun z => F.exists_simplyConnected_nhds z univ_mem
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z => p ⁻¹' U z) (fun z => (hU z).preimage p.continuous)
    (fun s _ => mem_iUnion.2 ⟨p s, hxU _⟩)
  have hstep : ∀ k, F.HasContDiffPath (p.subpath 0 (t k)) := fun k => by
    induction k with
    | zero => rw [ht0, Path.subpath_self]; exact hasContDiffPath_refl _
    | succ k ih =>
      obtain ⟨z, hz⟩ := hc k
      refine (ih.trans (hpath z _ _ (p.subpath (t k) (t (k + 1))) fun s => ?_)).of_homotopic
        ⟨Path.Homotopy.subpathTransSubpath p _ _ _⟩
      obtain ⟨u, hu, hus⟩ := (Path.range_subpath_of_le p _ _ (htm (Nat.le_succ k))).subset ⟨s, rfl⟩
      exact hus ▸ hz hu
  have h := hstep n
  rw [hn n le_rfl, Path.subpath_zero_one] at h
  obtain ⟨γ, hγ, h0, h1, q, hq, hqp⟩ := h
  exact ⟨γ, hγ, fun s hs => by rw [h0 s hs, p.source], fun s hs => by rw [h1 s hs, p.target],
    q.cast p.source.symm p.target.symm, fun s => by simpa using hq s,
    hqp.pathCast p.source.symm p.target.symm⟩

/-- Every class of the first homology of a Seifert surface is the class of a continuously
differentiable closed curve through the base point. -/
theorem exists_contDiff_loopClass {x : F.carrier} (a : AbelianizedFundamentalGroup F.carrier x) :
    ∃ (γ : ℝ → Space) (hc : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1)
      (hm : ∀ t, γ t ∈ F.carrier) (h0 : γ 0 = x),
      F.loopClass γ hc.continuous hp hm h0 = a := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul a)
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = g :=
    Quotient.inductionOn g fun p => ⟨p, rfl⟩
  obtain ⟨γ, hγ, h0, h1, q, hq, hpq⟩ := F.hasContDiffPath p
  have hγI : ∀ t : unitInterval, γ (Int.fract (t : ℝ)) = q t := fun t => by
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [show t = (1 : unitInterval) from Subtype.ext h, Set.Icc.coe_one, Int.fract_one,
        h0 0 le_rfl, q.target]
    · rw [hq, Int.fract_eq_self.2 ⟨t.2.1, h⟩]
  have hc : ContDiff ℝ 1 fun t => γ (Int.fract t) := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    set m : ℝ := ((round t : ℤ) : ℝ) with hm
    refine ((((hγ.comp (contDiff_id.sub (contDiff_const (c := m)))).add
      (hγ.comp ((contDiff_id.sub (contDiff_const (c := m))).add (contDiff_const (c := (1 : ℝ)))))).sub
        (contDiff_const (c := (x : Space)))).contDiffAt).congr_of_eventuallyEq ?_
    have ht : t ∈ Ioo (m - 1) (m + 1) := by
      have := abs_le.1 (abs_sub_round t)
      constructor <;> linarith [this.1, this.2]
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simp only [Function.comp_apply, id]
    rcases lt_or_ge s m with hsm | hsm
    · rw [h0 (s - m) (by linarith), add_sub_cancel_left]
      congr 1
      exact Int.fract_eq_iff.2 ⟨by linarith [hs.1], by linarith, round t - 1, by
        push_cast; rw [hm]; ring⟩
    · rw [h1 (s - m + 1) (by linarith), add_sub_cancel_right]
      congr 1
      exact Int.fract_eq_iff.2 ⟨by linarith, by linarith [hs.2], round t, by rw [hm]; ring⟩
  refine ⟨fun t => γ (Int.fract t), hc, fun t => by simp [Int.fract_add_one], fun t => ?_,
    by simpa using h0 0 le_rfl, ?_⟩
  · beta_reduce
    rw [show γ (Int.fract t) = q ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ from (hq ⟨_, _⟩).symm]
    exact (q _).2
  · refine congrArg abelianizedClass (congrArg FundamentalGroup.fromPath
      ((congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext (hγI t)))).trans
        (Path.Homotopic.Quotient.eq.2 hpq.symm)))

/-- Any finite family of continuously differentiable closed curves on the surface has a matrix
of linking numbers with its push-offs. -/
theorem exists_hasLinkingMatrix {n : ℕ} {γ : Fin n → ℝ → Space}
    (hc : ∀ i, ContDiff ℝ 1 (γ i)) (hp : ∀ i, Function.Periodic (γ i) 1)
    (hm : ∀ i t, γ i t ∈ F.carrier) :
    ∃ S : Matrix (Fin n) (Fin n) ℤ, F.HasLinkingMatrix γ S := by
  obtain ⟨δ, ⟨hinj, -⟩, hδ⟩ := (F.eventually_collar.and self_mem_nhdsWithin).exists
  have hN : ∀ j, ContDiff ℝ 1 fun t => F.normal (γ j t) := fun j =>
    F.contDiff_normal_comp (hc j) (hm j)
  have hdis : ∀ i j, ∀ s : Ioo (0 : ℝ) δ,
      AreDisjointLoops (γ i) fun t => F.pushOff s (γ j t) := fun i j s =>
    { contDiff_left := hc i
      contDiff_right := (hc j).add ((hN j).const_smul (s : ℝ))
      periodic_left := hp i
      periodic_right := fun t => by simp only [hp j t]
      apply_ne := fun a b e => F.pushOff_notMem hinj (hm j b)
        ⟨by linarith [s.2.1, show (0 : ℝ) < δ from hδ], s.2.2⟩ s.2.1.ne' (e ▸ hm i a) }
  have hmid : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  refine ⟨fun i j => linkingNumber (hdis i j ⟨δ / 2, hmid⟩), fun i j => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
  refine ⟨hdis i j ⟨s, hs⟩, ?_⟩
  have : PreconnectedSpace (Ioo (0 : ℝ) δ) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hd : ∀ (s t : ℝ), deriv (fun u => F.pushOff s (γ j u)) t =
      deriv (γ j) t + s • deriv (fun u => F.normal (γ j u)) t := fun s t =>
    ((((hc j).differentiable one_ne_zero) t).hasDerivAt.add
      ((((hN j).differentiable one_ne_zero) t).hasDerivAt.const_smul s)).deriv
  refine linkingNumber_eq_of_eq_intCast _ ?_
  rw [linkingNumber_cast]
  refine gaussLinkingIntegral_eq_of_homotopy (X := Ioo (0 : ℝ) δ) (Γ := fun _ => γ i)
    (Δ := fun s t => F.pushOff s (γ j t)) ((hc i).continuous.comp continuous_snd)
    (((hc i).continuous_deriv le_rfl).comp continuous_snd) ?_ ?_ (hdis i j) ⟨s, hs⟩ ⟨δ / 2, hmid⟩
  · exact ((hc j).continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul ((hN j).continuous.comp continuous_snd))
  · simp only [hd]
    exact (((hc j).continuous_deriv le_rfl).comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (((hN j).continuous_deriv le_rfl).comp continuous_snd))

/-- A Seifert surface whose first homology is free has a Seifert matrix. -/
theorem exists_isSeifertMatrix_of_free (x : F.carrier)
    [Module.Free ℤ (AbelianizedFundamentalGroup F.carrier x)] :
    ∃ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℤ), F.IsSeifertMatrix S := by
  have : Module.Finite ℤ (AbelianizedFundamentalGroup F.carrier x) :=
    Module.Finite.iff_addGroup_fg.2 (F.firstHomology_fg x)
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℤ (AbelianizedFundamentalGroup F.carrier x)) :=
    ⟨_, ⟨Module.finBasis ℤ _⟩⟩
  choose γ hc hp hm h0 hγ using fun i => F.exists_contDiff_loopClass (b i)
  obtain ⟨S, hS⟩ := F.exists_hasLinkingMatrix hc hp hm
  refine ⟨n, S, x, γ, hc, hp, hm, h0, ?_, hS⟩
  simp only [hγ]
  have h : (fun c : Fin n → ℤ => ∑ i, c i • b i) = b.equivFun.symm :=
    funext fun c => (b.equivFun_symm_apply c).symm
  rw [h]
  exact b.equivFun.symm.bijective

end SeifertSurface

end Canon
