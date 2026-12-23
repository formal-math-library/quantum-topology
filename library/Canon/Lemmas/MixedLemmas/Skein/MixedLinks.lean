/-
The links between two links drawn by one diagram along two flows.
-/
import Canon.Lemmas.Supplements.SkeinClasses.LevelMotion
import Canon.Lemmas.Skein.Fibred.StrandGraph
import Canon.Lemmas.MixedLemmas.Skein.FlowTime
import Canon.Lemmas.MixedLemmas.Skein.UntwistedPart

/-!
# Links drawn along mixtures of two flows

A system of bands of a marked surface is lifted to the thickened surface by a height function and a
forward flow.  When its ends are short, its lifts along two forward flows are isotopic links: the
lifts along the mixtures of the two flows are links of the marked surface too.

## Main results

* `MixedLemmas.Skein.IsForwardFlow.exists_isotopicB_lift`: the lifts along two forward flows.
-/

open Set Filter Function Manifold
open _root_.Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace MixedLemmas.Skein

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {η : F → ℝ}

/-- The graph of a smooth function over a system of bands is a system of bands. -/
theorem isBandSystem_graph {n m : ℕ} {c : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F}
    (h : IsBandSystem I c a) (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η) :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (fun i p => (c i p, η (c i p)))
      fun j p => (a j p, η (a j p)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  set g : F → F × ℝ := fun x => (x, η x)
  have hg : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ g := contMDiff_id.prodMk hη
  have hi : Injective g := fun x y e => congrArg Prod.fst e
  have hd : ∀ x, Injective (mfderiv I (I.prod 𝓘(ℝ, ℝ)) g x) := fun x =>
    injective_mfderiv_of_leftInverse (hg.mdifferentiableAt (by simp)) mdifferentiableAt_fst
      fun _ => rfl
  have hb : ∀ x, g x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ↔ x ∈ I.boundary F := fun x =>
    TangleStack.mem_boundary_prod_real_iff
  refine ⟨h1.comp_of_injOn hg hi.injOn (fun x _ => hd x) fun x hx => ?_,
    fun j => hg.comp_contMDiffOn (h2 j), fun j p hp => ?_,
    fun j j' p hp p' hp' e => h4 j j' p hp p' hp' (hi e),
    fun j p hp => (hb _).trans (h5 j p hp), ?_⟩
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact Height.mem_interior_prod_real_iff.2 (h1.2.2.2.2 i s t ht)
  · have h7 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => g (a j q)) bandRect p =
        (mfderiv I (I.prod 𝓘(ℝ, ℝ)) g (a j p)).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect p) :=
      mfderiv_comp_mfderivWithin p (hg.mdifferentiableAt (by simp))
        ((h2 j).mdifferentiableOn (by simp) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)
    exact h7 ▸ (hd _).comp (h3 j p hp)
  · have h8 := TangleStack.bandSet_comp g c
    have h9 := TangleStack.arcBandSet_comp g a
    simp only [Function.comp_def] at h8 h9
    rw [h8, h9]
    exact (disjoint_image_iff hi).2 h6

end Graph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {φ φ' : ℝ → F → F}

/-- The shear of the thickened surface along a mixture of two forward flows: first along the second
flow for the part `τ` of the time, then along the first flow for the part `1 - τ`. -/
def IsForwardFlow.mixedShear (h : IsForwardFlow o B φ) (h' : IsForwardFlow o B φ') (τ : ℝ) :
    (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ) :=
  (h'.shear τ).trans (h.shear (1 - τ))

/-- A system of bands of a marked surface is lifted to a link along a mixture of two forward flows
when the height is constant on each end and only the middle of the end gets over a marked point. -/
theorem IsForwardFlow.isMarkedLinkParam_mixedShear [T2Space F] (h : IsForwardFlow o B φ)
    (h' : IsForwardFlow o B φ') (τ : ℝ) {η : F → ℝ} (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F} (hs : IsBandSystem (𝓡∂ 2) c a)
    (hc : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → η (a j p) = η (a j (p.1, 0)))
    (hB : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      (((h.mixedShear h' τ).symm (a j p, η (a j p))).1 ∈ B ↔ p.2 = 0)) :
    IsMarkedLinkParam (𝓡∂ 2) B (fun i p => (h.mixedShear h' τ).symm (c i p, η (c i p)))
      fun j p => (h.mixedShear h' τ).symm (a j p, η (a j p)) := by
  have hg := isBandSystem_graph hs hη
  have hh : ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      η (a j p) = η (a j q) := fun j p hp q hq e hpe => by
    rw [hc j p hp hpe, hc j q hq (e ▸ hpe), e]
  refine ⟨hg.comp_diffeomorph (h.mixedShear h' τ).symm, hh,
    fun j t ht => ⟨(t, 0), ⟨mem_bandRect_end ht (by norm_num), rfl,
      (hB j _ (mem_bandRect_end ht (by norm_num)) ht).2 rfl⟩, fun p hp =>
        Prod.ext hp.2.1 ((hB j p hp.1 (hp.2.1 ▸ ht)).1 hp.2.2)⟩,
    fun j => Supplements.isUntwistedBand_of_apply_snd (fun _ => rfl)
      (HalfPlaneBand.isBandSystem_single (hs.2.1 j) (hs.2.2.1 j)
        (fun p hp q hq e => (hs.2.2.2.1 j j p hp q hq e).2) (hs.2.2.2.2.1 j))
      (hη.comp_contMDiffOn (hs.2.1 j)).contDiffOn (hc j)⟩

/-- The lift of a point of the surface to the height that `η` has there, back along the flow `φ`. -/
def lift (φ : ℝ → F → F) (η : F → ℝ) (x : F) : F × ℝ := (φ (-Real.exp (η x)) x, η x)

/-- Heights at which all mixtures of two forward flows carry a marked point to the same place. -/
theorem IsForwardFlow.exists_mixed_height [T2Space F] (h : IsForwardFlow o B φ)
    (h' : IsForwardFlow o B φ') {b b' e : F} {s s' : ℝ} (hb : b ∈ B) (hb' : b' ∈ B)
    (he : φ (Real.exp s) b = e) (he' : φ' (Real.exp s') b' = e) :
    ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ l 0 = s ∧ l 1 = s' ∧ ∀ τ ∈ Icc (0 : ℝ) 1,
      φ ((1 - τ) * Real.exp (l τ)) (φ' (τ * Real.exp (l τ)) b) = e := by
  obtain rfl := h.eq_of_apply_eq h' hb hb' (Real.exp_pos s) (Real.exp_pos s') (he.trans he'.symm)
  obtain ⟨u, hu, hu0, hu1, hue⟩ := h.exists_mixed_time h' hb (Real.exp_pos s) (Real.exp_pos s')
    (he.trans he'.symm)
  obtain ⟨l, hl, hle⟩ := Fibred.exists_contDiff_eventuallyEq_of_Icc_subset
    (P := fun τ => Real.log (u τ)) (isOpen_lt continuous_const hu.continuous) zero_le_one
    (fun τ hτ => (hue τ hτ).1) fun τ hτ => (hu.contDiffAt).log (ne_of_gt hτ)
  have hlu : ∀ τ ∈ Icc (0 : ℝ) 1, l τ = Real.log (u τ) := fun τ hτ => (hle τ hτ).self_of_nhds
  refine ⟨l, hl, ?_, ?_, fun τ hτ => ?_⟩
  · rw [hlu 0 ⟨le_rfl, zero_le_one⟩, hu0, Real.log_exp]
  · rw [hlu 1 ⟨zero_le_one, le_rfl⟩, hu1, Real.log_exp]
  · rw [hlu τ hτ, Real.exp_log (hue τ hτ).1, (hue τ hτ).2, he]

/-- Near the common place the mixtures of two forward flows carry no other marked point there. -/
theorem IsForwardFlow.eventually_eq_of_mixed [T2Space F] (h : IsForwardFlow o B φ)
    (h' : IsForwardFlow o B φ') (hB : B.Finite) {b e : F} {l : ℝ → ℝ} (hl : Continuous l)
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, φ ((1 - τ) * Real.exp (l τ)) (φ' (τ * Real.exp (l τ)) b) = e) :
    ∀ᶠ y in 𝓝 e, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ B,
      φ ((1 - τ) * Real.exp (l τ)) (φ' (τ * Real.exp (l τ)) x) = y → x = b := by
  set g : F → ℝ → F := fun x τ => φ ((1 - τ) * Real.exp (l τ)) (φ' (τ * Real.exp (l τ)) x)
  have hg : ∀ x, Continuous (g x) := fun x => by
    have h1 := h.1.continuous
    have h2 := h'.1.continuous
    fun_prop
  have hK : IsCompact (⋃ x ∈ B \ {b}, g x '' Icc 0 1) :=
    (hB.subset sdiff_subset).isCompact_biUnion fun x _ => isCompact_Icc.image (hg x)
  have heK : e ∉ ⋃ x ∈ B \ {b}, g x '' Icc 0 1 := fun hm => by
    obtain ⟨x, hx, τ, hτ, hxe⟩ := mem_iUnion₂.1 hm
    exact hx.2 ((h'.diffeomorph _).injective ((h.diffeomorph _).injective
      (hxe.trans (he τ hτ).symm)))
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds heK] with y hy τ hτ x hx hxy
  by_contra hne
  exact hy (mem_biUnion ⟨hx, hne⟩ ⟨τ, hτ, hxy⟩)

/-- The lifts of a system of bands along two forward flows are isotopic links when the heights can
be changed so that on the way the lifts along the mixtures of the flows are links. -/
theorem IsForwardFlow.isotopicB_lift (h : IsForwardFlow o B φ) (h' : IsForwardFlow o B φ')
    {H : ℝ → F → ℝ} (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F => H q.1 q.2)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F} (hs : IsBandSystem (𝓡∂ 2) c a)
    (hl : ∀ τ ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B
      (fun i p => (h.mixedShear h' τ).symm (c i p, H τ (c i p)))
      fun j p => (h.mixedShear h' τ).symm (a j p, H τ (a j p))) :
    IsMarkedLinkParam (𝓡∂ 2) B (fun i p => lift φ (H 0) (c i p)) (fun j p => lift φ (H 0) (a j p)) ∧
    IsMarkedLinkParam (𝓡∂ 2) B (fun i p => lift φ' (H 1) (c i p))
      (fun j p => lift φ' (H 1) (a j p)) ∧
    ∀ L L' : MarkedLink (𝓡∂ 2) B,
      L.1 = bandSystemSet (fun i p => lift φ (H 0) (c i p)) (fun j p => lift φ (H 0) (a j p)) →
      L'.1 = bandSystemSet (fun i p => lift φ' (H 1) (c i p)) (fun j p => lift φ' (H 1) (a j p)) →
      L.IsotopicB L' := by
  have h0 : ∀ x, (h.mixedShear h' 0).symm (x, H 0 x) = lift φ (H 0) x := fun x => by
    refine Prod.ext ?_ rfl
    show φ' (-(0 * Real.exp (H 0 x))) (φ (-((1 - 0) * Real.exp (H 0 x))) x) =
      φ (-Real.exp (H 0 x)) x
    rw [zero_mul, neg_zero, h'.2.1, sub_zero, one_mul]
  have h1 : ∀ x, (h.mixedShear h' 1).symm (x, H 1 x) = lift φ' (H 1) x := fun x => by
    refine Prod.ext ?_ rfl
    show φ' (-(1 * Real.exp (H 1 x))) (φ (-((1 - 1) * Real.exp (H 1 x))) x) =
      φ' (-Real.exp (H 1 x)) x
    rw [sub_self, zero_mul, neg_zero, h.2.1, one_mul]
  have k0 := hl 0 ⟨le_rfl, zero_le_one⟩
  have k1 := hl 1 ⟨zero_le_one, le_rfl⟩
  simp only [h0] at k0
  simp only [h1] at k1
  -- the lift depends smoothly on the mixture
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × F => (h.mixedShear h' q.1).symm (q.2, H q.1 q.2) := by
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F => Real.exp (H q.1 q.2) :=
      Real.contDiff_exp.contMDiff.comp hH
    have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × F => -((1 - q.1) * Real.exp (H q.1 q.2)) :=
      (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).mul h3).neg
    exact (h'.1.comp ((contMDiff_fst.mul h3).neg.prodMk
      (h.1.comp (h4.prodMk contMDiff_snd)))).prodMk hH
  refine ⟨k0, k1, fun L L' hL hL' => ⟨n, m,
    fun τ i p => (h.mixedShear h' τ).symm (c i p, H τ (c i p)),
    fun τ j p => (h.mixedShear h' τ).symm (a j p, H τ (a j p)), ⟨fun i => ?_, fun j => ?_⟩, hl,
    ?_, ?_⟩⟩
  · have h3 := (hs.1.1 i).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff
    have h4 := h2.comp (ContMDiff.prodMk contDiff_fst.contMDiff h3)
    exact h4
  · have h3 := (hs.2.1 j).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn
      fun p (hp : p ∈ univ ×ˢ bandRect) => hp.2
    have h4 := h2.comp_contMDiffOn (ContMDiffOn.prodMk
      (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.contMDiffOn h3)
    exact h4
  · simp only [h0]
    exact hL
  · simp only [h1]
    exact hL'

/-- **Lifts along two forward flows.**  Let two forward flows, for the times given by two height
functions, carry marked points to each point of a finite set `E`.  Then the lifts of a system of
bands along the two flows are isotopic links, if its ends have their middle in `E`, are short, and
the heights are constant on them. -/
theorem IsForwardFlow.exists_isotopicB_lift [T2Space F] (h : IsForwardFlow o B φ)
    (h' : IsForwardFlow o B φ') (hB : B.Finite) {η η' : F → ℝ}
    (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) (hη' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η') {E : Set F}
    (hE : E.Finite) (hb : ∀ e ∈ E, ∃ b ∈ B, φ (Real.exp (η e)) b = e)
    (hb' : ∀ e ∈ E, ∃ b ∈ B, φ' (Real.exp (η' e)) b = e) :
    ∃ U : F → Set F, (∀ e ∈ E, U e ∈ 𝓝 e) ∧ ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → F}
      {a : Fin m → ℝ × ℝ → F}, IsBandSystem (𝓡∂ 2) c a →
      (∀ j, ∀ t : ℝ, t = 0 ∨ t = 1 → a j (t, 0) ∈ E ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
        a j (t, s) ∈ U (a j (t, 0)) ∧ η (a j (t, s)) = η (a j (t, 0)) ∧
          η' (a j (t, s)) = η' (a j (t, 0))) →
      IsMarkedLinkParam (𝓡∂ 2) B (fun i p => lift φ η (c i p)) (fun j p => lift φ η (a j p)) ∧
      IsMarkedLinkParam (𝓡∂ 2) B (fun i p => lift φ' η' (c i p)) (fun j p => lift φ' η' (a j p)) ∧
      ∀ L L' : MarkedLink (𝓡∂ 2) B,
        L.1 = bandSystemSet (fun i p => lift φ η (c i p)) (fun j p => lift φ η (a j p)) →
        L'.1 = bandSystemSet (fun i p => lift φ' η' (c i p)) (fun j p => lift φ' η' (a j p)) →
        L.IsotopicB L' := by
  classical
  choose! b hbB hbe using hb
  choose! b' hbB' hbe' using hb'
  choose! l hl hl0 hl1 hle using fun e he =>
    h.exists_mixed_height h' (hbB e he) (hbB' e he) (hbe e he) (hbe' e he)
  obtain ⟨W, hW, hWd⟩ := hE.t2_separation
  have hρ : ∀ e, ∃ ρ : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ᶠ x in 𝓝 e, ρ x = 1) ∧
      ∀ x ∉ W e, ρ x = 0 := fun e => by
    obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) e).mem_iff.1
      ((hW e).2.mem_nhds (hW e).1)
    exact ⟨ρ, ρ.contMDiff, ρ.eventuallyEq_one, fun x hx => image_eq_zero_of_notMem_tsupport
      fun hm => hx (hρ hm)⟩
  choose ρ hρs hρ1 hρ0 using hρ
  -- the heights along the mixtures
  set H : ℝ → F → ℝ := fun τ x => (1 - τ) * η x + τ * η' x +
    ∑ e ∈ hE.toFinset, ρ e x * (l e τ - (1 - τ) * η e - τ * η' e) with hHdef
  have hH0 : H 0 = η := funext fun x => by
    simp only [hHdef, sub_zero, one_mul, zero_mul, add_zero]
    rw [Finset.sum_eq_zero fun e he => by rw [hl0 e (hE.mem_toFinset.1 he), sub_self, mul_zero],
      add_zero]
  have hH1 : H 1 = η' := funext fun x => by
    simp only [hHdef, sub_self, zero_mul, one_mul, zero_add, sub_zero]
    rw [Finset.sum_eq_zero fun e he => by rw [hl1 e (hE.mem_toFinset.1 he), sub_self, mul_zero],
      add_zero]
  have hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F => H q.1 q.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F => 1 - q.1 :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    refine ((h1.mul (hη.comp contMDiff_snd)).add (contMDiff_fst.mul (hη'.comp contMDiff_snd))).add
      (contMDiff_finsetSum fun e he => ((hρs e).comp contMDiff_snd).mul ?_)
    exact (((hl e (hE.mem_toFinset.1 he)).contMDiff.comp contMDiff_fst).sub
      (h1.mul contMDiff_const)).sub (contMDiff_fst.mul contMDiff_const)
  refine ⟨fun e => {y | ρ e y = 1 ∧ y ∈ W e ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ B,
      φ ((1 - τ) * Real.exp (l e τ)) (φ' (τ * Real.exp (l e τ)) x) = y → x = b e}, fun e he =>
      (hρ1 e).and (((hW e).2.eventually_mem (hW e).1).and
        (h.eventually_eq_of_mixed h' hB (hl e he).continuous (hle e he))), ?_⟩
  intro n m c a hs hends
  have hend := fun j (p : ℝ × ℝ) (hp : p ∈ bandRect) (hpe : p.1 = 0 ∨ p.1 = 1) =>
    And.intro (hends j p.1 hpe).1 ((hends j p.1 hpe).2 p.2 hp.2)
  have hHe : ∀ τ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → H τ (a j p) = l (a j (p.1, 0)) τ :=
    fun τ j p hp hpe => by
      obtain ⟨he, ⟨h1, h2, -⟩, h3, h4⟩ := hend j p hp hpe
      simp only [hHdef]
      rw [Finset.sum_eq_single (a j (p.1, 0)), h1, h3, h4]
      · ring
      · intro e he' hne
        rw [hρ0 e _ fun hm => disjoint_left.1 (hWd (hE.mem_toFinset.1 he') he hne) hm h2, zero_mul]
      · exact fun hn => (hn (hE.mem_toFinset.2 he)).elim
  rw [← hH0, ← hH1]
  refine h.isotopicB_lift h' hHs hs fun τ hτ => ?_
  refine h.isMarkedLinkParam_mixedShear h' τ (η := H τ)
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)) hs (fun j p hp hpe => ?_) fun j p hp hpe => ?_
  · exact (hHe τ j p hp hpe).trans (hHe τ j (p.1, 0) (mem_bandRect_end hpe (by norm_num)) hpe).symm
  · obtain ⟨he, ⟨-, -, h5⟩, -, -⟩ := hend j p hp hpe
    have hx := congrArg Prod.fst ((h.mixedShear h' τ).apply_symm_apply (a j p, H τ (a j p)))
    rw [hHe τ j p hp hpe] at hx ⊢
    refine ⟨fun hxB => ?_, fun hp0 => ?_⟩
    · have h6 := hle _ he τ hτ
      rw [← h5 τ hτ _ hxB hx] at h6
      exact congrArg Prod.snd (hs.2.2.2.1 j j p hp (p.1, 0) (mem_bandRect_end hpe (by norm_num))
        (hx.symm.trans h6)).2
    · have h6 : a j p = a j (p.1, 0) := congrArg (a j) (Prod.ext rfl hp0)
      have h7 := (h'.diffeomorph _).injective ((h.diffeomorph _).injective
        (hx.trans (h6.trans (hle _ he τ hτ).symm)))
      exact h7 ▸ hbB _ he

end MixedLemmas.Skein
