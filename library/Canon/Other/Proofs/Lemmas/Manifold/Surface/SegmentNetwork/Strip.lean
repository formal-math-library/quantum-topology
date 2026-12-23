import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Data.Finset.Sort

/-!
# The cells of a strip cut by graphs

A closed set of the plane that over an open interval is locally the graph of a smooth function
and contains the two horizontal sides of a rectangle cuts the rectangle over that interval into
finitely many regions between consecutive graphs. Each of them is the image of the plane under an
injective local diffeomorphism, and its frontier lies on the set and on the two vertical sides.

## Main results

* `Canon.exists_graphs_between`: the two graphs round a point off the set;
* `Canon.exists_strip_cell`: the cell of such a point.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon

variable {a b c d : ℝ} {A : Set (ℝ × ℝ)}

/-- Round a point off a closed set that is locally a graph over an interval and contains two
horizontal lines, the set contains two smooth graphs over the interval with nothing of it
between them. -/
theorem exists_graphs_between (hA : IsClosed A) (hcd : c < d)
    (hside : ∀ x ∈ Ioo a b, (x, c) ∈ A ∧ (x, d) ∈ A)
    (hloc : ∀ p ∈ A, p.1 ∈ Ioo a b → p.2 ∈ Icc c d → ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g p.1 ∧
      g p.1 = p.2 ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 p, q ∈ A ↔ q.2 = g q.1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ∈ Ioo a b) (hp₀' : p₀.2 ∈ Ioo c d) (hp₀A : p₀ ∉ A) :
    ∃ g₁ g₂ : ℝ → ℝ, ContDiffOn ℝ ∞ g₁ (Ioo a b) ∧ ContDiffOn ℝ ∞ g₂ (Ioo a b) ∧
      p₀.2 ∈ Ioo (g₁ p₀.1) (g₂ p₀.1) ∧
      ∀ x ∈ Ioo a b, (x, g₁ x) ∈ A ∧ (x, g₂ x) ∈ A ∧ c ≤ g₁ x ∧ g₁ x < g₂ x ∧ g₂ x ≤ d ∧
        ∀ y ∈ Ioo (g₁ x) (g₂ x), (x, y) ∉ A := by
  classical
  have hfin : ∀ x ∈ Ioo a b, {y ∈ Icc c d | (x, y) ∈ A}.Finite := fun x hx => by
    by_contra hinf
    obtain ⟨y, hy, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      (sep_subset _ _)
    rw [accPt_iff_frequently_nhdsNE] at hacc
    have hyA : (x, y) ∈ A := (hA.preimage (Continuous.prodMk_right x)).closure_subset
      (mem_closure_iff_frequently.2
        ((hacc.mono fun z hz => hz.2).filter_mono nhdsWithin_le_nhds))
    obtain ⟨g, -, hgy, hg⟩ := hloc (x, y) hyA hx hy
    obtain ⟨z, ⟨hz, hne⟩, hiff⟩ := ((hacc.and_eventually self_mem_nhdsWithin).and_eventually
      (eventually_nhdsWithin_of_eventually_nhds
        ((Continuous.prodMk_right x).continuousAt.eventually hg))).exists
    exact hne ((hiff.1 hz.2).trans hgy)
  set F : ℝ → Finset ℝ := fun x => if hx : x ∈ Ioo a b then (hfin x hx).toFinset else ∅
  have hmem : ∀ x ∈ Ioo a b, ∀ y, y ∈ F x ↔ y ∈ Icc c d ∧ (x, y) ∈ A := fun x hx y => by
    show y ∈ dite _ _ _ ↔ _
    rw [dif_pos hx]
    exact Set.Finite.mem_toFinset _
  -- near each abscissa the set consists of as many ordered graphs as it has points there
  have hnear : ∀ x₁ ∈ Ioo a b, ∃ g : ℝ → ℝ → ℝ, (∀ y ∈ F x₁, ContDiffAt ℝ ∞ (g y) x₁) ∧
      ∀ᶠ x in 𝓝 x₁, F x = (F x₁).image (g · x) ∧ StrictMonoOn (g · x) (F x₁) := by
    intro x₁ hx₁
    have hg : ∀ y, ∃ g : ℝ → ℝ, y ∈ F x₁ → ContDiffAt ℝ ∞ g x₁ ∧ g x₁ = y ∧
        ∀ᶠ q : ℝ × ℝ in 𝓝 (x₁, y), q ∈ A ↔ q.2 = g q.1 := fun y => by
      by_cases hy : y ∈ F x₁
      · obtain ⟨g, hg⟩ := hloc (x₁, y) ((hmem x₁ hx₁ y).1 hy).2 hx₁ ((hmem x₁ hx₁ y).1 hy).1
        exact ⟨g, fun _ => hg⟩
      · exact ⟨0, fun h => absurd h hy⟩
    choose g hg using hg
    refine ⟨g, fun y hy => (hg y hy).1, ?_⟩
    have h1 : ∀ᶠ x in 𝓝 x₁, StrictMonoOn (g · x) (F x₁) := by
      have : ∀ y ∈ F x₁, ∀ᶠ x in 𝓝 x₁, ∀ z ∈ F x₁, y < z → g y x < g z x := fun y hy =>
        (eventually_all_finset _).2 fun z hz => by
          by_cases hyz : y < z
          · refine ((hg y hy).1.continuousAt.eventually_lt (hg z hz).1.continuousAt ?_).mono
              fun x hx _ => hx
            rwa [(hg y hy).2.1, (hg z hz).2.1]
          · exact Eventually.of_forall fun x h => absurd h hyz
      filter_upwards [(eventually_all_finset _).2 this] with x hx y hy z hz hyz
      exact hx y hy z hz hyz
    have h2 : ∀ᶠ x in 𝓝 x₁, ∀ y ∈ F x₁, g y x ∈ Icc c d ∧ (x, g y x) ∈ A := by
      refine (eventually_all_finset _).2 fun y hy => ?_
      obtain ⟨hgc, hgy, hge⟩ := hg y hy
      have hgc' := hgc.continuousAt
      have hp : Tendsto (fun x => (x, g y x)) (𝓝 x₁) (𝓝 (x₁, y)) := by
        simpa only [hgy, id] using (continuousAt_id.prodMk hgc').tendsto
      have hAev : ∀ᶠ x in 𝓝 x₁, (x, g y x) ∈ A := (hp.eventually hge).mono fun x hx => hx.2 rfl
      refine (Eventually.and ?_ hAev)
      have hIcc := ((hmem x₁ hx₁ y).1 hy).1
      have hsd : ∀ e, (∀ x ∈ Ioo a b, (x, e) ∈ A) → y = e → ∀ᶠ x in 𝓝 x₁, g y x = e :=
        fun e he hye => by
          subst hye
          filter_upwards [(Continuous.prodMk_left y).continuousAt.eventually hge,
            isOpen_Ioo.eventually_mem hx₁] with x hx hxI
          exact (hx.1 (he x hxI)).symm
      rcases hIcc.1.eq_or_lt with h | h
      · exact (hsd c (fun x hx => (hside x hx).1) h.symm).mono fun x hx => by
          rw [hx]
          exact left_mem_Icc.2 hcd.le
      rcases hIcc.2.eq_or_lt with h' | h'
      · exact (hsd d (fun x hx => (hside x hx).2) h').mono fun x hx => by
          rw [hx]
          exact right_mem_Icc.2 hcd.le
      have := hgc'.eventually_mem (Ioo_mem_nhds (a := c) (b := d) (by rwa [hgy]) (by rwa [hgy]))
      exact this.mono fun x hx => Ioo_subset_Icc_self hx
    have h3 : ∀ᶠ x in 𝓝 x₁, ∀ y ∈ Icc c d, (x, y) ∈ A → y ∈ (F x₁).image (g · x) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
      by_cases hyA : (x₁, y) ∈ A
      · have hyF := (hmem x₁ hx₁ y).2 ⟨hy, hyA⟩
        filter_upwards [(hg y hyF).2.2] with q hq hqA
        exact Finset.mem_image.2 ⟨y, hyF, (hq.1 hqA).symm⟩
      · exact (hA.isOpen_compl.eventually_mem hyA).mono fun q hq h => absurd h hq
    filter_upwards [h1, h2, h3, isOpen_Ioo.eventually_mem hx₁] with x h1 h2 h3 hxI
    refine ⟨Finset.ext fun y => ?_, h1⟩
    rw [hmem x hxI]
    constructor
    · exact fun h => h3 y h.1 h.2
    · intro h
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact h2 z hz
  -- so their number is constant
  have hcard : ∀ x ∈ Ioo a b, (F x).card = (F p₀.1).card := fun x hx => by
    refine IsPreconnected.induction₂ isPreconnected_Ioo
      (fun u v => (F u).card = (F v).card) (fun u hu => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
      (fun _ _ _ _ h => h.symm) hx hp₀
    obtain ⟨g, -, hg⟩ := hnear u hu
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hg] with v hv
    rw [hv.1, Finset.card_image_of_injOn hv.2.injOn]
  set m := (F p₀.1).card
  set e : ℝ → Fin m → ℝ := fun x k =>
    if hx : x ∈ Ioo a b then (F x).orderEmbOfFin (hcard x hx) k else 0 with he
  have hemem : ∀ x ∈ Ioo a b, ∀ k, e x k ∈ Icc c d ∧ (x, e x k) ∈ A := fun x hx k => by
    rw [← hmem x hx]
    simp only [he, dif_pos hx]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hemono : ∀ x ∈ Ioo a b, StrictMono (e x) := fun x hx => by
    simp only [he, dif_pos hx]
    exact ((F x).orderEmbOfFin _).strictMono
  have hesurj : ∀ x ∈ Ioo a b, ∀ y ∈ Icc c d, (x, y) ∈ A → ∃ k, e x k = y := fun x hx y hy hyA => by
    have : y ∈ Set.range ((F x).orderEmbOfFin (hcard x hx)) := by
      rw [Finset.range_orderEmbOfFin]
      exact (hmem x hx y).2 ⟨hy, hyA⟩
    simpa only [he, dif_pos hx, Set.mem_range] using this
  have hsmooth : ∀ k, ContDiffOn ℝ ∞ (fun x => e x k) (Ioo a b) := fun k x₁ hx₁ => by
    obtain ⟨g, hgs, hg⟩ := hnear x₁ hx₁
    have hmemF : e x₁ k ∈ F x₁ := (hmem x₁ hx₁ _).2 (hemem x₁ hx₁ k)
    refine ((hgs _ hmemF).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hg, isOpen_Ioo.eventually_mem hx₁] with x hx hxI
    have := Finset.orderEmbOfFin_unique (hcard x hxI) (f := fun l => g (e x₁ l) x)
      (fun l => by rw [hx.1]; exact Finset.mem_image_of_mem _ ((hmem x₁ hx₁ _).2 (hemem x₁ hx₁ l)))
      fun l l' hl => hx.2 ((hmem x₁ hx₁ _).2 (hemem x₁ hx₁ l))
        ((hmem x₁ hx₁ _).2 (hemem x₁ hx₁ l')) (hemono x₁ hx₁ hl)
    show e x k = g (e x₁ k) x
    simp only [he, dif_pos hxI]
    exact (congrFun this k).symm
  -- the gap of the point
  obtain ⟨kc, hkc⟩ := hesurj _ hp₀ c (left_mem_Icc.2 hcd.le) (hside _ hp₀).1
  obtain ⟨kd, hkd⟩ := hesurj _ hp₀ d (right_mem_Icc.2 hcd.le) (hside _ hp₀).2
  set low := Finset.univ.filter fun k : Fin m => e p₀.1 k < p₀.2
  have hlow : low.Nonempty := ⟨kc, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkc.trans_lt hp₀'.1⟩⟩
  set k := low.max' hlow
  have hk : e p₀.1 k < p₀.2 := (Finset.mem_filter.1 (low.max'_mem hlow)).2
  have hkd' : k < kd := (hemono _ hp₀).lt_iff_lt.1 (hk.trans (hp₀'.2.trans_eq hkd.symm))
  set k' : Fin m := ⟨k + 1, by omega⟩
  have hkk' : k < k' := Nat.lt_succ_self k.1
  have hk' : p₀.2 < e p₀.1 k' := by
    rcases lt_trichotomy p₀.2 (e p₀.1 k') with h | h | h
    · exact h
    · exact absurd (show (p₀.1, p₀.2) ∈ A from h ▸ (hemem _ hp₀ k').2) hp₀A
    · exact absurd (low.le_max' k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hkk')
  refine ⟨fun x => e x k, fun x => e x k', hsmooth k, hsmooth k', ⟨hk, hk'⟩, fun x hx => ?_⟩
  refine ⟨(hemem x hx k).2, (hemem x hx k').2, (hemem x hx k).1.1, hemono x hx hkk',
    (hemem x hx k').1.2, fun y hy hyA => ?_⟩
  obtain ⟨l, hl⟩ := hesurj x hx y
    ⟨(hemem x hx k).1.1.trans hy.1.le, hy.2.le.trans (hemem x hx k').1.2⟩ hyA
  have h1 := (hemono x hx).lt_iff_lt.1 (hy.1.trans_eq hl.symm)
  have h2 := (hemono x hx).lt_iff_lt.1 (hl.trans_lt hy.2)
  simp only [k', Fin.lt_def] at h1 h2
  omega

/-- The cell of a point off a closed set that cuts a rectangle over an interval into graphs. -/
theorem exists_strip_cell (hA : IsClosed A) (hab : a < b) (hcd : c < d)
    (hside : ∀ x ∈ Ioo a b, (x, c) ∈ A ∧ (x, d) ∈ A)
    (hloc : ∀ p ∈ A, p.1 ∈ Ioo a b → p.2 ∈ Icc c d → ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g p.1 ∧
      g p.1 = p.2 ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 p, q ∈ A ↔ q.2 = g q.1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ∈ Ioo a b) (hp₀' : p₀.2 ∈ Ioo c d) (hp₀A : p₀ ∉ A) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ ∧ Injective ψ ∧
      p₀ ∈ range ψ ∧ range ψ ⊆ (Ioo a b ×ˢ Ioo c d) \ A ∧
      closure (range ψ) \ range ψ ⊆ A ∪ ({a, b} : Set ℝ) ×ˢ Icc c d := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hp, hg⟩ := exists_graphs_between hA hcd hside hloc hp₀ hp₀' hp₀A
  set X : ℝ → ℝ := fun s => a + (b - a) * Real.sigmoid s with hX
  have hXmem : ∀ s, X s ∈ Ioo a b := fun s => by
    have h1 := Real.sigmoid_pos s
    have h2 := Real.sigmoid_lt_one s
    constructor <;> simp only [hX] <;> nlinarith
  set Y : ℝ × ℝ → ℝ := fun q => g₁ (X q.1) + Real.sigmoid q.2 * (g₂ (X q.1) - g₁ (X q.1)) with hY
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q => (X q.1, Y q) with hψ
  have hsig : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hXs : ContDiff ℝ ∞ X := contDiff_const.add (contDiff_const.mul hsig)
  have hgX : ∀ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo a b) → ContDiff ℝ ∞ fun q : ℝ × ℝ => g (X q.1) :=
    fun g hgs => hgs.comp_contDiff (hXs.comp contDiff_fst) fun q => hXmem q.1
  have hψs : ContDiff ℝ ∞ ψ := (hXs.comp contDiff_fst).prodMk ((hgX g₁ hg₁).add
    ((hsig.comp contDiff_snd).mul ((hgX g₂ hg₂).sub (hgX g₁ hg₁))))
  have hgap : ∀ s, 0 < g₂ (X s) - g₁ (X s) := fun s => sub_pos.2 (hg _ (hXmem s)).2.2.2.1
  have hsig' : ∀ t, 0 < Real.sigmoid t * (1 - Real.sigmoid t) := fun t =>
    mul_pos (Real.sigmoid_pos t) (by linarith [Real.sigmoid_lt_one t])
  have hinj : Injective ψ := fun q q' h => by
    have h1 : q.1 = q'.1 := Real.sigmoid_injective
      (mul_left_cancel₀ (sub_pos.2 hab).ne' (by simpa [hψ, hX] using congrArg Prod.fst h))
    have h2 := congrArg Prod.snd h
    simp only [hψ, hY, h1, add_right_inj] at h2
    exact Prod.ext h1 (Real.sigmoid_injective (mul_right_cancel₀ (hgap q'.1).ne' h2))
  have hd : ∀ q, Injective (fderiv ℝ ψ q) := fun q => by
    have hψd := (hψs.differentiable (by simp) q).hasFDerivAt
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => X q.1)
        (((b - a) * (Real.sigmoid q.1 * (1 - Real.sigmoid q.1))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (((Real.hasDerivAt_sigmoid q.1).const_mul (b - a)).const_add a).comp_hasFDerivAt q
        hasFDerivAt_fst
    have hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ ψ q) = _ :=
      ((hasFDerivAt_fst (p := ψ q)).comp q hψd).unique (f := fun q => X q.1) h1
    have h2 : ∀ w : ℝ, (fderiv ℝ ψ q (0, w)).2 =
        w * (Real.sigmoid q.2 * (1 - Real.sigmoid q.2) * (g₂ (X q.1) - g₁ (X q.1))) := fun w => by
      have hl : HasDerivAt (fun r : ℝ => (q.1, r)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have hc : HasDerivAt (fun r => Y (q.1, r)) (fderiv ℝ ψ q (0, 1)).2 q.2 :=
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := ψ q)).comp q hψd).comp_hasDerivAt q.2
          (f := fun r : ℝ => (q.1, r)) hl
      have hs : HasDerivAt (fun r => Y (q.1, r))
          (Real.sigmoid q.2 * (1 - Real.sigmoid q.2) * (g₂ (X q.1) - g₁ (X q.1))) q.2 := by
        show HasDerivAt (fun r => g₁ (X q.1) + Real.sigmoid r * (g₂ (X q.1) - g₁ (X q.1))) _ q.2
        exact ((Real.hasDerivAt_sigmoid q.2).mul_const _).const_add _
      rw [show ((0 : ℝ), w) = w • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, Prod.smul_snd,
        smul_eq_mul, hc.unique hs]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : v.1 = 0 := by
      have h := DFunLike.congr_fun hfst v
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h
      simpa [(sub_pos.2 hab).ne', (hsig' q.1).ne'] using h.symm
    have hv2 := h2 v.2
    rw [show ((0 : ℝ), v.2) = v from Prod.ext hv1.symm rfl, hv] at hv2
    exact Prod.ext hv1 (by simpa [(hsig' q.2).ne', (hgap q.1).ne'] using hv2.symm)
  have hrange : range ψ = {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (g₁ p.1) (g₂ p.1)} := by
    refine Subset.antisymm (range_subset_iff.2 fun q => ⟨hXmem q.1, ?_⟩) fun p ⟨h1, h2⟩ => ?_
    · have := hgap q.1
      have h1 := Real.sigmoid_pos q.2
      have h2 := Real.sigmoid_lt_one q.2
      constructor <;> simp only [hψ, hY] <;> nlinarith
    · have hd' := sub_pos.2 (hg _ h1).2.2.2.1
      have hr : ∀ z ∈ Ioo (0 : ℝ) 1, ∃ s, Real.sigmoid s = z := fun z hz => by
        rwa [← Real.range_sigmoid] at hz
      obtain ⟨s, hs⟩ := hr ((p.1 - a) / (b - a)) ⟨div_pos (sub_pos.2 h1.1) (sub_pos.2 hab),
        (div_lt_one (sub_pos.2 hab)).2 (sub_lt_sub_right h1.2 a)⟩
      obtain ⟨t, ht⟩ := hr ((p.2 - g₁ p.1) / (g₂ p.1 - g₁ p.1))
        ⟨div_pos (sub_pos.2 h2.1) hd', (div_lt_one hd').2 (sub_lt_sub_right h2.2 _)⟩
      have hXs : X s = p.1 := by
        simp only [hX, hs]
        rw [mul_div_cancel₀ _ (sub_pos.2 hab).ne']
        ring
      refine ⟨(s, t), Prod.ext hXs ?_⟩
      simp only [hψ, hY, hXs, ht]
      field_simp
      ring
  refine ⟨ψ, fun q => isLocalDiffeomorphAt_of_injOn isOpen_univ hψs.contMDiff.contMDiffOn
    hinj.injOn (fun y _ => ?_) (mem_univ q), hinj, by rw [hrange]; exact ⟨hp₀, hp⟩, ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact ⟨hd y, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ ψ y).toLinearMap)).1 (hd y)⟩
  · rw [hrange]
    exact fun p ⟨h1, h2⟩ => ⟨⟨h1, (hg _ h1).2.2.1.trans_lt h2.1,
      h2.2.trans_le (hg _ h1).2.2.2.2.1⟩, fun hpA => (hg _ h1).2.2.2.2.2 p.2 h2 hpA⟩
  · rintro p ⟨hpc, hpn⟩
    rw [hrange] at hpc hpn
    have hsub : {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo (g₁ q.1) (g₂ q.1)} ⊆
        Icc a b ×ˢ Icc c d := fun q hq => ⟨Ioo_subset_Icc_self hq.1,
      (hg _ hq.1).2.2.1.trans hq.2.1.le, hq.2.2.le.trans (hg _ hq.1).2.2.2.2.1⟩
    have hbox : p ∈ Icc a b ×ˢ Icc c d :=
      closure_minimal hsub (isClosed_Icc.prod isClosed_Icc) hpc
    by_cases hx : p.1 ∈ Ioo a b
    swap
    · refine .inr ⟨?_, hbox.2⟩
      rcases hbox.1.1.eq_or_lt with h | h
      · exact .inl h.symm
      · exact .inr (le_antisymm hbox.1.2 (not_lt.1 fun h' => hx ⟨h, h'⟩))
    left
    have hc1 := (hg₁.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx)).comp
      (continuous_fst.continuousAt (x := p))
    have hc2 := (hg₂.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hx)).comp
      (continuous_fst.continuousAt (x := p))
    have hmc := mem_closure_iff_frequently.1 hpc
    rcases lt_trichotomy p.2 (g₁ p.1) with h | h | h
    · obtain ⟨q, hq, hlt⟩ := (hmc.and_eventually
        (continuous_snd.continuousAt.eventually_lt hc1 h)).exists
      exact absurd hq.2.1 (not_lt.2 hlt.le)
    · exact (show p = (p.1, g₁ p.1) from Prod.ext rfl h) ▸ (hg _ hx).1
    rcases lt_trichotomy p.2 (g₂ p.1) with h' | h' | h'
    · exact absurd ⟨hx, h, h'⟩ hpn
    · exact (show p = (p.1, g₂ p.1) from Prod.ext rfl h') ▸ (hg _ hx).2.1
    · obtain ⟨q, hq, hlt⟩ := (hmc.and_eventually
        (hc2.eventually_lt continuous_snd.continuousAt h')).exists
      exact absurd hq.2.2 (not_lt.2 hlt.le)

end Canon
