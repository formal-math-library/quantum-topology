/-
Coordinates with parameters on a submanifold and graphs in them.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HolomorphicTools
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Coordinates with parameters on a submanifold

Let a set `M` of a normed space be parametrised near a point and let `κ` be a holomorphic family of
maps into `M` whose derivatives in the fibre directions are injective, the fibres having the
dimension of `M`.  Near the point the maps are injective with relatively open images, and a
submanifold of `M` transversal to the second fibre coordinate is a graph in these coordinates.

## Main results

* `FarTopology.SkeinFloer.exists_localCoordinates`: injectivity and open images.
* `FarTopology.SkeinFloer.exists_graph`: submanifolds as graphs.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable {V P E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Coordinates with parameters.** -/
theorem exists_localCoordinates {M : Set V} {x : V} {χ : E → V} (hχ : AnalyticAt ℂ χ 0)
    (hχ0 : χ 0 = x) (hχinj : Function.Injective (fderiv ℂ χ 0))
    (hle : 𝓝[M] x ≤ map χ (𝓝 0)) {κ : P × E → V} {y₀ : P × E} (hκ : AnalyticAt ℂ κ y₀)
    (hκx : κ y₀ = x) (hκM : ∀ᶠ z in 𝓝 y₀, κ z ∈ M)
    (hκinj : ∀ a, fderiv ℂ κ y₀ (0, a) = 0 → a = 0) {s : Set (P × E)} (hs : s ∈ 𝓝 y₀) :
    ∃ (e : OpenPartialHomeomorph (P × E) (P × E)) (R : V →L[ℂ] E),
      y₀ ∈ e.source ∧ e.source ⊆ s ∧ (∀ z, e z = (z.1, R (κ z))) ∧
      AnalyticOnNhd ℂ e.symm e.target ∧ (∀ z ∈ e.source, κ z ∈ M ∧ AnalyticAt ℂ κ z) ∧
      (∀ t a b, (t, a) ∈ e.source → (t, b) ∈ e.source → κ (t, a) = κ (t, b) → a = b) ∧
      (∀ A : Set (P × E), IsOpen A → A ⊆ e.source → ∀ t, ∃ O : Set V, IsOpen O ∧
        O ∩ M = (fun a => κ (t, a)) '' {a | (t, a) ∈ A}) ∧
      ∀ᶠ w in 𝓝 (y₀.1, x), w.2 ∈ M →
        (w.1, R w.2) ∈ e.target ∧ κ (e.symm (w.1, R w.2)) = w.2 := by
  have := FiniteDimensional.complete ℂ P
  have := FiniteDimensional.complete ℂ E
  have := FiniteDimensional.complete ℂ V
  set T := fderiv ℂ χ 0 with hT
  obtain ⟨R, hR⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (f := T)
    hχinj
  have hRχ : HasFDerivAt (fun w => R (χ w)) ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) 0 :=
    (R.hasFDerivAt.comp 0 hχ.differentiableAt.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext hR)
  obtain ⟨eR, h0R, -, heR, -, hRsymm, -⟩ :=
    exists_biholomorphism ((R.analyticAt _).comp hχ) hRχ (univ_mem (f := 𝓝 0))
  have heR' : ∀ w, eR w = R (χ w) := fun w => congrFun heR w
  obtain ⟨O₀, hO₀, hxO₀, hO₀sub⟩ := mem_nhdsWithin.1
    (hle (image_mem_map (eR.open_source.mem_nhds h0R)))
  have hdetect : ∀ v ∈ O₀ ∩ M, R v ∈ eR.target ∧ χ (eR.symm (R v)) = v := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := hO₀sub hv
    rw [← heR']
    exact ⟨eR.map_source hw, by rw [eR.left_inv hw]⟩
  have hdκ : HasFDerivAt κ (fderiv ℂ κ y₀) y₀ := hκ.differentiableAt.hasFDerivAt
  have hsrc : ∀ᶠ z in 𝓝 y₀, z ∈ s ∧ κ z ∈ O₀ ∩ M ∧ AnalyticAt ℂ κ z := by
    filter_upwards [hs, hκ.continuousAt.preimage_mem_nhds (hO₀.mem_nhds (hκx.symm ▸ hxO₀)), hκM,
      hκ.eventually_analyticAt] with z h1 h2 h3 h4 using ⟨h1, ⟨h2, h3⟩, h4⟩
  have hfac : κ =ᶠ[𝓝 y₀] fun z => χ (eR.symm (R (κ z))) :=
    hsrc.mono fun z hz => ((hdetect _ hz.2.1).2).symm
  have hRx : R x ∈ eR.target := by
    rw [← hχ0, ← heR']
    exact eR.map_source h0R
  have hg0 : eR.symm (R (κ y₀)) = 0 := by rw [hκx, ← hχ0, ← heR', eR.left_inv h0R]
  have hg : HasFDerivAt (fun z => eR.symm (R (κ z)))
      ((fderiv ℂ eR.symm (R x)).comp (R.comp (fderiv ℂ κ y₀))) y₀ := by
    have h1 : HasFDerivAt eR.symm (fderiv ℂ eR.symm (R x)) (R (κ y₀)) :=
      hκx.symm ▸ (hRsymm _ hRx).differentiableAt.hasFDerivAt
    exact h1.comp y₀ (R.hasFDerivAt.comp y₀ hdκ)
  have hfac' : fderiv ℂ κ y₀ =
      T.comp ((fderiv ℂ eR.symm (R x)).comp (R.comp (fderiv ℂ κ y₀))) :=
    hdκ.unique (((hg0.symm ▸ hχ.differentiableAt.hasFDerivAt :
      HasFDerivAt χ T (eR.symm (R (κ y₀)))).comp y₀ hg).congr_of_eventuallyEq hfac)
  set D := (ContinuousLinearMap.fst ℂ P E).prod (R.comp (fderiv ℂ κ y₀)) with hD
  have hDinj : Function.Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 : R (fderiv ℂ κ y₀ v) = 0 := congrArg Prod.snd hv
    have h3 : fderiv ℂ κ y₀ v = 0 := by
      rw [hfac']
      simp [h2]
    exact Prod.ext h1 (hκinj _ (by rwa [← h1]))
  let i : (P × E) ≃L[ℂ] (P × E) :=
    (LinearEquiv.ofInjectiveEndo (D : _ →ₗ[ℂ] _) hDinj).toContinuousLinearEquiv
  have hG : HasFDerivAt (fun z : P × E => (z.1, R (κ z))) (i : P × E →L[ℂ] P × E) y₀ :=
    (hasFDerivAt_fst.prodMk (R.hasFDerivAt.comp y₀ hdκ)).congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  obtain ⟨e, hye, hes, he, -, hsymm, -⟩ :=
    exists_biholomorphism (analyticAt_fst.prod ((R.analyticAt _).comp hκ)) hG hsrc
  have he' : ∀ z, e z = (z.1, R (κ z)) := fun z => congrFun he z
  have hrecover : ∀ v ∈ O₀ ∩ M, ∀ t, (t, R v) ∈ e.target → κ (e.symm (t, R v)) = v := by
    intro v hv t ht
    have h := e.right_inv ht
    rw [he'] at h
    have h2 : R (κ (e.symm (t, R v))) = R v := congrArg Prod.snd h
    refine (hdetect _ (hes (e.map_target ht)).2.1).2.symm.trans (Eq.trans ?_ (hdetect v hv).2)
    rw [h2]
  refine ⟨e, R, hye, fun z hz => (hes hz).1, he', hsymm,
    fun z hz => ⟨(hes hz).2.1.2, (hes hz).2.2⟩, fun t a b ha hb hab => ?_, fun A hA hAs t => ?_, ?_⟩
  · exact congrArg Prod.snd (e.injOn ha hb (by rw [he', he', hab]))
  · refine ⟨O₀ ∩ (fun v => (t, R v)) ⁻¹' (e '' A), hO₀.inter
      ((e.isOpen_image_of_subset_source hA hAs).preimage (by fun_prop)), ?_⟩
    ext v
    constructor
    · rintro ⟨⟨hvO, ⟨t', a⟩, haA, hav⟩, hvM⟩
      rw [he'] at hav
      obtain rfl : t' = t := congrArg Prod.fst hav
      refine ⟨a, haA, ?_⟩
      refine (hdetect _ (hes (hAs haA)).2.1).2.symm.trans
        (Eq.trans ?_ (hdetect v ⟨hvO, hvM⟩).2)
      exact congrArg (fun u => χ (eR.symm u)) (congrArg Prod.snd hav)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨(hes (hAs ha)).2.1.1, (t, a), ha, he' _⟩, (hes (hAs ha)).2.1.2⟩
  · have hmap : Continuous fun w : P × V => (w.1, R w.2) := by fun_prop
    have htgt : (y₀.1, R x) ∈ e.target := by
      have := e.map_source hye
      rwa [he', hκx] at this
    filter_upwards [(hmap.tendsto (y₀.1, x)).eventually (e.open_target.eventually_mem htgt),
      continuousAt_snd.preimage_mem_nhds (hO₀.mem_nhds hxO₀)] with w hw hwO hwM
    exact ⟨hw, hrecover _ ⟨hwO, hwM⟩ _ hw⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Submanifolds as graphs.** In coordinates `(t, q, p)` on `M` a submanifold of half the
dimension which is transversal to the second fibre coordinate is the graph of a function of
`(t, q)`, whose tangents it carries. -/
theorem exists_graph {M S : Set V} {x : V} {χ : F × F → V} (hχ : AnalyticAt ℂ χ 0)
    (hχ0 : χ 0 = x) (hχinj : Function.Injective (fderiv ℂ χ 0))
    (hle : 𝓝[M] x ≤ map χ (𝓝 0)) (hSM : S ⊆ M) {κ : P × F × F → V} {t₀ : P} {q₀ p₀ : F}
    (hκ : AnalyticAt ℂ κ (t₀, q₀, p₀)) (hκx : κ (t₀, q₀, p₀) = x)
    (hκM : ∀ᶠ z in 𝓝 (t₀, q₀, p₀), κ z ∈ M)
    (hκinj : ∀ a, fderiv ℂ κ (t₀, q₀, p₀) (0, a) = 0 → a = 0)
    {σ : F → V} (hσ : AnalyticAt ℂ σ 0) (hσ0 : σ 0 = x) (hσS : ∀ᶠ b in 𝓝 0, σ b ∈ S)
    (hSσ : 𝓝[S] x ≤ map σ (𝓝 0))
    (htrans : ∀ a b, fderiv ℂ κ (t₀, q₀, p₀) (0, 0, a) = fderiv ℂ σ 0 b → b = 0) :
    ∃ G b : P × F → F, AnalyticAt ℂ G (t₀, q₀) ∧ AnalyticAt ℂ b (t₀, q₀) ∧ G (t₀, q₀) = p₀ ∧
      b (t₀, q₀) = 0 ∧ (∀ᶠ z in 𝓝 (t₀, q₀, p₀), κ z ∈ S ↔ z.2.2 = G (z.1, z.2.1)) ∧
      ∀ᶠ z in 𝓝 (t₀, q₀), κ (z.1, z.2, G z) = σ (b z) ∧
        ∀ a, fderiv ℂ σ (b z) (fderiv ℂ b z (0, a)) =
          fderiv ℂ κ (z.1, z.2, G z) (0, a, fderiv ℂ G z (0, a)) := by
  have := FiniteDimensional.complete ℂ P
  have := FiniteDimensional.complete ℂ F
  have := FiniteDimensional.complete ℂ V
  set y₀ : P × F × F := (t₀, q₀, p₀) with hy₀
  obtain ⟨e, R, hye, -, he, hsymm, -, -, -, hrec⟩ :=
    exists_localCoordinates hχ hχ0 hχinj hle hκ hκx hκM hκinj univ_mem
  have htgt : (t₀, R x) ∈ e.target := by
    have := e.map_source hye
    rwa [he, hκx] at this
  have hback : e.symm (t₀, R x) = y₀ := by conv_rhs => rw [← e.left_inv hye, he, hκx]
  -- the submanifold in the coordinates
  let H : P × F → P × F × F := fun w => e.symm (w.1, R (σ w.2))
  have hσ' : AnalyticAt ℂ σ ((t₀, (0 : F)) : P × F).2 := hσ
  have hH : AnalyticAt ℂ H (t₀, 0) :=
    (hsymm _ htgt).comp_of_eq
      (analyticAt_fst.prod ((R.analyticAt _).comp (hσ'.comp analyticAt_snd))) (by simp [hσ0])
  have hH0 : H (t₀, 0) = y₀ := by simp only [H, hσ0, hback]
  have hpair : Tendsto (fun w : P × F => (w.1, σ w.2)) (𝓝 (t₀, 0)) (𝓝 (t₀, x)) := by
    have h := continuousAt_fst.prodMk (hσ'.continuousAt.comp
      (continuousAt_snd : ContinuousAt Prod.snd ((t₀, (0 : F)) : P × F)))
    simpa [ContinuousAt, hσ0] using h
  have hev : ∀ᶠ w in 𝓝 (t₀, (0 : F)), (w.1, R (σ w.2)) ∈ e.target ∧ (H w).1 = w.1 ∧
      κ (H w) = σ w.2 ∧ σ w.2 ∈ S := by
    filter_upwards [hpair.eventually hrec, continuousAt_snd.tendsto.eventually hσS] with w hw hwS
    obtain ⟨h1, h2⟩ := hw (hSM hwS)
    have h := e.right_inv h1
    rw [he] at h
    exact ⟨h1, congrArg Prod.fst h, h2, hwS⟩
  -- the parameter and the first coordinate parametrise it
  set DH := fderiv ℂ H (t₀, 0) with hDH
  have hHd : HasFDerivAt H DH (t₀, 0) := hH.differentiableAt.hasFDerivAt
  set L := ((ContinuousLinearMap.fst ℂ P (F × F)).comp DH).prod
    (((ContinuousLinearMap.fst ℂ F F).comp (ContinuousLinearMap.snd ℂ P (F × F))).comp DH) with hL
  have hfst : ∀ w : P × F, (DH w).1 = w.1 := fun w =>
    DFunLike.congr_fun (hHd.fst.unique (hasFDerivAt_fst.congr_of_eventuallyEq
      (hev.mono fun w hw => hw.2.1))) w
  have hκH : ∀ w : P × F, fderiv ℂ κ y₀ (DH w) = fderiv ℂ σ 0 w.2 := fun w =>
    DFunLike.congr_fun (((hH0.symm ▸ hκ.differentiableAt.hasFDerivAt :
        HasFDerivAt κ (fderiv ℂ κ y₀) (H (t₀, 0))).comp (t₀, 0) hHd).unique
      (((hσ'.differentiableAt.hasFDerivAt).comp (t₀, (0 : F)) hasFDerivAt_snd
        ).congr_of_eventuallyEq (hev.mono fun w hw => hw.2.2.1))) w
  have hLinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h1 : (DH w).1 = 0 := congrArg Prod.fst hw
    have h2 : (DH w).2.1 = 0 := congrArg Prod.snd hw
    have hw1 : w.1 = 0 := by rw [← hfst w, h1]
    have h := hκH w
    rw [show DH w = ((0 : P), ((0 : F), (DH w).2.2)) from Prod.ext h1 (Prod.ext h2 rfl)] at h
    exact Prod.ext hw1 (htrans _ _ h)
  let i : (P × F) ≃L[ℂ] (P × F) :=
    (LinearEquiv.ofInjectiveEndo (L : _ →ₗ[ℂ] _) hLinj).toContinuousLinearEquiv
  have hΦd : HasFDerivAt (fun w => ((H w).1, (H w).2.1)) (i : P × F →L[ℂ] P × F) (t₀, 0) :=
    (hHd.fst.prodMk hHd.snd.fst).congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  obtain ⟨eΦ, hΦ0, hΦs, hΦ, -, hΦsymm, -⟩ := exists_biholomorphism
    ((analyticAt_fst.comp hH).prod ((analyticAt_fst.comp analyticAt_snd).comp hH)) hΦd hev
  have hΦ' : ∀ w, eΦ w = ((H w).1, (H w).2.1) := fun w => congrFun hΦ w
  have hΦ0' : eΦ (t₀, 0) = (t₀, q₀) := by rw [hΦ', hH0]
  have hΦt : (t₀, q₀) ∈ eΦ.target := hΦ0' ▸ eΦ.map_source hΦ0
  have hΦback : eΦ.symm (t₀, q₀) = (t₀, 0) := by rw [← hΦ0', eΦ.left_inv hΦ0]
  let G : P × F → F := fun z => (H (eΦ.symm z)).2.2
  let b : P × F → F := fun z => (eΦ.symm z).2
  have hG : AnalyticAt ℂ G (t₀, q₀) :=
    (analyticAt_snd.comp analyticAt_snd).comp (hH.comp_of_eq (hΦsymm _ hΦt) hΦback)
  have hb : AnalyticAt ℂ b (t₀, q₀) := analyticAt_snd.comp (hΦsymm _ hΦt)
  have hgraph : ∀ z ∈ eΦ.target, H (eΦ.symm z) = (z.1, z.2, G z) ∧
      κ (z.1, z.2, G z) = σ (b z) ∧ σ (b z) ∈ S := by
    intro z hz
    have h := eΦ.right_inv hz
    rw [hΦ'] at h
    have hH' : H (eΦ.symm z) = (z.1, z.2, G z) := by
      refine Prod.ext (congrArg Prod.fst h :) (Prod.ext (congrArg Prod.snd h :) rfl)
    obtain ⟨-, -, h3, h4⟩ := hΦs (eΦ.map_target hz)
    exact ⟨hH', hH' ▸ h3, h4⟩
  refine ⟨G, b, hG, hb, by simp [G, hΦback, hH0, hy₀], by simp [b, hΦback], ?_, ?_⟩
  · obtain ⟨B, hB, hBsub⟩ : ∃ B ∈ 𝓝 (0 : F), ∀ᶠ t in 𝓝 t₀, ∀ w ∈ B, (t, w) ∈ eΦ.source := by
      obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 (eΦ.open_source.mem_nhds hΦ0)
      exact ⟨U₂, hU₂, Filter.mem_of_superset hU₁ fun t ht w hw => hU ⟨ht, hw⟩⟩
    have hmem : ∀ᶠ z in 𝓝 y₀, κ z ∈ S → κ z ∈ σ '' B :=
      hκ.continuousAt.tendsto.eventually
        (eventually_nhdsWithin_iff.1 (hκx.symm ▸ hSσ (image_mem_map hB)))
    filter_upwards [hmem, e.open_source.eventually_mem hye,
      continuousAt_fst.tendsto.eventually hBsub,
      (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)).tendsto.eventually
        (eΦ.open_target.eventually_mem hΦt)] with z hzS hze hzB hzt
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hzS hz
      have hsrc := hzB w hw
      have h1 : H (z.1, w) = z := by
        change e.symm (z.1, R (σ w)) = z
        rw [hwz, ← he, e.left_inv hze]
      have h2 : eΦ.symm (z.1, z.2.1) = (z.1, w) := by
        have := eΦ.left_inv hsrc
        rwa [hΦ', h1] at this
      change _ = (H (eΦ.symm (z.1, z.2.1))).2.2
      rw [h2, h1]
    · intro hz
      obtain ⟨-, h2, h3⟩ := hgraph (z.1, z.2.1) hzt
      rw [← hz] at h2
      rw [show κ z = κ (z.1, z.2.1, z.2.2) from rfl, h2]
      exact h3
  · have hGκ : ContinuousAt (fun z : P × F => (z.1, z.2, G z)) (t₀, q₀) :=
      continuousAt_fst.prodMk (continuousAt_snd.prodMk hG.continuousAt)
    have hκev : ∀ᶠ z in 𝓝 (t₀, q₀), AnalyticAt ℂ κ (z.1, z.2, G z) := by
      refine hGκ.tendsto.eventually ?_
      simpa [G, hΦback, hH0, hy₀] using hκ.eventually_analyticAt
    have hσev : ∀ᶠ z in 𝓝 (t₀, q₀), AnalyticAt ℂ σ (b z) := by
      refine hb.continuousAt.tendsto.eventually ?_
      simpa [b, hΦback] using hσ.eventually_analyticAt
    filter_upwards [eΦ.open_target.eventually_mem hΦt, hκev, hσev, hG.eventually_analyticAt,
      hb.eventually_analyticAt] with z hz hκz hσz hGz hbz
    refine ⟨(hgraph z hz).2.1, fun a => ?_⟩
    have h1 := hσz.differentiableAt.hasFDerivAt.comp z hbz.differentiableAt.hasFDerivAt
    have h2 := hκz.differentiableAt.hasFDerivAt.comp (f := fun w : P × F => (w.1, w.2, G w)) z
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hGz.differentiableAt.hasFDerivAt))
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      ((eΦ.open_target.eventually_mem hz).mono fun w hw => ((hgraph w hw).2.1).symm))
    simpa using DFunLike.congr_fun h3 ((0 : P), a)

end FarTopology.SkeinFloer

end
