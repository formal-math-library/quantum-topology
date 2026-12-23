/-
Straightening a sheet which crosses the plane of the Whitney bigon to a fibre.
-/
import Canon.Lemmas.TopologicalFour.Immersion.PushDown
import Canon.Lemmas.Manifold.GermExtension

/-!
# Straightening a crossing sheet

A germ of a surface in the Whitney model crossing the plane `u = v = 0` transversally is near the
crossing the graph of a map of `(u, v)` into that plane, and a family supported near the crossing,
which keeps the plane, ends by carrying the fibre over the crossing onto the germ.

## Main result

* `TopologicalFour.Whitney.exists_straightenToFibre`: the family.
-/

open Set Function Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour.Whitney

/-- **Straightening to a fibre.**  A germ `S` crossing the plane of the bigon transversally at
`((x₀, 0, 0), r₀)` is the image of the fibre there under the end of a family which is supported in
a given neighbourhood and keeps the plane; the fibre's parameter is the `(u, v)` of the germ, which
fills a neighbourhood of the origin. -/
theorem exists_straightenToFibre {O : Set Space} (hO : IsOpen O) {x₀ r₀ : ℝ}
    (hq : (((x₀, 0, 0), r₀) : Space) ∈ O) {S : ℝ × ℝ → Space}
    (hS : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ S w) (hS0 : S 0 = ((x₀, 0, 0), r₀))
    (htr : Injective fun w => (fderiv ℝ S 0 w).1.2) :
    ∃ Θ : ℝ → Space → Space, IsSupportedFamily O Θ ∧
      (∀ t z, (Θ t z).1.2 = 0 ↔ z.1.2 = 0) ∧
      (∀ᶠ w in 𝓝 0, Θ 1 (fibre x₀ r₀ (S w).1.2) = S w) ∧
      Filter.map (fun w => (S w).1.2) (𝓝 0) = 𝓝 0 := by
  set π : Space →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  set k : ℝ × ℝ → ℝ × ℝ := fun w => (S w).1.2
  have hk : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ k w := by
    filter_upwards [hS] with w hw using π.contDiff.contDiffAt.comp w hw
  have hk0 : k 0 = 0 := by simp [k, hS0]
  have hSd : DifferentiableAt ℝ S 0 := hS.self_of_nhds.differentiableAt (by simp)
  have hkd : fderiv ℝ k 0 = π.comp (fderiv ℝ S 0) :=
    (π.hasFDerivAt.comp 0 hSd.hasFDerivAt).fderiv
  have hk0bij : Bijective (fderiv ℝ k 0) := by
    rw [hkd]
    exact ⟨htr, (LinearMap.injective_iff_surjective
      (f := (π.comp (fderiv ℝ S 0)).toLinearMap)).1 htr⟩
  let k' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective
    (fderiv ℝ k 0).toLinearMap hk0bij).toContinuousLinearEquiv
  have hk' : HasStrictFDerivAt k (k' : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 :=
    (hk.self_of_nhds.hasStrictFDerivAt (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hmap : Filter.map k (𝓝 0) = 𝓝 0 := by
    have := hk'.map_nhds_eq_of_equiv
    rwa [hk0] at this
  have hnear : ∀ᶠ w in 𝓝 0, Bijective (fderiv ℝ k w) := by
    have hc := hk.self_of_nhds.continuousAt_fderiv (by simp)
    filter_upwards [hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨k', ContinuousLinearMap.ext fun _ => rfl⟩)] with w ⟨L, hL⟩
    rw [← hL]
    exact L.bijective
  set e := hk'.toOpenPartialHomeomorph k
  obtain ⟨G, hG, hGo, h0G⟩ := eventually_nhds_iff.1
    ((hS.and hnear).and (e.open_source.mem_nhds hk'.mem_toOpenPartialHomeomorph_source))
  have hinj : InjOn k G := e.injOn.mono fun w hw => (hG w hw).2
  have hGS : ContDiffOn ℝ ∞ S G := fun w hw => (hG w hw).1.1.contDiffWithinAt
  obtain ⟨hopen, hσ⟩ := contDiffOn_invFunOn_of_bijective_fderiv hGo
    (π.contDiff.comp_contDiffOn hGS) hinj fun w hw => (hG w hw).1.2
  let W : Set Space := π ⁻¹' (k '' G)
  have hW : IsOpen W := hopen.preimage π.continuous
  have hqW : (((x₀, 0, 0), r₀) : Space) ∈ W := ⟨0, h0G, hk0.trans (Prod.mk_zero_zero.symm.trans rfl)⟩
  let d : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((S (invFunOn k G p)).1.1 - x₀, (S (invFunOn k G p)).2 - r₀)
  have hd : ContDiffOn ℝ ∞ d (k '' G) := by
    have h := hGS.comp hσ fun p hp => invFunOn_mem hp
    exact ((contDiff_fst.comp contDiff_fst).comp_contDiffOn h |>.sub contDiffOn_const).prodMk
      ((contDiff_snd.comp_contDiffOn h).sub contDiffOn_const)
  have hd0 : d 0 = 0 := by
    have h : invFunOn k G 0 = 0 := by
      conv_lhs => rw [← hk0]
      exact hinj.leftInvOn_invFunOn h0G
    simp [d, h, hS0]
  let f : ℝ → Space → Space := fun s z =>
    ((z.1.1 + s * (d z.1.2).1, z.1.2), z.2 + s * (d z.1.2).2)
  have hdW : ∀ z ∈ W, ContDiffAt ℝ ∞ (fun z : Space => d z.1.2) z := fun z hz =>
    (hd.contDiffAt (hopen.mem_nhds hz)).comp z π.contDiff.contDiffAt
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := fun p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Space => d p.2.1.2) p :=
      (hdW p.2 hp.2).comp p contDiffAt_snd
    exact ((((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).contDiffAt.add
      (contDiffAt_fst.mul (contDiff_fst.contDiffAt.comp p h1))).prodMk
        (π.contDiff.comp contDiff_snd).contDiffAt).prodMk
      ((contDiff_snd.comp contDiff_snd).contDiffAt.add
        (contDiffAt_fst.mul (contDiff_snd.contDiffAt.comp p h1)))).contDiffWithinAt
  have hfq : ∀ s, f s ((x₀, 0, 0), r₀) = ((x₀, 0, 0), r₀) := fun s => by
    simp [f, Prod.mk_zero_zero, hd0]
  obtain ⟨Θ, τ, hΘ, -, hkeep, -, -, hτ1, -, hext⟩ :=
    exists_supportedFamily_extending_keeping (K := {(((x₀, 0, 0), r₀) : Space)}) (V := ∅)
      (f := f) isCompact_singleton hW (singleton_subset_iff.2 hqW) hf
      (fun z _ => by simp [f]) hO isOpen_empty (fun s y hy => hy.1.elim)
      (fun s _ => injOn_singleton _ _)
      (fun s _ z hz => by
        obtain rfl : z = ((x₀, 0, 0), r₀) := hz
        have hback : ∀ᶠ z in 𝓝 (((x₀, 0, 0), r₀) : Space), f (-s) (f s z) = z :=
          Eventually.of_forall fun z => by simp [f]
        have d1 : DifferentiableAt ℝ (f s) ((x₀, 0, 0), r₀) :=
          ((hf.contDiffAt ((isOpen_univ.prod hW).mem_nhds (x := (s, _)) ⟨trivial, hqW⟩)).comp _
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        have d2 : DifferentiableAt ℝ (f (-s)) (f s ((x₀, 0, 0), r₀)) := by
          rw [hfq]
          exact ((hf.contDiffAt ((isOpen_univ.prod hW).mem_nhds (x := (-s, _)) ⟨trivial, hqW⟩)).comp
            _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        have e1 : (fderiv ℝ (f (-s)) (f s ((x₀, 0, 0), r₀))).comp
            (fderiv ℝ (f s) ((x₀, 0, 0), r₀)) = ContinuousLinearMap.id ℝ Space := by
          rw [← fderiv_comp _ d2 d1,
            EventuallyEq.fderiv_eq (show f (-s) ∘ f s =ᶠ[𝓝 _] id from hback), fderiv_id]
        have hi : Injective (fderiv ℝ (f s) ((x₀, 0, 0), r₀) : Space →ₗ[ℝ] Space) :=
          LeftInverse.injective (g := fderiv ℝ (f (-s)) (f s ((x₀, 0, 0), r₀)))
            fun v => congr($e1 v)
        exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)
      fun s _ z hz => by
        obtain rfl : z = ((x₀, 0, 0), r₀) := hz
        exact Or.inl (by rw [hfq]; exact hq)
  refine ⟨Θ, hΘ, fun t z => ?_, ?_, hmap⟩
  · exact hkeep (LinearMap.ker π.toLinearMap) (fun r _ y _ => Iff.rfl) t z
  · have hfib : ContinuousAt (fun w => fibre x₀ r₀ (k w)) 0 := by
      have := hk.self_of_nhds.continuousAt
      unfold fibre
      fun_prop
    have htend : Tendsto (fun w => fibre x₀ r₀ (k w)) (𝓝 0) (𝓝 (((x₀, 0, 0), r₀) : Space)) := by
      have := hfib.tendsto
      rwa [show fibre x₀ r₀ (k 0) = ((x₀, 0, 0), r₀) by simp [fibre, hk0]] at this
    filter_upwards [htend.eventually (hext.filter_mono (nhds_le_nhdsSet (mem_singleton _))),
      hGo.mem_nhds h0G] with w hw hwG
    rw [hw 1, hτ1]
    have hσw : invFunOn k G (k w) = w := hinj.leftInvOn_invFunOn hwG
    simp only [f, fibre, d, one_mul, Prod.mk.eta, hσw, add_sub_cancel]
    rfl

end TopologicalFour.Whitney
