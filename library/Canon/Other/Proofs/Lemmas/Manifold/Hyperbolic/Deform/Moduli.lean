import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Flatness
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Gauge
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Multiplicative cocycles near the trivial one

The small multiplicative cocycles on the cover of the core are, up to the gauge action,
parametrised analytically by the traces of their meridians: the exact part of the defect and the
traces have surjective derivative, the inverse function theorem solves them on a complement of its
kernel, and the kernel is the coboundaries, which the gauge action absorbs.

## Main results

* `Canon.CoreCover.exists_moduli`
-/

noncomputable section

open Set Filter Asymptotics
open scoped MatrixGroups Matrix.Norms.Operator Topology

namespace Canon

open UpperHalfSpace3

variable (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [Module.Finite 𝕜 ℂ]

/-- The Lie algebra is finite-dimensional over the scalars. -/
theorem Sl2.moduleFinite : Module.Finite 𝕜 Sl2 :=
  Module.Finite.trans ℂ Sl2

namespace CoreCover

variable {ι V : Type*} [Fintype ι] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}
  [Fintype (baseTuples Γ g h c r 0)] [Fintype (baseTuples Γ g h c r 1)]
  [Fintype (baseTuples Γ g h c r 2)] [Fintype (baseTuples Γ g h c r 3)]

omit [Fintype ι] [Fintype (baseTuples Γ g h c r 2)] [Fintype (baseTuples Γ g h c r 3)] in
/-- If `G` and the closed cochains with vanishing classes span, every small flat cochain is a
gauge transform of a flat one in any neighbourhood of zero in `G`. -/
theorem eventually_gauge_of_sup_eq_top (hlin : ActsLinearly Γ 𝕜) {P Q : ι → List (Γ × V)}
    {S : ι → Set (Fin 3 → Γ × V)} (hH : HasCuspCohomology g h c r m l P Q S)
    (G : Submodule 𝕜 (baseTuples Γ g h c r 1 → Sl2))
    (hG : ∀ u, ∃ k, coboundaryL g h c r 1 hlin k = 0 ∧
      (∀ i, cuspClass (g i) (spread k) (pathWord (P i)) = 0) ∧ u - k ∈ G)
    {N : G → Prop} (hN : ∀ᶠ v in 𝓝 0, N v) :
    ∀ᶠ u : baseTuples Γ g h c r 1 → Sl2 in 𝓝 0,
      (∀ s, Meets g h c r s → edgeHom u (triangleWord s) = 1) →
      ∃ v : G, N v ∧ defect v.1 = (0 : baseTuples Γ g h c r 2 → Sl2) ∧ ∃ C : Γ × V → SL(2, ℂ),
        (∀ (γ : Γ) (x : Γ × V), C (γ * x.1, x.2) = twist γ.1 (C x)) ∧
        ∀ x y, Meets g h c r ![x, y] → edgeHom u (FreeGroup.of (x, y)) =
          C x * edgeHom v.1 (FreeGroup.of (x, y)) * (C y)⁻¹ := by
  have := Sl2.moduleFinite 𝕜
  set inc := (ContinuousLinearMap.id 𝕜 (baseTuples Γ g h c r 0 → Sl2)).prodMap G.subtypeL
  have hinc0 : inc 0 = 0 := map_zero _
  set T : (baseTuples Γ g h c r 0 → Sl2) × G → baseTuples Γ g h c r 1 → Sl2 :=
    (fun x => gauge x.1 x.2) ∘ inc
  have hTa : AnalyticAt 𝕜 T 0 :=
    (analyticAt_gauge hlin).comp_of_eq (inc.analyticAt 0) hinc0
  set D := ((ContinuousLinearMap.snd 𝕜 (baseTuples Γ g h c r 0 → Sl2)
    (baseTuples Γ g h c r 1 → Sl2)) -
      (coboundaryL g h c r 0 hlin).comp (ContinuousLinearMap.fst 𝕜 _ _)).comp inc
  have hTd : HasStrictFDerivAt T D 0 := by
    have hd : fderiv 𝕜 T 0 = D :=
      (HasFDerivAt.comp 0 (hinc0.symm ▸ hasFDerivAt_gauge hlin) inc.hasFDerivAt).fderiv
    exact hd ▸ hTa.hasStrictFDerivAt
  have hDsurj : D.range = ⊤ := LinearMap.range_eq_top.2 fun u => by
    obtain ⟨k, hk1, hk2, hkG⟩ := hG u
    obtain ⟨b, hb, hbk⟩ := hH.exists_coboundary_eq (spread k) (spread_mem_cochains k)
      (by
        rw [← spread_coboundaryL hlin, hk1]
        funext s
        by_cases hs : Meets g h c r s <;> simp [spread, hs]) hk2
    refine ⟨(-fun s => b s.1, ⟨u - k, hkG⟩), ?_⟩
    have hbv : coboundaryL g h c r 0 hlin (fun s => b s.1) = k := funext fun s => by
      rw [coboundaryL_apply, spread_restrict hb, hbk, spread_coe]
    show u - k - coboundaryL g h c r 0 hlin (-fun s => b s.1) = u
    rw [map_neg, hbv, sub_neg_eq_add, sub_add_cancel]
  have : CompleteSpace G := FiniteDimensional.complete 𝕜 G
  have : CompleteSpace (baseTuples Γ g h c r 0 → Sl2) := FiniteDimensional.complete 𝕜 _
  have : CompleteSpace (baseTuples Γ g h c r 1 → Sl2) := FiniteDimensional.complete 𝕜 _
  have hmap := hTd.map_nhds_eq_of_surj hDsurj
  rw [show T 0 = 0 from gauge_zero] at hmap
  rw [← hmap, eventually_map]
  filter_upwards [(inc.continuous.tendsto' 0 0 hinc0).eventually eventually_edgeHom_gauge,
    (continuous_snd.tendsto' 0 (0 : G) rfl).eventually hN] with x hx hxN hflat
  set C : Γ × V → SL(2, ℂ) := vertexMatrix x.1
  set v : baseTuples Γ g h c r 1 → Sl2 := x.2.1
  have htri : ∀ s : Fin 3 → Γ × V, Meets g h c r s → edgeHom v (triangleWord s) = 1 := by
    intro s hs
    have hp : ∀ i j : Fin 3, Meets g h c r ![s i, s j] := fun i j => by
      convert hs.comp ![i, j] using 1
      funext k
      fin_cases k <;> rfl
    have h1 := hflat s hs
    simp only [triangleWord, map_mul, map_inv] at h1 ⊢
    rw [show edgeHom (T x) (FreeGroup.of (s 0, s 1)) = _ from hx.2 _ _ (hp 0 1),
      show edgeHom (T x) (FreeGroup.of (s 1, s 2)) = _ from hx.2 _ _ (hp 1 2),
      show edgeHom (T x) (FreeGroup.of (s 0, s 2)) = _ from hx.2 _ _ (hp 0 2)] at h1
    refine (conj_eq_one_iff (a := C (s 0))).1 (Eq.trans ?_ h1)
    show _ = C _ * edgeHom v _ * (C _)⁻¹ * (C _ * edgeHom v _ * (C _)⁻¹) *
      (C _ * edgeHom v _ * (C _)⁻¹)⁻¹
    group
  refine ⟨x.2, hxN, funext fun s => ?_, C, fun γ p => vertexMatrix_translate hx.1 γ p,
    fun p q hpq => hx.2 p q hpq⟩
  rw [defect, htri s.1 s.2.1, Matrix.SpecialLinearGroup.coe_one, Sl2.ofMatrix_one, Pi.zero_apply]

/-- The small multiplicative cocycles are, up to gauge, an analytic family parametrised by the
traces of their meridians. -/
theorem exists_moduli (hD : IsCuspData Γ g h m l τ) (hlin : ActsLinearly Γ 𝕜)
    {P Q : ι → List (Γ × V)} {S : ι → Set (Fin 3 → Γ × V)}
    (hH : HasCuspCohomology g h c r m l P Q S) (hS : ∀ i, ∀ s ∈ S i, Meets g h c r s)
    (hloop : ∀ i, loopWord (m i) (l i) (P i) (Q i) ∈
      Subgroup.normalClosure (triangleWord '' S i)) :
    ∃ (U : Set (ι → ℂ)) (a : (ι → ℂ) → baseTuples Γ g h c r 1 → Sl2),
      IsOpen U ∧ 0 ∈ U ∧ a 0 = 0 ∧ AnalyticOnNhd 𝕜 a U ∧
      (∀ z ∈ U, IsSmall (a z) ∧ (∀ s, Meets g h c r s → edgeHom (a z) (triangleWord s) = 1) ∧
        meridianTrace g P (a z) = z) ∧
      ∀ N ∈ 𝓝 (0 : ι → ℂ), ∀ᶠ u : baseTuples Γ g h c r 1 → Sl2 in 𝓝 0,
        (∀ s, Meets g h c r s → edgeHom u (triangleWord s) = 1) →
        ∃ z ∈ N, z ∈ U ∧ ∃ C : Γ × V → SL(2, ℂ),
          (∀ (γ : Γ) (x : Γ × V), C (γ * x.1, x.2) = twist γ.1 (C x)) ∧
          ∀ x y, Meets g h c r ![x, y] → edgeHom u (FreeGroup.of (x, y)) =
            C x * edgeHom (a z) (FreeGroup.of (x, y)) * (C y)⁻¹ := by
  have := Sl2.moduleFinite 𝕜
  set δ := coboundaryL g h c r 1 hlin
  set B := δ.toLinearMap.range
  obtain ⟨π₀, hπ₀⟩ := B.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype B)
  set π : (baseTuples Γ g h c r 2 → Sl2) →L[𝕜] B := LinearMap.toContinuousLinearMap π₀
  have hπB : ∀ (f) (hf : f ∈ B), π f = ⟨f, hf⟩ := fun f hf =>
    LinearMap.congr_fun hπ₀ ⟨f, hf⟩
  set κ : (baseTuples Γ g h c r 1 → Sl2) →L[𝕜] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i =>
      ((frameEntry (g i)).restrictScalars 𝕜).comp (edgeSumL hlin (pathWord (P i)))
  have hκ : ∀ (x : baseTuples Γ g h c r 1 → Sl2) i,
      κ x i = cuspClass (g i) (spread x) (pathWord (P i)) := fun x i => by
    show frameEntry (g i) (edgeSumL hlin _ x) = _
    rw [edgeSumL_apply, frameEntry_edgeSum]
  set Φ : (baseTuples Γ g h c r 1 → Sl2) → B × (ι → ℂ) := fun u =>
    (π (defect u), meridianTrace g P u)
  set L : (baseTuples Γ g h c r 1 → Sl2) →L[𝕜] B × (ι → ℂ) := (π.comp δ).prod κ
  have h0 : IsSmall (0 : baseTuples Γ g h c r 1 → Sl2) := fun s => by simp [Sl2.disc]
  have hΦL : HasFDerivAt Φ L 0 :=
    (π.hasFDerivAt.comp 0 (hasFDerivAt_defect hlin)).prodMk (hasFDerivAt_meridianTrace hlin P)
  have hΦa : AnalyticAt 𝕜 Φ 0 :=
    ((π.analyticAt _).comp (analyticAt_defect hlin h0)).prod (analyticAt_meridianTrace hlin P h0)
  have hd0 : defect (0 : baseTuples Γ g h c r 1 → Sl2) =
      (0 : baseTuples Γ g h c r 2 → Sl2) := by
    funext s
    rw [defect, edgeHom_zero, Matrix.SpecialLinearGroup.coe_one, Sl2.ofMatrix_one, Pi.zero_apply]
  have hm0 : meridianTrace g P (0 : baseTuples Γ g h c r 1 → Sl2) = 0 := by
    funext i
    rw [meridianTrace, edgeHom_zero, Matrix.SpecialLinearGroup.coe_one, one_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    simp [translationMatrix, Matrix.trace_fin_two]
    norm_num
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hd0, hm0]
  -- the derivative is surjective
  have hsurj : Function.Surjective L := by
    rintro ⟨⟨f, e, he⟩, z⟩
    obtain ⟨x, hx, hxc, hxz⟩ := hH.exists_cuspClass_eq fun i => z i - κ e i
    set x' : baseTuples Γ g h c r 1 → Sl2 := fun s => x s.1
    have hx1 : δ x' = 0 := funext fun s => by
      rw [coboundaryL_apply, spread_restrict hx, hxc]
      rfl
    have hx2 : ∀ i, κ x' i = z i - κ e i := fun i => by rw [hκ, spread_restrict hx, hxz]
    refine ⟨e + x', Prod.ext ?_ (funext fun i => ?_)⟩
    · show π (δ (e + x')) = _
      rw [map_add, hx1, add_zero, show δ e = f from he]
      exact hπB f ⟨e, he⟩
    · show κ (e + x') i = z i
      rw [map_add, Pi.add_apply, hx2]
      ring
  -- solving on a complement of the kernel
  obtain ⟨G, hG⟩ := L.toLinearMap.ker.exists_isCompl
  have hbij : Function.Bijective (L.toLinearMap ∘ₗ G.subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
    · exact Subtype.ext ((Submodule.disjoint_def.1 hG.disjoint) v.1 hv v.2)
    · obtain ⟨e, he⟩ := hsurj w
      obtain ⟨k, hk, v, hv, hkv⟩ := Submodule.mem_sup.1
        (hG.sup_eq_top.symm ▸ Submodule.mem_top : e ∈ L.toLinearMap.ker ⊔ G)
      refine ⟨⟨v, hv⟩, ?_⟩
      show L v = w
      rw [← he, ← hkv, map_add, show L k = 0 from hk, zero_add]
  set LE : G ≃L[𝕜] B × (ι → ℂ) :=
    (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have : CompleteSpace G := FiniteDimensional.complete 𝕜 G
  have hΨa : AnalyticAt 𝕜 (Φ ∘ G.subtypeL) 0 := hΦa.comp_of_eq (G.subtypeL.analyticAt 0) rfl
  have hΨd : HasStrictFDerivAt (Φ ∘ G.subtypeL) (LE : G →L[𝕜] B × (ι → ℂ)) 0 := by
    have hd : fderiv 𝕜 (Φ ∘ G.subtypeL) 0 = (LE : G →L[𝕜] B × (ι → ℂ)) :=
      (HasFDerivAt.comp 0 (show HasFDerivAt Φ L (G.subtypeL 0) by simpa using hΦL)
        G.subtypeL.hasFDerivAt).fderiv
    exact hd ▸ hΨa.hasStrictFDerivAt
  set e := hΨd.toOpenPartialHomeomorph (Φ ∘ G.subtypeL)
  have he0 : (0 : G) ∈ e.source := hΨd.mem_toOpenPartialHomeomorph_source
  have hec : ⇑e = Φ ∘ G.subtypeL := hΨd.toOpenPartialHomeomorph_coe
  have he00 : e 0 = 0 := by simp [hec, hΦ0]
  set a : (ι → ℂ) → baseTuples Γ g h c r 1 → Sl2 := fun z =>
    (e.symm ((0 : B), z) : baseTuples Γ g h c r 1 → Sl2)
  have ha0 : a 0 = 0 := by
    simp only [a]
    rw [show ((0 : B), (0 : ι → ℂ)) = e 0 from he00.symm, e.left_inv he0]
    rfl
  have haa : AnalyticAt 𝕜 a 0 := by
    refine (G.subtypeL.analyticAt _).comp ?_
    have hsymm : AnalyticAt 𝕜 e.symm (e 0) :=
      e.analyticAt_symm' he0 (hec ▸ hΨa) (hec ▸ hΨd.hasFDerivAt.fderiv)
    exact hsymm.comp_of_eq (analyticAt_const.prod analyticAt_id) he00.symm
  -- the solutions are flat
  set π' : (baseTuples Γ g h c r 2 → Sl2) →L[ℝ] (baseTuples Γ g h c r 2 → Sl2) :=
    (B.subtypeL.comp π).toLinearMap.toAddMonoidHom.toRealLinearMap (B.subtypeL.comp π).continuous
  have hflat : ∀ᶠ u : baseTuples Γ g h c r 1 → Sl2 in 𝓝 0, π (defect u) = 0 → defect u = 0 := by
    refine (eventually_defect_eq_zero hD hH hS hloop π' fun x hx => ?_).mono fun u hu h =>
      hu (show (B.subtype (π (defect u))) = 0 by rw [h, map_zero])
    have hmem : coboundaryL g h c r 1 actsLinearly_real x = δ x := funext fun s => by
      rw [coboundaryL_apply, coboundaryL_apply]
    rw [hmem] at hx ⊢
    have hx' : (π (δ x) : baseTuples Γ g h c r 2 → Sl2) = 0 := hx
    exact (congrArg Subtype.val (hπB _ ⟨x, rfl⟩)).symm.trans hx'
  have hgood : ∀ᶠ z in 𝓝 (0 : ι → ℂ), AnalyticAt 𝕜 a z ∧ ((0 : B), z) ∈ e.target ∧
      IsSmall (a z) ∧ (π (defect (a z)) = 0 → defect (a z) = 0) ∧
      ∀ s, Meets g h c r s → edgeHom (a z) (triangleWord s) =
        Sl2.toSL (spread (defect (a z)) s) := by
    have hat : Tendsto a (𝓝 0) (𝓝 0) := ha0 ▸ haa.continuousAt
    filter_upwards [haa.eventually_analyticAt,
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (show ((0 : B), (0 : ι → ℂ)) ∈ e.target by
          rw [show ((0 : B), (0 : ι → ℂ)) = e 0 from he00.symm]
          exact e.map_source he0)),
      hat.eventually eventually_edgeHom_triangleWord, hat.eventually hflat] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3.1, h4, h3.2⟩
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 hgood
  have hsol : ∀ z ∈ U, π (defect (a z)) = 0 ∧ meridianTrace g P (a z) = z := fun z hz => by
    have h := e.right_inv (hU z hz).2.1
    rw [hec] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨U, a, hUo, hU0, ha0, fun z hz => (hU z hz).1, fun z hz => ⟨(hU z hz).2.2.1,
    fun s hs => ?_, (hsol z hz).2⟩, fun N hN => ?_⟩
  · rw [(hU z hz).2.2.2.2 s hs, (hU z hz).2.2.2.1 (hsol z hz).1,
      spread_of_meets _ hs, Pi.zero_apply, map_zero, Sl2.toSL_zero]
  -- every small flat cochain is a gauge transform of a solution
  have hN' : ∀ᶠ v : G in 𝓝 0, v ∈ e.source ∧
      meridianTrace g P (v : baseTuples Γ g h c r 1 → Sl2) ∈ N ∩ U := by
    have hmt : Tendsto (fun v : G => meridianTrace g P (v : baseTuples Γ g h c r 1 → Sl2))
        (𝓝 0) (𝓝 0) := hm0 ▸ (analyticAt_meridianTrace hlin P h0).continuousAt.tendsto.comp
          (G.subtypeL.continuous.tendsto' 0 0 rfl)
    filter_upwards [e.open_source.mem_nhds he0, hmt.eventually (inter_mem hN (hUo.mem_nhds hU0))]
      with v h1 h2
    exact ⟨h1, h2⟩
  have hGk : ∀ u, ∃ k, coboundaryL g h c r 1 hlin k = 0 ∧
      (∀ i, cuspClass (g i) (spread k) (pathWord (P i)) = 0) ∧ u - k ∈ G := fun u => by
    obtain ⟨k, hk, v, hv, hkv⟩ := Submodule.mem_sup.1
      (hG.sup_eq_top.symm ▸ Submodule.mem_top : u ∈ L.toLinearMap.ker ⊔ G)
    have hk' : L k = 0 := hk
    refine ⟨k, Subtype.ext_iff.1 ((hπB _ ⟨k, rfl⟩).symm.trans (congrArg Prod.fst hk')),
      fun i => ?_, by rwa [← hkv, add_sub_cancel_left]⟩
    rw [← hκ]
    exact congrFun (congrArg Prod.snd hk') i
  filter_upwards [eventually_gauge_of_sup_eq_top 𝕜 hlin hH G hGk hN'] with u hu hflat'
  obtain ⟨v, ⟨hsrc, hzN, hzU⟩, hdv, C, hC, hCe⟩ := hu hflat'
  refine ⟨meridianTrace g P v.1, hzN, hzU, C, hC, fun p q hpq => ?_⟩
  have hev : e v = ((0 : B), meridianTrace g P v.1) := by
    rw [hec]
    show (π (defect v.1), _) = _
    rw [hdv, map_zero]
    rfl
  rw [hCe p q hpq]
  simp only [a]
  rw [← hev, e.left_inv hsrc]

end CoreCover

end Canon

end
