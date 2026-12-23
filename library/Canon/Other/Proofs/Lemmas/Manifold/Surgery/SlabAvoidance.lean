import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Slab.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp

/-!
# Surgery gluings whose cores avoid given slabs

A surgered manifold may contain finitely many disjoint slabs of space, such as standard
handlebodies. The cores of the surgery meet almost every level of a slab in finitely many points,
so an isotopy of the manifold moves them off all slabs; the slabs are then read in space, off the
link.

## Main results

* `Canon.IsIsotopicToIdIn.exists_push`
* `Canon.exists_isIsotopicToIdIn_slabs_avoiding`
* `Canon.Link.IsSurgeryGluing.exists_slabs_avoiding`
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace E3 F] {G : Type*} [TopologicalSpace G]
  [ChartedSpace E3 G] [IsManifold (𝓡 3) ∞ G] [Nonempty G]

/-- An injective local diffeomorphism of an open set has open images and a smooth inverse. -/
theorem isOpen_image_and_contMDiffAt_invFunOn {f : G → F} {U : Set G} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f U) :
    IsOpen (f '' U) ∧ ∀ y ∈ f '' U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn f U) y := by
  have h : ∀ x ∈ U, map f (𝓝 x) = 𝓝 (f x) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn f U) (f x) := fun x hx =>
    map_nhds_and_contMDiffAt_invFunOn hU
      (fun y hy => (hf y hy).contMDiffAt.contMDiffWithinAt) hinj hx
      ((hf x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine ⟨isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, hxy⟩ =>
    hxy ▸ (h x hx).1 ▸ image_mem_map (hU.mem_nhds hx), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (h x hx).2

/-- An isotopy inside the domain of an injective local diffeomorphism is carried to an
isotopy of the manifold inside its image. -/
theorem IsIsotopicToIdIn.exists_push [T2Space F] {f : G → F} {U : Set G} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f U) {h : G → G}
    (hh : IsIsotopicToIdIn (𝓡 3) U h) :
    ∃ H, IsIsotopicToIdIn (𝓡 3) (f '' U) H ∧ ∀ x ∈ U, H (f x) = f (h x) := by
  classical
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKU, hKΦ⟩ := hh
  obtain ⟨hVo, hη⟩ := isOpen_image_and_contMDiffAt_invFunOn hU hf hinj
  set η := invFunOn f U
  have hηf : ∀ x ∈ U, η (f x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hfix : ∀ t, ∀ x ∉ K, (Φ t).symm x = x := fun t x hx => by
    conv_lhs => rw [← hKΦ t x hx]
    exact (Φ t).symm_apply_apply x
  have hmap : ∀ g : ℝ → G → G, (∀ t, Injective (g t)) → (∀ t, ∀ x ∉ K, g t x = x) →
      ∀ t, MapsTo (g t) U U := fun g hgi hg t x hx => by
    by_contra hn
    exact hn (by rwa [hgi t (hg t _ fun hm => hn (hKU hm))])
  set E : (ℝ → G → G) → ℝ → F → F := fun g t y =>
    if y ∈ f '' U then f (g t (η y)) else y with hE
  have hEf : ∀ g t, ∀ x ∈ U, E g t (f x) = f (g t x) := fun g t x hx => by
    simp only [hE, if_pos (mem_image_of_mem f hx), hηf x hx]
  have hout : ∀ g : ℝ → G → G, (∀ t, ∀ x ∉ K, g t x = x) → ∀ t, ∀ y ∉ f '' K,
      E g t y = y := fun g hg t y hy => by
    by_cases hyU : y ∈ f '' U
    · obtain ⟨x, hx, rfl⟩ := hyU
      rw [hEf g t x hx, hg t x fun hxK => hy (mem_image_of_mem f hxK)]
    · simp only [hE, if_neg hyU]
  have hfK : IsClosed (f '' K) :=
    (hK.image_of_continuousOn fun x hx =>
      (hf x (hKU hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hsm : ∀ g : ℝ → G → G, ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × G => g p.1 p.2) →
      (∀ t, Injective (g t)) → (∀ t, ∀ x ∉ K, g t x = x) →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × F => E g p.1 p.2 := by
    rintro g hg hgi hgK ⟨t, y⟩
    by_cases hy : y ∈ f '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞
          (fun p : ℝ × F => (p.1, η p.2)) (t, f x) :=
        contMDiffAt_fst.prodMk ((hη _ (mem_image_of_mem f hx)).comp (t, f x) contMDiffAt_snd)
      have h2 := (hf _ (hmap g hgi hgK t hx)).contMDiffAt
      refine (h2.comp_of_eq (hg.contMDiffAt.comp (t, f x) h1)
        (by simp [hηf x hx])).congr_of_eventuallyEq
        ?_
      filter_upwards [(continuous_snd.tendsto (t, f x)).eventually
        (hVo.mem_nhds (mem_image_of_mem f hx))] with p hp
      exact if_pos hp
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto (t, y)).eventually (hfK.isOpen_compl.mem_nhds
        (show y ∈ (f '' K)ᶜ from fun hm => hy (image_mono hKU hm)))] with p hp
      exact hout g hgK _ _ hp
  have hinv : ∀ g g' : ℝ → G → G, (∀ t x, g t (g' t x) = x) →
      (∀ t, MapsTo (g' t) U U) → ∀ t y, E g t (E g' t y) = y := fun g g' hgg hm t y => by
    by_cases hy : y ∈ f '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hEf g' t x hx, hEf g t _ (hm t hx), hgg]
    · simp only [hE, if_neg hy]
  have hi : ∀ t, Injective fun x => Φ t x := fun t => (Φ t).injective
  have hi' : ∀ t, Injective fun x => (Φ t).symm x := fun t => (Φ t).symm.injective
  have hs := hsm (fun t x => Φ t x) hΦ hi hKΦ
  have hs' := hsm (fun t x => (Φ t).symm x) hΦ' hi' hfix
  let D : ℝ → F ≃ₘ⟮𝓡 3, 𝓡 3⟯ F := fun t =>
    { toFun := E (fun t x => Φ t x) t
      invFun := E (fun t x => (Φ t).symm x) t
      left_inv := hinv _ _ (fun t => (Φ t).symm_apply_apply)
        (hmap (fun t x => Φ t x) hi hKΦ) t
      right_inv := hinv _ _ (fun t => (Φ t).apply_symm_apply)
        (hmap (fun t x => (Φ t).symm x) hi' hfix) t
      contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hs'.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨D 1, ⟨D, hs, hs', fun y => ?_, rfl, f '' K, ?_, image_mono hKU,
    fun t y hy => hout _ hKΦ t y hy⟩, fun x hx => hEf (fun t x => Φ t x) 1 x hx⟩
  · show E (fun t x => Φ t x) 0 y = y
    by_cases hy : y ∈ f '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hEf (fun t x => Φ t x) 0 x hx, hΦ0]
    · simp only [hE, if_neg hy]
  · exact hK.image_of_continuousOn fun x hx =>
      (hf x (hKU hx)).contMDiffAt.continuousAt.continuousWithinAt

variable (L : E3 ≃L[ℝ] E2 × ℝ)

/-- Read through an injective local diffeomorphism, finitely many smooth curves of period one and
a finite set meet some level of any interval in a finite subset of any compact set. -/
theorem exists_level_finite [T2Space F] {f : E3 → F} {U C : Set E3} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f U) (hC : IsCompact C)
    (hCU : C ⊆ U) {m : ℕ} {c : Fin m → ℝ → F} (hc : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c j))
    (hp : ∀ j, Periodic (c j) 1) {Z : Set F} (hZ : Z.Finite) {a b : ℝ} (hab : a < b) :
    ∃ l ∈ Icc a b, (C ∩ f ⁻¹' ((⋃ j, range (c j)) ∪ Z) ∩ {x | (L x).2 = l}).Finite := by
  obtain ⟨hVo, hη⟩ := isOpen_image_and_contMDiffAt_invFunOn hU hf hinj
  set η := invFunOn f U
  let θ : Fin m → ℝ → ℝ := fun j t => (L (η (c j t))).2
  have hθ : ∀ j, ∀ t, c j t ∈ f '' U → DifferentiableAt ℝ (θ j) t := fun j t ht => by
    have h1 : ContDiffAt ℝ ∞ (fun t => η (c j t)) t :=
      ((hη _ ht).comp t (hc j t)).contDiffAt
    exact ((contDiff_snd.comp L.contDiff).contDiffAt.comp t h1).differentiableAt (by simp)
  have hnull := volume_iUnion_critical_eq_zero (f := θ) (s := fun j => {t | c j t ∈ f '' U}) hθ
  obtain ⟨l, hl, hlN⟩ : ∃ l ∈ Ioo a b,
      l ∉ ⋃ j, θ j '' {t ∈ {t | c j t ∈ f '' U} | deriv (θ j) t = 0} := by
    by_contra h
    push Not at h
    have := (measure_mono (μ := volume) h).trans hnull.le
    rw [Real.volume_Ioo] at this
    simp [not_le.2 hab] at this
  refine ⟨l, Ioo_subset_Icc_self hl, ?_⟩
  have hfC : IsClosed (f '' C) :=
    (hC.image_of_continuousOn fun x hx =>
      (hf x (hCU hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  let T : Fin m → Set ℝ := fun j => {t ∈ Icc 0 1 | c j t ∈ f '' C ∧ θ j t = l}
  have hT : ∀ j, (T j).Finite := fun j => by
    by_contra hinf
    obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_Icc.inter_right (hfC.preimage (hc j).continuous))
      fun u hu => ⟨hu.1, hu.2.1⟩
    have htU : c j t ∈ f '' U := image_mono hCU ht.2
    have hd := hθ j t htU
    have htl : θ j t = l := by
      by_contra hne
      obtain ⟨u, hu, hu'⟩ := (accPt_iff_frequently.1 hacc).and_eventually
        (hd.continuousAt.eventually_ne hne) |>.exists
      exact hu' hu.2.2.2
    have hne : deriv (θ j) t ≠ 0 := fun h0 =>
      hlN (mem_iUnion.2 ⟨j, t, ⟨htU, h0⟩, htl⟩)
    have hev := eventually_nhdsWithin_iff.1 (hd.hasDerivAt.eventually_ne hne (c := l))
    obtain ⟨u, hu, hu'⟩ := (accPt_iff_frequently.1 hacc).and_eventually hev |>.exists
    exact hu' hu.1 hu.2.2.2
  refine ((finite_iUnion fun j => ((hT j).image fun t => η (c j t))).union
    (hZ.image η)).subset ?_
  rintro x ⟨⟨hxC, hx⟩, hxl⟩
  have hxη : η (f x) = x := hinj.leftInvOn_invFunOn (hCU hxC)
  rcases hx with hx | hx
  · obtain ⟨j, t, ht⟩ := mem_iUnion.1 hx
    refine .inl (mem_iUnion.2 ⟨j, Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      ?_, ?_⟩, ?_⟩)
    all_goals
      have hper : c j (Int.fract t) = f x := by
        rw [Int.fract, ← (hp j).sub_int_mul_eq ⌊t⌋ (x := t), mul_one] at *
        exact ht
    · exact ⟨x, hxC, hper.symm⟩
    · show (L (η (c j _))).2 = l
      rw [hper, hxη]
      exact hxl
    · show η (c j _) = x
      rw [hper, hxη]
  · exact .inr ⟨f x, hx, hxη⟩

/-- Disjoint slabs in the domain of an injective local diffeomorphism are moved, by an isotopy
supported in that domain, off finitely many smooth curves of period one and finitely many
points. -/
theorem exists_isIsotopicToIdIn_slabs_avoiding [T2Space F] {f : E3 → F} {U : Set E3}
    (hU : IsOpen U) (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f U)
    {ι : Type*} [Finite ι] {P : ι → Set E2} {a b : ι → ℝ} (hP : ∀ i, IsCompact (P i))
    (hPc : ∀ i, IsPreconnected (P i)) (hPne : ∀ i, (P i).Nonempty) (hab : ∀ i, a i < b i)
    (hPU : ∀ i, L ⁻¹' P i ×ˢ Icc (a i) (b i) ⊆ U)
    (hdis : Pairwise (Disjoint on fun i => L ⁻¹' P i ×ˢ Icc (a i) (b i)))
    {m : ℕ} {c : Fin m → ℝ → F} (hc : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c j))
    (hp : ∀ j, Periodic (c j) 1) {Z : Set F} (hZ : Z.Finite) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) U h ∧
      ∀ i, ∀ x ∈ L ⁻¹' P i ×ˢ Icc (a i) (b i), f (h x) ∉ (⋃ j, range (c j)) ∪ Z := by
  classical
  have := Fintype.ofFinite ι
  set S : ι → Set E3 := fun i => L ⁻¹' P i ×ˢ Icc (a i) (b i)
  have hS : ∀ i, IsCompact (S i) := fun i =>
    L.toHomeomorph.isCompact_preimage.2 ((hP i).prod isCompact_Icc)
  obtain ⟨C, hC, hSC, hCU⟩ := exists_compact_between (isCompact_iUnion hS) hU (iUnion_subset hPU)
  set A := (⋃ j, range (c j)) ∪ Z
  have hA : IsClosed A := ((isClosed_iUnion_of_finite fun j =>
    ((hp j).compact_of_continuous one_ne_zero (hc j).continuous).isClosed)).union hZ.isClosed
  have hX : IsClosed (C ∩ f ⁻¹' A) := ContinuousOn.preimage_isClosed_of_isClosed
    (fun x hx => (hf x (hCU hx)).contMDiffAt.continuousAt.continuousWithinAt) hC.isClosed hA
  suffices h : ∀ s : Finset ι, ∃ h, IsIsotopicToIdIn (𝓡 3) (interior C) h ∧
      (∀ i ∈ s, ∀ x ∈ S i, h x ∉ C ∩ f ⁻¹' A) ∧ ∀ i ∉ s, ∀ x ∈ S i, h x = x by
    obtain ⟨h, hh, hhs, -⟩ := h Finset.univ
    exact ⟨h, hh.mono (interior_subset.trans hCU), fun i x hx hm => hhs i (Finset.mem_univ i) x hx
      ⟨interior_subset (hh.mapsTo (hSC (mem_iUnion.2 ⟨i, hx⟩))), hm⟩⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, .id, fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ _ _ => rfl⟩
  | @insert j s hj ih =>
    obtain ⟨h, hh, hhs, hhf⟩ := ih
    -- the other slabs and the slabs already moved stay put
    set R := (⋃ i ∈ s, h '' S i) ∪ ⋃ i ∈ (insert j s)ᶜ, S i
    have hR : IsClosed R := (((s.finite_toSet.isCompact_biUnion fun i _ =>
      (hS i).image hh.contMDiff.continuous)).union
        ((insert j s)ᶜ.finite_toSet.isCompact_biUnion fun i _ => hS i)).isClosed
    have hjO : S j ⊆ interior C \ R := fun x hx => by
      refine ⟨hSC (mem_iUnion.2 ⟨j, hx⟩), fun hm => ?_⟩
      rcases hm with hm | hm <;> simp only [mem_iUnion] at hm <;> obtain ⟨i, hi, hxi⟩ := hm
      · obtain ⟨y, hy, hyx⟩ := hxi
        obtain rfl : y = x := hh.bijective.injective (hyx.trans (hhf j hj x hx).symm)
        exact disjoint_left.1 (hdis fun e : i = j => hj (e ▸ hi)) hy hx
      · exact disjoint_left.1 (hdis fun e : i = j => by simp [e] at hi) hxi hx
    obtain ⟨l, hl, hfin⟩ := exists_level_finite L hU hf hinj hC hCU hc hp hZ (hab j)
    obtain ⟨g, hg, hgS⟩ := exists_isIsotopicToIdIn_slab_avoiding L (hP j) (hPc j) (hPne j)
      (isOpen_interior.sdiff hR) hjO hX ⟨l, hl, hfin.subset fun x hx => ⟨hx.1.2, hx.2⟩⟩
    refine ⟨g ∘ h, (hg.mono sdiff_subset).comp hh, fun i hi x hx => ?_, fun i hi x hx => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [comp_apply, hhf i hj x hx]
        exact disjoint_left.1 hgS (mem_image_of_mem g hx)
      · rw [comp_apply, hg.apply_of_notMem fun hm => hm.2
          (.inl (mem_biUnion hi (mem_image_of_mem h hx)))]
        exact hhs i hi x hx
    · rw [comp_apply, hhf i (fun hm => hi (Finset.mem_insert_of_mem hm)) x hx,
        hg.apply_of_notMem fun hm => hm.2 (.inr (mem_biUnion (Finset.mem_compl.2 hi) hx))]

/-- The slabs of a manifold obtained by surgery on a link of space are read in space off the link,
after the gluing is followed by a diffeomorphism of the manifold. -/
theorem Link.IsSurgeryGluing.exists_slabs_avoiding {M : ClosedOrientedManifold 3} {K : Link}
    {T : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
    {σ : Fin K.numComponents → ℝ × ℂ → M.carrier}
    (g : K.IsSurgeryGluing M.orientation T ψ σ) {f : EuclideanSpace ℝ (Fin 3) → M.carrier}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hfo : ∀ x ∈ U, PreservesOrientationAt (standardOrientation 3) M.orientation f x)
    (hinj : InjOn f U) {ι : Type*} [Finite ι] {P : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {a b : ι → ℝ} (hP : ∀ i, IsCompact (P i)) (hPc : ∀ i, IsPreconnected (P i))
    (hPne : ∀ i, (P i).Nonempty) (hab : ∀ i, a i < b i)
    (hPU : ∀ i, L ⁻¹' P i ×ˢ Icc (a i) (b i) ⊆ U)
    (hdis : Pairwise (Disjoint on fun i => L ⁻¹' P i ×ˢ Icc (a i) (b i))) :
    ∃ (ψ' : SphereThree → M.carrier) (σ' : Fin K.numComponents → ℝ × ℂ → M.carrier)
      (V : Set (EuclideanSpace ℝ (Fin 3)))
      (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      K.IsSurgeryGluing M.orientation T ψ' σ' ∧ IsOpen V ∧ V ⊆ U ∧
      (∀ i, L ⁻¹' P i ×ˢ Icc (a i) (b i) ⊆ V) ∧ InjOn e V ∧
      ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x ∧
        PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) e x ∧
        e x ∉ K.image ∧ ψ' (toSphereThree (e x)) = f x := by
  obtain ⟨h, hh, hav⟩ := exists_isIsotopicToIdIn_slabs_avoiding L hU hf hinj hP hPc hPne hab hPU
    hdis (c := fun i t => σ i (t, 0))
    (fun i => (ContMDiff.comp (fun p => (g.solid_localDiffeomorph i p).contMDiffAt)
      (contMDiff_id.prodMk_space contMDiff_const)))
    (fun i t => g.solid_periodic i t 0) (Z := {ψ SphereThree.northPole}) (finite_singleton _)
  obtain ⟨H, hH, hHf⟩ := hh.exists_push hU hf hinj
  obtain ⟨D, rfl⟩ := hH.exists_diffeomorph
  have hDo : IsOrientationPreserving M.orientation M.orientation D :=
    hH.isCompactlyIsotopicToId.isOrientationPreserving
  have g' := g.postcomp_diffeomorph D.symm hDo.symm_diffeomorph
  set F₀ := (D.symm ∘ ψ) ∘ toSphereThree
  have hKo : IsOpen K.imageᶜ := K.isCompact_image.isClosed.isOpen_compl
  have hl : ∀ x ∈ K.imageᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F₀ x :=
    fun x hx => g'.isLocalDiffeomorphAt_exterior hx
  have hsph : ∀ x ∈ K.imageᶜ, toSphereThree x ∉ K.sphereImage :=
    fun x hx ⟨y, hy, hyx⟩ => hx (toSphereThree_injective hyx ▸ hy)
  have hFi : InjOn F₀ K.imageᶜ := fun x hx y hy hxy =>
    toSphereThree_injective (g'.exterior_injective (hsph x hx) (hsph y hy) hxy)
  obtain ⟨hWo, hη⟩ := isOpen_image_and_contMDiffAt_invFunOn hKo hl hFi
  set V := U ∩ f ⁻¹' (F₀ '' K.imageᶜ)
  have hfc : ContinuousOn f U :=
    fun x hx => (hf x hx).contMDiffAt.continuousAt.continuousWithinAt
  refine ⟨_, _, V, invFunOn F₀ K.imageᶜ ∘ f, g', hfc.isOpen_inter_preimage hU hWo,
    inter_subset_left, fun i x hx => ?_, fun x hx y hy hxy => hinj hx.1 hy.1 ?_, fun x hx => ?_⟩
  · refine ⟨hPU i hx, ?_⟩
    have hm := hav i x hx
    rw [← hHf x (hPU i hx)] at hm
    simp only [mem_union, mem_iUnion, mem_singleton_iff, not_or] at hm
    rcases g.cover (D (f x)) with ⟨q, hq, hqe⟩ | ⟨i', t, ht⟩
    · have hne : q ≠ SphereThree.northPole := fun e => hm.2 (by rw [← hqe, e])
      refine ⟨ofSphereThree q, fun hk => hq ⟨_, hk, toSphereThree_ofSphereThree hne⟩, ?_⟩
      show D.symm (ψ (toSphereThree (ofSphereThree q))) = f x
      rw [toSphereThree_ofSphereThree hne, hqe, D.symm_apply_apply]
    · exact absurd ⟨i', t, ht⟩ hm.1
  · rw [← invFunOn_eq hx.2, ← invFunOn_eq hy.2]
    exact congrArg F₀ hxy
  · obtain ⟨hm, he⟩ := invFunOn_pos hx.2
    have hηs : ∀ y ∈ V, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn F₀ K.imageᶜ ∘ f) y := fun y hy =>
      (hη _ hy.2).comp y (hf y hy.1).contMDiffAt
    have hor : ∀ y ∈ V, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (invFunOn F₀ K.imageᶜ ∘ f) y := fun y hy => by
      obtain ⟨hm, he⟩ := invFunOn_pos hy.2
      refine (g'.preservesOrientationAt hm).of_comp_left (g := F₀)
        (f := invFunOn F₀ K.imageᶜ ∘ f) ((hfo y hy.1).congr ?_)
        ((hl _ hm).mdifferentiableAt (by simp)) ((hηs y hy).mdifferentiableAt (by simp))
      filter_upwards [(hfc.isOpen_inter_preimage hU hWo).mem_nhds hy] with z hz
      exact invFunOn_eq hz.2
    refine ⟨isLocalDiffeomorphAt_of_injOn (hfc.isOpen_inter_preimage hU hWo)
      (fun y hy => (hηs y hy).contMDiffWithinAt) (fun y hy z hz hyz => hinj hy.1 hz.1 ?_)
      (fun y hy => (hor y hy).bijective) hx, hor x hx, hm, he⟩
    rw [← invFunOn_eq hy.2, ← invFunOn_eq hz.2]
    exact congrArg F₀ hyz

end Canon

end
