/-
The geometry of a seam from an embedding that is a product near it.
-/
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSetting
import Canon.StatementNotions.AngularForm

/-!
# The geometry of a seam from an embedding

Let a glued manifold be embedded into a Euclidean space so that near the seam each point lies on a
line of fixed direction through the image of the seam.  The component in that direction is the
height, the rest the horizontal part, and the reflection and the projection onto the seam are
smooth near it.

## Main results

* `StatementNotions.exists_isSeamGeometry_of_product`: the geometry, with some reflection.
* `StatementNotions.exists_isSeamGeometry_of_embedding`: the geometry, with a given reflection.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {e : P.M → EuclideanSpace ℝ (Fin N)}

/-- **The geometry of the seam**, in any neighbourhood of it. -/
theorem exists_isSeamGeometry_of_product [Nonempty G.S]
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (hinj : Injective e)
    (hde : ∀ x, Injective (differentialAt e x)) {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (hν0 : ∀ s, ⟪ν, e (G.seam s)⟫ = 0)
    (hnear : ∀ᶠ x in 𝓝ˢ (range G.seam), e x - ⟪ν, e x⟫ • ν ∈ range (e ∘ G.seam))
    (hside : ∀ᶠ x in 𝓝ˢ (range (P₁.incl ∘ G.seam₁)), 0 ≤ ⟪ν, e (G.fold (Sum.inl x))⟫)
    {U : Set P.M} (hU : U ∈ 𝓝ˢ (range G.seam)) :
    ∃ (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (es : P.M → EuclideanSpace ℝ (Fin N))
      (t : P.M → ℝ) (r : P.M → P.M) (W : Set P.M) (p : P.M → G.S),
      A.e = e ∧ W ⊆ U ∧ IsSeamGeometry G A es t ν r W p := by
  set I := 𝓡∂ (n + 1)
  obtain ⟨-, ⟨hseam, hemb, hdseam, hint⟩, -, -, -, ⟨hfold, -, -, hdfold⟩, ⟨hfolds, -⟩, -⟩ :=
    G.isCutAlong
  obtain ⟨g, ε, hg, hgs, hgi, hgr⟩ := exists_radialBump N
  set t : P.M → ℝ := fun x => ⟪ν, e x⟫ with ht
  set es : P.M → EuclideanSpace ℝ (Fin N) := fun x => e x - t x • ν with hes
  have hts : ContMDiff I 𝓘(ℝ) ∞ t := (innerSL ℝ ν).contMDiff.comp he
  have hess : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ es :=
    he.sub (hts.smul contMDiff_const)
  -- the retraction onto the seam
  set j : G.S → EuclideanSpace ℝ (Fin N) := e ∘ G.seam with hj
  obtain ⟨O, ret, hO, hret, hjO, hretj⟩ := Manifold.exists_smooth_retraction_of_embedding
    (he.comp hseam) (hinj.comp hemb.injective) fun s => by
      rw [mfderiv_comp s (he.mdifferentiableAt (by simp)) (hseam.mdifferentiableAt (by simp))]
      exact (hde (G.seam s)).comp (hdseam s)
  obtain ⟨V, hV, hsV, hVn⟩ := eventually_nhdsSet_iff_exists.1 (hnear.and hU)
  set V₀ := es ⁻¹' O ∩ (V ∩ (I.boundary P.M)ᶜ) with hV₀
  set p : P.M → G.S := ret ∘ es with hp
  have hes0 : ∀ s, es (G.seam s) = e (G.seam s) := fun s => by simp [hes, ht, hν0]
  have hpe : ∀ x ∈ V₀, es x = e (G.seam (p x)) := fun x hx => by
    obtain ⟨s, hs⟩ := (hVn x hx.2.1).1
    have hs' : es x = j s := hs.symm
    rw [hp, comp_apply, hs', hretj]
    rfl
  have hV₀o : IsOpen V₀ := (hO.preimage hess.continuous).inter
    (hV.inter (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl)
  have hVi : ∀ x ∈ V₀, I.IsInteriorPoint x := fun x hx =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx.2.2
  have hsV₀ : range G.seam ⊆ V₀ := by
    rintro _ ⟨s, rfl⟩
    refine ⟨?_, hsV ⟨s, rfl⟩, fun hb =>
      (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint ⟨s, rfl⟩) hb⟩
    rw [mem_preimage, hes0]
    exact hjO s
  have hps : ∀ x ∈ V₀, ContMDiffAt I (𝓡 n) ∞ p x := fun x hx =>
    (hret.contMDiffAt (hO.mem_nhds hx.1)).comp x (hess x)
  have hpseam : ∀ s, p (G.seam s) = s := fun s => by
    rw [hp, comp_apply, hes0]
    exact hretj s
  set Ψ : P.M → G.S × ℝ := fun x => (p x, t x) with hΨ
  have hΨs : ∀ x ∈ V₀, ContMDiffAt I ((𝓡 n).prod 𝓘(ℝ)) ∞ Ψ x := fun x hx =>
    (hps x hx).prodMk (hts x)
  -- the differentials of the height and of the horizontal part
  have hed : ∀ x, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x :=
    fun x => he.mdifferentiableAt (by simp)
  have hdt : ∀ x u, mvfderiv I t x u = ⟪ν, mvfderiv I e x u⟫ := fun x u =>
    DFunLike.congr_fun (Manifold.mvfderiv_clm_comp (innerSL ℝ ν) (hed x)) u
  have hdes : ∀ x u, mvfderiv I e x u = mvfderiv I es x u + mvfderiv I t x u • ν := fun x u => by
    have h := DFunLike.congr_fun (Manifold.mvfderiv_clm_comp
      (ContinuousLinearMap.id ℝ _ - (innerSL ℝ ν).smulRight ν) (hed x)) u
    rw [show mvfderiv I es x u = mvfderiv I e x u - ⟪ν, mvfderiv I e x u⟫ • ν from h, hdt,
      sub_add_cancel]
  have hdp : ∀ x ∈ V₀, ∀ u, mfderiv I (𝓡 n) p x u = 0 → mvfderiv I es x u = 0 := fun x hx u hu => by
    have hev : es =ᶠ[𝓝 x] j ∘ p := eventually_of_mem (hV₀o.mem_nhds hx) hpe
    have h := Manifold.mvfderiv_comp_mfderiv
      (((he.comp hseam).mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 n) _ j (p x)))
      ((hps x hx).mdifferentiableAt (by simp))
    rw [show mvfderiv I es x = mvfderiv I (j ∘ p) x by simp only [mvfderiv, hev.mfderiv_eq]; rfl, h]
    exact (congrArg (mvfderiv (𝓡 n) j (p x)) hu).trans (map_zero _)
  have hΨd : ∀ x ∈ V₀, ∀ u, mfderiv I ((𝓡 n).prod 𝓘(ℝ)) Ψ x u =
      ((mfderiv I (𝓡 n) p x u, mvfderiv I t x u) : EuclideanSpace ℝ (Fin n) × ℝ) := fun x hx u =>
    DFunLike.congr_fun (mfderiv_prodMk ((hps x hx).mdifferentiableAt (by simp))
      (hts.mdifferentiableAt (by simp))) u
  have hbij : ∀ x ∈ V₀, Bijective (mfderiv I ((𝓡 n).prod 𝓘(ℝ)) Ψ x) := fun x hx => by
    set B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
      mfderiv I ((𝓡 n).prod 𝓘(ℝ)) Ψ x
    suffices hi : Injective B from ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.toLinearMap) (by simp)).1 hi⟩
    refine (injective_iff_map_eq_zero B).2 fun u hu => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 ((hΨd x hx u).symm.trans hu)
    have h3 := hdes x u
    rw [hdp x hx u h1, h2, zero_smul, add_zero] at h3
    exact hde x (h3.trans (map_zero (differentialAt e x)).symm)
  have hloc : ∀ x ∈ V₀, IsLocalDiffeomorphAt I ((𝓡 n).prod 𝓘(ℝ)) ∞ Ψ x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hVi x hx)
      (eventually_of_mem (hV₀o.mem_nhds hx) hΨs) (hbij x hx)
  obtain ⟨r', W, hWo, hsW, hWV, hrs, hr, hΨi, -⟩ := exists_reflection hV₀o hΨs
    (isCompact_range hseam.continuous) hsV₀ (by rintro _ ⟨s, rfl⟩; exact hν0 s) (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      have h1 : p (G.seam a) = p (G.seam b) := congrArg Prod.fst hab
      rw [hpseam, hpseam] at h1
      rw [h1]) fun x hx => hloc x (hsV₀ hx)
  have hesr : ∀ x ∈ W, es (r' x) = es x ∧ t (r' x) = -t x := fun x hx => by
    obtain ⟨h1, -, h2⟩ := hr x hx
    refine ⟨?_, congrArg Prod.snd h2⟩
    rw [hpe _ (hWV h1), hpe x (hWV hx), show p (r' x) = p x from congrArg Prod.fst h2]
  have hup : ∀ x ∈ W, ∃ u, mvfderiv I e x u = ν ∧ mvfderiv I t x u = 1 := fun x hx => by
    obtain ⟨u, hu⟩ := (hbij x (hWV hx)).2 ((0, 1) : EuclideanSpace ℝ (Fin n) × ℝ)
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hΨd x (hWV hx) u).symm.trans hu)
    exact ⟨u, by rw [hdes, hdp x (hWV hx) u h1, h2, zero_add, one_smul], h2⟩
  have ht0 : ∀ x ∈ range G.seam, t x = 0 := by
    rintro _ ⟨s, rfl⟩
    exact hν0 s
  have hfst : ∀ s, 0 < mvfderiv I (t ∘ G.fold) (Sum.inl (P₁.incl (G.seam₁ s)))
      (EuclideanSpace.single 0 1) := fun s => by
    set z : P₁.M ⊕ P₂.M := Sum.inl (P₁.incl (G.seam₁ s))
    obtain ⟨hzb, hz0⟩ := eventually_mem_range_of_copy G.isCutAlong (z := z) (Or.inl ⟨s, rfl⟩)
    have hf : ContMDiff I 𝓘(ℝ) ∞ (t ∘ G.fold) := hts.comp hfold
    have hb0 : ∀ᶠ y in 𝓝 z, I.IsBoundaryPoint y → (t ∘ G.fold) y = 0 :=
      hz0.mono fun y hy hyb => ht0 _ (hy hyb)
    have hpos : ∀ᶠ y in 𝓝 z, 0 ≤ (t ∘ G.fold) y := by
      rw [← Topology.IsOpenEmbedding.inl.map_nhds_eq, eventually_map]
      exact hside.filter_mono (nhds_le_nhdsSet (mem_range_self (f := P₁.incl ∘ G.seam₁) s))
    by_contra hc
    have hD : mvfderiv I (t ∘ G.fold) z (EuclideanSpace.single 0 1) = 0 := by
      refine (not_lt.1 hc).eq_or_lt.resolve_right fun hneg => ?_
      have h1 : mvfderiv I (fun y => -(t ∘ G.fold) y) z (EuclideanSpace.single 0 1) =
          -mvfderiv I (t ∘ G.fold) z (EuclideanSpace.single 0 1) :=
        DFunLike.congr_fun (Manifold.mvfderiv_clm_comp (-ContinuousLinearMap.id ℝ ℝ)
          (hf.mdifferentiableAt (by simp))) _
      have h2 := eventually_nonneg_of_mfderiv_pos hf.neg hzb (hb0.mono fun y hy hyb => by
        rw [hy hyb, neg_zero]) (h1 ▸ neg_pos.2 hneg)
      have h3 : t ∘ G.fold =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hpos, h2] with y h4 h5
        exact le_antisymm (neg_nonneg.1 h5.1) h4
      rw [mvfderiv, h3.mfderiv_eq, mfderiv_const] at hneg
      exact lt_irrefl _ hneg
    obtain ⟨u, -, hu⟩ := hup (G.seam s) (hsW ⟨s, rfl⟩)
    have hzs : G.fold z = G.seam s := congrFun hfolds s
    obtain ⟨v, hv⟩ := (hdfold z).2 (show TangentSpace I (G.fold z) from u)
    have h1 := mvfderiv_eq_smul_of_eq_zero_on_boundary hzb (hf.mdifferentiableAt (by simp)) hb0 v
    rw [hD, smul_zero, Manifold.mvfderiv_comp_mfderiv (hts.mdifferentiableAt (by simp))
      (hfold.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, hv, hzs] at h1
    exact zero_ne_one (h1.symm.trans hu)
  refine ⟨⟨e, fun _ => 0, he, contMDiff_const, hde, P.orientation, g, hg, ε, hgs, hgi⟩, es, t, r',
    W, p, rfl, fun x hx => (hVn x (hWV hx).2.1).2, rfl, fun _ => rfl, hgr,
    ⟨hWo, fun x hx => hVi x (hWV hx), hess, hts, hν, fun x _ => ?_, fun x hx => ?_⟩, hsW,
    fun x _ => (sub_add_cancel _ _).symm, hrs, fun x hx => ?_,
    fun x hx => ⟨⟨fun h0 => ?_, ht0 x⟩, fun h0 => hinj ?_⟩,
    fun x hx => (hps x (hWV hx)).contMDiffWithinAt, hpseam,
    fun x hx => (hpe x (hWV hx)).trans (hes0 _).symm, fun s => ?_, fun s => ?_⟩
  · simp [hes, ht, inner_sub_right, inner_smul_right, hν]
  · obtain ⟨u, hu, -⟩ := hup x hx
    exact ⟨u, hu⟩
  · obtain ⟨h1, h2, -⟩ := hr x hx
    exact ⟨h1, h2, hesr x hx⟩
  · refine ⟨p x, hinj ?_⟩
    rw [← hpe x (hWV hx)]
    simp [hes, h0]
  · obtain ⟨h1, h2⟩ := hesr x hx
    have h3 : e (r' x) = es (r' x) + t (r' x) • ν := (sub_add_cancel _ _).symm
    rw [h3, h1, h2, h0, neg_zero, zero_smul, add_zero]
    show e x - t x • ν = e x
    rw [h0, zero_smul, sub_zero]
  · rw [show mvfderiv I (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s)) =
      mvfderiv I (t ∘ G.fold) (Sum.inl (P₁.incl (G.seam₁ s))) from
        Manifold.mfderiv_comp_inl (t ∘ G.fold) _]
    exact hfst s
  · rw [show mvfderiv I (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s)) =
      mvfderiv I (t ∘ G.fold) (Sum.inr (P₂.incl (G.seam₂ s))) from
        Manifold.mfderiv_comp_inr (t ∘ G.fold) _]
    exact mfderiv_copy_neg G.isCutAlong hts ht0 (hfst s)

/-- **The geometry of the seam**, with a given reflection. -/
theorem exists_isSeamGeometry_of_embedding [Nonempty G.S] {r : P.M → P.M}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (hinj : Injective e)
    (hde : ∀ x, Injective (differentialAt e x)) {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (hν0 : ∀ s, ⟪ν, e (G.seam s)⟫ = 0)
    (hnear : ∀ᶠ x in 𝓝ˢ (range G.seam), e x - ⟪ν, e x⟫ • ν ∈ range (e ∘ G.seam) ∧
      e (r x) = e x - (2 * ⟪ν, e x⟫) • ν)
    (hside : ∀ᶠ x in 𝓝ˢ (range (P₁.incl ∘ G.seam₁)), 0 ≤ ⟪ν, e (G.fold (Sum.inl x))⟫) :
    ∃ (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (es : P.M → EuclideanSpace ℝ (Fin N))
      (t : P.M → ℝ) (W : Set P.M) (p : P.M → G.S), A.e = e ∧ IsSeamGeometry G A es t ν r W p := by
  obtain ⟨A, es, t, r', W, p, rfl, hW, hS⟩ := exists_isSeamGeometry_of_product he hinj hde hν hν0
    (hnear.mono fun x hx => hx.1) hside (hnear.mono fun x hx => hx.2)
  have hr : ∀ x ∈ W, r x = r' x := fun x hx => hinj (by
    obtain ⟨h1, -, h2, h3⟩ := hS.reflection x hx
    have h4 : A.e (r x) = A.e x - (2 * ⟪ν, A.e x⟫) • ν := hW hx
    rw [h4, hS.immersion_eq _ h1, hS.immersion_eq x hx, h2, h3, inner_add_right,
      hS.frame.inner_horizontal x hx, inner_smul_right, real_inner_self_eq_norm_sq, hν]
    module)
  exact ⟨A, es, t, W, p, rfl, { hS with
    contMDiffOn_reflection := hS.contMDiffOn_reflection.congr hr
    reflection := fun x hx => by
      have h := hS.reflection x hx
      rwa [hr x hx, hr _ h.1]
    height_eq_zero := fun x hx => by
      rw [hr x hx]
      exact hS.height_eq_zero x hx }⟩

end StatementNotions
