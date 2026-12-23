/-
Contractions of the coupons of a diagram about their centres by motions of the open cube.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.PushMap
import Canon.Lemmas.RibbonGraph.Surface.CubeMap
import Canon.Lemmas.RibbonGraph.Surface.Generic.Contraction
import Canon.Lemmas.RibbonGraph.Surface.RadialTurn
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Contracting the coupons of a diagram about their centres

Disjoint embedded squares in an open set of space have tubes in it. A squeeze of a box around
`[0, 1]² × {0}`, read in the tubes, contracts the coupons of a diagram about their centres,
linearly in the parameters of the squares, by a motion of the open cube with compact support.

## Main statements

* `RibbonGraphB.exists_squareTubes`: the tubes.
* `RibbonGraphB.exists_squaresContraction`: the contraction, for embedded squares in an open set.
* `RibbonGraphB.Diagram.exists_centreContraction`: the contraction, for the coupons of a diagram.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

/-- The vector normal to two vectors of space. -/
def normalVec (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The images of the two coordinate vectors under an injective linear map of the plane into
space and their normal vector form a right-handed basis. -/
theorem det3_normalVec_pos {L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hL : Function.Injective L) :
    0 < det3 (L (1, 0)) (L (0, 1)) (normalVec (L (1, 0)) (L (0, 1))) := by
  set a := L (1, 0) with ha
  set b := L (0, 1) with hb
  set n := normalVec a b with hn
  have e : det3 a b n = n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 := by
    simp only [hn, det3, normalVec]
    ring
  refine lt_of_le_of_ne (by rw [e]; positivity) fun h => ?_
  rw [e] at h
  have h1 : n.1 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2.1, sq_nonneg n.2.2]
  have h2 : n.2.1 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2.1, sq_nonneg n.2.2]
  have h3 : n.2.2 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2.1, sq_nonneg n.2.2]
  simp only [hn, normalVec] at h1 h2 h3
  have hrel : ∀ u v : ℝ, u • a + v • b = 0 → u = 0 ∧ v = 0 := fun u v huv => by
    have h0 : L (u • (1, 0) + v • (0, 1)) = L 0 := by
      rw [map_add, map_smul, map_smul, map_zero]
      exact huv
    simpa using hL h0
  obtain ⟨-, a1⟩ := hrel b.1 (-a.1) (by ext <;> simp <;> linarith)
  obtain ⟨-, a2⟩ := hrel b.2.1 (-a.2.1) (by ext <;> simp <;> linarith)
  obtain ⟨-, a3⟩ := hrel b.2.2 (-a.2.2) (by ext <;> simp <;> linarith)
  have ha0 : a = 0 := Prod.ext (neg_eq_zero.1 a1) (Prod.ext (neg_eq_zero.1 a2) (neg_eq_zero.1 a3))
  simpa using hrel 1 0 (by rw [ha0]; simp)

/-- **Tubes around squares.** Finitely many disjoint embedded squares in an open set of space
extend to parametrisations of neighbourhoods of them in it, disjoint and keeping the
orientation. -/
theorem exists_squareTubes {ι : Type*} [Finite ι] {κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (κ c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c q = κ c' q' → c = c' ∧ q = q')
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hκN : ∀ c, ∀ q ∈ unitSquare, κ c q ∈ N) :
    ∃ (T : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (W : Set (ℝ × ℝ × ℝ)), IsOpen W ∧
      (∀ q ∈ unitSquare, (q.1, q.2, (0 : ℝ)) ∈ W) ∧ (∀ c, ContDiff ℝ ∞ (T c)) ∧
      (∀ c q, T c (q.1, q.2, 0) = κ c q) ∧
      (∀ c, ∀ v ∈ W, 0 < det3 (fderiv ℝ (T c) v (1, 0, 0)) (fderiv ℝ (T c) v (0, 1, 0))
        (fderiv ℝ (T c) v (0, 0, 1))) ∧
      (∀ c, ∀ v ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (T c) v) ∧
      (∀ c c', ∀ v ∈ W, ∀ v' ∈ W, T c v = T c' v' → c = c' ∧ v = v') ∧
      ∀ c, MapsTo (T c) W N := by
  set π : ℝ × ℝ × ℝ → ℝ × ℝ := fun v => (v.1, v.2.1) with hπ
  set ν : ι → ℝ × ℝ → ℝ × ℝ × ℝ := fun c q =>
    normalVec (fderiv ℝ (κ c) q (1, 0)) (fderiv ℝ (κ c) q (0, 1)) with hν
  set T : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun c v => κ c (π v) + v.2.2 • ν c (π v) with hT
  have hπs : ContDiff ℝ ∞ π := by fun_prop
  have hνs : ∀ c, ContDiff ℝ ∞ (ν c) := fun c => by
    have h := ((hκ c).fderiv_right (m := ∞) le_rfl)
    have h1 := h.clm_apply (contDiff_const (c := ((1, 0) : ℝ × ℝ)))
    have h2 := h.clm_apply (contDiff_const (c := ((0, 1) : ℝ × ℝ)))
    simp only [hν, normalVec]
    exact ((h1.snd.fst.mul h2.snd.snd).sub (h1.snd.snd.mul h2.snd.fst)).prodMk
      (((h1.snd.snd.mul h2.fst).sub (h1.fst.mul h2.snd.snd)).prodMk
        ((h1.fst.mul h2.snd.fst).sub (h1.snd.fst.mul h2.fst)))
  have hTs : ∀ c, ContDiff ℝ ∞ (T c) := fun c =>
    ((hκ c).comp hπs).add ((contDiff_snd.comp contDiff_snd).smul ((hνs c).comp hπs))
  have hT0 : ∀ c q, T c (q.1, q.2, 0) = κ c q := fun c q => by simp [hT, hπ]
  have hdet0 : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ (T c) (q.1, q.2, 0) (1, 0, 0))
      (fderiv ℝ (T c) (q.1, q.2, 0) (0, 1, 0)) (fderiv ℝ (T c) (q.1, q.2, 0) (0, 0, 1)) := by
    intro c q hq
    set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hL
    set Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hZ
    have hd : HasFDerivAt (T c) ((fderiv ℝ (κ c) q).comp L + Z.smulRight (ν c q))
        (q.1, q.2, 0) := by
      have h1 : HasFDerivAt (fun v => κ c (π v)) ((fderiv ℝ (κ c) q).comp L) (q.1, q.2, 0) :=
        HasFDerivAt.comp (g := κ c) (q.1, q.2, 0)
          ((hκ c).differentiable (by simp) q).hasFDerivAt L.hasFDerivAt
      have h2 : HasFDerivAt (fun v => ν c (π v)) ((fderiv ℝ (ν c) q).comp L) (q.1, q.2, 0) :=
        HasFDerivAt.comp (g := ν c) (q.1, q.2, 0)
          ((hνs c).differentiable (by simp) q).hasFDerivAt L.hasFDerivAt
      have h3 := h1.add ((Z.hasFDerivAt (x := ((q.1, q.2, 0) : ℝ × ℝ × ℝ))).smul h2)
      simp only [hZ, hπ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        zero_smul, zero_add, Prod.mk.eta] at h3
      exact h3
    rw [hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, hL, hZ, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_smul, add_zero, one_smul,
      Prod.mk_zero_zero, map_zero, zero_add]
    exact det3_normalVec_pos (himm c q hq)
  set K₀ : Set (ℝ × ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) '' unitSquare with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  set W₁ : Set (ℝ × ℝ × ℝ) := ⋂ c, ({v | 0 < det3 (fderiv ℝ (T c) v (1, 0, 0))
    (fderiv ℝ (T c) v (0, 1, 0)) (fderiv ℝ (T c) v (0, 0, 1))} ∩ T c ⁻¹' N) with hW₁
  have hW₁o : IsOpen W₁ := isOpen_iInter_of_finite fun c => by
    refine (isOpen_lt continuous_const ?_).inter (hN.preimage (hTs c).continuous)
    have h := (hTs c).continuous_fderiv (by simp)
    have := h.clm_apply (continuous_const (y := ((1, 0, 0) : ℝ × ℝ × ℝ)))
    have := h.clm_apply (continuous_const (y := ((0, 1, 0) : ℝ × ℝ × ℝ)))
    have := h.clm_apply (continuous_const (y := ((0, 0, 1) : ℝ × ℝ × ℝ)))
    unfold det3
    fun_prop
  have hKW₁ : K₀ ⊆ W₁ := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_iInter.2 fun c => ⟨hdet0 c q hq, by
      show T c (q.1, q.2, 0) ∈ N
      rw [hT0]
      exact hκN c q hq⟩
  have hloc : ∀ c, ∀ v ∈ W₁,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (T c) v := by
    intro c v hv
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (hTs c).contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    have hi := injective_of_det3_pos _ (mem_iInter.1 hv c).1
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (T c) v).toLinearMap) rfl).1 hi⟩
  let tι : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨U, hU, hKU, hUinj⟩ := InjOn.exists_isOpen_superset
    (f := fun z : ι × ℝ × ℝ × ℝ => T z.1 z.2) (s := univ ×ˢ K₀)
    (by
      rintro ⟨c, _⟩ ⟨-, q, hq, rfl⟩ ⟨c', _⟩ ⟨-, q', hq', rfl⟩ h
      simp only [hT0] at h
      obtain ⟨rfl, rfl⟩ := hinj c c' q hq q' hq' h
      rfl)
    (isCompact_univ.prod hK₀c)
    (fun z _ => by
      rw [continuousAt_prod_of_discrete_left]
      exact (hTs z.1).continuous.continuousAt)
    (fun z hz => by
      obtain ⟨s, hs, hsi⟩ := (hloc z.1 z.2 (hKW₁ hz.2)).exists_injOn
      refine ⟨{z.1} ×ˢ s, prod_mem_nhds (IsOpen.mem_nhds (isOpen_discrete _) rfl) hs, ?_⟩
      rintro ⟨c, w⟩ ⟨hc, hw⟩ ⟨c', w'⟩ ⟨hc', hw'⟩ hh
      obtain rfl : c = z.1 := hc
      obtain rfl : c' = z.1 := hc'
      exact congrArg _ (hsi hw hw' hh))
  refine ⟨T, W₁ ∩ ⋂ c, (fun v => (c, v)) ⁻¹' U,
    hW₁o.inter (isOpen_iInter_of_finite fun c => hU.preimage (by fun_prop)), fun q hq => ?_, hTs,
    hT0, fun c v hv => (mem_iInter.1 hv.1 c).1, fun c v hv => hloc c v hv.1,
    fun c c' v hv v' hv' h => ?_, fun c v hv => (mem_iInter.1 hv.1 c).2⟩
  · have hm : (q.1, q.2, (0 : ℝ)) ∈ K₀ := ⟨q, hq, rfl⟩
    exact ⟨hKW₁ hm, mem_iInter.2 fun c => hKU (show (c, _) ∈ univ ×ˢ K₀ from ⟨trivial, hm⟩)⟩
  · exact Prod.mk.inj (hUinj (mem_iInter.1 hv.2 c) (mem_iInter.1 hv'.2 c') h)

/-- A combination of maps that keep the orientation keeps it. -/
theorem det3_fderiv_combineMaps_pos {ι : Type*} [Fintype ι]
    {g : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : ι → Set (ℝ × ℝ × ℝ)} (hS : ∀ w, IsClosed (S w))
    (hdisj : Pairwise fun v w => Disjoint (S v) (S w)) (hfix : ∀ w, ∀ x ∉ S w, g w x = x)
    (hdet : ∀ w x, 0 < det3 (fderiv ℝ (g w) x (1, 0, 0)) (fderiv ℝ (g w) x (0, 1, 0))
      (fderiv ℝ (g w) x (0, 0, 1))) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (combineMaps g) x (1, 0, 0)) (fderiv ℝ (combineMaps g) x (0, 1, 0))
      (fderiv ℝ (combineMaps g) x (0, 0, 1)) := by
  rcases eventually_combineMaps_eq hS hdisj hfix x with ⟨w, h⟩ | h
  · rw [EventuallyEq.fderiv_eq h]
    exact hdet w x
  · rw [EventuallyEq.fderiv_eq h]
    simp [det3]

/-- The implant along an orientation keeping parametrisation of a map that keeps the orientation
keeps it. -/
theorem det3_fderiv_implantOn_pos {T h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {W C : Set (ℝ × ℝ × ℝ)}
    (hW : IsOpen W) (hinj : InjOn T W) (hT : ContDiff ℝ ∞ T) (hh : ContDiff ℝ ∞ h)
    (hC : IsCompact C) (hCW : C ⊆ W) (hid : ∀ z ∉ C, h z = z) (hmaps : MapsTo h W W)
    (hTd : ∀ v ∈ W, 0 < det3 (fderiv ℝ T v (1, 0, 0)) (fderiv ℝ T v (0, 1, 0))
      (fderiv ℝ T v (0, 0, 1)))
    (hhd : ∀ v, 0 < det3 (fderiv ℝ h v (1, 0, 0)) (fderiv ℝ h v (0, 1, 0))
      (fderiv ℝ h v (0, 0, 1)))
    (hg : ContDiff ℝ ∞ (Manifold.implantOn T W h)) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (Manifold.implantOn T W h) x (1, 0, 0))
      (fderiv ℝ (Manifold.implantOn T W h) x (0, 1, 0))
      (fderiv ℝ (Manifold.implantOn T W h) x (0, 0, 1)) := by
  by_cases hx : x ∈ T '' W
  · obtain ⟨v, hv, rfl⟩ := hx
    have he : (fun u => Manifold.implantOn T W h (T u)) =ᶠ[𝓝 v] fun u => T (h u) := by
      filter_upwards [hW.mem_nhds hv] with u hu using Manifold.implantOn_apply hinj h hu
    have hTdiff := hT.differentiable (n := ∞) (by simp)
    have h1 := Pushdown.det3_fderiv_comp_pos hTdiff (hh.differentiable (by simp)) v (hhd v)
      (hTd _ (hmaps hv))
    rw [← he.fderiv_eq, show (fun u => Manifold.implantOn T W h (T u)) =
      Manifold.implantOn T W h ∘ T from rfl,
      fderiv_comp v (hg.differentiable (by simp) _) (hTdiff v)] at h1
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [det3_map] at h1
    exact pos_of_mul_pos_left h1 (hTd v hv).le
  · have hc : IsClosed (T '' C) := (hC.image hT.continuous).isClosed
    have he : Manifold.implantOn T W h =ᶠ[𝓝 x] id := by
      filter_upwards [hc.isOpen_compl.mem_nhds fun hxC => hx (image_mono hCW hxC)] with y hy
      exact Manifold.implantOn_of_notMem_image hinj hid hy
    rw [he.fderiv_eq]
    simp [det3]

/-- **Motions in tubes.** A smooth family of orientation keeping injective maps of the coordinates,
each the identity outside a compact subset `Z` of the domain of disjoint tubes, gives such a family
of maps of space, supported in the images of `Z`. -/
theorem exists_implantMotion {ι : Type*} [Fintype ι] {T : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {W Z : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hTs : ∀ c, ContDiff ℝ ∞ (T c))
    (hTd : ∀ c, ∀ v ∈ W, 0 < det3 (fderiv ℝ (T c) v (1, 0, 0)) (fderiv ℝ (T c) v (0, 1, 0))
      (fderiv ℝ (T c) v (0, 0, 1)))
    (hTl : ∀ c, ∀ v ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (T c) v)
    (hTinj : ∀ c c', ∀ v ∈ W, ∀ v' ∈ W, T c v = T c' v' → c = c' ∧ v = v')
    (hZ : IsCompact Z) (hZW : Z ⊆ W) {k : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hk : ContDiff ℝ ∞ k)
    (hid : ∀ t, ∀ z ∉ Z, k (t, z) = z) (hmaps : ∀ t, ∀ z ∈ W, k (t, z) ∈ W)
    (hinj : ∀ t, Function.Injective fun z => k (t, z))
    (hdet : ∀ t v, 0 < det3 (fderiv ℝ (fun z => k (t, z)) v (1, 0, 0))
      (fderiv ℝ (fun z => k (t, z)) v (0, 1, 0)) (fderiv ℝ (fun z => k (t, z)) v (0, 0, 1))) :
    ∃ P : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => P z.1 z.2) ∧
      (∀ t, ∀ x ∉ ⋃ c, T c '' Z, P t x = x) ∧
      (∀ t, (∀ z, k (t, z) = z) → ∀ x, P t x = x) ∧ (∀ t, Function.Injective (P t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (P t) x (1, 0, 0)) (fderiv ℝ (P t) x (0, 1, 0))
        (fderiv ℝ (P t) x (0, 0, 1))) ∧
      ∀ t c, ∀ z ∈ Z, P t (T c z) = T c (k (t, z)) := by
  have hWinj : ∀ c, InjOn (T c) W := fun c v hv v' hv' h => (hTinj c c v hv v' hv' h).2
  set g : ℝ → ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t c =>
    Manifold.implantOn (T c) W fun z => k (t, z) with hg
  set S : ι → Set (ℝ × ℝ × ℝ) := fun c => T c '' Z with hS
  have hSc : ∀ c, IsCompact (S c) := fun c => hZ.image (hTs c).continuous
  have hdisj : Pairwise fun c c' => Disjoint (S c) (S c') := fun c c' hne => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', h⟩
    exact hne (hTinj c' c v' (hZW hv') v (hZW hv) h).1.symm
  have hfix : ∀ t c, ∀ x ∉ S c, g t c x = x := fun t c x hx =>
    Manifold.implantOn_of_notMem_image (hWinj c) (hid t) hx
  have hgs : ∀ c, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => g z.1 c z.2 := fun c =>
    contMDiff_iff_contDiff.1 ((Manifold.contMDiff_implantOn hW (hTl c) (hWinj c) hZ hZW hk
      hid hmaps).comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
  have hks : ∀ t, ContDiff ℝ ∞ fun z => k (t, z) := fun t =>
    hk.comp (contDiff_const.prodMk contDiff_id)
  have hgd : ∀ t c y, 0 < det3 (fderiv ℝ (g t c) y (1, 0, 0)) (fderiv ℝ (g t c) y (0, 1, 0))
      (fderiv ℝ (g t c) y (0, 0, 1)) := fun t c y =>
    det3_fderiv_implantOn_pos hW (hWinj c) (hTs c) (hks t) hZ hZW (hid t) (hmaps t) (hTd c)
      (hdet t) ((hgs c).comp (contDiff_const.prodMk contDiff_id)) y
  refine ⟨fun t => combineMaps (g t),
    contDiff_snd.add (ContDiff.sum fun c _ => (hgs c).sub contDiff_snd), fun t x hx => ?_,
    fun t ht x => ?_, fun t => ?_,
    fun t x => det3_fderiv_combineMaps_pos (fun c => (hSc c).isClosed) hdisj (hfix t) (hgd t) x,
    fun t c z hz => ?_⟩
  · exact combineMaps_eq_self (S := S) (hfix t) fun c hc => hx (mem_iUnion.2 ⟨c, hc⟩)
  · show combineMaps (g t) x = x
    simp only [combineMaps, hg, ht, Manifold.implantOn_id (hWinj _), sub_self,
      Finset.sum_const_zero, add_zero]
  · exact combineMaps_injective hdisj (hfix t) fun c =>
      Manifold.injective_implantOn (hWinj c) (hinj t) (hmaps t)
  · show combineMaps (g t) (T c z) = _
    rw [combineMaps_eq hdisj (hfix t) ⟨z, hz, rfl⟩]
    exact Manifold.implantOn_apply (hWinj c) _ (hZW hz)

/-- **Contraction of squares about their centres.** Let finitely many disjoint embedded squares lie
in an open set of space. For a smooth fraction `w t` in `[0, 1)` a smooth family of orientation
keeping injective maps of space, supported in a compact subset of the open set and trivial where
`w t = 0`, carries the point `q` of each square to the point
`(1/2, 1/2) + (1 - w t) (q - (1/2, 1/2))` of the same square. -/
theorem exists_squaresContraction {ι : Type*} [Fintype ι] {κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (κ c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c q = κ c' q' → c = c' ∧ q = q')
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hκN : ∀ c, ∀ q ∈ unitSquare, κ c q ∈ N)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw01 : ∀ t, w t ∈ Ico (0 : ℝ) 1) :
    ∃ (P : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => P z.1 z.2) ∧ IsCompact K ∧ K ⊆ N ∧
      (∀ t, ∀ x ∉ K, P t x = x) ∧ (∀ t, w t = 0 → ∀ x, P t x = x) ∧
      (∀ t, Function.Injective (P t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (P t) x (1, 0, 0)) (fderiv ℝ (P t) x (0, 1, 0))
        (fderiv ℝ (P t) x (0, 0, 1))) ∧
      ∀ t c, ∀ q ∈ unitSquare, P t (κ c q) =
        κ c ((1 / 2, 1 / 2) + (1 - w t) • (q - (1 / 2, 1 / 2))) := by
  obtain ⟨T, W, hWo, hsq, hTs, hT0, hTd, hTl, hTinj, hTN⟩ := exists_squareTubes hκ himm hinj hN hκN
  obtain ⟨η, hη, hbox⟩ := exists_box_subset (A := (univ : Set ℝ) ×ˢ W) (isOpen_univ.prod hWo)
    (fun _ _ q hq => ⟨trivial, hsq q hq⟩)
  have hCW : shrinkBox η η ⊆ W := fun v hv =>
    (hbox (show ((0 : ℝ), v) ∈ Icc (-η) (1 + η) ×ˢ shrinkBox η η from
      ⟨⟨by linarith, by linarith⟩, hv⟩)).2
  have hCc : IsCompact (shrinkBox η η) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  set a : ℝ × ℝ × ℝ := (0, 0, 0) with ha
  set b : ℝ × ℝ × ℝ := (1, 1, 0) with hb
  set m : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 0) with hm
  have ham : a.1 ≤ m.1 ∧ a.2.1 ≤ m.2.1 ∧ a.2.2 ≤ m.2.2 := by norm_num [ha, hm]
  have hmb : m.1 ≤ b.1 ∧ m.2.1 ≤ b.2.1 ∧ m.2.2 ≤ b.2.2 := by norm_num [hb, hm]
  set k : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => boxSqueeze η a b m (w z.1) z.2 with hk
  have hks : ContDiff ℝ ∞ k :=
    (contDiff_boxSqueeze η a b m).comp ((hw.comp contDiff_fst).prodMk contDiff_snd)
  have hwide : wideBox η a b ⊆ shrinkBox η η := fun v ⟨h1, h2, h3⟩ => by
    simp only [ha, hb, zero_sub, zero_add] at h1 h2 h3
    exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, Ioo_subset_Icc_self h3⟩
  have hkid : ∀ t, ∀ z ∉ shrinkBox η η, k (t, z) = z := fun t z hz =>
    boxSqueeze_eq_self hη fun h => hz (hwide h)
  have hkmaps : ∀ t, ∀ z ∈ W, k (t, z) ∈ W := fun t z hz => by
    by_cases h : z ∈ wideBox η a b
    · exact hCW (hwide (boxSqueeze_mem_wideBox hη ham hmb (hw01 t) h))
    · show boxSqueeze η a b m (w t) z ∈ W
      rwa [boxSqueeze_eq_self hη h]
  have hkslice : ∀ t, (fun z => k (t, z)) = boxSqueeze η a b m (w t) := fun _ => rfl
  have hkinj : ∀ t, Function.Injective fun z => k (t, z) := fun t => by
    rw [hkslice t]
    exact boxSqueeze_injective hη ham hmb (hw01 t)
  have hkdet : ∀ t v, 0 < det3 (fderiv ℝ (fun z => k (t, z)) v (1, 0, 0))
      (fderiv ℝ (fun z => k (t, z)) v (0, 1, 0)) (fderiv ℝ (fun z => k (t, z)) v (0, 0, 1)) :=
    fun t v => by
      rw [hkslice t]
      exact det3_fderiv_boxSqueeze_pos hη ham hmb (hw01 t) v
  clear_value k
  obtain ⟨P, hPs, hPfix, hP0, hPinj, hPd, hPT⟩ := exists_implantMotion (k := k) hWo hTs hTd hTl
    hTinj hCc hCW hks hkid hkmaps hkinj hkdet
  refine ⟨P, ⋃ c, T c '' shrinkBox η η, hPs,
    isCompact_iUnion fun c => hCc.image (hTs c).continuous, iUnion_subset fun c => ?_, hPfix,
    fun t ht => hP0 t fun z => ?_, hPinj, hPd, fun t c q hq => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hTN c (hCW hv)
  · simp only [hk, ht, boxSqueeze_zero]
  · obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
    have hqC : ((q.1, q.2, 0) : ℝ × ℝ × ℝ) ∈ shrinkBox η η :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, hη.le⟩⟩
    rw [← hT0 c q, hPT t c _ hqC, ← hT0 c, congrFun (hkslice t) (q.1, q.2, 0)]
    rw [boxSqueeze_eq (x := (q.1, q.2, 0)) hη ham hmb (hw01 t) ⟨q1, q2⟩ ⟨q3, q4⟩
      ⟨le_rfl, le_rfl⟩]
    congr 1
    ext <;> simp [hm]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Contraction of the coupons about their centres.** For a smooth fraction `w t` in `[0, 1)` a
smooth family of orientation keeping injective maps of space, supported in a compact subset of
the open cube and trivial where `w t = 0`, carries the point `q` of each coupon to the point
`(1/2, 1/2) + (1 - w t) (q - (1/2, 1/2))` of the same coupon. -/
theorem Diagram.exists_centreContraction (D : Diagram A B) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw01 : ∀ t, w t ∈ Ico (0 : ℝ) 1) :
    ∃ (P : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => P z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ t, ∀ x ∉ K, P t x = x) ∧ (∀ t, w t = 0 → ∀ x, P t x = x) ∧
      (∀ t, Function.Injective (P t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (P t) x (1, 0, 0)) (fderiv ℝ (P t) x (0, 1, 0))
        (fderiv ℝ (P t) x (0, 0, 1))) ∧
      ∀ t c, ∀ q ∈ unitSquare, P t (D.plaque c q) =
        D.plaque c ((1 / 2, 1 / 2) + (1 - w t) • (q - (1 / 2, 1 / 2))) :=
  exists_squaresContraction D.plaque_contDiff D.plaque_immersion
    (fun c c' q hq q' hq' h => D.plaque_injective c c' q q' hq hq' h) isOpen_openCube'
    D.plaque_mem_openCube hw hw01

end RibbonGraphB

end
