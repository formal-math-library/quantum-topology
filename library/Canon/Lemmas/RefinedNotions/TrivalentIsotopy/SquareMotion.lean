/-
Motions of space that carry moving squares along.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.Tail.Cont

/-!
# Motions of space that carry squares along

Finitely many disjoint embedded squares move in an open set of space. A motion of space with compact
support in that set carries them along.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `exists_squareGerm`: a smooth family of maps of a neighbourhood of the squares.
* `exists_squareMotion`: the motion of space.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology Manifold

noncomputable section

namespace RefinedNotions.TrivalentIsotopy

/-- The differential of a member of a smooth family of squares, by that of the family. -/
theorem fderiv_square {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) (t : ℝ) (q w : ℝ × ℝ) :
    fderiv ℝ (fun q => κ (t, q)) q w = fderiv ℝ κ (t, q) (0, w) := by
  have h : HasFDerivAt (fun q => κ (t, q)) ((fderiv ℝ κ (t, q)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) q :=
    HasFDerivAt.comp (f := fun q : ℝ × ℝ => (t, q)) q
      ((hκ.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (t, q)))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t q)
  rw [h.fderiv]
  rfl

/-- Coordinates of space round a moving square: a point of the plane and a multiple of the normal
vector there. -/
def squareTube (κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  κ (t, p.2) + p.1 • chartNormal (fun q => κ (t, q)) p.2

variable {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The coordinates at height zero give the square. -/
theorem squareTube_zero (t : ℝ) (q : ℝ × ℝ) : squareTube κ t (0, q) = κ (t, q) := by
  simp [squareTube]

/-- The coordinates depend smoothly on the time and the point. -/
theorem contDiff_squareTube (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (uncurry (squareTube κ)) := by
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => (z.1, z.2.2) := contDiff_fst.prodMk
    (contDiff_snd.comp contDiff_snd)
  have hd : ∀ w : ℝ × ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ =>
      fderiv ℝ (fun q => κ (z.1, q)) z.2.2 w := fun w => by
    simp only [fderiv_square hκ]
    exact ((hκ.fderiv_right (m := ∞) le_rfl).comp h2).clm_apply contDiff_const
  exact (hκ.comp h2).add ((contDiff_fst.comp contDiff_snd).smul
    (ContDiff.cross3 (hd (1, 0)) (hd (0, 1))))

/-- The differential of the coordinates at the points of the square. -/
theorem hasFDerivAt_squareTube (hκ : ContDiff ℝ ∞ κ) (t : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (squareTube κ t) ((fderiv ℝ (fun q => κ (t, q)) q).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (chartNormal (fun q => κ (t, q)) q))
      (0, q) := by
  have hκt : ContDiff ℝ ∞ fun q => κ (t, q) := hκ.comp (contDiff_const.prodMk contDiff_id)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => κ (t, p.2))
      ((fderiv ℝ (fun q => κ (t, q)) q).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, q) :=
    HasFDerivAt.comp (g := fun q => κ (t, q)) ((0, q) : ℝ × ℝ × ℝ)
      ((hκt.differentiable (by simp)).differentiableAt.hasFDerivAt) hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => chartNormal (fun q => κ (t, q)) p.2)
      ((fderiv ℝ (chartNormal fun q => κ (t, q)) q).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (0, q) :=
    HasFDerivAt.comp (g := chartNormal fun q => κ (t, q)) ((0, q) : ℝ × ℝ × ℝ)
      (((contDiff_chartNormal hκt).differentiable (by simp)).differentiableAt.hasFDerivAt)
      hasFDerivAt_snd
  have h3 := h1.add ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, q) : ℝ × ℝ × ℝ))).smul h2)
  refine h3.congr_fderiv ?_
  ext <;> simp

/-- At the points of a square that is an immersion the coordinates have a bijective
differential. -/
theorem bijective_fderiv_squareTube (hκ : ContDiff ℝ ∞ κ) {t : ℝ} {q : ℝ × ℝ}
    (h : Injective (fderiv ℝ (fun q => κ (t, q)) q)) :
    Bijective (fderiv ℝ (squareTube κ t) (0, q)) := by
  have hi : Injective (fderiv ℝ (squareTube κ t) (0, q)) := by
    rw [(hasFDerivAt_squareTube hκ t q).fderiv, injective_iff_map_eq_zero]
    rintro ⟨ζ, w⟩ hw
    have hl := linearIndependent_partials h
    have hw' : fderiv ℝ (fun q => κ (t, q)) q w + ζ • chartNormal (fun q => κ (t, q)) q = 0 := by
      simpa using hw
    have e := congrArg (det3Last (fderiv ℝ (fun q => κ (t, q)) q (1, 0))
      (fderiv ℝ (fun q => κ (t, q)) q (0, 1)))
      ((congrArg (· + ζ • _) (fderiv_apply_eq_partials _ q w)).symm.trans hw')
    simp only [map_add, map_smul, det3Last_apply, det3_self_outer, det3_self_right, smul_eq_mul,
      mul_zero, add_zero, zero_add, map_zero] at e
    have hζ : ζ = 0 := (mul_eq_zero.1 e).resolve_right (det3_cross3_pos hl).ne'
    rw [hζ, zero_smul, add_zero] at hw'
    exact Prod.ext hζ (h (hw'.trans (map_zero _).symm))
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (squareTube κ t) (0, q)).toLinearMap)).1 hi⟩

/-- Disjoint embedded squares have disjoint coordinates round them. -/
theorem exists_injOn_squareTube {ι : Type*} [Fintype ι] {κ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (fun q => κ c (0, q)) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c (0, q) = κ c' (0, q') →
      c = c' ∧ q = q') :
    ∃ G : Set (ℝ × ℝ × ℝ), IsOpen G ∧ (∀ q ∈ unitSquare, ((0, q) : ℝ × ℝ × ℝ) ∈ G) ∧
      (∀ c, ∀ v ∈ G, Bijective (fderiv ℝ (squareTube (κ c) 0) v)) ∧
      ∀ c c', ∀ v ∈ G, ∀ v' ∈ G, squareTube (κ c) 0 v = squareTube (κ c') 0 v' →
        c = c' ∧ v = v' := by
  have hT : ∀ c, ContDiff ℝ ∞ (squareTube (κ c) 0) := fun c =>
    (contDiff_squareTube (hκ c)).comp (contDiff_const.prodMk contDiff_id)
  have hloc : ∀ c, ∀ v, Bijective (fderiv ℝ (squareTube (κ c) 0) v) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (squareTube (κ c) 0) v :=
    fun c v hv => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (hT c).contMDiff.contMDiffAt)
      (by rw [mfderiv_eq_fderiv]; exact hv)
  have hK : IsCompact (({0} : Set ℝ) ×ˢ unitSquare) :=
    isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc)
  have hb : ∀ c, ∀ q ∈ unitSquare, Bijective (fderiv ℝ (squareTube (κ c) 0) (0, q)) :=
    fun c q hq => bijective_fderiv_squareTube (hκ c) (himm c q hq)
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨U, hU, hKU, hUi⟩ := InjOn.exists_isOpen_superset
    (f := fun z : ι × ℝ × ℝ × ℝ => squareTube (κ z.1) 0 z.2)
    (s := univ ×ˢ (({0} : Set ℝ) ×ˢ unitSquare))
    (by
      rintro ⟨c, _, q⟩ ⟨-, rfl, hq⟩ ⟨c', _, q'⟩ ⟨-, rfl, hq'⟩ h
      simp only [squareTube_zero] at h
      obtain ⟨rfl, rfl⟩ := hinj c c' q hq q' hq' h
      rfl)
    (isCompact_univ.prod hK)
    (fun z _ => by
      rw [continuousAt_prod_of_discrete_left]
      exact (hT z.1).continuous.continuousAt)
    (fun z hz => by
      obtain ⟨c, _, q⟩ := z
      obtain ⟨-, rfl, hq⟩ := hz
      obtain ⟨s, hs, hsi⟩ := (hloc c _ (hb c q hq)).exists_injOn
      refine ⟨{c} ×ˢ s, prod_mem_nhds (IsOpen.mem_nhds (isOpen_discrete _) rfl) hs, ?_⟩
      rintro ⟨_, w⟩ ⟨rfl, hw⟩ ⟨_, w'⟩ ⟨rfl, hw'⟩ hh
      exact congrArg _ (hsi hw hw' hh))
  let W₁ : Set (ℝ × ℝ × ℝ) := ⋂ c, {v | Bijective (fderiv ℝ (squareTube (κ c) 0) v)}
  have hW₁ : IsOpen W₁ := isOpen_iInter_of_finite fun c => isOpen_iff_mem_nhds.2 fun v hv => by
    have h := Manifold.eventually_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (J := 𝓘(ℝ, ℝ × ℝ × ℝ)) (f := squareTube (κ c) 0) (x₀ := v)
      ((hT c).contMDiff.contMDiffAt.of_le (by simp)) (by rw [mfderiv_eq_fderiv]; exact hv)
    filter_upwards [h] with w hw
    rwa [mfderiv_eq_fderiv] at hw
  refine ⟨W₁ ∩ ⋂ c, (fun v => (c, v)) ⁻¹' U,
    hW₁.inter (isOpen_iInter_of_finite fun c => hU.preimage (by fun_prop)), fun q hq => ?_,
    fun c v hv => mem_iInter.1 hv.1 c, fun c c' v hv v' hv' h => ?_⟩
  · exact ⟨mem_iInter.2 fun c => hb c q hq, mem_iInter.2 fun c => hKU ⟨trivial, rfl, hq⟩⟩
  · exact Prod.mk.inj (hUi (mem_iInter.1 hv.2 c) (mem_iInter.1 hv'.2 c') h)

/-- **Moving squares are carried along near them.** Let `κ c (t, ·)` be finitely many smooth
squares, immersed at all times and embedded disjointly at the time `0`. Near the squares at the time
`0` there is a smooth family of maps of space, starting at the identity, that carries the squares
along, with bijective differentials on the squares. -/
theorem exists_squareGerm {ι : Type*} [Fintype ι] {κ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c t, ∀ q ∈ unitSquare, Injective (fderiv ℝ (fun q => κ c (t, q)) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c (0, q) = κ c' (0, q') →
      c = c' ∧ q = q') :
    ∃ (W : Set (ℝ × ℝ × ℝ)) (f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen W ∧
      (∀ c, ∀ q ∈ unitSquare, κ c (0, q) ∈ W) ∧ ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) ∧
      (∀ y ∈ W, f 0 y = y) ∧ (∀ c t, ∀ q ∈ unitSquare, f t (κ c (0, q)) = κ c (t, q)) ∧
      ∀ c t, ∀ q ∈ unitSquare, Bijective (fderiv ℝ (f t) (κ c (0, q))) := by
  classical
  obtain ⟨G, hG, hKG, hGb, hGi⟩ := exists_injOn_squareTube hκ (fun c => himm c 0) hinj
  have hT : ∀ c, ContDiff ℝ ∞ (uncurry (squareTube (κ c))) := fun c => contDiff_squareTube (hκ c)
  have hT₀ : ∀ c t, ContDiff ℝ ∞ (squareTube (κ c) t) := fun c t =>
    (hT c).comp (contDiff_const.prodMk contDiff_id)
  have hGi' : ∀ c, InjOn (squareTube (κ c) 0) G := fun c v hv v' hv' h => (hGi c c v hv v' hv' h).2
  have hW : ∀ c, IsOpen (squareTube (κ c) 0 '' G) ∧
      ContDiffOn ℝ ∞ (invFunOn (squareTube (κ c) 0) G) (squareTube (κ c) 0 '' G) := fun c =>
    Manifold.contDiffOn_invFunOn_of_bijective_fderiv hG (hT₀ c 0).contDiffOn (hGi' c) (hGb c)
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t y =>
    if h : ∃ c, y ∈ squareTube (κ c) 0 '' G then
      squareTube (κ h.choose) t (invFunOn (squareTube (κ h.choose) 0) G y) else y
  have hf' : ∀ c t, ∀ y ∈ squareTube (κ c) 0 '' G,
      f t y = squareTube (κ c) t (invFunOn (squareTube (κ c) 0) G y) := by
    intro c t y hy
    have h : ∃ c, y ∈ squareTube (κ c) 0 '' G := ⟨c, hy⟩
    have e : h.choose = c := by
      obtain ⟨v, hv, hvy⟩ := h.choose_spec
      obtain ⟨v', hv', rfl⟩ := hy
      exact (hGi _ _ v hv v' hv' hvy).1
    simp only [f, dif_pos h, e]
  have hf : ∀ c t, ∀ v ∈ G, f t (squareTube (κ c) 0 v) = squareTube (κ c) t v := fun c t v hv => by
    rw [hf' c t _ ⟨v, hv, rfl⟩, (hGi' c).leftInvOn_invFunOn hv]
  have hfs : ∀ c t, ∀ y ∈ squareTube (κ c) 0 '' G, ContDiffAt ℝ ∞ (uncurry f) (t, y) := by
    intro c t y hc
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ =>
        squareTube (κ c) z.1 (invFunOn (squareTube (κ c) 0) G z.2))
        (univ ×ˢ (squareTube (κ c) 0 '' G)) :=
      (hT c).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
        ((hW c).2.comp contDiff_snd.contDiffOn fun z hz => hz.2))
    have h2 : (univ ×ˢ (squareTube (κ c) 0 '' G) : Set (ℝ × ℝ × ℝ × ℝ)) ∈ 𝓝 (t, y) :=
      (isOpen_univ.prod (hW c).1).mem_nhds ⟨trivial, hc⟩
    refine (h1.contDiffAt h2).congr_of_eventuallyEq ?_
    filter_upwards [h2] with z hz using hf' c z.1 z.2 hz.2
  refine ⟨⋃ c, squareTube (κ c) 0 '' G, f, isOpen_iUnion fun c => (hW c).1, fun c q hq =>
    mem_iUnion.2 ⟨c, (0, q), hKG q hq, squareTube_zero 0 q⟩, ?_, ?_, fun c t q hq => ?_,
    fun c t q hq => ?_⟩
  · rintro ⟨t, y⟩ ⟨-, hy⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    exact (hfs c t y hc).contDiffWithinAt
  · intro y hy
    obtain ⟨c, v, hv, rfl⟩ := mem_iUnion.1 hy
    exact hf c 0 v hv
  · have h := hf c t (0, q) (hKG q hq)
    rwa [squareTube_zero, squareTube_zero] at h
  · have h1 : (fun v => f t (squareTube (κ c) 0 v)) =ᶠ[𝓝 (0, q)] squareTube (κ c) t := by
      filter_upwards [hG.mem_nhds (hKG q hq)] with v hv using hf c t v hv
    have h2 : DifferentiableAt ℝ (f t) (squareTube (κ c) 0 (0, q)) :=
      (ContDiffAt.comp (f := fun y : ℝ × ℝ × ℝ => (t, y)) (squareTube (κ c) 0 (0, q))
        (hfs c t _ ⟨_, hKG q hq, rfl⟩)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (n := ∞) (by simp)
    have h3 := h1.fderiv_eq (𝕜 := ℝ)
    rw [show (fun v => f t (squareTube (κ c) 0 v)) = f t ∘ squareTube (κ c) 0 from rfl,
      fderiv_comp _ h2 ((hT₀ c 0).differentiable (by simp) _)] at h3
    have h4 := bijective_fderiv_squareTube (hκ c) (himm c t q hq)
    rw [← h3, ContinuousLinearMap.coe_comp] at h4
    rw [← squareTube_zero (κ := κ c)]
    exact (Function.Bijective.of_comp_iff _ (hGb c _ (hKG q hq))).1 h4

/-- **A motion of space carries moving squares along.** Finitely many smooth squares move in the
open set `O`, immersed and disjointly embedded at all times. There are diffeomorphisms of space,
supported in a compact subset of `O`, that carry them along, after a change of time. -/
theorem exists_squareMotion {ι : Type*} [Fintype ι] {κ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, ContDiff ℝ ∞ (κ c))
    (himm : ∀ c t, ∀ q ∈ unitSquare, Injective (fderiv ℝ (fun q => κ c (t, q)) q))
    (hinj : ∀ t c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, κ c (t, q) = κ c' (t, q') →
      c = c' ∧ q = q') {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hκO : ∀ c t, ∀ q ∈ unitSquare, κ c (t, q) ∈ O) :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (τ : ℝ → ℝ), Manifold.IsSupportedFamily O Θ ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ c t, ∀ q ∈ unitSquare, Θ t (κ c (0, q)) = κ c (τ t, q) := by
  obtain ⟨W, f, hW, hKW, hf, h0, hft, hfb⟩ := exists_squareGerm hκ himm (hinj 0)
  have hK : IsCompact (⋃ c, (fun q => κ c (0, q)) '' unitSquare) :=
    isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
      ((hκ c).continuous.comp (by fun_prop))
  have hKW' : (⋃ c, (fun q => κ c (0, q)) '' unitSquare) ⊆ W := by
    refine iUnion_subset fun c => ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hKW c q hq
  obtain ⟨Θ, τ, hΘ, -, hτ, hτ0, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    hK hW hKW' hf h0 hO isOpen_empty (by simp)
    (fun s _ => by
      rintro _ hy _ hy' h
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨c', q', hq', rfl⟩ := mem_iUnion.1 hy'
      simp only [hft c s q hq, hft c' s q' hq'] at h
      obtain ⟨rfl, rfl⟩ := hinj s c c' q hq q' hq' h
      rfl)
    (fun s _ y hy => by
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
      exact hfb c s q hq)
    (fun s _ y hy => by
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
      exact Or.inl ((hft c s q hq).symm ▸ hκO c s q hq))
  refine ⟨Θ, τ, hΘ, hτ, hτ0, hτ1, fun c t q hq => ?_⟩
  have h1 := (eventually_nhdsSet_iff_forall.1 hev _ (mem_iUnion.2 ⟨c, q, hq, rfl⟩)).self_of_nhds t
  exact h1.trans (hft c (τ t) q hq)

end RefinedNotions.TrivalentIsotopy
