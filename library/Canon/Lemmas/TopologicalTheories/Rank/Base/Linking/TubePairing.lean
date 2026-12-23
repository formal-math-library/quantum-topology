/-
The linking formula for complex cocycles supported in tubes of knots.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.ComplexCochain
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.TubeClass

/-!
# Linking numbers from cocycles supported in tubes

Let space be embedded openly in an oriented 3-manifold without first rational cohomology, and let
`w` be a complex 2-cocycle vanishing on the simplices which miss a closed solid torus of a knot,
with value `d` on a chain of space bounded by a larger meridian.  Then `w` is a coboundary, and
for two such cocycles on disjoint solid tori the product of a primitive of the one with the other
has, on every fundamental cycle small for the complements of the tori, the value
`k d d' lk(K, K')` up to the signs of the tubes, with one nonzero `k`.

## Main results

* `FarTopology.Rank.Base.exists_coboundary_eq_tube`: primitives exist.
* `FarTopology.Rank.Base.exists_forall_tubePairing`: the linking formula, for any such primitive
  and any such fundamental cycle.
-/

open Set Metric Topology AlgebraicTopology Knot Knot.HalfSolvable
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rank.Base

variable {M : Type} [TopologicalSpace M]

/-- The sign of a tube of a knot of space as a complex number. -/
def tubeSign {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) : ℂ :=
  ((SignType.sign (T.coreFrameDet 0) : ℤ) : ℂ)

variable [T2Space M] [Subsingleton (singularCohomologyB ℚ M ℚ 1)]
  {O : singularChain M 3 → M → Prop} {e : C(EuclideanSpace ℝ (Fin 3), M)}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Tube K} {R R' ρ : ℝ}

omit [Subsingleton (singularCohomologyB ℚ M ℚ 1)] in
/-- A cocycle supported in the tube is its value on a meridian times the class of the knot, up to
a coboundary supported in a slightly larger tube. -/
theorem IsKnotPrimitive.exists_eq_smul_add {k : ℚ} {l : singularCochain M ℚ 1}
    (hO : IsOrientation O) (hk : k ≠ 0) (he : IsOpenEmbedding e) (hR : 0 ≤ R) (hρ : R < ρ)
    (hρ' : ρ < R') (h : IsKnotPrimitive O e k K (range (tubeEmbedding e T ρ)) l)
    {w : singularCochain M ℂ 2} (hw : singularCoboundary ℂ M ℂ 2 w = 0)
    (hwZ : IsVanishingOn w (tubeBall e T R)ᶜ) {A : singularChain (EuclideanSpace ℝ (Fin 3)) 2}
    (hA : singularChainBoundary _ 2 A = loopChain (meridianLoop T R')) :
    ∃ η : singularCochain M ℂ 1, IsVanishingOn η (tubeBall e T ρ)ᶜ ∧
      w = (tubeSign T * Finsupp.linearCombination ℤ w (singularChainPush 2 e A)) •
        complexify (singularCoboundary ℚ M ℚ 1 l) + singularCoboundary ℂ M ℂ 1 η := by
  set d := Finsupp.linearCombination ℤ w (singularChainPush 2 e A) with hd
  set u := singularCoboundary ℚ M ℚ 1 l with hu
  set σ : ℤ := (SignType.sign (T.coreFrameDet 0) : ℤ) with hσ
  have hρ0 : 0 < ρ := hR.trans_lt hρ
  have hR' : 0 < R' := hρ0.trans hρ'
  have hσ2 : σ * σ = 1 := by
    rcases lt_or_gt_of_ne (T.coreFrameDet_ne_zero 0) with hd | hd
    · rw [hσ, sign_neg hd]; rfl
    · rw [hσ, sign_pos hd]; rfl
  have hBZ := range_tubeEmbedding_subset e T hρ0
  have huA : Finsupp.linearCombination ℤ u (singularChainPush 2 e A) = σ := by
    rw [hu, linearCombination_singularCoboundary_eq (R := ℚ) 1 l,
      singularChainBoundary_singularChainPush, hA, singularChainPush, lmapDomain_loopChain,
      h.value _ (contDiff_meridianLoop T R') (meridianLoop_notMem T hR'),
      curveLinkingNumber_meridianLoop T hR']
  have hoff : singularChainBoundary M 2 (singularChainPush 2 e A) ∈
      singularChainsIn M (tubeBall e T ρ)ᶜ 1 := by
    rw [singularChainBoundary_singularChainPush, hA, singularChainPush, lmapDomain_loopChain]
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t hmem => ?_) 1
    obtain ⟨⟨v, x⟩, hx, hp⟩ := (mem_tubeBall_iff e T).1 hmem
    have hp' := T.isOpenEmbedding_circleTubeMap.injective (he.injective hp)
    have hx' : x = (R' : ℂ) * (Circle.loopSimplex t : ℂ) := congrArg Prod.snd hp'
    rw [hx', norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR'] at hx
    linarith
  suffices hsuff : ∀ f : ℂ →ₗ[ℚ] ℚ, ∀ c,
      singularChainBoundary M 2 c ∈ singularChainsIn M (tubeBall e T ρ)ᶜ 1 →
      f (Finsupp.linearCombination ℤ
        (w - (tubeSign T * d) • complexify u) c) = 0 by
    obtain ⟨η, hη, hη'⟩ := exists_coboundary_eq_complex hsuff
    exact ⟨η, hη, by rw [hη', add_sub_cancel]⟩
  intro f c hc
  have hfw : ratPart f w ∈ compactSupportCocycles (range (tubeEmbedding e T ρ)) 2 := by
    refine mem_compactSupportCocycles.2 ⟨⟨_, isCompact_tubeBall e T R,
      tubeBall_subset_range e T hR hρ, fun s hs => ?_⟩, ?_⟩
    · show f (w s) = 0
      rw [hwZ s hs, map_zero]
    · rw [singularCoboundary_ratPart, hw]
      funext s
      exact map_zero f
  obtain ⟨a, ha⟩ := h.exists_sub_smul_mem hO hk he hρ0 hfw
  obtain ⟨θ, ⟨L, -, hLB, hθL⟩, hθ⟩ := mem_compactSupportCoboundaries_succ.1 ha
  have hval : ∀ c', singularChainBoundary M 2 c' ∈ singularChainsIn M (tubeBall e T ρ)ᶜ 1 →
      f (Finsupp.linearCombination ℤ w c') = a * Finsupp.linearCombination ℤ u c' :=
      fun c' hc' => by
    have h0 := linearCombination_singularCoboundary_eq (R := ℚ) 1 θ c'
    rw [(hθL.mono (compl_subset_compl.2 (hLB.trans hBZ))).linearCombination_eq_zero hc', hθ,
      linearCombination_sub_cochain, linearCombination_smul_cochain, linearCombination_ratPart,
      smul_eq_mul, sub_eq_zero] at h0
    exact h0
  have hfd : f d = a * σ := by rw [hd, hval _ hoff, huA]
  have hscal : ∀ q : ℚ, f (tubeSign T * d * (q : ℂ)) = q * ((σ : ℚ) * f d) := fun q => by
    rw [show tubeSign T * d * (q : ℂ) = q • (σ • d) by
      rw [zsmul_eq_mul, Rat.smul_def, tubeSign, hσ]; ring,
      map_smul, map_zsmul, smul_eq_mul, zsmul_eq_mul]
  rw [linearCombination_sub_cochain, linearCombination_smul_cochain, linearCombination_complexify,
    smul_eq_mul, map_sub, hval c hc, hscal, hfd, sub_eq_zero]
  have h2 : (σ : ℚ) * σ = 1 := by exact_mod_cast hσ2
  linear_combination (-a * Finsupp.linearCombination ℤ u c) * h2

/-- **Primitives.**  A cocycle supported in a tube is a coboundary. -/
theorem exists_coboundary_eq_tube (hO : IsOrientation O) (he : IsOpenEmbedding e) (hR : 0 ≤ R)
    (hRR : R < R') {w : singularCochain M ℂ 2} (hw : singularCoboundary ℂ M ℂ 2 w = 0)
    (hwZ : IsVanishingOn w (tubeBall e T R)ᶜ) {A : singularChain (EuclideanSpace ℝ (Fin 3)) 2}
    (hA : singularChainBoundary _ 2 A = loopChain (meridianLoop T R')) :
    ∃ l : singularCochain M ℂ 1, singularCoboundary ℂ M ℂ 1 l = w := by
  obtain ⟨k, hk, hkey⟩ := exists_knotPrimitive hO e he
  obtain ⟨ρ, h1, h2⟩ := exists_between hRR
  obtain ⟨l, hl⟩ := hkey K _
    (isOpenEmbedding_tubeEmbedding (T := T) he (hR.trans_lt h1)).isOpen_range
    fun t => tubeBall_subset_range e T hR h1 ((mem_tubeBall_iff e T).2
      ⟨(Circle.exp t, 0), by simpa using hR, by rw [T.circleTubeMap_exp, T.core]⟩)
  obtain ⟨η, -, hη⟩ := hl.exists_eq_smul_add hO hk he hR h1 h2 hw hwZ hA
  exact ⟨(tubeSign T * Finsupp.linearCombination ℤ w (singularChainPush 2 e A)) • complexify l + η,
    by rw [map_add, map_smul, singularCoboundary_complexify, ← hη]⟩

/-- **The linking formula.**  One nonzero `k` serves all pairs of disjoint tubes, all cocycles
supported in them, all primitives and all small fundamental cycles. -/
theorem exists_forall_tubePairing (hO : IsOrientation O) (he : IsOpenEmbedding e) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Tube K)
      (T' : Tube K') (R R₁ R' R₁' : ℝ), 0 ≤ R → R < R₁ → 0 ≤ R' → R' < R₁' →
      Disjoint (tubeBall e T R) (tubeBall e T' R') →
      ∀ (w w' : singularCochain M ℂ 2) (A A' : singularChain (EuclideanSpace ℝ (Fin 3)) 2),
      singularCoboundary ℂ M ℂ 2 w = 0 → IsVanishingOn w (tubeBall e T R)ᶜ →
      singularChainBoundary _ 2 A = loopChain (meridianLoop T R₁) →
      singularCoboundary ℂ M ℂ 2 w' = 0 → IsVanishingOn w' (tubeBall e T' R')ᶜ →
      singularChainBoundary _ 2 A' = loopChain (meridianLoop T' R₁') →
      ∀ l : singularCochain M ℂ 1, singularCoboundary ℂ M ℂ 1 l = w →
      ∀ z : singularChain M 3, IsOrientedFundamentalChain O univ z →
      z ∈ singularChainsIn M (tubeBall e T R)ᶜ 3 ⊔ singularChainsIn M (tubeBall e T' R')ᶜ 3 →
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 1 2 3 l w') z =
        (k : ℂ) * (tubeSign T * Finsupp.linearCombination ℤ w (singularChainPush 2 e A)) *
          (tubeSign T' * Finsupp.linearCombination ℤ w' (singularChainPush 2 e A')) *
          (curveLinkingNumber (K 0) (K' 0) : ℂ) := by
  obtain ⟨k, hk, hkey⟩ := exists_knotPrimitive hO e he
  refine ⟨k, hk, fun K K' T T' R R₁ R' R₁' hR hR₁ hR' hR₁' hdisj w w' A A' hw hwZ hA hw' hwZ'
    hA' l hl z hz hzs => ?_⟩
  -- larger disjoint tubes
  obtain ⟨U, U', hUo, hUo', hZU, hZU', hUU⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_tubeBall e T R) (isCompact_tubeBall e T' R') hdisj
  obtain ⟨ρ, hρ, hρ₁, hρU⟩ := exists_gt_tubeBall_subset e T hR hR₁ hUo hZU
  obtain ⟨ρ', hρ', hρ₁', hρU'⟩ := exists_gt_tubeBall_subset e T' hR' hR₁' hUo' hZU'
  have hρ0 : 0 < ρ := hR.trans_lt hρ
  have hρ0' : 0 < ρ' := hR'.trans_lt hρ'
  have hLL : Disjoint (tubeBall e T ρ) (tubeBall e T' ρ') := hUU.mono hρU hρU'
  have hBB : Disjoint (range (tubeEmbedding e T ρ)) (range (tubeEmbedding e T' ρ')) :=
    hLL.mono (range_tubeEmbedding_subset e T hρ0) (range_tubeEmbedding_subset e T' hρ0')
  have hcore : ∀ {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) {R ρ : ℝ}, 0 ≤ R →
      R < ρ → ∀ t, e (K 0 t) ∈ range (tubeEmbedding e T ρ) := fun T _ _ h0 h t =>
    tubeBall_subset_range e T h0 h ((mem_tubeBall_iff e T).2
      ⟨(Circle.exp t, 0), by simpa using h0, by rw [T.circleTubeMap_exp, T.core]⟩)
  obtain ⟨lu, hlu⟩ := hkey K _ (isOpenEmbedding_tubeEmbedding (T := T) he hρ0).isOpen_range
    (hcore T hR hρ)
  obtain ⟨lu', hlu'⟩ := hkey K' _ (isOpenEmbedding_tubeEmbedding (T := T') he hρ0').isOpen_range
    (hcore T' hR' hρ')
  obtain ⟨η, hη, hwη⟩ := hlu.exists_eq_smul_add hO hk he hR hρ hρ₁ hw hwZ hA
  obtain ⟨η', hη', hwη'⟩ := hlu'.exists_eq_smul_add hO hk he hR' hρ' hρ₁' hw' hwZ' hA'
  set c := tubeSign T * Finsupp.linearCombination ℤ w (singularChainPush 2 e A)
  set c' := tubeSign T' * Finsupp.linearCombination ℤ w' (singularChainPush 2 e A')
  -- a finer cycle
  have hopen : ∀ {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) (R : ℝ),
      IsOpen (tubeBall e T R)ᶜ := fun T R => (isCompact_tubeBall e T R).isClosed.isOpen_compl
  have hz0 := eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz.1 hz.1
  obtain ⟨z₁, hz₁, wU, hwU, wV, hwV, hwz⟩ := exists_finer_cycle (hopen T R) (hopen T' R')
    (hopen T ρ) (hopen T' ρ') (by rw [← compl_inter, hLL.inter_eq, compl_empty])
    (compl_subset_compl.2 (tubeBall_mono e T hρ.le))
    (compl_subset_compl.2 (tubeBall_mono e T' hρ'.le)) hz0 hzs
  rw [linearCombination_cup_eq_of_small (hl ▸ hwZ) hw' hwZ' rfl hwU hwV hwz]
  have hz₁f : IsOrientedFundamentalChain O univ z₁ :=
    hz.of_homologousRel hO ⟨-(wU + wV), 0, Submodule.zero_mem _, by
      rw [map_neg, map_add, hwz, sub_zero, neg_sub]⟩
  have hz₁0 := eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz₁f.1 hz₁f.1
  -- the primitive
  obtain ⟨g, hg⟩ := exists_coboundary_eq_of_cocycle (ξ := l - c • complexify lu - η) (by
    rw [map_sub, map_sub, map_smul, singularCoboundary_complexify, hl, hwη, add_sub_cancel_left,
      sub_self])
  have hu' : singularCoboundary ℂ M ℂ 2 (complexify (singularCoboundary ℚ M ℚ 1 lu')) = 0 := by
    rw [singularCoboundary_complexify, (mem_compactSupportCocycles.1 hlu'.support).2]
    funext s
    exact Rat.cast_zero
  have huV : IsVanishingOn (complexify (singularCoboundary ℚ M ℚ 1 lu')) (tubeBall e T' ρ')ᶜ := by
    obtain ⟨L, -, hL, hv⟩ := (mem_compactSupportCocycles.1 hlu'.support).1
    exact isVanishingOn_complexify (hv.mono (compl_subset_compl.2
      (hL.trans (range_tubeEmbedding_subset e T' hρ0'))))
  have h3 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 1 2 3 l
      (singularCoboundary ℂ M ℂ 1 η')) z₁ = 0 :=
    linearCombination_cup_coboundary_eq_zero (U := (tubeBall e T ρ)ᶜ)
      (hl ▸ hwZ.mono (compl_subset_compl.2 (tubeBall_mono e T hρ.le))) hη' rfl hz₁0 hz₁
  have h4 : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 1 2 3 η
      (complexify (singularCoboundary ℚ M ℚ 1 lu'))) z₁ = 0 :=
    linearCombination_eq_zero_of_mem_sup (IsVanishingOn.cochainCupAux_left _ 2 3 _ hη)
      (IsVanishingOn.cochainCupAux_right _ 1 3 _ huV) hz₁
  have h5 := linearCombination_coboundary_cup_eq_zero (f := g) hu' (n := 3) rfl hz₁0
  have hlk := hlu.linearCombination_cup hO hlu'
    (isOpenEmbedding_tubeEmbedding (T := T') he hρ0').isOpen_range hBB
    (fun s t hst => hBB.le_bot ⟨hcore T hR hρ s, hst ▸ hcore T' hR' hρ' t⟩) hz₁f
    (sup_le_sup (singularChainsIn_mono (compl_subset_compl.2
      (range_tubeEmbedding_subset e T hρ0)) 3) (singularChainsIn_mono (compl_subset_compl.2
      (range_tubeEmbedding_subset e T' hρ0')) 3) hz₁)
  have hl' : l = c • complexify lu + η + singularCoboundary ℂ M ℂ 0 g := by
    rw [hg]; abel
  rw [hwη', map_add, linearCombination_add_cochain, h3, add_zero, map_smul,
    linearCombination_smul_cochain, hl', map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, linearCombination_add_cochain, linearCombination_add_cochain,
    h4, h5, map_smul, LinearMap.smul_apply, linearCombination_smul_cochain, cup_complexify,
    linearCombination_complexify, hlk]
  simp only [add_zero, smul_eq_mul]
  push_cast
  ring

/-- The 3-sphere qualifies. -/
theorem subsingleton_cohomology_one_threeSphere :
    Subsingleton (singularCohomologyB ℚ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ℚ 1) :=
  subsingleton_singularCohomology_one_sphere ℚ ℚ (by norm_num)

end FarTopology.Rank.Base

end
