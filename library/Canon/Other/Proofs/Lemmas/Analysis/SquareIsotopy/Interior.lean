import Canon.Other.Proofs.Lemmas.Analysis.PlaneSmale
import Canon.Other.Proofs.Lemmas.Analysis.SquareIsotopy.Collar

/-!
# Changes of parameter of the square are isotopic to the identity

A change of parameter that is the identity near the boundary extends by the identity to a
diffeomorphism of the plane with compact support. Smale's isotopy of it, shrunk about the centre
of the square, takes place inside the square.

## Main results

* `Canon.IsSquareDiffeo.isSquareIsotopic_id`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

variable {P : Set (ℝ × ℝ)}

/-- The homothety of ratio `r` about the centre of the square. -/
def squareHomothety (r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2, 1 / 2) + r • (z - (1 / 2, 1 / 2))

theorem squareHomothety_one (z : ℝ × ℝ) : squareHomothety 1 z = z := by simp [squareHomothety]

theorem squareHomothety_squareHomothety {r t : ℝ} (h : r * t = 1) (z : ℝ × ℝ) :
    squareHomothety r (squareHomothety t z) = z := by
  simp [squareHomothety, smul_smul, h]

theorem contDiff_squareHomothety :
    ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => squareHomothety q.1 q.2 :=
  contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))

theorem center_mem_interior : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ interior paramSquare := by
  rw [interior_paramSquare]
  norm_num

theorem mem_interior_of_norm_sub_lt {z : ℝ × ℝ}
    (h : ‖z - ((1 / 2 : ℝ), (1 / 2 : ℝ))‖ < 1 / 2) : z ∈ interior paramSquare := by
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  rw [Real.norm_eq_abs, abs_lt] at h1 h2
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  rw [interior_paramSquare]
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩

/-- A family of diffeomorphisms of the plane that move no point outside a compact part of the
open square consists of changes of parameter of the square, and is an isotopy of them. -/
theorem isSquareIsotopic_of_supported_family (hP : ∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1 ∧
    (p.2 = 0 ∨ p.2 = 1))
    {H Hi : ℝ → ℝ × ℝ → ℝ × ℝ} (hH : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => H q.1 q.2)
    (hHi : ∀ s, Differentiable ℝ (Hi s)) (hl : ∀ s, LeftInverse (Hi s) (H s))
    (hr : ∀ s, RightInverse (Hi s) (H s)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKi : K ⊆ interior paramSquare) (hout : ∀ s, ∀ z ∉ K, H s z = z) :
    IsSquareIsotopic P (H 0) (H 1) := by
  refine .of_family hH fun s => ?_
  have hs : ContDiff ℝ ∞ (H s) := hH.comp (contDiff_const.prodMk contDiff_id)
  have hnot : ∀ p ∈ paramSquareCorners ∪ P, p ∉ interior paramSquare := fun p hp hi => by
    rw [interior_paramSquare, mem_prod] at hi
    rcases hp with (rfl | rfl | rfl | rfl) | hp
    iterate 4 simp at hi
    rcases (hP p hp).2 with e | e <;> simp [e] at hi
  refine ⟨hs, ⟨fun z hz => by_contra fun hn => ?_, (hl s).injective.injOn, fun z hz => ?_⟩,
    fun p _ => ?_, fun p hp => hout s p fun hk => hnot p hp (hKi hk), hP, fun p hp => ?_⟩
  · have h1 : H s (H s z) = H s z := hout s _ fun hk => hn (interior_subset (hKi hk))
    exact hn (by rwa [(hl s).injective h1])
  · refine ⟨Hi s z, by_contra fun hn => ?_, hr s z⟩
    have h1 := hout s _ fun hk => hn (interior_subset (hKi hk))
    rw [hr s z] at h1
    exact hn (h1 ▸ hz)
  · have e :=
      ((hHi s (H s p)).hasFDerivAt.comp p (hs.differentiable (by simp) p).hasFDerivAt).unique
      ((hl s).comp_eq_id ▸ hasFDerivAt_id p)
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  · have he : H s =ᶠ[𝓝 p] id := eventually_of_mem
      (hK.isClosed.isOpen_compl.mem_nhds fun hk => hnot p (.inr hp) (hKi hk)) (hout s)
    exact ⟨1, one_pos, by rw [he.fderiv_eq, fderiv_id]; rfl⟩

namespace IsSquareDiffeo

/-- A change of parameter that is the identity near the boundary is isotopic to the identity. -/
theorem isSquareIsotopic_id_of_collar {τ : ℝ × ℝ → ℝ × ℝ} (h : IsSquareDiffeo P τ) {ε : ℝ}
    (hε : 0 < ε) (hτ : ∀ p ∈ paramSquare, sideDist p ≤ ε → τ p = p) :
    IsSquareIsotopic P τ id := by
  classical
  let K : Set (ℝ × ℝ) := paramSquare ∩ {p | ε ≤ sideDist p}
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_sideDist)
  have hKi : K ⊆ interior paramSquare := fun p hp => by_contra fun hn =>
    absurd (((sideDist_eq_zero_iff hp.1).2 hn).trans_lt hε) (not_lt.2 hp.2)
  -- the extension to the plane
  let g : ℝ × ℝ → ℝ × ℝ := fun p => if p ∈ paramSquare then τ p else p
  have hgτ : ∀ p ∈ paramSquare, g p = τ p := fun p hp => if_pos hp
  have hgK : ∀ p ∉ K, g p = p := fun p hp => by
    by_cases hs : p ∈ paramSquare
    · rw [hgτ p hs]
      exact hτ p hs (not_le.1 fun hle => hp ⟨hs, hle⟩).le
    · exact if_neg hs
  have hloc : ∀ p, ContDiffAt ℝ ∞ g p ∧ Injective (fderiv ℝ g p) := fun p => by
    by_cases hp : p ∈ K
    · have he : g =ᶠ[𝓝 p] τ := eventually_of_mem (mem_interior_iff_mem_nhds.1 (hKi hp)) hgτ
      refine ⟨h.smooth.contDiffAt.congr_of_eventuallyEq he, ?_⟩
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) he]
      exact h.injective_fderiv p hp.1
    · have he : g =ᶠ[𝓝 p] id := eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hp) hgK
      refine ⟨contDiffAt_id.congr_of_eventuallyEq he, ?_⟩
      rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) he, fderiv_id]
      exact fun v w e => e
  have hbij : Bijective g := by
    have hin : ∀ p, g p ∈ paramSquare → p ∈ paramSquare := fun p hp =>
      by_contra fun hn => hn (by rwa [hgK p fun hk => hn hk.1] at hp)
    refine ⟨fun p q e => ?_, fun z => ?_⟩
    · by_cases hp : p ∈ paramSquare
      · have hq : q ∈ paramSquare := hin q (e ▸ hgτ p hp ▸ h.bijOn.mapsTo hp)
        rw [hgτ p hp, hgτ q hq] at e
        exact h.bijOn.injOn hp hq e
      · have hq : q ∉ paramSquare := fun hq => hp (hin p (e.symm ▸ hgτ q hq ▸ h.bijOn.mapsTo hq))
        rwa [hgK p fun hk => hp hk.1, hgK q fun hk => hq hk.1] at e
    · by_cases hz : z ∈ paramSquare
      · obtain ⟨p, hp, e⟩ := h.bijOn.surjOn hz
        exact ⟨p, (hgτ p hp).trans e⟩
      · exact ⟨z, if_neg hz⟩
  let E := Equiv.ofBijective g hbij
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun p => (hloc p).1
  have hgi : ContDiff ℝ ∞ E.symm := contDiff_iff_contDiffAt.2 fun z => by
    obtain ⟨p, rfl⟩ := hbij.surjective z
    obtain ⟨ψ, hψ, -, heq, -, hsm⟩ := exists_smoothChart isOpen_univ hg.contDiffOn (mem_univ p)
      ⟨(hloc p).2, LinearMap.injective_iff_surjective.1 (hloc p).2⟩
    have hmem : g p ∈ ψ.target := heq hψ ▸ ψ.map_source hψ
    refine (hsm.contDiffAt (ψ.open_target.mem_nhds hmem)).congr_of_eventuallyEq
      (eventually_of_mem (ψ.open_target.mem_nhds hmem) fun w hw => E.injective ?_)
    rw [E.apply_symm_apply]
    exact ((heq (ψ.map_target hw)).symm.trans (ψ.right_inv hw)).symm
  -- Smale's isotopy of the extension
  let J : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  obtain ⟨G, Gi, hG, hGi, hGiG, hGGi, hG0, hG1, L, hL, hGL⟩ :=
    exists_isotopy_to_compactlySupported (f := fun z => J.symm (g (J z)))
      (fi := fun z => J.symm (E.symm (J z))) (J.symm.contDiff.comp (hg.comp J.contDiff))
      (J.symm.contDiff.comp (hgi.comp J.contDiff))
      (fun z => by
        simp only [J.apply_symm_apply]
        rw [show g (J z) = E (J z) from rfl, E.symm_apply_apply, J.symm_apply_apply])
      (hK.image J.symm.continuous) fun z hz => by
        rw [hgK _ fun hk => hz ⟨J z, hk, J.symm_apply_apply z⟩, J.symm_apply_apply]
  obtain ⟨R, hR, hRL⟩ := ((hL.image J.continuous).isBounded.subset_ball ((1 / 2 : ℝ), (1 / 2 : ℝ)))
    |> fun ⟨R, hR⟩ =>
      (⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩ :
      ∃ R : ℝ, 0 < R ∧ J '' L ⊆ Metric.ball ((1 / 2 : ℝ), (1 / 2 : ℝ)) R)
  set r₀ := 1 / (2 * (R + 1)) with hr₀
  have hr0 : 0 < r₀ := by positivity
  let S : ℝ → ℝ := fun s => 1 + Real.smoothTransition s * (r₀ - 1)
  have hS : ∀ s, 0 < S s ∧ S s ≤ 1 := fun s => by
    have h1 : r₀ ≤ 1 := by
      rw [hr₀, div_le_one (by positivity)]
      linarith
    have := Real.smoothTransition.nonneg s
    have := Real.smoothTransition.le_one s
    exact ⟨by simp only [S]; nlinarith, by simp only [S]; nlinarith⟩
  have hSc : ContDiff ℝ ∞ S :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  let A := squareHomothety
  have hA : ∀ r, ContDiff ℝ ∞ (A r) := fun r =>
    contDiff_squareHomothety.comp (contDiff_const.prodMk contDiff_id)
  -- shrink about the centre
  have shrink : IsSquareIsotopic P g (fun z => A r₀ (g (A r₀⁻¹ z))) := by
    let H : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z => A (S s) (g (A (S s)⁻¹ z))
    have e0 : H 0 = g := funext fun z => by
      simp [H, S, A, Real.smoothTransition.zero, squareHomothety_one]
    have e1 : H 1 = fun z => A r₀ (g (A r₀⁻¹ z)) := funext fun z => by
      simp [H, S, Real.smoothTransition.one]
    suffices IsSquareIsotopic P (H 0) (H 1) by rwa [e0, e1] at this
    refine isSquareIsotopic_of_supported_family h.mem_side (H := H)
      (Hi := fun s z => A (S s) (E.symm (A (S s)⁻¹ z))) ?_
      (fun s => ((hA _).comp (hgi.comp (hA _))).differentiable (by simp)) (fun s z => ?_)
      (fun s z => ?_)
      (K := (fun q : ℝ × (ℝ × ℝ) => A q.1 q.2) '' Icc (0 : ℝ) 1 ×ˢ K)
      ((isCompact_Icc.prod hK).image contDiff_squareHomothety.continuous) ?_ fun s z hz => ?_
    · exact contDiff_squareHomothety.comp ((hSc.comp contDiff_fst).prodMk
        (hg.comp (contDiff_squareHomothety.comp
          (((hSc.comp contDiff_fst).inv fun q => (hS q.1).1.ne').prodMk contDiff_snd))))
    · simp only [H, A]
      rw [squareHomothety_squareHomothety (inv_mul_cancel₀ (hS s).1.ne'),
        show g _ = E _ from rfl, E.symm_apply_apply,
        squareHomothety_squareHomothety (mul_inv_cancel₀ (hS s).1.ne')]
    · simp only [H, A]
      rw [squareHomothety_squareHomothety (inv_mul_cancel₀ (hS s).1.ne'),
        show g (E.symm _) = _ from E.apply_symm_apply _,
        squareHomothety_squareHomothety (mul_inv_cancel₀ (hS s).1.ne')]
    · rintro _ ⟨⟨r, z⟩, ⟨hr, hz⟩, rfl⟩
      exact convex_paramSquare.interior.add_smul_sub_mem center_mem_interior (hKi hz) hr
    · have hk : A (S s)⁻¹ z ∉ K := fun hk => hz ⟨(S s, _), ⟨⟨(hS s).1.le, (hS s).2⟩, hk⟩,
        squareHomothety_squareHomothety (mul_inv_cancel₀ (hS s).1.ne') z⟩
      simp only [H, A]
      rw [hgK _ hk, squareHomothety_squareHomothety (mul_inv_cancel₀ (hS s).1.ne')]
  -- Smale's isotopy shrunk
  have smale : IsSquareIsotopic P id (fun z => A r₀ (g (A r₀⁻¹ z))) := by
    let H : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z => A r₀ (J (G s (J.symm (A r₀⁻¹ z))))
    have e0 : H 0 = id := funext fun z => by
      simp [H, hG0, A, squareHomothety_squareHomothety (mul_inv_cancel₀ hr0.ne')]
    have e1 : H 1 = fun z => A r₀ (g (A r₀⁻¹ z)) := funext fun z => by simp [H, hG1]
    suffices IsSquareIsotopic P (H 0) (H 1) by rwa [e0, e1] at this
    refine isSquareIsotopic_of_supported_family h.mem_side (H := H)
      (Hi := fun s z => A r₀ (J (Gi s (J.symm (A r₀⁻¹ z))))) ?_
      (fun s => ((hA _).comp (J.contDiff.comp ((hGi.comp (contDiff_const.prodMk contDiff_id)).comp
        (J.symm.contDiff.comp (hA _))))).differentiable (by simp)) (fun s z => ?_) (fun s z => ?_)
      (K := A r₀ '' (J '' L)) ((hL.image J.continuous).image (hA _).continuous) ?_ fun s z hz => ?_
    · exact (hA _).comp (J.contDiff.comp (hG.comp (contDiff_fst.prodMk
        (J.symm.contDiff.comp ((hA _).comp contDiff_snd)))))
    · simp [H, A, hGiG, squareHomothety_squareHomothety (inv_mul_cancel₀ hr0.ne'),
        squareHomothety_squareHomothety (mul_inv_cancel₀ hr0.ne')]
    · simp [H, A, hGGi, squareHomothety_squareHomothety (inv_mul_cancel₀ hr0.ne'),
        squareHomothety_squareHomothety (mul_inv_cancel₀ hr0.ne')]
    · rintro _ ⟨w, hw, rfl⟩
      refine mem_interior_of_norm_sub_lt ?_
      have := hRL hw
      rw [Metric.mem_ball, dist_eq_norm] at this
      simp only [A, squareHomothety, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr0]
      calc r₀ * ‖w - _‖ ≤ r₀ * R := mul_le_mul_of_nonneg_left this.le hr0.le
        _ < 1 / 2 := by
          rw [hr₀, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) two_pos]
          linarith
    · have hk : J.symm (A r₀⁻¹ z) ∉ L := fun hk => hz ⟨A r₀⁻¹ z, ⟨_, hk, J.apply_symm_apply _⟩,
        squareHomothety_squareHomothety (mul_inv_cancel₀ hr0.ne') z⟩
      simp only [H, A]
      rw [hGL s _ hk, J.apply_symm_apply, squareHomothety_squareHomothety (mul_inv_cancel₀ hr0.ne')]
  have hgd : IsSquareDiffeo P g :=
    { smooth := hg
      bijOn := h.bijOn.congr fun p hp => (hgτ p hp).symm
      injective_fderiv := fun p _ => (hloc p).2
      fixed := fun p hp => hgK p fun hk => by
        have := h.fixed hp
        rcases hp with hp | hp
        · exact absurd (hKi hk) (by
            rw [interior_paramSquare, mem_prod]; rcases hp with rfl | rfl | rfl | rfl <;> simp)
        · obtain ⟨-, e | e⟩ := h.mem_side p hp <;>
            exact absurd (hKi hk) (by rw [interior_paramSquare, mem_prod]; simp [e])
      mem_side := h.mem_side
      axis := fun p hp => by
        have hn : p ∉ K := fun hk => by
          have := hKi hk
          rw [interior_paramSquare, mem_prod] at this
          obtain ⟨-, e | e⟩ := h.mem_side p hp <;> simp [e] at this
        have he : g =ᶠ[𝓝 p] id := eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hn) hgK
        exact ⟨1, one_pos, by rw [he.fderiv_eq, fderiv_id]; rfl⟩ }
  have hτg : IsSquareIsotopic P τ g :=
    .rel _ _ ⟨fun _ => g, hg.comp contDiff_snd, fun _ => hgd, fun p hp => hgτ p hp,
      eqOn_refl _ _⟩
  exact (hτg.trans shrink).trans (Relation.EqvGen.symm _ _ smale)

/-- **A change of parameter of the square is isotopic to the identity.** -/
theorem isSquareIsotopic_id {ρ : ℝ × ℝ → ℝ × ℝ} (h : IsSquareDiffeo P ρ) :
    IsSquareIsotopic P ρ id := by
  obtain ⟨σ, hσ, hσd, hσf⟩ := h.exists_fixing_boundary
  obtain ⟨τ, ε, hε, hτ, hτd, hτf⟩ := hσd.exists_fixing_collar hσf
  exact (hσ.trans hτ).trans (hτd.isSquareIsotopic_id_of_collar hε hτf)

end IsSquareDiffeo

end Canon

end
