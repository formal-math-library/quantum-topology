import Canon.Other.Proofs.Lemmas.Analysis.IntervalReparamGerms
import Canon.Other.Proofs.Lemmas.Manifold.SliceNormalForm.EndStraightening
import Canon.Other.Proofs.Lemmas.Manifold.SliceNormalForm.Square

/-!
# Straight ends of arcs in the slice

Finitely many arcs of the slice that end on round parts of the frontier, crossing them, or at the
horizontal sides of a standard square, not horizontally, are brought by one slice motion to run,
up to their parameters, at given velocities along straight lines near all their ends; the square
is kept with its corners and the ends.

## Main results

* `Canon.exists_straightEnds`
-/

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem sliceMap_comp {D : Set E3} {g h : E3 → E3} (hh : IsSliceMotion D h) (q : ℂ) :
    sliceMap (g ∘ h) q = sliceMap g (sliceMap h q) := by
  show sliceCoord (g (h _)) = sliceCoord (g (slicePoint (sliceMap h q)))
  rw [hh.slicePoint_sliceMap]

theorem mem_sliceSquare_image {z₀ q : ℂ} {ε : ℝ} (hε : 0 < ε) :
    q ∈ sliceSquare z₀ ε '' Icc 0 1 ↔
      (z₀.re ≤ q.re ∧ q.re ≤ z₀.re + ε) ∧ z₀.im ≤ q.im ∧ q.im ≤ z₀.im + ε := by
  constructor
  · rintro ⟨p, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
    simp [sliceSquare]
    refine ⟨⟨by positivity, ?_⟩, by positivity, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨((q.re - z₀.re) / ε, (q.im - z₀.im) / ε), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) hε.le
    · exact div_nonneg (by linarith) hε.le
    · exact (div_le_one hε).2 (by linarith)
    · exact (div_le_one hε).2 (by linarith)
    · refine Complex.ext ?_ ?_ <;> simp [sliceSquare] <;> field_simp <;> ring

/-- A standard square is convex. -/
theorem convex_sliceSquare_image {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε) :
    Convex ℝ (sliceSquare z₀ ε '' Icc 0 1) := by
  rw [show sliceSquare z₀ ε '' Icc 0 1 =
      (Complex.reCLM ⁻¹' Icc z₀.re (z₀.re + ε)) ∩ (Complex.imCLM ⁻¹' Icc z₀.im (z₀.im + ε)) by
    ext q
    rw [mem_sliceSquare_image hε]
    simp]
  exact ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)

variable {D : Set E3} {U : Set ℂ} {ι : Type*} [Finite ι]

/-- Arcs of the slice that end on round parts of the frontier, crossing them, or at the horizontal
sides of a standard square, not horizontally, are straightened near their ends by a slice motion
that keeps the square, its corners and the ends and moves nothing at a distance `δ` from them. -/
theorem exists_straightEnds (hD : IsClosed D) (hU : IsOpen U)
    (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im) {γ : ι → ℝ → ℂ}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hinj : InjOn (fun p : ι × ℝ ↦ γ p.1 p.2) {p | p.2 ∈ Icc 0 1}) {z₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsq : MapsTo (sliceSquare z₀ ε) (Icc 0 1) U) {v : ι → Fin 2 → ℂ}
    (hend : ∀ i (b : Fin 2), (γ i b ∉ U ∧ 0 < (γ i b).im ∧ ∃ (c a : ℝ), ∃ r > 0,
        frontier D ∩ ball (slicePoint (γ i b)) r ⊆
          sphere (slicePoint (c : ℂ)) ‖γ i b - c‖ ∧
        v i b = a • (γ i b - c) ∧ 0 < a * (deriv (γ i) b * conj (γ i b - c)).re) ∨
      ((∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ ({0, 1} : Set ℝ), γ i b = sliceSquare z₀ ε (x, y)) ∧
        (v i b).re = 0 ∧ 0 < (v i b).im * (deriv (γ i) b).im)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : E3 → E3, IsSliceMotion D h ∧ (∀ i (b : Fin 2), sliceMap h (γ i b) = γ i b) ∧
      (∀ q, (∀ i (b : Fin 2), δ ≤ dist q (γ i b)) → sliceMap h q = q) ∧
      (∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ BijOn ρ (Icc 0 1) (Icc 0 1) ∧
        EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪
          {p | ∃ i, ∃ b : Fin 2, sliceSquare z₀ ε p = γ i b}) ∧
        ∀ p, sliceMap h (sliceSquare z₀ ε p) = sliceSquare z₀ ε (ρ p)) ∧
      ∃ L > 0, ∃ r : ι → IntervalReparam, ∀ i (b : Fin 2) (t : ℝ), |t - b| ≤ L →
        sliceMap h (γ i ((r i).toFun t)) = γ i b + (t - b) • v i b := by
  classical
  set A : ι × Fin 2 → ℂ := fun e ↦ γ e.1 ((e.2 : ℕ) : ℝ)
  set S := sliceSquare z₀ ε '' Icc 0 1
  have hAinj : Injective A := fun e e' h ↦ by
    have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b ↦ by fin_cases b <;> simp
    have h' := hinj (x₁ := (e.1, ((e.2 : ℕ) : ℝ))) (hb _)
      (x₂ := (e'.1, ((e'.2 : ℕ) : ℝ))) (hb _) h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h'
    exact Prod.ext h'.1 (Fin.ext h'.2)
  have hS : IsCompact S := isCompact_Icc.image (contDiff_sliceSquare z₀ ε).continuous
  set Corners : Set ℂ := sliceSquare z₀ ε '' {(0, 0), (1, 0), (0, 1), (1, 1)}
  -- one motion at each end
  have hloc : ∀ e : ι × Fin 2, ∃ ρ > 0, ρ ≤ δ ∧ (∀ e' ≠ e, 2 * ρ ≤ dist (A e) (A e')) ∧
      Disjoint (ball (A e) ρ) Corners ∧ ∃ h : E3 → E3, IsSliceMotion D h ∧
        (∀ q ∉ ball (A e) ρ, sliceMap h q = q) ∧ sliceMap h (A e) = A e ∧
        sliceMap h '' S = S ∧ ∃ φ : ℝ → ℝ, (∀ᶠ t in 𝓝 ((e.2 : ℕ) : ℝ), ContDiffAt ℝ ∞ φ t) ∧
          φ ((e.2 : ℕ) : ℝ) = 0 ∧ 0 < deriv φ ((e.2 : ℕ) : ℝ) ∧
          ∀ᶠ t in 𝓝 ((e.2 : ℕ) : ℝ),
            sliceMap h (γ e.1 t) = A e + φ t • v e.1 e.2 := by
    intro e
    have hev₀ : ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ ≤ δ ∧ ∀ e' ≠ e, 2 * ρ ≤ dist (A e) (A e') := by
      refine (eventually_le_nhds hδ).and (eventually_all.2 fun e' ↦ ?_)
      by_cases he : e' = e
      · exact .of_forall fun ρ h ↦ absurd he h
      · have : 0 < dist (A e) (A e') / 2 := half_pos (dist_pos.2 (hAinj.ne (Ne.symm he)))
        exact (eventually_le_nhds this).mono fun ρ h _ ↦ by linarith
    rcases hend e.1 e.2 with ⟨hAU, him, c, a, r, hr, hsph, hva, hd⟩ | ⟨⟨x, hx, y, hy, hA⟩, hv, hd⟩
    · have hAS : A e ∉ S := fun ⟨p, hp, hpA⟩ ↦ hAU (by
        show A e ∈ U
        exact hpA ▸ hsq hp)
      obtain ⟨s, hs, hsS⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl _ hAS
      obtain ⟨ρ, ⟨⟨hρδ, hρe⟩, hρr, hρs⟩, hρ⟩ := (((hev₀.and
        ((eventually_le_nhds hr).and (eventually_le_nhds hs))).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      have hballS : ball (A e) ρ ⊆ Sᶜ := (ball_subset_ball hρs).trans hsS
      obtain ⟨h, hh, hout, hhA, hφ⟩ := exists_straighten_sphereEnd hD (hγ e.1) him hρ
        ((inter_subset_inter_right _ (ball_subset_ball hρr)).trans hsph) hva hd
      refine ⟨ρ, hρ, hρδ, hρe, disjoint_left.2 fun q hq hC ↦ hballS hq ?_, h, hh, hout, hhA,
        ?_, hφ⟩
      · refine image_mono ?_ hC
        simp [insert_subset_iff, Prod.le_def]
      · exact (image_congr fun q hq ↦ hout q fun hb ↦ hballS hb hq).trans (image_id' S)
    · have hAU : A e ∈ U := by
        show γ e.1 ((e.2 : ℕ) : ℝ) ∈ U
        rw [hA]
        refine hsq ⟨⟨hx.1.le, ?_⟩, hx.2.le, ?_⟩ <;> rcases hy with rfl | rfl <;> simp
      obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hAU)
      obtain ⟨ρ, ⟨⟨hρδ, hρe⟩, hρs, hρx, hρx'⟩, hρ⟩ := (((hev₀.and ((eventually_le_nhds hs).and
        ((eventually_le_nhds (mul_pos hε hx.1)).and
          (eventually_le_nhds (mul_pos hε (sub_pos.2 hx.2)))))).filter_mono
            nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      obtain ⟨h, hh, hout, hhA, hbij, hheight, hφ⟩ := exists_straighten_port hD hUD (hγ e.1)
        (b := ((e.2 : ℕ) : ℝ)) hρ ((closedBall_subset_closedBall hρs).trans hsU) hv hd
      have hre : ∀ q ∈ ball (A e) ρ, z₀.re < q.re ∧ q.re < z₀.re + ε := fun q hq ↦ by
        rw [mem_ball, dist_eq_norm] at hq
        have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hq)
        have h2 : (A e).re = z₀.re + ε * x := by
          show (γ e.1 ((e.2 : ℕ) : ℝ)).re = _
          rw [hA]; simp [sliceSquare]
        simp only [Complex.sub_re, h2] at h1
        constructor <;> linarith [h1.1, h1.2]
      refine ⟨ρ, hρ, hρδ, hρe, disjoint_left.2 fun q hq hC ↦ ?_, h, hh, hout, hhA, ?_, hφ⟩
      · obtain ⟨h1, h2⟩ := hre q hq
        rcases hC with ⟨p, (rfl | rfl | rfl | rfl), rfl⟩ <;> simp [sliceSquare] at h1 h2
      · have hball : ∀ q, q ∈ ball (A e) ρ ↔ sliceMap h q ∈ ball (A e) ρ := fun q ↦ by
          refine ⟨fun hq ↦ by_contra fun hn ↦ hn ?_, fun hq ↦ by_contra fun hn ↦ hn ?_⟩
          · rwa [hbij.1 (hout _ hn)]
          · rwa [← hout _ hn]
        have hiff : ∀ q, q ∈ S ↔ sliceMap h q ∈ S := fun q ↦ by
          by_cases hq : q ∈ ball (A e) ρ
          · obtain ⟨a1, a2⟩ := hre q hq
            obtain ⟨b1, b2⟩ := hre _ ((hball q).1 hq)
            simp only [S, mem_sliceSquare_image hε, hheight]
            simp only [a1.le, a2.le, b1.le, b2.le]
          · rw [hout q hq]
        ext q
        refine ⟨fun ⟨p, hp, hpq⟩ ↦ hpq ▸ (hiff p).1 hp, fun hq ↦ ?_⟩
        obtain ⟨p, rfl⟩ := hbij.2 q
        exact ⟨p, (hiff p).2 hq, rfl⟩
  choose ρ hρ hρδ hρe hρC m hm hmout hmA hmS φ hφs hφ0 hφd hφline using hloc
  have hsep : ∀ e e', e' ≠ e → ∀ q ∈ ball (A e) (ρ e), q ∉ ball (A e') (ρ e') :=
    fun e e' he q hq hq' ↦ by
      have h1 := hρe e e' he
      have h2 := hρe e' e (Ne.symm he)
      rw [mem_ball] at hq hq'
      rw [dist_comm (A e') (A e)] at h2
      linarith [dist_triangle_left (A e) (A e') q]
  -- their composite
  have key : ∀ s : Finset (ι × Fin 2), ∃ h : E3 → E3, IsSliceMotion D h ∧
      (∀ q, (∀ e ∈ s, q ∉ ball (A e) (ρ e)) → sliceMap h q = q) ∧
      (∀ e, sliceMap h (A e) = A e) ∧ sliceMap h '' S = S ∧
      ∀ e ∈ s, ∀ᶠ t in 𝓝 ((e.2 : ℕ) : ℝ),
        sliceMap h (γ e.1 t) = A e + φ e t • v e.1 e.2 := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
      have hid : IsSliceMotion D id := ⟨⟨.id, image_id D, fun _ _ ↦ rfl⟩, fun q ↦ by simp,
        fun q ↦ by
          rw [show sliceMap id = id from funext fun q ↦ sliceCoord_slicePoint q, fderiv_id]
          simp [ContinuousLinearMap.det]⟩
      have he : sliceMap id = id := funext fun q ↦ sliceCoord_slicePoint q
      exact ⟨id, hid, fun q _ ↦ congrFun he q, fun e ↦ congrFun he _, by rw [he, image_id],
        by simp⟩
    | insert e s he ih =>
      obtain ⟨h, hh, hout, hA, hS', hline⟩ := ih
      have hcomp : ∀ q, sliceMap (m e ∘ h) q = sliceMap (m e) (sliceMap h q) := sliceMap_comp hh
      refine ⟨m e ∘ h, (hm e).comp hh, fun q hq ↦ ?_, fun e' ↦ ?_, ?_, fun e' he' ↦ ?_⟩
      · rw [hcomp, hout q fun a ha ↦ hq a (Finset.mem_insert_of_mem ha),
          hmout e q (hq e (Finset.mem_insert_self _ _))]
      · rw [hcomp, hA]
        rcases eq_or_ne e' e with rfl | hne
        · exact hmA e'
        · exact hmout e _ (hsep e' e (Ne.symm hne) _ (mem_ball_self (hρ e')))
      · rw [show sliceMap (m e ∘ h) = sliceMap (m e) ∘ sliceMap h from funext hcomp,
          image_comp, hS', hmS]
      · rcases Finset.mem_insert.1 he' with rfl | he''
        · filter_upwards [hφline e', ((hγ e'.1).continuous.continuousAt).eventually_mem
            (ball_mem_nhds (A e') (hρ e'))] with t ht htb
          rw [hcomp, hout _ fun a ha ↦ hsep e' a (fun h ↦ he (h ▸ ha)) _ htb, ht]
        · have hc : Tendsto (fun t ↦ sliceMap h (γ e'.1 t)) (𝓝 ((e'.2 : ℕ) : ℝ)) (𝓝 (A e')) :=
            ((hh.contDiff_sliceMap.continuous.comp (hγ e'.1).continuous).tendsto' _ _ (hA e'))
          filter_upwards [hline e' he'',
            hc.eventually_mem (ball_mem_nhds (A e') (hρ e'))] with t ht htb
          rw [hcomp, hmout e _ (hsep e' e (fun h ↦ he (h ▸ he'')) _ htb), ht]
  have := Fintype.ofFinite (ι × Fin 2)
  obtain ⟨h, hh, hout, hA, hS', hline⟩ := key Finset.univ
  have hcorner : ∀ q ∈ Corners, sliceMap h q = q := fun q hq ↦
    hout q fun e _ hb ↦ disjoint_left.1 (hρC e) hb hq
  refine ⟨h, hh, fun i b ↦ hA (i, b), fun q hq ↦ hout q fun e _ hb ↦
    (not_lt.2 (hq e.1 e.2)) ((mem_ball.1 hb).trans_le (hρδ e)), ?_, ?_⟩
  · -- the change of parameter of the square
    set back : ℂ → ℝ × ℝ := fun q ↦ ((q.re - z₀.re) / ε, (q.im - z₀.im) / ε)
    have hback : ∀ q, sliceSquare z₀ ε (back q) = q := fun q ↦ by
      refine Complex.ext ?_ ?_ <;> simp [sliceSquare, back] <;> field_simp <;> ring
    have hback' : ∀ p, back (sliceSquare z₀ ε p) = p := fun p ↦ by
      refine Prod.ext ?_ ?_ <;> simp [sliceSquare, back, hε.ne']
    have hinjS : Injective (sliceSquare z₀ ε) := LeftInverse.injective hback'
    have hstd := contDiff_sliceSquare z₀ ε
    refine ⟨back ∘ sliceMap h ∘ sliceSquare z₀ ε, ?_, ⟨fun p hp ↦ ?_, ?_, fun p hp ↦ ?_⟩,
      fun p hp ↦ ?_, fun p ↦ (hback _).symm⟩
    · exact (((Complex.reCLM.contDiff.sub contDiff_const).div_const _).prodMk
        ((Complex.imCLM.contDiff.sub contDiff_const).div_const _)).comp
        (hh.contDiff_sliceMap.comp hstd)
    · obtain ⟨p', hp', he⟩ := hS'.subset ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      show back (sliceMap h (sliceSquare z₀ ε p)) ∈ _
      rwa [← he, hback']
    · exact fun p _ q _ hpq ↦ hinjS (hh.injective_sliceMap
        (LeftInverse.injective hback (hpq : back _ = back _)))
    · obtain ⟨_, ⟨p', hp', rfl⟩, he⟩ := hS'.superset ⟨p, hp, rfl⟩
      exact ⟨p', hp', by show back (sliceMap h (sliceSquare z₀ ε p')) = p; rw [he, hback']⟩
    · show back (sliceMap h (sliceSquare z₀ ε p)) = p
      rcases hp with hp | ⟨i, b, hp⟩
      · rw [hcorner _ ⟨p, hp, rfl⟩, hback']
      · rw [hp, hA (i, b), show A (i, b) = sliceSquare z₀ ε p from hp.symm, hback']
  · -- the parameters of the arcs
    choose r hr using fun i ↦ exists_intervalReparam_germs (φ := fun b ↦ φ (i, b))
      (fun b ↦ hφs (i, b)) (fun b ↦ hφ0 (i, b)) fun b ↦ hφd (i, b)
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ e : ι × Fin 2,
        sliceMap h (γ e.1 ((r e.1).toFun (u + ((e.2 : ℕ) : ℝ)))) = A e + u • v e.1 e.2 := by
      refine eventually_all.2 fun e ↦ ?_
      have hrb : (r e.1).toFun ((e.2 : ℕ) : ℝ) = ((e.2 : ℕ) : ℝ) := by
        obtain ⟨i, b⟩ := e
        fin_cases b
        · simpa using (r i).map_zero
        · simpa using (r i).map_one
      have hu : Tendsto (fun u : ℝ ↦ u + ((e.2 : ℕ) : ℝ)) (𝓝 0) (𝓝 ((e.2 : ℕ) : ℝ)) :=
        (continuous_id.add continuous_const).tendsto' _ _ (zero_add _)
      filter_upwards [hu.eventually (hr e.1 e.2),
        (((r e.1).smooth.continuous.tendsto' _ _ hrb).comp hu).eventually
          (hline e (Finset.mem_univ _))] with u h1 h2
      simp only [comp_apply] at h2
      rw [h2, h1, add_sub_cancel_right]
    obtain ⟨L, hL, hL'⟩ := nhds_basis_closedBall.eventually_iff.1 hev
    refine ⟨L, hL, r, fun i b t ht ↦ ?_⟩
    have := hL' (show t - ((b : ℕ) : ℝ) ∈ closedBall (0 : ℝ) L by
      rwa [mem_closedBall, Real.dist_0_eq_abs]) (i, b)
    rwa [sub_add_cancel] at this

end Canon

end
