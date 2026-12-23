import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.LevelFlow

/-!
# Coordinates about the filled sutures

Two flows, one along the band and one across the edge, project a neighbourhood of the filled
sutures smoothly on them; with the height and the suture function the projection gives coordinates.

## Main definitions

* `Canon.Sutured.Piece.IsFilledTube`

## Main results

* `Canon.Sutured.Piece.exists_filledTube`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The open set `V` about the filled sutures is their product with the square of side `2 ε` by
the projection `π`, the height and the suture function; `e` is the inverse. -/
structure IsFilledTube (P : Piece N) (π : N → N) (e : N → ℝ × ℝ → N) (ε : ℝ) (V : Set N) :
    Prop where
  pos : 0 < ε
  isOpen : IsOpen V
  filled_subset : P.filled ⊆ V
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ π
  mapsTo : MapsTo π V P.filled
  apply_filled : ∀ p ∈ P.filled, π p = p
  continuous_inv : Continuous (uncurry e)
  inv_apply : ∀ y ∈ V, e (π y) (P.height y, P.sign y) = y
  apply_inv : ∀ p ∈ P.filled, ∀ c : ℝ × ℝ, ‖c‖ < ε →
    e p c ∈ V ∧ P.height (e p c) = c.1 ∧ P.sign (e p c) = c.2 ∧ π (e p c) = p
  lt_of_mem : ∀ y ∈ V, ‖(P.height y, P.sign y)‖ < ε
  exists_vector : ∀ y ∈ V, ∀ c : ℝ × ℝ, ∃ u : TangentSpace (𝓡 3) y,
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y u = c.1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y u = c.2 ∧
      mfderiv (𝓡 3) (𝓡 3) π y u = 0
  mfderiv_apply : ∀ p ∈ P.filled, ∀ v : EuclideanSpace ℝ (Fin 3),
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height p v = (0 : ℝ) → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign p v = (0 : ℝ) →
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) π p v) = v

variable [IsManifold (𝓡 3) ∞ N]

/-- A flow for a time that is stationary along a vector keeps the vector. -/
private theorem mfderiv_flow_time {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsFlowOf Φ X) {A : N → N} {w : N → ℝ} {p : N}
    (hA : MDifferentiableAt (𝓡 3) (𝓡 3) A p) (hAp : A p = p)
    (hw : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) w p) (hwp : w p = 0) {v : EuclideanSpace ℝ (Fin 3)}
    (hAv : (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) A p v) = v)
    (hwv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w p v = (0 : ℝ)) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) (fun y => Φ (w y) (A y)) p v) = v := by
  let F : ℝ × N → N := fun q => Φ q.1 q.2
  let M : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) F (0, p)
  have hF : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) F (0, p) M :=
    (hΦ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  -- at time zero the flow is the identity
  have hM : ∀ z, M ((0 : ℝ), z) = z := fun z => by
    have h := hF.comp p ((hasMFDerivAt_const (I := 𝓡 3) (0 : ℝ) p).prodMk
      (hasMFDerivAt_id (I := 𝓡 3) p))
    have he : F ∘ Prod.mk (0 : ℝ) = id := funext hΦ.map_zero
    rw [he] at h
    exact DFunLike.congr_fun (hasMFDerivAt_unique h (hasMFDerivAt_id p)) z
  have hcomp := HasMFDerivAt.comp (f := fun y => (w y, A y)) p
    (show HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) F (w p, A p) M by rw [hwp, hAp]; exact hF)
    (hw.hasMFDerivAt.prodMk hA.hasMFDerivAt)
  rw [show (fun y => Φ (w y) (A y)) = F ∘ fun y => (w y, A y) from rfl, hcomp.mfderiv]
  show M ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) w p v),
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) A p v)) = v
  rw [hwv, hAv]
  exact hM v

variable [T2Space N] [SigmaCompactSpace N] (P : Piece N)

/-- The filled sutures have such coordinates. -/
theorem exists_filledTube : ∃ π e ε V, P.IsFilledTube π e ε V := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.sign := P.contMDiff_sign
  have hK : IsCompact P.filled := P.isCompact_sutures.of_isClosed_subset P.isClosed_filled
    P.filled_subset
  have hmd : ∀ {f : N → ℝ} (x : N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun x hf => hf.mdifferentiableAt (by simp)
  have htr : ∀ x ∈ P.filled,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) x) := fun x hx =>
    P.transverse x (P.filled_subset hx).1 (by simp [(P.filled_subset hx).2])
  have htr' : ∀ x ∈ P.filled,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.sign y, P.height y)) x) := fun x hx =>
    surjective_mfderiv_swap_pair (hmd x hs) (hmd x hh) (htr x hx)
  obtain ⟨Φ, X, VΦ, hΦ, hVΦ, hKΦ, hΦs, hΦh⟩ := exists_crossing_flow hs hh hK isClosed_univ
    (fun x hx => mfderiv_ne_zero_of_surjective_pair (hmd x hh) (hmd x hs) (htr x hx))
    fun x hx => htr' x hx.1
  obtain ⟨WΦ, εΦ, hWΦ, hKWΦ, hεΦ, hlinΦ⟩ := exists_radius_flow hΦ hs hK hVΦ hKΦ hΦs
  obtain ⟨Ψ, Y, VΨ, hΨ, hVΨ, hKΨ, hΨh, hΨs⟩ := exists_crossing_flow hh hs hK isClosed_univ
    (fun x hx => mfderiv_ne_zero_of_surjective_pair (hmd x hs) (hmd x hh) (htr' x hx))
    fun x hx => htr x hx.1
  obtain ⟨WΨ, εΨ, hWΨ, hKWΨ, hεΨ, hlinΨ⟩ := exists_radius_flow hΨ hh hK hVΨ hKΨ hΨh
  have moveΦ : ∀ z ∈ WΦ, ∀ t, |t| ≤ εΦ →
      P.sign (Φ t z) = P.sign z + t ∧ P.height (Φ t z) = P.height z := fun z hz t ht => by
    refine ⟨(hlinΦ z hz t ht).2, ?_⟩
    simpa using hΦ.apply_eq_add_mul hh (c := 0) fun r hr =>
      hΦh _ (hlinΦ z hz r ((abs_le_abs_of_mem_uIcc_zero hr).trans ht)).1 (mem_univ _)
  have moveΨ : ∀ z ∈ WΨ, ∀ t, |t| ≤ εΨ →
      P.height (Ψ t z) = P.height z + t ∧ P.sign (Ψ t z) = P.sign z := fun z hz t ht => by
    refine ⟨(hlinΨ z hz t ht).2, ?_⟩
    simpa using hΨ.apply_eq_add_mul hs (c := 0) fun r hr =>
      hΨs _ (hlinΨ z hz r ((abs_le_abs_of_mem_uIcc_zero hr).trans ht)).1 (mem_univ _)
  let A : N → N := fun y => Ψ (-P.height y) y
  let π : N → N := fun y => Φ (-P.sign y) (A y)
  let e : N → ℝ × ℝ → N := fun p c => Ψ c.1 (Φ c.2 p)
  have hA : ContMDiff (𝓡 3) (𝓡 3) ∞ A :=
    hΨ.contMDiff.comp (hh.neg.prodMk contMDiff_id)
  have hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π := hΦ.contMDiff.comp (hs.neg.prodMk hA)
  have hec : Continuous (uncurry e) := hΨ.contMDiff.continuous.comp (continuous_snd.fst.prodMk
    (hΦ.contMDiff.continuous.comp (continuous_snd.snd.prodMk continuous_fst)))
  set U : Set N := WΨ ∩ A ⁻¹' WΦ ∩ π ⁻¹' (P.sutures \ P.filled)ᶜ
  have hU : IsOpen U := (hWΨ.inter (hWΦ.preimage hA.continuous)).inter
    ((P.isCurve_sutures_diff_filled.isClosed.isOpen_compl).preimage hπ.continuous)
  have hA0 : ∀ p ∈ P.filled, A p = p := fun p hp => by
    simp [A, show P.height p = 0 from (P.filled_subset hp).1, hΨ.map_zero]
  have hπ0 : ∀ p ∈ P.filled, π p = p := fun p hp => by
    simp only [π, hA0 p hp, show P.sign p = 0 from (P.filled_subset hp).2, neg_zero, hΦ.map_zero]
  have hKU : P.filled ⊆ U := fun p hp => ⟨⟨hKWΨ hp, by rw [mem_preimage, hA0 p hp]; exact hKWΦ hp⟩,
    by rw [mem_preimage, hπ0 p hp]; exact fun h => h.2 hp⟩
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (P := fun c p => e p c ∈ U ∧ Φ c.2 p ∈ WΨ)
      (x₀ := ((0 : ℝ), (0 : ℝ))) fun p hp => by
      refine ((hec.comp continuous_swap).tendsto (((0 : ℝ), (0 : ℝ)), p)).eventually_mem
        (hU.mem_nhds (by simpa [e, hΨ.map_zero, hΦ.map_zero] using hKU hp)) |>.and ?_
      exact ((hΦ.contMDiff.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)).tendsto (((0 : ℝ), (0 : ℝ)), p)).eventually_mem
          (hWΨ.mem_nhds (by simpa [hΦ.map_zero] using hKWΨ hp)))
  set ε := min ρ (min εΦ εΨ) with hεdef
  have hε : 0 < ε := lt_min hρ (lt_min hεΦ hεΨ)
  have hle : ∀ {c : ℝ × ℝ}, ‖c‖ < ε → ‖c‖ < ρ ∧ |c.1| ≤ εΨ ∧ |c.2| ≤ εΦ := fun {c} hc => by
    have h := lt_min_iff.1 hc
    have h' := lt_min_iff.1 h.2
    exact ⟨h.1, ((norm_fst_le c).trans_lt h'.2).le, ((norm_snd_le c).trans_lt h'.1).le⟩
  set V : Set N := U ∩ {y | ‖(P.height y, P.sign y)‖ < ε}
  have hV : IsOpen V := hU.inter (isOpen_lt (P.continuous_height.prodMk P.continuous_sign).norm
    continuous_const)
  -- a point of the square over a filled point
  have hto : ∀ p ∈ P.filled, ∀ c : ℝ × ℝ, ‖c‖ < ε →
      e p c ∈ V ∧ P.height (e p c) = c.1 ∧ P.sign (e p c) = c.2 ∧ π (e p c) = p := by
    intro p hp c hc
    obtain ⟨hρc, h1, h2⟩ := hle hc
    obtain ⟨hU', hWΨ'⟩ := hρP (y := c) (by
      rwa [dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero]) p hp
    obtain ⟨hsΦ, hhΦ⟩ := moveΦ p (hKWΦ hp) c.2 h2
    obtain ⟨hhΨ, hsΨ⟩ := moveΨ _ hWΨ' c.1 h1
    rw [(P.filled_subset hp).2, zero_add] at hsΦ
    rw [hhΦ, (P.filled_subset hp).1, zero_add] at hhΨ
    rw [hsΦ] at hsΨ
    refine ⟨⟨hU', ?_⟩, hhΨ, hsΨ, ?_⟩
    · show ‖(P.height (e p c), P.sign (e p c))‖ < ε
      rwa [show P.height (e p c) = c.1 from hhΨ, show P.sign (e p c) = c.2 from hsΨ]
    · show Φ (-P.sign (e p c)) (Ψ (-P.height (e p c)) (e p c)) = p
      rw [show P.height (e p c) = c.1 from hhΨ, show P.sign (e p c) = c.2 from hsΨ,
        show e p c = Ψ c.1 (Φ c.2 p) from rfl, ← hΨ.map_add, neg_add_cancel, hΨ.map_zero,
        ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
  have hback : ∀ y ∈ V, π y ∈ P.filled ∧ e (π y) (P.height y, P.sign y) = y := fun y hy => by
    obtain ⟨-, h1, h2⟩ := hle hy.2
    obtain ⟨hhA, hsA⟩ := moveΨ y hy.1.1.1 (-P.height y) (by rwa [abs_neg])
    obtain ⟨hsπ, hhπ⟩ := moveΦ _ hy.1.1.2 (-P.sign y) (by rwa [abs_neg])
    refine ⟨not_not.1 fun h => hy.1.2 ⟨⟨?_, ?_⟩, h⟩, ?_⟩
    · show P.height (π y) = 0
      rw [hhπ, hhA, add_neg_cancel]
    · show P.sign (π y) = 0
      rw [hsπ, hsA, add_neg_cancel]
    · show Ψ _ (Φ _ (Φ _ (Ψ _ y))) = y
      rw [← hΦ.map_add, add_neg_cancel, hΦ.map_zero, ← hΨ.map_add, add_neg_cancel, hΨ.map_zero]
  refine ⟨π, e, ε, V, hε, hV, fun p hp => ⟨hKU hp, by
      simpa [(P.filled_subset hp).1, (P.filled_subset hp).2] using hε⟩, hπ,
    fun y hy => (hback y hy).1, hπ0, hec, fun y hy => (hback y hy).2, hto, fun y hy => hy.2,
    fun y hy c => ?_, fun p hp v hvh hvs => ?_⟩
  · -- the velocity of a segment in the square
    obtain ⟨hπy, hey⟩ := hback y hy
    let l : ℝ → ℝ × ℝ := fun t => (P.height y + t * c.1, P.sign y + t * c.2)
    let γ : ℝ → N := fun t => e (π y) (l t)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
      hΨ.contMDiff.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff).prodMk
        (hΦ.contMDiff.comp (((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff).prodMk
          contMDiff_const)))
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖l t‖ < ε :=
      ((by fun_prop : Continuous fun t => ‖l t‖).tendsto 0).eventually_lt_const
        (by simpa [l] using hy.2)
    have hγ0 : γ 0 = y := by simpa [γ, l] using hey
    let Γ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0
    have hγd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 Γ := (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
    have hfun : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ {g : ℝ → ℝ} {d : ℝ},
        HasDerivAt g d 0 → f ∘ γ =ᶠ[𝓝 0] g → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (Γ 1) = d := by
      intro f hf g d hg hev'
      have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f (γ 0) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y) := by
        rw [hγ0]; exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 := ((h1.comp (0 : ℝ) hγd).congr_of_eventuallyEq hev'.symm).hasFDerivAt
      let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y).comp Γ
      have h3 : HasFDerivAt g L 0 := h2
      exact h3.hasDerivAt.unique hg
    refine ⟨Γ 1, hfun hh (g := fun t => P.height y + t * c.1) ?_ ?_,
      hfun hs (g := fun t => P.sign y + t * c.2) ?_ ?_, ?_⟩
    · simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c.1).const_add (P.height y)
    · filter_upwards [hev] with t ht using (hto _ hπy _ ht).2.1
    · simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c.2).const_add (P.sign y)
    · filter_upwards [hev] with t ht using (hto _ hπy _ ht).2.2.1
    · have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) π (γ 0) (mfderiv (𝓡 3) (𝓡 3) π y) := by
        rw [hγ0]; exact (hπ.mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 := (h1.comp (0 : ℝ) hγd).congr_of_eventuallyEq
        (f₁ := fun _ => π y) (hev.mono fun t ht => ((hto _ hπy _ ht).2.2.2).symm)
      exact DFunLike.congr_fun (hasMFDerivAt_unique h2 (hasMFDerivAt_const (π y) 0)) (1 : ℝ)
  · have hneg : ∀ {f : N → ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p v = (0 : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -f y) p v = (0 : ℝ) := fun {f} h => by
      rw [show (fun y => -f y) = -f from rfl, mfderiv_neg]
      show -(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p v) = 0
      rw [h, neg_zero]
    refine mfderiv_flow_time hΦ (hA.mdifferentiableAt (by simp)) (hA0 p hp) (hmd p hs.neg)
      (by simp [(P.filled_subset hp).2]) ?_ (hneg hvs)
    refine mfderiv_flow_time hΨ (A := id) mdifferentiableAt_id rfl (hmd p hh.neg)
      (by simp [(P.filled_subset hp).1]) ?_ (hneg hvh)
    rw [mfderiv_id]
    rfl

end Canon.Sutured.Piece

end
