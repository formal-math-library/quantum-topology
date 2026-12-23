/-
A stretch of a knot moved across a piece of a surface by a diffeomorphism isotopic to the identity.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleDiffeotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandLift
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandMap
import Canon.Topology.IsotopyClasses

/-!
# Moving a stretch of a knot across a surface

Let a stretch of a knot be the image of a curve `L` of the plane under an immersion `ψ`, and let
`c` be a curve which agrees with `L` near the ends. If the segments from `L` to `c` meet the knot
outside the stretch at their feet only, and `ψ` repeats itself on them by translations only, then an isotopy carries
the knot onto the one in which the stretch is replaced by the image of `c`, however the segments
cross one another: the stretch is lifted off the surface to heights which grow along it, slid
along the segments, and lowered again.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_move`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The point a fraction `s` of the way from `L u` to `c u`. -/
def movePoint (L c : ℝ → ℝ × ℝ) (s u : ℝ) : ℝ × ℝ :=
  L u + s • (c u - L u)

/-- The representative of `v` modulo one in `[u₀, u₀ + 1)`. -/
def inWindow (u₀ v : ℝ) : ℝ :=
  v - ⌊v - u₀⌋

/-- The representative lies in the window. -/
theorem inWindow_mem (u₀ v : ℝ) : inWindow u₀ v ∈ Ico u₀ (u₀ + 1) := by
  constructor <;> simp only [inWindow] <;>
    linarith [Int.floor_le (v - u₀), Int.lt_floor_add_one (v - u₀)]

/-- A point of the window represents itself. -/
theorem inWindow_of_mem {u₀ v : ℝ} (h : v ∈ Ico u₀ (u₀ + 1)) : inWindow u₀ v = v := by
  have : ⌊v - u₀⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [inWindow, this]

/-- Integral translates have the same representative. -/
theorem inWindow_add_int (u₀ v : ℝ) (k : ℤ) : inWindow u₀ (v + k) = inWindow u₀ v := by
  simp only [inWindow, show v + k - u₀ = v - u₀ + k by ring, Int.floor_add_intCast, Int.cast_add]
  ring

/-- A periodic function takes the value at the representative. -/
theorem apply_inWindow {β : Type*} {f : ℝ → β} (hf : Periodic f 1) (u₀ v : ℝ) :
    f (inWindow u₀ v) = f v := by
  simpa [inWindow] using hf.sub_int_mul_eq ⌊v - u₀⌋ (x := v)

/-- Two points of a window which differ by an integer are equal. -/
theorem eq_of_eq_add_int {a b : ℝ} {k : ℤ} (hk : b = a + k) (h₁ : b - a < 1) (h₂ : a - b < 1) :
    a = b := by
  have h : ((|k| : ℤ) : ℝ) < 1 := by
    rw [Int.cast_abs, abs_lt]
    constructor <;> linarith
  have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  simp [hk, this]

open Classical in
/-- The knot with the stretch over `O` moved to `s` and lifted to the multiple `h` of `ρ`, on the
window. -/
def movedKnot (γ : ℝ → M) (Φ : (ℝ × ℝ) × ℝ → M) (O : Set ℝ) (L c : ℝ → ℝ × ℝ) (ρ : ℝ → ℝ)
    (u₀ s h v : ℝ) : M :=
  if inWindow u₀ v ∈ O then Φ (movePoint L c s (inWindow u₀ v), h * ρ (inWindow u₀ v))
  else γ (inWindow u₀ v)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The moved knot has period one. -/
theorem movedKnot_add_int (γ : ℝ → M) (Φ : (ℝ × ℝ) × ℝ → M) (O : Set ℝ) (L c : ℝ → ℝ × ℝ)
    (ρ : ℝ → ℝ) (u₀ s h v : ℝ) (k : ℤ) :
    movedKnot γ Φ O L c ρ u₀ s h (v + k) = movedKnot γ Φ O L c ρ u₀ s h v := by
  unfold movedKnot
  rw [inWindow_add_int]

/-- The amount of lifting during the move. -/
def liftTime (τ : ℝ) : ℝ :=
  Real.smoothTransition (3 * τ) * Real.smoothTransition (3 - 3 * τ)

/-- The amount of sliding during the move. -/
def slideTime (τ : ℝ) : ℝ :=
  Real.smoothTransition (3 * τ - 1)

/-- The lift is between zero and one. -/
theorem liftTime_mem (τ : ℝ) : liftTime τ ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- Without lift, nothing or everything has slid. -/
theorem liftTime_pos_or (τ : ℝ) : 0 < liftTime τ ∨ slideTime τ = 0 ∨ slideTime τ = 1 := by
  rcases lt_or_ge 0 τ with h₀ | h₀
  · rcases lt_or_ge τ 1 with h₁ | h₁
    · exact Or.inl (mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
        (Real.smoothTransition.pos_of_pos (by linarith)))
    · exact Or.inr (Or.inr (Real.smoothTransition.one_of_one_le (by linarith)))
  · exact Or.inr (Or.inl (Real.smoothTransition.zero_of_nonpos (by linarith)))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The velocity of the image of a curve is the image of its velocity. -/
theorem curveVelocity_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {Φ : E → M} {k : ℝ → E} {v : E} {u : ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) Φ (k u)) (hk : HasDerivAt k v u) :
    curveVelocity (fun r => Φ (k r)) u = mfderiv 𝓘(ℝ, E) (𝓡 3) Φ (k u) v := by
  have h := (hΦ.hasMFDerivAt.comp u hk.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, E) (𝓡 3) Φ (k u)) (one_smul ℝ v)

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]

/-- **A stretch of a knot is moved along segments of a surface.** -/
theorem exists_isotopic_move (o : Manifold.Orientation (𝓡 3) M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    {ψ : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ U) {u₀ : ℝ} {O N : Set ℝ} (hO : IsOpen O)
    (hNc : IsCompact (closure N)) (hNO : closure N ⊆ O)
    (hOw : O ⊆ Ioo u₀ (u₀ + 1)) {L c : ℝ → ℝ × ℝ} (hL : ContDiffOn ℝ ∞ L O)
    (hc : ContDiffOn ℝ ∞ c O) (hbase : ∀ u ∈ O, ψ (L u) = γ u)
    (hfix : ∀ u ∈ O, u ∉ N → c u = L u)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, movePoint L c s u ∈ U)
    (hcongr : ∀ z ∈ image2 (movePoint L c) (Icc 0 1) O, ∀ w ∈ image2 (movePoint L c) (Icc 0 1) O,
      ψ z = ψ w → (fun y => ψ (y + (w - z))) =ᶠ[𝓝 z] ψ)
    (himm : ∀ z ∈ image2 (movePoint L c) (Icc 0 1) O,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ z))
    (hoff : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ u ∈ N, ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ N →
      ψ (movePoint L c s u) ≠ γ r)
    (hci : InjOn (ψ ∘ c) N) (hc' : ∀ u ∈ O, deriv c u ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ O, f (γ u) = ψ (c u)) ∧ ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f (γ u) = γ u := by
  classical
  set P := movePoint L c
  obtain ⟨J, hJ, hNJ, hJO⟩ := exists_compact_between hNc hO hNO
  have hNJ' : N ⊆ J := subset_closure.trans (hNJ.trans interior_subset)
  have hP : ∀ s : ℝ, ∀ u ∈ O, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => P q.1 q.2) (s, u) := fun s u hu => by
    have hL' := ContDiffAt.comp (f := Prod.snd) (s, u)
      ((hL u hu).contDiffAt (hO.mem_nhds hu)) (contDiffAt_snd (E := ℝ))
    have hc'' := ContDiffAt.comp (f := Prod.snd) (s, u)
      ((hc u hu).contDiffAt (hO.mem_nhds hu)) (contDiffAt_snd (E := ℝ))
    exact hL'.add (contDiffAt_fst.smul (hc''.sub hL'))
  have hPfix : ∀ s u, u ∈ O → u ∉ N → P s u = L u := fun s u hu hu' => by
    simp [P, movePoint, hfix u hu hu']
  set K : Set (ℝ × ℝ) := image2 P (Icc 0 1) J
  have hKS : K ⊆ image2 P (Icc 0 1) O := image2_subset_left hJO
  have hKc : IsCompact K := by
    simp only [K, ← image_prod]
    exact (isCompact_Icc.prod hJ).image_of_continuousOn fun q hq =>
      (hP q.1 q.2 (hJO hq.2)).continuousAt.continuousWithinAt
  have hKU : K ⊆ U := by
    rintro _ ⟨s, hs, u, hu, rfl⟩
    exact hmem s hs u (hJO hu)
  obtain ⟨Φ, hΦ, hΦ0, hΦc, hloc⟩ := exists_lift o hU hψ hKc hKU
    (fun z hz w hw => hcongr z (hKS hz) w (hKS hw)) fun z hz => himm z (hKS hz)
  -- the profile of the lift
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ) (n := ⊤)
    isClosed_closure hNJ
  set ρ : ℝ → ℝ := fun u => χ u * (u - u₀)
  have hρ : ContDiff ℝ ∞ ρ := χ.contMDiff.contDiff.mul (contDiff_id.sub contDiff_const)
  have hρ0 : ∀ u ∉ J, ρ u = 0 := fun u hu => by simp [ρ, hχ0 u hu]
  have hρ1 : ∀ u ∈ closure N, ρ =ᶠ[𝓝 u] fun r => r - u₀ := fun u hu => by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) u hu] with r hr
    simp [ρ, hr]
  set G : ℝ → ℝ → ℝ → M := movedKnot γ Φ O L c ρ u₀
  have hGO : ∀ s h v, inWindow u₀ v ∈ O →
      G s h v = Φ (P s (inWindow u₀ v), h * ρ (inWindow u₀ v)) := fun s h v hv => by
    simp only [G, movedKnot, if_pos hv]
    rfl
  have hGJ : ∀ s h v, inWindow u₀ v ∉ J → G s h v = γ v := fun s h v hv => by
    have hk : γ (inWindow u₀ v) = γ v := by
      simpa [inWindow] using hper.sub_int_mul_eq (⌊v - u₀⌋) (x := v)
    by_cases hvO : inWindow u₀ v ∈ O
    · rw [hGO s h v hvO, hρ0 _ hv, mul_zero, hΦ0, hPfix _ _ hvO fun hN => hv (hNJ' hN),
        hbase _ hvO, hk]
    · simpa [G, movedKnot, if_neg hvO] using hk
  have hnearJ : ∀ v, inWindow u₀ v ∉ J → ∀ᶠ w in 𝓝 v, inWindow u₀ w ∉ J := by
    intro v hv
    set k : ℤ := ⌊v - u₀⌋
    have hv' := inWindow_mem u₀ v
    have hev : ∀ᶠ w : ℝ in 𝓝 v, (w - (k : ℝ) ∈ Ioo (u₀ - 1) (u₀ + 2)) ∧ w - (k : ℝ) ∉ J ∧
        w - (k : ℝ) + 1 ∉ J ∧ w - (k : ℝ) - 1 ∉ J := by
      have hcont : Continuous fun w : ℝ => w - (k : ℝ) := continuous_id.sub continuous_const
      refine (hcont.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)).and
        ((hcont.continuousAt.eventually (hJ.isClosed.isOpen_compl.mem_nhds hv)).and
        (((hcont.add continuous_const).continuousAt.eventually
          (hJ.isClosed.isOpen_compl.mem_nhds ?_)).and
        ((hcont.sub continuous_const).continuousAt.eventually
          (hJ.isClosed.isOpen_compl.mem_nhds ?_))))
      · exact ⟨by simp only [inWindow, k] at hv' ⊢; linarith [hv'.1],
          by simp only [inWindow, k] at hv' ⊢; linarith [hv'.2]⟩
      · intro hm
        have h1 : v - (k : ℝ) + 1 < u₀ + 1 := (hOw (hJO hm)).2
        linarith [show (k : ℝ) ≤ v - u₀ from Int.floor_le _]
      · intro hm
        have h1 : u₀ < v - (k : ℝ) - 1 := (hOw (hJO hm)).1
        linarith [show v - u₀ < (k : ℝ) + 1 from Int.lt_floor_add_one _]
    filter_upwards [hev] with w hw
    obtain ⟨hwI, hw0, hw1, hw2⟩ := hw
    have hw' : inWindow u₀ w = inWindow u₀ (w - k) := by
      simpa [sub_eq_add_neg] using (inWindow_add_int u₀ w (-k)).symm
    rw [hw']
    rcases lt_or_ge (w - k) u₀ with h1 | h1
    · rw [← inWindow_add_int u₀ (w - k) 1, Int.cast_one,
        inWindow_of_mem ⟨by linarith [hwI.1], by linarith⟩]
      exact hw1
    rcases lt_or_ge (w - k) (u₀ + 1) with h2 | h2
    · rwa [inWindow_of_mem ⟨h1, h2⟩]
    · rw [← inWindow_add_int u₀ (w - k) (-1), Int.cast_neg, Int.cast_one, ← sub_eq_add_neg,
        inWindow_of_mem ⟨by linarith, by linarith [hwI.2]⟩]
      exact hw2
  have hnearO : ∀ v, inWindow u₀ v ∈ O → ∀ᶠ w in 𝓝 v, inWindow u₀ w = w - ⌊v - u₀⌋ ∧
      inWindow u₀ w ∈ O := by
    intro v hv
    have hcont : Continuous fun w : ℝ => w - (⌊v - u₀⌋ : ℝ) := continuous_id.sub continuous_const
    filter_upwards [hcont.continuousAt.eventually (hO.mem_nhds hv)] with w hw
    have he : inWindow u₀ w = w - ⌊v - u₀⌋ := by
      rw [← inWindow_of_mem (Ioo_subset_Ico_self (hOw hw)), sub_eq_add_neg w, ← Int.cast_neg,
        inWindow_add_int]
    exact ⟨he, he ▸ hw⟩
  have hGsm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ h v,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) (s, h, v) := by
    intro s hs h v
    by_cases hv : inWindow u₀ v ∈ O
    · set k : ℝ := (⌊v - u₀⌋ : ℝ)
      have hinner : ContDiffAt ℝ ∞
          (fun q : ℝ × ℝ × ℝ => (P q.1 (q.2.2 - k), q.2.1 * ρ (q.2.2 - k))) (s, h, v) := by
        have hlast : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2 - k) (s, h, v) :=
          (contDiffAt_snd.snd).sub contDiffAt_const
        refine ContDiffAt.prodMk ?_ (contDiffAt_snd.fst.mul (hρ.contDiffAt.comp _ hlast))
        exact ContDiffAt.comp (s, h, v) (hP s (v - k) hv) (contDiffAt_fst.prodMk hlast)
      refine ((hΦ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds
        ⟨hmem s hs _ hv, mem_univ _⟩)).comp _ hinner.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.snd.continuousAt (x := (s, h, v))).eventually (hnearO v hv)]
        with q hq
      simp only [comp_apply, hGO _ _ _ hq.2, hq.1]
      rfl
    · refine ((hγ.comp (contDiff_snd.snd).contMDiff).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.snd.continuousAt (x := (s, h, v))).eventually
        (hnearJ v fun hJm => hv (hJO hJm))] with q hq
      exact hGJ _ _ _ hq
  have hGc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ h v,
      ContinuousAt (fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2) (s, h, v) :=
    fun s hs h v => (hGsm s hs h v).continuousAt
  have hγeq : ∀ u ∈ O, ∀ r ∈ Icc u₀ (u₀ + 1), γ u = γ r → u = r := by
    intro u hu r hr he
    obtain ⟨k, hk⟩ := hγi u r he
    have hu' := hOw hu
    exact eq_of_eq_add_int hk (by linarith [hu'.1, hr.2]) (by linarith [hu'.2, hr.1])
  have hL' : ∀ u ∈ O, deriv L u ≠ 0 := by
    intro u hu h0
    have hd := ((hL u hu).contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp)
    have hψd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (L u) :=
      (hψ.contMDiffAt (hU.mem_nhds (by
        simpa [P, movePoint] using hmem 0 (left_mem_Icc.2 zero_le_one) u hu))).mdifferentiableAt
        (by simp)
    have he : (fun r => ψ (L r)) =ᶠ[𝓝 u] γ := eventually_of_mem (hO.mem_nhds hu) hbase
    refine hγ' u ?_
    have := (curveVelocity_comp hψd hd.hasDerivAt).trans
      ((congrArg _ h0).trans (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (L u))))
    rw [curveVelocity, he.mfderiv_eq] at this
    exact this
  -- the lift separates the parameters
  have hinj : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc u₀ (u₀ + 1) ×ˢ Icc u₀ (u₀ + 1),
      (0 < h ∨ h = 0 ∧ (y.1 = 0 ∨ y.1 = 1)) → y.1 ∈ Icc (0 : ℝ) 1 → y.2.1 ∈ Ico u₀ (u₀ + 1) →
        y.2.2 ∈ Ico u₀ (u₀ + 1) → G y.1 h y.2.1 = G y.1 h y.2.2 → y.2.1 = y.2.2 := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc)).eventually_forall_of_forall_eventually ?_
    rintro ⟨s, u, u'⟩ ⟨hs, hu, hu'⟩
    simp only at hs hu hu'
    set q : ℝ × ℝ × ℝ × ℝ := (0, s, u, u')
    have c₁ : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => G p.2.1 p.1 p.2.2.1) q :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
        (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2.1)) (hGc s hs 0 u) (by fun_prop)
    have c₂ : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => G p.2.1 p.1 p.2.2.2) q :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
        (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2.2)) (hGc s hs 0 u') (by fun_prop)
    by_cases hne : G s 0 u ≠ G s 0 u'
    · filter_upwards [(c₁.prodMk c₂).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds (show (G s 0 u, G s 0 u') ∈ (diagonal M)ᶜ from hne))]
        with p hp
      exact fun _ _ _ _ he => absurd he hp
    push Not at hne
    have hG0 : ∀ v ∈ J, G s 0 v = ψ (P s v) := fun v hv => by
      have hw := inWindow_of_mem (Ioo_subset_Ico_self (hOw (hJO hv)))
      rw [hGO s 0 v (hw.symm ▸ hJO hv), hw, zero_mul, hΦ0]
    have hG1 : ∀ v ∈ Icc u₀ (u₀ + 1), v ∉ J → G s 0 v = γ v := fun v hv hvJ => by
      rcases hv.2.eq_or_lt with rfl | hlt
      · refine hGJ _ _ _ fun hm => ?_
        have : inWindow u₀ (u₀ + 1) = u₀ := by
          simpa using (inWindow_add_int u₀ u₀ 1).trans (inWindow_of_mem ⟨le_rfl, by linarith⟩)
        linarith [(hOw (hJO hm)).1]
      · exact hGJ _ _ _ (by rwa [inWindow_of_mem ⟨hv.1, hlt⟩])
    have hmixed : ∀ v v', v ∈ J → v' ∈ Icc u₀ (u₀ + 1) → v' ∉ J → G s 0 v ≠ G s 0 v' := by
      intro v v' hv hv' hv'J he
      rw [hG0 v hv, hG1 v' hv' hv'J] at he
      have hPL : P s v = L v := by
        by_cases hvN : v ∈ N
        · rcases hs.1.eq_or_lt with h0 | h0
          · simp [P, movePoint, ← h0]
          · refine absurd ?_ (hoff s ⟨h0, hs.2⟩ v hvN (inWindow u₀ v') (inWindow_mem u₀ v') ?_)
            · rw [he, apply_inWindow hper]
            · intro hm
              rcases hv'.2.eq_or_lt with rfl | hlt
              · have : inWindow u₀ (u₀ + 1) = u₀ := by
                  simpa using (inWindow_add_int u₀ u₀ 1).trans
                    (inWindow_of_mem ⟨le_rfl, by linarith⟩)
                rw [this] at hm
                linarith [(hOw (hNO (subset_closure hm))).1]
              · rw [inWindow_of_mem ⟨hv'.1, hlt⟩] at hm
                exact hv'J (hNJ' hm)
        · exact hPfix _ _ (hJO hv) hvN
      rw [hPL, hbase v (hJO hv)] at he
      exact hv'J (hγeq v (hJO hv) v' hv' he ▸ hv)
    by_cases huJ : u ∈ J
    swap
    · have hu'J : u' ∉ J := fun hm => hmixed u' u hm hu huJ hne.symm
      filter_upwards [(continuous_snd.snd.fst.continuousAt (x := q)).eventually
        (hJ.isClosed.isOpen_compl.mem_nhds huJ), (continuous_snd.snd.snd.continuousAt (x := q)
        ).eventually (hJ.isClosed.isOpen_compl.mem_nhds hu'J)] with p hp hp'
      intro _ _ hpI hpI' he
      rw [hGJ _ _ _ (by rwa [inWindow_of_mem hpI]), hGJ _ _ _ (by rwa [inWindow_of_mem hpI'])] at he
      obtain ⟨k, hk⟩ := hγi _ _ he
      exact eq_of_eq_add_int hk (by linarith [hpI.1, hpI'.2]) (by linarith [hpI.2, hpI'.1])
    have hu'J : u' ∈ J := by_contra fun hm => hmixed u u' huJ hu' hm hne
    rw [hG0 u huJ, hG0 u' hu'J] at hne
    set z := P s u
    set w := P s u'
    have hz : z ∈ K := mem_image2_of_mem hs huJ
    have hw : w ∈ K := mem_image2_of_mem hs hu'J
    have heq := hcongr z (hKS hz) w (hKS hw) hne
    obtain ⟨e, he₀, hee⟩ := hloc z hz
    have hPc : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => P p.2.1 p.2.2.1) q :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ => P p.1 p.2)
        (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1, p.2.2.1)) (hP s u (hJO huJ)).continuousAt
        (by fun_prop)
    have hPc' : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => P p.2.1 p.2.2.2 - (w - z)) q :=
      (ContinuousAt.comp (g := fun p : ℝ × ℝ => P p.1 p.2)
        (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.2.1, p.2.2.2)) (hP s u' (hJO hu'J)).continuousAt
        (by fun_prop)).sub continuousAt_const
    have hρc : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 * ρ p.2.2.1 :=
      continuous_fst.mul (hρ.continuous.comp (by fun_prop))
    have hρc' : Continuous fun p : ℝ × ℝ × ℝ × ℝ => p.1 * ρ p.2.2.2 :=
      continuous_fst.mul (hρ.continuous.comp (by fun_prop))
    filter_upwards [(continuous_snd.snd.fst.continuousAt (x := q)).eventually
        (hO.mem_nhds (hJO huJ)),
      (continuous_snd.snd.snd.continuousAt (x := q)).eventually (hO.mem_nhds (hJO hu'J)),
      (hPc.prodMk hρc.continuousAt).eventually (e.open_source.mem_nhds
        (show (z, (0 : ℝ) * ρ u) ∈ e.source by rwa [zero_mul])),
      (hPc'.prodMk hρc'.continuousAt).eventually (e.open_source.mem_nhds
        (show (w - (w - z), (0 : ℝ) * ρ u') ∈ e.source by rwa [sub_sub_cancel, zero_mul])),
      hPc'.tendsto.eventually (show ∀ᶠ y in 𝓝 (w - (w - z)), ψ (y + (w - z)) = ψ y by
        rw [sub_sub_cancel]; exact heq)] with p hv hv' hsrc hsrc' hgerm
    obtain ⟨h, r, v, v'⟩ := p
    simp only at hv hv' hsrc hsrc' hgerm ⊢
    intro hadm hr hvI hv'I he
    rw [hGO _ _ _ (by rwa [inWindow_of_mem hvI]), hGO _ _ _ (by rwa [inWindow_of_mem hv'I]),
      inWindow_of_mem hvI, inWindow_of_mem hv'I] at he
    rw [sub_add_cancel] at hgerm
    rw [hΦc (P r v') (P r v' - (w - z)) _ hgerm] at he
    obtain ⟨hbases, hheights⟩ := Prod.mk.inj (e.injOn hsrc hsrc' (by rw [← hee hsrc, ← hee hsrc', he]))
    have hψe : ψ (P r v) = ψ (P r v') := by rw [hbases, hgerm]
    have hL0 : ∀ a ∈ O, ∀ b ∈ O, a ∉ N → ψ (P r a) = ψ (P r b) → P r b = L b := by
      intro a ha b hb haN hab
      by_cases hbN : b ∈ N
      · rcases hr.1.eq_or_lt with h0 | h0
        · simp [P, movePoint, ← h0]
        · refine absurd ?_ (hoff r ⟨h0, hr.2⟩ b hbN a (Ioo_subset_Ico_self (hOw ha)) haN)
          rw [← hab, hPfix _ _ ha haN, hbase a ha]
      · exact hPfix _ _ hb hbN
    by_cases hvN : v ∈ N <;> by_cases hv'N : v' ∈ N
    · rcases hadm with hpos | ⟨-, h0 | h1⟩
      · rw [(hρ1 v (subset_closure hvN)).self_of_nhds,
          (hρ1 v' (subset_closure hv'N)).self_of_nhds] at hheights
        linarith [mul_left_cancel₀ hpos.ne' hheights]
      · simp only [P, movePoint, h0, zero_smul, add_zero, hbase v hv, hbase v' hv'] at hψe
        exact hγeq v hv v' (Ioo_subset_Icc_self (hOw hv')) hψe
      · simp only [P, movePoint, h1, one_smul, add_sub_cancel] at hψe
        exact hci hvN hv'N hψe
    all_goals
      have hPv : P r v = L v ∧ P r v' = L v' := by
        first
        | exact ⟨hL0 v' hv' v hv (by assumption) hψe.symm, hPfix _ _ hv' (by assumption)⟩
        | exact ⟨hPfix _ _ hv (by assumption), hL0 v hv v' hv' (by assumption) hψe⟩
      rw [hPv.1, hPv.2, hbase v hv, hbase v' hv'] at hψe
      exact hγeq v hv v' (Ioo_subset_Icc_self (hOw hv')) hψe
  -- the lift keeps the velocities
  have hdiff : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ J,
      IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) ∞ Φ (P y.1 y.2, h * ρ y.2) := by
    refine (isCompact_Icc.prod hJ).eventually_forall_of_forall_eventually ?_
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    obtain ⟨e, he₀, hee⟩ := hloc (P s u) (mem_image2_of_mem hs hu)
    have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ => (P p.2.1 p.2.2, p.1 * ρ p.2.2)) (0, s, u) :=
      (ContinuousAt.comp (g := fun p : ℝ × ℝ => P p.1 p.2)
        (f := fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2)) (hP s u (hJO hu)).continuousAt (by fun_prop)).prodMk
        (continuous_fst.mul (hρ.continuous.comp continuous_snd.snd)).continuousAt
    filter_upwards [hcont.eventually (e.open_source.mem_nhds
      (show (P s u, (0 : ℝ) * ρ u) ∈ e.source by rwa [zero_mul]))] with p hp
    exact ⟨e, hp, hee⟩
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1 (hinj.and hdiff)
  set η' := η / 2
  have hη' : ∀ τ, dist (η' * liftTime τ) 0 < η := fun τ => by
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (by positivity) (liftTime_mem τ).1)]
    calc η' * liftTime τ ≤ η' * 1 := mul_le_mul_of_nonneg_left (liftTime_mem τ).2 (by positivity)
      _ < η := by simp only [mul_one, η']; linarith
  have hadm : ∀ τ, 0 < η' * liftTime τ ∨
      η' * liftTime τ = 0 ∧ (slideTime τ = 0 ∨ slideTime τ = 1) := fun τ => by
    rcases (liftTime_mem τ).1.eq_or_lt with h0 | h0
    · exact Or.inr ⟨by rw [← h0, mul_zero], (liftTime_pos_or τ).resolve_left h0.not_lt⟩
    · exact Or.inl (mul_pos (by positivity) h0)
  have hsl : ∀ τ, slideTime τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set R : ℝ → ℝ → M := fun τ v => G (slideTime τ) (η' * liftTime τ) v
  have hRper : ∀ τ v (k : ℤ), R τ (v + k) = R τ v := fun τ v k =>
    movedKnot_add_int γ Φ O L c ρ u₀ _ _ v k
  set F : Unit → ℝ → Circle → M := fun _ τ x => R τ (Complex.arg (x : ℂ) / (2 * Real.pi))
  have hFR : ∀ τ θ, F () τ (Circle.exp θ) = R τ (θ / (2 * Real.pi)) := fun τ θ => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    simp only [F, hk, add_div, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
    exact hRper _ _ k
  have hsheet : FloerAnalysis.BP.sheet (F ()) = fun p => R p.1 (p.2 / (2 * Real.pi)) :=
    funext fun p => hFR p.1 p.2
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (FloerAnalysis.BP.sheet (F ())) := by
    rw [hsheet]
    intro p
    have hst : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        (slideTime q.1, η' * liftTime q.1, q.2 / (2 * Real.pi)) := by
      unfold slideTime liftTime
      exact (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
        ((contDiff_const.mul ((Real.smoothTransition.contDiff.comp
          (contDiff_const.mul contDiff_fst)).mul (Real.smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_const.mul contDiff_fst))))).prodMk
          (contDiff_snd.div_const _))
    exact ContMDiffAt.comp (g := fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × ℝ => (slideTime q.1, η' * liftTime q.1, q.2 / (2 * Real.pi))) p
      (hGsm _ (hsl p.1) _ _) hst.contMDiff.contMDiffAt
  have hvel : ∀ τ v, curveVelocity (R τ) v ≠ 0 := by
    intro τ v
    by_cases hvJ : inWindow u₀ v ∈ J
    swap
    · have he : R τ =ᶠ[𝓝 v] γ := (hnearJ v hvJ).mono fun w hw => hGJ _ _ w hw
      rw [curveVelocity, he.mfderiv_eq]
      exact hγ' v
    have hd := (hηP (hη' τ)).2 (slideTime τ, inWindow u₀ v) ⟨hsl τ, hvJ⟩
    set s := slideTime τ
    set h := η' * liftTime τ
    set a := inWindow u₀ v
    have ha : a ∈ O := hJO hvJ
    set k : ℝ := (⌊v - u₀⌋ : ℝ)
    set m : ℝ → (ℝ × ℝ) × ℝ := fun r => (P s (r - k), h * ρ (r - k))
    have hdL := (((hL a ha).contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasDerivAt
    have hdc := (((hc a ha).contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasDerivAt
    have hm : HasDerivAt m (deriv L a + s • (deriv c a - deriv L a), h * deriv ρ a) v := by
      have h1 : HasDerivAt (fun r => P s r) (deriv L a + s • (deriv c a - deriv L a)) a :=
        hdL.add ((hdc.sub hdL).const_smul s)
      have h2 := ((hρ.differentiable (by simp)) a).hasDerivAt.const_mul h
      have h3 : HasDerivAt (fun r => r - k) 1 v := (hasDerivAt_id v).sub_const k
      exact ((h1.prodMk h2).scomp v h3).congr_deriv (one_smul ℝ _)
    have he : R τ =ᶠ[𝓝 v] fun r => Φ (m r) := by
      filter_upwards [hnearO v ha] with r hr
      simp only [R, hGO _ _ _ hr.2, hr.1]
      rfl
    have hvel := curveVelocity_comp (Φ := Φ) (k := m) (u := v)
      (hd.mdifferentiableAt (by simp)) hm
    refine fun h0 => ?_
    rw [curveVelocity, he.mfderiv_eq] at h0
    replace hvel := hvel.symm.trans h0
    have hvec := (hd.mfderivToContinuousLinearEquiv (by simp)).injective
      (a₁ := (deriv L a + s • (deriv c a - deriv L a), h * deriv ρ a)) (a₂ := 0)
      (hvel.trans (map_zero _).symm)
    obtain ⟨hbase0, hlift0⟩ := Prod.mk.inj hvec
    by_cases haN : a ∈ closure N
    · rcases hadm τ with hpos | ⟨-, h1 | h1⟩
      · rw [(hρ1 a haN).deriv_eq, deriv_sub_const, deriv_id'', mul_one] at hlift0
        exact hpos.ne' hlift0
      · exact hL' a ha (by simpa [s, h1] using hbase0)
      · exact hc' a ha (by simpa [s, h1] using hbase0)
    · have hcL : c =ᶠ[𝓝 a] L := eventually_of_mem
        (inter_mem (hO.mem_nhds ha) (isClosed_closure.isOpen_compl.mem_nhds haN))
        fun r hr => hfix r hr.1 fun hm' => hr.2 (subset_closure hm')
      exact hL' a ha (by simpa [hcL.deriv_eq] using hbase0)
  have hne : ∀ (i : Unit) t θ,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun θ' => FloerAnalysis.BP.sheet (F i) (t, θ')) θ (1 : ℝ) ≠ 0 := by
    intro i t θ
    show curveVelocity (fun θ' => FloerAnalysis.BP.sheet (F ()) (t, θ')) θ ≠ 0
    rw [hsheet]
    have hR : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (R t) := fun v =>
      ContMDiffAt.comp v (hGsm _ (hsl t) _ v)
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffAt
    have := curveVelocity_comp (Φ := R t) (k := fun r => r / (2 * Real.pi))
      (hR.mdifferentiableAt (by simp)) ((hasDerivAt_id θ).div_const (2 * Real.pi))
    show curveVelocity (fun θ' => R t (θ' / (2 * Real.pi))) θ ≠ 0
    refine ne_of_eq_of_ne (this.trans ((congrArg _ (show (1 : ℝ) / (2 * Real.pi) =
      (1 / (2 * Real.pi)) • (1 : ℝ) by simp)).trans (map_smul _ _ _))) ?_
    exact smul_ne_zero (by positivity) (hvel t _)
  have hFi : ∀ (t : ℝ) (i j : Unit) (x y : Circle), F i t x = F j t y → i = j ∧ x = y := by
    intro t _ _ x y hxy
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective y
    simp only [hFR] at hxy
    have hw := inWindow_mem u₀ (θ / (2 * Real.pi))
    have hw' := inWindow_mem u₀ (θ' / (2 * Real.pi))
    have hR' : ∀ v, R t (inWindow u₀ v) = R t v := fun v => by
      simp only [inWindow, sub_eq_add_neg v, ← Int.cast_neg, hRper]
    have := (hηP (hη' t)).1 (slideTime t, inWindow u₀ (θ / (2 * Real.pi)),
      inWindow u₀ (θ' / (2 * Real.pi)))
      ⟨hsl t, Ico_subset_Icc_self hw, Ico_subset_Icc_self hw'⟩ (hadm t) (hsl t) hw hw'
      (by simpa only [R] using (hR' _).trans (hxy.trans (hR' _).symm))
    refine ⟨rfl, Circle.exp_eq_exp.2 ⟨⌊θ / (2 * Real.pi) - u₀⌋ - ⌊θ' / (2 * Real.pi) - u₀⌋, ?_⟩⟩
    simp only [inWindow] at this
    have h2 := congrArg (· * (2 * Real.pi)) this
    simp only [sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2
    push_cast
    linarith
  obtain ⟨D, hD, -, hD0, -, hDF⟩ := FloerAnalysis.BP.exists_diffeotopy_of_movingCircles
    (F := F) (A := (∅ : Set M)) (L := univ) isClosed_empty isCompact_univ (subset_univ _)
    (fun _ => hFs) hne hFi fun _ _ _ => notMem_empty _
  refine ⟨D 1, Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => D q.1 q.2, hD.continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd)⟩, fun x => hD0 x, fun x => rfl,
      fun t => ⟨(D t).toHomeomorph, trivial, fun x => rfl⟩⟩), ?_⟩
  have hstart : ∀ v, R 0 v = γ v := fun v => by
    by_cases hv : inWindow u₀ v ∈ O
    · simp only [R, hGO _ _ _ hv, P, movePoint, slideTime, liftTime, mul_zero, zero_sub,
        Real.smoothTransition.zero_of_nonpos le_rfl,
        Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), zero_mul, mul_zero,
        zero_smul, add_zero, hΦ0, hbase _ hv]
      simpa [inWindow] using hper.sub_int_mul_eq (⌊v - u₀⌋) (x := v)
    · exact hGJ _ _ _ fun hm => hv (hJO hm)
  have hend : ∀ v, D 1 (γ v) = R 1 v := fun v => by
    have h := hDF () 1 (Circle.exp (v * (2 * Real.pi)))
    simpa only [hFR, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one, hstart,
      Real.smoothTransition.one_of_one_le le_rfl] using h
  constructor
  · intro u hu
    have hw := inWindow_of_mem (Ioo_subset_Ico_self (hOw hu))
    rw [hend]
    simp only [R, hGO _ _ _ (hw.symm ▸ hu), hw, slideTime, liftTime, mul_one, sub_self,
      Real.smoothTransition.zero_of_nonpos le_rfl,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num),
      mul_zero, zero_mul, hΦ0, P, movePoint, one_smul, add_sub_cancel]
  · intro u hu huO
    rw [hend]
    exact hGJ _ _ _ fun hm => huO (by rw [inWindow_of_mem hu] at hm; exact hJO hm)

end Manifold3.SeifertIsotopy.Thin
