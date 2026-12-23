/-
The speed of fields that follow edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeEstimate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlowGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteepFactor

/-!
# The speed of fields that follow edges

The lines of an aligned field behind the pages can be turned in such a way that they follow moving
edges. The one-form of such a field changes slowly: its derivative in the time is at most a multiple
of the size `μ` of the handles.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_norm_deriv_formField_le`
-/

open Filter SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A one-form along the lines, applied to a unit vector. -/
private theorem abs_mul_re_add_le {R g h : ℝ} {ν : ℂ} (hh : 0 < h) (hg : h ≤ g) (hR : 1 ≤ R)
    (hν : |ν.re| ≤ R ∧ ν.im ≤ R * g ∧ g ≤ R * ν.im) {u : ℂ × ℝ} (hu : turnSq ν u = 1) (a : ℝ × ℝ) :
    |a.1 * u.1.re + a.2 * u.2| ≤ 5 * R ^ 3 * (|a.1| / √h + |a.2|) := by
  have h0 : 0 < g := hh.trans_le hg
  have h1 := (turnSq_bounds h0 hR hν u.1).2.1
  have h2 : turnSq ν (u.1, 0) = 1 - u.2 ^ 2 := by
    rw [← hu]
    simp [turnSq]
  have h3 : 1 ≤ 5 * R ^ 3 := by linarith [one_le_pow₀ hR (n := 3)]
  have h4 : 0 ≤ 1 - u.2 ^ 2 :=
    h2 ▸ nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ g * u.1.re ^ 2).trans h1) (by positivity)
  have h5 : |u.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by linarith)
  have h6 : 0 < √h := Real.sqrt_pos.2 hh
  have h7 : √h * |u.1.re| ≤ 5 * R ^ 3 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hh.le, sq_abs]
    calc h * u.1.re ^ 2 ≤ g * u.1.re ^ 2 := by gcongr
      _ ≤ 5 * R ^ 3 * 1 := h1.trans (by rw [h2]; gcongr; linarith [sq_nonneg u.2])
      _ ≤ (5 * R ^ 3) ^ 2 := by rw [sq]; gcongr
  calc |a.1 * u.1.re + a.2 * u.2| ≤ |a.1| * |u.1.re| + |a.2| * |u.2| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ = |a.1| / √h * (√h * |u.1.re|) + |a.2| * |u.2| := by
        rw [← mul_assoc, div_mul_cancel₀ _ h6.ne']
    _ ≤ |a.1| / √h * (5 * R ^ 3) + |a.2| * (5 * R ^ 3) := by
        gcongr
        exact h5.trans h3
    _ = _ := by ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- A moving field that differs from `N` by one-forms `a dx + b dt` along the lines changes as fast
as they do on unit vectors. -/
private theorem ExactField.IsLineMap.norm_deriv_formField_le {N : ExactField o} {τ r s : ℝ} {ν : ℂ}
    {n : ℂ × ℝ → M} {p : ℂ × ℝ} (h : N.IsLineMap τ ν n p) (hτ : τ = 1 ∨ τ = -1) (hν : 0 < ν.im)
    (hn : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p)) {G : ℝ → ExactField o}
    {φ : ℝ → ℝ × ℝ} {a : ℝ × ℝ}
    (hG : ∀ s u, (G s).form (n p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) =
      N.form (n p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p u) +
        ((φ s).1 * u.1.re + (φ s).2 * u.2))
    (hφ : HasDerivAt φ a s) (hr : 0 ≤ r)
    (ha : ∀ u, turnSq ν u = 1 → |a.1 * u.1.re + a.2 * u.2| ≤ r) :
    ‖deriv (fun s => formField N.frame (G s).form (n p)) s‖ ≤ r := by
  choose u hu using fun k => hn (N.frame k (n p))
  have h1 (k : Fin 3) : turnSq ν (u k) = 1 := by
    have h1 : N.coord (n p) (N.frame k (n p)) = Pi.single k 1 := by
      rw [← N.coord_vector (n p) (Pi.single k 1)]
      simp [ExactField.vector, Pi.single_apply]
    have h2 := h.dotProduct_coord hτ hν (u k)
    simpa only [hu, h1, dotProduct_single_one, Pi.single_eq_same, eq_comm] using h2
  have h2 : HasDerivAt (fun s => formField N.frame (G s).form (n p))
      (fun k => a.1 * (u k).1.re + a.2 * (u k).2) s := by
    refine hasDerivAt_pi.2 fun k => ?_
    have h2 (s) : formField N.frame (G s).form (n p) k = N.form (n p) (fun _ => N.frame k (n p)) +
        ((φ s).1 * (u k).1.re + (φ s).2 * (u k).2) := by
      rw [formField, ← hu]
      exact hG s (u k)
    simp only [h2]
    exact ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hφ).mul_const _).add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hφ).mul_const _)).const_add _
  rw [h2.deriv]
  exact (pi_norm_le_iff_of_nonneg hr).2 fun k => ha _ (h1 k)

/-- **Fields that follow edges change slowly.** -/
theorem AlignedField.exists_norm_deriv_formField_le {δ₀ κ ℓ : ℝ} (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K : ℝ, ∀ H' : Handle w d, H'.stretch = H.stretch →
      H'.radius = H.radius → ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (A : Set M)
        (ε δ B : ℝ), δ ∈ Ioc 0 δ₀ → H.radius (d + 1) + 1 ≤ B →
      ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ (N : AlignedField F A H' P ν ε δ μ B)
        (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ), (∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j)) →
        ∀ G : ℝ → ExactField o,
          (∀ s, N.IsBent N.line (N.strip η) (fun j p => N.edgeForm η j (f j) (s, p)) (G s)) →
            ∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤
              K * μ * Real.exp (-κ * |s|) := by
  have hσ (j : Fin g ⊕ Fin g) : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by
    cases j
    exacts [.inl rfl, .inr rfl]
  choose d₁ hd₁ using fun j => (hP j).2.exists_isGuide (hP j).1.injective_mfderiv hw hδ₀ (hσ j) hκ
    hℓ C
  choose d₂ hd₂ using fun j => (hP j).2.exists_abs_fderiv_cutForm_le (hP j).1.injective_mfderiv hw
    hδ₀ (hσ j) hκ hℓ C
  obtain ⟨d₀, hd₀⟩ := Finite.exists_le fun j => max (d₁ j) (d₂ j)
  refine ⟨max d₀ 3, fun d hd H => ?_⟩
  have hd2 : 2 < d := by linarith [(le_max_right _ _).trans hd]
  have hd' (j) : max (d₁ j) (d₂ j) ≤ d := (hd₀ j).trans ((le_max_left _ _).trans hd)
  choose _ η₁ hη₁ hguide using fun j => hd₁ j d ((le_max_left _ _).trans (hd' j)) H
  choose K₂ η₂ hη₂ hslow using fun j => hd₂ j d ((le_max_right _ _).trans (hd' j)) H
  choose R₁ hR₁ hheight using fun j => (hP j).2.exists_collarHeight_le hδ₀ hd2 H
  choose R₂ hR₂ hturn using fun j => (hP j).2.exists_stripTurn_le (hP j).1.injective_mfderiv hw hδ₀
    hd2 H
  obtain ⟨K, hK⟩ := Finite.exists_le fun j => 5 * R₂ j ^ 3 * K₂ j
  refine ⟨max K 0, fun H' hS hR thin F A ε δ B hδ hB => ?_⟩
  obtain ⟨η₃, hη₃, hstrip⟩ := exists_forall_mem_strip (F := F) (A := A) (ε := ε) (H := H') (B := B)
    hw hδ.1 (fun j => (hP j).2.mono hδ.2) (by rwa [hR])
  obtain ⟨⟨η₀, hη₀⟩, hη₀'⟩ := Finite.exists_ge fun j =>
    (⟨min (min (η₁ j) (η₂ j)) (δ₀ / 2 / R₁ j), lt_min (lt_min (hη₁ j) (hη₂ j))
      (div_pos (half_pos hδ₀) (one_pos.trans_le (hR₁ j)))⟩ : Ioi (0 : ℝ))
  refine ⟨min η₀ η₃, lt_min hη₀ hη₃, fun η hη => ?_⟩
  have hη' (j) : η ≤ min (min (η₁ j) (η₂ j)) (δ₀ / 2 / R₁ j) :=
    (hη.2.trans (min_le_left _ _)).trans (hη₀' j)
  simp only [le_min_iff] at hη'
  filter_upwards [eventually_all.2 fun j => hguide j η ⟨hη.1, (hη' j).1.1⟩,
    eventually_all.2 fun j => hslow j η ⟨hη.1, (hη' j).1.2⟩, eventually_all.2 hheight,
    eventually_all.2 hturn, self_mem_nhdsWithin]
    with μ hguide hslow hheight hturn hμ N f hf G hG s x
  replace hμ : 0 < μ := hμ
  have hK0 : 0 ≤ max K 0 * μ * Real.exp (-κ * |s|) := by positivity
  by_cases hx : x ∈ ⋃ j, N.line j '' N.strip η j
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    have hτ : -(zeroSign j : ℝ) = 1 ∨ -(zeroSign j : ℝ) = -1 := by
      rcases hσ j with h | h <;> simp [h]
    have hN (i) (p) (hp : p ∈ N.strip η i) := hstrip μ hμ N i p ⟨hp.1, hp.2.trans_le <|
      mul_le_mul_of_nonneg_right (hη.2.trans (min_le_right _ _))
        (neckHeight_pos H'.stretch_pos hμ.ne' _).le⟩
    obtain ⟨-, h0, h1⟩ := hN j p hp
    have hh : N.height j = neckHeight H.stretch μ (N.delay j) := by rw [height, hS]
    have hneck : IsNeck H μ (N.delay j) (ν j) :=
      ⟨(N.isNeck hδ.1 j).le, hS ▸ (N.isNeck hδ.1 j).turn_eq⟩
    have hp' : p ∈ guideStrip η (N.delay j) (neckHeight H.stretch μ (N.delay j)) := hh ▸ hp
    obtain ⟨-, hg1, -, hg2, -⟩ := hheight j _ hneck p.2 hp.1.2.le
    replace hg2 := hg2 hp.1.1.le
    have hη0 : η * neckHeight H.stretch μ (N.delay j) p.2 ≤ δ₀ / 2 := by
      have hR0 : 0 < R₁ j := one_pos.trans_le (hR₁ j)
      exact (mul_le_mul (hη' j).2 (hg2.trans hg1) (neckHeight_pos H.stretch_pos hμ.ne' _).le
        (by positivity)).trans_eq (div_mul_cancel₀ _ hR0.ne')
    replace hturn := (hturn j _ hneck p.2 hp.1.2.le p.1 (hp'.2.le.trans hη0)).1
    replace hslow := hslow j _ _ (hf j) hneck s p hp'
    replace hguide := (hguide j _ _ (hf j) hneck).1
    rw [← hh] at hg2 hturn hslow hguide
    change |(fderiv ℝ (N.edgeForm η j (f j)) (s, p) (1, 0)).1| / √(N.height j p.2) +
      |(fderiv ℝ (N.edgeForm η j (f j)) (s, p) (1, 0)).2| ≤ _ at hslow
    have hline := N.isLineStrip_strip (fun i p hp => (hN i p hp).1) j
    have h2 : HasDerivAt (fun s => N.edgeForm η j (f j) (s, p))
        (fderiv ℝ (N.edgeForm η j (f j)) (s, p) (1, 0)) s :=
      ((hguide.contDiffAt ((isOpen_univ.prod hline.isOpen).mem_nhds
        ⟨trivial, hp⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))
    refine h1.norm_deriv_formField_le hτ h0 (((hline.isLocalDiffeomorphAt (by
      rcases hτ with h | h <;> simp [h]) hp).mfderivToContinuousLinearEquiv (by simp)).surjective)
        (fun s => (hG s).form_apply j p hp) h2 hK0 fun u hu => ?_
    have h3 : 0 ≤ 5 * R₂ j ^ 3 := by linarith [one_le_pow₀ (hR₂ j) (n := 3)]
    calc _ ≤ 5 * R₂ j ^ 3 * (K₂ j * μ * Real.exp (-κ * |s|)) :=
          (abs_mul_re_add_le (neckHeight_pos H'.stretch_pos hμ.ne' _) hg2 (hR₂ j) hturn hu _).trans
            (mul_le_mul_of_nonneg_left hslow h3)
      _ = 5 * R₂ j ^ 3 * K₂ j * μ * Real.exp (-κ * |s|) := by ring
      _ ≤ _ := by
        gcongr
        exact (hK j).trans (le_max_left _ _)
  · have h1 : (fun s => formField N.frame (G s).form x) = fun _ => formField N.frame N.form x :=
      funext fun s => funext fun k => by rw [formField, (hG s).form_eq x hx, formField]
    rwa [h1, deriv_const, norm_zero]

end SeibergWitten.HeegaardPlug
