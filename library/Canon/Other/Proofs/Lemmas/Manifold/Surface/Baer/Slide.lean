import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Shifts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm

/-!
# Sliding along a circle between two vertices

Points of a circle are slid along it towards the vertex at the origin of a band, by an isotopy
inside a given neighbourhood of the segment which keeps every circle and the signs of both
functions of the necklace. Such an isotopy keeps crossings.

## Main results

* `Canon.Necklace.IsCircleBand.exists_slide`: the slide;
* `Canon.Necklace.IsCrossing.comp_isotopic`: crossings are kept.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n}

omit [T2Space F] in
/-- The end of an isotopy is a diffeomorphism. -/
theorem exists_diffeomorph_of_isotopic {P : Set F} {g : F → F}
    (hg : IsSmoothlyIsotopicToId (𝓡 2) P g) : ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, ⇑φ = g := by
  obtain ⟨G, G', hG, hG', hG'G, hGG', -, -, h1⟩ := hg
  exact ⟨{ toFun := fun x => G (1, x)
           invFun := fun x => G' (1, x)
           left_inv := hG'G 1
           right_inv := hGG' 1
           contMDiff_toFun := hG.comp (contMDiff_const.prodMk contMDiff_id)
           contMDiff_invFun := hG'.comp (contMDiff_const.prodMk contMDiff_id) }, funext h1⟩

/-- An isotopy which keeps every circle keeps crossings. -/
theorem IsCrossing.comp_isotopic [IsManifold (𝓡 2) ∞ F] {u : ℝ → F} {t : ℝ} {k : ZMod n}
    (h : N.IsCrossing u t k) {P : Set F} {g : F → F} (hg : IsSmoothlyIsotopicToId (𝓡 2) P g)
    (hcore : ∀ j z, g z ∈ N.core j ↔ z ∈ N.core j) : N.IsCrossing (fun s => g (u s)) t k := by
  obtain ⟨φ, rfl⟩ := exists_diffeomorph_of_isotopic hg
  obtain ⟨γ, hγ, hev, h0, hd, hs⟩ := id h
  have hb := N.isAnnularBand k
  obtain ⟨f, δ, hδ, -, hfs, hef, -, hf0, hfb⟩ := (hb.diffeomorph_comp φ).exists_transition hb
    (by
      refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨x, rfl⟩
      · exact (hcore k _).2 ⟨x, rfl⟩
      · obtain ⟨y, hy⟩ : φ.symm (N.band k (x, 0)) ∈ N.core k := by
          rw [← hcore, φ.apply_symm_apply]
          exact ⟨x, rfl⟩
        simp only at hy
        exact ⟨y, by simp [hy]⟩)
  have hop : IsOpen {q : ℝ × ℝ | |q.2| < δ} := isOpen_lt continuous_snd.abs continuous_const
  have hmem : γ t ∈ {q : ℝ × ℝ | |q.2| < δ} := by simp [h0, hδ]
  have hfd := ((hfs.contDiffAt (hop.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hev' : (fun s => φ (u s)) =ᶠ[𝓝 t] N.band k ∘ fun s => f (γ s) := by
    filter_upwards [hev, hγ.continuousAt.eventually_mem (hop.mem_nhds hmem)] with s h1 h2
    rw [h1]
    exact (hef _ h2).symm
  refine ⟨fun s => f (γ s), (hfs.contDiffAt (hop.mem_nhds hmem)).comp t hγ, hev', ?_, ?_, ?_⟩
  · show (f (γ t)).2 = 0
    rw [show γ t = ((γ t).1, 0) from Prod.ext rfl h0, hf0]
  · set L := fderiv ℝ f (γ t)
    have h10 : (L (1, 0)).2 = 0 := by
      have hγt : γ t = ((γ t).1, (0 : ℝ)) := Prod.ext rfl h0
      have hd' := hasFDerivAt_snd.comp_hasDerivAt (f := fun x => f (x, 0)) (γ t).1
        (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, (0 : ℝ))) (γ t).1
          (by rw [← hγt]; exact hfd)
          ((hasDerivAt_id (γ t).1).prodMk (hasDerivAt_const (γ t).1 (0 : ℝ))))
      simp only [comp_def, hf0] at hd'
      exact hd'.unique (hasDerivAt_const _ 0)
    have h01 : (L (0, 1)).2 ≠ 0 := fun h01 => by
      obtain ⟨v, hv⟩ := (hfb _ hmem).2 (0, 1)
      have := congrArg Prod.snd hv
      rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
        map_smul] at this
      simp [L, h10, h01] at this
    have hγd := (hγ.differentiableAt (by simp)).hasDerivAt
    have hder : HasDerivAt (fun s => (f (γ s)).2) (L (deriv γ t)).2 t :=
      hasFDerivAt_snd.comp_hasDerivAt (f := fun s => f (γ s)) t (hfd.comp_hasDerivAt t hγd)
    rw [hder.deriv, show deriv γ t = (deriv γ t).1 • ((1 : ℝ), (0 : ℝ)) +
      (deriv γ t).2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, map_smul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h10, mul_zero, zero_add]
    refine mul_ne_zero (fun e => hd ?_) h01
    exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt (f := γ) t hγd).deriv.trans e
  · intro hsin
    have hk : φ (u t) ∈ N.core k := (hcore k _).2 (h.mem_core_iff.2 rfl)
    have hut : φ (u t) = N.band k (f (γ t)) := hev'.self_of_nhds
    obtain ⟨m, hm | hm⟩ := sin_two_pi_mul_eq_zero_iff.1 hsin
    · have : φ (u t) ∈ N.core (k - 1) := by
        rw [hut, ← Prod.mk.eta (p := f (γ t)), N.mem_band_iff]
        exact .inr (.inl ⟨⟨m, hm⟩, rfl⟩)
      have e := h.mem_core_iff.1 ((hcore _ _).1 this)
      have := congrArg N.plane e
      rw [N.plane_sub_one] at this
      cases hb : N.plane k <;> simp [hb] at this
    · have : φ (u t) ∈ N.core (k + 1) := by
        rw [hut, ← Prod.mk.eta (p := f (γ t)), N.mem_band_iff]
        exact .inr (.inr ⟨⟨m, hm⟩, rfl⟩)
      have e := h.mem_core_iff.1 ((hcore _ _).1 this)
      have := congrArg N.plane e
      rw [N.plane_add_one] at this
      cases hb : N.plane k <;> simp [hb] at this

namespace IsCircleBand

variable {e : ℝ × ℝ → F} {j : ZMod n} (he : N.IsCircleBand e j)
include he

omit [T2Space F] in
/-- Moving along the circle between two vertices keeps the signs of both functions. -/
theorem sign_height_eq {x x' y : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2))
    (hx' : x' ∈ Ioo (0 : ℝ) (1 / 2)) (b : Bool) :
    SignType.sign (N.height b (e (x, y))) = SignType.sign (N.height b (e (x', y))) := by
  obtain ⟨ε, η, m, hε, -, hee⟩ := id he
  rw [hee, hee]
  rcases eq_or_ne b (N.plane j) with rfl | hb
  · rw [N.sign_height, N.sign_height]
  · rw [Bool.eq_not.2 hb, N.sign_height_not, N.sign_height_not]
    have hsin : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), 0 < Real.sin (2 * π * z) := fun z hz =>
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hz.1])
        (by nlinarith [Real.pi_pos, hz.2])
    have e1 : ∀ z : ℝ, Real.sin (2 * π * (ε * z + m / 2)) =
        (-1) ^ m * ε * Real.sin (2 * π * z) := fun z => by
      rw [show 2 * π * (ε * z + m / 2) = ε * (2 * π * z) + m * π by ring,
        Real.sin_add_int_mul_pi]
      rcases hε with rfl | rfl <;> simp
    rw [e1, e1, sign_mul, sign_pos (hsin x hx), sign_mul _ (Real.sin _), sign_pos (hsin x' hx')]

/-- A point of the circle between two vertices slides along it to any one nearer the origin by an
isotopy inside a given neighbourhood of the segment, which fixes all other circles and keeps every
circle and the signs of both functions. -/
theorem exists_slide {ε b : ℝ} (hε : 0 < ε) (hεb : ε ≤ b) (hb : b < 1 / 2) {U : Set F}
    (hU : IsOpen U) (hseg : e '' (Icc ε b ×ˢ {0}) ⊆ U) :
    ∃ g : F → F, (∀ z ∉ U, g z = z) ∧
      (∀ P : Set F, P ⊆ Uᶜ ∪ ⋃ k ∈ ({j}ᶜ : Set (ZMod n)), N.core k →
        IsSmoothlyIsotopicToId (𝓡 2) P g) ∧
      (∀ k, k ≠ j → ∀ z ∈ N.core k, g z = z) ∧ (∀ k z, g z ∈ N.core k ↔ z ∈ N.core k) ∧
      (∀ c z, SignType.sign (N.height c (g z)) = SignType.sign (N.height c z)) ∧
      g (e (b, 0)) = e (ε, 0) := by
  have hband := he.isAnnularBand
  obtain ⟨A, B, hA, hB, hIA, h0B, hAB⟩ := generalized_tube_lemma
    (isCompact_Icc (a := ε) (b := b)) isCompact_singleton (hU.preimage hband.contMDiff.continuous)
    (t := ({0} : Set ℝ)) fun q hq => hseg ⟨q, hq, rfl⟩
  obtain ⟨μ, hμ, hμA⟩ := isCompact_Icc.exists_cthickening_subset_open hA hIA
  obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds (h0B rfl))
  set m := min μ (min (ε / 2) ((1 / 2 - b) / 2)) with hmdef
  have hm : 0 < m := lt_min hμ (lt_min (by positivity) (by linarith))
  have hmε : m ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hmb : m ≤ (1 / 2 - b) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hbox : ∀ x y, x ∈ Icc (ε - m) (b + m) → |y| ≤ r → e (x, y) ∈ U := fun x y hx hy => by
    refine hAB ⟨hμA ?_, hrB (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])⟩
    have := min_le_left μ (min (ε / 2) ((1 / 2 - b) / 2))
    refine Metric.mem_cthickening_of_dist_le x (max ε (min b x)) _ _ ⟨le_max_left _ _,
      max_le hεb (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases le_total x ε with h | h
    · rw [max_eq_left (by simp [h])]; constructor <;> linarith [hx.1]
    · rcases le_total x b with h' | h'
      · rw [min_eq_right h', max_eq_right h]; constructor <;> linarith
      · rw [min_eq_left h', max_eq_right hεb]; constructor <;> linarith [hx.2]
  -- the two cut-offs
  let f : ContDiffBump (0 : ℝ) :=
    ⟨(b - ε) / 2 + m / 2, (b - ε) / 2 + m, by linarith, by linarith⟩
  obtain ⟨φ, hφs, hφp, hφv, hφsupp⟩ := exists_periodic_of_support (f := f) f.contDiff
    (ρ := (b - ε) / 2 + m) (by linarith) (fun s hs => f.zero_of_le_dist (by
      rwa [Real.dist_eq, sub_zero])) ((ε + b) / 2)
  let ψ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hψs : ContDiff ℝ ∞ ψ := ψ.contDiff
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖deriv φ x‖ ≤ C :=
    exists_forall_norm_le_of_periodic (hφs.continuous_deriv (by simp)) fun x => by
      rw [← deriv_comp_add_const, show (fun y => φ (y + 1)) = φ from funext hφp]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨K, hK⟩ := exists_nat_gt ((b - ε) * (C + 1))
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (mul_nonneg (by linarith) (by linarith)) hK
  set η := (b - ε) / K with hη
  have hη0 : 0 ≤ η := div_nonneg (by linarith) hK0.le
  have hηC : η * C < 1 := by
    rw [hη, div_mul_eq_mul_div, div_lt_one hK0]
    nlinarith
  set w : ℝ × ℝ → ℝ := fun q => -η * φ q.1 * ψ q.2 with hw
  obtain ⟨g, hge, hgout, hgP⟩ := hband.exists_isotopy_displace (w := w)
    ((contDiff_const.mul (hφs.comp contDiff_fst)).mul (hψs.comp contDiff_snd))
    (fun q => by simp [hw, hφp q.1]) (r := r) (fun q hq => by
      simp [hw, ψ.zero_of_le_dist (x := q.2) (by rwa [Real.dist_eq, sub_zero])]) (1, 0) fun q => by
    have hd : HasFDerivAt w ((-η * φ q.1) • ((ContinuousLinearMap.toSpanSingleton ℝ
        (deriv ψ q.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
        ψ q.2 • ((-η) • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)))) q :=
      ((((hφs.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt.comp q
        hasFDerivAt_fst).const_mul (-η)).mul
        ((hψs.differentiable (by simp) q.2).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_snd))
    rw [hd.fderiv]
    have hbound : |ψ q.2 * (η * deriv φ q.1)| < 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg ψ.nonneg]
      calc ψ q.2 * (η * |deriv φ q.1|) ≤ 1 * (η * C) :=
            mul_le_mul ψ.le_one (mul_le_mul_of_nonneg_left (hC _) hη0) (by positivity) zero_le_one
        _ < 1 := by rw [one_mul]; exact hηC
    simpa using show 0 < 1 + -(ψ q.2 * (η * deriv φ q.1)) by linarith [(abs_lt.1 hbound).2]
  -- where one step moves
  have hloc : ∀ x y, w (x, y) ≠ 0 → ∃ k : ℤ, |x - k - (ε + b) / 2| < (b - ε) / 2 + m ∧ |y| ≤ r :=
    fun x y h => by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    obtain ⟨k, hk, -⟩ := hφsupp x (right_ne_zero_of_mul h1)
    refine ⟨k, hk, ?_⟩
    by_contra hy
    exact h2 (ψ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact (not_le.1 hy).le))
  have hmove : ∀ x y, w (x, y) ≠ 0 → ∃ x₁ x₂, x₁ ∈ Ioo (0 : ℝ) (1 / 2) ∧
      x₁ ∈ Icc (ε - m) (b + m) ∧ |y| ≤ r ∧ e (x, y) = e (x₁, y) ∧
      g (e (x, y)) = e (x₂, y) ∧ x₂ ∈ Ioo (0 : ℝ) (1 / 2) := fun x y h => by
    obtain ⟨k, hk, hy⟩ := hloc x y h
    obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
    set x₁ := x - k with hx₁
    have hex : ∀ z : ℝ, e (x₁ + z, y) = e (x + z, y) := fun z => by
      rw [show x + z = x₁ + z + k by rw [hx₁]; ring]
      exact (hband.apply_add_int _ _ _).symm
    refine ⟨x₁, x₁ + w (x₁, y), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hy,
      by simpa using (hex 0).symm, ?_, ?_⟩
    · rw [show e (x, y) = e (x₁, y) by simpa using (hex 0).symm, hge]
      simp
    · -- the image stays between the vertices as the map fixes both
      have hmono : StrictMono fun z => z + w (z, y) := by
        have hd : ∀ z, HasDerivAt (fun z => z + w (z, y)) (1 + -η * deriv φ z * ψ y) z := fun z =>
          (hasDerivAt_id z).add
            (((hφs.differentiable (by simp) z).hasDerivAt.const_mul (-η)).mul_const (ψ y))
        refine strictMono_of_hasDerivAt_pos hd fun z => ?_
        have : |ψ y * (η * deriv φ z)| < 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg ψ.nonneg]
          calc ψ y * (η * |deriv φ z|) ≤ 1 * (η * C) :=
                mul_le_mul ψ.le_one (mul_le_mul_of_nonneg_left (hC _) hη0) (by positivity)
                  zero_le_one
            _ < 1 := by rw [one_mul]; exact hηC
        nlinarith [(abs_lt.1 this).2]
      have hz0 : ∀ z, |z - (ε + b) / 2| < 1 / 2 → (b - ε) / 2 + m ≤ |z - (ε + b) / 2| →
          w (z, y) = 0 := fun z hz hz' => by
        simp [hw, hφv z hz, f.zero_of_le_dist (x := z - (ε + b) / 2)
          (by rwa [Real.dist_eq, sub_zero])]
      have l0 := hmono (show ε - m < x₁ by linarith)
      have l1 := hmono (show x₁ < b + m by linarith)
      simp only at l0 l1
      rw [hz0 (ε - m) (by rw [abs_lt]; constructor <;> linarith)
        (le_trans (le_of_eq (by ring)) (neg_le_abs _)), add_zero] at l0
      rw [hz0 (b + m) (by rw [abs_lt]; constructor <;> linarith)
        (le_trans (le_of_eq (by ring)) (le_abs_self _)), add_zero] at l1
      exact ⟨by linarith, by linarith⟩
  have hPg : ∀ P : Set F, P ⊆ Uᶜ ∪ ⋃ k ∈ ({j}ᶜ : Set (ZMod n)), N.core k →
      IsSmoothlyIsotopicToId (𝓡 2) P g := fun P hP => hgP P fun ⟨x, y⟩ hq => by
    by_contra hne
    obtain ⟨x₁, -, hx1, hxI, hy, heq, -⟩ := hmove x y hne
    rcases hP hq with h | h
    · exact h (heq ▸ hbox x₁ y hxI hy)
    · obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 h
      rw [heq] at hkm
      obtain ⟨ε', η', m', hε', -, hee⟩ := id he
      rw [hee, N.mem_band_iff] at hkm
      have h0 : Real.sin (2 * π * x₁) = 0 := by
        refine (sin_flip_eq_zero_iff hε' m').1 (sin_two_pi_mul_eq_zero_iff.2 ?_)
        rcases hkm with ⟨-, h⟩ | ⟨⟨i, hi⟩, -⟩ | ⟨⟨i, hi⟩, -⟩
        exacts [absurd h hk, ⟨i, .inl hi⟩, ⟨i, .inr hi⟩]
      exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hx1.1])
        (by nlinarith [Real.pi_pos, hx1.2])).ne' h0
  have hgU : ∀ z ∉ U, g z = z := fun z hz => by
    obtain ⟨G, -, -, -, -, -, hfix, -, h1⟩ := hPg Uᶜ subset_union_left
    rw [← h1]; exact hfix 1 z hz
  have hgk : ∀ k, k ≠ j → ∀ z ∈ N.core k, g z = z := fun k hk z hz => by
    obtain ⟨G, -, -, -, -, -, hfix, -, h1⟩ := hPg (N.core k)
      ((subset_biUnion_of_mem (u := N.core) (show k ∈ ({j}ᶜ : Set (ZMod n)) from hk)).trans
        subset_union_right)
    rw [← h1]; exact hfix 1 z hz
  have hsign : ∀ c z, SignType.sign (N.height c (g z)) = SignType.sign (N.height c z) :=
    fun c z => by
    by_cases hz : z ∈ range e
    · obtain ⟨⟨x, y⟩, rfl⟩ := hz
      by_cases hw0 : w (x, y) = 0
      · rw [hge, hw0, zero_smul, add_zero]
      · obtain ⟨x₁, x₂, hx1, -, -, heq, hgeq, hx2⟩ := hmove x y hw0
        rw [hgeq, heq]
        exact he.sign_height_eq hx2 hx1 c
    · rw [hgout z hz]
  have hcore : ∀ k z, g z ∈ N.core k ↔ z ∈ N.core k := fun k z => by
    rcases eq_or_ne k j with rfl | hk
    · by_cases hz : z ∈ range e
      · obtain ⟨⟨x, y⟩, rfl⟩ := hz
        rw [hge, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, he.mem_core_self_iff,
          he.mem_core_self_iff]
      · rw [hgout z hz]
    · refine ⟨fun h => ?_, fun h => by rwa [hgk k hk z h]⟩
      obtain ⟨φ', rfl⟩ := exists_diffeomorph_of_isotopic (hPg ∅ (empty_subset _))
      exact φ'.injective (hgk k hk _ h) ▸ h
  -- as many steps as needed
  have hit : ∀ i : ℕ, i ≤ K → g^[i] (e (b, 0)) = e (b - i * η, 0) := fun i hi => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), hge]
      have hi' : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
      have hKη : (K : ℝ) * η = b - ε := by rw [hη]; field_simp
      have hin : |b - i * η - (ε + b) / 2| ≤ (b - ε) / 2 := by
        rw [abs_le]; constructor <;> nlinarith
      have h1 : φ (b - i * η) = 1 := by
        rw [hφv _ (by linarith), f.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
          exact hin.trans (by show _ ≤ (b - ε) / 2 + m / 2; linarith))]
      congr 1
      ext <;> simp [hw, h1, ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)]
      ring
  have hfixit : ∀ z, g z = z → ∀ i : ℕ, g^[i] z = z := fun z hz i => iterate_fixed hz i
  have hPit : ∀ P : Set F, P ⊆ Uᶜ ∪ ⋃ k ∈ ({j}ᶜ : Set (ZMod n)), N.core k →
      ∀ i : ℕ, IsSmoothlyIsotopicToId (𝓡 2) P g^[i] := fun P hP i => by
    induction i with
    | zero => exact .id P
    | succ i ih => exact ih.comp (hPg P hP)
  have hcit : ∀ (i : ℕ) k z, g^[i] z ∈ N.core k ↔ z ∈ N.core k := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro k z; rw [iterate_succ_apply, ih, hcore]
  have hsit : ∀ (i : ℕ) c z,
      SignType.sign (N.height c (g^[i] z)) = SignType.sign (N.height c z) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro c z; rw [iterate_succ_apply, ih, hsign]
  refine ⟨g^[K], fun z hz => hfixit z (hgU z hz) K, fun P hP => hPit P hP K,
    fun k hk z hz => hfixit z (hgk k hk z hz) K, hcit K, hsit K, ?_⟩
  · rw [hit K le_rfl, show b - (K : ℝ) * η = ε by rw [hη]; field_simp; ring]

end IsCircleBand

end Canon.Necklace

end
