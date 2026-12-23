/-
A compact piece of a curve is pushed off countably many curves by an ambient isotopy.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SmallImages
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing pieces of curves off countably many curves

In a manifold with a parametrisation `q` of an open set by an open subset `W` of a vector space
of dimension at least three, a compact piece `L` of a smooth curve in `W` can be pushed off a
closed set `Γ` which near it consists of countably many smooth curves, by an arbitrarily small
translation cut off outside a compact subset of `W`: the translations that fail form the image of
countably many open subsets of the plane.  A compact set which already misses `Γ` keeps missing
it after a small enough push.

## Main results

* `Manifold.exists_push_avoid`: one push.
* `Manifold.exists_isotopy_avoid`: finitely many pieces of curves are pushed off `Γ` by one
  isotopy.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth function with compact support in an open set of a finite-dimensional space which is
one on a given compact subset of it. -/
theorem exists_cutoff_of_isCompact {L W : Set P} (hL : IsCompact L) (hW : IsOpen W)
    (hLW : L ⊆ W) :
    ∃ (ρ : P → ℝ) (C : Set P), ContDiff ℝ ∞ ρ ∧ IsCompact C ∧ C ⊆ W ∧
      (∀ z ∈ L, ρ z = 1) ∧ ∀ z, z ∉ C → ρ z = 0 := by
  obtain ⟨C, hC, hLC, hCW⟩ := exists_compact_between hL hW hLW
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, P)
    hL.isClosed hLC
  exact ⟨f, C, contMDiff_iff_contDiff.1 f.contMDiff, hC, hCW,
    fun z hz => hf1.self_of_nhdsSet z hz, hf0⟩

/-- The translations that carry a point of a curve onto one of countably many curves are
avoided by translations as small as we please, in dimension at least three. -/
theorem exists_mem_forall_add_ne (hP : 2 < Module.finrank ℝ P) {ι : Type*} [Countable ι]
    {σ : ℝ → P} (hσ : ContDiff ℝ ∞ σ) {c : ι → ℝ → P} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (D i)) {O : Set P} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ v ∈ O, ∀ i, ∀ s ∈ D i, ∀ u, σ u + v ≠ c i s := by
  have h := Skein.dense_compl_iUnion_image_of_contDiffOn (P := ℝ × ℝ) (F := P) (ι := ι)
    (f := fun i q => c i q.1 - σ q.2) (D := fun i => D i ×ˢ univ)
    (fun i => (hD i).prod isOpen_univ)
    (fun i => ((((hc i).comp contDiff_fst.contDiffOn fun q hq => hq.1)).sub
      (hσ.comp contDiff_snd).contDiffOn).of_le (by simp)) (by simpa using hP)
  obtain ⟨v, hvO, hv⟩ := h.inter_open_nonempty O hO hne
  refine ⟨v, hvO, fun i s hs u h' => hv (mem_iUnion.2 ⟨i, (s, u), ⟨hs, mem_univ _⟩, ?_⟩)⟩
  show c i s - σ u = v
  rw [← h', add_sub_cancel_left]

omit [TopologicalSpace M] [T2Space M] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Bijectivity of the implant of a bijective map which fixes the points outside a subset of the
set `W` of parameters. -/
theorem bijective_implantOn {q : P → M} {W : Set P} (hinj : InjOn q W) {h : P → P}
    (hh : Bijective h) (hW : MapsTo h W W) (hid : ∀ z, z ∉ W → h z = z) :
    Bijective (implantOn q W h) := by
  refine ⟨injective_implantOn hinj hh.1 hW, fun x => ?_⟩
  by_cases hx : x ∈ q '' W
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hh.2 z
    by_cases hw : w ∈ W
    · exact ⟨q w, implantOn_apply hinj h hw⟩
    · rw [hid w hw] at hz
      exact absurd hz hw
  · exact ⟨x, implantOn_of_notMem h hx⟩

/-- **One push.**  Let `q` parametrise an open set of `M` by the open set `W` of a vector space
of dimension at least three, `L` be a compact subset of `W` on a smooth curve, and `Γ` a closed
set covered inside `q '' W` by countably many smooth curves.  An isotopy from the identity,
fixing the points outside `q '' W`, moves `q '' L` off `Γ` and keeps a given compact set `K`,
which misses `Γ`, off it. -/
theorem exists_push_avoid (hP : 2 < Module.finrank ℝ P) {q : P → M} {W : Set P} (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ q z) (hinj : InjOn q W)
    {L : Set P} (hL : IsCompact L) (hLW : L ⊆ W) {σ : ℝ → P} (hσ : ContDiff ℝ ∞ σ)
    (hLσ : L ⊆ range σ) {ι : Type*} [Countable ι] {Γ : Set M} (hΓ : IsClosed Γ)
    {c : ι → ℝ → M} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c i) (D i))
    (hΓc : Γ ∩ q '' W ⊆ ⋃ i, c i '' D i) {K : Set M} (hK : IsCompact K) (hKΓ : Disjoint K Γ) :
    ∃ T : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => T p.1 p.2) ∧
      T 0 = Diffeomorph.refl I M ∞ ∧ (∀ x, x ∉ q '' W → ∀ t, T t x = x) ∧
      ∀ x ∈ q '' L ∪ K, T 1 x ∉ Γ := by
  classical
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  obtain ⟨ρ, C, hρ, hC, hCW, hρ1, hρ0⟩ := exists_cutoff_of_isCompact hL hW hLW
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    (HasCompactSupport.intro hC hρ0) hρ (by simp)
  set ε : ℝ := 1 / (2 * ((Lρ : ℝ) + 1)) with hε
  have hεpos : 0 < ε := by positivity
  let b : ContDiffBump (0 : P) := ⟨ε / 2, ε, half_pos hεpos, half_lt_self hεpos⟩
  -- the pushes `z ↦ z + a ρ(z) v` with `|a| ≤ 1` and `‖v‖` small
  set h : (ℝ × P) × P → P :=
    fun p => p.2 + (Real.smoothTransition p.1.1 * b p.1.2 * ρ p.2) • p.1.2 with hh
  have hhs : ContDiff ℝ ∞ h :=
    contDiff_snd.add ((((Real.smoothTransition.contDiff.comp
      (contDiff_fst.comp contDiff_fst)).mul (b.contDiff.comp (contDiff_snd.comp contDiff_fst))).mul
      (hρ.comp contDiff_snd)).smul (contDiff_snd.comp contDiff_fst))
  have hsmall : ∀ w : ℝ × P, ‖(Real.smoothTransition w.1 * b w.2) • w.2‖ ≤ ε := by
    intro w
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.smoothTransition.nonneg _) b.nonneg)]
    by_cases hw : ‖w.2‖ ≤ ε
    · calc Real.smoothTransition w.1 * b w.2 * ‖w.2‖ ≤ 1 * 1 * ‖w.2‖ := by
            gcongr
            · exact b.nonneg
            · exact Real.smoothTransition.le_one _
            · exact b.le_one
        _ ≤ ε := by linarith
    · rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hw).le), mul_zero, zero_mul]
      exact hεpos.le
  have hgen : ∀ w : ℝ × P, ∃ g : P → P, ContDiff ℝ ∞ g ∧ ∃ k : ℝ≥0, k < 1 ∧
      LipschitzWith k g ∧ ∀ z, h (w, z) = z + g z := by
    intro w
    set u := (Real.smoothTransition w.1 * b w.2) • w.2 with hu
    refine ⟨fun z => ρ z • u, hρ.smul contDiff_const, Lρ * ‖u‖₊, ?_, ?_, fun z => ?_⟩
    · rw [← NNReal.coe_lt_coe]
      push_cast
      have h1 : (Lρ : ℝ) * ‖u‖ ≤ Lρ * ε := mul_le_mul_of_nonneg_left (hsmall w) Lρ.coe_nonneg
      have h2 : (Lρ : ℝ) * ε < 1 := by
        rw [hε, mul_one_div, div_lt_one (by positivity)]
        linarith [Lρ.coe_nonneg]
      linarith
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      push_cast
      have h1 : |ρ x - ρ y| ≤ Lρ * ‖x - y‖ := by
        simpa [dist_eq_norm] using hLρ.dist_le_mul x y
      calc |ρ x - ρ y| * ‖u‖ ≤ Lρ * ‖x - y‖ * ‖u‖ := by gcongr
        _ = Lρ * ‖u‖ * ‖x - y‖ := by ring
    · show z + (Real.smoothTransition w.1 * b w.2 * ρ z) • w.2 = z + ρ z • u
      rw [hu, smul_smul, mul_comm (ρ z)]
  have hid : ∀ w, ∀ z ∉ C, h (w, z) = z := fun w z hz => by
    show z + (Real.smoothTransition w.1 * b w.2 * ρ z) • w.2 = z
    rw [hρ0 z hz, mul_zero, zero_smul, add_zero]
  have hbij : ∀ w, Bijective fun z => h (w, z) := fun w => by
    obtain ⟨g, -, k, hk, hgL, hgz⟩ := hgen w
    rw [funext hgz]
    exact (LipschitzPerturbation.homeomorph g hgL hk).bijective
  have hmaps : ∀ w, ∀ z ∈ W, h (w, z) ∈ W := fun w z hz => by
    by_contra hn
    have h1 : h (w, h (w, z)) = h (w, z) := hid w _ fun hc => hn (hCW hc)
    exact hn (by rwa [(hbij w).1 h1])
  have hlocP : ∀ w z, IsLocalDiffeomorphAt 𝓘(ℝ, P) 𝓘(ℝ, P) ∞ (fun z => h (w, z)) z := by
    intro w z
    obtain ⟨g, hg, k, hk, hgL, hgz⟩ := hgen w
    rw [funext hgz]
    exact Diffeomorph.isLocalDiffeomorph
      { toEquiv := (LipschitzPerturbation.homeomorph g hgL hk).toEquiv
        contMDiff_toFun :=
          (LipschitzPerturbation.contDiff_homeomorph hgL hk hg).contMDiff
        contMDiff_invFun :=
          (LipschitzPerturbation.contDiff_homeomorph_symm hgL hk (by simp) hg).contMDiff } z
  set F : ℝ × P → M → M := fun w => implantOn q W fun z => h (w, z) with hF
  have hFs : ContMDiff (𝓘(ℝ, ℝ × P).prod I) I ∞ (fun p : (ℝ × P) × M => F p.1 p.2) :=
    contMDiff_implantOn hW hq hinj hC hCW hhs hid hmaps
  -- the condition to keep `K` off `Γ` is open in the translation
  have hOo : IsOpen {v : P | ∀ x ∈ K, F (1, v) x ∉ Γ} := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hcont : Continuous fun r : P × M => F (1, r.1) r.2 :=
      hFs.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    exact (hΓ.isOpen_compl.preimage hcont).mem_nhds (x := (v, x)) (hv x hx)
  have hO0 : (0 : P) ∈ {v : P | ∀ x ∈ K, F (1, v) x ∉ Γ} := fun x hx => by
    have h0 : F (1, 0) x = x := by
      show implantOn q W (fun z => h ((1, 0), z)) x = x
      have e : (fun z => h (((1 : ℝ), (0 : P)), z)) = fun z => z := funext fun z => by
        show z + _ • (0 : P) = z
        rw [smul_zero, add_zero]
      rw [e, implantOn_id hinj]
    rw [h0]
    exact hKΓ.notMem_of_mem_left hx
  -- the curves read in the parameters
  have hopen : ∀ i, IsOpen (D i ∩ c i ⁻¹' (q '' W)) := fun i =>
    (hc i).continuousOn.isOpen_inter_preimage (hD i) (isOpen_image_of_isLocalDiffeomorphAt hW hq)
  have hcP : ∀ i, ContDiffOn ℝ ∞ (invFunOn q W ∘ c i) (D i ∩ c i ⁻¹' (q '' W)) := by
    intro i
    refine contMDiffOn_iff_contDiffOn.1 fun s hs => ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨z, hz, hzs⟩ := hs.2
    refine ContMDiffAt.comp s ?_ ((hc i).contMDiffAt ((hD i).mem_nhds hs.1))
    rw [← hzs]
    exact (isLocalDiffeomorphAt_invFunOn hW hinj hz (hq z hz)).contMDiffAt
  obtain ⟨v, ⟨hvK, hvε⟩, hv⟩ := exists_mem_forall_add_ne hP hσ hopen hcP
    (hOo.inter Metric.isOpen_ball) ⟨0, hO0, Metric.mem_ball_self (half_pos hεpos)⟩
  have hloc : ∀ t, IsLocalDiffeomorph I I ∞ (F (t, v)) := fun t x =>
    isLocalDiffeomorphAt_implantOn hW hq hinj hC hCW (hlocP _) (hid _) (fun z => hmaps _ z) x
  have hFbij : ∀ t, Bijective (F (t, v)) := fun t =>
    bijective_implantOn hinj (hbij _) (fun z => hmaps _ z) fun z hz => hid _ z fun hc =>
      hz (hCW hc)
  refine ⟨fun t => (hloc t).diffeomorphOfBijective (hFbij t), ?_, ?_, fun x hx t => ?_, ?_⟩
  · exact hFs.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd)
  · refine Diffeomorph.ext fun x => ?_
    show F (0, v) x = x
    have e : (fun z => h (((0 : ℝ), v), z)) = fun z => z := funext fun z => by
      show z + (Real.smoothTransition 0 * _ * _) • v = z
      rw [Real.smoothTransition.zero, zero_mul, zero_mul, zero_smul, add_zero]
    show implantOn q W (fun z => h ((0, v), z)) x = x
    rw [e, implantOn_id hinj]
  · show F (t, v) x = x
    exact implantOn_of_notMem _ hx
  · rintro x (⟨z, hz, rfl⟩ | hx)
    · show F (1, v) (q z) ∉ Γ
      have hmem : h ((1, v), z) ∈ W := hmaps _ z (hLW hz)
      have hval : h ((1, v), z) = z + v := by
        show z + (Real.smoothTransition 1 * b v * ρ z) • v = z + v
        rw [Real.smoothTransition.one, hρ1 z hz, mul_one, one_mul,
          b.one_of_mem_closedBall (Metric.ball_subset_closedBall hvε), one_smul]
      rw [show F (1, v) (q z) = q (h ((1, v), z)) from implantOn_apply hinj _ (hLW hz)]
      intro hΓz
      obtain ⟨i, s, hs, hsz⟩ := mem_iUnion.1 (hΓc ⟨hΓz, mem_image_of_mem q hmem⟩)
      obtain ⟨u, rfl⟩ := hLσ hz
      refine hv i s ⟨hs, by rw [mem_preimage, hsz]; exact mem_image_of_mem q hmem⟩ u ?_
      show σ u + v = invFunOn q W (c i s)
      rw [hsz, hinj.leftInvOn_invFunOn hmem, hval]
    · exact hvK x hx

/-- **Finitely many pieces of curves are pushed off countably many curves.**  For finitely many
compact pieces `q j '' L j` of curves in parametrised open sets contained in `N` and a closed set
`Γ` covered inside `N` by countably many smooth curves, an isotopy from the identity which fixes
the points outside `N` moves all pieces off `Γ`. -/
theorem exists_isotopy_avoid (hP : 2 < Module.finrank ℝ P) {N : Set M} :
    ∀ {n : ℕ} {q : Fin n → P → M} {W L : Fin n → Set P} {σ : Fin n → ℝ → P},
      (∀ j, IsOpen (W j)) → (∀ j, ∀ z ∈ W j, IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ (q j) z) →
      (∀ j, InjOn (q j) (W j)) → (∀ j, q j '' W j ⊆ N) →
      (∀ j, IsCompact (L j)) → (∀ j, L j ⊆ W j) → (∀ j, ContDiff ℝ ∞ (σ j)) →
      (∀ j, L j ⊆ range (σ j)) →
      ∀ {ι : Type*} [Countable ι] {Γ : Set M}, IsClosed Γ →
      ∀ {c : ι → ℝ → M} {D : ι → Set ℝ}, (∀ i, IsOpen (D i)) →
      (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c i) (D i)) → Γ ∩ N ⊆ ⋃ i, c i '' D i →
      ∃ T : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => T p.1 p.2) ∧
        T 0 = Diffeomorph.refl I M ∞ ∧ (∀ x, x ∉ N → ∀ t, T t x = x) ∧
        ∀ j, ∀ z ∈ L j, T 1 (q j z) ∉ Γ := by
  intro n
  induction n with
  | zero =>
    intro q W L σ _ _ _ _ _ _ _ _ ι _ Γ _ c D _ _ _
    exact ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, fun _ _ _ => rfl,
      fun j => j.elim0⟩
  | succ n ih =>
    intro q W L σ hW hq hinj hqN hL hLW hσ hLσ ι _ Γ hΓ c D hD hc hΓc
    obtain ⟨T₁, hT₁, hT₁0, hT₁N, hT₁L⟩ := ih (fun j => hW j.succ) (fun j => hq j.succ)
      (fun j => hinj j.succ) (fun j => hqN j.succ) (fun j => hL j.succ) (fun j => hLW j.succ)
      (fun j => hσ j.succ) (fun j => hLσ j.succ) hΓ hD hc hΓc
    have hKc : IsCompact (⋃ j : Fin n, q j.succ '' L j.succ) :=
      isCompact_iUnion fun j => (hL j.succ).image_of_continuousOn fun z hz =>
        (hq j.succ z (hLW _ hz)).contMDiffAt.continuousAt.continuousWithinAt
    obtain ⟨T₂, hT₂, hT₂0, hT₂N, hT₂L⟩ := exists_push_avoid hP (hW 0) (hq 0) (hinj 0) (hL 0)
      (hLW 0) (hσ 0) (hLσ 0) (hΓ.preimage (T₁ 1).continuous)
      (c := fun i => (T₁ 1).symm ∘ c i) hD
      (fun i => (T₁ 1).symm.contMDiff.comp_contMDiffOn (hc i)) (fun x hx => by
        have hN : T₁ 1 x ∈ N := by
          by_contra hn
          have h1 : T₁ 1 (T₁ 1 x) = T₁ 1 x := hT₁N _ hn 1
          have h2 : T₁ 1 x = x := (T₁ 1).injective h1
          exact hn (by rw [h2]; exact hqN 0 hx.2)
        obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 (hΓc ⟨hx.1, hN⟩)
        refine mem_iUnion.2 ⟨i, s, hs, ?_⟩
        show (T₁ 1).symm (c i s) = x
        rw [he]
        exact (T₁ 1).symm_apply_apply x) hKc
      (disjoint_left.2 fun x hx hx' => by
        obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
        exact hT₁L j z hz hx')
    refine ⟨fun t => (T₂ t).trans (T₁ t), hT₁.comp (contMDiff_fst.prodMk hT₂), ?_,
      fun x hx t => ?_, fun j z hz => ?_⟩
    · refine Diffeomorph.ext fun x => ?_
      show T₁ 0 (T₂ 0 x) = x
      rw [hT₂0, hT₁0]
      rfl
    · show T₁ t (T₂ t x) = x
      rw [hT₂N x (fun h => hx (hqN 0 h)) t, hT₁N x hx t]
    · show T₁ 1 (T₂ 1 (q j z)) ∉ Γ
      refine Fin.cases (motive := fun j => ∀ z ∈ L j, T₂ 1 (q j z) ∉ T₁ 1 ⁻¹' Γ) ?_ ?_ j z hz
      · exact fun z hz => hT₂L _ (Or.inl (mem_image_of_mem _ hz))
      · exact fun i z hz => hT₂L _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩))

end Manifold
