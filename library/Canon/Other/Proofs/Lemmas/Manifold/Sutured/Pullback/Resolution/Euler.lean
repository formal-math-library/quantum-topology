import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Euler
import Canon.Other.Proofs.Lemmas.Manifold.LevelRaise
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Parts
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# The Euler characteristic of a resolution

The zeros of a resolution in a thin cut retract to their part above a small height. That is the
level and the sheet cut open along their crossing and joined across it, so its Euler
characteristic is the sum of theirs.

## Main results

* `Canon.Sutured.Piece.CrossingFrame.IsFine.eventually_hasEulerChar_cut`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ContinuousMap

namespace Canon.Sutured.Piece

section Strips

variable {X : Type} [TopologicalSpace X]

/-- Two strips on either side have together twice the Euler characteristic of one. -/
private theorem hasEulerChar_two_strips {A : Set X} {q : X → ℝ} (hq : Continuous q) {a b : ℝ}
    (ha : 0 ≤ a) {c : ℤ} (h₁ : HasEulerChar ↥(A ∩ {z | q z ∈ Ioo a b}) c)
    (h₂ : HasEulerChar ↥(A ∩ {z | q z ∈ Ioo (-b) (-a)}) c) :
    HasEulerChar ↥(A ∩ {z | a < |q z| ∧ |q z| < b}) (c + c) := by
  have hU : IsOpen {z | 0 < q z} := isOpen_lt continuous_const hq
  have hV : IsOpen {z | q z < 0} := isOpen_lt hq continuous_const
  set B := A ∩ {z | a < |q z| ∧ |q z| < b}
  have e₁ : A ∩ {z | q z ∈ Ioo a b} = B ∩ {z | 0 < q z} := Set.ext fun z =>
    ⟨fun ⟨h, h1, h2⟩ => have hp : 0 < q z := ha.trans_lt h1
      ⟨⟨h, by rw [abs_of_pos hp]; exact h1, by rw [abs_of_pos hp]; exact h2⟩, hp⟩,
    fun ⟨⟨h, h1, h2⟩, hp⟩ => by
      rw [abs_of_pos (show 0 < q z from hp)] at h1 h2
      exact ⟨h, h1, h2⟩⟩
  have e₂ : A ∩ {z | q z ∈ Ioo (-b) (-a)} = B ∩ {z | q z < 0} := Set.ext fun z =>
    ⟨fun ⟨h, h1, h2⟩ => have hp : q z < 0 := h2.trans_le (neg_nonpos.2 ha)
      ⟨⟨h, by rw [abs_of_neg hp]; exact lt_neg.1 h2, by rw [abs_of_neg hp]; exact neg_lt.1 h1⟩,
        hp⟩,
    fun ⟨⟨h, h1, h2⟩, hp⟩ => by
      rw [abs_of_neg (show q z < 0 from hp)] at h1 h2
      exact ⟨h, neg_lt.1 h2, lt_neg.1 h1⟩⟩
  have : IsEmpty ↥(B ∩ ({z | 0 < q z} ∩ {z | q z < 0})) :=
    ⟨fun ⟨z, _, h1, h2⟩ => lt_asymm (show 0 < q z from h1) h2⟩
  simpa using HasEulerChar.of_split hU hV
    (fun z hz => (show q z < 0 ∨ 0 < q z from
      lt_or_gt_of_ne fun h0 => (ha.trans_lt hz.2.1).ne' (by rw [h0, abs_zero])).symm)
    (h₁.of_homeomorph (Homeomorph.setCongr e₁)) (h₂.of_homeomorph (Homeomorph.setCongr e₂))
    hasEulerChar_of_isEmpty

/-- A strip over a set has the Euler characteristic of the set. -/
private theorem hasEulerChar_strip {A G : Set X} {a b : ℝ} (hab : a < b) {c : ℤ}
    (e : Nonempty (↥A ≃ₜ ↥G × Ioo a b)) (hG : HasEulerChar G c) : HasEulerChar A c := by
  have : ContractibleSpace (Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  exact (hG.prod_contractible (Y := Ioo a b)).of_homeomorph e.some.symm

end Strips

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {g : N → ℝ} {F : P.CrossingFrame φ g} {B η ε : ℝ}

namespace CrossingFrame.IsFine

variable (hF : F.IsFine B η ε)
include hF

omit [SigmaCompactSpace N] in
/-- The crossing above the height has an Euler characteristic. -/
theorem exists_hasEulerChar_crossing (hφ : P.IsSheet φ) (hg : P.IsSignedLevel g) :
    ∃ c, HasEulerChar (P.crossing φ g η) c := by
  have hr := F.reach_pos
  have hτ := F.radius_pos
  have hH := P.isCompactSide.contMDiff
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q y := fun hq y => (hq y).mdifferentiableAt (by simp)
  set f : N → ℝ := fun y => P.height y - η
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := hH.sub contMDiff_const
  set C := P.crossing φ g η
  have hC : C = {x | x ∈ {y | 0 < (φ y).re} ∧ (φ x).im = 0 ∧ g x = 0 ∧ 0 ≤ f x} := by
    ext x
    simp only [C, crossing, f, hφ.sheet_eq, mem_ofPred_eq, sub_nonneg]
    exact ⟨fun ⟨⟨h1, _, h2⟩, h3, h4⟩ => ⟨h1, h2, h4, h3⟩, fun ⟨h1, h2, h4, h3⟩ =>
      ⟨⟨h1, hF.height_pos.le.trans h3, h2⟩, h3, h4⟩⟩
  have hkey : ∀ x ∈ C, ∀ a b c : ℝ, ∃ v, mvfderiv (𝓡 3) (fun y => (φ y).im) x v = a ∧
      mvfderiv (𝓡 3) g x v = b ∧ (P.height x ≤ η → mvfderiv (𝓡 3) f x v = c) := by
    rintro x ⟨⟨hxs, h1⟩, -, h0⟩ a b c
    have hu : |(φ x).im| ≤ F.radius ∧ |(φ x).im| ≤ 4 * F.reach ∧ 0 ≤ (φ x).re := by
      rw [h1, Complex.one_im, Complex.one_re, abs_zero]
      exact ⟨hτ.le, by linarith, zero_le_one⟩
    have hgx : |g x| ≤ F.radius ∧ |g x| ≤ 4 * F.reach := by
      rw [h0, abs_zero]; exact ⟨hτ.le, by linarith⟩
    obtain ⟨s1, s2, s3⟩ := F.sheet_deriv x hxs hu.2.2 hu.2.1
    obtain ⟨l1, l2, l3⟩ := F.level_deriv x hxs hgx.2
    let U : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (fun y => (φ y).im) x
    let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) g x
    let H : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) P.height x
    rcases lt_or_ge η (P.height x) with hhigh | hlow
    · refine ⟨a • F.sheetField x + b • F.levelField x, ?_, ?_, fun h => absurd h hhigh.not_ge⟩
      · show U _ = a
        rw [map_add, map_smul, map_smul, show U (F.sheetField x) = 1 from s1,
          show U (F.levelField x) = 0 from l2 hu.1 hu.2.2]
        simp
      · show G _ = b
        rw [map_add, map_smul, map_smul, show G (F.sheetField x) = 0 from s2 hgx.1,
          show G (F.levelField x) = 1 from l1]
        simp
    obtain ⟨k1, k2, k3⟩ := F.height_deriv x hxs (by linarith [hF.height_le])
    have hlow' := hlow.trans hF.height_le_radius
    refine ⟨a • F.sheetField x + b • F.levelField x + c • F.heightField x, ?_, ?_, fun _ => ?_⟩
    · show U _ = a
      rw [map_add, map_add, map_smul, map_smul, map_smul, show U (F.sheetField x) = 1 from s1,
        show U (F.levelField x) = 0 from l2 hu.1 hu.2.2,
        show U (F.heightField x) = 0 from k2 hu.1 hu.2.2]
      simp
    · show G _ = b
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        show G (F.sheetField x) = 0 from s2 hgx.1, show G (F.levelField x) = 1 from l1,
        show G (F.heightField x) = 0 from k3 hgx.1]
      simp
    · obtain ⟨γ, -, -, hγ⟩ := exists_curve_hasDerivAt x
        (a • F.sheetField x + b • F.levelField x + c • F.heightField x)
      refine ((hγ _ (hd hf x)).unique ((hγ _ (hd hH x)).sub_const η)).trans ?_
      show H _ = c
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        show H (F.sheetField x) = 0 from s3 hlow', show H (F.levelField x) = 0 from l3 hlow',
        show H (F.heightField x) = 1 from k1]
      simp
  have hZ := oneManifoldBoundary_pairLevel hφ.contMDiff_im hg.contMDiff hf
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hC
    (fun x hx => (surjective_mfderiv_pair_iff (hd hφ.contMDiff_im x) (hd hg.contMDiff x)).2
      fun a b => let ⟨v, h1, h2, _⟩ := hkey x hx a b 0; ⟨v, h1, h2⟩)
    fun x hx h0 => (surjective_mfderiv_triple_iff (hd hφ.contMDiff_im x) (hd hg.contMDiff x)
      (hd hf x)).2 fun a b c => let ⟨v, h1, h2, h3⟩ := hkey x hx a b c
        ⟨v, h1, h2, h3 (sub_eq_zero.1 h0).le⟩
  have : CompactSpace C := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [show C = P.sheet φ ∩ ({z | η ≤ P.height z} ∩ g ⁻¹' {0}) from rfl]
    exact hφ.isCompact_sheet.inter_right ((isClosed_le continuous_const hH.continuous).inter
      (isClosed_singleton.preimage hg.contMDiff.continuous))
  obtain ⟨c, hc, -⟩ := hZ.exists_hasEulerChar
  exact ⟨c, hc⟩

/-- The level retracts to its part above the height. -/
theorem nonempty_homotopyEquiv_level (hg : P.IsSignedLevel g) :
    Nonempty (↥(P.side ∩ g ⁻¹' {0} ∩ {z | η ≤ P.height z}) ≃ₕ ↥(P.side ∩ g ⁻¹' {0})) := by
  refine nonempty_homotopyEquiv_level_above hg.contMDiff P.isCompactSide.contMDiff
    P.isCompactSide.contMDiff isOpen_univ
    (Set.ext fun x => ⟨fun h => ⟨mem_univ x, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩) hg.isCompact
    fun x hx hle => ?_
  have hx0 : g x = 0 := hx.2
  obtain ⟨l1, -, l3⟩ := F.level_deriv x hx.1 (by rw [hx0, abs_zero]; linarith [F.reach_pos])
  obtain ⟨k1, -, k3⟩ := F.height_deriv x hx.1 (by linarith [hF.height_le, F.reach_pos])
  specialize l3 (hle.trans hF.height_le_radius)
  specialize k3 (by rw [hx0, abs_zero]; exact F.radius_pos.le)
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) g x
  let H : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) P.height x
  refine ⟨(surjective_mfderiv_pair_iff (hg.contMDiff.mdifferentiableAt (by simp))
    (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))).2 fun a b =>
      ⟨a • F.levelField x + b • F.heightField x, ?_, ?_⟩,
    F.heightField x, k3, k1, k1 ▸ zero_lt_one⟩
  · show G _ = a
    rw [map_add, map_smul, map_smul, show G (F.levelField x) = 1 from l1,
      show G (F.heightField x) = 0 from k3]
    simp
  · show H _ = b
    rw [map_add, map_smul, map_smul, show H (F.levelField x) = 0 from l3,
      show H (F.heightField x) = 1 from k1]
    simp

/-- The sheet retracts to its part above the height. -/
theorem nonempty_homotopyEquiv_sheet (hφ : P.IsSheet φ) :
    Nonempty (↥(P.sheet φ ∩ {z | η ≤ P.height z}) ≃ₕ ↥(P.sheet φ)) := by
  refine nonempty_homotopyEquiv_level_above hφ.contMDiff_im P.isCompactSide.contMDiff
    P.isCompactSide.contMDiff
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hφ.sheet_eq
    hφ.isCompact_sheet fun x hx hle => ?_
  have hr := F.reach_pos
  have hu : |(φ x).im| ≤ F.radius ∧ |(φ x).im| ≤ 4 * F.reach ∧ 0 ≤ (φ x).re := by
    rw [hx.2, Complex.one_im, Complex.one_re, abs_zero]
    exact ⟨F.radius_pos.le, by linarith, zero_le_one⟩
  obtain ⟨s1, -, s3⟩ := F.sheet_deriv x hx.1 hu.2.2 hu.2.1
  obtain ⟨k1, k2, -⟩ := F.height_deriv x hx.1 (by linarith [hF.height_le])
  specialize s3 (hle.trans hF.height_le_radius)
  specialize k2 hu.1 hu.2.2
  let U : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (fun y => (φ y).im) x
  let H : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) P.height x
  refine ⟨(surjective_mfderiv_pair_iff (hφ.contMDiff_im.mdifferentiableAt (by simp))
    (P.isCompactSide.contMDiff.mdifferentiableAt (by simp))).2 fun a b =>
      ⟨a • F.sheetField x + b • F.heightField x, ?_, ?_⟩,
    F.heightField x, k2, k1, k1 ▸ zero_lt_one⟩
  · show U _ = a
    rw [map_add, map_smul, map_smul, show U (F.sheetField x) = 1 from s1,
      show U (F.heightField x) = 0 from k2]
    simp
  · show H _ = b
    rw [map_add, map_smul, map_smul, show H (F.sheetField x) = 0 from s3,
      show H (F.heightField x) = 1 from k1]
    simp

/-- The resolution above the height has the Euler characteristics of the level and the sheet
together. -/
theorem hasEulerChar_resolved (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hg : P.IsSignedLevel g) :
    HasEulerChar ↥(P.resolved φ g η ε) (eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) +
      eulerCharacteristic ↥(P.sheet φ)) := by
  have hr := F.reach_pos
  have hε := hF.eps_pos
  have hφc := hφ.contMDiff.continuous
  have hgc := hg.contMDiff.continuous
  obtain ⟨t, ht₀⟩ := hg.exists_hasEulerChar hN (O := univ) isOpen_univ
    (by rw [inter_univ]; exact hg.isCompact)
  have ht := ht₀.of_homeomorph (Homeomorph.setCongr (inter_univ _))
  obtain ⟨s, hs⟩ := hφ.exists_hasEulerChar hN
  rw [ht.eulerCharacteristic_eq, hs.eulerCharacteristic_eq]
  obtain ⟨c, hc⟩ := hF.exists_hasEulerChar_crossing hφ hg
  set T := P.side ∩ g ⁻¹' {0} ∩ {z | η ≤ P.height z}
  set S := P.sheet φ ∩ {z | η ≤ P.height z}
  have hT : HasEulerChar T t := ht.of_homotopyEquiv (hF.nonempty_homotopyEquiv_level hg).some.symm
  have hS : HasEulerChar S s :=
    hs.of_homotopyEquiv (hF.nonempty_homotopyEquiv_sheet hφ).some.symm
  set Far := farRegion φ (F.reach / 2)
  set Near := nearRegion φ F.reach
  have hFar : IsOpen Far := isOpen_farRegion hφc _
  have hNear : IsOpen Near := isOpen_nearRegion hφc _
  have hcov : ∀ z ∈ P.side, z ∈ Far ∪ Near := fun z hz => by
    rcases lt_trichotomy 0 (φ z).re with h | h | h
    · exact (lt_or_ge |(φ z).im| F.reach).symm.imp (fun h' => Or.inr (by linarith))
        fun h' => ⟨h, h'⟩
    · refine Or.inl (Or.inr ?_)
      have := sq_re_add_sq_im hφ hz
      rw [← h] at this
      nlinarith [abs_mul_abs_self (φ z).im, abs_nonneg (φ z).im, F.reach_le, F.radius_le]
    · exact Or.inl (Or.inl h)
  -- the level over the far and the near region
  set A := T ∩ {z | 0 < (φ z).re}
  have hstrip : ∀ a b : ℝ, a < b → -F.reach ≤ a → b ≤ F.reach →
      HasEulerChar ↥(A ∩ {z | (φ z).im ∈ Ioo a b}) c := fun a b hab ha hb =>
    (hasEulerChar_strip hab (hF.nonempty_homeomorph_level_strip hφ fun x hx =>
      abs_le.2 ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩) hc).of_homeomorph
      (Homeomorph.setCongr (Set.ext fun z => and_assoc.symm))
  have hTI : HasEulerChar ↥(T ∩ (Far ∩ Near)) (c + c) :=
    (hasEulerChar_two_strips (Complex.continuous_im.comp hφc) (half_pos hr).le
      (hstrip _ _ (half_lt_self hr) (by linarith) le_rfl)
      (hstrip _ _ (by linarith) le_rfl (by linarith))).of_homeomorph
      (Homeomorph.setCongr (Set.ext fun z => ⟨fun ⟨⟨h, hre⟩, h1, h2⟩ => ⟨h, Or.inr h1, hre, h2⟩,
        fun ⟨h, h1, hre, h2⟩ => ⟨⟨h, hre⟩,
          (h1.resolve_left fun h' => lt_asymm (show (φ z).re < 0 from h') hre), h2⟩⟩))
  have hTN : HasEulerChar ↥(T ∩ Near) c :=
    (hstrip _ _ (neg_lt_self hr) le_rfl le_rfl).of_homeomorph (Homeomorph.setCongr
      (Set.ext fun z => ⟨fun ⟨⟨h, hre⟩, hz⟩ => ⟨h, hre, abs_lt.2 hz⟩,
        fun ⟨h, hre, hz⟩ => ⟨⟨h, hre⟩, abs_lt.1 hz⟩⟩))
  obtain ⟨tF, tN, htF, htN, hte⟩ :=
    hT.exists_split hFar hNear (fun z hz => hcov z hz.1.1) hTI
  -- the sheet where the level function is large and where it is small
  set a := 2 * ε * gaugeRatio F.reach
  have har : 0 < a ∧ a < F.reach := by
    have hr2 : |F.reach| ≤ 1 / 2 := by
      rw [abs_of_pos hr]; linarith [F.reach_le, F.radius_le]
    obtain ⟨-, h2, h3⟩ := gaugeRatio_bounds hr.ne' hr2
    have hκ := h3.2 hr
    rw [abs_of_pos hκ, abs_of_pos hr, le_div_iff₀ hr] at h2
    refine ⟨by positivity, lt_of_mul_lt_mul_right ?_ hr.le⟩
    calc a * F.reach = 2 * ε * (gaugeRatio F.reach * F.reach) := by ring
      _ ≤ 2 * ε * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ < F.reach * F.reach := by
          nlinarith [hF.eps_speed, F.one_le_speed, F.reach_le, F.radius_le, mul_pos hr hr]
  set Big : Set N := {z | a < |g z|}
  set Small : Set N := {z | |g z| < F.reach}
  have hBig : IsOpen Big := isOpen_lt continuous_const hgc.abs
  have hSmall : IsOpen Small := isOpen_lt hgc.abs continuous_const
  have hstrip' : ∀ x y : ℝ, x < y → -F.reach ≤ x → y ≤ F.reach →
      HasEulerChar ↥(S ∩ {z | g z ∈ Ioo x y}) c := fun x y hxy hx hy =>
    hasEulerChar_strip hxy (hF.nonempty_homeomorph_sheet_strip hgc fun w hw =>
      abs_le.2 ⟨hx.trans hw.1.le, hw.2.le.trans hy⟩) hc
  have hSI : HasEulerChar ↥(S ∩ (Big ∩ Small)) (c + c) :=
    (hasEulerChar_two_strips hgc har.1.le (hstrip' _ _ har.2 (by linarith [har.1]) le_rfl)
      (hstrip' _ _ (neg_lt_neg har.2) le_rfl (by linarith [har.1])) :)
  have hSN : HasEulerChar ↥(S ∩ Small) c :=
    (hstrip' _ _ (neg_lt_self hr) le_rfl le_rfl).of_homeomorph (Homeomorph.setCongr
      (Set.ext fun z => and_congr_right fun _ => abs_lt.symm))
  obtain ⟨sB, sS, hsB, hsS, hse⟩ := hS.exists_split hBig hSmall
    (fun z _ => (lt_or_ge a |g z|).imp id fun h => h.trans_lt har.2) hSI
  -- the resolution over the two regions
  set X := P.resolved φ g η ε
  obtain ⟨e, he, -⟩ := hF.exists_homeomorph_far hφ hg.contMDiff
  obtain ⟨e', -⟩ := hF.exists_homeomorph_near hφ hg.contMDiff
  have hXI : HasEulerChar ↥(X ∩ (Far ∩ Near)) (c + c) := hTI.of_homeomorph
    { toFun := fun z => ⟨(e.symm ⟨z.1, z.2.1, z.2.2.1⟩).1,
        (e.symm ⟨z.1, z.2.1, z.2.2.1⟩).2.1, (e.symm ⟨z.1, z.2.1, z.2.2.1⟩).2.2, (he _).1 (by
          rw [e.apply_symm_apply]; exact z.2.2.2)⟩
      invFun := fun z => ⟨(e ⟨z.1, z.2.1, z.2.2.1⟩).1, (e ⟨z.1, z.2.1, z.2.2.1⟩).2.1,
        (e ⟨z.1, z.2.1, z.2.2.1⟩).2.2, (he _).2 z.2.2.2⟩
      left_inv := fun z => Subtype.ext
        (congrArg Subtype.val (e.apply_symm_apply ⟨z.1, z.2.1, z.2.2.1⟩) :)
      right_inv := fun z => Subtype.ext
        (congrArg Subtype.val (e.symm_apply_apply ⟨z.1, z.2.1, z.2.2.1⟩) :)
      continuous_toFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (e.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  have h := HasEulerChar.of_split hFar hNear (fun z hz => hcov z (hF.subset_side hz))
    (htF.of_homeomorph e.symm)
    (hsB.of_homeomorph e'.symm) hXI
  convert h using 1
  linarith [htN.unique hTN, hsS.unique hSN]

/-- In a thin cut the zeros of the resolution have the Euler characteristics of the level and the
sheet together. -/
theorem eventually_hasEulerChar_cut (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hg : P.IsSignedLevel g) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), P.IsAdmissibleWidth φ δ →
      HasEulerChar ↥({x | 0 ≤ P.cutHeight φ δ x} ∩ P.resolution φ g ε ⁻¹' {0})
        (eulerCharacteristic ↥(P.side ∩ g ⁻¹' {0}) + eulerCharacteristic ↥(P.sheet φ)) := by
  obtain ⟨b, hb, hbD⟩ := hF.exists_pos_le_gauge hφ hg.contMDiff
  filter_upwards [Ioc_mem_nhdsGT (mul_pos hb hF.height_pos)] with δ hδ hw
  have hres := contMDiff_resolution (ε := ε) hφ hg.contMDiff
  set A := {x | 0 ≤ P.cutHeight φ δ x} ∩ P.resolution φ g ε ⁻¹' {0}
  have hpos : ∀ x ∈ A, 0 < P.height x ∧ 0 < cutGauge φ x := fun x hx => by
    obtain ⟨h1, h2⟩ := P.cutHeight_nonneg_subset hδ.1 hx.1
    exact ⟨h1, Complex.normSq_pos.2
      (sub_ne_zero.2 fun h => h2 ⟨(show 0 < P.height x from h1).le, h⟩)⟩
  obtain ⟨e⟩ := nonempty_homotopyEquiv_level_above hres
    (contMDiff_cutHeight (P := P) hφ.contMDiff δ) P.isCompactSide.contMDiff isOpen_univ
    (A := A) (c := η) (Set.ext fun x => ⟨fun h => ⟨mem_univ x, h⟩, fun h => h.2⟩)
    (((hw.2 δ ⟨hw.1, le_rfl⟩).1.isCompact).inter_right
      (isClosed_singleton.preimage hres.continuous))
    fun x hx hle => hF.exists_descent hφ hg.contMDiff (hpos x hx).1 (hpos x hx).2 hx.2 hle δ
  refine
    ((hF.hasEulerChar_resolved hN hφ hg).of_homeomorph (Homeomorph.setCongr ?_)).of_homotopyEquiv e
  ext x
  refine ⟨fun ⟨hη, hD, h0⟩ => ⟨⟨?_, h0⟩, hη⟩, fun ⟨hx, hη⟩ => ⟨hη, (hpos x hx).2, hx.2⟩⟩
  show 0 ≤ cutGauge φ x * P.height x - δ
  have hbx := hbD x (hF.height_pos.le.trans hη) hη hD h0
  linarith [hδ.2, mul_le_mul hbx hη hF.height_pos.le hD.le]

end CrossingFrame.IsFine

end Canon.Sutured.Piece

end
