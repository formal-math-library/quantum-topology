import Canon.Other.Proofs.Lemmas.Manifold.FamilyMotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Parallel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Motions along a path of sheets

A smooth path of sheets, also of pieces with the same sets, is followed by motions that fix
everything away from the pieces: one of them carries the sets of the pieces and the sheets, so also
the rim circles parallel to filled sutures, and one carries the rounded cuts of a varying
admissible width.

## Main definitions

* `Canon.Sutured.Piece.filmEnd`: the filled sutures and the rim circles parallel to them.
* `Canon.Sutured.Piece.IsSheetPath`: a path of sheets of one piece.
* `Canon.Sutured.Piece.IsSheetFamily`: sheets of a family of pieces with the same sets.

## Main results

* `Canon.Sutured.Piece.IsSheetPath.exists_trans`
* `Canon.Sutured.Piece.IsSheetFamily.exists_endMotion`
* `Canon.Sutured.Piece.IsSheetFamily.exists_cutMotion`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Where the films of the sutures of small cuts may end on something filled: the filled sutures
and the rim circles parallel to them. -/
def filmEnd (P : Piece N) (φ : N → ℂ) : Set N := P.filled ∪ {y | P.IsParallelToFilled φ y}

/-- A smooth family of sheets of `P` over the unit interval. -/
structure IsSheetPath (P : Piece N) (Φ : ℝ → N → ℂ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2
  isSheet : ∀ u ∈ Icc (0 : ℝ) 1, P.IsSheet (Φ u)

/-- A smooth family, over all times, of sheets of pieces with the same sets. -/
structure IsSheetFamily (P : ℝ → Piece N) (Φ : ℝ → N → ℂ) : Prop where
  height : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (P p.1).height p.2
  sign : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (P p.1).sign p.2
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2
  hasSameSets : ∀ s, HasSameSets (P 0) (P s)
  isSheet : ∀ s, (P s).IsSheet (Φ s)

variable {P : Piece N} {φ : N → ℂ}

/-- A sheet is a constant path of sheets. -/
theorem IsSheetPath.const (h : P.IsSheet φ) : P.IsSheetPath fun _ => φ :=
  ⟨h.contMDiff.comp contMDiff_snd, fun _ _ => h⟩

/-- A path of sheets may be run backwards. -/
theorem IsSheetPath.reverse {Φ : ℝ → N → ℂ} (h : P.IsSheetPath Φ) :
    P.IsSheetPath fun u => Φ (1 - u) :=
  ⟨h.contMDiff.comp ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd),
    fun u hu => h.isSheet _ ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩

theorem filmEnd_subset : P.filmEnd φ ⊆ P.sutures ∪ P.rim φ :=
  union_subset (fun _ hx => .inl (P.filled_subset hx)) fun _ hx => .inr hx.1

/-- The parallelism depends on the rim alone. -/
theorem isParallelToFilled_congr {ψ : N → ℂ} (h : P.rim ψ = P.rim φ) {x : N} :
    P.IsParallelToFilled ψ x ↔ P.IsParallelToFilled φ x := by
  simp only [IsParallelToFilled, h]

/-- Two paths of sheets that meet make one path from the start of the first to the end of the
second. -/
theorem IsSheetPath.exists_trans {Φ Ψ : ℝ → N → ℂ} (hΦ : P.IsSheetPath Φ) (hΨ : P.IsSheetPath Ψ)
    (h : Φ 1 = Ψ 0) : ∃ Θ : ℝ → N → ℂ, P.IsSheetPath Θ ∧ Θ 0 = Φ 0 ∧ Θ 1 = Ψ 1 := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hr : ∀ {X : ℝ → N → ℂ}, P.IsSheetPath X → ∀ c : ℝ,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
        fun p : ℝ × N => X (Real.smoothTransition (2 * p.1 - c)) p.2 := fun hX c =>
    hX.contMDiff.comp (((hst.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨fun u x => Φ (Real.smoothTransition (2 * u - 0)) x +
    Ψ (Real.smoothTransition (2 * u - 1)) x - Φ 1 x, ⟨((hr hΦ 0).add (hr hΨ 1)).sub
      ((hΦ.isSheet 1 ⟨zero_le_one, le_rfl⟩).contMDiff.comp contMDiff_snd), fun u _ => ?_⟩,
    funext fun x => ?_, funext fun x => ?_⟩
  · rcases le_total u (1 / 2) with hu | hu
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * u - 1 ≤ 0), ← h]
      simpa using hΦ.isSheet _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * u - 0)]
      simpa using hΨ.isSheet _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · simp [Real.smoothTransition.zero_of_nonpos, ← h]
  · norm_num [Real.smoothTransition.one_of_one_le]

variable [IsManifold (𝓡 3) ∞ N]

/-- A set that is a union of components of a curve on the edge is closed. -/
private theorem IsCurve.isClosed_of_components {A S : Set N} (hA : P.IsCurve A) (hS : S ⊆ A)
    (hSc : ∀ x ∈ S, connectedComponentIn A x ⊆ S) : IsClosed S := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxA : x ∈ A := closure_minimal hS hA.isClosed hx
  obtain ⟨O, hO, hxO, hOc⟩ := hA.exists_nhds_subset_component hxA
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hx O hO hxO
  refine hSc y hy ?_
  rw [← connectedComponentIn_eq (hOc ⟨hS hy, hyO⟩)]
  exact mem_connectedComponentIn hxA

/-- The filled end of the films and the rest of the sutures and the rim are compact. -/
theorem IsSheet.isCompact_filmEnd (hφ : P.IsSheet φ) :
    IsCompact (P.filmEnd φ) ∧ IsCompact ((P.sutures ∪ P.rim φ) \ P.filmEnd φ) := by
  have hr : P.IsCurve (P.rim φ) := (P.isCurve_rim hφ).1
  have hcl : IsClosed {y | P.IsParallelToFilled φ y} :=
    hr.isClosed_of_components (fun _ hy => hy.1) fun _ hy _ hz => hy.of_mem_component hz
  have hcl' : IsClosed (P.rim φ \ {y | P.IsParallelToFilled φ y}) := by
    refine hr.isClosed_of_components sdiff_subset fun x hx y hy =>
      ⟨connectedComponentIn_subset _ _ hy, fun h => hx.2 ?_⟩
    refine h.of_mem_component ?_
    rw [← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hx.1
  have heq : (P.sutures ∪ P.rim φ) \ P.filmEnd φ =
      (P.sutures \ P.filled) ∪ (P.rim φ \ {y | P.IsParallelToFilled φ y}) := by
    ext y
    refine ⟨fun h => h.1.imp (fun hs => ⟨hs, fun hf => h.2 (.inl hf)⟩)
      fun hr => ⟨hr, fun hf => h.2 (.inr hf)⟩, ?_⟩
    rintro (⟨hs, hf⟩ | ⟨hr, hf⟩)
    · exact ⟨.inl hs, fun h => h.elim hf fun hp => hp.sign_ne_zero hs.2⟩
    · exact ⟨.inr hr, fun h => h.elim (fun hF => hφ.ne_one_of_filled y hF hr.2) hf⟩
  refine ⟨(P.isCompact_sutures.of_isClosed_subset P.isClosed_filled P.filled_subset).union
    (P.isCompact_edge.of_isClosed_subset hcl fun y hy => hy.1.1), ?_⟩
  rw [heq]
  exact (P.isCompact_sutures.of_isClosed_subset P.isCurve_sutures_diff_filled.isClosed
    sdiff_subset).union (P.isCompact_edge.of_isClosed_subset hcl' fun y hy => hy.1.1)

variable [T2Space N] [SigmaCompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A continuous function whose zero state does not change keeps its sign. -/
private theorem pos_iff_pos_of_zero_iff {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 ↔ f 0 = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < f t ↔ 0 < f 0 := by
  rcases eq_or_ne (f 0) 0 with h | h
  · simp [h, (h0 t ht).2 h]
  have hne : ∀ s ∈ Icc (0 : ℝ) t, f s ≠ 0 := fun s hs hz =>
    h ((h0 s ⟨hs.1, hs.2.trans ht.2⟩).1 hz)
  constructor <;> intro hpos <;> by_contra! hle
  · obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc ht.1 hf.continuousOn ⟨hle, hpos.le⟩
    exact hne s hs hzs
  · obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc' ht.1 hf.continuousOn ⟨hle, hpos.le⟩
    exact hne s hs hzs

variable {P : ℝ → Piece N} {Φ : ℝ → N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
theorem IsSheetFamily.side_eq (h : IsSheetFamily P Φ) (s : ℝ) : (P s).side = (P 0).side :=
  (h.hasSameSets s).side_eq

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A sheet gives the constant family. -/
theorem IsSheet.isSheetFamily {P : Piece N} (hφ : P.IsSheet φ) :
    IsSheetFamily (fun _ => P) fun _ => φ :=
  ⟨P.isCompactSide.contMDiff.comp contMDiff_snd, P.contMDiff_sign.comp contMDiff_snd,
    hφ.contMDiff.comp contMDiff_snd, fun _ => HasSameSets.refl P, fun _ => hφ⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A path of sheets, held still before and after the unit interval, is a family. -/
theorem IsSheetPath.isSheetFamily {P : Piece N} {Φ : ℝ → N → ℂ} (h : P.IsSheetPath Φ) :
    IsSheetFamily (fun _ => P) fun s => Φ (Real.smoothTransition s) :=
  ⟨P.isCompactSide.contMDiff.comp contMDiff_snd, P.contMDiff_sign.comp contMDiff_snd,
    h.contMDiff.comp
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd), fun _ => HasSameSets.refl P,
    fun s => h.isSheet _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩⟩

/-- A motion follows the sets of the pieces and the sheets along a path of sheets, and near the rim
it keeps the side of the sheet. -/
theorem IsSheetFamily.exists_endMotion (h : IsSheetFamily P Φ) {W : Set N} (hW : IsOpen W)
    (hPW : (P 0).side ⊆ W) :
    ∃ r : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), Continuous (fun p : ℝ × N => r p.1 p.2) ∧
      Continuous (fun p : ℝ × N => (r p.1).symm p.2) ∧ (∀ x, r 0 x = x) ∧
      (∀ t, ∀ x ∉ W, r t x = x) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        HasSameSets (P 0) ((P t).comap (r t)) ∧
        (∀ x, r t x ∈ (P t).sheet (Φ t) ↔ x ∈ (P 0).sheet (Φ 0)) ∧
        ∀ x ∈ (P 0).rim (Φ 0), ∀ᶠ y in 𝓝 x, (P 0).height y = 0 →
          ((Φ t (r t y)).im < 0 ↔ (Φ 0 y).im < 0) ∧
            (0 < (Φ t (r t y)).im ↔ 0 < (Φ 0 y).im) := by
  set H : ℝ × N → ℝ := fun p => (P p.1).height p.2
  set S : ℝ × N → ℝ := fun p => (P p.1).sign p.2
  set V : ℝ × N → ℝ := fun p => (Φ p.1 p.2).im
  have hV : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ V :=
    Complex.imCLM.contDiff.contMDiff.comp h.contMDiff
  set Z : Fin 3 → Set (ℝ × N) :=
    ![{p | H p = 0}, {p | H p = 0 ∧ S p = 0}, {p | 0 ≤ H p ∧ Φ p.1 p.2 = 1}]
  have hσ : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (![H, S, V] i) := by
    intro i; fin_cases i
    exacts [h.height, h.sign, hV]
  have hZ : ∀ i, IsClosed (Z i) := by
    intro i; fin_cases i
    exacts [isClosed_eq h.height.continuous continuous_const,
      (isClosed_eq h.height.continuous continuous_const).inter
        (isClosed_eq h.sign.continuous continuous_const),
      (isClosed_le continuous_const h.height.continuous).inter
        (isClosed_eq h.contMDiff.continuous continuous_const)]
  have hZL : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ (P 0).side := by
    intro i p hp _
    have h0 : 0 ≤ H p := by
      fin_cases i
      exacts [le_of_eq (Eq.symm hp), le_of_eq hp.1.symm, hp.1]
    exact (h.side_eq p.1).le h0
  have hZ0 : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 → ![H, S, V] i p = 0 := by
    intro i p hp _
    fin_cases i
    · exact hp
    · exact hp.2
    · show (Φ p.1 p.2).im = 0
      simp [show Φ p.1 p.2 = 1 from hp.2]
  have hind : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (P 0).side, ∀ v : Fin 3 → ℝ,
      ∃ u : TangentSpace (𝓡 3) x, ∀ i, (s, x) ∈ Z i →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ![H, S, V] i (s, y)) x u = v i := by
    intro s _ x _ v
    have hh := ((P s).isCompactSide.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hs := ((P s).contMDiff_sign x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hv := ((h.isSheet s).contMDiff_im x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    by_cases h0 : (P s).height x = 0
    swap
    · by_cases h2 : 0 ≤ (P s).height x ∧ Φ s x = 1
      · obtain ⟨w, a⟩ := exists_mfderiv_single ((h.isSheet s).regular x h2.1 h2.2) (v 2)
        refine ⟨w, fun i hi => ?_⟩
        fin_cases i
        exacts [absurd hi h0, absurd hi.1 h0, a]
      · exact ⟨0, fun i hi => absurd hi (by fin_cases i; exacts [h0, fun h' => h0 h'.1, h2])⟩
    by_cases h1 : (P s).sign x = 0 <;> by_cases h2 : Φ s x = 1
    · obtain ⟨w, a, b, c⟩ := exists_mfderiv_triple hh hs hv
        ((h.isSheet s).transverse_sutures x h0 h1 h2) (v 0) (v 1) (v 2)
      exact ⟨w, fun i _ => by fin_cases i <;> assumption⟩
    · obtain ⟨w, a, b⟩ := exists_mfderiv_pair hh hs
        ((P s).transverse x h0 (by simp [h1])) (v 0) (v 1)
      refine ⟨w, fun i hi => ?_⟩
      fin_cases i
      exacts [a, b, absurd hi.2 h2]
    · obtain ⟨w, a, c⟩ := exists_mfderiv_pair hh hv ((h.isSheet s).transverse x h0 h2) (v 0) (v 2)
      refine ⟨w, fun i hi => ?_⟩
      fin_cases i
      exacts [a, absurd hi.2 h1, c]
    · obtain ⟨w, a⟩ := exists_mfderiv_single ((P s).isCompactSide.regular x h0) (v 0)
      refine ⟨w, fun i hi => ?_⟩
      fin_cases i
      exacts [a, absurd hi.2 h1, absurd hi.2 h2]
  have hZloc : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 →
      ∀ᶠ q in 𝓝 p, (∀ k, p ∈ Z k → ![H, S, V] k q = 0) → q ∈ Z i := by
    intro i p hp _
    fin_cases i
    · exact Eventually.of_forall fun q hq => hq 0 hp
    · exact Eventually.of_forall fun q hq => ⟨hq 0 hp.1, hq 1 hp⟩
    · have hre : ∀ᶠ q in 𝓝 p, 0 < (Φ q.1 q.2).re :=
        ((Complex.continuous_re.comp h.contMDiff.continuous).tendsto p).eventually_const_lt
          (by simp [show Φ p.1 p.2 = 1 from hp.2])
      have hH : ∀ᶠ q in 𝓝 p, 0 < H p → 0 < H q := eventually_imp_distrib_left.2 fun h' =>
        (h.height.continuous.tendsto p).eventually_const_lt h'
      filter_upwards [hre, hH] with q hq hqH hzero
      have hnn : 0 ≤ H q := by
        rcases (show 0 ≤ H p from hp.1).eq_or_lt with h0 | h0
        · exact (hzero 0 h0.symm).ge
        · exact (hqH h0).le
      exact ⟨hnn, (h.isSheet q.1).eq_one_of_im_eq_zero hnn (hzero 2 hp) hq.le⟩
  obtain ⟨r, hr, hr', hr0, hfix, hrZ⟩ := exists_motion_of_family (E := EuclideanSpace ℝ (Fin 3))
    hσ hZ (P 0).isCompact_side hW hPW hZL hZ0 hind hZloc
  have hcx : ∀ y, Continuous fun s => r s y := fun y =>
    hr.comp (continuous_id.prodMk continuous_const)
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, (P s).height (r s y) = 0 ↔ (P 0).height y = 0 :=
    fun s hs y => hrZ s hs 0 y
  have hsut : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, r s y ∈ (P s).sutures ↔ y ∈ (P 0).sutures :=
    fun s hs y => hrZ s hs 1 y
  have hsheet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, r s y ∈ (P s).sheet (Φ s) ↔ y ∈ (P 0).sheet (Φ 0) :=
    fun s hs y => hrZ s hs 2 y
  refine ⟨r, hr, hr', hr0, hfix, fun t ht => ⟨?_, hsheet t ht, fun x hx => ?_⟩⟩
  swap
  · -- near the rim the imaginary part vanishes on the rim only
    have hre : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (Φ s (r s y)).re := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hc : Continuous fun p : N × ℝ => (Φ p.2 (r p.2 p.1)).re :=
        Complex.continuous_re.comp (h.contMDiff.continuous.comp
          (continuous_snd.prodMk (hr.comp continuous_swap)))
      refine (hc.tendsto (x, s)).eventually_const_lt ?_
      show 0 < (Φ s (r s x)).re
      rw [((hsheet s hs x).2 ⟨hx.1.ge, hx.2⟩).2, Complex.one_re]
      exact one_pos
    filter_upwards [hre] with y hy hy0
    have hzero : ∀ s ∈ Icc (0 : ℝ) 1, (Φ s (r s y)).im = 0 ↔ (Φ 0 (r 0 y)).im = 0 := by
      have key : ∀ s ∈ Icc (0 : ℝ) 1,
          (Φ s (r s y)).im = 0 ↔ r s y ∈ (P s).sheet (Φ s) := fun s hs =>
        ⟨fun hi => ⟨((hedge s hs y).2 hy0).ge, (h.isSheet s).eq_one_of_im_eq_zero
          ((hedge s hs y).2 hy0).ge hi (hy s hs).le⟩, fun hs' => by simp [hs'.2]⟩
      intro s hs
      rw [key s hs, key 0 (left_mem_Icc.2 zero_le_one), hsheet s hs y, hr0]
    have hc : Continuous fun s => (Φ s (r s y)).im :=
      hV.continuous.comp (continuous_id.prodMk (hcx y))
    constructor
    · have := pos_iff_pos_of_zero_iff hc.neg (fun u hu => by simpa using hzero u hu) ht
      simpa [hr0] using this
    · simpa [hr0] using pos_iff_pos_of_zero_iff hc hzero ht
  have hpos : ∀ y, (0 < (P t).height (r t y) ↔ 0 < (P 0).height y) ∧
      ((P 0).height y = 0 → (0 < (P t).sign (r t y) ↔ 0 < (P 0).sign y)) := by
    refine fun y => ⟨?_, fun hy => ?_⟩
    · have := pos_iff_pos_of_zero_iff
        (h.height.continuous.comp (continuous_id.prodMk (hcx y)))
        (fun u hu => by simpa [hr0] using hedge u hu y) ht
      simpa [hr0] using this
    · have := pos_iff_pos_of_zero_iff
        (h.sign.continuous.comp (continuous_id.prodMk (hcx y)))
        (fun u hu => by
          simp only [comp_apply, id_eq, hr0]
          exact ⟨fun h0 => ((hsut u hu y).1 ⟨(hedge u hu y).2 hy, h0⟩).2,
            fun h0 => ((hsut u hu y).2 ⟨hy, h0⟩).2⟩) ht
      simpa [hr0] using this
  have hfilled : ∀ y, r t y ∈ (P 0).filled ↔ y ∈ (P 0).filled := by
    intro y
    by_cases hy : y ∈ (P 0).sutures
    · have hc : r t y ∈ connectedComponentIn (P 0).sutures y := by
        refine (isPreconnected_Icc.image _ (hcx y).continuousOn).subset_connectedComponentIn
          ⟨0, left_mem_Icc.2 zero_le_one, hr0 y⟩ ?_ (mem_image_of_mem _ ht)
        rintro _ ⟨u, hu, rfl⟩
        rw [← (h.hasSameSets u).sutures_eq]
        exact (hsut u hu y).2 hy
      refine ⟨fun hf => ?_, fun hf => (P 0).filled_components y hf hc⟩
      refine (P 0).filled_components _ hf ?_
      show y ∈ connectedComponentIn (P 0).sutures (r t y)
      rw [← connectedComponentIn_eq hc]
      exact mem_connectedComponentIn hy
    · refine iff_of_false (fun hf => hy ?_) fun hf => hy ((P 0).filled_subset hf)
      exact (hsut t ht y).1 ((h.hasSameSets t).sutures_eq.ge ((P 0).filled_subset hf))
  refine ⟨Set.ext fun y => ?_, Set.ext fun y => ?_, Set.ext fun y => ?_, Set.ext fun y => ?_⟩
  · show 0 ≤ (P t).height (r t y) ↔ 0 ≤ (P 0).height y
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, @eq_comm _ 0 ((P 0).height y),
      (hpos y).1, hedge t ht y]
  · show (P t).height (r t y) = 0 ∧ 0 ≤ (P t).sign (r t y) ↔
      (P 0).height y = 0 ∧ 0 ≤ (P 0).sign y
    rw [hedge t ht y]
    refine and_congr_right fun hy => ?_
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hpos y).2 hy]
    exact or_congr Iff.rfl ⟨fun h0 => ((hsut t ht y).1 ⟨(hedge t ht y).2 hy, h0.symm⟩).2.symm,
      fun h0 => ((hsut t ht y).2 ⟨hy, h0.symm⟩).2.symm⟩
  · show (P t).height (r t y) = 0 ∧ (P t).sign (r t y) ≤ 0 ↔
      (P 0).height y = 0 ∧ (P 0).sign y ≤ 0
    rw [hedge t ht y]
    exact and_congr_right fun hy => by rw [← not_lt, ← not_lt, (hpos y).2 hy]
  · show r t y ∈ (P t).filled ↔ y ∈ (P 0).filled
    rw [(h.hasSameSets t).filled_eq]
    exact hfilled y

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A diffeomorphism that carries sets and sheet of one piece to those of another carries the ends
of the films. -/
theorem HasSameSets.filmEnd_iff {P Q : Piece N} {e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {φ ψ : N → ℂ}
    (h : HasSameSets P (Q.comap e)) (hs : ∀ x, e x ∈ Q.sheet ψ ↔ x ∈ P.sheet φ) (x : N) :
    (e x ∈ Q.rim ψ ↔ x ∈ P.rim φ) ∧ (e x ∈ Q.sutures ↔ x ∈ P.sutures) ∧
      (Q.IsParallelToFilled ψ (e x) ↔ P.IsParallelToFilled φ x) ∧
      (e x ∈ Q.filmEnd ψ ↔ x ∈ P.filmEnd φ) := by
  have hrim : ∀ y, e y ∈ Q.rim ψ ↔ y ∈ P.rim φ := fun y =>
    ⟨fun hy => ⟨(h.height_eq_zero_iff y).1 hy.1, ((hs y).1 ⟨hy.1.ge, hy.2⟩).2⟩,
      fun hy => ⟨(h.height_eq_zero_iff y).2 hy.1, ((hs y).2 ⟨hy.1.ge, hy.2⟩).2⟩⟩
  have hpar : Q.IsParallelToFilled ψ (e x) ↔ P.IsParallelToFilled φ x :=
    isParallelToFilled_comap.symm.trans (h.isParallelToFilled_iff.trans
      (isParallelToFilled_congr (Set.ext fun y =>
        ⟨fun hy => (hrim y).1 ⟨(h.height_eq_zero_iff y).2 hy.1, hy.2⟩,
          fun hy => ⟨hy.1, ((hrim y).2 hy).2⟩⟩)))
  exact ⟨hrim x, Set.ext_iff.1 h.sutures_eq x, hpar, or_congr (Set.ext_iff.1 h.filled_eq x) hpar⟩

/-- A motion follows the rounded cuts of a varying admissible width along a path of sheets. -/
theorem IsSheetFamily.exists_cutMotion (h : IsSheetFamily P Φ) {W : Set N} (hW : IsOpen W)
    (hPW : (P 0).side ⊆ W) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, (P s).IsAdmissibleWidth (Φ s) (w s)) :
    ∃ e : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), Continuous (fun p : ℝ × N => e p.1 p.2) ∧
      Continuous (fun p : ℝ × N => (e p.1).symm p.2) ∧ (∀ x, e 0 x = x) ∧
      (∀ t, ∀ x ∉ W, e t x = x) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        (0 ≤ (P t).cutHeight (Φ t) (w t) (e t x) ↔ 0 ≤ (P 0).cutHeight (Φ 0) (w 0) x) ∧
        ((P t).cutHeight (Φ t) (w t) (e t x) = 0 ↔ (P 0).cutHeight (Φ 0) (w 0) x = 0) ∧
        ((P 0).cutHeight (Φ 0) (w 0) x = 0 →
          ((P t).cutSign (Φ t) (e t x) = 0 ↔ (P 0).cutSign (Φ 0) x = 0) ∧
          (0 < (P t).cutSign (Φ t) (e t x) ↔ 0 < (P 0).cutSign (Φ 0) x)) := by
  set F : ℝ × N → ℝ := fun p => (P p.1).cutHeight (Φ p.1) (w p.1) p.2
  set G : ℝ × N → ℝ := fun p => (P p.1).cutSign (Φ p.1) p.2
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => cutGauge (Φ p.1) p.2 := by
    have : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq (z - 1) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact this.contMDiff.comp h.contMDiff
  have hF : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ F :=
    (hg.mul h.height).sub (hw.contMDiff.comp contMDiff_fst)
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ G :=
    (hg.mul h.sign).sub (h.height.mul (Complex.imCLM.contDiff.contMDiff.comp h.contMDiff))
  set Z : Fin 2 → Set (ℝ × N) := ![{p | F p = 0}, {p | F p = 0 ∧ G p = 0}]
  have hσ : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (![F, G] i) := by
    intro i; fin_cases i
    exacts [hF, hG]
  have hZ : ∀ i, IsClosed (Z i) := by
    intro i; fin_cases i
    exacts [isClosed_eq hF.continuous continuous_const,
      (isClosed_eq hF.continuous continuous_const).inter
        (isClosed_eq hG.continuous continuous_const)]
  have hZL : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ (P 0).side := by
    intro i p hp hp1
    have h0 : F p = 0 := by fin_cases i <;> first | exact hp | exact hp.1
    exact (h.side_eq p.1).le (show (0 : ℝ) ≤ (P p.1).height p.2 from
      ((P p.1).cutHeight_nonneg_subset (ha p.1 hp1).1 (le_of_eq h0.symm : (0 : ℝ) ≤ F p)).1.le)
  have hZ0 : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 → ![F, G] i p = 0 := by
    intro i p hp _
    fin_cases i
    exacts [hp, hp.2]
  have hind : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (P 0).side, ∀ v : Fin 2 → ℝ,
      ∃ u : TangentSpace (𝓡 3) x, ∀ i, (s, x) ∈ Z i →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ![F, G] i (s, y)) x u = v i := by
    intro s hs x _ v
    obtain ⟨hside, htr⟩ := (ha s hs).2 (w s) ⟨(ha s hs).1, le_rfl⟩
    have hh := (hside.contMDiff x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hsg := (contMDiff_cutSign (P := P s) (h.isSheet s).contMDiff x).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    by_cases h0 : (P s).cutHeight (Φ s) (w s) x = 0
    swap
    · exact ⟨0, fun i hi => absurd (by fin_cases i <;> first | exact hi | exact hi.1) h0⟩
    by_cases h1 : (P s).cutSign (Φ s) x = 0
    · obtain ⟨u, a, b⟩ := exists_mfderiv_pair hh hsg (htr x h0 h1) (v 0) (v 1)
      exact ⟨u, fun i _ => by fin_cases i <;> assumption⟩
    · obtain ⟨u, a⟩ := exists_mfderiv_single (hside.regular x h0) (v 0)
      refine ⟨u, fun i hi => ?_⟩
      fin_cases i
      exacts [a, absurd hi.2 h1]
  have hZloc : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 →
      ∀ᶠ q in 𝓝 p, (∀ k, p ∈ Z k → ![F, G] k q = 0) → q ∈ Z i := by
    intro i p hp _
    fin_cases i
    · exact Eventually.of_forall fun q hq => hq 0 hp
    · exact Eventually.of_forall fun q hq => ⟨hq 0 hp.1, hq 1 hp⟩
  obtain ⟨e, he, he', he0, hefix, heZ⟩ := exists_motion_of_family (E := EuclideanSpace ℝ (Fin 3))
    hσ hZ (P 0).isCompact_side hW hPW hZL hZ0 hind hZloc
  refine ⟨e, he, he', he0, hefix, fun t ht x => ?_⟩
  have hc : Continuous fun s => e s x := he.comp (continuous_id.prodMk continuous_const)
  have hz : ∀ u ∈ Icc (0 : ℝ) 1, (F (u, e u x) = 0 ↔ F (0, x) = 0) ∧
      (F (u, e u x) = 0 ∧ G (u, e u x) = 0 ↔ F (0, x) = 0 ∧ G (0, x) = 0) :=
    fun u hu => ⟨heZ u hu 0 x, heZ u hu 1 x⟩
  have hF' := pos_iff_pos_of_zero_iff (hF.continuous.comp (continuous_id.prodMk hc))
    (fun u hu => by simpa [he0] using (hz u hu).1) ht
  simp only [comp_apply, id_eq, he0] at hF'
  refine ⟨?_, (hz t ht).1, fun h0 => ?_⟩
  · show 0 ≤ F (t, e t x) ↔ 0 ≤ F (0, x)
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, @eq_comm _ 0 (F (0, x)), hF', (hz t ht).1]
  have hG0 : ∀ u ∈ Icc (0 : ℝ) 1, G (u, e u x) = 0 ↔ G (0, x) = 0 := fun u hu =>
    ⟨fun h' => ((hz u hu).2.1 ⟨(hz u hu).1.2 h0, h'⟩).2, fun h' => ((hz u hu).2.2 ⟨h0, h'⟩).2⟩
  refine ⟨hG0 t ht, ?_⟩
  have hG' := pos_iff_pos_of_zero_iff (hG.continuous.comp (continuous_id.prodMk hc))
    (fun u hu => by simpa [he0] using hG0 u hu) ht
  simpa [he0] using hG'

end Canon.Sutured.Piece

end
