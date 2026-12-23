import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Ends developed by equivariant local homeomorphisms

On the region above a horizontal plane let `Φ` be a local homeomorphism into `(0, ∞) × ℂ` which
turns two independent horizontal translations into translations of `ℂ` by `u` and `v`, and whose
first coordinate tends to zero with growing height. Then a neighbourhood of infinity is carried
homeomorphically onto a layer `(0, R) × ℂ`.

## Main results

* `Canon.UpperHalfSpace3.linearIndependent_of_equivariant`: `v` is not imaginary if `u` is.
* `Canon.UpperHalfSpace3.exists_endLift`: the inverse on a layer.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

variable {Φ : UpperHalfSpace3 → ℝ × ℂ} {h : ℝ} {a b u v : ℂ}

/-- A map equivariant for a translation is equivariant for its integer multiples. -/
theorem apply_translation_intCast_mul
    (ha : ∀ p, h < p.height → Φ (translationMatrix a • p) = ((Φ p).1, (Φ p).2 + u))
    (n : ℤ) (p : UpperHalfSpace3) (hp : h < p.height) :
    Φ (translationMatrix (n * a) • p) = ((Φ p).1, (Φ p).2 + n * u) := by
  induction n using Int.induction_on with
  | zero =>
    have h0 : translationMatrix (((0 : ℤ) : ℂ) * a) • p = p := by
      ext1
      · simp [translationMatrix_smul_base]
      · simp [translationMatrix_smul_height]
    rw [h0]
    simp
  | succ k ih =>
    have hk : translationMatrix (((k + 1 : ℤ) : ℂ) * a) • p =
        translationMatrix a • translationMatrix (((k : ℤ) : ℂ) * a) • p := by
      ext1
      · simp [translationMatrix_smul_base]; ring
      · simp [translationMatrix_smul_height]
    rw [hk, ha _ (by rwa [translationMatrix_smul_height]), ih]
    push_cast
    simp only [Prod.mk.injEq, true_and]
    ring
  | pred k ih =>
    have hk : translationMatrix (((-k : ℤ) : ℂ) * a) • p =
        translationMatrix a • translationMatrix (((-k - 1 : ℤ) : ℂ) * a) • p := by
      ext1
      · simp [translationMatrix_smul_base]; ring
      · simp [translationMatrix_smul_height]
    have := ha (translationMatrix (((-k - 1 : ℤ) : ℂ) * a) • p)
      (by rwa [translationMatrix_smul_height])
    rw [← hk, ih] at this
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    refine Prod.ext h1.symm ?_
    push_cast at h2 ⊢
    linear_combination -h2

/-- Equivariance for two translations gives it for the lattice they span. -/
theorem apply_translation_lattice
    (ha : ∀ p, h < p.height → Φ (translationMatrix a • p) = ((Φ p).1, (Φ p).2 + u))
    (hb : ∀ p, h < p.height → Φ (translationMatrix b • p) = ((Φ p).1, (Φ p).2 + v))
    (j k : ℤ) (p : UpperHalfSpace3) (hp : h < p.height) :
    Φ (translationMatrix (j * a + k * b) • p) = ((Φ p).1, (Φ p).2 + (j * u + k * v)) := by
  have hsplit : translationMatrix (j * a + k * b) • p =
      translationMatrix (j * a) • translationMatrix (k * b) • p := by
    ext1
    · simp [translationMatrix_smul_base]; ring
    · simp [translationMatrix_smul_height]
  rw [hsplit, apply_translation_intCast_mul ha j _ (by rwa [translationMatrix_smul_height]),
    apply_translation_intCast_mul hb k p hp]
  simp only [Prod.mk.injEq, true_and]
  ring

/-- Every point of a horizontal band is a lattice translate of a point of a compact set. -/
theorem exists_compact_band (hab : LinearIndependent ℝ ![a, b]) {h₀ h₁ : ℝ} (h₀pos : 0 < h₀) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧ (∀ q ∈ K, q.height ∈ Icc h₀ h₁) ∧
      ∀ p : UpperHalfSpace3, p.height ∈ Icc h₀ h₁ →
        ∃ q ∈ K, ∃ j k : ℤ, p = translationMatrix (j * a + k * b) • q := by
  let box : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc h₀ h₁
  let mk : ℝ × ℝ × ℝ → UpperHalfSpace3 := fun x =>
    ⟨x.1 * a + x.2.1 * b, max x.2.2 h₀, lt_max_of_lt_right h₀pos⟩
  have hmk : Continuous mk := continuous_mk (by fun_prop) (by fun_prop) _
  refine ⟨mk '' box, (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hmk, ?_,
    fun p hp => ?_⟩
  · rintro q ⟨x, ⟨-, -, hx⟩, rfl⟩
    exact ⟨le_max_right _ _, max_le hx.2 (hx.1.trans hx.2)⟩
  · obtain ⟨x, hx⟩ : ∃ x : Fin 2 → ℝ, x 0 • a + x 1 • b = p.base := by
      let B := basisOfLinearIndependentOfCardEqFinrank hab (by simp [Complex.finrank_real_complex])
      refine ⟨B.repr p.base, ?_⟩
      simpa [B, Fin.sum_univ_two, coe_basisOfLinearIndependentOfCardEqFinrank] using
        B.sum_repr p.base
    refine ⟨mk (Int.fract (x 0), Int.fract (x 1), p.height), ⟨_, ⟨⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp⟩, rfl⟩,
      ⌊x 0⌋, ⌊x 1⌋, ?_⟩
    ext1
    · simp only [mk, translationMatrix_smul_base, ← hx, Complex.real_smul, Int.fract]
      push_cast
      ring
    · simp [mk, translationMatrix_smul_height, hp.1]

/-- A local homeomorphism on the region is continuous there. -/
theorem continuousOn_of_isLocalHomeomorph
    (hΦ : IsLocalHomeomorph ({p | h < p.height}.domRestrict Φ)) :
    ContinuousOn Φ {p | h < p.height} :=
  continuousOn_iff_continuous_domRestrict.2 hΦ.continuous

/-- On a horizontal plane in the region the first coordinate has a positive lower bound. -/
theorem exists_radius (hab : LinearIndependent ℝ ![a, b]) {h₀ : ℝ} (h0 : 0 < h₀) (hh : h < h₀)
    (hΦ : IsLocalHomeomorph ({p | h < p.height}.domRestrict Φ))
    (hpos : ∀ p, h < p.height → 0 < (Φ p).1)
    (ha : ∀ p, h < p.height → Φ (translationMatrix a • p) = ((Φ p).1, (Φ p).2 + u))
    (hb : ∀ p, h < p.height → Φ (translationMatrix b • p) = ((Φ p).1, (Φ p).2 + v)) :
    ∃ R > 0, ∀ p : UpperHalfSpace3, p.height = h₀ → R ≤ (Φ p).1 := by
  obtain ⟨K, hK, hKh, hKcov⟩ := exists_compact_band hab (h₁ := h₀) h0
  have hKh' : ∀ q ∈ K, h < q.height := fun q hq => hh.trans_le (hKh q hq).1
  obtain ⟨q₀, hq₀, -⟩ := hKcov ⟨0, h₀, h0⟩ ⟨le_rfl, le_rfl⟩
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨q₀, hq₀⟩ (f := fun p => (Φ p).1)
    (continuous_fst.comp_continuousOn ((continuousOn_of_isLocalHomeomorph hΦ).mono hKh'))
  refine ⟨_, hpos m (hKh' m hm), fun p hp => ?_⟩
  obtain ⟨q, hq, j, k, rfl⟩ := hKcov p ⟨hp.ge, hp.le⟩
  rw [apply_translation_lattice ha hb j k q (hKh' q hq)]
  exact hmin hq

/-- If `u` is imaginary and non-zero, the two translations of the target are independent: otherwise
the real part of the second coordinate would be periodic and attain a largest value at some
distance, against openness. -/
theorem linearIndependent_of_equivariant {θ : ℝ} (hθ : θ ≠ 0)
    (hab : LinearIndependent ℝ ![a, b]) (h0 : 0 < h)
    (hΦ : IsLocalHomeomorph ({p | h < p.height}.domRestrict Φ))
    (hpos : ∀ p, h < p.height → 0 < (Φ p).1)
    (ha : ∀ p, h < p.height → Φ (translationMatrix a • p) = ((Φ p).1, (Φ p).2 + θ * Complex.I))
    (hb : ∀ p, h < p.height → Φ (translationMatrix b • p) = ((Φ p).1, (Φ p).2 + v))
    (hlim : ∀ ε > 0, ∃ H, ∀ p : UpperHalfSpace3, H < p.height → (Φ p).1 < ε) :
    LinearIndependent ℝ ![(θ : ℂ) * Complex.I, v] := by
  by_contra hdep
  have hv : v.re = 0 := by
    by_contra hv
    refine hdep (LinearIndependent.pair_iff.2 fun s t hst => ?_)
    have hre := congrArg Complex.re hst
    have him := congrArg Complex.im hst
    simp at hre him
    obtain rfl := hre.resolve_right hv
    simp at him
    exact ⟨him.resolve_right hθ, rfl⟩
  obtain ⟨R, hR, hRle⟩ := exists_radius hab (h₀ := h + 1) (by linarith) (by linarith) hΦ hpos ha hb
  obtain ⟨H₀, hH₀⟩ := hlim R hR
  set h₁ := max H₀ (h + 1) + 1
  have hh₁ : h + 1 < h₁ := by have := le_max_right H₀ (h + 1); simp only [h₁]; linarith
  set q₀ : UpperHalfSpace3 := ⟨0, h₁, by linarith⟩
  set ε := (Φ q₀).1
  have hεR : ε < R := hH₀ q₀ (by have := le_max_left H₀ (h + 1); simp only [q₀, h₁]; linarith)
  obtain ⟨H, hH⟩ := hlim ε (hpos q₀ (by simp only [q₀]; linarith))
  -- points at distance `ε` above the first plane lie strictly inside one band
  set top := max H h₁
  obtain ⟨K, hK, hKh, hKcov⟩ := exists_compact_band hab (h₀ := h + 1) (h₁ := top) (by linarith)
  have hKh' : ∀ q ∈ K, h < q.height := fun q hq => by linarith [(hKh q hq).1]
  have hcK := (continuousOn_of_isLocalHomeomorph hΦ).mono hKh'
  set S := K ∩ Φ ⁻¹' {x | x.1 = ε}
  have hS : IsCompact S := hK.of_isClosed_subset
    (hcK.preimage_isClosed_of_isClosed hK.isClosed (isClosed_eq continuous_fst continuous_const))
    inter_subset_left
  have hperiod : ∀ p : UpperHalfSpace3, p.height ∈ Icc (h + 1) top → (Φ p).1 = ε →
      ∃ q ∈ S, (Φ q).2.re = (Φ p).2.re := fun p hp hpe => by
    obtain ⟨q, hq, j, k, rfl⟩ := hKcov p hp
    rw [apply_translation_lattice ha hb j k q (hKh' q hq)] at hpe ⊢
    exact ⟨q, ⟨hq, hpe⟩, by simp [hv]⟩
  obtain ⟨q, hqS, -⟩ := hperiod q₀ ⟨hh₁.le, le_max_right _ _⟩ rfl
  obtain ⟨m, hmS, hmax⟩ := hS.exists_isMaxOn ⟨q, hqS⟩ (f := fun p => (Φ p).2.re)
    (Complex.continuous_re.comp_continuousOn (continuous_snd.comp_continuousOn
      (hcK.mono inter_subset_left)))
  have hm : h + 1 < m.height := (hKh m hmS.1).1.lt_of_ne fun he => by
    linarith [hRle m he.symm, show (Φ m).1 = ε from hmS.2]
  have hmem : {p : {p : UpperHalfSpace3 // h < p.height} | h + 1 < p.1.height} ∈
      𝓝 ⟨m, hKh' m hmS.1⟩ :=
    (isOpen_lt continuous_const (continuous_height.comp continuous_subtype_val)).mem_nhds hm
  have himg := Filter.image_mem_map (m := {p | h < p.height}.domRestrict Φ) hmem
  rw [hΦ.map_nhds_eq] at himg
  have hev := ContinuousAt.preimage_mem_nhds (x := (0 : ℝ))
    (f := fun s : ℝ => ((Φ m).1, (Φ m).2 + (s : ℂ))) (by fun_prop) (by simpa using himg)
  obtain ⟨s, ⟨p, hp, hpe⟩, hs⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (nhdsWithin_le_nhds hev) (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
  replace hpe : Φ p.1 = ((Φ m).1, (Φ m).2 + (s : ℂ)) := hpe
  have hpε : (Φ p.1).1 = ε := by rw [hpe]; exact hmS.2
  have htop : p.1.height ≤ top := by
    by_contra hlt
    linarith [hH p.1 (by linarith [le_max_left H h₁, not_le.1 hlt])]
  obtain ⟨q', hq', hre⟩ := hperiod p.1 ⟨le_of_lt hp, htop⟩ hpε
  have hle : (Φ q').2.re ≤ (Φ m).2.re := hmax hq'
  rw [hre, hpe] at hle
  simp at hle
  exact absurd hle (not_le.2 hs)

/-- A neighbourhood of infinity is carried homeomorphically onto a layer. -/
theorem exists_endLift (hab : LinearIndependent ℝ ![a, b]) (huv : LinearIndependent ℝ ![u, v])
    (h0 : 0 < h) (hΦ : IsLocalHomeomorph ({p | h < p.height}.domRestrict Φ))
    (hpos : ∀ p, h < p.height → 0 < (Φ p).1)
    (ha : ∀ p, h < p.height → Φ (translationMatrix a • p) = ((Φ p).1, (Φ p).2 + u))
    (hb : ∀ p, h < p.height → Φ (translationMatrix b • p) = ((Φ p).1, (Φ p).2 + v))
    (hlim : ∀ ε > 0, ∃ H, ∀ p : UpperHalfSpace3, H < p.height → (Φ p).1 < ε) :
    ∃ R > 0, ∃ ψ : ℝ × ℂ → UpperHalfSpace3, ContinuousOn ψ (Ioo 0 R ×ˢ univ) ∧
      (∀ x ∈ Ioo 0 R ×ˢ univ, h < (ψ x).height ∧ Φ (ψ x) = x ∧
        ψ (x.1, x.2 + u) = translationMatrix a • ψ x ∧
        ψ (x.1, x.2 + v) = translationMatrix b • ψ x) ∧
      ∃ H, ∀ p : UpperHalfSpace3, H < p.height → p ∈ ψ '' (Ioo 0 R ×ˢ univ) := by
  obtain ⟨R, hR, hRle⟩ := exists_radius hab (h₀ := h + 1) (by linarith) (by linarith) hΦ hpos ha hb
  set Y : Set (ℝ × ℂ) := Ioo 0 R ×ˢ univ with hY
  let S : Set UpperHalfSpace3 := {p | h + 1 < p.height ∧ (Φ p).1 < R}
  have hSh : ∀ p ∈ S, h < p.height := fun p hp => by linarith [hp.1]
  have hcont := continuousOn_of_isLocalHomeomorph hΦ
  have hSopen : IsOpen S := by
    refine (hcont.mono fun p (hp : h + 1 < p.height) => show h < p.height by linarith
      ).isOpen_inter_preimage (isOpen_lt continuous_const continuous_height)
        (t := {x : ℝ × ℂ | x.1 < R}) (isOpen_lt continuous_fst continuous_const)
  let f : S → Y := fun p => ⟨Φ p, ⟨hpos p (hSh p p.2), p.2.2⟩, trivial⟩
  have hSY : IsOpen Y := isOpen_Ioo.prod isOpen_univ
  have hlocal : IsLocalHomeomorph f := by
    have h1 : IsLocalHomeomorph (fun p : S => Φ p) :=
      hΦ.comp (f := Set.inclusion (fun p hp => hSh p hp))
        (IsOpenEmbedding.isLocalHomeomorph (IsOpenEmbedding.of_comp _
          (isOpen_lt continuous_const continuous_height).isOpenEmbedding_subtypeVal
          hSopen.isOpenEmbedding_subtypeVal))
    exact IsLocalHomeomorph.of_comp (g := Subtype.val) h1
      hSY.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      (h1.continuous.subtype_mk _)
  -- translations of the lattice preserve the region
  have hST : ∀ (j k : ℤ), ∀ p ∈ S, translationMatrix (j * a + k * b) • p ∈ S := fun j k p hp =>
    ⟨by rw [translationMatrix_smul_height]; exact hp.1,
      by rw [apply_translation_lattice ha hb j k p (hSh p hp)]; exact hp.2⟩
  have hproper : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hlocal.continuous, fun C hC => ?_⟩
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    have hC' : IsCompact (Subtype.val '' C) := hC.image continuous_subtype_val
    obtain ⟨x₀, hx₀, hmin⟩ := hC'.exists_isMinOn (hne.image _) continuous_fst.continuousOn
    obtain ⟨y₀, hy₀, rfl⟩ := hx₀
    obtain ⟨H, hH⟩ := hlim _ y₀.2.1.1
    obtain ⟨K, hK, hKh, hKcov⟩ :=
      exists_compact_band hab (h₀ := h + 1) (h₁ := max H (h + 1)) (by linarith)
    have hKh' : ∀ q ∈ K, h < q.height := fun q hq => by linarith [(hKh q hq).1]
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ q ∈ K, ∀ j k : ℤ,
        ((Φ q).1, (Φ q).2 + (j * u + k * v)) ∈ Subtype.val '' C → j.natAbs ≤ N ∧ k.natAbs ≤ N := by
      have hD : IsCompact ((fun x : (ℝ × ℂ) × (ℝ × ℂ) => x.1.2 - x.2.2) ''
          ((Subtype.val '' C) ×ˢ (Φ '' K))) :=
        (hC'.prod (hK.image_of_continuousOn (hcont.mono hKh'))).image (by fun_prop)
      obtain ⟨M, hM⟩ := hD.isBounded.exists_norm_le
      obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin 2) ℝ ℂ, ⇑B = ![u, v] :=
        ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank huv
          (by simp [Complex.finrank_real_complex])⟩
      let E : ℂ →L[ℝ] (Fin 2 → ℝ) := B.equivFun.toLinearMap.toContinuousLinearMap
      refine ⟨⌈‖E‖ * M⌉₊, fun q hq j k hmem => ?_⟩
      have hz := hM _ ⟨(_, Φ q), ⟨hmem, mem_image_of_mem _ hq⟩, rfl⟩
      simp only [add_sub_cancel_left] at hz
      have hE : E (j * u + k * v) = ![(j : ℝ), k] := by
        have hsymm : B.equivFun.symm ![(j : ℝ), k] = j * u + k * v := by
          simp [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, hB]
        rw [← hsymm]
        exact B.equivFun.apply_symm_apply _
      have hb' : ∀ i, |![(j : ℝ), k] i| ≤ ‖E‖ * M := fun i => by
        rw [← Real.norm_eq_abs, ← hE]
        exact (norm_le_pi_norm _ i).trans ((E.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
      have key : ∀ n : ℤ, |(n : ℝ)| ≤ ‖E‖ * M → n.natAbs ≤ ⌈‖E‖ * M⌉₊ := fun n hn => by
        have : (n.natAbs : ℝ) ≤ ‖E‖ * M := by simpa [Nat.cast_natAbs] using hn
        exact_mod_cast this.trans (Nat.le_ceil _)
      exact ⟨key j (hb' 0), key k (hb' 1)⟩
    let K' : Set UpperHalfSpace3 := ⋃ j ∈ Icc (-(N : ℤ)) N, ⋃ k ∈ Icc (-(N : ℤ)) N,
      (fun p => translationMatrix (j * a + k * b) • p) '' K
    have hK' : IsCompact K' := (finite_Icc _ _).isCompact_biUnion fun j _ =>
      (finite_Icc _ _).isCompact_biUnion fun k _ =>
        hK.image (IsometryEquiv.constSMul (translationMatrix (j * a + k * b))).continuous
    have hKh'' : K' ⊆ {p | h + 1 ≤ p.height} := fun p hp => by
      simp only [K', mem_iUnion] at hp
      obtain ⟨j, -, k, -, q, hq, rfl⟩ := hp
      show h + 1 ≤ _
      rw [translationMatrix_smul_height]
      exact (hKh q hq).1
    have hclosed : IsClosed (K' ∩ Φ ⁻¹' (Subtype.val '' C)) :=
      (hcont.mono fun p hp => show h < p.height by linarith [show h + 1 ≤ p.height from hKh'' hp]
        ).preimage_isClosed_of_isClosed hK'.isClosed hC'.isClosed
    refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert hK'.of_isClosed_subset hclosed inter_subset_left using 1
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, f p, hp, rfl⟩
      have hband : p.1.height ∈ Icc (h + 1) (max H (h + 1)) := by
        refine ⟨p.2.1.le, not_lt.1 fun hlt => ?_⟩
        have h1 : y₀.1.1 ≤ (Φ p).1 := hmin ⟨f p, hp, rfl⟩
        linarith [hH p.1 (lt_of_le_of_lt (le_max_left _ _) hlt)]
      obtain ⟨q, hq, j, k, hjk⟩ := hKcov p.1 hband
      have hmem : ((Φ q).1, (Φ q).2 + (j * u + k * v)) ∈ Subtype.val '' C := by
        rw [← apply_translation_lattice ha hb j k q (hKh' q hq), ← hjk]
        exact ⟨f p, hp, rfl⟩
      obtain ⟨hj, hk⟩ := hN q hq j k hmem
      simp only [K', mem_iUnion, mem_image]
      exact ⟨j, ⟨by omega, by omega⟩, k, ⟨by omega, by omega⟩, q, hq, hjk.symm⟩
    · rintro ⟨hp, y, hy, hye⟩
      have hph : h + 1 ≤ p.height := hKh'' hp
      have hpR : (Φ p).1 < R := hye.symm ▸ y.2.1.2
      refine ⟨⟨p, hph.lt_of_ne fun he => ?_, hpR⟩, ?_, rfl⟩
      · linarith [hRle p he.symm]
      · refine mem_preimage.2 ?_
        convert hy using 1
        exact Subtype.ext hye.symm
  have hcov : IsCoveringMap f := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => ?_)
      hlocal.isLocalHomeomorphOn
    exact (hproper.isCompact_preimage isCompact_singleton).finite
      ((hlocal.isLocalHomeomorphOn (s := f ⁻¹' {y})).isDiscrete_of_image
        ((Set.subsingleton_singleton.anti (Set.image_preimage_subset _ _)).isDiscrete))
  -- the high part of the region
  obtain ⟨H, hH⟩ := hlim R hR
  set H' := max H (h + 1)
  set high : Set S := {p | H' < p.1.height}
  have hhighS : ∀ p : UpperHalfSpace3, H' < p.height → p ∈ S := fun p hp =>
    ⟨lt_of_le_of_lt (le_max_right _ _) hp, hH p (lt_of_le_of_lt (le_max_left _ _) hp)⟩
  have hH'0 : 0 < H' := lt_of_lt_of_le (by linarith) (le_max_right H (h + 1))
  have hhigh : IsPreconnected high := by
    let mk : ℂ × ℝ → UpperHalfSpace3 := fun x =>
      ⟨x.1, max x.2 H', lt_max_of_lt_right hH'0⟩
    have hmk : Continuous mk := continuous_mk (by fun_prop) (by fun_prop) _
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert ((convex_univ.prod (convex_Ioi H')).isPreconnected).image mk hmk.continuousOn using 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(q.1.base, q.1.height), ⟨trivial, hq⟩, ?_⟩
      ext1 <;> simp [mk, le_of_lt (show H' < q.1.height from hq)]
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      have : H' < (mk x).height := lt_max_of_lt_left hx
      exact ⟨⟨mk x, hhighS _ this⟩, this, rfl⟩
  have : ContractibleSpace Y :=
    ((convex_Ioo 0 R).prod convex_univ).contractibleSpace ⟨(R / 2, 0), ⟨by linarith, by linarith⟩,
      trivial⟩
  have : LocallyPathConnectedSpace Y := hSY.locallyPathConnectedSpace
  have hlift : ∀ p : S, ∃ F : C(Y, S), F (f p) = p ∧ f ∘ F = _root_.id := fun p => by
    obtain ⟨F, hF, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (f p) p rfl
    exact ⟨F, hF⟩
  set p₀ : UpperHalfSpace3 := ⟨0, H' + 1, by linarith⟩
  obtain ⟨F, hF0, hF⟩ := hlift ⟨p₀, hhighS p₀ (by simp [p₀])⟩
  have hrange : ∀ G : C(Y, S), f ∘ G = _root_.id → IsClopen (range G) := fun G hG => by
    constructor
    · have : range G = {p | G (f p) = p} := by
        ext p
        exact ⟨fun ⟨y, hy⟩ => by rw [mem_setOf_eq, ← hy, ← Function.comp_apply (f := f), hG]; rfl,
          fun hp => ⟨_, hp⟩⟩
      rw [this]
      exact isClosed_eq (G.continuous.comp hlocal.continuous) continuous_id
    · exact (IsLocalHomeomorph.of_comp (g := f) (hG ▸ (Homeomorph.refl Y).isLocalHomeomorph)
        hlocal G.continuous).isOpenMap.isOpen_range
  have hhighF : high ⊆ range F := hhigh.subset_isClopen (hrange F hF)
    ⟨⟨p₀, hhighS p₀ (by simp [p₀])⟩, by simp [high, p₀], ⟨_, hF0⟩⟩
  have hsurj : Function.Surjective F := fun p => by
    obtain ⟨G, hG0, hG⟩ := hlift p
    -- at small distance every section is high
    obtain ⟨K, hK, hKh, hKcov⟩ := exists_compact_band hab (h₀ := h + 1) (h₁ := H') (by linarith)
    have hKh' : ∀ q ∈ K, h < q.height := fun q hq => by linarith [(hKh q hq).1]
    obtain ⟨q₁, hq₁, -⟩ := hKcov ⟨0, h + 1, by linarith⟩ ⟨le_rfl, le_max_right _ _⟩
    obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨q₁, hq₁⟩ (f := fun q => (Φ q).1)
      (continuous_fst.comp_continuousOn (hcont.mono hKh'))
    have hr : 0 < min R (Φ m).1 := lt_min hR (hpos m (hKh' m hm))
    obtain ⟨r, hr0, hrR, hrm⟩ : ∃ r, 0 < r ∧ r < R ∧ r < (Φ m).1 :=
      ⟨_, half_pos hr, (half_lt_self hr).trans_le (min_le_left _ _),
        (half_lt_self hr).trans_le (min_le_right _ _)⟩
    set y : Y := ⟨(r, 0), ⟨hr0, hrR⟩, trivial⟩
    have hGy : G y ∈ high := by
      by_contra hlow
      obtain ⟨q, hq, j, k, hjk⟩ := hKcov (G y).1 ⟨(G y).2.1.le, not_lt.1 hlow⟩
      have hfy : Φ (G y).1 = y.1 := congrArg Subtype.val (congrFun hG y)
      rw [hjk, apply_translation_lattice ha hb j k q (hKh' q hq)] at hfy
      have h1 : (Φ q).1 = r := congrArg Prod.fst hfy
      have h2 : (Φ m).1 ≤ (Φ q).1 := hmin hq
      linarith
    obtain ⟨y', hy'⟩ := hhighF hGy
    have hyy : y' = y := by
      have h1 := congrFun hF y'
      have h2 := congrFun hG y
      simp only [Function.comp_apply, id_eq] at h1 h2
      rw [← h1, hy', h2]
    rw [hyy] at hy'
    have : (F : Y → S) = G := hcov.eq_of_comp_eq F.continuous G.continuous (hF.trans hG.symm) y hy'
    exact ⟨f p, by rw [this, hG0]⟩
  have hinj : Function.Injective f := fun p q hpq => by
    obtain ⟨x, rfl⟩ := hsurj p
    obtain ⟨y, rfl⟩ := hsurj q
    have h1 := congrFun hF x
    have h2 := congrFun hF y
    simp only [Function.comp_apply, id_eq] at h1 h2
    rw [show x = y from h1.symm.trans (hpq.trans h2)]
  classical
  let ψ : ℝ × ℂ → UpperHalfSpace3 := fun x => if hx : x ∈ Y then (F ⟨x, hx⟩).1 else p₀
  have hψY : ∀ x (hx : x ∈ Y), ψ x = (F ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  have hΦψ : ∀ x (hx : x ∈ Y), Φ (ψ x) = x := fun x hx => by
    rw [hψY x hx]
    exact congrArg Subtype.val (congrFun hF ⟨x, hx⟩)
  refine ⟨R, hR, ψ, continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx => ?_, H',
    fun p hp => ?_⟩
  · have : Y.domRestrict ψ = fun x => (F x).1 := funext fun x => hψY x x.2
    rw [this]
    exact continuous_subtype_val.comp F.continuous
  · have hxS : ψ x ∈ S := by rw [hψY x hx]; exact (F _).2
    have key : ∀ (j k : ℤ) (x' : ℝ × ℂ), x' = (x.1, x.2 + (j * u + k * v)) → x' ∈ Y →
        ψ x' = translationMatrix (j * a + k * b) • ψ x := fun j k x' he hx' => by
      have hΦ' : Φ (translationMatrix (j * a + k * b) • ψ x) = x' := by
        rw [apply_translation_lattice ha hb j k _ (hSh _ hxS), hΦψ x hx, he]
      rw [hψY x' hx']
      exact congrArg Subtype.val (hinj (a₂ := ⟨_, hST j k _ hxS⟩)
        ((congrFun hF ⟨x', hx'⟩).trans (Subtype.ext hΦ'.symm)))
    refine ⟨hSh _ hxS, hΦψ x hx, ?_, ?_⟩
    · simpa using key 1 0 (x.1, x.2 + u) (by simp) ⟨hx.1, trivial⟩
    · simpa using key 0 1 (x.1, x.2 + v) (by simp) ⟨hx.1, trivial⟩
  · obtain ⟨y, hy⟩ := hsurj ⟨p, hhighS p hp⟩
    exact ⟨y.1, y.2, by rw [hψY _ y.2, hy]⟩

end Canon.UpperHalfSpace3
