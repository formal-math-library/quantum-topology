import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Immersion
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.TorusLift
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Translation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The torus without a cube

Space is the open cube of the flat three-torus, outside which lie the coordinate planes. A
periodic local diffeomorphism along the planes, followed by an open embedding, gives a local
homeomorphism to space of a neighbourhood of the planes in the torus.

## Main results

* `Canon.Smoothing.exists_cubeEmbedding`
* `Canon.Smoothing.exists_chart_eqOn`
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The open cube of the torus is an embedded space, which misses the base point, and off a ball of
which lies the periodic neighbourhood of the planes. -/
theorem exists_cubeEmbedding {ε : ℝ} (hε : 0 < ε) :
    ∃ ι : E3 → FlatTorus.Space 3, IsOpenEmbedding ι ∧ FlatTorus.quot 0 ∉ range ι ∧
      ∃ R, 0 ≤ R ∧ (FlatTorus.quot '' planesNhd 3 ε)ᶜ ⊆ ι '' closedBall 0 R := by
  let Λ : E3 → E3 := fun x => WithLp.toLp 2 fun i => 1 / 2 + Real.arctan (x i) / Real.pi
  have hΛ : ∀ x i, Λ x i = 1 / 2 + Real.arctan (x i) / Real.pi := fun _ _ => rfl
  have hmem : ∀ x i, Λ x i ∈ Ioo (0 : ℝ) 1 := fun x i => by
    have hπ := Real.pi_pos
    have h1 : Real.arctan (x i) / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hπ]
      linarith [Real.arctan_lt_pi_div_two (x i)]
    have h2 : -(1 / 2) < Real.arctan (x i) / Real.pi := by
      rw [lt_div_iff₀ hπ]
      linarith [Real.neg_pi_div_two_lt_arctan (x i)]
    rw [hΛ]
    constructor <;> linarith
  have hinj : Function.Injective fun x => FlatTorus.quot (Λ x) := fun x y h => by
    obtain ⟨k, hk⟩ := exists_eq_add_latticeVec h
    ext i
    have hi : Λ x i = Λ y i + (k i : ℝ) := by simpa using congrArg (fun z : E3 => z i) hk
    have hk0 : k i = 0 := by
      have h1 := hmem x i
      have h2 := hmem y i
      have h3 : -1 < (k i : ℝ) := by linarith [h1.1, h2.2]
      have h4 : (k i : ℝ) < 1 := by linarith [h1.2, h2.1]
      norm_cast at h3 h4
      omega
    rw [hk0, Int.cast_zero, add_zero, hΛ, hΛ] at hi
    refine Real.arctan_injective ?_
    field_simp at hi
    linarith
  have hΛd : ∀ x, ∀ U ∈ 𝓝 x, Λ '' U ∈ 𝓝 (Λ x) := fun x U hU => by
    let T : E3 → E3 := fun y => WithLp.toLp 2 fun i => Real.tan ((y i - 1 / 2) * Real.pi)
    have hT : ∀ z, T (Λ z) = z := fun z => by
      ext i
      simp [T, hΛ, div_mul_cancel₀ _ Real.pi_pos.ne', Real.tan_arctan]
    have hmemI : ∀ y : E3, (∀ i, y i ∈ Ioo (0 : ℝ) 1) → ∀ i,
        (y i - 1 / 2) * Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun y hy i =>
      ⟨by nlinarith [(hy i).1, Real.pi_pos], by nlinarith [(hy i).2, Real.pi_pos]⟩
    have hinv : ∀ y : E3, (∀ i, y i ∈ Ioo (0 : ℝ) 1) → Λ (T y) = y := fun y hy => by
      ext i
      rw [hΛ]
      simp only [T]
      rw [Real.arctan_tan (hmemI y hy i).1 (hmemI y hy i).2]
      field_simp
      ring
    have hTc : ContinuousAt T (Λ x) := by
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      refine (Real.continuousOn_tan_Ioo.continuousAt (Ioo_mem_nhds (hmemI _ (hmem x) i).1
        (hmemI _ (hmem x) i).2)).comp (f := fun y : E3 => (y i - 1 / 2) * Real.pi) (by fun_prop)
    have hcube : ∀ᶠ y in 𝓝 (Λ x), ∀ i, y i ∈ Ioo (0 : ℝ) 1 := eventually_all.2 fun i =>
      (by fun_prop : Continuous fun y : E3 => y i).continuousAt.eventually
        (Ioo_mem_nhds (hmem x i).1 (hmem x i).2)
    filter_upwards [hcube, hTc.preimage_mem_nhds (by rwa [hT])] with y hy hyU
    exact ⟨T y, hyU, hinv y hy⟩
  have hopen : IsOpenMap fun x => FlatTorus.quot (Λ x) :=
    FlatTorus.isOpenQuotientMap_quot.isOpenMap.comp (isOpenMap_iff_nhds_le.2 fun x =>
      le_map (hΛd x))
  have hι : IsOpenEmbedding fun x => FlatTorus.quot (Λ x) :=
    .of_continuous_injective_isOpenMap (FlatTorus.isOpenQuotientMap_quot.continuous.comp
      (by fun_prop)) hinj hopen
  refine ⟨_, hι, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := exists_eq_add_latticeVec hx
    have hi : Λ x 0 = (k 0 : ℝ) := by simpa using congrArg (fun z : E3 => z 0) hk
    have h1 := hmem x 0
    rw [hi, mem_Ioo] at h1
    obtain ⟨h2, h3⟩ := h1
    have h4 : (0 : ℤ) < k 0 := Int.cast_pos.1 h2
    have h5 : k 0 < (1 : ℤ) := Int.cast_lt.1 (h3.trans_eq Int.cast_one.symm)
    omega
  set K := (FlatTorus.quot '' planesNhd 3 ε)ᶜ
  have hK : IsCompact K :=
    (FlatTorus.isOpenQuotientMap_quot.isOpenMap _ (isOpen_planesNhd ε)).isClosed_compl.isCompact
  have hKι : K ⊆ range fun x => FlatTorus.quot (Λ x) := by
    intro y hy
    obtain ⟨w, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective y
    let v : E3 := WithLp.toLp 2 fun i => Int.fract (w i)
    have hv : FlatTorus.quot v = FlatTorus.quot w := FlatTorus.quot_eq_iff.2 fun i =>
      ⟨-⌊w i⌋, by
        show Int.fract (w i) = w i + ((-⌊w i⌋ : ℤ) : ℝ)
        rw [Int.fract]
        push_cast
        ring⟩
    have hv0 : ∀ i, v i ∈ Ioo (0 : ℝ) 1 := fun i => by
      refine ⟨lt_of_le_of_ne (Int.fract_nonneg (w i)) fun h0 => hy ⟨v, ?_, hv⟩, Int.fract_lt_one _⟩
      exact mem_planesNhd_of_apply_eq hε (i := i) 0 (by simpa using h0.symm)
    refine ⟨WithLp.toLp 2 fun i => Real.tan ((v i - 1 / 2) * Real.pi), ?_⟩
    rw [← hv]
    show FlatTorus.quot (Λ _) = FlatTorus.quot v
    congr 1
    ext i
    rw [hΛ]
    rw [Real.arctan_tan (by nlinarith [(hv0 i).1, Real.pi_pos])
      (by nlinarith [(hv0 i).2, Real.pi_pos])]
    field_simp
    ring
  obtain ⟨R, hR⟩ := (hι.isEmbedding.isCompact_iff.2
    (by rwa [image_preimage_eq_inter_range, inter_eq_left.2 hKι])).isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hKι hy
  exact ⟨x, closedBall_subset_closedBall (le_max_left _ _) (hR hy), rfl⟩

/-- A periodic local diffeomorphism along the planes, followed by an open embedding, descends to
the torus as a map which is a local homeomorphism near the planes. -/
theorem exists_chart_eqOn {h : E3 → E3} (hh : IsOpenEmbedding h) {ε : ℝ} {F : E3 → E3}
    (hper : ∀ x k, F (x + latticeVec k) = F x)
    (hF : ∀ x ∈ planesNhd 3 ε, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) :
    ∃ χ : FlatTorus.Space 3 → E3, (∀ x, χ (FlatTorus.quot x) = h (F x)) ∧
      ∀ y ∈ FlatTorus.quot '' planesNhd 3 ε, ∃ d : OpenPartialHomeomorph (FlatTorus.Space 3) E3,
        y ∈ d.source ∧ d.source ⊆ FlatTorus.quot '' planesNhd 3 ε ∧ EqOn d χ d.source := by
  set s := Function.surjInv (FlatTorus.isOpenQuotientMap_quot (d := 3)).surjective
  have hχ : ∀ x, h (F (s (FlatTorus.quot x))) = h (F x) := fun x => by
    obtain ⟨k, hk⟩ := exists_eq_add_latticeVec
      (Function.surjInv_eq (FlatTorus.isOpenQuotientMap_quot (d := 3)).surjective
        (FlatTorus.quot x))
    simp only [s]
    rw [hk, hper]
  refine ⟨fun y => h (F (s y)), hχ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := hF x hx
  obtain ⟨Ψ, hxΨ, hΨ⟩ := TorusTranslation.isLocalDiffeomorph_quot (k := 3) x
  let Φ' : OpenPartialHomeomorph E3 E3 :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      continuousOn_toFun := Φ.contMDiffOn_toFun.continuousOn
      continuousOn_invFun := Φ.contMDiffOn_invFun.continuousOn }
  let Ψ' : OpenPartialHomeomorph E3 (FlatTorus.Space 3) :=
    { toPartialEquiv := Ψ.toPartialEquiv
      open_source := Ψ.open_source
      open_target := Ψ.open_target
      continuousOn_toFun := Ψ.contMDiffOn_toFun.continuousOn
      continuousOn_invFun := Ψ.contMDiffOn_invFun.continuousOn }
  let d := (((Ψ'.symm.trans Φ').trans (hh.toOpenPartialHomeomorph h))).restrOpen
    (FlatTorus.quot '' planesNhd 3 ε)
    (FlatTorus.isOpenQuotientMap_quot.isOpenMap _ (isOpen_planesNhd ε))
  have hxq : Ψ' x = FlatTorus.quot x := (hΨ hxΨ).symm
  refine ⟨d, ⟨⟨⟨hxq ▸ Ψ'.map_source hxΨ, ?_⟩, mem_univ _⟩, ⟨x, hx, rfl⟩⟩, inter_subset_right,
    fun y hy => ?_⟩
  · show Ψ'.symm (FlatTorus.quot x) ∈ Φ.source
    rwa [← hxq, Ψ'.left_inv hxΨ]
  · obtain ⟨⟨⟨hy1, hy2⟩, -⟩, -⟩ := hy
    have hq : FlatTorus.quot (Ψ'.symm y) = y := (hΨ (Ψ'.map_target hy1)).trans (Ψ'.right_inv hy1)
    show h (Φ' (Ψ'.symm y)) = h (F (s y))
    rw [← congrArg (fun z => h (F (s z))) hq, hχ]
    exact congrArg h (hΦ hy2).symm

end Canon.Smoothing

end
