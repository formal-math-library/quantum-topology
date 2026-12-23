import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TorusLift
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationCuspData
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation

/-!
# Peripheral pairs and cusp neighbourhoods of a horoball truncation

The interior of a truncation is identified with the quotient by a homeomorphism homotopic to the
inclusion. Then the translations along the meridian and the longitude are a peripheral pair of
each torus, every other pair is conjugate to it, and the image of every high horoball is, with the
torus, a neighbourhood of that torus.

## Main results

* `Canon.IsHoroballTruncationBy.isPeripheralPair`
* `Canon.IsHoroballTruncationBy.exists_conj_of_isPeripheralPair`
* `Canon.IsHoroballTruncationBy.cuspRegion_mem_nhdsSet`
-/

noncomputable section

open Set Topology Filter
open scoped MatrixGroups unitInterval

namespace Canon

open UpperHalfSpace3

/-- The distance by which a translation moves a point. -/
theorem UpperHalfSpace3.sinh_half_dist_translation (w : ℂ) (p : UpperHalfSpace3) :
    Real.sinh (dist p (translationMatrix w • p) / 2) = ‖w‖ / (2 * p.height) := by
  rw [sinh_half_dist, translationMatrix_smul_height, Real.sqrt_mul_self p.height_pos.le]
  congr 1
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg w), sq_dist_toEuclidean, translationMatrix_smul_height,
    translationMatrix_smul_base, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

variable {ι M : Type*} [TopologicalSpace M]

namespace IsHoroballTruncationBy

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

/-- A cusp torus, read in the quotient. -/
def torusMap (i : ι) : C(Torus, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
  ⟨fun z => j (e i z), H.isEmbedding.continuous.comp
    (H.isEmbedding_torus.continuous.comp (continuous_sigmaMk (i := i)))⟩

/-- The horosphere lifts the torus, with the translations as periods. -/
theorem isTorusLift_spherePoint (i : ι) :
    IsTorusLift (H.torusMap i) ⟨H.spherePoint i, H.continuous_spherePoint i⟩
      (H.translation i 0 1) (H.translation i 1 0) := by
  refine ⟨fun s t => ⟨?_, ?_⟩, fun v => (H.apply_spherePoint i v).symm⟩ <;>
    simp [H.translation_spherePoint]

/-- The only element of a cusp carried into a cusp by conjugation is one of the same cusp. -/
theorem eq_of_translation_conj {i k : ι} {γ : Γ} {m n m' n' : ℤ}
    (hmn : (m : ℂ) * a i + n * b i ≠ 0)
    (hc : γ * H.translation i m n * γ⁻¹ = H.translation k m' n') : i = k := by
  set v := (m : ℂ) * a i + n * b i with hv
  set w := (m' : ℂ) * a k + n' * b k with hw
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hmn
  have key : ∀ q : UpperHalfSpace3, ‖w‖ / (2 * ((g k)⁻¹ • γ • q).height) =
      ‖v‖ / (2 * ((g i)⁻¹ • q).height) := fun q => by
    rw [← sinh_half_dist_translation, ← sinh_half_dist_translation]
    have h1 : translationMatrix w • (g k)⁻¹ • γ • q =
        (g k)⁻¹ • γ • H.translation i m n • q := by
      have h2 : γ • H.translation i m n • q = H.translation k m' n' • γ • q := by
        rw [← hc, mul_smul, mul_smul, inv_smul_smul]
      rw [h2, H.translation_smul, inv_smul_smul, hw]
    have h3 : translationMatrix v • (g i)⁻¹ • q = (g i)⁻¹ • H.translation i m n • q := by
      rw [H.translation_smul, inv_smul_smul, hv]
    rw [h1, h3, dist_smul (g k)⁻¹, dist_isometry_smul, dist_smul (g i)⁻¹]
  have hwn : 0 < ‖w‖ := by
    refine (norm_nonneg w).lt_of_ne fun h0 => ?_
    have h1 := key (g i • default)
    rw [← h0, zero_div, inv_smul_smul] at h1
    exact (div_pos hvn (mul_pos two_pos (default : UpperHalfSpace3).height_pos)).ne h1
  set t := max (h i) (h k * ‖v‖ / ‖w‖) with ht
  have ht0 : 0 < t := lt_max_of_lt_left (H.height_pos i)
  set q := g i • (⟨0, t, ht0⟩ : UpperHalfSpace3)
  have hq : ((g i)⁻¹ • q).height = t := by simp [q]
  have hu : h k ≤ ((g k)⁻¹ • γ • q).height := by
    have h1 := key q
    rw [hq, div_eq_div_iff (by linarith [((g k)⁻¹ • γ • q).height_pos]) (by positivity)] at h1
    have h2 : h k * ‖v‖ ≤ t * ‖w‖ := (div_le_iff₀ hwn).1 (le_max_right _ _)
    nlinarith
  exact (H.eq_of_mem_closed (show h i ≤ _ by rw [hq]; exact le_max_left _ _) hu).1

include H in
/-- A connected lift inside the translates of the horoballs stays in one of them. -/
theorem exists_forall_mem_horoball {d : ι → ℝ} (hd : ∀ i, h i ≤ d i)
    {w : C(ℝ × ℝ, UpperHalfSpace3)} (hw : ∀ v, ∃ k, ∃ γ : Γ, γ • w v ∈ horoball g d k) :
    ∃ k, ∃ γ : Γ, ∀ v, γ • w v ∈ horoball g d k := by
  obtain ⟨k, γ, h0⟩ := hw (0, 0)
  refine ⟨k, γ, fun v => ?_⟩
  have hsub : ∀ k p, p ∈ horoball g d k → p ∈ closedHoroball g h k := fun k p hp =>
    ((hd k).trans_lt (mem_horoball.1 hp)).le
  have hopen : ∀ (l : ι) (δ : Γ), IsOpen {v | δ • w v ∈ horoball g d l} := fun l δ => by
    simp only [mem_horoball]
    exact isOpen_lt continuous_const
      (continuous_height.comp (((continuous_const_smul (g l)⁻¹).comp (continuous_const_smul δ)).comp
        w.continuous))
  have hclosed : IsClosed {v | γ • w v ∈ horoball g d k} := by
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun v hv => ?_)
    obtain ⟨l, δ, hl⟩ := hw v
    refine ⟨_, fun u hu hu' => hv ?_, hopen l δ, hl⟩
    obtain ⟨rfl, m, n, hT⟩ := H.eq_of_mem_closed (γ := γ * δ⁻¹) (hsub l _ hu)
      (hsub k _ (by rwa [mul_smul, inv_smul_smul]))
    show γ • w v ∈ horoball g d _
    rw [← inv_mul_cancel_right γ δ, mul_smul, hT, mem_horoball, H.height_translation_smul]
    exact mem_horoball.1 hl
  exact (IsClopen.eq_univ ⟨hclosed, hopen k γ⟩ ⟨_, h0⟩).symm.subset (mem_univ v)

/-- A map homotopic to a cusp torus and lying in high horoballs lies in those of its cusp. -/
theorem exists_mem_horoball_of_homotopic {d : ι → ℝ} (hd : ∀ i, h i ≤ d i) {i : ι}
    {f : C(Torus, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)}
    (hf : f.Homotopic (H.torusMap i))
    (hmem : ∀ z, ∃ k, ∃ p ∈ horoball g d k, Quotient.mk _ p = f z) (z : Torus) :
    ∃ p ∈ horoball g d i, Quotient.mk _ p = f z := by
  obtain ⟨w, hw⟩ := (H.isTorusLift_spherePoint i).exists_of_homotopic H.isUniformizingGroup hf.symm
  obtain ⟨k, γ, hall⟩ := H.exists_forall_mem_horoball hd (w := w) fun v => by
    obtain ⟨k, p, hp, hpv⟩ := hmem (Gaussian.torusExp v)
    obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' (hpv.trans (hw.2 v).symm))
    exact ⟨k, δ, (show δ • w v = p from hδ) ▸ hp⟩
  have h1 := hall (0, 0 + 1)
  rw [(hw.1 0 0).2] at h1
  obtain ⟨-, m, n, hT⟩ := H.eq_of_mem_closed (γ := γ * H.translation i 0 1 * γ⁻¹)
    (((hd k).trans_lt (mem_horoball.1 (hall (0, 0)))).le)
    (by
      rw [mul_smul, mul_smul, inv_smul_smul]
      exact ((hd k).trans_lt (mem_horoball.1 h1)).le)
  obtain rfl := H.eq_of_translation_conj (by simpa using H.meridian_ne_zero i) hT
  obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
  exact ⟨γ • w v, hall v,
    (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)).trans (hw.2 v)⟩

variable [Finite ι]

include H in
/-- The interior is what the tori leave. -/
theorem mem_manifoldInterior_iff (x : M) :
    x ∈ manifoldInterior 3 M ↔ ∀ i z, e i z ≠ x := by
  have hb := H.hasTorusCusps.iUnion_range
  rw [← not_iff_not, show (x ∉ manifoldInterior 3 M) ↔ x ∈ manifoldBoundary 3 M from Iff.rfl, ← hb]
  simp

include H in
/-- The point of the truncation at height `s` in the cusp `i`, for `η i < s ≤ h i`. -/
theorem exists_endPoint {η : ι → ℝ}
    {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    (hE : IsCuspEnds g h a b j e η E) (i : ι) {c : ℝ} (hc : η i < c) :
    ∃ P : C(Torus × Icc c (h i), M), (∀ x, j (P x) = E i (x.1, x.2)) ∧
      (∀ x, (x.2 : ℝ) < h i → P x ∈ manifoldInterior 3 M) := by
  have hinj := hE.isOpenEmbedding.injective
  have hlt : ∀ x : Torus × Icc c (h i), η i < (x.2 : ℝ) := fun x => hc.trans_le x.2.2.1
  have hmem : ∀ x : Torus × Icc c (h i), E i (x.1, x.2) ∈ range j := fun x => by
    rw [hE.range_eq, mem_compl_iff, mem_iUnion]
    rintro ⟨k, q, hq, hqx⟩
    cases hinj (a₁ := ⟨k, q, (hE.eta_lt k).trans hq⟩) (a₂ := ⟨i, (x.1, x.2), hlt x⟩) hqx
    exact lt_irrefl _ (x.2.2.2.trans_lt hq)
  have hcont : Continuous fun x : Torus × Icc c (h i) => E i (x.1, x.2) :=
    hE.isOpenEmbedding.continuous.comp (f := fun x : Torus × Icc c (h i) =>
      (⟨i, (x.1, (x.2 : ℝ)), hlt x⟩ : EndDomain Torus η))
      (continuous_sigmaMk.comp (Continuous.subtype_mk (by fun_prop) _))
  let P : C(Torus × Icc c (h i), M) :=
    ⟨fun x => H.isEmbedding.toHomeomorph.symm ⟨_, hmem x⟩,
      H.isEmbedding.toHomeomorph.symm.continuous.comp (hcont.subtype_mk hmem)⟩
  have hP : ∀ x, j (P x) = E i (x.1, x.2) := fun x =>
    congrArg Subtype.val (H.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmem x⟩)
  refine ⟨P, hP, fun x hx => (H.mem_manifoldInterior_iff _).2 fun k z hz => ?_⟩
  have := hP x
  rw [← hz, hE.apply_torus] at this
  have h1 := hinj (a₁ := ⟨k, (z, h k), hE.eta_lt k⟩) (a₂ := ⟨i, (x.1, x.2), hlt x⟩) this
  have h2 : h k = (x.2 : ℝ) := congrArg (fun y : EndDomain Torus η => y.2.1.2) h1
  have h3 : k = i := congrArg Sigma.fst h1
  subst h3
  exact hx.ne h2.symm

variable (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
  (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
    ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)

include hφ

omit [Finite ι] in
/-- A torus pushed into the interior gives, through `φ`, a map homotopic to the cusp torus. -/
theorem homotopic_torusMap {i : ι} (P : C(Torus × I, M)) (hP : ∀ z, P (z, 0) = e i z)
    (f : C(Torus, manifoldInterior 3 M)) (hf : ∀ z, (f z : M) = P (z, 1)) :
    ((φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).comp f).Homotopic
      (H.torusMap i) := by
  refine (hφ.comp (ContinuousMap.Homotopic.refl f)).trans ⟨{
    toFun := fun x => j (P (x.2, σ x.1))
    continuous_toFun := H.isEmbedding.continuous.comp (P.continuous.comp (by fun_prop))
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩
  · simp [hf]
  · simp [hP, torusMap]

omit [Finite ι] in
/-- The periods of a peripheral pair are periods of the cusp torus. -/
theorem exists_isTorusLift_of_isPeripheralPair {i : ι} {m l : Γ}
    (hp : IsPeripheralPair e φ i m l) : ∃ w, IsTorusLift (H.torusMap i) w m l := by
  obtain ⟨P, w, hP, hw, hPw⟩ := hp
  have hmem : ∀ z : Torus, P (z, 1) ∈ manifoldInterior 3 M := fun z => by
    obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
    rw [show Gaussian.torusExp v = (Circle.exp (2 * Real.pi * v.1), Circle.exp (2 * Real.pi * v.2))
      from rfl, hPw]
    exact (φ.symm _).2
  let f : C(Torus, manifoldInterior 3 M) := ⟨fun z => ⟨P (z, 1), hmem z⟩, by fun_prop⟩
  refine IsTorusLift.exists_of_homotopic (w := w) H.isUniformizingGroup
    (H.homotopic_torusMap φ hφ P hP f fun _ => rfl) ⟨hw, fun v => ?_⟩
  show _ = φ ⟨P (_, 1), _⟩
  rw [show (⟨P (Gaussian.torusExp v, 1), hmem _⟩ : manifoldInterior 3 M) =
    φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (w v)) from Subtype.ext
      (hPw v.1 v.2),
    φ.apply_symm_apply]

/-- The translations along the meridian and the longitude are a peripheral pair. -/
theorem isPeripheralPair (i : ι) :
    IsPeripheralPair e φ i (H.translation i 0 1) (H.translation i 1 0) := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  set c := (η i + h i) / 2 with hc
  have hηc : η i < c := by simp only [hc]; linarith [hE.eta_lt i]
  have hch : c < h i := by simp only [hc]; linarith [hE.eta_lt i]
  obtain ⟨Q, hQ, hQint⟩ := H.exists_endPoint hE i hηc
  let P : C(Torus × I, M) := ⟨fun x => Q (x.1, ⟨h i - (x.2 : ℝ) * (h i - c),
    by nlinarith [x.2.2.2], by nlinarith [x.2.2.1]⟩), Q.continuous.comp (by fun_prop)⟩
  have hP : ∀ z, P (z, 0) = e i z := fun z => H.isEmbedding.injective (by
    simp [P, hQ, hE.apply_torus])
  let f : C(Torus, manifoldInterior 3 M) :=
    ⟨fun z => ⟨P (z, 1), hQint _ (by simp [hch])⟩, by fun_prop⟩
  obtain ⟨w, hw⟩ := (H.isTorusLift_spherePoint i).exists_of_homotopic H.isUniformizingGroup
    (H.homotopic_torusMap φ hφ P hP f fun _ => rfl).symm
  refine ⟨P, w, hP, hw.1, fun s t => ?_⟩
  rw [hw.2 (s, t)]
  exact (congrArg Subtype.val (φ.symm_apply_apply (f (Gaussian.torusExp (s, t))))).symm

omit [Finite ι] in
/-- Any two peripheral pairs of a torus are conjugate. -/
theorem exists_conj_of_isPeripheralPair {i : ι} {m l m' l' : Γ}
    (hp : IsPeripheralPair e φ i m l) (hp' : IsPeripheralPair e φ i m' l') :
    ∃ γ : Γ, m' = γ * m * γ⁻¹ ∧ l' = γ * l * γ⁻¹ := by
  obtain ⟨w, hw⟩ := H.exists_isTorusLift_of_isPeripheralPair φ hφ hp
  obtain ⟨w', hw'⟩ := H.exists_isTorusLift_of_isPeripheralPair φ hφ hp'
  exact hw.exists_conj H.isUniformizingGroup hw'

/-- The image of a high horoball is, with its torus, a neighbourhood of the torus. -/
theorem cuspRegion_mem_nhdsSet {d : ι → ℝ} (hd : ∀ i, h i ≤ d i) (i : ι) :
    cuspRegion e φ (horoball g d) i ∈ 𝓝ˢ (range (e i)) := by
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have := H.isEmbedding.t2Space
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨K, hK, hKp⟩ := (H.isCuspData (h' := fun k => d k / ‖b k‖) fun k => by
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero k))]; exact hd k).exists_isCompact
  -- the points of the interior that stay out of the high horoballs are far from the boundary
  set A : Set M := Subtype.val '' (φ ⁻¹' (Quotient.mk _ '' K)) with hAdef
  have hA : IsClosed A :=
    ((φ.isCompact_preimage.2 (hK.image continuous_quotient_mk')).image
      continuous_subtype_val).isClosed
  have houtA : ∀ x : manifoldInterior 3 M, (x : M) ∉ A →
      ∃ k, ∃ p ∈ horoball g d k, Quotient.mk _ p = φ x := fun x hx => by
    obtain ⟨p, hp⟩ := Quotient.mk_surjective (φ x)
    obtain ⟨γ, hγ | ⟨k, hk⟩⟩ := hKp p
    · exact absurd ⟨x, ⟨_, hγ, (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)).trans hp⟩,
        rfl⟩ hx
    · refine ⟨k, γ • p, mem_horoball.2 ?_,
        (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩)).trans hp⟩
      rw [H.height_inv_smul_eq]
      exact (div_lt_iff₀' (norm_pos_iff.2 (H.meridian_ne_zero k))).1 hk
  set c := (η i + h i) / 2 with hc
  have hηc : η i < c := by simp only [hc]; linarith [hE.eta_lt i]
  have hch : c < h i := by simp only [hc]; linarith [hE.eta_lt i]
  obtain ⟨P, hP, hPint⟩ := H.exists_endPoint hE i hηc
  let top : Icc c (h i) := ⟨h i, hch.le, le_rfl⟩
  have htop : ∀ z, P (z, top) = e i z := fun z => H.isEmbedding.injective (by
    rw [hP, hE.apply_torus])
  obtain ⟨U, V, hU, hV, hUs, hVs, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Torus))
    (isCompact_singleton (x := top)) (hA.isOpen_compl.preimage P.continuous) (by
      rintro ⟨z, t⟩ ⟨-, rfl⟩ ⟨x, -, hx⟩
      rw [htop] at hx
      exact (H.mem_manifoldInterior_iff _).1 x.2 i z hx.symm)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV top (hVs rfl)
  set s₀ := max c (h i - ε) with hs₀
  have hs₀c : c ≤ s₀ := le_max_left _ _
  have hs₀h : s₀ < h i := max_lt hch (by linarith)
  have hopen : IsOpen (E i '' {p | s₀ < p.2}) := by
    have : E i '' {p | s₀ < p.2} = (fun x : EndDomain Torus η => E x.1 x.2.1) ''
        (Sigma.mk i '' {y | s₀ < y.1.2}) := by
      ext y
      simp only [image_image, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨p, hp, hy⟩ => ⟨⟨p, hηc.trans_le (hs₀c.trans hp.le)⟩, hp, hy⟩,
        fun ⟨p, hp, hy⟩ => ⟨p.1, hp, hy⟩⟩
    rw [this]
    exact hE.isOpenEmbedding.isOpenMap _ (isOpenMap_sigmaMk _
      (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)))
  refine mem_nhdsSet_iff_forall.2 fun x hx => mem_nhds_iff.2
    ⟨j ⁻¹' (E i '' {p | s₀ < p.2}), ?_, hopen.preimage H.isEmbedding.continuous, ?_⟩
  · rintro y ⟨⟨z, s⟩, hs : s₀ < s, hy⟩
    have hsh : s ≤ h i := not_lt.1 fun hlt =>
      (hE.range_eq.subset (mem_range_self y)) (mem_iUnion.2 ⟨i, (z, s), hlt, hy⟩)
    have hyP : y = P (z, ⟨s, hs₀c.trans hs.le, hsh⟩) := H.isEmbedding.injective (by rw [hP, ← hy])
    rcases hsh.lt_or_eq with hlt | rfl
    swap
    · exact .inl ⟨z, (H.isEmbedding.injective (by rw [hE.apply_torus, hy])).symm⟩
    have hymem : y ∈ manifoldInterior 3 M := hyP ▸ hPint _ hlt
    let t : Icc c (h i) := ⟨s, hs₀c.trans hs.le, hsh⟩
    let T : C(Torus × I, M) := ⟨fun p => P (p.1, ⟨h i - (p.2 : ℝ) * (h i - s),
      by nlinarith [p.2.2.2, hs₀c], by nlinarith [p.2.2.1]⟩), P.continuous.comp (by fun_prop)⟩
    let f : C(Torus, manifoldInterior 3 M) :=
      ⟨fun z' => ⟨P (z', t), hPint _ hlt⟩, by fun_prop⟩
    have hT0 : ∀ z', T (z', 0) = e i z' := fun z' => by simp [T, ← htop, top]
    obtain ⟨p, hp, hpz⟩ := H.exists_mem_horoball_of_homotopic hd
      (H.homotopic_torusMap φ hφ T hT0 f fun z' => by simp [T, f, t]) (fun z' =>
        houtA _ (hUV (show (z', t) ∈ U ×ˢ V from ⟨hUs (mem_univ z'), hball (by
          show dist s (h i) < ε
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          linarith [le_max_right c (h i - ε)])⟩))) z
    exact .inr ⟨⟨y, hymem⟩, ⟨p, hp, hpz.trans (congrArg φ (Subtype.ext hyP.symm))⟩, rfl⟩
  · obtain ⟨z, rfl⟩ := hx
    exact ⟨(z, h i), hs₀h, (hE.apply_torus i z).symm⟩

end IsHoroballTruncationBy

end Canon

end
