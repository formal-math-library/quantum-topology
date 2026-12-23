/-
Isotopies which follow a moving regular level of a closed four-manifold with tubes in it.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.ProofIsotopies
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.TimeFlow

/-!
# Moving levels with tubes

A smooth family of functions on a closed four-manifold for which zero is always a regular value is
followed by an isotopy, which keeps the points where the functions do not change.  So the nodes of
the proof given by a moving regular level with moving tubes are isotopic.

## Main results

* `Links5.Cerf.exists_isotopy_of_regular`: the isotopy.
* `Links5.Cerf.eqvGen_isProofIsotopy_of_family`: the nodes at both ends are isotopic.
-/

open Set Filter Function Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] {H : ℝ × M → ℝ} {m : ℕ}

omit [CompactSpace M] [T2Space M] in
/-- Near a zero which is regular at its time the function rises along a field without a component in
the direction of time. -/
theorem exists_local_rising (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ H) {p : ℝ × M}
    (hp : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => H (p.1, y)) p.2 ≠ 0) :
    ∃ U ∈ 𝓝 p, ∃ Z : (q : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 4)) q,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)).tangent ∞
        (fun q => (⟨q, Z q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 4)) (ℝ × M))) U ∧
      ∀ q ∈ U, (Z q : ℝ × EuclideanSpace ℝ (Fin 4)).1 = 0 ∧
        (0 : ℝ) < mfderiv (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) H q (Z q) := by
  obtain ⟨U₀, hU₀, Z₀, hZ₀, hZ₀1⟩ := exists_local_field_mfderiv_eq_one
    (f := fun y => H (p.1, y)) (hH.comp (contMDiff_const.prodMk contMDiff_id)) hp
  set U₁ : Set (ℝ × M) := univ ×ˢ interior U₀
  let Z₁ : (q : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 4)) q := fun q => ((0 : ℝ), Z₀ q.2)
  have hZ₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)).tangent ∞
      (fun q => (⟨q, Z₁ q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 4)) (ℝ × M))) U₁ :=
    contMDiffOn_verticalField (hZ₀.mono interior_subset)
  set g : ℝ × M → ℝ := fun q => mfderiv (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) H q (Z₁ q)
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ g U₁ :=
    contMDiffOn_mfderiv_apply_field hH hZ₁
  have hU₁ : IsOpen U₁ := isOpen_univ.prod isOpen_interior
  have hp1 : p ∈ U₁ := ⟨mem_univ _, mem_interior_iff_mem_nhds.2 hU₀⟩
  have hgp : g p = 1 := by
    refine (mfderiv_prod_eq_add_apply ((hH p).mdifferentiableAt (by simp))).trans ?_
    refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
    exact hZ₀1 p.2 (mem_of_mem_nhds hU₀)
  refine ⟨U₁ ∩ g ⁻¹' Ioi 0, (hg.continuousOn.isOpen_inter_preimage hU₁ isOpen_Ioi).mem_nhds
    ⟨hp1, by simp [hgp]⟩, Z₁, hZ₁.mono inter_subset_left, fun q hq => ⟨rfl, hq.2⟩⟩

/-- **Isotopies follow moving regular levels.**  If zero is always a regular value of a smooth
family of functions on a closed four-manifold, an isotopy carries the first function to the later
ones, up to positive factors.  It keeps the points at which the functions do not change. -/
theorem exists_isotopy_of_regular (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ t x, H (t, x) = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => H (t, y)) x ≠ 0) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, IsCompactlySupportedIsotopy (𝓡 4) ψ ∧
      (∀ t x, ∃ k : ℝ, 0 < k ∧ H (t, ψ t x) = k * H (0, x)) ∧
      ∀ x, (∀ t, H (t, x) = H (0, x)) → ∀ t, ψ t x = x := by
  set J := 𝓘(ℝ, ℝ).prod (𝓡 4)
  obtain ⟨Z, hZ⟩ := exists_contMDiffSection_forall_mem_convex_of_local J
    (TangentSpace J) (n := (⊤ : ℕ∞))
    (fun p : ℝ × M => {v : TangentSpace J p | (v : ℝ × EuclideanSpace ℝ (Fin 4)).1 = 0 ∧
      (H p = 0 → (0 : ℝ) < mfderiv J 𝓘(ℝ, ℝ) H p v)})
    (fun p v hv w hw a b ha hb hab => ⟨by
        show a * (v : ℝ × EuclideanSpace ℝ (Fin 4)).1 +
          b * (w : ℝ × EuclideanSpace ℝ (Fin 4)).1 = 0
        rw [hv.1, hw.1]; ring, fun hp => by
        rw [map_add, map_smul, map_smul]
        exact convex_Ioi (0 : ℝ) (hv.2 hp) (hw.2 hp) ha hb hab⟩) fun p => by
    by_cases hp : H p = 0
    · obtain ⟨U, hU, Z, hZ, hZU⟩ := exists_local_rising hH (hreg p.1 p.2 hp)
      exact ⟨U, hU, Z, hZ, fun q hq => ⟨(hZU q hq).1, fun _ => (hZU q hq).2⟩⟩
    · exact ⟨{q | H q ≠ 0}, hH.continuous.continuousAt.eventually_ne hp, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace J (M := ℝ × M))).contMDiffOn,
        fun q hq => ⟨rfl, fun h => absurd h hq⟩⟩
  let d : ℝ × M → ℝ := fun p => mfderiv J 𝓘(ℝ, ℝ) H p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 4)))
  let g : ℝ × M → ℝ := fun p => mfderiv J 𝓘(ℝ, ℝ) H p (Z p)
  have hd : ContMDiff J 𝓘(ℝ, ℝ) ∞ d := contMDiffOn_univ.1
    (contMDiffOn_mfderiv_apply_field hH contMDiff_timeField.contMDiffOn)
  have hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g := contMDiffOn_univ.1
    (contMDiffOn_mfderiv_apply_field hH Z.contMDiff.contMDiffOn)
  have hpos : ∀ p, 0 < g p ^ 2 + H p ^ 2 := fun p => by
    by_cases hp : H p = 0
    · have : 0 < g p := (hZ p).2 hp
      positivity
    · positivity
  let c : ℝ × M → ℝ := fun p => -(d p * g p / (g p ^ 2 + H p ^ 2))
  have hc : ContMDiff J 𝓘(ℝ, ℝ) ∞ c :=
    ((hd.mul hg).div₀ ((hg.pow 2).add (hH.pow 2)) fun p => (hpos p).ne').neg
  let e : (p : ℝ × M) → TangentSpace J p := fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 4)))
  let W : (p : ℝ × M) → TangentSpace J p := fun p => e p + c p • Z p
  have hW : ContMDiff J J.tangent ∞ fun p => (⟨p, W p⟩ : TangentBundle J (ℝ × M)) :=
    contMDiff_timeField.add_section (hc.smul_section Z.contMDiff)
  obtain ⟨ψ, hψ, hψW, hψ0⟩ := exists_isotopy_of_timeField hW (fun p => by
    show (1 : ℝ) + c p * (Z p : ℝ × EuclideanSpace ℝ (Fin 4)).1 = 1
    rw [(hZ p).1, mul_zero, add_zero]) isCompact_univ fun p hp => absurd (mem_univ _) hp
  have hWH : ∀ p, mfderiv J 𝓘(ℝ, ℝ) H p (W p) = d p + c p * g p := fun p => by
    let D : ℝ × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := mfderiv J 𝓘(ℝ, ℝ) H p
    exact (map_add D (e p) (c p • Z p)).trans (congrArg (D (e p) + ·) (map_smul D (c p) (Z p)))
  refine ⟨ψ, hψ, fun t x => ?_, fun x hx => hψ0 x fun t => ?_⟩
  · let k : ℝ → ℝ := fun s =>
      d (s, ψ s x) * H (s, ψ s x) / (g (s, ψ s x) ^ 2 + H (s, ψ s x) ^ 2)
    have hk : Continuous k := ((hd.continuous.mul hH.continuous).div
      ((hg.continuous.pow 2).add (hH.continuous.pow 2)) fun p => (hpos p).ne').comp
        (hψW x).continuous
    have hu : ∀ s, HasDerivAt (fun s => H (s, ψ s x)) (k s * H (s, ψ s x)) s := fun s => by
      refine (hasDerivAt_comp_of_hasMFDerivAt ((hH _).mdifferentiableAt (by simp))
        (hψW x s)).congr_deriv ((hWH _).trans ?_)
      have h2 := (hpos (s, ψ s x)).ne'
      simp only [k, c]
      field_simp
      ring
    have hK : ∀ s, HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, k r) (k s) s := fun s =>
      (hk.integral_hasStrictDerivAt 0 s).hasDerivAt
    have h1 : ∀ s, HasDerivAt (fun s => H (s, ψ s x) * Real.exp (-∫ r in (0 : ℝ)..s, k r)) 0 s :=
      fun s => ((hu s).mul (hK s).neg.exp).congr_deriv (by ring)
    refine ⟨Real.exp (∫ r in (0 : ℝ)..t, k r), Real.exp_pos _, ?_⟩
    have h3 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) t 0
    simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, hψ.2.1] at h3
    have h4 : H (0, (Diffeomorph.refl (𝓡 4) M ∞) x) = H (0, x) := rfl
    rw [← h4, ← h3, mul_comm, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · have h0 : d (t, x) = 0 := by
      refine (mfderiv_prod_eq_add_apply ((hH (t, x)).mdifferentiableAt (by simp))).trans ?_
      have : (fun s => H (s, x)) = fun _ => H (0, x) := funext hx
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => H (s, x)) t (1 : ℝ) + _ = _
      rw [this, mfderiv_const]
      exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
    show (0 : EuclideanSpace ℝ (Fin 4)) + c (t, x) • (Z (t, x) : ℝ × EuclideanSpace ℝ (Fin 4)).2 = 0
    simp only [c, h0, zero_mul, zero_div, neg_zero, zero_smul, add_zero]

/-- The nodes of the proof at the ends of a moving regular level with moving tubes are isotopic. -/
theorem eqvGen_isProofIsotopy_of_family (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ t x, H (t, x) = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun y => H (t, y)) x ≠ 0)
    {T : ℝ → Fin m → ℝ × ℂ → M}
    (hT : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => T q.1 i q.2)
    (hTs : ∀ t, IsTubeSystem {x | H (t, x) = 0} (T t)) :
    Relation.EqvGen IsProofIsotopy ⟨fun x => H (0, x), m, T 0⟩ ⟨fun x => H (1, x), m, T 1⟩ := by
  obtain ⟨ψ, hψ, hval, -⟩ := exists_isotopy_of_regular hH hreg
  have h0 : ∀ x, ψ 0 x = x := fun x => by
    rw [hψ.2.1]
    rfl
  have hslice : ∀ t, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => H (t, x) := fun t =>
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hneg : ∀ t x, H (t, ψ t x) < 0 ↔ H (0, x) < 0 := fun t x => by
    obtain ⟨k, hk, h⟩ := hval t x
    rw [h, ← smul_eq_mul, smul_neg_iff_of_pos_left hk]
  have hzero : ∀ t x, H (t, ψ t x) = 0 ↔ H (0, x) = 0 := fun t x => by
    obtain ⟨k, hk, h⟩ := hval t x
    rw [h, mul_eq_zero, or_iff_right hk.ne']
  have himage : ∀ t, ψ t '' {x | H (0, x) = 0} = {x | H (t, x) = 0} := fun t => by
    rw [show {x | H (0, x) = 0} = ψ t ⁻¹' {x | H (t, x) = 0} from
      Set.ext fun x => (hzero t x).symm]
    exact image_preimage_eq _ (ψ t).surjective
  have himage' : ψ 1 '' {x | H (0, x) < 0} = {x | H (1, x) < 0} := by
    rw [show {x | H (0, x) < 0} = ψ 1 ⁻¹' {x | H (1, x) < 0} from
      Set.ext fun x => (hneg 1 x).symm]
    exact image_preimage_eq _ (ψ 1).surjective
  have hback : ∀ t, (ψ t).symm '' {x | H (t, x) = 0} = {x | H (0, x) = 0} := fun t => by
    rw [← himage t, image_image]
    simp
  have hsymm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun q : ℝ × M => (ψ q.1).symm q.2 :=
    fun q => contMDiffAt_symm_family hψ.1 BoundarylessManifold.isInteriorPoint
  -- the tubes brought to the last level
  have hK : ∀ t, IsTubeSystem {x | H (1, x) = 0} fun i p => ψ 1 ((ψ t).symm (T t i p)) :=
    fun t => by
      have h1 := ((hTs t).image (ψ t).symm).image (ψ 1)
      rwa [hback, himage] at h1
  have hR : ∀ t {U : Fin m → ℝ × ℂ → M}, IsTubeSystem {x | H (t, x) = 0} U →
      (⟨fun x => H (t, x), m, U⟩ : Node M).IsRegular := fun t U hU =>
    ⟨hslice t, hreg t, hU⟩
  obtain ⟨K, hKc, hKψ⟩ := hψ.2.2
  let A : Node M := ⟨fun x => H (0, x), m, T 0⟩
  let B : Node M := ⟨fun x => H (1, x), m, fun i p => ψ 1 (T 0 i p)⟩
  let C : Node M := ⟨fun x => H (1, x), m, T 1⟩
  have hB : B.IsRegular := hR 1 (himage 1 ▸ (hTs 0).image (ψ 1))
  have h1 : A.IsAmbient B := ⟨ψ 1, Equiv.refl _, ⟨ψ, hψ.1, hsymm, h0, rfl, K, hKc, subset_univ _,
    hKψ⟩, himage', himage 1, fun i p => rfl⟩
  have h2 : B.IsTubeIsotopy C := ⟨rfl, rfl, Equiv.refl _,
    fun t i p => ψ 1 ((ψ t).symm (T t i p)),
    fun i => (ψ 1).contMDiff.comp (hsymm.comp (contMDiff_fst.prodMk (hT i))), hK,
    funext fun i => funext fun p => congrArg (ψ 1) ((ψ 0).injective
      (((ψ 0).apply_symm_apply _).trans (h0 _).symm)),
    fun i => funext fun p => (ψ 1).apply_symm_apply _⟩
  exact .trans _ B _ (.rel _ _ ⟨hR 0 (hTs 0), hB, .inl h1⟩)
    (.rel _ _ ⟨hB, hR 1 (hTs 1), .inr (.inl h2)⟩)

end Links5.Cerf
