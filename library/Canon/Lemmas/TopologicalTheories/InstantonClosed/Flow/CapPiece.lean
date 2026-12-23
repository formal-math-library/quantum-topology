/-
Gauge transformations supported in caps, and the decomposition of every gauge transformation.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SphereCollapse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.SpherePiece

/-!
# Cap pieces

For a map `f` to `ℝ³` on an open set `U` whose values lie outside the unit ball off a compact
subset, the cap piece is the cap map of `f` on `U` and `1` elsewhere; families of such maps give
families of gauge transformations.  After a constant factor `-1` is a regular value of a gauge
transformation `g`, with finitely many preimages, and squeezing the sphere to a small cap around
`-1` moves `g` by a homotopy to a product of small cap pieces at these preimages, or their
conjugates.  So an additive homotopy invariant function which takes one value `c` on all small cap
pieces at positive preimages takes an integer multiple of `c` at `g`.

## Main definitions

* `FarTopology.InstantonClosed.capPiece`: the piece.

## Main results

* `FarTopology.InstantonClosed.exists_zsmul_of_capPieces`: the decomposition.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold InstantonFloer.Closed

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

open Classical in
/-- The cap map of `f` on `U`, and `1` elsewhere. -/
def capPiece (U : Set M) (f : M → EuclideanSpace ℝ (Fin 3)) : M → ℍ[ℝ] :=
  fun y => if y ∈ U then capMap (f y) else 1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The piece is `1` where the map lies outside the unit ball. -/
theorem capPiece_of_one_le {U : Set M} {f : M → EuclideanSpace ℝ (Fin 3)} {y : M}
    (h : y ∈ U → 1 ≤ ‖f y‖) : capPiece U f y = 1 := by
  by_cases hy : y ∈ U
  · rw [capPiece, if_pos hy, capMap_of_one_le (h hy)]
  · rw [capPiece, if_neg hy]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The piece depends on a smaller set only, if the map lies outside the unit ball off it. -/
theorem capPiece_eq_of_subset {U V : Set M} (hVU : V ⊆ U) {f : M → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ y ∈ U, y ∉ V → 1 ≤ ‖f y‖) : capPiece U f = capPiece V f := funext fun y => by
  by_cases hy : y ∈ V
  · rw [capPiece, capPiece, if_pos hy, if_pos (hVU hy)]
  · rw [capPiece_of_one_le fun hU => h y hU hy, capPiece, if_neg hy]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The conjugate of a piece is the piece of the opposite map. -/
theorem star_capPiece (U : Set M) (f : M → EuclideanSpace ℝ (Fin 3)) :
    (fun y => star (capPiece U f y)) = capPiece U fun y => -f y := funext fun y => by
  by_cases hy : y ∈ U
  · simp [capPiece, hy, capMap_neg]
  · simp [capPiece, hy]

/-- **Families of maps give families of gauge transformations**, if outside a compact subset
their values lie outside the unit ball. -/
theorem contMDiff_capPiece_family [T2Space M] {U K : Set M} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {F : ℝ → M → EuclideanSpace ℝ (Fin 3)}
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : ℝ × M => F p.1 p.2) (univ ×ˢ U))
    (hout : ∀ s, ∀ y ∈ U, y ∉ K → 1 ≤ ‖F s y‖) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => capPiece U (F p.1) p.2) ∧
      ∀ s, capPiece U (F s) ∈ gaugeGroup M := by
  have hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => capPiece U (F p.1) p.2 := fun p => by
    by_cases hp : p.2 ∈ U
    · have hn : univ ×ˢ U ∈ 𝓝 p := (isOpen_univ.prod hU).mem_nhds ⟨trivial, hp⟩
      exact (contDiff_capMap.contDiffAt.comp_contMDiffAt (hF.contMDiffAt hn)).congr_of_eventuallyEq
        (mem_of_superset hn fun q hq => if_pos hq.2)
    · refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds fun h => hp (hKU h))] with q hq
      exact capPiece_of_one_le fun hqU => hout q.1 q.2 hqU hq
  refine ⟨hs, fun s => ⟨hs.comp (contMDiff_const.prodMk contMDiff_id), fun y => ?_⟩⟩
  by_cases hy : y ∈ U
  · rw [capPiece, if_pos hy, norm_capMap]
  · rw [capPiece, if_neg hy, norm_one]

/-- A homotopy invariant function takes equal values at the ends of a family of pieces. -/
theorem apply_capPiece_eq [T2Space M] {A : Type} {Φ : (M → ℍ[ℝ]) → A}
    (hhom : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Φ (Gs 0) = Φ (Gs 1))
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F : ℝ → M → EuclideanSpace ℝ (Fin 3)}
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p : ℝ × M => F p.1 p.2) (univ ×ˢ U))
    (hout : ∀ s, ∀ y ∈ U, y ∉ K → 1 ≤ ‖F s y‖) :
    Φ (capPiece U (F 0)) = Φ (capPiece U (F 1)) :=
  hhom (fun s => capPiece U (F s)) (contMDiff_capPiece_family hU hK hKU hF hout).1
    (contMDiff_capPiece_family hU hK hKU hF hout).2

/-- A unit quaternion has real part at least `-1`, and equality only at `-1`. -/
theorem neg_one_lt_re {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (h : u ≠ -1) : -1 < u.re := by
  have h1 : u.re * u.re + u.imI * u.imI + u.imJ * u.imJ + u.imK * u.imK = 1 := by
    have := Quaternion.normSq_eq_norm_mul_self u
    rw [Quaternion.normSq_def', hu] at this
    nlinarith
  by_contra hle
  refine h ?_
  ext <;> simp <;> nlinarith [mul_self_nonneg u.imI, mul_self_nonneg u.imJ, mul_self_nonneg u.imK,
    mul_self_nonneg (u.re + 1)]

/-- Near a compact set where a continuous function is positive it exceeds every small number. -/
theorem eventually_lt_of_pos {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsCompact C)
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ C, 0 < f x) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ C, ε < f x :=
  hC.eventually_forall_of_forall_eventually fun x hx =>
    (continuous_fst.continuousAt (x := ((0 : ℝ), x))).eventually_lt
      (hf.comp continuous_snd).continuousAt (hpos x hx)

/-- A homotopy of the unit quaternions gives one of gauge transformations. -/
theorem comp_mem_gaugeGroup {H : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hs : ∀ s y, ‖y‖ = 1 → ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => H p.1 p.2) (s, y))
    (hn : ∀ s y, ‖y‖ = 1 → ‖H s y‖ = 1) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => H (φ p.1) (g p.2)) ∧
      ∀ s, (fun x => H (φ s) (g x)) ∈ gaugeGroup M := by
  have hj : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => H (φ p.1) (g p.2) :=
    fun p => (hs _ _ (hg.2 p.2)).comp_contMDiffAt (f := fun p : ℝ × M => (φ p.1, g p.2))
      (((hφ.contMDiff.comp contMDiff_fst).prodMk_space (hg.1.comp contMDiff_snd)) p)
  exact ⟨hj, fun s => ⟨hj.comp (contMDiff_const.prodMk contMDiff_id), fun x => hn _ _ (hg.2 x)⟩⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {A : Type} [AddCommGroup A]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- An additive homotopy invariant function vanishes at the constants. -/
theorem apply_const_eq_zero {Φ : (M → ℍ[ℝ]) → A}
    (hmul : ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, Φ (g * h) = Φ g + Φ h)
    (hhom : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Φ (Gs 0) = Φ (Gs 1))
    {p : ℍ[ℝ]} (hp : ‖p‖ = 1) : Φ (fun _ => p) = 0 := by
  have h1 : Φ 1 = 0 := by
    have := hmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact left_eq_add.1 this
  have hcm : ∀ p : ℍ[ℝ], ‖p‖ = 1 → (fun _ : M => p) ∈ gaugeGroup M := fun p hp =>
    ⟨contMDiff_const, fun _ => hp⟩
  have hconst : ∀ p : ℍ[ℝ], ‖p‖ = 1 → p ≠ -1 → Φ (fun _ => p) = 0 := fun p hp hp' => by
    set w : ℝ → ℍ[ℝ] := fun s => (1 - Real.smoothTransition s) • (1 : ℍ[ℝ]) +
      Real.smoothTransition s • p with hw
    have hw0 : ∀ s, w s ≠ 0 := fun s h0 => by
      refine hp' ?_
      have h2 := eq_neg_of_add_eq_zero_right h0
      have h3 := congrArg norm h2
      rw [norm_smul, norm_neg, norm_smul, hp, norm_one, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg s),
        abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one s))] at h3
      have h4 : Real.smoothTransition s = 1 / 2 := by linarith
      rw [h4] at h2
      norm_num at h2
      exact smul_right_injective ℍ[ℝ] (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (h2.trans (smul_neg _ _).symm)
    have hws : ContDiff ℝ ∞ w :=
      ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
        (Real.smoothTransition.contDiff.smul contDiff_const)
    have hn : ∀ s, ‖‖w s‖⁻¹ • w s‖ = 1 := fun s => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 s))]
    have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun s => ‖w s‖⁻¹ • w s := fun s =>
      (contDiffAt_norm_inv_smul hws.contDiffAt (hw0 s)).contMDiffAt
    have h := hhom (fun s _ => ‖w s‖⁻¹ • w s) (hc.comp contMDiff_fst) fun s => hcm _ (hn s)
    simp only [hw, Real.smoothTransition.zero_of_nonpos le_rfl,
      Real.smoothTransition.one_of_one_le le_rfl, sub_zero, sub_self, zero_smul, one_smul,
      add_zero, zero_add, norm_one, inv_one, hp] at h
    rw [← h]
    exact h1
  rcases ne_or_eq p (-1) with hp' | rfl
  · exact hconst p hp hp'
  · have hi : ‖SingularInstanton.imUnit 0‖ = 1 ∧ SingularInstanton.imUnit 0 ≠ -1 := by
      refine ⟨?_, fun h => by simpa [imUnit_re] using congrArg QuaternionAlgebra.re h⟩
      have h2 : ‖SingularInstanton.imUnit 0‖ * ‖SingularInstanton.imUnit 0‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
      nlinarith [norm_nonneg (SingularInstanton.imUnit 0)]
    rw [show (fun _ : M => (-1 : ℍ[ℝ])) = (fun _ => SingularInstanton.imUnit 0) *
      (fun _ => SingularInstanton.imUnit 0) from funext fun _ => by
        simp [SingularInstanton.imUnit_mul_self], hmul _ (hcm _ hi.1) _ (hcm _ hi.1),
      hconst _ hi.1 hi.2, add_zero]

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

omit [CompactSpace M] in
/-- Preimages of `-1` where the matrix is invertible are isolated. -/
theorem exists_isolated_preimage {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {x : M} (hx : g x = -1)
    (hd : 0 < (logDerivMatrix e g x).det) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, g y = -1 → y = x := by
  obtain ⟨-, -, τ, -, -, -, -, -, hxτ, hq⟩ := exists_spherePiece e hg hd
  exact ⟨τ.source, τ.open_source, hxτ, fun y hy hy' => τ.injOn hy hxτ
    (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective
      (show unitQuaternion (τ y) = unitQuaternion (τ x) by rw [hq y hy, hq x hxτ, hy', hx])))⟩

/-- **The decomposition**: an additive homotopy invariant function with one value `c` on the small
cap pieces at positive preimages of `-1` takes integer multiples of `c` only. -/
theorem exists_zsmul_of_capPieces {Φ : (M → ℍ[ℝ]) → A}
    (hmul : ∀ g ∈ gaugeGroup M, ∀ h ∈ gaugeGroup M, Φ (g * h) = Φ g + Φ h)
    (hhom : ∀ Gs : ℝ → M → ℍ[ℝ],
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × M => Gs q.1 q.2) →
      (∀ s, Gs s ∈ gaugeGroup M) → Φ (Gs 0) = Φ (Gs 1))
    {c : A} (hpiece : ∀ γ ∈ gaugeGroup M, ∀ x, γ x = -1 → 0 < (logDerivMatrix e γ x).det →
      ∃ U₀ ∈ 𝓝 x, ∀ U : Set M, IsOpen U → x ∈ U → U ⊆ U₀ →
        ∀ᶠ r : ℝ in 𝓝[>] 0, Φ (capPiece U fun y => -(r⁻¹ • imPart (γ y))) = c)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) : ∃ k : ℤ, Φ g = k • c := by
  classical
  have h1 : Φ 1 = 0 := apply_const_eq_zero hmul hhom (norm_one (α := ℍ[ℝ]))
  -- a regular value moved to `-1`
  obtain ⟨v, hv, hreg⟩ := exists_regular_unit e hg
  have hpn : ‖-star v‖ = 1 := by rw [norm_neg, norm_star, hv]
  set g₁ : M → ℍ[ℝ] := fun x => -star v * g x with hg₁
  have hcm : (fun _ : M => -star v) ∈ gaugeGroup M := ⟨contMDiff_const, fun _ => hpn⟩
  have hg₁m : g₁ ∈ gaugeGroup M := mul_mem_gaugeGroup hcm hg
  suffices hmain : ∃ k : ℤ, Φ g₁ = k • c by
    obtain ⟨k, hk⟩ := hmain
    have := hmul _ hcm g hg
    rw [apply_const_eq_zero hmul hhom hpn, zero_add,
      show (fun _ => -star v) * g = g₁ from rfl, hk] at this
    exact ⟨k, this.symm⟩
  have hdet : ∀ x, g₁ x = -1 → (logDerivMatrix e g₁ x).det ≠ 0 := fun x hx => by
    rw [logDerivMatrix_const_mul e hg hpn]
    refine hreg x ?_
    have hvv : v * star v = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hv]; simp
    have h2 := congrArg (v * ·) hx
    simpa [hg₁, ← mul_assoc, hvv] using h2
  set S := {x | g₁ x = -1}
  -- the neighbourhoods at the preimages
  have hlocal : ∀ x ∈ S, ∃ (γ : M → ℍ[ℝ]) (W : Set M),
      (γ = g₁ ∨ γ = fun y => star (g₁ y)) ∧ IsOpen W ∧ x ∈ W ∧ (∀ y ∈ W, y ∈ S → y = x) ∧
      (∀ y ∈ W, (g₁ y).re < 0) ∧ ∀ U : Set M, IsOpen U → x ∈ U → U ⊆ W →
        ∀ᶠ r : ℝ in 𝓝[>] 0, Φ (capPiece U fun y => -(r⁻¹ • imPart (γ y))) = c := fun x hx => by
    obtain ⟨γ, hγm, hγx, hd, hiff, hγ⟩ : ∃ γ ∈ gaugeGroup M, γ x = -1 ∧
        0 < (logDerivMatrix e γ x).det ∧ (∀ y, g₁ y = -1 → γ y = -1) ∧
        (γ = g₁ ∨ γ = fun y => star (g₁ y)) := by
      rcases (hdet x hx).lt_or_gt with h | h
      · exact ⟨_, star_mem_gaugeGroup hg₁m, (congrArg star (hx : g₁ x = -1)).trans (by simp),
          by rw [det_logDerivMatrix_star e hg₁m hx]; linarith,
          fun y hy => (congrArg star hy).trans (by simp), Or.inr rfl⟩
      · exact ⟨_, hg₁m, hx, h, fun y hy => hy, Or.inl rfl⟩
    obtain ⟨V, hV, hxV, hiso⟩ := exists_isolated_preimage e hγm hγx hd
    obtain ⟨U₀, hU₀, hval⟩ := hpiece γ hγm x hγx hd
    have hneg : IsOpen {y | (g₁ y).re < 0} :=
      isOpen_lt (contDiff_quaternion_re.continuous.comp hg₁m.1.continuous) continuous_const
    exact ⟨γ, V ∩ interior U₀ ∩ {y | (g₁ y).re < 0}, hγ,
      (hV.inter isOpen_interior).inter hneg,
      ⟨⟨hxV, mem_interior_iff_mem_nhds.2 hU₀⟩, by
        show (g₁ x).re < 0
        rw [show g₁ x = -1 from hx]
        simp⟩,
      fun y hy hy' => hiso y hy.1.1 (hiff y hy'), fun y hy => hy.2,
      fun U hU hxU hUW => hval U hU hxU fun y hy => interior_subset (hUW hy).1.2⟩
  choose! γ W₀ hγ hW₀o hxW₀ hiso hneg hval using hlocal
  have hScl : IsClosed S := isClosed_eq hg₁m.1.continuous continuous_const
  have hSf : S.Finite := by
    obtain ⟨t, ht, hcov⟩ := hScl.isCompact.elim_nhds_subcover W₀
      fun x hx => (hW₀o x hx).mem_nhds (hxW₀ x hx)
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    rwa [hiso x (ht x hxt) y hyx hy]
  obtain ⟨U, hU, hUd⟩ := hSf.t2_separation
  set W : M → Set M := fun x => U x ∩ W₀ x
  have hWo : ∀ x ∈ S, IsOpen (W x) := fun x hx => (hU x).2.inter (hW₀o x hx)
  have hxW : ∀ x ∈ S, x ∈ W x := fun x hx => ⟨(hU x).1, hxW₀ x hx⟩
  have hWd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (W x) (W y) := fun x hx y hy hxy =>
    (hUd hx hy hxy).mono inter_subset_left inter_subset_left
  -- the cap
  obtain ⟨r, ⟨⟨hrC, hrS⟩, hr1⟩, hr0⟩ : ∃ r : ℝ, (((∀ y ∈ (⋃ x ∈ S, W x)ᶜ, r ^ 2 < (g₁ y).re + 1) ∧
      ∀ x ∈ S, Φ (capPiece (W x) fun y => -(r⁻¹ • imPart (γ x y))) = c) ∧ r ≤ 1 / 2) ∧ 0 < r := by
    refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    refine (((?_ : ∀ᶠ r : ℝ in 𝓝[>] 0, _).and ((hSf.eventually_all).2 fun x hx =>
      hval x hx (W x) (hWo x hx) (hxW x hx) inter_subset_right)).and
        (nhdsWithin_le_nhds (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and
          self_mem_nhdsWithin
    refine nhdsWithin_le_nhds ?_
    have h0 : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    refine h0.eventually (eventually_lt_of_pos
      (isOpen_biUnion hWo).isClosed_compl.isCompact
      ((contDiff_quaternion_re.continuous.comp hg₁m.1.continuous).add continuous_const)
      fun y hy => ?_)
    have := neg_one_lt_re (hg₁m.2 y) fun h => hy (mem_biUnion h (hxW y h))
    show 0 < (g₁ y).re + 1
    linarith
  obtain ⟨H, hHs, hHn, hH0, hHcap, hH1, hHstar⟩ := exists_collapse hr0 hr1
  -- the factors
  obtain ⟨hj, hjm⟩ := comp_mem_gaugeGroup hHs hHn contDiff_id hg₁m
  set G : Finset M → M → ℍ[ℝ] := fun t y => if y ∈ ⋃ x ∈ t, W x then H 1 (g₁ y) else 1 with hG
  have hGm : ∀ t : Finset M, ↑t ⊆ S → G t ∈ gaugeGroup M := fun t ht => by
    refine ⟨fun y => ?_, fun y => ?_⟩
    · by_cases hy : y ∈ ⋃ x ∈ t, W x
      · exact ((hjm 1).1 y).congr_of_eventuallyEq (Filter.mem_of_superset
          ((isOpen_biUnion fun x hx => hWo x (ht hx)).mem_nhds hy) fun z hz => if_pos hz)
      · refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
        rcases lt_or_ge (-1 + r ^ 2) (g₁ y).re with h | h
        · filter_upwards [(isOpen_lt continuous_const
            (contDiff_quaternion_re.continuous.comp hg₁m.1.continuous)).mem_nhds h] with z hz
          simp only [hG]
          split_ifs
          · exact hH1 _ (hg₁m.2 z) (le_of_lt hz)
          · rfl
        · have hy' : y ∈ ⋃ x ∈ S, W x := by
            by_contra hy'
            linarith [hrC y hy']
          obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy'
          filter_upwards [(hWo x hx).mem_nhds hyx] with z hz
          refine if_neg fun hz' => ?_
          obtain ⟨x', hx', hzx'⟩ := mem_iUnion₂.1 hz'
          refine disjoint_left.1 (hWd x hx x' (ht hx') ?_) hz hzx'
          rintro rfl
          exact hy (mem_iUnion₂.2 ⟨x, hx', hyx⟩)
    · simp only [hG]
      split_ifs
      · exact hHn 1 _ (hg₁m.2 y)
      · exact norm_one
  -- one factor
  have hone : ∀ x ∈ S, ∃ k : ℤ, Φ (G {x}) = k • c := fun x hx => by
    have hxm := hGm {x} (by simpa using hx)
    have hGx : G {x} = capPiece (W x) fun y => -(r⁻¹ • imPart (g₁ y)) := funext fun y => by
      by_cases hy : y ∈ W x
      · simp [hG, capPiece, hy, hHcap _ (hg₁m.2 y) (hneg x hx y hy.2)]
      · simp [hG, capPiece, hy]
    rcases hγ x hx with h | h
    · exact ⟨1, by rw [hGx, ← h, hrS x hx, one_zsmul]⟩
    · have hstar : (fun y => star (G {x} y)) =
          capPiece (W x) fun y => -(r⁻¹ • imPart (γ x y)) := by
        rw [hGx, star_capPiece, h]
        simp [imPart_star]
      have h2 := hmul _ hxm _ (star_mem_gaugeGroup hxm)
      rw [show G {x} * (fun y => star (G {x} y)) = 1 from
        funext (mul_star_of_mem_gaugeGroup hxm), h1, hstar, hrS x hx] at h2
      exact ⟨-1, by rw [neg_one_zsmul, eq_neg_iff_add_eq_zero, ← h2]⟩
  have hall : ∀ t : Finset M, ↑t ⊆ S → ∃ k : ℤ, Φ (G t) = k • c := fun t => by
    induction t using Finset.induction with
    | empty =>
      intro _
      exact ⟨0, by rw [show G ∅ = 1 from funext fun y => by simp [hG], h1, zero_zsmul]⟩
    | @insert x t hxt ih =>
      intro ht
      have hx : x ∈ S := ht (Finset.mem_insert_self x t)
      have ht' : ↑t ⊆ S := fun z hz => ht (Finset.mem_insert_of_mem hz)
      have hsplit : G (insert x t) = G {x} * G t := funext fun y => by
        by_cases hy : y ∈ W x
        · have hy' : y ∉ ⋃ z ∈ t, W z := fun hy' => by
            obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy'
            exact disjoint_left.1 (hWd x hx z (ht' hz) fun h => hxt (h ▸ hz)) hy hyz
          simp only [hG, Pi.mul_apply, Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
          rw [if_pos (mem_union_left _ hy), if_pos hy, if_neg hy', mul_one]
        · simp [hG, hy]
      obtain ⟨k, hk⟩ := hone x hx
      obtain ⟨l, hl⟩ := ih ht'
      exact ⟨k + l, by rw [hsplit, hmul _ (hGm {x} (by simpa using hx)) _ (hGm t ht'), hk, hl,
        add_zsmul]⟩
  have hGS : G hSf.toFinset = fun y => H 1 (g₁ y) := funext fun y => by
    simp only [hG, Finite.mem_toFinset]
    split_ifs with hy
    · rfl
    · exact (hH1 _ (hg₁m.2 y) (by linarith [hrC y hy])).symm
  have h := hhom _ hj hjm
  rw [show (fun x => H (id (0 : ℝ)) (g₁ x)) = g₁ from funext fun x => hH0 _ (hg₁m.2 x),
    show (fun x => H (id (1 : ℝ)) (g₁ x)) = G hSf.toFinset from hGS.symm] at h
  exact h ▸ hall _ (by simp)

end FarTopology.InstantonClosed
