/-
The currents of index one give the complex of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.NearbyComplexes
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.SeibergWitten.VortexSurface.EnergyLevels
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeComplex
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.CurveCount

/-!
# The complex of the currents

For thin changes of a contact form and large perturbations, the complex of the opposite monopole
Floer data is that of the currents of index one, below any level, over any ring over which the
numbers of the flow lines are those of the currents.

## Main result

* `SeibergWitten.VortexSurface.exists_isCounterpart`
-/

open EmbeddedContact EmbeddedContact.Flat Filter FarFloer.Taubes Manifold MeasureTheory
open MonopoleFloer MonopoleFloer.LevelComplex FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {P : DataPath Y}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)}
  {s₀ t : Manifold.VectorFieldClass (𝓡 3) Y} {R : Type*} [CommRing R]

/-- **The currents give the complex** of thin changes of the contact form, below any level. -/
theorem exists_isCounterpart {d : FarFloer.Taubes.OrientationData α J} (hR : HasLineCounts o d Γ R)
    (hR' : SliceDatum.HasOppositeCounts R) (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hJ : IsRegularStructure α J)
    (hs₀ : Manifold3.IsContactSpinClass o α s₀)
    (ht : SmoothEulerStructure.IsTranslate Γ s₀ t) (hP : IsReebPath P o α v)
    (hPJ : leftMul (P.isLocalFrameOn 0) v = complexStructure α J)
    (hPt : (P.datum 0).IsOver o t (.refl (𝓡 3) Y ∞)) {N : ℕ} (hN : (P.datum 0).HasDegreePeriod N)
    {s : ZMod N → ℤˣ} (hs : ∀ k, s (k - 1) = -s k) {L : ℝ}
    (hL : ∀ m : Generator α Γ, action α m.1 ≠ L)
    (hL' : Generator α Γ → ∃ m : Generator α Γ, action α m.1 ≤ L) :
    ∃ (n : ℕ) (T ρ : Fin n → ℝ) (Ψ : Fin n → ℝ × ℂ → Y) (H : Fin n → ℝ × ℂ → ℝ) (k g : Y → ℍ[ℝ])
      (C : ℝ), (∀ i, 0 < T i) ∧ (∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i)) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) ∧
      IsUnitHomotopic k ∧ IsUnitHomotopic g ∧
      (∀ i t, turnedFrame k (P.frame 0) 0 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
        turnedFrame k (P.frame 0) 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
        turnedFrame k (P.frame 0) 2 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, Complex.I)) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (P' : DataPath Y)
        (α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) (v' : Y → Fin 3 → ℝ) (c' : ℝ),
        IsReebPath P' o α' v' ∧ IsZeroEnergy P' α' v' c' ∧ IsThinChange Ψ k g C δ P P' α α' v v' ∧
        ∃ d' : Generator α Γ → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0,
          ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ reebComplexes P' N c' r δ, ∃ w ε,
            IsCounterpart (fun m => action α m.1) (fun p m => (integralCount d Γ p m : R)) d' S L η
              ((K.twist (LevelComplex.periodic_two hs)).map (Int.castRingHom R)).withoutAction w
                ε := by
  obtain ⟨n, T, ρ, Ψ, H, k, g, C, hT, hΨ, hd, hk, hg, hc, h⟩ :=
    exists_isCurveCount hR hα hn hJ hs₀ ht hP hPJ hPt hL'
  refine ⟨n, T, ρ, Ψ, H, k, g, C, hT, hΨ, hd, hk, hg, hc, h.mono fun δ hδ => ?_⟩
  obtain ⟨P', α', v', c', hP', hc', hthin, k₀, h0⟩ := hδ
  refine ⟨P', α', v', c', hP', hc', hthin, fun m => ((-k₀ m : ℤ) : ZMod N), fun S hS η hη => ?_⟩
  let A (m : Generator α Γ) : ℝ := action α m.1
  have hfin : {m | A m ≤ L}.Finite := ((EmbeddedContact.finite_setOf_action_le hα hn L).preimage
    Subtype.val_injective.injOn).subset fun m hm => ⟨m.2.1.1, hm⟩
  -- there are no generators next to the level
  obtain ⟨g₀, hg₀, hgap⟩ : ∃ g₀ > 0, ∀ m, A m ≤ L → A m ≤ L - g₀ := by
    have h1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ m ∈ {m | A m ≤ L}, A m ≤ L - x :=
      (eventually_all_finite hfin).2 fun m hm => by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (lt_of_le_of_ne hm (hL m)))] with x hx
        linarith [hx.2]
    obtain ⟨x, hx, hx0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨x, hx0, fun m hm => hx m hm⟩
  obtain ⟨η₁, hη₁, h1⟩ : ∃ η₁ > 0, η₁ ≤ η / 2 ∧ η₁ ≤ g₀ / 4 ∧ η₁ ≤ 1 :=
    ⟨min (η / 2) (min (g₀ / 4) 1), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hkg := hk.mul hg
  have hper : (P'.datum 0).HasDegreePeriod N :=
    hasPeriod_of_conjugate hkg.contMDiff hkg.norm_eq hthin.imQ_direction hN
  have h6 := hP'.exists_abs_sub_reebEnergy_le c' ((hS.insert 0).insert 1) (L + 2) hη₁
  have h7 : ∀ᶠ r : ℝ in atTop, ∀ m ∈ {m | A m ≤ L}, -(k₀ m : ℝ) ≤ r :=
    (eventually_all_finite hfin).2 fun m _ => eventually_ge_atTop _
  filter_upwards [h0 η₁ hη₁, h6, hP'.exists_mem_reebComplexes hR' hper c', h7,
    eventually_gt_atTop 0] with r h2 ⟨δ₂, hδ₂, h3⟩ h4 h5 hr δ₁ hδ₁
  obtain ⟨ρ₁, hρ₁, h4⟩ := h4 δ₁ hδ₁
  obtain ⟨q, hq, hqn, hreg, d', w, ε', hw⟩ := h2 (min ρ₁ δ₂) (lt_min hρ₁ hδ₂)
  obtain ⟨K, hK, i, ε, hi, him, hiA, hdiff, hlev⟩ := h4 q hq (hqn.mono (min_le_left _ _)) hreg d' hs
  have hL1 := h3 q hq (hqn.mono (min_le_right _ _))
  have hclass {a b : ((P'.datum r).perturb hq).BlownUpClass} {c : BlownUp Y}
      (ha : a.IsRepresentedBy _ _ _ c) (hb : b.IsRepresentedBy _ _ _ c) : a = b := by
    obtain ⟨_, rfl⟩ := ha
    obtain ⟨_, rfl⟩ := hb
    rfl
  have hpr : 0 < Real.pi * r := by positivity
  -- the generators of the complex
  have hgen (m) (hm : A m ≤ L) : ∃ a, i a = w m := by
    obtain ⟨x, hx, hwx, hxd, -⟩ := hw.exists_isMonopole hm
    obtain ⟨a, ha⟩ := hiA x _ hx hxd (neg_le.1 (h5 m hm))
    exact ⟨a, hclass ha hwx⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Generator α Γ → K.Generator, ∀ m, A m ≤ L →
      i (w' m) = w m := by
    classical
    refine ⟨fun m => if h : A m ≤ L then (hgen m h).choose else
      (hgen _ (hL' m).choose_spec).choose, fun m hm => ?_⟩
    simp only [dif_pos hm]
    exact (hgen m hm).choose_spec
  have hmap (x y : K.Generator) :
      ((K.twist (LevelComplex.periodic_two hs)).map (Int.castRingHom R)).withoutAction.differential
        (Finsupp.single x 1) y = ε x * ε y * integralRigid d' (i y) (i x) :=
    (DFunLike.congr_fun (mapEntries_single (Int.castRingHom R) _ x) y).trans (hdiff x y)
  refine ⟨K, hK, w', fun m => ε (w' m) * ε' m,
    ⟨fun m hm m' hm' h => hw.injOn hm hm' (by rw [← hw' m hm, ← hw' m' hm', h]),
    fun {m} hm => ?_, fun {m} hm l hl hdl => ?_,
    fun {l} hl x hx (h8 : K.level x l ≤ L - η) => ?_, fun {p m} hp hm => ?_, fun {p} hp x hx => ?_⟩⟩
  · obtain ⟨x, -, hx, hxd, -⟩ := hw.exists_isMonopole hm
    exact (hlev (w' m) x _ (by rwa [hw' m hm]) hxd).1
  · obtain ⟨x, hxm, hx, hxd, hE⟩ := hw.exists_isMonopole hm
    have h8 := (hlev (w' m) x _ (by rwa [hw' m hm]) hxd).2 l
    have h9 := hL1 x _ hxm hxd l (by simp [hl]) (.inr (by linarith [(abs_le.1 hE).2]))
    rw [← h8] at h9
    exact (abs_sub_le _ _ _).trans ((add_le_add h9 hE).trans (by linarith))
  · obtain ⟨y, hym, hy⟩ := him x
    obtain ⟨m, hm⟩ := SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps
      (D := (P'.datum r).perturb hq) hym.smooth)
    have h9 := (hlev x y _ hy hm).2 l
    have h10 := hL1 y _ hym hm l (by simp [hl]) (.inl (by
      rw [← h9]
      linarith))
    rw [← h9] at h10
    obtain ⟨p, hp, hp'⟩ := hw.exists_isRepresentedBy hym (by linarith [(abs_le.1 h10).1])
    exact ⟨p, hp, hi ((hw' p hp).trans (hclass hp' hy))⟩
  · refine (hmap _ _).trans ?_
    rw [hw' p hp, hw' m hm, hw.integralRigid_eq hp hm]
    simp only [Units.val_mul]
    ring
  · by_contra h8
    have h9 : integralRigid d' (i x) (w p) ≠ 0 := fun h => h8 <| (hmap _ _).trans <| by
      rw [hw' p hp, h, Int.cast_zero, mul_zero]
    obtain ⟨y, hym, hy⟩ := him x
    obtain ⟨l, hl⟩ := SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps
      (D := (P'.datum r).perturb hq) hym.smooth)
    obtain ⟨z, hzm, hz, hzd, hE⟩ := hw.exists_isMonopole hp
    have h10 := SliceDatum.value_lt_of_integralRigid_ne_zero (D := (P'.datum r).perturb hq) hreg h9
      hym hzm hy hz hl hzd
    have h11 := hL1 z _ hzm hzd 1 (by simp) (.inr (by linarith [(abs_le.1 hE).2]))
    have h12 := mul_lt_mul_of_pos_left (neg_lt_neg h10) (inv_pos.2 hpr)
    have h13 := hgap p hp
    have h14 := hL1 y l hym hl 0 (by simp) (.inl (by
      rw [add_zero]
      linarith [(abs_le.1 h11).2, (abs_le.1 hE).2]))
    rw [add_zero] at h14
    obtain ⟨m, hm, hm'⟩ := hw.exists_isRepresentedBy hym
      (by linarith [(abs_le.1 h11).2, (abs_le.1 hE).2, (abs_le.1 h14).1])
    exact hx m hm (hi ((hw' m hm).trans (hclass hm' hy)))

end SeibergWitten.VortexSurface
