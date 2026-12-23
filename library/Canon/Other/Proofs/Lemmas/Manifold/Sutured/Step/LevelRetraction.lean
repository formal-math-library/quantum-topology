import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.ProductBox
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Equiv

/-!
# A regular level retracted over a band

Let a closed set be, on a compact band `a ≤ f ≤ b` of it, the zero set of a function `G` such that
`(f, G)` has no critical point there. A flow that raises `f` at unit speed and keeps `G` retracts
the part `a ≤ f` onto the part `b ≤ f`. So the inclusion is a homotopy equivalence, every point of
the band is joined in the set to the level `a`, and a sphere component misses the band. The set
may end on the zeros of a side function if the levels cross these transversally.

## Main results

* `Canon.exists_halfLevelRetraction`, `Canon.exists_levelRetraction`
* `Canon.isEmpty_homeomorph_sphere_of_levelRetraction`
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable {f G : M → ℝ} {Z : Set M} {a b : ℝ}

/-- A set that is on a band of `f` the part `0 ≤ h` of a level of `G` is moved, keeping to it, from
`a ≤ f` into the part `b ≤ f`, which stays put, without passing `b`; a point of the band is joined
in the set to the level `a`. -/
theorem exists_halfLevelRetraction (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h)
    (hZ : IsClosed Z)
    {W : Set M} (hW : IsOpen W) (hCW : Z ∩ f ⁻¹' Icc a b ⊆ W)
    (hZG : ∀ y ∈ W, a ≤ f y → f y ≤ b → (y ∈ Z ↔ 0 ≤ h y ∧ G y = 0))
    (hC : IsCompact (Z ∩ f ⁻¹' Icc a b))
    (hreg : ∀ x ∈ Z ∩ f ⁻¹' Icc a b,
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, G y)) x))
    (hregh : ∀ x ∈ Z ∩ f ⁻¹' Icc a b, h x = 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((f y, G y), h y)) x)) :
    ∃ Γ : ℝ × M → M, Continuous Γ ∧ (∀ x, Γ (0, x) = x) ∧
      (∀ x, b ≤ f x → ∀ t, Γ (t, x) = x) ∧
      (∀ x ∈ Z, a ≤ f x → ∀ t ∈ Icc (0 : ℝ) 1,
        Γ (t, x) ∈ Z ∧ f x ≤ f (Γ (t, x)) ∧ f (Γ (t, x)) ≤ max b (f x)) ∧
      (∀ x ∈ Z, a ≤ f x → b ≤ f (Γ (1, x))) ∧
      ∀ x ∈ Z, f x ∈ Icc a b → ∃ y ∈ connectedComponentIn Z x, f y = a := by
  obtain ⟨X, K, V, hXs, hK, hzero, hV, hCV, -, hXG, hXh⟩ :=
    exists_field_mfderiv_eq_tangent isOpen_univ (hf.prodMk_space hG).contMDiffOn hh.contMDiffOn hC
      (subset_univ _) hreg hregh ((1 : ℝ), (0 : ℝ))
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hXs hK hzero
  have hΦ := contMDiff_flow_of_eq_zero hXs hΦ0 hint hK hzero
  have hΦc : ∀ x, Continuous fun s => Φ s x := fun x =>
    hΦ.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have hpair : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (f y, G y) := hf.prodMk_space hG
  have hd : ∀ x t, Φ t x ∈ V →
      HasDerivAt (fun s => (f (Φ s x), G (Φ s x)) - (s, (0 : ℝ))) 0 t := fun x t ht => by
    have h1 := ((hpair.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hint x t)).hasFDerivAt
    have h2 : HasDerivAt (fun s => (f (Φ s x), G (Φ s x))) ((1 : ℝ), (0 : ℝ)) t := by
      let L : ℝ →L[ℝ] ℝ × ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, G y)) (Φ t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t x)))
      have h3 : L 1 = ((1 : ℝ), (0 : ℝ)) :=
        (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, G y)) (Φ t x))
          (one_smul ℝ (X (Φ t x)))).trans (hXG _ ht)
      have h4 : HasFDerivAt (fun s => (f (Φ s x), G (Φ s x))) L t := h1
      simpa [h3] using h4.hasDerivAt
    simpa using h2.fun_sub ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
  -- the flow keeps to the set while the value stays in the band
  have hlev : ∀ x ∈ Z, f x ∈ Icc a b → ∀ t, f x + t ∈ Icc a b →
      Φ t x ∈ Z ∧ f (Φ t x) = f x + t := by
    intro x hxZ hx t ht
    set I := uIcc 0 t
    set T := {s : ℝ | Φ s x ∈ Z ∧ f (Φ s x) = f x + s}
    have hT : IsClosed T := (hZ.preimage (hΦc x)).inter
      (isClosed_eq (hf.continuous.comp (hΦc x)) (continuous_const.add continuous_id))
    have hband : ∀ s ∈ I, f x + s ∈ Icc a b := fun s hs => by
      rcases mem_uIcc.1 hs with h | h <;> constructor <;>
        linarith [hx.1, hx.2, ht.1, ht.2, h.1, h.2]
    have key : ∀ s ∈ I, s ∈ T → ∀ᶠ r in 𝓝[I] s, r ∈ T := fun s hs hsT => by
      have hm : Φ s x ∈ Z ∩ f ⁻¹' Icc a b :=
        ⟨hsT.1, show f (Φ s x) ∈ Icc a b from hsT.2.symm ▸ hband s hs⟩
      obtain ⟨ε, hε, hεV⟩ := Metric.eventually_nhds_iff.1
        ((hΦc x).continuousAt.preimage_mem_nhds ((hV.inter hW).mem_nhds ⟨hCV hm, hCW hm⟩))
      have hside : ∀ᶠ r in 𝓝 s, 0 ≤ h (Φ r x) := by
        rcases ((hZG _ (hεV (Metric.mem_ball_self hε)).2 hm.2.1 hm.2.2).1 hm.1).1.eq_or_lt
          with h0 | h0
        · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
            ((hΦc x).continuousAt.eventually (hXh _ (hCV hm) h0.symm))
          filter_upwards [Metric.ball_mem_nhds s hδ] with r hr
          have hc := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
            (f := fun q => h (Φ q x)) (f' := fun _ => (0 : ℝ)) (fun q hq => by
              have h1 := hasDerivAt_comp_integralCurve (hint x) (g := h) (s := q)
                (hh.mdifferentiableAt (by simp))
              exact (h1.congr_deriv (hball hq)).hasDerivWithinAt)
            (fun _ _ => by simp) (Metric.mem_ball_self hδ) hr
          simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hc
          exact (hc.trans h0.symm).ge
        · exact ((hh.continuous.comp (hΦc x)).tendsto s).eventually_const_le h0
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hε),
        mem_nhdsWithin_of_mem_nhds hside, self_mem_nhdsWithin] with r hr hr' hrI
      have hc := (convex_ball s ε).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun y hy => (hd x y (hεV hy).1).hasDerivWithinAt) (fun _ _ => by simp)
        (Metric.mem_ball_self hε) hr
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, Prod.ext_iff, Prod.fst_sub,
        Prod.snd_sub, sub_zero] at hc
      have hfr : f (Φ r x) = f x + r := by linarith [hc.1, hsT.2]
      have hGs := (hZG _ (hεV (Metric.mem_ball_self hε)).2 hm.2.1 hm.2.2).1 hm.1
      refine ⟨(hZG _ (hεV hr).2 ?_ ?_).2 ⟨hr', hc.2.trans hGs.2⟩, hfr⟩
      · exact hfr ▸ (hband r hrI).1
      · exact hfr ▸ (hband r hrI).2
    have hIT : I ⊆ T := by
      have hpre : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_uIcc
      have hTI : IsClopen (Subtype.val ⁻¹' T : Set I) := by
        refine ⟨hT.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
        have := key s s.2 hs
        rw [← map_nhds_subtype_val, eventually_map] at this
        exact this
      have h0 : (⟨0, left_mem_uIcc⟩ : I) ∈ (Subtype.val ⁻¹' T : Set I) :=
        ⟨(hΦ0 x).symm ▸ hxZ, by show f (Φ 0 x) = f x + 0; rw [hΦ0, add_zero]⟩
      intro s hs
      exact show (⟨s, hs⟩ : I) ∈ (Subtype.val ⁻¹' T : Set I) from
        hTI.eq_univ ⟨_, h0⟩ ▸ mem_univ _
    exact hIT right_mem_uIcc
  refine ⟨fun p => Φ (p.1 * max 0 (b - f p.2)) p.2,
    hΦ.continuous.comp ((continuous_fst.mul (continuous_const.max
      (continuous_const.sub (hf.continuous.comp continuous_snd)))).prodMk continuous_snd),
    fun x => by simp [hΦ0], fun x hx t => ?_, fun x hxZ hx t ht => ?_, fun x hxZ hx => ?_,
    fun x hxZ hx => ?_⟩
  · simp [max_eq_left (sub_nonpos.2 hx), hΦ0]
  · rcases le_total b (f x) with hb | hb
    · simpa [max_eq_left (sub_nonpos.2 hb), hΦ0] using hxZ
    · simp only [max_eq_right (sub_nonneg.2 hb)]
      obtain ⟨h1, h2⟩ := hlev x hxZ ⟨hx, hb⟩ (t * (b - f x))
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      exact ⟨h1, by rw [h2]; nlinarith [ht.1], by rw [h2, max_eq_left hb]; nlinarith [ht.2]⟩
  · rcases le_total b (f x) with hb | hb
    · simpa [max_eq_left (sub_nonpos.2 hb), hΦ0] using hb
    · simp only [max_eq_right (sub_nonneg.2 hb), one_mul]
      rw [(hlev x hxZ ⟨hx, hb⟩ (b - f x) ⟨by linarith, by linarith⟩).2]
      linarith
  · refine ⟨Φ (a - f x) x, ?_, ?_⟩
    · refine ((isPreconnected_Icc (a := a - f x) (b := 0)).image _
        (hΦc x).continuousOn).subset_connectedComponentIn
        ⟨0, ⟨by linarith [hx.1], le_rfl⟩, hΦ0 x⟩ ?_ ⟨_, ⟨le_rfl, by linarith [hx.1]⟩, rfl⟩
      rintro _ ⟨s, hs, rfl⟩
      exact (hlev x hxZ hx s ⟨by linarith [hs.1], by linarith [hs.2, hx.2]⟩).1
    · rw [(hlev x hxZ hx (a - f x) ⟨by linarith, by linarith [hx.1, hx.2]⟩).2]
      ring

/-- The part `a ≤ f` of the set is moved, keeping to it, into the part `b ≤ f`, which stays put;
a point of the band is joined in the set to the level `a`. -/
theorem exists_levelRetraction (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G) (hZ : IsClosed Z)
    {W : Set M} (hW : IsOpen W) (hCW : Z ∩ f ⁻¹' Icc a b ⊆ W)
    (hZG : ∀ y ∈ W, a ≤ f y → f y ≤ b → (y ∈ Z ↔ G y = 0))
    (hC : IsCompact (Z ∩ f ⁻¹' Icc a b))
    (hreg : ∀ x ∈ Z ∩ f ⁻¹' Icc a b,
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, G y)) x)) :
    ∃ Γ : ℝ × M → M, Continuous Γ ∧ (∀ x, Γ (0, x) = x) ∧
      (∀ x, b ≤ f x → ∀ t, Γ (t, x) = x) ∧
      (∀ x ∈ Z, a ≤ f x → ∀ t ∈ Icc (0 : ℝ) 1, Γ (t, x) ∈ Z ∧ f x ≤ f (Γ (t, x))) ∧
      (∀ x ∈ Z, a ≤ f x → b ≤ f (Γ (1, x))) ∧
      ∀ x ∈ Z, f x ∈ Icc a b → ∃ y ∈ connectedComponentIn Z x, f y = a := by
  obtain ⟨Γ, hΓ, h0, hfix, hin, h1, hjoin⟩ := exists_halfLevelRetraction (h := fun _ => 1) hf hG
    contMDiff_const hZ hW hCW (fun y hy ha hb => by simpa using hZG y hy ha hb) hC hreg
    fun x _ h => absurd h one_ne_zero
  exact ⟨Γ, hΓ, h0, hfix, fun x hx ha t ht => ⟨(hin x hx ha t ht).1, (hin x hx ha t ht).2.1⟩, h1,
    hjoin⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] [ChartedSpace E M] in
/-- A set moved into a part of it that stays put is homotopy equivalent to that part. -/
def homotopyEquivOfRetraction {A B : Set M} (hAB : B ⊆ A) (Γ : ℝ × M → M) (hc : Continuous Γ)
    (h0 : ∀ x ∈ A, Γ (0, x) = x) (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1, Γ (t, x) ∈ A)
    (h1 : ∀ x ∈ A, Γ (1, x) ∈ B) (hB : ∀ x ∈ B, Γ (1, x) = x) :
    ContinuousMap.HomotopyEquiv B A where
  toFun := ⟨inclusion hAB, continuous_inclusion hAB⟩
  invFun := ⟨fun x => ⟨Γ (1, x), h1 x x.2⟩,
    (hc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  left_inv := by
    refine Eq.subst (motive := fun F => ContinuousMap.Homotopic F (ContinuousMap.id B)) ?_
      (ContinuousMap.Homotopic.refl _)
    ext x
    exact (hB x x.2).symm
  right_inv := ⟨(ContinuousMap.Homotopy.symm
    { toFun := fun q => ⟨Γ (q.1, q.2), hA q.2 q.2.2 q.1 q.1.2⟩
      continuous_toFun := (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x x.2)
      map_one_left := fun x => rfl })⟩

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] [ChartedSpace E M] in
/-- A component moved within itself onto a proper part is no sphere. -/
theorem isEmpty_homeomorph_sphere_of_levelRetraction {K : Set M} {Γ : ℝ × M → M}
    (hc : Continuous Γ) (h0 : ∀ x, Γ (0, x) = x) (hK : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, Γ (t, x) ∈ K)
    {z : M} (hz : z ∈ K) (hmiss : ∀ x ∈ K, Γ (1, x) ≠ z) :
    IsEmpty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => not_nullhomotopic_id_sphere (E := EuclideanSpace ℝ (Fin 3)) ?_⟩
  set S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  set p : S := e ⟨z, hz⟩
  let r : C(S, S) :=
    ⟨fun s => e ⟨Γ (1, (e.symm s : M)), hK _ (e.symm s).2 1 (right_mem_Icc.2 zero_le_one)⟩,
    e.continuous.comp ((hc.comp (continuous_const.prodMk
      (continuous_subtype_val.comp e.symm.continuous))).subtype_mk _)⟩
  have hr : (ContinuousMap.id S).Homotopic r := ⟨{
    toFun := fun q => e ⟨Γ (q.1, (e.symm q.2 : M)), hK _ (e.symm q.2).2 q.1 q.1.2⟩
    continuous_toFun := e.continuous.comp ((hc.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk (continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_snd)))).subtype_mk _)
    map_zero_left := fun s => by
      show e ⟨Γ (((0 : unitInterval) : ℝ), (e.symm s : M)), _⟩ = s
      rw [show (⟨Γ (((0 : unitInterval) : ℝ), (e.symm s : M)), _⟩ : K) = e.symm s from
        Subtype.ext (h0 _), e.apply_symm_apply]
    map_one_left := fun s => rfl }⟩
  have hrp : ∀ s, r s ≠ p := fun s h =>
    hmiss _ (e.symm s).2 (congrArg Subtype.val (e.injective h))
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hp : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hnull : (⟨fun s => r s, r.continuous⟩ : C(S, S)).Nullhomotopic := by
    have : ContractibleSpace ({p}ᶜ : Set S) := by
      let σ := stereographic (v := (p : EuclideanSpace ℝ (Fin 3))) hp
      have hsrc : σ.source = ({p}ᶜ : Set S) := stereographic_source hp
      have htgt : σ.target = univ := stereographic_target hp
      have : ContractibleSpace σ.target := by
        have := Convex.contractibleSpace (convex_univ :
          Convex ℝ (univ : Set (ℝ ∙ (p : EuclideanSpace ℝ (Fin 3)))ᗮ)) ⟨0, trivial⟩
        rw [htgt]
        exact this
      exact ((Homeomorph.setCongr hsrc.symm).trans σ.toHomeomorphSourceTarget).contractibleSpace
    have h1 : (⟨fun s => ⟨r s, hrp s⟩, r.continuous.subtype_mk _⟩ :
        C(S, ({p}ᶜ : Set S))).Nullhomotopic := by
      obtain ⟨c, hc'⟩ := id_nullhomotopic ({p}ᶜ : Set S)
      exact ⟨c, by simpa using hc'.comp (ContinuousMap.Homotopic.refl (⟨fun s => ⟨r s, hrp s⟩,
        r.continuous.subtype_mk _⟩ : C(S, ({p}ᶜ : Set S))))⟩
    obtain ⟨c, hc'⟩ := h1
    exact ⟨c, (ContinuousMap.Homotopic.refl (⟨Subtype.val, continuous_subtype_val⟩ :
      C(({p}ᶜ : Set S), S))).comp hc'⟩
  obtain ⟨c, hc'⟩ := hnull
  exact ⟨c, hr.trans hc'⟩

end Canon

end
