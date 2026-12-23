/-
Cabling annuli moved about, and powers of primitive loops.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Setting
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Basic
import Canon.Lemmas.Surface.SimpleLoopPowers

/-!
# Moves of the setting of the sweep

A homeomorphism carries a cabling annulus of a knot to one of its image, and one that fixes the
knot and is homotopic to the identity on the annulus, off the knot with the rims near it, keeps
it one. A loop freely homotopic to a power of
a primitive loop is one, and so is a loop with a power of a primitive element as class.

## Main results

* `Manifold3.SeifertIsotopy.IsCablingAnnulus.map`
* `Manifold3.SeifertIsotopy.IsCablingAnnulus.of_homotopy`
* `Manifold3.SeifertIsotopy.isPrimitivePowerIn_of_representsLoop`
* `Manifold3.SeifertIsotopy.IsPrimitivePowerIn.exists_homotopic_pow`

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function Topology FundamentalGroup unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A power of a representative runs the loop several times. -/
theorem representsLoop_comp_pow {X : Type*} [TopologicalSpace X] {x : X}
    {g : FundamentalGroup X x} {γ : C(Circle, X)} (h : RepresentsLoop g γ) (n : ℕ) :
    RepresentsLoop (g ^ n) (γ.comp ⟨fun z => z ^ n, by fun_prop⟩) := by
  obtain ⟨q, hq⟩ := h
  rw [← representsLoop_mulEquivOfPath_iff q, map_pow, hq]
  have he : ∀ t : ℝ, Circle.exp (2 * Real.pi * t) ^ n = Circle.exp (2 * Real.pi * (n * t)) :=
    fun t => by
      rw [← Circle.exp_natCast_mul]
      congr 1
      ring
  let w : Path (γ 1) (γ 1) := (Surface.turns n).map γ.continuous
  rw [show fromPath (Path.Homotopic.Quotient.mk (circleLoop γ)) ^ n = circleClass γ ^ n from rfl,
    Surface.circleClass_pow_eq γ w n fun t => rfl]
  exact representsLoop_fromPath w _ fun t => congrArg γ (he t)

/-- A representative of a loop is nontrivial central exactly when its class is. -/
theorem ne_one_and_central_iff {X : Type*} [TopologicalSpace X] {x : X}
    {g : FundamentalGroup X x} {γ : C(Circle, X)} (h : RepresentsLoop g γ) :
    circleClass γ ≠ 1 ∧ circleClass γ ∈ Subgroup.center _ ↔ g ≠ 1 ∧ g ∈ Subgroup.center _ := by
  obtain ⟨q, hq⟩ := h
  rw [show circleClass γ = fundamentalGroupMulEquivOfPath q g from hq.symm]
  refine and_congr (not_congr (fundamentalGroupMulEquivOfPath q).map_eq_one_iff) ?_
  simp only [Subgroup.mem_center_iff]
  refine ⟨fun hc y => (fundamentalGroupMulEquivOfPath q).injective
    (by rw [map_mul, map_mul]; exact hc _), fun hc y => ?_⟩
  obtain ⟨y, rfl⟩ := (fundamentalGroupMulEquivOfPath q).surjective y
  rw [← map_mul, ← map_mul, hc]

variable {M : Type} [TopologicalSpace M]

/-- **A homeomorphism carries a cabling annulus.** -/
theorem IsCablingAnnulus.map {K U : Set M} {a : ℂ × ℝ → M} (hA : IsCablingAnnulus K U a)
    (g : M ≃ₜ M) : IsCablingAnnulus (g '' K) (g '' U) (g ∘ a) := by
  let ψ : ↥(g '' K)ᶜ ≃ₜ ↥Kᶜ :=
    g.symm.subtype fun x => not_congr ⟨fun ⟨y, hy, e⟩ => by rwa [← e, g.symm_apply_apply],
      fun h => ⟨g.symm x, h, g.apply_symm_apply x⟩⟩
  have hψ : ∀ x, (ψ x : M) = g.symm x := fun x => rfl
  refine ⟨g.isOpenEmbedding.comp hA.isOpenEmbedding, fun p hp => ?_,
    fun z hz => mem_image_of_mem g (hA.mem_rims z hz), fun ρ hρ => ?_,
    fun x y p q hp hq hpq => ?_⟩
  · rintro ⟨y, hy, e⟩
    exact hA.notMem p hp (g.injective e ▸ hy)
  · obtain ⟨h1, h2⟩ := hA.central ((⟨ψ, ψ.continuous⟩ : C(_, _)).comp ρ) fun ζ => by
      show g.symm (ρ ζ : M) = _
      rw [hρ]
      exact g.symm_apply_apply _
    have hrep := (representsLoop_circleClass ρ).map (⟨ψ, ψ.continuous⟩ : C(_, _))
    have hb := map_homeomorph_bijective ψ (ρ 1)
    obtain ⟨h1, h2⟩ := (ne_one_and_central_iff hrep).1 ⟨h1, h2⟩
    refine ⟨fun e => h1 ((congrArg _ e).trans (map_one (FundamentalGroup.map _ _))), Subgroup.mem_center_iff.2 fun y => hb.1 ?_⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.1 h2 _
  · refine hA.arc (ψ x) (ψ y) (p.map ψ.continuous) (q.map ψ.continuous) (fun s => ?_)
      (fun s => ?_) (hpq.map ⟨ψ, ψ.continuous⟩)
    · show g.symm (p s : M) = _
      rw [hp]
      exact g.symm_apply_apply _
    · obtain ⟨u, hu, e⟩ := hq s
      show g.symm (q s : M) ∈ U
      rwa [← e, g.symm_apply_apply]

/-- **A move of a cabling annulus off the knot with rims near it gives one.** The new annulus is
the image by a homeomorphism that fixes the knot and homotopic to the old one off the knot, the
rims staying near it. -/
theorem IsCablingAnnulus.of_homotopy {K U : Set M} {a : ℂ × ℝ → M} (hA : IsCablingAnnulus K U a)
    (k : M ≃ₜ M) (hk : ∀ x ∈ K, k x = x) {G : ℝ × ℂ → M}
    (hG : ContinuousOn G (univ ×ˢ (closedBall (0 : ℂ) 2 \ ball 0 1)))
    (h0 : ∀ z, G (0, z) = a (z, 0)) (h1 : ∀ z, G (1, z) = k (a (z, 0)))
    (hK : ∀ s, ∀ z ∈ closedBall (0 : ℂ) 2 \ ball 0 1, G (s, z) ∉ K)
    (hrims : ∀ s, ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, G (s, z) ∈ U) :
    IsCablingAnnulus K U (k ∘ a) := by
  have hcirc : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 2 \ ball 0 1 := fun ζ => by
    simp [Circle.norm_coe]
  have hseg : ∀ s : I, ((1 + (s : ℝ) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 2 \ ball 0 1 := fun s => by
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 + s by linarith [s.2.1])]
    exact ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  refine ⟨k.isOpenEmbedding.comp hA.isOpenEmbedding,
    fun p hp h' => hA.notMem p hp (k.injective (hk _ h') ▸ h'),
    fun z hz => by simpa only [h1, comp_apply] using hrims 1 z hz, fun ρ hρ => ?_, fun x y p q hp hq hpq => ?_⟩
  · have hc : Continuous fun ζ : Circle => a ((ζ : ℂ), 0) :=
      hA.isOpenEmbedding.continuous.comp (Continuous.subtype_mk (f := fun ζ : Circle =>
        ((ζ : ℂ), (0 : ℝ))) (by fun_prop) fun ζ => Circle.coe_ne_zero ζ)
    let ρ₀ : C(Circle, ↥Kᶜ) := ⟨fun ζ => ⟨a ((ζ : ℂ), 0), hA.notMem _ (Circle.coe_ne_zero ζ)⟩,
      hc.subtype_mk _⟩
    have hhom : ρ₀.Homotopic ρ := by
      refine ⟨⟨⟨fun x => ⟨G ((x.1 : ℝ), (x.2 : ℂ)), hK _ _ (hcirc x.2)⟩,
        (hG.comp_continuous (by fun_prop) fun x => ⟨mem_univ _, hcirc x.2⟩).subtype_mk _⟩,
        fun ζ => Subtype.ext (h0 _), fun ζ => Subtype.ext ?_⟩⟩
      exact (h1 _).trans (hρ ζ).symm
    exact (ne_one_and_central_iff ((representsLoop_circleClass ρ₀).of_homotopic hhom)).2
      (hA.central ρ₀ fun ζ => rfl)
  · have hne : ∀ s : I, ((1 + (s : ℝ) : ℝ) : ℂ) ≠ 0 := fun s =>
      Complex.ofReal_ne_zero.2 (by linarith [s.2.1])
    have hc : Continuous fun s : I => a (((1 + (s : ℝ) : ℝ) : ℂ), 0) :=
      hA.isOpenEmbedding.continuous.comp (Continuous.subtype_mk (f := fun s : I =>
        (((1 + (s : ℝ) : ℝ) : ℂ), (0 : ℝ))) (by fun_prop) hne)
    let f₀ : C(I, ↥Kᶜ) := ⟨fun s => ⟨a (((1 + (s : ℝ) : ℝ) : ℂ), 0), hA.notMem _ (hne s)⟩,
      hc.subtype_mk _⟩
    let f₁ : C(I, ↥Kᶜ) := p.toContinuousMap
    let F : f₀.Homotopy f₁ :=
      ⟨⟨fun x => ⟨G ((x.1 : ℝ), ((1 + (x.2 : ℝ) : ℝ) : ℂ)), hK _ _ (hseg x.2)⟩,
        (hG.comp_continuous (by fun_prop) fun x => ⟨mem_univ _, hseg x.2⟩).subtype_mk _⟩,
      fun s => Subtype.ext (h0 _), fun s => Subtype.ext ((h1 _).trans (hp s).symm)⟩
    let ι : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
    have key : ((ι.map f₀.continuous).trans
        ((F.evalAt 1).cast rfl p.target.symm)).Homotopic
        (((F.evalAt 0).cast rfl p.source.symm).trans p) := by
      have e₀ : (ι.map f₀.continuous).trans ((F.evalAt 1).cast rfl p.target.symm) =
          ((ι.map f₀.continuous).trans (F.evalAt 1)).cast rfl p.target.symm :=
        Path.ext (funext fun t => by simp [Path.trans_apply])
      have e₁ : ((F.evalAt 0).cast rfl p.source.symm).trans p =
          ((F.evalAt 0).trans (ι.map f₁.continuous)).cast rfl p.target.symm :=
        Path.ext (funext fun t => by simp [Path.trans_apply, ι, f₁]; rfl)
      rw [e₀, e₁]
      exact Path.Homotopic.map_trans_evalAt F ι
    set τ₀ := (F.evalAt 0).cast rfl p.source.symm
    set τ₁ := (F.evalAt 1).cast rfl p.target.symm
    refine hA.arc _ _ (ι.map f₀.continuous) ((τ₀.trans q).trans τ₁.symm) (fun s => rfl) (fun s => ?_)
      ?_
    · have hmem : range (fun s => (((τ₀.trans q).trans τ₁.symm) s : M)) ⊆ U := by
        rw [range_comp' Subtype.val, Path.trans_range, Path.trans_range, Path.symm_range,
          image_union, image_union]
        refine union_subset (union_subset ?_ ?_) ?_
        · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
          exact hrims s _ (Or.inl (by simp))
        · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
          exact hq s
        · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
          exact hrims s _ (Or.inr (by norm_num))
      exact hmem (mem_range_self s)
    · rw [← Path.Homotopic.Quotient.eq] at key hpq ⊢
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at key ⊢
      rw [← hpq, ← key, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- **A loop with a power of a primitive element as class.** -/
theorem isPrimitivePowerIn_of_representsLoop {T : Set M} {γ : Circle → M} {ρ : C(Circle, T)}
    (hρ : ∀ ζ, (ρ ζ : M) = γ ζ) {x₀ : T} (e : FundamentalGroup T x₀ ≃* FreeGroup (Fin 2))
    {g : FundamentalGroup T x₀} (hg : RepresentsLoop g ρ)
    {φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)} {i : Fin 2} {k : ℤ} {v : FreeGroup (Fin 2)}
    (hk : e g = v⁻¹ * φ (.of i) ^ k * v) : IsPrimitivePowerIn T γ k := by
  obtain ⟨q, hq⟩ := hg
  refine ⟨ρ, hρ, (fundamentalGroupMulEquivOfPath q).symm.trans (e.trans ((MulAut.conj v).trans
    (φ.symm.trans (FreeGroup.freeGroupCongr (Equiv.swap i 0))))), ?_⟩
  rw [show circleClass ρ = fundamentalGroupMulEquivOfPath q g from hq.symm]
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulAut.conj_apply, hk]
  rw [show v * (v⁻¹ * φ (.of i) ^ k * v) * v⁻¹ = φ (.of i) ^ k by group, map_zpow,
    MulEquiv.symm_apply_apply, map_zpow]
  simp

/-- Being a power of a primitive loop depends only on the free homotopy class. -/
theorem IsPrimitivePowerIn.of_homotopic {T : Set M} {γ γ' : Circle → M} {k : ℤ}
    (h : IsPrimitivePowerIn T γ k) {ρ ρ' : C(Circle, T)} (hρ : ∀ ζ, (ρ ζ : M) = γ ζ)
    (hρ' : ∀ ζ, (ρ' ζ : M) = γ' ζ) (hh : ρ.Homotopic ρ') : IsPrimitivePowerIn T γ' k := by
  obtain ⟨τ, hτ, e, he⟩ := h
  obtain rfl : τ = ρ := ContinuousMap.ext fun ζ => Subtype.ext ((hτ ζ).trans (hρ ζ).symm)
  exact isPrimitivePowerIn_of_representsLoop hρ' e
    ((representsLoop_circleClass τ).of_homotopic hh) (φ := MulEquiv.refl _) (i := 0) (v := 1)
    (by simp [he])

/-- A primitive power run several times. -/
theorem IsPrimitivePowerIn.pow {T : Set M} {γ : Circle → M} {k : ℤ}
    (h : IsPrimitivePowerIn T γ k) (n : ℕ) :
    IsPrimitivePowerIn T (fun ζ => γ (ζ ^ n)) (k * n) := by
  obtain ⟨ρ, hρ, e, he⟩ := h
  exact isPrimitivePowerIn_of_representsLoop (ρ := ρ.comp ⟨fun z => z ^ n, by fun_prop⟩)
    (fun ζ => hρ _) e (representsLoop_comp_pow (representsLoop_circleClass ρ) n)
    (φ := MulEquiv.refl _) (i := 0) (v := 1) (by simp [he, zpow_mul])

/-- **A power of a primitive loop runs round a loop that many times.** -/
theorem IsPrimitivePowerIn.exists_homotopic_pow {T : Set M} {γ : Circle → M} {k : ℤ}
    (h : IsPrimitivePowerIn T γ k) : ∃ ρ u : C(Circle, T), (∀ ζ, (ρ ζ : M) = γ ζ) ∧
      ρ.Homotopic (u.comp ⟨fun z => z ^ k.natAbs, by fun_prop⟩) := by
  obtain ⟨ρ, hρ, e, he⟩ := h
  have hs : circleClass ρ = e.symm (.of 0) ^ k := by
    rw [← map_zpow, ← he, MulEquiv.symm_apply_apply]
  obtain ⟨x, hx, hk⟩ : ∃ x : FundamentalGroup T (ρ 1),
      (x = e.symm (.of 0) ∨ x = (e.symm (.of 0))⁻¹) ∧ circleClass ρ = x ^ k.natAbs := by
    rcases k.natAbs_eq with hk | hk
    · exact ⟨_, Or.inl rfl, by rw [hs]; nth_rw 1 [hk]; exact zpow_natCast _ _⟩
    · exact ⟨_, Or.inr rfl, by rw [hs]; nth_rw 1 [hk]; rw [inv_pow, zpow_neg, zpow_natCast]⟩
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath x)
  obtain ⟨u, hu⟩ := exists_circleMap p
  exact ⟨ρ, u, hρ, RepresentsLoop.homotopic_of_representsLoop (representsLoop_circleClass ρ)
    (hk ▸ representsLoop_comp_pow (representsLoop_fromPath p u hu) _)⟩

end Manifold3.SeifertIsotopy

end
