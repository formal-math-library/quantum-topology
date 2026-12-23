import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.FamilySurgery
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes

/-!
# Windings off a framed link in the sphere

A map to the circle off the components of a framed link in the sphere winds on every loop as its
windings on the meridians say. Off one component, a map that winds once on the meridian winds on
the longitude of a positive tube by the framing.

## Main results

* `Canon.IsFramedLinkTubes.winds_eq_sum`
* `Canon.Link.HasTubeFramings.winds_longitude_eq`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff Real
open Path.Homotopic.Quotient (mk)

namespace Canon

namespace YGraphSurgery

/-- A path in the circle has one winding number. -/
theorem Winds.unique {f : ℝ → Circle} {m n : ℤ} (h : Winds f m) (h' : Winds f n) : m = n := by
  obtain ⟨L, hL, hd⟩ := h
  obtain ⟨L', hL', hd'⟩ := h'
  have he : ∀ t, Circle.exp (L t - L' t) = 1 := fun t => by rw [Circle.exp_sub, hL, hL', div_self']
  have hc := Circle.isCoveringMap_exp.const_of_comp (g := fun t => L t - L' t) (by fun_prop)
    (fun s t => (he s).trans (he t).symm) (2 * π) 0
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne'
    (show 2 * π * (m : ℝ) = 2 * π * n by linarith)

/-- The winding numbers of a product add. -/
theorem Winds.mul {f g : ℝ → Circle} {m n : ℤ} (hf : Winds f m) (hg : Winds g n) :
    Winds (fun t => f t * g t) (m + n) := by
  obtain ⟨L, hL, hd⟩ := hf
  obtain ⟨L', hL', hd'⟩ := hg
  refine ⟨L + L', fun t => by simp [Circle.exp_add, hL, hL'], ?_⟩
  simp only [ContinuousMap.add_apply, Int.cast_add]
  linear_combination hd + hd'

/-- The winding number of a power. -/
theorem Winds.zpow {f : ℝ → Circle} {m : ℤ} (hf : Winds f m) (a : ℤ) :
    Winds (fun t => f t ^ a) (a * m) := by
  obtain ⟨L, hL, hd⟩ := hf
  refine ⟨⟨fun t => a • L t, by fun_prop⟩, fun t => ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk]
    rw [Circle.exp_zsmul, hL]
  · simp only [ContinuousMap.coe_mk, zsmul_eq_mul, Int.cast_mul]
    linear_combination (a : ℝ) * hd

/-- The winding numbers of a finite product add. -/
theorem Winds.prod {α : Type*} (s : Finset α) {f : α → ℝ → Circle} {n : α → ℤ}
    (h : ∀ a ∈ s, Winds (f a) (n a)) :
    Winds (fun t => ∏ a ∈ s, f a t) (∑ a ∈ s, n a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using winds_const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A periodic path in the circle winds some number of times. -/
theorem exists_winds {f : ℝ → Circle} (hf : Continuous f) (hper : f (2 * π) = f 0) :
    ∃ k, Winds f k := by
  obtain ⟨k, L, hL, hd⟩ := exists_winding ⟨f, hf⟩ hper
  exact ⟨k, L, hL, hd⟩

/-- On a torus the winding of a curve of slope `k` is that of the first circle plus `k` times that
of the second. -/
theorem winds_torus {g : Circle × Circle → Circle} (hg : Continuous g) {a b : ℤ}
    (ha : Winds (fun t => g (Circle.exp t, 1)) a) (hb : Winds (fun t => g (1, Circle.exp t)) b)
    (k : ℤ) : Winds (fun t => g (Circle.exp t, Circle.exp t ^ k)) (a + k * b) := by
  obtain ⟨A, hA, hAd⟩ := ha
  obtain ⟨B, hB, hBd⟩ := hb
  let G : C(ℝ × ℝ, Circle) := ⟨fun p => g (Circle.exp p.1, Circle.exp p.2), hg.comp (by fun_prop)⟩
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G (0, 0)
    (A 0) (by simp [G, hA])
  have hl' : ∀ s t, Circle.exp (l (s, t)) = g (Circle.exp s, Circle.exp t) := fun s t =>
    congrFun hl (s, t)
  have const : ∀ {u : ℝ → ℝ}, Continuous u → (∀ t, Circle.exp (u t) = 1) → ∀ s t, u s = u t :=
    fun hu h s t => Circle.isCoveringMap_exp.const_of_comp hu
      (fun p q => (h p).trans (h q).symm) s t
  have hfirst : ∀ t, l (2 * π, t) - l (0, t) = 2 * π * a := fun t => by
    have h₁ := const (u := fun r => l (2 * π, r) - l (0, r)) (by fun_prop)
      (fun r => by rw [Circle.exp_sub, hl', hl', Circle.exp_two_pi, Circle.exp_zero, div_self']) t 0
    have h₂ := const (u := fun s => l (s, 0) - A s) (by fun_prop)
      (fun s => by rw [Circle.exp_sub, hl', hA, Circle.exp_zero, div_self']) (2 * π) 0
    linarith
  have hsecond : ∀ t, l (0, t + 2 * π) - l (0, t) = 2 * π * b := fun t => by
    have h₁ := const (u := fun r => l (0, r + 2 * π) - l (0, r)) (by fun_prop)
      (fun r => by rw [Circle.exp_sub, hl', hl', Circle.exp_add, Circle.exp_two_pi, mul_one,
        div_self']) t 0
    have h₂ := const (u := fun r => l (0, r) - B r) (by fun_prop)
      (fun r => by rw [Circle.exp_sub, hl', hB, Circle.exp_zero, div_self']) (2 * π) 0
    rw [zero_add] at h₁
    linarith
  refine ⟨⟨fun t => l (t, k * t), by fun_prop⟩, fun t => ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk]
    rw [hl', ← zsmul_eq_mul, Circle.exp_zsmul]
  · have hp : Periodic (fun t => l (0, t) - b * t) (2 * π) := fun t => by
      have := hsecond t
      show l (0, t + 2 * π) - b * (t + 2 * π) = l (0, t) - b * t
      linear_combination this
    have hk := (hp.int_mul k).eq
    simp only [ContinuousMap.coe_mk, mul_zero, Int.cast_add, Int.cast_mul]
    have := hfirst ((k : ℝ) * (2 * π))
    simp only [mul_zero, sub_zero] at hk
    linear_combination this + hk

end YGraphSurgery

open YGraphSurgery SolidTorusCore

variable {τ σ : Circle × ℂ → SphereThree}

/-- A map to the circle off a curve that misses a tube does not wind on its meridian. -/
theorem winds_meridian_of_disjoint (hτ : Continuous τ) {Θ : SphereThree → Circle}
    (hΘ : ContinuousOn Θ (coreCircle σ)ᶜ) (hd : Disjoint (range τ) (coreCircle σ)) :
    Winds (fun t => Θ (τ (1, (Circle.exp t : ℂ)))) 0 :=
  Winds.of_homotopy (fun v : ℝ × ℝ => Θ (τ (1, (v.2 : ℂ) * (Circle.exp v.1 : ℂ))))
    (hΘ.comp_continuous (hτ.comp (by fun_prop)) fun _ hm =>
      disjoint_left.1 hd (mem_range_self _) hm)
    (fun r => by simp) (f := fun _ => Θ (τ (1, 0))) (fun t => by simp) (fun t => by simp)
    (winds_const _)

/-- Off the core of a positive tube in the sphere some map winds once on the meridian. -/
theorem IsOrientedTube.exists_winds_meridian
    (ht : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle τ) τ) :
    ∃ Θ : SphereThree → Circle, ContinuousOn Θ (coreCircle τ)ᶜ ∧
      Winds (fun t => Θ (τ (1, (Circle.exp t : ℂ)))) 1 := by
  let T : SolidTorus → SphereThree := closedUnitTube τ
  have hT : IsTube T := ⟨_, ht.isOpenEmbedding, fun _ => rfl⟩
  have hK : tubeCore T = coreCircle τ := ht.tubeCore_eq
  obtain ⟨θ, L, hL, hd⟩ := hT.exists_circleMap_meridian
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_extend θ
  rw [hK] at hΘc
  exact ⟨Θ, hΘc, L, fun t => (hL t).trans (hΘ (hT.torusToCompl (1, Circle.exp t))).symm,
    by rw [hd]; simp⟩

namespace IsFramedLinkTubes

variable {κ : Type*} {ρ : κ → Circle × ℂ → SphereThree}
  (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) ρ) {γ : C(ℝ, SphereThree)}
  (hγ : γ (2 * π) = γ 0) (hoff : ∀ t, γ t ∈ (⋃ k, coreCircle (ρ k))ᶜ)

include hl hγ hoff

/-- A map that winds on no meridian winds on no loop off the components. -/
theorem winds_eq_zero {Δ : SphereThree → Circle}
    (hΔ : ContinuousOn Δ (⋃ k, coreCircle (ρ k))ᶜ)
    (hm : ∀ k, Winds (fun t => Δ (ρ k (1, (Circle.exp t : ℂ)))) 0) {m : ℤ}
    (h : Winds (fun t => Δ (γ t)) m) : m = 0 := by
  have := hl.finite
  let T : κ → SolidTorus → SphereThree := fun k => closedUnitTube (ρ k)
  have hT : ∀ k, IsClosedEmbedding (T k) := fun k =>
    Continuous.isClosedEmbedding ((hl.tube k).isOpenEmbedding.continuous.comp (by fun_prop))
      fun p q e => Prod.ext (congrArg Prod.fst ((hl.tube k).isOpenEmbedding.injective e) :)
        (Subtype.ext (congrArg Prod.snd ((hl.tube k).isOpenEmbedding.injective e) :))
  have hTd : ∀ i k p q, T i p = T k q → i = k := fun i k p q e => by_contra fun hne =>
    Set.disjoint_left.1 (hl.disjoint hne) ⟨_, rfl⟩ ⟨_, e.symm⟩
  have hS : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : PathConnectedSpace (coresCompl T) :=
    isPathConnected_iff_pathConnectedSpace.1 (hl.isPathConnected_compl_cores (hoff 0))
  let θ : C(coresCompl T, Circle) := ⟨fun q => Δ q.1,
    hΔ.comp_continuous continuous_subtype_val fun q => q.2⟩
  let w₀ : coresCompl T := ⟨γ 0, hoff 0⟩
  have hP : windingHom θ w₀ = 1 := eq_one_of_meridians hT hTd
    (fun k => isOpen_closedUnitTube_openPart (hl.tube k).isOpenEmbedding)
    (EuclideanSpace ℝ (Fin 3)) _ fun k => by
      let c := PathConnectedSpace.somePath w₀ (coresMeridian hT hTd k 1 : coresCompl T)
      refine killsLoopsThrough_of_curve _ _ c ?_
      obtain ⟨L, hL, hd⟩ := hm k
      rw [windingHom_conj θ c (circlePath.map (coresMeridian hT hTd k).continuous)
        ⟨fun s => L (2 * π * s), L.continuous.comp (by fun_prop)⟩ (fun s => ?_) (k := 0)
        (by simpa using hd)]
      · rfl
      · exact hL _
  obtain ⟨L, hL, hd⟩ := h
  let l : Path w₀ w₀ :=
    { toFun := fun s => ⟨γ (2 * π * s), hoff _⟩
      continuous_toFun := (γ.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [w₀])
      target' := Subtype.ext (by simp [w₀, hγ]) }
  have hv := windingHom_conj θ (Path.refl w₀) l (k := m)
    ⟨fun s => L (2 * π * s), L.continuous.comp (by fun_prop)⟩ (fun s => hL _) (by simpa using hd)
  rw [hP] at hv
  simpa using congrArg Multiplicative.toAdd hv.symm

/-- A map winds on every loop off the components as its windings on the meridians say. -/
theorem winds_eq_sum [Fintype κ] {Θ : κ → SphereThree → Circle}
    (hΘ : ∀ k, ContinuousOn (Θ k) (coreCircle (ρ k))ᶜ)
    (hΘm : ∀ k, Winds (fun t => Θ k (ρ k (1, (Circle.exp t : ℂ)))) 1)
    {Δ : SphereThree → Circle} (hΔ : ContinuousOn Δ (⋃ k, coreCircle (ρ k))ᶜ) {a w : κ → ℤ}
    (ha : ∀ k, Winds (fun t => Δ (ρ k (1, (Circle.exp t : ℂ)))) (a k))
    (hw : ∀ k, Winds (fun t => Θ k (γ t)) (w k)) {m : ℤ} (h : Winds (fun t => Δ (γ t)) m) :
    m = ∑ k, a k * w k := by
  classical
  have key := hl.winds_eq_zero hγ hoff (Δ := fun q => Δ q * ∏ k, Θ k q ^ (-a k))
    (hΔ.mul (continuousOn_finsetProd _ fun k _ =>
      ((hΘ k).mono (compl_subset_compl.2 (subset_iUnion (fun j => coreCircle (ρ j)) k))).zpow _))
    (fun j => ?_) (h.mul (Winds.prod _ fun k _ => (hw k).zpow (-a k)))
  · rw [Finset.sum_congr rfl fun k _ => neg_mul (a k) (w k), Finset.sum_neg_distrib] at key
    linarith
  · have hδ : ∀ k, Winds (fun t => Θ k (ρ j (1, (Circle.exp t : ℂ)))) (if k = j then 1 else 0) :=
      fun k => by
        by_cases hkj : k = j
        · subst hkj
          rw [if_pos rfl]
          exact hΘm k
        · rw [if_neg hkj]
          exact winds_meridian_of_disjoint (hl.tube j).isOpenEmbedding.continuous (hΘ k)
            ((hl.disjoint (Ne.symm hkj)).mono_right (coreCircle_subset_range _))
    have := (ha j).mul (Winds.prod Finset.univ fun k _ => (hδ k).zpow (-a k))
    simpa using this

end IsFramedLinkTubes

namespace Link.HasTubeFramings

open IsOpenTubeFamily

variable {L : Link} {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {f : Fin L.numComponents → ℤ}

/-- Off one component a map that winds once on the meridian of a positive tube winds on its
longitude by the framing. -/
theorem winds_longitude_eq (hT : L.HasTubeFramings T f) (i : Fin L.numComponents)
    (ho : IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (sphereTube T i))
      (sphereTube T i))
    {F : SphereThree → Circle} (hF : ContinuousOn F (coreCircle (sphereTube T i))ᶜ)
    (hm : Winds (fun t => F (sphereTube T i (1, (Circle.exp t : ℂ)))) 1) {k : ℤ}
    (hk : Winds (fun t => F (sphereTube T i (Circle.exp t, 1))) k) : k = f i := by
  obtain ⟨hdl, hlk⟩ := hT.2 i
  have h0 : Canon.linkingNumber (hT.1.areDisjointLoops_turned i i (-f i)) = 0 := by
    rw [hT.1.linkingNumber_turned i ho (-f i) i _ hdl.symm, if_pos rfl,
      linkingNumber_comm hdl, hlk]
    omega
  have hcont := continuous_onSolidTorus (hT.1.periodic i) (hT.1.smooth i).continuous
  let c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => onSolidTorus (T i) (z, ((z ^ (-f i) : Circle) : ℂ)),
      hcont.comp (continuous_id.prodMk (continuous_subtype_val.comp (continuous_id.zpow _)))⟩
  have hne : ∀ (z : Circle) (x : ℂ), x ≠ 0 →
      sphereTube T i (z, x) ∈ (coreCircle (sphereTube T i))ᶜ := fun z x hx ⟨w, hw⟩ =>
    hx (congrArg Prod.snd (hT.1.sphereTube_eq hw).2).symm
  let q : C(Circle, ↥(⋃ l ∈ ({i} : Finset (Fin L.numComponents)),
      coreCircle (sphereTube T l))ᶜ) :=
    ⟨fun z => ⟨toSphereThree (c z), fun hm => by
      obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
      obtain rfl := Finset.mem_singleton.1 hj
      exact hne z _ (Circle.coe_ne_zero _) hm⟩,
      (continuous_toSphereThree.comp c.continuous).subtype_mk _⟩
  have hnull := hT.1.isNullHomologousCurve_of_linkingNumber {i}
    (γ := fun t => T i (t, unitPoint ((-f i : ℤ) * t)))
    (fun j hj => (Finset.mem_singleton.1 hj) ▸ hT.1.areDisjointLoops_turned i i (-f i))
    (fun j hj => by
      obtain rfl := Finset.mem_singleton.1 hj
      exact h0) c (fun t => ?_) q fun z => rfl
  · let π' : C(↥(⋃ l ∈ ({i} : Finset (Fin L.numComponents)), coreCircle (sphereTube T l))ᶜ,
        Circle) := ⟨fun p => F p.1, hF.comp_continuous continuous_subtype_val fun p => by
      simpa using p.2⟩
    obtain ⟨l, hl⟩ := exists_lift_of_isNullHomologousCurve hnull π'
    have hturn : Winds (fun t => F (sphereTube T i
        (Circle.exp t, ((Circle.exp t ^ (-f i) : Circle) : ℂ)))) 0 :=
      ⟨⟨fun t => l (Circle.exp t), by fun_prop⟩, fun t => hl _, by simp⟩
    have hg : Continuous fun p : Circle × Circle => F (sphereTube T i (p.1, (p.2 : ℂ))) :=
      hF.comp_continuous ((hT.1.isOpenEmbedding_sphereTube i).continuous.comp (by fun_prop))
        fun p => hne p.1 _ (Circle.coe_ne_zero _)
    have := hturn.unique (winds_torus hg (by simpa using hk) hm (-f i))
    linarith
  · show onSolidTorus (T i) (Circle.exp (2 * π * t),
        ((Circle.exp (2 * π * t) ^ (-f i) : Circle) : ℂ)) = _
    rw [← onSolidTorus_tubeCover (hT.1.periodic i) (t, _), tubeCover, unitPoint,
      ← Circle.exp_zsmul, zsmul_eq_mul, mul_left_comm]

end Link.HasTubeFramings

end Canon

end
