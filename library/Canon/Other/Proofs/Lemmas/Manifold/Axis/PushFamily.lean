import Canon.Other.Proofs.Lemmas.Manifold.Axis.Push
import Canon.Other.Proofs.Lemmas.Manifold.Graph.Complement

/-!
# Finitely many closed curves pushed across one axis

Where a closed set has a copy of space about an axis whose circle has a value outside a subgroup,
and its complement is connected, finitely many disjoint regular closed curves are moved by one
isotopy, fixed on a further closed set, so that each has a value outside the subgroup: each is
first brought into the copy and then pushed across the axis, away from the others.

## Main results

* `Canon.exists_push_curves`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open scoped Real Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A closed set that misses the origin of a copy of space about an axis misses a smaller copy,
with the circle of the same class. -/
private lemma exists_small_chart {Z : Set N} {φ : E3 → N}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hZ : ∀ x, φ x ∈ Z ↔ x 0 = 0 ∧ x 1 = 0) {μ : C(Circle, ↥Zᶜ)}
    (hμ : ∀ w : Circle, (μ w : N) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0]) {C : Set N}
    (hC : IsClosed C) (h0 : φ 0 ∉ C) :
    ∃ (φ' : E3 → N) (μ' : C(Circle, ↥Zᶜ)), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ' ∧
      Injective φ' ∧ (∀ x, φ' x ∈ Z ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∀ w : Circle, (μ' w : N) = φ' !₂[(w : ℂ).re, (w : ℂ).im, 0]) ∧
      Disjoint (range φ') C ∧ loopHomologyClass μ' = loopHomologyClass μ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (hC.isOpen_compl.preimage hφ.contMDiff.continuous) 0 h0
  set b := OpenPartialHomeomorph.univBall (0 : E3) δ
  have hb : ∀ x, b x = (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x := fun x => by
    simp only [b, OpenPartialHomeomorph.univBall, dif_pos hδ]
    show δ • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) +ᵥ (0 : E3) = _
    simp [smul_smul]
  have hk : ∀ x : E3, 0 < δ * (√(1 + ‖x‖ ^ 2))⁻¹ := fun x => by positivity
  have hsrc : ∀ x, x ∈ b.source := fun x => by simp [b]
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ b := fun x =>
    ⟨{ toPartialEquiv := b.toPartialEquiv
       open_source := b.open_source
       open_target := b.open_target
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := by
         show ContMDiffOn (𝓡 3) (𝓡 3) ∞ b.symm b.target
         rw [OpenPartialHomeomorph.univBall_target _ hδ]
         exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
      hsrc x, fun q _ => rfl⟩
  have hZ' : ∀ x, φ (b x) ∈ Z ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    rw [hZ, hb]
    simp [(hk x).ne']
  let p : Circle → E3 := fun w => !₂[(w : ℂ).re, (w : ℂ).im, 0]
  have hpc : Continuous p := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hp : ∀ (w : Circle) (s : ℝ), 0 < s → φ (s • p w) ∉ Z := fun w s hs h => by
    obtain ⟨h0, h1⟩ := (hZ _).1 h
    simp [p, hs.ne'] at h0 h1
    exact Circle.coe_ne_zero w (Complex.ext h0 h1)
  let μ' : C(Circle, ↥Zᶜ) :=
    ⟨fun w => ⟨φ (b (p w)), fun h => hp w _ (hk (p w)) (hb (p w) ▸ h)⟩,
      (hφ.contMDiff.continuous.comp (hloc.contMDiff.continuous.comp hpc)).subtype_mk _⟩
  refine ⟨φ ∘ b, μ', fun x => (hloc x).comp (hg := hφ (b x)), hinj.comp fun x y e =>
    b.injOn (hsrc x) (hsrc y) e, hZ', fun w => rfl, disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    refine hball (mem_ball_zero_iff.2 ?_) hx
    have := b.map_source (hsrc x)
    rw [OpenPartialHomeomorph.univBall_target _ hδ] at this
    exact mem_ball_zero_iff.1 this
  · refine loopHomologyClass_eq_of_homotopic ⟨{
      toFun := fun q => ⟨φ (((1 - (q.1 : ℝ)) * (δ * (√(1 + ‖p q.2‖ ^ 2))⁻¹) + q.1) • p q.2),
        hp _ _ ?_⟩
      continuous_toFun := ?_
      map_zero_left := fun w => Subtype.ext (by simp [μ', hb])
      map_one_left := fun w => Subtype.ext (by simp [hμ, p]) }⟩
    · rcases q.1.2.2.eq_or_lt with h | h
      · simp [h]
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hk _)) q.1.2.1
    · have hk' : Continuous fun x : E3 => δ * (√(1 + ‖x‖ ^ 2))⁻¹ :=
        continuous_const.mul ((by fun_prop : Continuous fun x : E3 => √(1 + ‖x‖ ^ 2)).inv₀
          fun x => (Real.sqrt_pos.2 (by positivity)).ne')
      refine Continuous.subtype_mk (hφ.contMDiff.continuous.comp ?_) _
      show Continuous fun q : unitInterval × Circle =>
        ((1 - (q.1 : ℝ)) * (δ * (√(1 + ‖p q.2‖ ^ 2))⁻¹) + q.1) • p q.2
      exact ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hk'.comp (hpc.comp continuous_snd))).add
          (continuous_subtype_val.comp continuous_fst)).smul (hpc.comp continuous_snd))

/-- Finitely many disjoint regular simple closed curves off a closed set are moved by an isotopy
that fixes a closed set beside it to curves whose classes all have values outside a subgroup, if
the circle of a copy of space about an axis of the set has such a value. -/
theorem exists_push_curves {Z F : Set N} (hZc : IsClosed Z) (hF : IsClosed F)
    (hconn : IsPreconnected (Z ∪ F)ᶜ) {φ : EuclideanSpace ℝ (Fin 3) → N}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hZ : ∀ x, φ x ∈ Z ↔ x 0 = 0 ∧ x 1 = 0) (hφF : φ 0 ∉ F) {μ : C(Circle, ↥Zᶜ)}
    (hμ : ∀ w : Circle, (μ w : N) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0]) {A : Type} [AddCommGroup A]
    (θ : singularHomology 1 ↥Zᶜ →+ A) (S : AddSubgroup A)
    (hμS : θ (loopHomologyClass μ) ∉ S) {ι : Type*} [Finite ι] {c : ι → ℝ → N}
    (hc : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c i)) (hper : ∀ i, Periodic (c i) 1)
    (hsimple : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hreg : ∀ i t, curveVelocity (𝓡 3) (c i) t ≠ 0) (hcoff : ∀ i t, c i t ∉ Z ∪ F) :
    ∃ Φ, IsIsotopicToIdIn (𝓡 3) Fᶜ Φ ∧ (∀ i t, Φ (c i t) ∉ Z ∪ F) ∧
      ∀ i (γ : C(Circle, ↥Zᶜ)),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : N) = Φ (c i t)) →
          θ (loopHomologyClass γ) ∉ S := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ Φ, IsIsotopicToIdIn (𝓡 3) Fᶜ Φ ∧
      (∀ i t, Φ (c i t) ∉ Z ∪ F) ∧ (∀ i ∈ s, ∀ γ : C(Circle, ↥Zᶜ),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : N) = Φ (c i t)) →
          θ (loopHomologyClass γ) ∉ S) ∧ ∀ i ∉ s, ∀ t, Φ (c i t) = c i t by
    obtain ⟨Φ, h1, h2, h3, -⟩ := key Finset.univ
    exact ⟨Φ, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, .id, hcoff, fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨Φ, hΦ, hΦoff, hΦS, hΦfix⟩ := ih
    obtain ⟨e, rfl⟩ := hΦ.exists_diffeomorph
    obtain ⟨γa, hγa⟩ := exists_circleLoop (S := Zᶜ) (f := c a) (hc a).continuous (hper a)
      fun t h => hcoff a t (.inl h)
    by_cases hbad : θ (loopHomologyClass γa) ∈ S
    swap
    · refine ⟨e, hΦ, hΦoff, fun i hi γ hγ => ?_, fun i hi => hΦfix i fun h =>
        hi (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [show γ = γa from ContinuousMap.ext fun w => by
          obtain ⟨x, rfl⟩ := Circle.exp_surjective w
          rw [show x = 2 * π * (x / (2 * π)) by field_simp]
          exact Subtype.ext ((hγ _).trans ((hΦfix _ ha _).trans (hγa _).symm))]
        exact hbad
      · exact hΦS i hi γ hγ
    -- the other curves
    set C := ⋃ j : {j // j ≠ a}, range fun t => e (c j t)
    have hCc : IsClosed C := isClosed_iUnion_of_finite fun j => by
      have hp : Periodic (fun t => e (c j t)) 1 := fun t => congrArg e (hper j t)
      rw [← hp.image_Icc one_pos 0]
      exact (isCompact_Icc.image (e.continuous.comp (hc j).continuous)).isClosed
    have hca : ∀ t, c a t ∉ C := fun t h => by
      obtain ⟨⟨j, hj⟩, u, hu⟩ := mem_iUnion.1 h
      rw [← hΦfix a ha t] at hu
      exact hj (hsimple j a u t (e.injective hu)).1
    have hφ0 : φ 0 ∉ F ∪ C := fun h => h.elim hφF fun h => by
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      have hu' : e (c j u) = φ 0 := hu
      exact hΦoff j u (.inl (hu'.symm ▸ (hZ 0).2 (by simp)))
    obtain ⟨φ', μ', hl', hi', hZ', hμ', hd', hμc⟩ :=
      exists_small_chart hφ hinj hZ hμ (hF.union hCc) hφ0
    set U := (Z ∪ F)ᶜ \ C
    have hUo : IsOpen U := (hZc.union hF).isOpen_compl.sdiff hCc
    have hU : IsPreconnected U := by
      refine isPreconnected_diff_of_subset_curveImages (I := 𝓡 3)
        (γ := fun j : {j // j ≠ a} => fun t => e (c j t)) (s := fun _ => univ) (by simp)
        (hZc.union hF).isOpen_compl hconn (fun j t _ => ?_) hCc (by simp [C, image_univ])
      exact ((e.contMDiff.comp (hc j)).contMDiffAt).of_le (by simp)
    have hq : φ' !₂[1, 0, 0] ∈ U := by
      have hd := disjoint_left.1 hd' (mem_range_self (!₂[1, 0, 0] : E3))
      exact ⟨fun h => h.elim (fun h => by simpa using (hZ' _).1 h) fun h => hd (.inl h),
        fun h => hd (.inr h)⟩
    obtain ⟨h, hh, hha⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) hUo hU
      (x := c a 0) ⟨hcoff a 0, hca 0⟩ hq
    have hhU : ∀ t, h (c a t) ∈ U := fun t => hh.mapsTo ⟨hcoff a t, hca t⟩
    obtain ⟨γh, hγh⟩ := exists_circleLoop (S := Zᶜ) (f := fun t => h (c a t))
      (hh.contMDiff.continuous.comp (hc a).continuous) (fun t => congrArg h (hper a t))
      fun t hm => (hhU t).1 (.inl hm)
    have hclass : loopHomologyClass γh = loopHomologyClass γa := by
      obtain ⟨Ψ, hΨ, -, hΨ0, hΨ1, K, -, hKU, hfix⟩ := hh
      refine (loopHomologyClass_eq_of_periodic (S := Zᶜ) (H := fun u t => Ψ u (c a t))
        (hΨ.continuous.comp (continuous_fst.prodMk ((hc a).continuous.comp continuous_snd)))
        (fun u t => congrArg (Ψ u) (hper a t)) (fun u _ t hm => ?_)
        (fun t => (hγa t).trans (hΨ0 _).symm) fun t => (hγh t).trans (congrFun hΨ1 _).symm).symm
      by_cases hK : Ψ u (c a t) ∈ K
      · exact (hKU hK).1 (.inl hm)
      · have he : c a t = Ψ u (c a t) := ((Ψ u).injective (hfix u _ hK)).symm
        exact hcoff a t (.inl (he ▸ hm))
    obtain ⟨g, rfl⟩ := hh.exists_diffeomorph
    have hgreg : ∀ t, curveVelocity (𝓡 3) (fun t => g (c a t)) t ≠ 0 := fun t hv => hreg a t (by
      have hd : curveVelocity (𝓡 3) (fun t => g (c a t)) t =
          mfderiv (𝓡 3) (𝓡 3) g (c a t) (curveVelocity (𝓡 3) (c a) t) := by
        rw [curveVelocity, curveVelocity, show (fun t => g (c a t)) = g ∘ c a from rfl,
          mfderiv_comp t (g.contMDiff.mdifferentiableAt (by simp))
            ((hc a).mdifferentiableAt (by simp))]
        rfl
      rw [hd] at hv
      exact ((g.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (c a t)
        ).map_eq_zero_iff).1 hv)
    obtain ⟨P, hP, γP, hγP, hPS⟩ := exists_axisPush (Z := Z) hl' hi' hZ'
      (c := fun t => g (c a t)) (g.contMDiff.comp (hc a)) (fun t => congrArg g (hper a t))
      (fun u t hut => (hsimple a a u t (g.injective hut)).2) hgreg
      (fun t hm => (hhU t).1 (.inl hm)) ⟨0, _, hha.symm⟩ hγh hμ'
    have hgood : θ (loopHomologyClass γP) ∉ S :=
      hPS θ S (hclass ▸ hbad) (hμc ▸ hμS)
    have hfixC : ∀ x ∈ C, P (g x) = x := fun x hx => by
      rw [hh.apply_of_notMem fun hm => hm.2 hx]
      exact hP.apply_of_notMem fun hm => disjoint_left.1 hd' hm (.inr hx)
    have hout : ∀ j, j ≠ a → ∀ t, P (g (e (c j t))) = e (c j t) := fun j hj t =>
      hfixC _ (mem_iUnion.2 ⟨⟨j, hj⟩, t, rfl⟩)
    have hPF : ∀ x ∈ F, P x = x := fun x hx =>
      hP.apply_of_notMem fun hm => disjoint_left.1 hd' hm (.inl hx)
    have hPa : ∀ t, P (g (c a t)) ∉ Z ∪ F := fun t hm => by
      rcases hm with hm | hm
      · rw [← hγP] at hm
        exact (γP _).2 hm
      · have := hP.bijective.1 (hPF _ hm)
        exact (hhU t).1 (.inr (this ▸ hm))
    refine ⟨P ∘ g ∘ e, (hP.mono fun x hx hxF => disjoint_left.1 hd' hx (.inl hxF)).comp
      ((hh.mono fun x hx hxF => hx.1 (.inr hxF)).comp hΦ), fun i t => ?_, fun i hi γ hγ => ?_,
      fun i hi t => ?_⟩
    · by_cases hia : i = a
      · subst hia
        show P (g (e (c i t))) ∉ Z ∪ F
        rw [hΦfix i ha]
        exact hPa t
      · show P (g (e (c i t))) ∉ Z ∪ F
        rw [hout i hia]
        exact hΦoff i t
    · by_cases hia : i = a
      · subst hia
        rw [show γ = γP from ContinuousMap.ext fun w => by
          obtain ⟨x, rfl⟩ := Circle.exp_surjective w
          rw [show x = 2 * π * (x / (2 * π)) by field_simp]
          refine Subtype.ext ((hγ _).trans ?_)
          show P (g (e (c i _))) = _
          rw [hΦfix i ha, hγP]]
        exact hgood
      · exact hΦS i ((Finset.mem_insert.1 hi).resolve_left hia) γ fun u =>
          (hγ u).trans (hout i hia u)
    · have hia : i ≠ a := fun e' => hi (e' ▸ Finset.mem_insert_self a s)
      show P (g (e (c i t))) = _
      rw [hout i hia, hΦfix i fun h' => hi (Finset.mem_insert_of_mem h')]

end Canon

end
