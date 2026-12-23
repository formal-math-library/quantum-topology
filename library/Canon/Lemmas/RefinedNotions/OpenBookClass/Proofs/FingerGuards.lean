/-
Lemmas only: guards from fingers of all circles but one.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.Guard
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.StageDuality
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.FingerRoom
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreCoefficient
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.HasGuards
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Tips

/-!
# Guards from fingers of all circles but one

If there is room for fingers of all circles of a system but one to the basepoint, the tips of such
fingers see both signs of every periodic domain with a coefficient on these circles.  A circle with
a dual disc has no coefficient in a domain without others on its system.  So the tips guard all
second systems for the hat flavour, on every manifold.

## Main results

* `RefinedNotions.coeff_eq_zero_of_hasDualDisc`: the circle with a dual disc.
* `RefinedNotions.IsFingerRoom.exists_hasTips`: the fingers.
* `RefinedNotions.hasGuards_of_isFingerRoom`: the guards.
-/

open Set Function Topology Bruschlinsky FloerAnalysis HeegaardFloer FurtherProofs.ContactClass
open Manifold3 (circleSet)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

open FloerTheory FloerAnalysis.MOV FloerAnalysis.Isotopy FloerAnalysis.SpinAdmissible
open HeegaardFloer.CurveFamily

/-- **Fingers where there is room.**  After an isotopy that fixes the set `K` and finitely many
points off the circles, tips of fingers lie in an open set about `K`. -/
theorem IsFingerRoom.exists_hasTips {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {n : ℕ} {a : Fin n → Circle → S} {i₀ : Fin n} {K Ω : Set S}
    {w : S} (h : IsFingerRoom a i₀ K w Ω)
    (ha : ∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) (hwK : w ∈ K)
    (hwa : w ∉ circleSet a) {U : Set S} (hU : IsOpen U) (hKU : K ⊆ U) {E : Set S} (hE : E.Finite)
    (hEa : Disjoint E (circleSet a)) (N : ℕ) :
    ∃ Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (K ∪ E), HasTips a i₀ (Φ.map 1 '' U) w N := by
  have hlow : ∀ i, IsClosed (range (a i)) := fun i =>
    (isCompact_range (ha i).contMDiff.continuous).isClosed
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hΩ := disjoint_left.1 h.disjoint
  have hKC : K ∪ E ⊆ Ωᶜ ∪ E := union_subset_union_left E fun x hx hx' => hΩ hx' (.inr hx)
  have hcut : ∀ i, i ≠ i₀ → ¬range (a i) ⊆ Ωᶜ ∪ E := fun i hi hsub => by
    obtain ⟨x, hx, hxa⟩ := h.nonempty i hi
    exact (hsub hxa).elim (fun h => h hx) fun hxE => disjoint_left.1 hEa hxE (mem_iUnion.2 ⟨i, hxa⟩)
  have hconn : IsPreconnected (Ωᶜ ∪ E ∪ ⋃ i, range (a i))ᶜ := by
    rw [union_right_comm, compl_union, compl_union, compl_compl]
    exact _root_.Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank
      (h.isOpen.sdiff (isClosed_iUnion_of_finite hlow)) h.isPreconnected
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hE
  have hwC : w ∈ closure (Ωᶜ ∪ E)ᶜ := by
    rw [compl_union, compl_compl]
    exact closure_minimal ((dense_compl_of_finite 𝓘(ℝ, ℂ) hE).open_subset_closure_inter
      h.isOpen) isClosed_closure h.mem_closure
  obtain ⟨D, -, hD⟩ := exists_tips_fixing ha had (κ := Empty) (b := Empty.elim) (fun j => j.elim)
    (fun _ j => j.elim) (i₀ := i₀) (h.isOpen.isClosed_compl.union hE.isClosed)
    (fun x hx => .inl fun hx' => hΩ hx' (.inl hx)) hcut hconn ⟨hKC (.inl hwK), hwC⟩
    (fun i hi => hwa (mem_iUnion.2 ⟨i, hi⟩)) hU (hKU hwK) N
  have h1 := hD.comp (D.inv.map 1).toHomeomorph (U' := D.inv.map 1 '' U) fun x hx =>
    mem_image_of_mem _ hx
  have h2 : (fun i => (D.inv.map 1).toHomeomorph ∘ D.map 1 ∘ a i) = a := funext fun i =>
    funext fun u => (D.map 1).symm_apply_apply _
  have h3 : (D.inv.map 1).toHomeomorph w = w := D.inv.map_eq_self 1 w (hKC (.inl hwK))
  rw [h2, h3] at h1
  exact ⟨D.inv.restrict hKC, h1⟩

/-- The degrees of a map to the circle with one coefficient are multiples of those of the cut. -/
private theorem degree_comp_eq_of_hasCoefficient_single {M X : Type} [TopologicalSpace X]
    {J : Type*} [Fintype J] [DecidableEq J] {F : CutFamily X J} {i₀ : J} {ι : X → M} {θ : M → ℂ}
    {m : ℤ} (h : HasCoefficient ι F θ (Pi.single i₀ m)) {u : C(X, Circle)}
    (hu : ∀ x, u x = θ (ι x)) (k : C(Circle, X)) :
    Circle.degree (u.comp k) = m * Circle.degree
      ((⟨_, AddCircle.continuous_toCircle⟩ : C(AddCircle (1 : ℝ), Circle)).comp
        ((F.isCut i₀).circleMap.comp k)) := by
  obtain ⟨g, hg⟩ := h
  set τ : C(X, Circle) := (⟨_, AddCircle.continuous_toCircle⟩ : C(AddCircle (1 : ℝ), Circle)).comp
    (F.isCut i₀).circleMap with hτ
  have h1 : cls u = m • cls τ := by
    rw [← cls_zsmul, cls_eq_cls_iff]
    refine ⟨(2 * π) • g, fun x => ?_⟩
    have h2 : u x = Circle.exp (2 * π * (g x + F.combo (Pi.single i₀ m) x)) :=
      Circle.ext ((hu x).trans (hg x))
    have h3 : τ x = Circle.exp (2 * π * F.cut i₀ x) := by
      simp [hτ, AddCircle.toCircle_apply_mk]
    rw [F.combo_single] at h2
    rw [ContinuousMap.div_apply, ContinuousMap.zpow_apply, h2, h3, ← Circle.exp_zsmul,
      ← Circle.exp_sub]
    congr 1
    simp
    ring
  have h2 := degree_cls k u
  rw [h1, map_smul, degree_cls, smul_eq_mul] at h2
  exact h2.symm

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {a c : Fin A.diagram.d → Circle → A.diagram.Surface} {i₀ : Fin A.diagram.d}

/-- **A circle with a dual disc** has no coefficient in a periodic lift without other coefficients
on its system. -/
theorem coeff_eq_zero_of_hasDualDisc (hside : IsSide A.side) (g : A.IsSystemPair a c)
    (hd : HasDualDisc A.map (a i₀)) {F G : CutFamily A.diagram.Surface (Fin A.diagram.d)}
    (hF : ∀ i, F.curve i = range (a i)) (hG : G.union = circleSet c) {v u : Fin A.diagram.d → ℤ}
    {L : C(A.diagram.Surface, ℝ)} (hL : IsPeriodicLift F G (range A.diagram.w) v u L)
    (hv : ∀ i, i ≠ i₀ → v i = 0) : v = 0 := by
  obtain ⟨f, k, D, hf, hk, hD⟩ := hd
  have hι := A.placed.isEmbedding
  have hFu : F.union = circleSet a := by
    simp only [CutFamily.union, circleSet, hF]
  -- the periodic domain in the manifold
  obtain ⟨ψ, hψ, hψv⟩ := hL.exists_isPeriodicDomain
  set φ : M.carrier → ℤ := Function.extend A.map ψ 0
  have hφ : ∀ x, φ (A.map x) = ψ x := fun x => hι.injective.extend_apply _ _ x
  have hper : Manifold3.IsPeriodicDomain (range A.map) (circleSet fun i => A.map ∘ a i)
      (circleSet fun i => A.map ∘ c i) (A.map '' range A.diagram.w) φ := by
    rw [← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← hFu, ← hG]
    exact Diag.isPeriodicDomain_image hι ((funext hφ : φ ∘ A.map = ψ).symm ▸ hψ)
  -- its dual map
  obtain ⟨θ, hθ⟩ : ∃ θ : C(M.carrier, Circle), HeegaardFloer.HasChernPairing.IsDual
      (closure A.side) A.sideᶜ (fun i => A.map ∘ a i) (fun i => A.map ∘ c i) φ fun y => (θ y : ℂ) :=
    HFInvariance.exists_isDual_stage g.stage hside (b := A.map '' range A.diagram.w) (by
      rw [← A.closure_inter_compl] at hper
      exact hper)
  obtain ⟨hθF, -⟩ := hasCoefficient_of_isDual (F := F) (G := G) hι.continuous
    (fun x => A.closure_inter_compl.ge (mem_range_self x)) (fun x => by
        rw [Manifold3.circleSet_comp, hι.injective.mem_set_image, hFu]) (fun x => by
        rw [Manifold3.circleSet_comp, hι.injective.mem_set_image, hG])
    (exists_crossingCharts (isCurveFamily_of_isSystem g.lower) (isCurveFamily_of_isSystem g.upper)
      g.crosses hFu hG) (by fun_prop) (fun x => Circle.norm_coe _) hθ hL
    fun x _ => by rw [hφ, hψv]
  have hv' : -v = Pi.single i₀ (-v i₀) := funext fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · simp
    · simp [hi, hv i hi]
  -- its degree along the dual circle
  have h1 := (Surgery.degree_comp_eq_zero_of_disc θ (c := .comp ⟨A.map, hι.continuous⟩ k) hD).symm
    |>.trans (degree_comp_eq_of_hasCoefficient_single (hv' ▸ hθF)
      (u := θ.comp ⟨A.map, hι.continuous⟩) (fun x => rfl) k)
  obtain ⟨κ, hκ⟩ := exists_hasCoefficient_single (F := F) (i₀ := i₀) (ι := id) continuous_id
    (ρ := fun p => -(f p : ℂ)) (by fun_prop) (fun p => by simp [Circle.norm_coe]) fun p => by
      rw [hF, ← hf, id, neg_inj, ← Circle.coe_one, Circle.coe_inj]
  have hfk : (.const _ (-1) * f : C(A.diagram.Surface, Circle)).comp k =
      .const Circle (-1) * .id Circle := ContinuousMap.ext fun s => by simp [hk]
  have h2 := degree_comp_eq_of_hasCoefficient_single hκ (u := .const _ (-1) * f)
    (fun x => by simp) k
  rw [hfk, Circle.degree_mul, Circle.degree_const, Circle.degree_id, zero_add] at h2
  have h3 : v i₀ = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact neg_eq_zero.1 h
    · rw [h, mul_zero] at h2
      exact absurd h2 one_ne_zero
  exact funext fun i => (eq_or_ne i i₀).elim (fun h => h ▸ h3) (hv i)

/-- **Guards from fingers** of all circles of the first system but one with a dual disc: the second
systems beside it have guards for the hat flavour. -/
theorem hasGuards_of_isFingerRoom (hside : IsSide A.side)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (ha : IsSystem (range A.diagram.w) a)
    (haB : A.BoundsIn (closure A.side) a) {K Ω : Set A.diagram.Surface} {w : A.diagram.Surface}
    (hw : range A.diagram.w = {w}) (hwK : w ∈ K) (hΩ : IsFingerRoom a i₀ K w Ω)
    (hd : HasDualDisc A.map (a i₀)) :
    HasGuards (range A.diagram.w) K a
      (fun c => IsSystem (range A.diagram.w) c ∧ A.BoundsIn A.sideᶜ c) (IsGuard o .hat s A a) where
  isSystem h := h.1
  step h hs := ⟨hs.2.1, h.2.of_isSystemStep (fun x => (A.map_mem x).2) hs⟩
  disjoint h := h.1
  move hQ h hi := h.move hQ hi
  exists_guard {U} hU hKU {E} hE hEa := by
    have hwa : w ∉ circleSet a := fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (ha.disjoint_avoid i) hi (hw.ge rfl)
    obtain ⟨Φ, F, hF, htip⟩ := hΩ.exists_hasTips ha.isSmoothEmbedding ha.disjoint hwK hwa hU hKU hE
      hEa 1
    have hFu : F.union = circleSet a := by
      simp only [CutFamily.union, circleSet, hF]
    replace htip : ∀ (i : {i // i ≠ i₀}) (e : ({1, -1} : Set ℝ)), ∃ y ∉ F.union, ∃ γ : Path w y,
        (∀ t, γ t ∈ Φ.map 1 '' U) ∧ crossing (F.isCut i) γ = e ∧
          ∀ j : Fin A.diagram.d, j ≠ i → crossing (F.isCut j) γ = 0 := fun i e => by
      simpa using htip i i.2 e e.2
    choose y hy γ hγ h1 h0 using htip
    have hyU : ∀ i e, y i e ∈ Φ.map 1 '' U := fun i e => by
      have h := hγ i e 1
      rwa [(γ i e).target] at h
    refine ⟨Φ, range fun p : {i // i ≠ i₀} × ({1, -1} : Set ℝ) => y p.1 p.2, finite_range _,
      range_subset_iff.2 fun p => hyU _ _, fun c hc hx hcU => ?_⟩
    have g : A.IsSystemPair a c := ⟨rfl, ha, hc.1, hx, haB, hc.2⟩
    obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hc.1.isSmoothEmbedding hc.1.disjoint
    have hGu : G.union = circleSet c := by
      simp only [CutFamily.union, circleSet, hG]
    obtain ⟨h, hh⟩ := exists_isPairingFunction hside F o s
    refine ⟨disjoint_left.2 ?_, F, G, h, hFu, hGu, hh, fun v u L hL hv =>
      ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ _ => ?_⟩⟩
    · rintro _ ⟨⟨i, e⟩, rfl⟩ h
      exact h.elim (fun h => hy i e (hFu ▸ h)) (disjoint_left.1 hcU (hyU i e))
    obtain ⟨i, hi, hvi⟩ : ∃ i, i ≠ i₀ ∧ v i ≠ 0 := by
      by_contra! h
      exact hv (coeff_eq_zero_of_hasDualDisc hside g hd hF hGu hL h)
    have key : ∀ e, liftValue F G v u L (y ⟨i, hi⟩ e) = v i * e := fun e => by
      have h := hL.value_sub_value (γ ⟨i, hi⟩ e) fun t => hGu ▸ disjoint_left.1 hcU (hγ _ e t)
      rwa [hL.2 w (hw.ge rfl), sub_zero, Finset.sum_eq_single i (fun j _ hj => by
        rw [h0 ⟨i, hi⟩ e j hj, mul_zero]) (fun h => absurd (Finset.mem_univ i) h), h1] at h
    have hmem : ∀ e, y ⟨i, hi⟩ e ∈ range fun p : {i // i ≠ i₀} × ({1, -1} : Set ℝ) => y p.1 p.2 :=
      fun e => ⟨(_, e), rfl⟩
    rcases (Int.cast_ne_zero (α := ℝ).2 hvi).lt_or_gt with h | h
    · exact ⟨⟨_, hmem ⟨-1, .inr rfl⟩, by simpa [key] using h⟩, _, hmem ⟨1, .inl rfl⟩,
        by simpa [key] using h⟩
    · exact ⟨⟨_, hmem ⟨1, .inl rfl⟩, by simpa [key] using h⟩, _, hmem ⟨-1, .inr rfl⟩,
        by simpa [key] using h⟩

end RefinedNotions

end
