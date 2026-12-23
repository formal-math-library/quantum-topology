import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.HolonomyOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.OrientationSubgroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspThickPart
import Canon.Other.Proofs.Lemmas.Topology.CompactImage
import Canon.Other.Proofs.Lemmas.Topology.PreconnectedTraces
import Canon.Other.Proofs.Manifold.Tube

/-!
# Lifting the inclusion of the complement of cores of tubes

When a hyperbolic manifold is another one less the cores of finitely many tubes, the inclusion
lifts to hyperbolic space, equivariantly over a surjection of the orientation-preserving elements.
Near a lifted core the lift comes from high in a single cusp, and high up that cusp lies in the
tube, so a translation of the cusp goes to the identity. Below the cusps that lie in no tube the
target is compact modulo its group.

## Main results

* `Canon.IsTubeFamily.exists_coreBox`
* `Canon.exists_coreFillingLift`
-/

noncomputable section

open Set Topology Metric Filter
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- A small disc without its centre times an interval is connected. -/
theorem isPreconnected_interval_prod_puncturedBall (c d : ℝ) (ε : ℝ) :
    IsPreconnected (Ioo c d ×ˢ (ball (0 : ℂ) ε \ {0})) := by
  have himage : (fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1 : ℂ) * Circle.exp p.2.2)) ''
      (Ioo c d ×ˢ Ioo 0 ε ×ˢ univ) = Ioo c d ×ˢ (ball (0 : ℂ) ε \ {0}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, r, θ⟩, ⟨hs, ⟨h0, hr⟩, -⟩, rfl⟩
      refine ⟨hs, ?_, mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') (Circle.coe_ne_zero _)⟩
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos h0]
      exact hr
    · rintro ⟨s, u⟩ ⟨hs, hu, hu0⟩
      refine ⟨(s, ‖u‖, u.arg), ⟨hs, ⟨norm_pos_iff.2 hu0, mem_ball_zero_iff.1 hu⟩, trivial⟩, ?_⟩
      refine Prod.ext rfl ?_
      show (‖u‖ : ℂ) * Circle.exp u.arg = u
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  rw [← himage]
  exact (isPreconnected_Ioo.prod (isPreconnected_Ioo.prod isPreconnected_univ)).image _
    (by fun_prop)

/-- A set compact modulo a group is compact modulo its orientation-preserving elements. -/
theorem exists_isCompact_inf_range (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    {L : Set UpperHalfSpace3} (hL : IsCompact L) :
    ∃ L', IsCompact L' ∧ ∀ x, ∀ γ : Γ, γ.1 x ∈ L →
      ∃ δ : (Γ ⊓ toIsometryEquiv.range : Subgroup _), δ.1 x ∈ L' := by
  by_cases h : Γ ≤ toIsometryEquiv.range
  · exact ⟨L, hL, fun x γ hγ => ⟨⟨γ.1, γ.2, h γ.2⟩, hγ⟩⟩
  obtain ⟨r, hr, hr'⟩ := SetLike.not_le_iff_exists.1 h
  refine ⟨L ∪ r '' L, hL.union (hL.image r.continuous), fun x γ hγ => ?_⟩
  by_cases hγ' : γ.1 ∈ toIsometryEquiv.range
  · exact ⟨⟨γ.1, γ.2, hγ'⟩, .inl hγ⟩
  · exact ⟨⟨r * γ.1, mul_mem hr γ.2, mul_mem_range_of_notMem hr' hγ'⟩, .inr ⟨_, hγ, rfl⟩⟩

variable {ι κ : Type} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- About a point over a core of a tube family there is an arbitrarily small box whose part off
the cores is connected and has the point in its closure. -/
theorem IsTubeFamily.exists_coreBox [Finite ι] [T2Space Y] {τ : ι → SolidTorus → Y}
    (hτ : IsTubeFamily τ) {H : Type*} [TopologicalSpace H] {q : H → Y} (hq : IsLocalHomeomorph q)
    {z : H} (hz : q z ∈ ⋃ i, tubeCore (τ i)) {W : Set H} (hW : W ∈ 𝓝 z) :
    ∃ V ⊆ W, IsOpen V ∧ z ∈ V ∧ IsPreconnected (V ∩ q ⁻¹' (⋃ i, tubeCore (τ i))ᶜ) ∧
      z ∈ closure (V ∩ q ⁻¹' (⋃ i, tubeCore (τ i))ᶜ) := by
  obtain ⟨i, σ, hσ : τ i (SolidTorus.core σ) = q z⟩ := mem_iUnion.1 hz
  obtain ⟨f, hf, hτf⟩ := hτ.isTube i
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective σ
  let ψ : ℝ × ℂ → Y := fun x => f (Circle.exp x.1, x.2)
  have hψc : Continuous ψ := hf.continuous.comp (by fun_prop)
  have hψo : IsOpenMap ψ :=
    hf.isOpenMap.comp (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id)
  have hψ0 : ψ (θ, 0) = q z := (hτf _).symm.trans hσ
  -- the other cores are avoided
  let O₁ : Set Y := (⋃ j ∈ {j | j ≠ i}, tubeCore (τ j))ᶜ
  have hO₁ : IsOpen O₁ := by
    refine ((Set.toFinite _).isClosed_biUnion fun j _ => ?_).isOpen_compl
    exact (isCompact_range ((hτ.isTube j).isEmbedding.continuous.comp
      (by unfold SolidTorus.core; fun_prop))).isClosed
  have hzO : q z ∈ O₁ := fun h => by
    obtain ⟨j, hj, σ', hσ'⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hτ.disjoint hj) ⟨_, hσ'⟩ ⟨_, hσ⟩
  obtain ⟨e, he, hqe⟩ := hq z
  let W₁ := interior W ∩ e.source
  have hW₁ : IsOpen W₁ := isOpen_interior.inter e.open_source
  have hzW₁ : z ∈ W₁ := ⟨mem_interior_iff_mem_nhds.2 hW, he⟩
  let G₀ := ψ ⁻¹' (q '' W₁ ∩ O₁)
  have hG₀ : IsOpen G₀ := ((hq.isOpenMap _ hW₁).inter hO₁).preimage hψc
  have hsub : q '' W₁ ⊆ e.target := by
    rintro _ ⟨w, hw, rfl⟩
    exact hqe ▸ e.map_source hw.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG₀ (θ, (0 : ℂ))
    ⟨hψ0 ▸ mem_image_of_mem q hzW₁, hψ0 ▸ hzO⟩
  let B := Ioo (θ - ε) (θ + ε) ×ˢ ball (0 : ℂ) ε
  have hB : B ⊆ G₀ := by
    refine Subset.trans ?_ hball
    rw [← ball_prod_same, Real.ball_eq_Ioo]
  let c : ℝ × ℂ → H := fun x => e.symm (ψ x)
  have hcW : ∀ x ∈ B, c x ∈ W₁ := fun x hx => by
    obtain ⟨w, hw, hwe⟩ := (hB hx).1
    show e.symm (ψ x) ∈ W₁
    rwa [← hwe, hqe, e.left_inv hw.2]
  have hqc : ∀ x ∈ B, q (c x) = ψ x := fun x hx => by
    rw [hqe]
    exact e.right_inv (hsub (hB hx).1)
  have hmem : ∀ x ∈ B, (c x ∈ q ⁻¹' (⋃ j, tubeCore (τ j))ᶜ ↔ x.2 ≠ 0) := fun x hx => by
    rw [mem_preimage, hqc x hx, mem_compl_iff]
    refine not_congr ⟨fun h => ?_, fun h0 => mem_iUnion.2 ⟨i, Circle.exp x.1, ?_⟩⟩
    · obtain ⟨j, σ', hσ'⟩ := mem_iUnion.1 h
      obtain rfl : j = i := by
        by_contra hj
        exact (hB hx).2 (mem_biUnion hj ⟨σ', hσ'⟩)
      exact (congrArg Prod.snd (hf.injective ((hτf _).symm.trans hσ'))).symm
    · show τ i _ = ψ x
      rw [hτf]
      exact congrArg f (Prod.ext rfl h0.symm)
  have hcc : ContinuousOn c B :=
    e.continuousOn_symm.comp hψc.continuousOn fun x hx => hsub (hB hx).1
  have hcz : c (θ, 0) = z := by
    show e.symm (ψ (θ, 0)) = z
    rw [hψ0, hqe, e.left_inv he]
  have hθB : (θ, (0 : ℂ)) ∈ B := ⟨⟨by linarith, by linarith⟩, mem_ball_self hε⟩
  refine ⟨c '' B, ?_, ?_, ⟨_, hθB, hcz⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact interior_subset (hcW x hx).1
  · rw [show c '' B = e.symm '' (ψ '' B) from (image_image _ _ _).symm]
    exact e.symm.isOpen_image_of_subset_source (hψo _ (isOpen_Ioo.prod isOpen_ball))
      (by rintro _ ⟨x, hx, rfl⟩; exact hsub (hB hx).1)
  have hVU : c '' B ∩ q ⁻¹' (⋃ j, tubeCore (τ j))ᶜ =
      c '' (Ioo (θ - ε) (θ + ε) ×ˢ (ball (0 : ℂ) ε \ {0})) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
      exact ⟨x, ⟨hx.1, hx.2, (hmem x hx).1 hxU⟩, rfl⟩
    · rintro _ ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨x, ⟨h1, h2⟩, rfl⟩, (hmem x ⟨h1, h2⟩).2 h3⟩
  rw [hVU]
  refine ⟨(isPreconnected_interval_prod_puncturedBall _ _ ε).image _
    (hcc.mono (prod_mono_right sdiff_subset)), ?_⟩
  rw [← hcz]
  refine mem_closure_image
    ((hcc _ hθB).continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hθB)) ?_
  rw [closure_prod_eq]
  exact ⟨subset_closure hθB.1, (dense_compl_singleton (0 : ℂ)).open_subset_closure_inter
    isOpen_ball (mem_ball_self hε)⟩

/-- The horoball above a positive height in a frame is the image of the plane times the line, with
translations of the frame adding to the plane coordinate. -/
theorem exists_horoballParametrisation (g : SL(2, ℂ)) {T : ℝ} (hT : 0 < T) :
    ∃ e : C(ℂ × ℝ, UpperHalfSpace3), range e = {x | T < (g⁻¹ • x).height} ∧
      ∀ p w, e (p.1 + w, p.2) = frameTranslation g w (e p) := by
  have hpos : ∀ p : ℂ × ℝ, 0 < T + Real.exp p.2 := fun p => add_pos hT (Real.exp_pos _)
  refine ⟨⟨fun p => g • ⟨p.1, T + Real.exp p.2, hpos p⟩,
    Continuous.comp (g := fun x : UpperHalfSpace3 => g • x) (continuous_const_smul g)
      (continuous_mk continuous_fst (by fun_prop) hpos)⟩, ?_,
    fun p w => ?_⟩
  · refine Subset.antisymm ?_ fun x (hx : T < _) => ?_
    · rintro _ ⟨p, rfl⟩
      show T < (g⁻¹ • g • (⟨_, _, hpos p⟩ : UpperHalfSpace3)).height
      rw [inv_smul_smul]
      exact lt_add_of_pos_right T (Real.exp_pos _)
    · refine ⟨((g⁻¹ • x).base, Real.log ((g⁻¹ • x).height - T)), ?_⟩
      show g • (⟨_, _, _⟩ : UpperHalfSpace3) = x
      rw [← eq_inv_smul_iff]
      exact UpperHalfSpace3.ext rfl (by
        show T + Real.exp (Real.log _) = _
        rw [Real.exp_log (sub_pos.2 hx), add_sub_cancel])
  · refine MulAction.injective g⁻¹ ?_
    show g⁻¹ • g • (⟨_, _, _⟩ : UpperHalfSpace3) = g⁻¹ • frameTranslation g w (g • ⟨_, _, hpos p⟩)
    rw [inv_smul_frameTranslation, inv_smul_smul, inv_smul_smul]
    ext1
    · simp [translationMatrix_smul_base]
    · simp [translationMatrix_smul_height]

/-- A cusp that an equivariant map sends high up into an embedded circle times plane has a
translation acting trivially: its lattice goes into the cyclic group of that circle. -/
theorem CuspCover.exists_translation_map_eq_one
    {G Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (C : CuspCover G κ)
    (hΔ : IsUniformizingGroup Δ Y) {q : UpperHalfSpace3 → Y} (hq : IsCoveringMap q)
    (hqs : Function.Surjective q) (hfib : ∀ p p', q p = q p' ↔ p ∈ MulAction.orbit Δ p')
    {F : UpperHalfSpace3 → UpperHalfSpace3} (hF : Continuous F) (ψ : G →* Δ)
    (he : ∀ (γ : G) x, F (γ • x) = ψ γ • F x) {f : Circle × ℂ → Y} (hf : IsEmbedding f) (k : κ)
    {T : ℝ} (hT : 0 < T) (hin : ∀ x, T < ((C.frame k)⁻¹ • x).height → q (F x) ∈ range f) :
    ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ ψ (C.translation k m n) = 1 := by
  have := hΔ.properlyDiscontinuous
  -- the lift of the circle times plane
  let c : C(ℝ × ℂ, Y) := ⟨fun x => f (Circle.exp x.1, x.2), hf.continuous.comp (by fun_prop)⟩
  obtain ⟨p₀, hp₀⟩ := hqs (c (0, 0))
  obtain ⟨Ψ, ⟨-, hΨ⟩, -⟩ := hq.existsUnique_continuousMap_lifts c (0, 0) p₀ hp₀
  have hqΨ : ∀ x, q (Ψ x) = c x := congrFun hΨ
  have hqδ : ∀ (δ : Δ) p, q (δ • p) = q p := fun δ p => (hfib _ _).2 ⟨δ, rfl⟩
  have hex : ∀ l : ℤ, ∃ δ : Δ, ∀ x : ℝ × ℂ, Ψ (x.1 + l * (2 * Real.pi), x.2) = δ • Ψ x := by
    intro l
    have hpq : ∀ x : ℝ × ℂ, q (Ψ (x.1 + l * (2 * Real.pi), x.2)) = q (Ψ x) := fun x => by
      rw [hqΨ, hqΨ]
      exact congrArg f (Prod.ext (Circle.exp_eq_exp.2 ⟨l, rfl⟩) rfl)
    obtain ⟨δ, hδ⟩ := (hfib _ _).1 (hpq (0, 0))
    exact ⟨δ, congrFun (hq.eq_of_comp_eq (g₁ := fun x : ℝ × ℂ =>
      Ψ (x.1 + l * (2 * Real.pi), x.2)) (g₂ := fun x => δ • Ψ x) (by fun_prop)
      ((continuous_const_smul δ).comp Ψ.continuous)
      (funext fun x => (hpq x).trans (hqδ δ _).symm) (0, 0) hδ.symm)⟩
  choose d hd using hex
  let θ : Multiplicative ℤ →* Δ := MonoidHom.mk' (fun l => d l.toAdd) fun l l' =>
    hΔ.eq_of_smul_eq (p := Ψ (0, 0)) (by
      rw [mul_smul, ← hd, ← hd, ← hd, toAdd_mul]
      congr 2
      push_cast
      ring)
  -- high parts of the cusp seen through that lift
  obtain ⟨e, her, hew⟩ := exists_horoballParametrisation (C.frame k) hT
  have hmem : ∀ p, q (F (e p)) ∈ range f := fun p => hin _ (her.subset (mem_range_self p))
  let g : C(ℂ × ℝ, Circle × ℂ) := ⟨fun p => hf.toHomeomorph.symm ⟨q (F (e p)), hmem p⟩,
    hf.toHomeomorph.symm.continuous.comp
      ((hq.continuous.comp (hF.comp e.continuous)).subtype_mk hmem)⟩
  have hg : ∀ p, f (g p) = q (F (e p)) := fun p =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨_, hmem p⟩)
  obtain ⟨s₀, hs₀⟩ := Circle.exp_surjective (g (0, 0)).1
  obtain ⟨s, ⟨-, hs⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (ContinuousMap.fst.comp g) (0, 0) s₀ hs₀
  let a : ℂ × ℝ → ℝ × ℂ := fun p => (s p, (g p).2)
  have hca : ∀ p, q (Ψ (a p)) = q (F (e p)) := fun p => by
    rw [hqΨ, ← hg]
    exact congrArg f (Prod.ext (congrFun hs p) rfl)
  obtain ⟨δ₀, hδ₀⟩ := (hfib _ _).1 (hca (0, 0)).symm
  have hFe : ∀ p, F (e p) = δ₀ • Ψ (a p) := congrFun (hq.eq_of_comp_eq
    (hF.comp e.continuous) ((continuous_const_smul δ₀).comp (Ψ.continuous.comp (by fun_prop)))
    (funext fun p => ((hqδ δ₀ _).trans (hca p)).symm) (0, 0) hδ₀.symm)
  let η : Multiplicative ℤ →* Δ := (MulAut.conj δ₀).toMonoidHom.comp θ
  have hψη : ∀ m n : ℤ, ∃ l : Multiplicative ℤ, ψ (C.translation k m n) = η l := by
    intro m n
    set p' : ℂ × ℝ := ((0 : ℂ) + (m * C.first k + n * C.second k), 0)
    have h1 : δ₀ • Ψ (a p') = ψ (C.translation k m n) • δ₀ • Ψ (a (0, 0)) := by
      rw [← hFe, ← hFe, ← he]
      exact congrArg F (hew (0, 0) _)
    have h2 : g p' = g (0, 0) := by
      refine hf.injective ?_
      rw [hg, hg, hFe, hFe, h1, hqδ, hqδ]
    have hexp : Circle.exp (s p') = Circle.exp (s (0, 0)) :=
      (congrFun hs p').trans ((congrArg Prod.fst h2).trans (congrFun hs (0, 0)).symm)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 hexp
    refine ⟨.ofAdd l, hΔ.eq_of_smul_eq (p := δ₀ • Ψ (a (0, 0))) ?_⟩
    show _ = (δ₀ * d l * δ₀⁻¹) • δ₀ • Ψ (a (0, 0))
    rw [← h1, mul_smul, mul_smul, inv_smul_smul, ← hd]
    exact congrArg (fun x => δ₀ • Ψ x) (Prod.ext hl (congrArg (fun z : Circle × ℂ => z.2) h2))
  obtain ⟨a₁, ha₁⟩ := hψη 1 0
  obtain ⟨a₂, ha₂⟩ := hψη 0 1
  have hmn : ∀ m n : ℤ, ψ (C.translation k m n) = η (a₁ ^ m * a₂ ^ n) := fun m n => by
    rw [C.translation_eq, map_mul, map_zpow, map_zpow, ha₁, ha₂, map_mul, map_zpow, map_zpow]
  by_cases h : a₁ = 1
  · exact ⟨1, 0, by simp, by rw [ha₁, h, map_one]⟩
  refine ⟨a₂.toAdd, -a₁.toAdd, fun hc => h ?_, ?_⟩
  · exact Multiplicative.toAdd.injective (by simpa using congrArg Prod.snd hc)
  · rw [hmn, show a₁ ^ a₂.toAdd * a₂ ^ (-a₁.toAdd) = 1 from Multiplicative.toAdd.injective (by
      simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]; ring), map_one]

/-- The inclusion of the complement of the cores of a tube family lifts to hyperbolic space, seen
from a cusp cover of the orientation-preserving elements. -/
theorem exists_coreFillingLift [Finite ι] [Nonempty ι] [Finite κ]
    {Γ Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (τ : ι → SolidTorus → Y) (hτ : IsTubeFamily τ)
    (Φ : X ≃ₜ ((⋃ i, tubeCore (τ i))ᶜ : Set Y))
    (hΓ : IsUniformizingGroup Γ X) (hΔ : IsUniformizingGroup Δ Y)
    (C : CuspCover (Γ ⊓ toIsometryEquiv.range : Subgroup _) κ) :
    ∃ (φ : (Γ ⊓ toIsometryEquiv.range : Subgroup _) →*
        (Δ ⊓ toIsometryEquiv.range : Subgroup _))
      (F₀ : UpperHalfSpace3 → UpperHalfSpace3) (U : Set κ),
      Function.Surjective φ ∧ IsLocalHomeomorph F₀ ∧
      (∀ γ x, F₀ (γ.1 x) = (φ γ).1 (F₀ x)) ∧
      (∀ x y, F₀ x = F₀ y → ∃ γ : (Γ ⊓ toIsometryEquiv.range : Subgroup _), γ.1 x = y) ∧
      Dense (Set.range F₀) ∧
      (∀ z ∉ Set.range F₀, ∀ T : ℝ,
        ∃ k, ∃ δ : (Δ ⊓ toIsometryEquiv.range : Subgroup _), k ∉ U ∧ ∃ V ∈ 𝓝 z,
          V ∩ Set.range F₀ ⊆ (fun x => δ.1 (F₀ x)) '' {x | T < ((C.frame k)⁻¹ • x).height}) ∧
      (∀ T : ℝ, ∃ K, IsCompact K ∧ ∀ z, ∃ δ : (Δ ⊓ toIsometryEquiv.range : Subgroup _),
        δ.1 z ∈ K ∨ ∃ k ∈ U, δ.1 z ∈ F₀ '' {x | T < ((C.frame k)⁻¹ • x).height}) ∧
      (Γ ≤ toIsometryEquiv.range ↔ Δ ≤ toIsometryEquiv.range) ∧
      ∃ k, ∃ m n : ℤ, (m, n) ≠ (0, 0) ∧ φ (C.translation k m n) = 1 := by
  have := hΓ.properlyDiscontinuous
  have := hΔ.properlyDiscontinuous
  obtain ⟨hom⟩ := hΔ.nonempty_homeomorph
  have : T2Space Y := hom.symm.t2Space
  -- cores, open tubes and boundary tori
  set O : Set Y := (⋃ i, tubeCore (τ i))ᶜ with hOdef
  have hτc := fun i => (hτ.isTube i).isEmbedding.continuous
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun i => (isCompact_range
    ((hτc i).comp (by unfold SolidTorus.core; fun_prop))).isClosed).isOpen_compl
  set N : ι → Set Y := fun i => τ i '' SolidTorus.openPart
  have hNo : ∀ i, IsOpen (N i) := fun i => by
    obtain ⟨f, hf, hτf⟩ := hτ.isTube i
    convert hf.isOpenMap _ (isOpen_univ.prod (isOpen_ball (x := (0 : ℂ)) (ε := 1))) using 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2), ⟨trivial, mem_ball_zero_iff.2 hp⟩, (hτf p).symm⟩
    · rintro _ ⟨⟨σ, u⟩, ⟨-, hu⟩, rfl⟩
      exact ⟨(σ, ⟨u, ball_subset_closedBall hu⟩), mem_ball_zero_iff.1 hu, hτf _⟩
  set P : Set Y := ⋃ i, range (τ i ∘ SolidTorus.boundaryMap)
  have hP : IsCompact P :=
    isCompact_iUnion fun i => isCompact_range ((hτc i).comp SolidTorus.continuous_boundaryMap)
  have hPO : P ⊆ O := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨p, rfl⟩ hc
    obtain ⟨j, σ, hσ⟩ := mem_iUnion.1 hc
    obtain rfl : j = i := by
      by_contra hj
      exact disjoint_left.1 (hτ.disjoint hj) ⟨_, hσ⟩ ⟨_, rfl⟩
    refine SolidTorus.boundaryMap_notMem_openPart p ?_
    rw [← (hτ.isTube j).isEmbedding.injective hσ]
    show ‖(0 : ℂ)‖ < 1
    simp
  set Tn : Set Y := ⋃ i, range (τ i)
  have hTn : IsCompact Tn := isCompact_iUnion fun i => isCompact_range (hτc i)
  have hTnN : ∀ y ∈ Tn, y ∉ P → y ∈ ⋃ i, N i := fun y hy hyP => by
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨i, p, lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2.2) fun h1 => ?_, rfl⟩
    exact hyP (mem_iUnion.2 ⟨i, (p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩), rfl⟩)
  have hNTn : (⋃ i, N i) ⊆ Tn := iUnion_mono fun i => image_subset_range _ _
  -- the two coverings and the lift
  obtain ⟨qX, hqX, hqXs, hfibX⟩ := hΓ.exists_isCoveringMap
  obtain ⟨q, hq, hsurj, hfib⟩ := hΔ.exists_isCoveringMap
  have hqloc := hq.isLocalHomeomorph
  set K : UpperHalfSpace3 → Y := fun x => (Φ (qX x) : Y) with hKdef
  have hKloc : IsLocalHomeomorph K := hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    (Φ.isLocalHomeomorph.comp hqX.isLocalHomeomorph)
  have hKO : ∀ x, K x ∈ O := fun x => (Φ (qX x)).2
  have hKr : O ⊆ range K := fun y hy => by
    obtain ⟨x, hx⟩ := hqXs (Φ.symm ⟨y, hy⟩)
    exact ⟨x, by simp [hKdef, hx]⟩
  have hKfib : ∀ x y, K x = K y → ∃ γ : Γ, γ • y = x := fun x y h =>
    (hfibX x y).1 (Φ.injective (Subtype.ext h))
  have hKγ : ∀ (γ : Γ) x, K (γ • x) = K x := fun γ x =>
    congrArg (fun p => (Φ p : Y)) ((hfibX _ _).2 ⟨γ, rfl⟩)
  have := UpperHalfSpace3.simplyConnectedSpace
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  have hqδ : ∀ (δ : Δ) p, q (δ • p) = q p := fun δ p => (hfib _ _).2 ⟨δ, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hsurj (K default)
  obtain ⟨F₀, ⟨-, hlift⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨K, hKloc.continuous⟩ default p₀ hp₀
  replace hlift : ∀ x, q (F₀ x) = K x := congrFun hlift
  have hloc : IsLocalHomeomorph F₀ := IsLocalHomeomorph.of_comp (g := q)
    (by rwa [show q ∘ F₀ = K from funext hlift]) hqloc F₀.continuous
  -- equivariance
  have hex : ∀ γ : Γ, ∃ δ : Δ, ∀ x, F₀ (γ • x) = δ • F₀ x := fun γ => by
    have hpq : ∀ x, q (F₀ (γ • x)) = q (F₀ x) := fun x => by rw [hlift, hlift, hKγ]
    obtain ⟨δ, hδ⟩ := (hfib _ _).1 (hpq default)
    exact ⟨δ, congrFun (hq.eq_of_comp_eq (F₀.continuous.comp (continuous_const_smul γ))
      ((continuous_const_smul δ).comp F₀.continuous)
      (funext fun x => (hpq x).trans (hqδ δ _).symm) default hδ.symm)⟩
  choose φ₀ hφ₀ using hex
  let ψ : Γ →* Δ := MonoidHom.mk' φ₀ fun γ γ' =>
    hΔ.eq_of_smul_eq (p := F₀ default) (by rw [← hφ₀, mul_smul, mul_smul, hφ₀, hφ₀])
  have hψ : ∀ (γ : Γ) x, F₀ (γ • x) = ψ γ • F₀ x := hφ₀
  have horient : ∀ γ : Γ, γ.1 ∈ toIsometryEquiv.range ↔ (ψ γ).1 ∈ toIsometryEquiv.range :=
    fun γ => mem_range_iff_of_semiconj hloc (hψ γ)
  let φ : (Γ ⊓ toIsometryEquiv.range : Subgroup _) →*
      (Δ ⊓ toIsometryEquiv.range : Subgroup _) := MonoidHom.mk'
    (fun γ => ⟨(ψ ⟨γ.1, γ.2.1⟩).1, (ψ ⟨γ.1, γ.2.1⟩).2, (horient ⟨γ.1, γ.2.1⟩).1 γ.2.2⟩)
    fun γ γ' => Subtype.ext (congrArg Subtype.val (map_mul ψ ⟨γ.1, γ.2.1⟩ ⟨γ'.1, γ'.2.1⟩) :)
  have hφ : ∀ γ x, F₀ (γ • x) = φ γ • F₀ x := fun γ x => hψ ⟨γ.1, γ.2.1⟩ x
  have hmeet : ∀ (δ δ' : Δ) x y, δ • F₀ x = δ' • F₀ y →
      ∃ γ : Γ, γ • x = y ∧ δ = δ' * ψ γ := fun δ δ' x y hxy => by
    obtain ⟨γ, hγ⟩ := hKfib y x (by rw [← hlift, ← hlift, ← hqδ δ', ← hxy, hqδ])
    exact ⟨γ, hγ, hΔ.eq_of_smul_eq (p := F₀ x) (by rw [hxy, ← hγ, hψ, mul_smul])⟩
  have hmeet' : ∀ (δ δ' : (Δ ⊓ toIsometryEquiv.range : Subgroup _)) x y,
      δ • F₀ x = δ' • F₀ y →
        ∃ γ : (Γ ⊓ toIsometryEquiv.range : Subgroup _), γ • x = y ∧ δ = δ' * φ γ := by
    intro δ δ' x y hxy
    obtain ⟨γ, hγ, hδ⟩ := hmeet ⟨δ.1, δ.2.1⟩ ⟨δ'.1, δ'.2.1⟩ x y hxy
    replace hδ : δ.1 = δ'.1 * (ψ γ).1 := congrArg Subtype.val hδ
    refine ⟨⟨γ.1, γ.2, (horient γ).2 ?_⟩, hγ, Subtype.ext hδ⟩
    rw [show (ψ γ).1 = δ'.1⁻¹ * δ.1 by rw [hδ, inv_mul_cancel_left]]
    exact mul_mem (inv_mem δ'.2.2) δ.2.2
  -- the image is everything off the lifted cores
  set Ω : Set UpperHalfSpace3 := q ⁻¹' O
  have hbox : ∀ z ∉ Ω, ∀ W ∈ 𝓝 z, ∃ V ⊆ W, IsOpen V ∧ z ∈ V ∧ IsPreconnected (V ∩ Ω) ∧
      z ∈ closure (V ∩ Ω) := fun z hz W hW => hτ.exists_coreBox hqloc (not_not.1 hz) hW
  have hΩc : IsPreconnected Ω := isPreconnected_of_exists_nhds
    fun z hz => by
      obtain ⟨V, -, hVo, hzV, hpc, hcl⟩ := hbox z hz univ univ_mem
      exact ⟨V, hVo.mem_nhds hzV, hpc, hcl⟩
  have hFΩ : ∀ x, F₀ x ∈ Ω := fun x => by rw [mem_preimage, hlift]; exact hKO x
  have hBo : IsOpen (range F₀) := hloc.isOpenMap.isOpen_range
  set Z : Set UpperHalfSpace3 :=
    ⋃ δ ∈ {δ : Δ | ∀ x, δ • F₀ x ∉ range F₀}, range fun x => δ • F₀ x
  have hZo : IsOpen Z := isOpen_biUnion fun δ _ =>
    ((Homeomorph.smul δ).isOpenMap.comp hloc.isOpenMap).isOpen_range
  have hcover : Ω ⊆ range F₀ ∪ Z := fun w hw => by
    obtain ⟨x, hx⟩ := hKr hw
    obtain ⟨δ, rfl⟩ := (hfib _ _).1 ((hlift x).trans hx).symm
    by_cases hδ : ∀ y, δ • F₀ y ∉ range F₀
    · exact .inr (mem_biUnion hδ ⟨x, rfl⟩)
    · simp only [not_forall, not_not] at hδ
      obtain ⟨y, y', hy⟩ := hδ
      obtain ⟨γ, -, rfl⟩ := hmeet δ 1 y y' (by rw [one_smul, hy])
      exact .inl ⟨γ • x, by rw [one_mul, hψ]⟩
  have hrange : range F₀ = Ω := by
    refine Subset.antisymm (range_subset_iff.2 hFΩ) fun w hw => ?_
    by_contra hwB
    obtain ⟨v, -, hv, hv'⟩ := hΩc (range F₀) Z hBo hZo hcover
      ⟨F₀ default, hFΩ _, mem_range_self _⟩ ⟨w, hw, (hcover hw).resolve_left hwB⟩
    obtain ⟨δ, hδ, x, rfl⟩ := mem_iUnion₂.1 hv'
    exact hδ x hv
  -- a height above which the cusps avoid the boundary tori
  obtain ⟨L₀, hL₀, hPL⟩ :=
    exists_isCompact_subset_image hKloc.isOpenMap hP (hPO.trans hKr)
  obtain ⟨L₀', hL₀', hLL⟩ := exists_isCompact_inf_range Γ hL₀
  choose B hB using fun k => C.exists_height_le k hL₀'
  obtain ⟨Smax, hSmax⟩ := (Set.finite_range fun k => max (C.height k) (B k)).bddAbove
  set T₀ := max 1 Smax
  have hT₀ : ∀ k, C.height k ≤ T₀ ∧ B k ≤ T₀ := fun k =>
    ⟨(le_max_left _ _).trans ((hSmax (mem_range_self k)).trans (le_max_right _ _)),
      (le_max_right _ _).trans ((hSmax (mem_range_self k)).trans (le_max_right _ _))⟩
  set high : κ → ℝ → Set UpperHalfSpace3 := fun k T => {x | T < ((C.frame k)⁻¹ • x).height}
  have hhighP : ∀ k, ∀ x ∈ high k T₀, K x ∉ P := fun k x hx hxP => by
    obtain ⟨y, hy, hyx⟩ := hPL hxP
    obtain ⟨γ, hγ⟩ := hKfib y x hyx
    obtain ⟨δ, hδ⟩ := hLL x γ (show γ • x ∈ L₀ from hγ ▸ hy)
    refine ((hB k δ⁻¹ _ hδ).trans (hT₀ k).2).not_gt ?_
    show T₀ < ((C.frame k)⁻¹ • δ⁻¹ • δ • x).height
    rwa [inv_smul_smul]
  have hhighc : ∀ k, IsPreconnected (high k T₀) := fun k => by
    obtain ⟨e, he, -⟩ := exists_horoballParametrisation (C.frame k)
      (one_pos.trans_le (le_max_left 1 Smax) : 0 < T₀)
    show IsPreconnected {x : UpperHalfSpace3 | T₀ < ((C.frame k)⁻¹ • x).height}
    rw [← he]
    exact isPreconnected_range e.continuous
  set U : Set κ := {k | ∀ x ∈ high k T₀, K x ∉ Tn}
  have hdich : ∀ k ∉ U, ∃ i, ∀ x ∈ high k T₀, K x ∈ N i := fun k hk => by
    simp only [U, mem_ofPred_eq, not_forall, not_not] at hk
    obtain ⟨x₀, hx₀, hx₀T⟩ := hk
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hTnN _ hx₀T (hhighP k x₀ hx₀))
    refine ⟨i, fun x hx => ((hhighc k).subset_left_of_subset_union
      ((hNo i).preimage hKloc.continuous)
      ((hTn.isClosed.isOpen_compl.union (isOpen_biUnion fun j (_ : j ≠ i) => hNo j)).preimage
        hKloc.continuous) ?_ (fun y hy => ?_) ⟨x₀, hx₀, hi⟩) hx⟩
    · refine Disjoint.preimage _ (disjoint_left.2 ?_)
      rintro y hy (hy' | hy')
      · exact hy' (hNTn (mem_iUnion.2 ⟨i, hy⟩))
      · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hy'
        exact disjoint_left.1 (hτ.disjoint hj) (image_subset_range _ _ hj')
          (image_subset_range _ _ hy)
    · by_cases hyT : K y ∈ Tn
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hTnN _ hyT (hhighP k y hy))
        by_cases hji : j = i
        · exact .inl (hji ▸ hj)
        · exact .inr (.inr (mem_biUnion hji hj))
      · exact .inr (.inl hyT)
  -- near a lifted core
  have hcore : ∀ z ∉ range F₀, ∀ T : ℝ,
      ∃ k, ∃ δ : (Δ ⊓ toIsometryEquiv.range : Subgroup _), k ∉ U ∧ ∃ V ∈ 𝓝 z,
        V ∩ range F₀ ⊆ (fun x => δ.1 (F₀ x)) '' high k T := by
    intro z hz T
    rw [hrange] at hz
    set T' := max T T₀
    obtain ⟨Q, hQ, hQcov⟩ := C.exists_isCompact_or_high T'
    set W : Set UpperHalfSpace3 := q ⁻¹' ((⋃ i, N i) ∩ (K '' Q)ᶜ)
    have hW : W ∈ 𝓝 z := by
      refine (((isOpen_iUnion hNo).inter (hQ.image hKloc.continuous).isClosed.isOpen_compl).preimage
        hqloc.continuous).mem_nhds ⟨?_, ?_⟩
      · obtain ⟨i, σ, hσ⟩ := mem_iUnion.1 (not_not.1 hz)
        exact mem_iUnion.2 ⟨i, _, show ‖(0 : ℂ)‖ < 1 by simp, hσ⟩
      · rintro ⟨x, -, hx⟩
        exact hz (show q z ∈ O from hx ▸ hKO x)
    obtain ⟨V, hVW, hVo, hzV, hpc, hcl⟩ := hbox z hz W hW
    let S : κ × (Δ ⊓ toIsometryEquiv.range : Subgroup _) → Set UpperHalfSpace3 :=
      fun kδ => (fun x => kδ.2 • F₀ x) '' high kδ.1 T'
    have hSo : ∀ kδ, IsOpen (S kδ) := fun kδ =>
      ((Homeomorph.smul kδ.2).isOpenMap.comp hloc.isOpenMap) _
        (isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _)))
    have hSeq : ∀ a b, ¬Disjoint (S a) (S b) → S a ⊆ S b := by
      rintro ⟨k, δ⟩ ⟨k', δ'⟩ hnd
      obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩ := not_disjoint_iff.1 hnd
      obtain ⟨γ, rfl, rfl⟩ := hmeet' δ δ' x y hxy.symm
      obtain ⟨rfl, m, n, hmn⟩ := C.eq_of_mem k k' γ x
        (((hT₀ k).1.trans (le_max_right T T₀)).trans_lt hx)
        (((hT₀ k').1.trans (le_max_right T T₀)).trans_lt hy)
      obtain rfl : γ = C.translation k m n := Subtype.ext hmn
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨C.translation k m n • u,
        show T' < _ by rw [C.height_translation_smul]; exact hu, ?_⟩
      show δ' • F₀ _ = _
      rw [hφ]
      exact (mul_smul _ _ _).symm
    have hScov : ∀ w ∈ V ∩ Ω, ∃ a, w ∈ S a := fun w hw => by
      obtain ⟨x, rfl⟩ := hrange.symm.subset hw.2
      obtain ⟨γ, hγ | ⟨k, hk⟩⟩ := hQcov x
      · exfalso
        refine (hVW hw.1).2 ⟨γ • x, hγ, ?_⟩
        rw [hlift]
        exact hKγ ⟨γ.1, γ.2.1⟩ x
      · refine ⟨(k, (φ γ)⁻¹), γ • x, hk, ?_⟩
        show (φ γ)⁻¹ • F₀ (γ • x) = F₀ x
        rw [hφ, inv_smul_smul]
    obtain ⟨w₀, hw₀⟩ := closure_nonempty_iff.1 ⟨z, hcl⟩
    obtain ⟨⟨k, δ⟩, hkδ⟩ := hScov w₀ hw₀
    refine ⟨k, δ, fun hkU => ?_, V, hVo.mem_nhds hzV, Subset.trans ?_
      (image_mono fun x (hx : T' < _) => (le_max_left _ _).trans_lt hx)⟩
    · obtain ⟨x, hx, rfl⟩ := hkδ
      refine hkU x ((le_max_right T T₀).trans_lt (show T' < _ from hx) :) (hNTn ?_)
      rw [← hlift, ← hqδ ⟨δ.1, δ.2.1⟩ (F₀ x)]
      exact (hVW hw₀.1).1
    rw [hrange]
    show V ∩ Ω ⊆ S (k, δ)
    refine hpc.subset_left_of_subset_union (hSo _)
      (isOpen_biUnion fun a (_ : Disjoint (S a) (S (k, δ))) => hSo a) ?_ (fun w hw => ?_)
      ⟨w₀, hw₀, hkδ⟩
    · exact disjoint_iUnion₂_right.2 fun a ha => Disjoint.symm ha
    · obtain ⟨a, ha⟩ := hScov w hw
      by_cases hd : Disjoint (S a) (S (k, δ))
      · exact .inr (mem_biUnion hd ha)
      · exact .inl (hSeq a _ hd ha)
  have hψs : Function.Surjective ψ := fun δ => by
    obtain ⟨y, hy⟩ := hrange.symm.subset
      (show δ • F₀ default ∈ Ω by rw [mem_preimage, hqδ]; exact hFΩ default)
    obtain ⟨γ, -, hγ⟩ := hmeet δ 1 default y (by rw [one_smul, hy])
    exact ⟨γ, by rw [hγ, one_mul]⟩
  refine ⟨φ, F₀, U, fun δ => ?_, hloc, fun γ x => hφ γ x, fun x y hxy => ?_, ?_, hcore,
    fun T => ?_, ⟨fun h δ hδ => ?_, fun h γ hγ => ?_⟩, ?_⟩
  · obtain ⟨γ, hγ⟩ := hψs ⟨δ.1, δ.2.1⟩
    refine ⟨⟨γ.1, γ.2, (horient γ).2 ?_⟩, Subtype.ext (congrArg Subtype.val hγ :)⟩
    rw [hγ]
    exact δ.2.2
  · obtain ⟨γ, hγ, -⟩ := hmeet' 1 1 x y (by rw [hxy])
    exact ⟨γ, hγ⟩
  · rw [hrange]
    intro z
    by_cases hz : z ∈ Ω
    · exact subset_closure hz
    · obtain ⟨V, -, -, -, -, hcl⟩ := hbox z hz univ univ_mem
      exact closure_mono inter_subset_right hcl
  -- a compact set modulo the target group
  · obtain ⟨L₁, hL₁, hTL⟩ :=
      exists_isCompact_subset_image hqloc.isOpenMap hTn fun y _ => hsurj y
    obtain ⟨L₁', hL₁', hLL₁⟩ := exists_isCompact_inf_range Δ hL₁
    obtain ⟨Q, hQ, hQcov⟩ := C.exists_isCompact_or_high (max T T₀)
    refine ⟨L₁' ∪ F₀ '' Q, hL₁'.union (hQ.image F₀.continuous), fun z => ?_⟩
    by_cases hz : q z ∈ Tn
    · obtain ⟨w, hw, hwz⟩ := hTL hz
      obtain ⟨δ₁, hδ₁⟩ := (hfib w z).1 hwz
      obtain ⟨δ, hδ⟩ := hLL₁ z δ₁ (show δ₁ • z ∈ L₁ by rwa [show δ₁ • z = w from hδ₁])
      exact ⟨δ, .inl (.inl hδ)⟩
    have hzΩ : z ∈ Ω := fun h => hz (by
      obtain ⟨i, σ, hσ⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, _, hσ⟩)
    obtain ⟨x, rfl⟩ := hrange.symm.subset hzΩ
    obtain ⟨γ, hγ | ⟨k, hk⟩⟩ := hQcov x
    · exact ⟨φ γ, .inl (.inr ⟨γ • x, hγ, hφ γ x⟩)⟩
    refine ⟨φ γ, .inr ⟨k, ?_, γ • x, (le_max_left _ _).trans_lt hk, hφ γ x⟩⟩
    by_contra hkU
    obtain ⟨i, hi⟩ := hdich k hkU
    refine hz ?_
    rw [hlift, ← hKγ ⟨γ.1, γ.2.1⟩]
    exact hNTn (mem_iUnion.2 ⟨i, hi _ ((le_max_right _ _).trans_lt hk)⟩)
  · obtain ⟨γ, hγ⟩ := hψs ⟨δ, hδ⟩
    have h1 := (horient γ).1 (h γ.2)
    rwa [hγ] at h1
  · exact (horient ⟨γ, hγ⟩).2 (h (ψ ⟨γ, hγ⟩).2)
  -- a translation in the kernel
  obtain ⟨y, hy⟩ : ∃ y, y ∈ tubeCore (τ (Classical.arbitrary ι)) := ⟨_, 1, rfl⟩
  obtain ⟨z, rfl⟩ := hsurj y
  obtain ⟨k, -, hkU, -⟩ := hcore z (hrange ▸ fun h => h (mem_iUnion.2 ⟨_, hy⟩)) 0
  obtain ⟨i, hi⟩ := hdich k hkU
  obtain ⟨f, hf, hτf⟩ := hτ.isTube i
  obtain ⟨m, n, hmn, h1⟩ := C.exists_translation_map_eq_one hΔ hq hsurj hfib F₀.continuous
    (ψ.comp (Subgroup.inclusion inf_le_left)) (fun γ x => hψ ⟨γ.1, γ.2.1⟩ x) hf.isEmbedding k
    (one_pos.trans_le (le_max_left 1 Smax) : 0 < T₀) (fun x hx => by
      obtain ⟨p, -, hp⟩ := hi x hx
      exact ⟨(p.1, p.2), by rw [hlift, ← hp, hτf]⟩)
  exact ⟨k, m, n, hmn, Subtype.ext (congrArg Subtype.val h1 :)⟩

end Canon

end
