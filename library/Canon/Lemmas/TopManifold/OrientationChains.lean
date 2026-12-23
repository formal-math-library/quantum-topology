import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# Orientations on chains from orientations by local classes

A locally consistent family of generators of the local homology of a manifold without boundary is
an orientation on chains: a chain represents it at a point when its class there is the member of
the family.  In particular the interior of an oriented manifold is oriented on chains.

## Main results

* `AlgebraicTopology.exists_isOrientation_of_isLocallyConsistent`
* `TopManifold.Orientation.exists_isOrientation`
-/

open CategoryTheory Set Topology Filter

noncomputable section

namespace AlgebraicTopology

variable {M : Type} [TopologicalSpace M] [T2Space M] {d : ℕ}

omit [T2Space M] in
/-- A chain homologous to a cycle modulo a subset is a cycle modulo it. -/
private theorem boundary_mem_of_homologousRel {X : Type} [TopologicalSpace X] {S : Set X}
    {k : ℕ} {z z' : singularChain X k}
    (hz : singularChainBoundary X k z ∈ singularChainsIn X S (k - 1))
    (h : HomologousRel S z z') :
    singularChainBoundary X k z' ∈ singularChainsIn X S (k - 1) := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h0 : singularChainBoundary X k (singularChainBoundary X (k + 1) w) = 0 := by
    cases k with
    | zero => rfl
    | succ m => exact singularChainBoundary_singularChainBoundary m w
  rw [hw, map_sub, map_sub, sub_sub, sub_eq_zero] at h0
  rw [h0]
  exact Submodule.add_mem _ hz (singularChainBoundary_mem_singularChainsIn hu)

omit [T2Space M] in
/-- A chain whose class generates the homology modulo a subset differs by a unit from a chain
none of whose non-trivial multiples is null there. -/
private theorem eq_one_or_neg_one_of_span {X : Type} [TopologicalSpace X] {S : Set X} {d : ℕ}
    {z₀ z₁ : singularChain X (d + 1)}
    (hz₀ : singularChainBoundary X (d + 1) z₀ ∈ singularChainsIn X S d)
    (hz₁ : singularChainBoundary X (d + 1) z₁ ∈ singularChainsIn X S d)
    (hgen : Submodule.span ℤ {relChainClass S (d + 1) z₀} = ⊤) {m : ℤ}
    (hm : HomologousRel S z₀ (m • z₁))
    (hinj : ∀ {k : ℤ}, HomologousRel S (k • z₁) 0 → k = 0) : m = 1 ∨ m = -1 := by
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1
    (hgen.symm ▸ Submodule.mem_top : relChainClass S (d + 1) z₁ ∈
      Submodule.span ℤ {relChainClass S (d + 1) z₀})
  have hb : singularChainBoundary X (d + 1) (k • z₀) ∈ singularChainsIn X S d := by
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ hz₀
  have hk' : relChainClass S (d + 1) (k • z₀) = relChainClass S (d + 1) z₁ :=
    ((relChainClass_zsmul (n := d + 1) hz₀ k).trans (int_smul_eq_zsmul _ k _).symm).trans hk
  have h₁ := (homologousRel_of_relChainClass_eq hb hz₁ hk').symm.trans (hm.zsmul k)
  rw [smul_smul] at h₁
  obtain ⟨w, u, hu, hw⟩ := h₁
  have h' : k * m - 1 = 0 := hinj ⟨-w, -u, Submodule.neg_mem _ hu, by
    rw [map_neg, hw, sub_smul, one_smul]
    abel⟩
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by linarith : m * k = 1)

/-- **A locally consistent family of local generators is an orientation on chains.** -/
theorem exists_isOrientation_of_isLocallyConsistent
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (d + 1))),
      x ∈ e.source)
    {μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) (d + 1)}
    (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hμ : IsLocallyConsistent ℤ (d + 1) μ) :
    ∃ O : singularChain M (d + 1) → M → Prop, IsOrientation O ∧
      ∀ z x, O z x ↔ singularChainBoundary M (d + 1) z ∈ singularChainsIn M {x}ᶜ d ∧
        relChainClass {x}ᶜ (d + 1) z = μ x := by
  refine ⟨_, fun x => ?_, fun z x => Iff.rfl⟩
  obtain ⟨U, hUo, hxU, μU, hμU⟩ := hμ x
  obtain ⟨z₀, hz₀, hz₀U⟩ := exists_relChainClass_eq Uᶜ d μU
  have hbd : ∀ {y}, y ∈ U →
      singularChainBoundary M (d + 1) z₀ ∈ singularChainsIn M {y}ᶜ d := fun hy =>
    singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ hz₀
  have hclass : ∀ {y}, y ∈ U → relChainClass {y}ᶜ (d + 1) z₀ = μ y := fun {y} hy =>
    (restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hy) hz₀).symm.trans
      ((congrArg (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) (d + 1)).hom hz₀U).trans
        (hμU y hy))
  -- the orientation of a chart at `x` differs from the family by a sign
  obtain ⟨e, hxe⟩ := hchart x
  obtain ⟨N, hN, hNe, z₁, hz₁, hz₁N⟩ := exists_nhds_isOrientationCycleAt_of_eqOn
    (π := ⇑e) hxe fun _ _ => rfl
  have hx₁ := (hz₁N x (mem_of_mem_nhds hN)).1
  obtain ⟨m, hm⟩ := hx₁.exists_homologousRel_zsmul (Nat.succ_ne_zero d) z₀ (hbd hxU)
  have hb₁ : singularChainBoundary M (d + 1) z₁ ∈ singularChainsIn M {x}ᶜ d :=
    singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 (mem_of_mem_nhds hN))) _ hz₁
  have hgen' : Submodule.span ℤ {relChainClass {x}ᶜ (d + 1) z₀} = ⊤ :=
    (congrArg (fun a : homologyAlong ℤ ({x} : Set M) (d + 1) => Submodule.span ℤ {a})
      (hclass hxU)).trans (hgen x)
  have hunit := eq_one_or_neg_one_of_span (hbd hxU) hb₁ hgen' hm
    (fun h => hx₁.eq_zero_of_homologousRel_zsmul (Nat.succ_ne_zero d) h)
  obtain ⟨e', hxe', hz₀x⟩ : ∃ e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (d + 1))),
      x ∈ e'.source ∧ IsOrientationCycleAt (⇑e') z₀ x := by
    rcases hunit with h | h
    · refine ⟨e, hxe, hx₁.of_homologousRel ?_⟩
      rw [h, one_smul] at hm
      exact hm.symm
    · obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg (Nat.succ_ne_zero d)
      refine ⟨e.transHomeomorph R.toHomeomorph, hxe,
        (isOrientationCycleAt_transHomeomorph_iff_neg hRR hdet hxe z₀).2
          (hx₁.of_homologousRel ?_)⟩
      rw [h, neg_smul, one_smul] at hm
      have h' := (hm.zsmul (-1)).symm
      rw [neg_smul, neg_smul, one_smul, one_smul, neg_neg] at h'
      exact h'
  obtain ⟨N', hN', hN'e, z₂, -, hz₂⟩ := exists_nhds_isOrientationCycleAt_of_eqOn
    (π := ⇑e') hxe' fun _ _ => rfl
  have hV : {y | y ∈ U ∧ y ∈ N' ∧ HomologousRel {y}ᶜ z₂ z₀} ∈ 𝓝 x := by
    filter_upwards [hUo.mem_nhds hxU, hN',
      (isOpen_setOf_homologousRel_compl_singleton z₂ z₀).mem_nhds
        ((hz₂ x (mem_of_mem_nhds hN')).1.homologousRel hz₀x)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨V, hV', hVo, hxV⟩ := eventually_nhds_iff.1 hV
  refine ⟨e'.restr V, ⟨hxe', by rwa [hVo.interior_eq]⟩, fun y hy z => ?_⟩
  obtain ⟨hye, hyV⟩ : y ∈ e'.source ∧ y ∈ V := ⟨hy.1, interior_subset hy.2⟩
  obtain ⟨hyU, hyN, hy₀⟩ := hV' y hyV
  have hy₁ : IsOrientationCycleAt (⇑e') z₀ y := (hz₂ y hyN).1.of_homologousRel hy₀
  constructor
  · rintro ⟨hbz, hcz⟩
    exact hy₁.of_homologousRel
      (homologousRel_of_relChainClass_eq (hbd hyU) hbz ((hclass hyU).trans hcz.symm))
  · intro hz
    have hz' : IsOrientationCycleAt (⇑e') z y := hz
    exact ⟨boundary_mem_of_homologousRel (k := d + 1) (hbd hyU) (hy₁.homologousRel hz'),
      (relChainClass_eq_of_homologousRel (n := d + 1) (hbd hyU)
        (hy₁.homologousRel hz')).symm.trans (hclass hyU)⟩

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

/-- The interior of an oriented manifold of positive dimension is oriented on chains, by the
chains whose classes are the local orientations. -/
theorem Orientation.exists_isOrientation {X : Type} [TopologicalSpace X] [T2Space X] {d : ℕ}
    (hX : IsTopologicalManifold (d + 1) X) (o : Orientation (d + 1) X) :
    ∃ O : singularChain ↥(manifoldInterior (d + 1) X) (d + 1) →
        ↥(manifoldInterior (d + 1) X) → Prop,
      IsOrientation O ∧ ∀ z x, O z x ↔
        singularChainBoundary _ (d + 1) z ∈
            singularChainsIn ↥(manifoldInterior (d + 1) X) {x}ᶜ d ∧
          relChainClass {x}ᶜ (d + 1) z = (o.toFun x).val :=
  exists_isOrientation_of_isLocallyConsistent hX.exists_chart_manifoldInterior
    (fun x => (o.toFun x).span_eq_top) fun x => by
    obtain ⟨Φ, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
    exact ⟨Φ.symm '' Metric.ball (Φ x) r,
      Φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
      ⟨Φ x, Metric.mem_ball_self hr, Φ.left_inv hx⟩, μB, hμB⟩

end TopManifold
