/-
The equality of the intersection numbers of psi classes on the spaces of types (1,2) and (1,1).
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSquare
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.IntegralUnique
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Comparison
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Counts
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Homotopy
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.TestCycles
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Transfer
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality

/-!
# The numbers `∫ ψ₂²` and `∫ ψ₁`

Forgetting the first point pulls the cotangent class back up to a multiple of the section at the
point, and the class `ψ₂` restricts to zero on that section.  So on the Deligne–Mumford spaces
`∫ ψ₂²` over `M(1, 2)` is `∫ ψ₁` over `M(1, 1)`.

Route: small discs at tori with generic moduli test the classes of the sections, whose pull-back
along forgetting differs by the classes on the curves with all marks on a sphere.

## Main results

* `exists_pullback_sectionSnd_eq`, `pullback_sectionFst_sectionSnd_eq_zero`: the two classes.
* `integral_psiClass_sq_eq_of_isDeligneMumford`: the equality of the numbers.
-/

open AlgebraicTopology Filter Topology Set Metric Function ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

/-- **A chart with nodal hyperplanes has the classes of nodal curves in hyperplanes.** -/
theorem HasNodalHyperplanes.inHyperplanes {g n d : ℕ}
    {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} (h : HasNodalHyperplanes c)
    {S : Set (StableNodalCurve.Moduli g n)}
    (hS : ∀ C : StableNodalCurve g n, StableNodalCurve.Moduli.mk C ∈ S → C.nodes ≠ 0) :
    c.InHyperplanes S := by
  obtain ⟨e, L, he, hL, hsmooth⟩ := h
  refine ⟨L.card, fun i => (L.equivFin.symm i).1, e, he, fun i => hL _ (L.equivFin.symm i).2,
    fun v hv hvS => ?_⟩
  by_contra! hne
  obtain ⟨C, hC⟩ := exists_mk_eq (c.toFun v)
  refine hS C (hC ▸ hvS) (hsmooth v hv (fun l hl => ?_) C hC)
  simpa using hne (L.equivFin ⟨l, hl⟩)

/-- The integral of Deligne–Mumford data, carried to the space of stable curves, is that of an
atlas of charts which lift families. -/
theorem integral_comp_pullback_eq {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    {g n : ℕ} (hs : 2 < 2 * g + n) (hd : 3 * g + n - 3 ≠ 0)
    (e : M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (he : ∀ φ B, StableNodalCurve.IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ B →
      CountsPoint (fun b => e.symm (φ b)) (B ⟨0, by simp⟩).automorphismCount (M.integral g n))
    {weight : StableNodalCurve.Moduli g n → ℕ}
    {chart : StableNodalCurve.Moduli g n →
      OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n)}
    [T2Space (StableNodalCurve.Moduli g n)] [CompactSpace (StableNodalCurve.Moduli g n)]
    (h : IsOrbifoldAtlas weight chart)
    (hweight : ∀ C : StableNodalCurve g n, C.nodes = 0 → weight (.mk C) = C.automorphismCount)
    (hlift : ∀ x, LiftsFamilies (chart x)) :
    (M.integral g n).comp (ComplexCohomology.pullback ⟨e, e.continuous⟩).toLinearMap =
      h.integral := by
  refine integral_eq_of_countsPoint hd h hweight (h.exists_lift hlift)
    (fun C => (exists_orbifoldChart hs C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩) (fun k a hk => ?_)
    fun φ B hφ => CountsPoint.map_homeomorph e (he φ B hφ)
  obtain ⟨_, -, -, -, -, -, hint, -⟩ := hM
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  exact (congrArg (M.integral g n) (singularCohomologyRingMap_of ℂ _ k a)).trans
    ((hint g n hs).1 k _ hk)

variable [T2Space (StableNodalCurve.Moduli 1 1)] [CompactSpace (StableNodalCurve.Moduli 1 1)]
  [T2Space (StableNodalCurve.Moduli 1 2)] [CompactSpace (StableNodalCurve.Moduli 1 2)]
  [T2Space (StableNodalCurve.Moduli 1 3)] [CompactSpace (StableNodalCurve.Moduli 1 3)]
  {B : StableNodalCurve 0 3}
  {wX : StableNodalCurve.Moduli 1 1 → ℕ}
  {cX : StableNodalCurve.Moduli 1 1 → OrbifoldChart 1 (StableNodalCurve.Moduli 1 1)}
  {wY : StableNodalCurve.Moduli 1 2 → ℕ}
  {cY : StableNodalCurve.Moduli 1 2 → OrbifoldChart 2 (StableNodalCurve.Moduli 1 2)}
  {wW : StableNodalCurve.Moduli 1 3 → ℕ}
  {cW : StableNodalCurve.Moduli 1 3 → OrbifoldChart 3 (StableNodalCurve.Moduli 1 3)}

/-- **The comparison of the classes of the two sections** along forgetting the first point. -/
theorem exists_pullback_sectionSnd_eq (hX : IsOrbifoldAtlas wX cX)
    (hwX : ∀ C : StableNodalCurve 1 1, C.nodes = 0 → wX (.mk C) = C.automorphismCount)
    (hlX : ∀ x, LiftsFamilies (cX x))
    (hY : IsOrbifoldAtlas wY cY)
    (hwY : ∀ C : StableNodalCurve 1 2, C.nodes = 0 → wY (.mk C) = C.automorphismCount)
    (hlY : ∀ y, LiftsFamilies (cY y) ∧ HasNodalHyperplanes (cY y))
    (hW : IsOrbifoldAtlas wW cW)
    (hwW : ∀ C : StableNodalCurve 1 3, C.nodes = 0 → wW (.mk C) = C.automorphismCount)
    (hlW : ∀ w, LiftsFamilies (cW w) ∧ HasNodalHyperplanes (cW w))
    {c : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 2) ℂ 2}
    (hc : IsPushforward (sectionFst B) hX.integral hY.integral 1 (ComplexCohomology.of 2 c))
    {c₂ : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 3) ℂ 2}
    (hc₂ : IsPushforward (sectionSnd B) hY.integral hW.integral 1 (ComplexCohomology.of 2 c₂)) :
    ∃ k : ℂ, -ComplexCohomology.pullback (sectionSnd B) (ComplexCohomology.of 2 c₂) =
      ComplexCohomology.pullback forgetFst
        (-ComplexCohomology.pullback (sectionFst B) (ComplexCohomology.of 2 c)) +
        k • ComplexCohomology.of 2 c := by
  have := compactSpace_moduli 0 4
  obtain ⟨α, hαp, hα'⟩ :=
    exists_triangle_mem (1 : ℂ) (isOpen_ball (x := (0 : ℂ))) (mem_ball_self (one_pos (α := ℝ)))
  have hα : ∀ i, ‖α i‖ < 1 := fun i => mem_ball_zero_iff.1 (by simpa using hα' i)
  have hY₂ : ∀ {τ : ℂ}, 0 < τ.im → IsGenericModulus τ → ∀ {O : Set (StableNodalCurve.Moduli 1 2)},
      IsOpen O → collision₂ B ![0, τ] ∈ O → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∃ σ,
      IsDisc (fun z => collision₂ B ![(r : ℝ) * z, τ]) α σ ∧
      Finsupp.single σ 1 ∈ singularChainsIn _ O 2 ∧
      singularChainBoundary _ 2 (Finsupp.single σ 1) ∈
        singularChainsIn _ (O \ range (sectionFst B)) 1 ∧
      ∀ T : singularCocyclesB ℂ (StableNodalCurve.Moduli 1 2) ℂ 2, Submodule.Quotient.mk T = c →
        IsRelCocycleOn (range (sectionFst B)) univ T.1 → T.1 σ = 1 := fun {τ} hτ hgen {O} hO hmem =>
    eventually_value_collision₂ hX hY hc hτ (countsPoint_torusClass_one hX hwX hlX hτ hgen)
      ((countsPoint_collision_two B hY hwY (fun y => (hlY y).1) hτ hgen
        ((eventually_isGood₂ hτ).mono fun _ h => h.1)).mono fun _ h => h.2.2) hαp hα hO hmem
  -- the disc of reference
  obtain ⟨τ₁, hgen₁, hτ₁⟩ := dense_isGenericModulus.exists_mem_open
    (isOpen_lt continuous_const Complex.continuous_im)
    ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  obtain ⟨ρ₁, hρ₁, hval₁⟩ := exists_value_collision_eq (B := B) hτ₁ hτ₁ hαp hα
  obtain ⟨r₁, hr₁, σ₁, hσ₁, -⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hρ₁)
      (hY₂ hτ₁ hgen₁ isOpen_univ (mem_univ _))).exists
  refine exists_eq_pullback_add_smul_of_testCycles hY hW (π := forgetFstThree)
    (s := sectionFst B) (s2 := sectionSnd B) (ContinuousMap.ext forgetFstThree_sectionSnd) hc hc₂
    rfl rfl
    (Tset := range (glueSepMap (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 3) (Nat.add_zero 1)
      (Nat.zero_add 3)))
    (isCompact_range (map_continuous _)).isClosed
    (fun w hw => mem_range_of_forgetClass_mem_range_section (by norm_num) B hw)
    (fun y hy => mem_range_section_of_mem_range_tail B hy)
    (fun y => (hlY y).2.inHyperplanes fun C ⟨x, hx⟩ => nodes_ne_zero_of_mk_eq_sectionFst hx.symm)
    (fun w _ => (hlW w).2.inHyperplanes fun C ⟨y, hy⟩ =>
      nodes_ne_zero_of_mk_eq_sectionSnd hy.symm)
    (Finsupp.single σ₁ 1)
    (G2 := sectionFst B '' {x | ∃ τ : ℂ, 0 < τ.im ∧ IsGenericModulus τ ∧ torusClass τ ![0] = x})
    ((sectionFst B).continuous.range_subset_closure_image_dense dense_torusClass_one) ?_
    (G3 := sectionSnd B '' {y | ∃ τ u : ℂ, 0 < τ.im ∧ IsGenericModulus τ ∧ IsRigidPoint τ u ∧
      torusClass τ ![u, 0] = y})
    (sdiff_subset.trans
      ((sectionSnd B).continuous.range_subset_closure_image_dense dense_torusClass_two)) ?_
  · rintro _ ⟨_, ⟨τ, hτ, hgen, rfl⟩, rfl⟩ O hO hmem
    obtain ⟨ρ, hρ, hval⟩ := exists_value_collision_eq (B := B) hτ hτ₁ hαp hα
    obtain ⟨r, ⟨hr, hr'⟩, ⟨σ, hσ, hz, hdz, hT⟩, σ', hσ', -⟩ :=
      ((Filter.Eventually.and (Ioo_mem_nhdsGT hρ) (Ioo_mem_nhdsGT hρ₁)).and
        ((hY₂ hτ hgen hO (by simpa [collision₂] using hmem)).and
          (hY₂ hτ₁ hgen₁ isOpen_univ (mem_univ _)))).exists
    refine ⟨Finsupp.single σ 1, hz, hdz, fun T hTc hTrel => ?_, fun e he => ?_⟩
    · rw [Finsupp.linearCombination_single, one_smul]
      exact hT T hTc hTrel
    · rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
        hval r hr r hr σ σ' hσ hσ' e he, hval₁ r hr' r₁ hr₁ σ' σ₁ hσ' hσ₁ e he]
  · rintro _ ⟨_, ⟨τ, u, hτ, hgen, hu, rfl⟩, rfl⟩ O hO hmem
    obtain ⟨σ, h⟩ := exists_value_collision₃ hX hY hW hc hc₂ hτ hu
      (countsPoint_torusClass_one hX hwX hlX hτ hgen)
      ((countsPoint_collision_two B hY hwY (fun y => (hlY y).1) hτ hgen
        ((eventually_isGood₂ hτ).mono fun _ h => h.1)).mono fun _ h => h.2.2)
      (countsPoint_torusClass_two hY hwY (fun y => (hlY y).1) hτ hu)
      ((countsPoint_collision_three B hW hwW (fun w => (hlW w).1) hτ hu
        ((eventually_isGood₃ hτ hu).mono fun _ h => h.1)).mono fun _ h => h.2.2)
      hαp hα hO (by simpa [collision₃] using hmem)
    exact ⟨Finsupp.single σ 1, h⟩

omit [T2Space (StableNodalCurve.Moduli 1 1)] [CompactSpace (StableNodalCurve.Moduli 1 1)]
  [T2Space (StableNodalCurve.Moduli 1 2)] in
/-- **The class of the second section restricts to zero on the first.** -/
theorem pullback_sectionFst_sectionSnd_eq_zero (hW : IsOrbifoldAtlas wW cW)
    {I : ComplexCohomology (StableNodalCurve.Moduli 1 2) →ₗ[ℂ] ℂ}
    {c₂ : singularCohomologyB ℂ (StableNodalCurve.Moduli 1 3) ℂ 2}
    (hc₂ : IsPushforward (sectionSnd B) I hW.integral 1 (ComplexCohomology.of 2 c₂)) :
    ComplexCohomology.pullback (sectionFst B)
      (ComplexCohomology.pullback (sectionSnd B) (ComplexCohomology.of 2 c₂)) = 0 := by
  have := locallyPathConnectedSpace_moduli (g := 0) (n := 4) (by norm_num)
  obtain ⟨f, hf, hf'⟩ := exists_homotopic_notMem_range (g := 1) (dense_smooth exists_modelFamily)
    (StableNodalCurve.Moduli.mk B) (sectionFst B) (fun _ => rfl) (sectionSnd B) (fun _ => rfl)
  exact (singularCohomologyRingMap_map ℂ _ _ _).trans
    (hW.pullback_eq_zero_of_homotopic three_ne_zero (by norm_num) hc₂ hf hf')

omit [T2Space (StableNodalCurve.Moduli 1 1)] [CompactSpace (StableNodalCurve.Moduli 1 1)]
  [T2Space (StableNodalCurve.Moduli 1 2)] [CompactSpace (StableNodalCurve.Moduli 1 2)]
  [T2Space (StableNodalCurve.Moduli 1 3)] [CompactSpace (StableNodalCurve.Moduli 1 3)] in
/-- **`∫ ψ₂² = ∫ ψ₁`** on Deligne–Mumford data. -/
theorem integral_psiClass_sq_eq_of_isDeligneMumford {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) :
    M.integral 1 2 (M.psiClass (1 : Fin 2) ^ 2) = M.integral 1 1 (M.psiClass (0 : Fin 1)) := by
  have := t2Space 1 1
  have := t2Space 1 2
  have := t2Space 1 3
  have := compactSpace_moduli 1 1
  have := compactSpace_moduli 1 2
  have := compactSpace_moduli 1 3
  obtain ⟨B, -⟩ := exists_threePointedSphere
  obtain ⟨e, hrel, hsep, -, hforget, hcount⟩ := exists_moduliHomeomorph hM
  obtain ⟨pt, hqs, -, hψ₁, D₂, hD₂, hψ₂⟩ := exists_sections_comm hM
  have hatlas : ∀ n, 1 ≤ n → ∃ (weight : StableNodalCurve.Moduli 1 n → ℕ)
      (chart : StableNodalCurve.Moduli 1 n →
        OrbifoldChart (3 * 1 + n - 3) (StableNodalCurve.Moduli 1 n)),
      IsOrbifoldAtlas weight chart ∧
      (∀ C : StableNodalCurve 1 n, C.nodes = 0 → weight (.mk C) = C.automorphismCount) ∧
      ∀ x, LiftsFamilies (chart x) ∧ HasNodalHyperplanes (chart x) := fun n hn =>
    exists_isOrbifoldAtlas_of fun C => exists_orbifoldChart (by omega) C
  obtain ⟨wX, cX, hX, hwX, hlX⟩ := hatlas 1 le_rfl
  obtain ⟨wY, cY, hY, hwY, hlY⟩ := hatlas 2 (by norm_num)
  obtain ⟨wW, cW, hW, hwW, hlW⟩ := hatlas 3 (by norm_num)
  have hIX := integral_comp_pullback_eq hM (g := 1) (n := 1) (by norm_num) (by norm_num) (e 1 1)
    (hcount 1 1 (by norm_num)) hX hwX fun x => (hlX x).1
  have hIY := integral_comp_pullback_eq hM (g := 1) (n := 2) (by norm_num) (by norm_num) (e 1 2)
    (hcount 1 2 (by norm_num)) hY hwY fun x => (hlY x).1
  have hIW := integral_comp_pullback_eq hM (g := 1) (n := 3) (by norm_num) (by norm_num) (e 1 3)
    (hcount 1 3 (by norm_num)) hW hwW fun x => (hlW x).1
  have hpt : ∀ x : StableNodalCurve.Moduli 0 (2 + 1), x = StableNodalCurve.Moduli.mk B := fun x =>
    @Subsingleton.elim _ subsingleton_moduli_zero_three _ _
  set s : C(M.space 1 1, M.space 1 2) :=
    (M.glueSep (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl).hom.comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ pt))
  set s₂ : C(M.space 1 2, M.space 1 3) :=
    (M.glueSep (g₁ := 1) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl).hom.comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ pt))
  set q : C(M.space 1 2, M.space 1 1) :=
    (M.forget (g := 1) (n := 1) (by norm_num)).comp (M.relabel (Equiv.swap 0 1)).hom
  have hs : ∀ x, e 1 2 (s x) = sectionFst B (e 1 1 x) := fun x => by
    refine (hsep _ _ _ _ _ _ _ _ _ _).trans (congrArg _ (Prod.ext rfl ?_))
    exact hpt _
  have hs₂ : ∀ y, e 1 3 (s₂ y) = sectionSnd B (e 1 2 y) := fun y => by
    refine (hsep _ _ _ _ _ _ _ _ _ _).trans (congrArg _ (Prod.ext rfl ?_))
    exact hpt _
  have hq : ∀ y, e 1 1 (q y) = forgetFst (e 1 2 y) := fun y =>
    (hforget _ _ _ _).trans (congrArg _ (hrel _ _ _ _))
  obtain ⟨c, hc⟩ := hX.exists_isPushforward hY (sectionFst B) (k := 2) rfl two_ne_zero
  obtain ⟨c₂, hc₂⟩ := hY.exists_isPushforward hW (sectionSnd B) (k := 2) rfl three_ne_zero
  have hD₂' : ComplexCohomology.pullback ⟨(e 1 3).symm, (e 1 3).symm.continuous⟩ D₂ =
      ComplexCohomology.of 2 c₂ :=
    IsPushforward.unique (fun _ => hW.eq_zero_of_forall_integral_mul three_ne_zero)
      (hIY ▸ hIW ▸ IsPushforward.map_homeomorph (e 1 2) (e 1 3) hs₂ hD₂) hc₂
  have hψY : ComplexCohomology.pullback ⟨(e 1 2).symm, (e 1 2).symm.continuous⟩
      (M.psiClass (1 : Fin 2)) =
        -ComplexCohomology.pullback (sectionSnd B) (ComplexCohomology.of 2 c₂) := by
    rw [hψ₂, map_neg, ← hD₂', singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    refine congrArg (fun f => -singularCohomologyRingMap ℂ f D₂) (ContinuousMap.ext fun y => ?_)
    refine (e 1 3).injective ((hs₂ _).trans ?_)
    simp
  rw [pow_two]
  refine integral_psiClass_sq_eq M hqs hψ₁ (fun a => ?_) ?_ fun D hD hψ => ?_
  · obtain ⟨hT, hC, _, _, h, -⟩ :=
      Recon.exists_isOrbifoldAtlas_space hM (g := 1) (n := 1) (by norm_num) (by norm_num)
    rw [h.eq_zero_of_degree_lt one_ne_zero (k := 4) (by norm_num) a, map_zero, map_zero, map_zero]
  · have h0 := pullback_sectionFst_sectionSnd_eq_zero hW hc₂
    rw [← neg_eq_zero, ← map_neg, ← hψY] at h0
    have h1 := congrArg (ComplexCohomology.pullback ⟨e 1 1, (e 1 1).continuous⟩) h0
    rw [map_zero, singularCohomologyRingMap_map, singularCohomologyRingMap_map] at h1
    refine Eq.trans ?_ h1
    refine congrArg (fun f => singularCohomologyRingMap ℂ f _) (ContinuousMap.ext fun x => ?_)
    exact (e 1 2).injective ((hs x).trans ((e 1 2).apply_symm_apply _).symm)
  have hD' : ComplexCohomology.pullback ⟨(e 1 2).symm, (e 1 2).symm.continuous⟩ D =
      ComplexCohomology.of 2 c :=
    IsPushforward.unique (fun _ => hY.eq_zero_of_forall_integral_mul two_ne_zero)
      (hIX ▸ hIY ▸ IsPushforward.map_homeomorph (e 1 1) (e 1 2) hs hD) hc
  have hψX : ComplexCohomology.pullback ⟨(e 1 1).symm, (e 1 1).symm.continuous⟩
      (M.psiClass (0 : Fin 1)) =
        -ComplexCohomology.pullback (sectionFst B) (ComplexCohomology.of 2 c) := by
    rw [hψ, map_neg, ← hD', singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    refine congrArg (fun f => -singularCohomologyRingMap ℂ f D) (ContinuousMap.ext fun x => ?_)
    refine (e 1 2).injective ((hs _).trans ?_)
    simp
  obtain ⟨k, hk⟩ := exists_pullback_sectionSnd_eq hX hwX (fun x => (hlX x).1) hY hwY hlY hW hwW
    hlW hc hc₂
  rw [← hψY, ← hψX, ← hD'] at hk
  have hid : ∀ x : ComplexCohomology (M.space 1 2),
      ComplexCohomology.pullback ⟨e 1 2, (e 1 2).continuous⟩
        (ComplexCohomology.pullback ⟨(e 1 2).symm, (e 1 2).symm.continuous⟩ x) = x := fun x => by
    rw [singularCohomologyRingMap_map, show (⟨(e 1 2).symm, (e 1 2).symm.continuous⟩ :
      C(StableNodalCurve.Moduli 1 2, M.space 1 2)).comp ⟨e 1 2, (e 1 2).continuous⟩ = .id _ from
        ContinuousMap.ext (e 1 2).symm_apply_apply, singularCohomologyRingMap_id]
    rfl
  refine ⟨k, ?_⟩
  have h := congrArg (ComplexCohomology.pullback ⟨e 1 2, (e 1 2).continuous⟩) hk
  rw [map_add, map_smul, hid, hid] at h
  refine h.trans (congrArg (· + k • D) ?_)
  rw [singularCohomologyRingMap_map, singularCohomologyRingMap_map]
  refine congrArg (fun f => singularCohomologyRingMap ℂ f _) (ContinuousMap.ext fun y => ?_)
  exact (e 1 1).injective (((e 1 1).apply_symm_apply _).trans (hq y).symm)

end StableMappingClass.Moduli
