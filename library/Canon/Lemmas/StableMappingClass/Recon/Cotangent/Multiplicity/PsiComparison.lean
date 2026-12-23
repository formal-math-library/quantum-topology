/-
The cotangent class upstairs differs from the pullback by a multiple of the class of the section.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaDegree
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.ForgetTransfer
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.Preimage

/-!
# Cotangent classes under forgetting a point

Pull the class of the section at `i` back by forgetting the point before the last and subtract the
class of the section at `i` above.  The difference is supported where forgetting either of the two
points gives the section: on small discs across the upper section both classes have the value one.
Restricted to the upper section it is the difference of the cotangent classes, so this is
supported on the image of the section and is a multiple of its class.

Route: test cycles at general curves with a further point, then purity.

## Main results

* `exists_isPushforward_forget_smul_one`: degree two pushes forward to scalars.
* `forgetPenultimate_comp_sectionMap`: forgetting and sections commute.
* `exists_difference_supported`: the difference of the classes of the sections.
* `exists_psiClass_castSucc_eq`: `ψ' = p^*ψ + a D`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite DirectSum Set Metric Filter Topology
open Function
open StableMappingClass.Moduli ModuliIntersectionData
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g m n : ℕ}

/-- **A class of degree two pushes forward to a scalar** along forgetting a point. -/
theorem exists_isPushforward_forget_smul_one (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    (c : singularCohomologyB ℂ (M.space g (n + 1)) ℂ 2) :
    ∃ μ : ℂ, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (ComplexCohomology.of 2 c) (μ • 1) := by
  obtain ⟨β, hβ⟩ :=
    exists_isPushforward_space hM h (M.forget h) (M.integral g (n + 1)) (ComplexCohomology.of 2 c)
  rcases eq_or_ne (3 * g + n - 3) 0 with hd | hd
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
    have := subsingleton_space_zero_three hM
    have := connectedSpace_space hM h
    obtain ⟨x⟩ := (inferInstance : Nonempty (M.space 0 3))
    exact ⟨ComplexCohomology.valueAt x β, eq_valueAt_smul_one x β ▸ hβ⟩
  obtain ⟨_, _, w, ch, hY, -⟩ := exists_isOrbifoldAtlas_space hM h hd
  have H := integralFacts_of_isDeligneMumford hM
  obtain ⟨a, rfl⟩ := isPureDegree_of_isPushforward (b := 0) (by omega)
    (H.integral_of g (n + 1) (by omega)) (H.integral_of g n h)
    (fun x => eq_zero_of_integral_mul hM h) ⟨c, rfl⟩ hβ
  have := connectedSpace_space hM h
  obtain ⟨r, hr⟩ := hY.exists_eq_smul_one a
  exact ⟨r, hr ▸ hβ⟩

/-- **Forgetting the point before the last carries a section to a section.** -/
theorem forgetPenultimate_comp_sectionMap (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) :
    (forgetPenultimate M (show 2 < 2 * g + (m + 2) by omega)).comp
      (sectionMap M i.castSucc pt) = (sectionMap M i pt).comp (M.forget h) := by
  obtain ⟨e, hr, hf, hsec, -⟩ := exists_moduliHomeomorph_forget hM
  refine ContinuousMap.ext fun x => (e g (m + 2)).injective ?_
  show e g (m + 2) (M.forget _ (M.relabel _ (sectionMap M i.castSucc pt x))) =
    e g (m + 2) (sectionMap M i pt (M.forget h x))
  rw [hf, hr, hsec, hsec, hf, forgetClass_relabelMap_moduliSection h]

/-- The preimage of the section at an old point. -/
theorem mem_range_sectionMap_or (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) {z : M.space g (m + 3)}
    (hz : forgetPenultimate M (show 2 < 2 * g + (m + 2) by omega) z ∈ range (sectionMap M i pt)) :
    z ∈ range (sectionMap M i.castSucc pt) ∨
      M.forget (show 2 < 2 * g + (m + 2) by omega) z ∈ range (sectionMap M i pt) := by
  obtain ⟨e, hr, hf, hsec, -⟩ := exists_moduliHomeomorph_forget hM
  obtain ⟨a, ha⟩ := hz
  have h1 := congrArg (e g (m + 2)) ha
  rw [show forgetPenultimate M (show 2 < 2 * g + (m + 2) by omega) z =
    M.forget (show 2 < 2 * g + (m + 2) by omega) (M.relabel _ z) from rfl, hf, hr, hsec] at h1
  refine (mem_range_moduliSection_or h i (e 0 3 pt) (e g (m + 3) z) ⟨_, h1⟩).imp ?_ ?_
  · rintro ⟨x, hx⟩
    refine ⟨(e g (m + 2)).symm x, (e g (m + 3)).injective ?_⟩
    rw [hsec, Homeomorph.apply_symm_apply]
    exact hx
  · rintro ⟨x, hx⟩
    refine ⟨(e g (m + 1)).symm x, (e g (m + 2)).injective ?_⟩
    rw [hsec, Homeomorph.apply_symm_apply, hf]
    exact hx

/-- **The difference of the classes of the sections** is supported where forgetting either of the
two points gives the section. -/
theorem exists_difference_supported (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    {D' : ComplexCohomology (M.space g (m + 3))}
    (hD' : IsPushforward (sectionMap M i.castSucc pt) (M.integral g (m + 2)) (M.integral g (m + 3))
      1 D') :
    ∃ u : singularCocyclesB ℂ (M.space g (m + 3)) ℂ 2,
      ComplexCohomology.of 2 (Submodule.Quotient.mk u) = ComplexCohomology.pullback
          (forgetPenultimate M (show 2 < 2 * g + (m + 2) by omega)) D - D' ∧
      IsRelCocycleOn (forgetPenultimate M (show 2 < 2 * g + (m + 2) by omega) ⁻¹'
          range (sectionMap M i pt) ∩
        M.forget (show 2 < 2 * g + (m + 2) by omega) ⁻¹' range (sectionMap M i pt)) univ u.1 := by
  classical
  set h' : 2 < 2 * g + (m + 2) := by omega
  set P := forgetPenultimate M h'
  set s := sectionMap M (g := g) i pt
  set s' := sectionMap M (g := g) i.castSucc pt
  obtain ⟨T, rfl, hT⟩ := exists_supported_sectionClass hM h i pt hD
  obtain ⟨T', rfl, hT'⟩ := exists_supported_sectionClass hM h' i.castSucc pt hD'
  set u₁ := singularCocycleMap ℂ ℂ 2 P T - T'
  have hu₁ : ComplexCohomology.of 2 (Submodule.Quotient.mk u₁) =
      ComplexCohomology.pullback P (ComplexCohomology.of 2 (Submodule.Quotient.mk T)) -
        ComplexCohomology.of 2 (Submodule.Quotient.mk T') := by
    refine (congrArg (ComplexCohomology.of 2) (Submodule.Quotient.mk_sub _)).trans
      ((map_sub (ComplexCohomology.of 2) _ _).trans (congrArg (· - _) ?_))
    exact ((singularCohomologyRingMap_of ℂ P 2 _).trans
      (congrArg _ (singularCohomologyB.map_mk ℂ ℂ 2 P T))).symm
  have := small_space hM g (m + 3)
  have := compactSpace_space hM g (m + 1)
  have := compactSpace_space hM g (m + 2)
  obtain ⟨e, hr, hf, hsec, hcount⟩ := exists_moduliHomeomorph_forget hM
  have := t2Space g (m + 2)
  have := t2Space g (m + 3)
  have : T2Space (M.space g (m + 2)) := (e g (m + 2)).symm.t2Space
  have : T2Space (M.space g (m + 3)) := (e g (m + 3)).symm.t2Space
  have hPs : ∀ a, P (s' a) = s (M.forget h a) := fun a =>
    DFunLike.congr_fun (forgetPenultimate_comp_sectionMap hM h i pt) a
  set S₁ := P ⁻¹' range s
  set W := (M.forget h' ⁻¹' range s)ᶜ
  have hS₁ : IsClosed S₁ := (isCompact_range s.continuous).isClosed.preimage P.continuous
  have hW : IsOpen W :=
    ((isCompact_range s.continuous).isClosed.preimage (map_continuous _)).isOpen_compl
  have hs' : range s' ⊆ S₁ := range_subset_iff.2 fun a => ⟨_, (hPs a).symm⟩
  have hdiff : W \ range s' = W \ S₁ := by
    refine Subset.antisymm (fun z hz => ⟨hz.1, fun hzS => ?_⟩) (sdiff_subset_sdiff_right hs')
    exact (mem_range_sectionMap_or hM h i pt hzS).elim hz.2 hz.1
  have hvan : IsVanishingOn u₁.1 S₁ᶜ := by
    refine IsVanishingOn.sub (fun σ hσ => ?_)
      (hT'.1.mono fun z hz => ⟨mem_univ _, fun hzs => hz (hs' hzs)⟩)
    rw [coe_singularCocycleMap, singularCochainMap_apply]
    refine hT.1 _ fun t => ⟨mem_univ _, ?_⟩
    rw [toMap_toSSet_map]
    exact hσ t
  have hcob : ∀ T₀ : singularCocyclesB ℂ (M.space g (m + 3)) ℂ 2, ∀ U,
      IsVanishingOn (singularCoboundary ℂ (M.space g (m + 3)) ℂ 2 T₀.1) U := fun T₀ U σ _ => by
    rw [mem_singularCocycles_iff.1 T₀.2]
    rfl
  -- purity along the upper section
  have hex : ∀ x : W, ∃ c : OrbifoldChart (3 * g + (m + 1 + 2) - 3) (M.space g (m + 3)),
      (x : M.space g (m + 3)) ∈ c.target ∧ c.target ⊆ W ∧ c.InHyperplanes (range s') := fun x => by
    obtain ⟨c, hc0, n, ℓ, E, hcE, hℓ, hS⟩ :=
      exists_chart_inHyperplanes_sectionMap hM h' i.castSucc pt x
    obtain ⟨c', hc', hsrc, htar⟩ := c.exists_restrict hW (hc0.symm ▸ x.2)
    exact ⟨c', ⟨0, c'.zero_mem, by rw [hc', hc0]⟩, htar, n, ℓ, E, hsrc.trans hcE, hℓ,
      fun v hv hvS => hS v (hsrc hv) (hc' ▸ hvS)⟩
  choose c hc using hex
  have hcov : (⋃ x, (c x).target) = W :=
    Subset.antisymm (iUnion_subset fun x => (hc x).2.1)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hc _).1⟩
  set A : Set (StableNodalCurve.Moduli g (m + 2)) :=
    {z | ∃ B : BallFamilyData g (m + 1) (3 * g + (m + 1) - 3),
      IsOpenEmbedding (fun b => StableNodalCurve.Moduli.mk (B.curve b)) ∧
        ∃ y : (B.curve (ballCentre _)).carrier, y ∉ range (B.curve (ballCentre _)).mark ∧
          (∀ a : RiemannSurface.Biholomorph (B.curve (ballCentre _)).carrier
            (B.curve (ballCentre _)).carrier, IsNodalIso (B.curve (ballCentre _))
              (B.curve (ballCentre _)) a → a.toEquiv y = y → ∀ z, a.toEquiv z = z) ∧
          extraMarkClass (B.curve (ballCentre _)) y = z}
  have hA : Dense ((e g (m + 2)).symm '' A) :=
    (e g (m + 2)).symm.surjective.denseRange.dense_image (e g (m + 2)).symm.continuous
    (dense_iff_inter_open.2 fun O hO hne => by
      obtain ⟨B, hB, y, hy, hfix, hmem⟩ := exists_extraMark_mem h rfl hO hne
      exact ⟨_, hmem, B, hB, y, hy, hfix, rfl⟩)
  obtain ⟨α, hαp, hαmem⟩ := exists_triangle_mem (1 : ℂ) isOpen_ball
    (mem_ball_self (x := (0 : ℂ)) one_pos)
  have hα : ∀ l, ‖α l‖ < 1 := fun l => mem_ball_zero_iff.1 (by simpa using hαmem l)
  have hD1 : IsPushforward (M.forget h) (M.integral g (m + 2)) (M.integral g (m + 1))
      (ComplexCohomology.of 2 (Submodule.Quotient.mk T)) ((1 : ℂ) • 1) := by
    rw [one_smul]
    exact isPushforward_forget_sectionClass hM h i pt hD
  have hD1' : IsPushforward (M.forget h') (M.integral g (m + 3)) (M.integral g (m + 2))
      (ComplexCohomology.of 2 (Submodule.Quotient.mk T')) ((1 : ℂ) • 1) := by
    rw [one_smul]
    exact isPushforward_forget_sectionClass hM h' i.castSucc pt hD'
  have hkW : KillsRelCycles (range s') W u₁.1 := by
    have hrel : IsRelCocycleOn (range s') W u₁.1 :=
      ⟨hvan.mono fun z hz => (hdiff.subset hz).2, hcob _ _⟩
    rw [← hcov] at hrel ⊢
    refine killsRelCycles_of_testCycles (isCompact_range s'.continuous).isClosed c
      (fun x => (hc x).2.2) (T₀ := T'.1) hrel (hT'.mono (subset_univ _))
      (D := s' '' ((e g (m + 2)).symm '' A))
      (inter_subset_left.trans (s'.continuous.range_subset_closure_image_dense hA)) ?_
    rintro _ ⟨_, ⟨_, ⟨B, hB, y, hy, hfix, rfl⟩, rfl⟩, rfl⟩ O hO hwO
    obtain ⟨r, hr', hsub, F, -, -, hF, ⟨f, hfF⟩, -⟩ :=
      exists_isLocalFamily_extraMark h rfl B hB hy hfix
    obtain ⟨z, hz⟩ := exists_isCoordinateSystem
      (F.curve (ballCentre (3 * g + (m + 1) - 3 + 1))).injective_mark
    set ξ' := z i.castSucc
    obtain ⟨hξ', hξm, hξ0, -⟩ := hz.1 i.castSucc
    have : Nonempty (F.curve (ballCentre _)).carrier := ⟨(F.curve (ballCentre _)).mark i.castSucc⟩
    set ξ := ξ'.lift_openEmbedding (biholHomeomorph f).isOpenEmbedding
    have hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (B.curve (ballCentre _)).carrier :=
      lift_openEmbedding_mem_maximalAtlas f.mdifferentiable_toFun
        (biholHomeomorph f).isOpenEmbedding hξ'
    have hmark : f.toEquiv ((F.curve (ballCentre _)).mark i.castSucc) =
        (B.curve (ballCentre _)).mark i :=
      (hfF.2 i.castSucc).symm.trans
        (Fin.snoc_castSucc (α := fun _ => (B.curve (ballCentre _)).carrier) _ _ _)
    have hwO' : s' ((e g (m + 2)).symm (.mk (F.curve (ballCentre _)))) ∈ O := by
      rwa [mk_eq_mk_iff.2 (⟨f, hfF⟩ : Isomorphic (F.curve (ballCentre _))
        (extraMark (B.curve (ballCentre _)) (B.nodes_eq _) y hy)),
        ← extraMarkClass_eq_mk_extraMark (B.nodes_eq _) hy]
    obtain ⟨ρ, ⟨σ, hσ, -, -, hv⟩, σ', hσ', hin, hbd, hv'⟩ :=
      ((eventually_markDisc hM h rfl hf hsec hcount B hB i pt hξ
          ⟨_, hξm, hmark⟩ ((congrArg ξ hmark).symm.trans
            ((ξ'.lift_openEmbedding_apply _).trans hξ0)) hαp hα isOpen_univ (mem_univ _)).and
        (eventually_markDisc hM h' (by omega) hf hsec hcount F hF.1 i.castSucc pt hξ' hξm hξ0
          hαp hα hO hwO')).exists
    have hpush : (TopCat.toSSet.map (TopCat.ofHom P)).app (op ⦋2⦌) σ' = σ := by
      refine SingularSimplex.ext_toMap fun t => ?_
      rw [toMap_toSSet_map, hσ', hσ]
      refine (e g (m + 2)).injective ?_
      show e g (m + 2) (M.forget h' (M.relabel _ (markDisc _ _ _ _))) =
        e g (m + 2) (markDisc _ _ _ _)
      rw [hf, hr, markDisc, markDisc, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
        forgetClass_relabelMap_extraMarkClass h (B.nodes_eq _) hy hfF]
      rfl
    refine ⟨_, hin, hbd, ?_, ?_⟩
    · rw [Finsupp.linearCombination_single, one_smul]
      show singularCochainMap ℂ ℂ 2 P T.1 σ' - T'.1 σ' = 0
      rw [singularCochainMap_apply, hpush, hv T 1 hT hD1, hv' T' 1 hT' hD1', sub_self]
    · rw [Finsupp.linearCombination_single, one_smul, hv' T' 1 hT' hD1']
      exact one_ne_zero
  -- the two open sets
  have hk : KillsRelCycles S₁ (W ∪ S₁ᶜ) u₁.1 := by
    refine KillsRelCycles.union hS₁ hW hS₁.isOpen_compl ⟨hvan.mono fun z hz => hz.2, hcob _ _⟩
      (fun z hz hdz => hkW z hz (hdiff.symm ▸ hdz)) (killsRelCycles_of_isVanishingOn hvan)
      fun j _ T₀ hT₀ => killsRelCycles_of_isVanishingOn
        (hT₀.1.mono fun z hz => ⟨hz, hz.2⟩)
  obtain ⟨u, hu, hrel⟩ := exists_isRelCocycleOn_mk_eq
    (S := S₁ ∩ M.forget h' ⁻¹' range s) u₁ fun z hz hdz =>
      hk z (singularChainsIn_mono (fun w hw => (not_and_or.1 hw).symm) _ hz)
        (by rw [hdz]; exact Submodule.zero_mem _)
  exact ⟨u, (congrArg _ hu).trans hu₁, hrel⟩

/-- **The class upstairs is the pullback up to a multiple of the class of the section.** -/
theorem exists_psiClass_castSucc_eq (hM : M.IsDeligneMumford) (g m : ℕ)
    (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3)
    (D : ComplexCohomology (M.space g (m + 2)))
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    ∃ a : ℂ, M.psiClass i.castSucc =
      ComplexCohomology.pullback (M.forget h) (M.psiClass i) + a • D := by
  have h' : 2 < 2 * g + (m + 2) := by omega
  obtain ⟨D₀, hD₀, hψ⟩ := exists_sectionClass hM h i pt
  obtain rfl : D₀ = D :=
    IsPushforward.unique (fun x => eq_zero_of_integral_mul hM h') hD₀ hD
  obtain ⟨D', hD', hψ'⟩ := exists_sectionClass hM h' i.castSucc pt
  obtain ⟨u, hu, hrel⟩ := exists_difference_supported hM h i pt hD hD'
  set s' := sectionMap M (g := g) i.castSucc pt
  set v := singularCocycleMap ℂ ℂ 2 s' u
  have hv : IsRelCocycleOn (range (sectionMap M (g := g) i pt)) univ v.1 := by
    refine ⟨fun σ hσ => ?_, fun σ _ => by rw [mem_singularCocycles_iff.1 v.2]; rfl⟩
    rw [coe_singularCocycleMap, singularCochainMap_apply]
    refine hrel.1 _ fun t => ⟨mem_univ _, fun hmem => (hσ t).2 ?_⟩
    have := subsingleton_space_zero_three hM
    rw [toMap_toSSet_map] at hmem
    have h2 : M.forget h' (s' (SingularSimplex.toMap σ t)) ∈ range (sectionMap M i pt) := hmem.2
    rwa [show M.forget h' (s' (SingularSimplex.toMap σ t)) = SingularSimplex.toMap σ t from
      DFunLike.congr_fun (forget_comp_sectionMap hM h' i.castSucc pt) _] at h2
  obtain ⟨μ, hμ⟩ := exists_isPushforward_forget_smul_one hM h (Submodule.Quotient.mk v)
  refine ⟨μ, ?_⟩
  rw [← eq_smul_sectionClass hM h i pt hD hv hμ, hψ, hψ', map_neg,
    singularCohomologyRingMap_map, ← forgetPenultimate_comp_sectionMap hM h i pt,
    ← singularCohomologyRingMap_map, ← singularCohomologyB.map_mk,
    ← show ComplexCohomology.pullback s' (ComplexCohomology.of 2 (Submodule.Quotient.mk u)) =
      ComplexCohomology.of 2 (singularCohomologyB.map ℂ ℂ 2 s' (Submodule.Quotient.mk u)) from
      singularCohomologyRingMap_of ℂ s' 2 _, hu, map_sub]
  abel

end StableMappingClass.Recon
