/-
The isomorphism of two paths as the strips of any family of paths that is regular in low index.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.SignedTheory

/-!
# Strips of families of paths

Triangles over a marked surface followed by the strips of a family of paths that is regular in low
index are those of another regular family.  So the strips of all these families between two paths
make the isomorphism of the paths, also where the two paths are only regular in low index.

## Main results

* `RefinedNotions.SignedNaturality.exists_surfaceUpper_eq`: triangles followed by strips.
* `RefinedNotions.SignedNaturality.HasTranslateIsos.pathIso_hom_eq`: the isomorphism of two paths.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Triangles over a marked surface, followed by strips** of a family that is regular in low
index, are the triangles of another regular family. -/
theorem exists_surfaceUpper_eq {N : ℕ} {M : MultiDiagram N} {i j l : Fin N} {hij : i ≠ j}
    {hjl : j ≠ l} {hil : i ≠ l} {W : C(M.Surface, Circle)} {T : Set (Fin N)} {m : Fin M.k}
    {X : MarkedSurface M.Surface} {Δ : MultiAnalyticData M} {S₁ : Set (M.Generator i j)}
    {S₃ : Set (M.Generator i l)} (hi : i ∈ T) (hl : l ∉ T)
    (H : IsUpperCorner (markedMulti M X) m (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
    {L L' : Fin N → Fin N → MarkedPath (M := M) X}
    (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij (L i j))
    (hQ : (markedMultiData X Δ).IsRegularPath 3 j l hjl (L j l))
    {K : ℝ → MarkedPath (M := M) X} {τ : ℝ}
    (hK : IsLowRegularJoining ((markedMultiData X Δ).pairData i l hil) 3
      (markedPoint M X i l '' S₃) K (L i l) (L' i l) τ) (eij : L' i j = L i j)
    (ejl : L' j l = L j l) {F : (markedMulti M X).FamilyOn}
    (hF : (markedMultiData X Δ).IsRegularFamily 3 L i j l F) :
    ∃ F', (markedMultiData X Δ).IsRegularFamily 3 L' i j l F' ∧
      ∀ θ : torsionGenerators M m j l →₀ ℤ, surfaceUpper W T m F' S₁ S₃ θ =
        surfaceStrips (M.pair i l hil) W m S₃ K ∘ₗ surfaceUpper W T m F S₁ S₃ θ := by
  have : Finite (M.Generator j l) := (M.pair j l hjl).finite_generator
  have : Finite (M.Generator i l) := (M.pair i l hil).finite_generator
  obtain ⟨F', hF', e⟩ := exists_isRegularFamily_top H.product hP hQ hK eij ejl hF (sideTwist W T X)
  have : Finite ((markedMulti M X).Generator i l) :=
    ((markedMulti M X).pair i l hil).finite_generator
  have hs : ∀ v' v : S₃, _ = _ := fun v' v =>
    stripMap_image_apply (W := W) (T := T) (m := m) (hij := hil) hi hl K v' v
  simp only [stripMap, surfaceStrips, matrixMap_single_apply, one_mul] at hs
  refine ⟨F', hF', fun θ => LinearMap.toAddMonoidHom_injective (Finsupp.addHom_ext fun x r => ?_)⟩
  show productMap _ (Finsupp.single x r) θ = matrixMap _ (productMap _ (Finsupp.single x r) θ)
  rw [productMap_single, productMap_single]
  induction θ using Finsupp.induction_linear with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | single y q =>
    refine Finsupp.ext fun v => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, matrixMap_single_apply, matrixMap_apply]
    refine congrArg (r * ·) ((congrArg (q * ·) (e _ (mem_image_of_mem _ x.2) _
      (torsionEquiv hjl X y).2 _ (mem_image_of_mem _ v.2))).trans ?_)
    simp only [matrixMap_single_apply, mul_assoc]
    rw [← mul_finsum, ← finsum_comp_equiv (markedPoint M X i l), ← SignRule.finsum_coe_eq (S := S₃)]
    · exact congrArg (q * ·) (finsum_congr fun v' => congrArg _ (hs v' v))
    · exact fun v' hv' => (markedPoint M X i l).injective.mem_set_image.1 ((H.product.top.closed _ _
        (joinedPoints_of_strips_ne_zero (D := markedMulti M X) (i := i) (j := l)
          (right_ne_zero_of_mul hv'))).2 (mem_image_of_mem _ v.2))

/-- Near a path of two data there is a common regular path. -/
theorem exists_isSurfaceRegular_pair {D : PointedDiagram} {X : MarkedSurface D.Surface}
    {A A' : AnalyticData D} {P : SurfacePath D X} (hA : (markedData X A).IsPath P)
    (hA' : (markedData X A').IsPath P) {O : Set (SurfacePath D X)} (hO : O ∈ 𝓝 P) :
    ∃ Q ∈ O, IsSurfaceRegular A Q ∧ IsSurfaceRegular A' Q := by
  obtain ⟨B, -, hV, hg, -⟩ :=
    A.exists_refinement_union A'.toNearlySymmetricData A'.disjoint_closure
  obtain ⟨Q, hQ, h⟩ := exists_isSurfaceRegular_forall (A := ![A, A']) (B := B)
    (Fin.forall_fin_two.2 ⟨hV ▸ subset_union_left, hV ▸ subset_union_right⟩)
    (isPath_union hV hg hA hA') (Fin.forall_fin_two.2 ⟨hA, hA'⟩) hO
  exact ⟨Q, hQ, h 0, h 1⟩

/-- **The isomorphism of two paths** over a marked surface: the strips of any family of paths that
is regular in low index. -/
theorem HasTranslateIsos.pathIso_hom_eq {D : PointedDiagram} {W : C(D.Surface, Circle)}
    {m : Fin D.k} {S : Set D.Generator} (H : HasTranslateIsos W m S) (hk : D.k = 1)
    (hS : IsDiscSetting D .hat S) {X : MarkedSurface D.Surface} {r r' : PathDatum S X}
    {A : AnalyticData D} {K : ℝ → SurfacePath D X} {τ : ℝ}
    (hK : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K r.2.1 r'.2.1 τ)
    (h : (surfaceComplex D W m S r.2.1).IsMap (surfaceComplex D W m S r'.2.1)
      (surfaceStrips D W m S K)) :
    ((signedTheory H hk hS).pathIso r r').hom = ClassComplex.hom _ h := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hl : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
  obtain ⟨U⟩ := nonempty_translate A hk
  obtain ⟨G, hGS, hG⟩ := exists_matching U hk hS.closed
  have HX := H.hasTranslateHoms U hGS (hG _ hS)
  have HU : IsUpperCorner U.multi (i := 0) (j := 2) (l := 1) m G S :=
    isUpperCorner_of_isWaveTranslate U.data (by decide) (by decide) (by decide) U.isWaveTranslate hk
      m U.top_eq (hG _ hS) hS hGS
  have hc := (isContinuousCurve_const r.2.2.1).isSurfaceFamily
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := U.data) hc
  obtain ⟨R₀, hR₀⟩ := exists_regularPath (markedMultiData (M := U.multi) X U.data)
    (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨Q₀, hQ₀⟩ := exists_regularPath (markedMultiData (M := U.multi) X U.data)
    (show (2 : Fin 3) ≠ 1 by decide)
  obtain ⟨θ, hθ⟩ := exists_isHatTop_surface (M := U.multi) (i := 2) (j := 1) (by decide)
    ((HX X).hasHatTop _ hQ₀)
  obtain ⟨A₀, P, hP₀⟩ := r
  obtain ⟨A₀', P', hP₀'⟩ := r'
  have hP : IsLowPath (markedMultiData (M := U.multi) X U.data) 3 (i := 0) (j := 1) (by decide)
    (markedPoint U.multi X 0 1 '' S) P := ⟨U.isPath hK.isPath_bot, hP₀.2⟩
  have hP' : IsLowPath (markedMultiData (M := U.multi) X U.data) 3 (i := 0) (j := 1) (by decide)
    (markedPoint U.multi X 0 1 '' S) P' := ⟨U.isPath hK.isPath_top, hP₀'.2⟩
  obtain ⟨L, F, rfl, rfl, rfl, hF⟩ := exists_isRegularFamily_of_isPath
    (D := markedMulti U.multi X) (Δ := markedMultiData (M := U.multi) X U.data) (i := 0) (j := 2)
    (l := 1) (by decide) (by decide) (by decide) hR₀.path hQ₀.path hP.path
  obtain ⟨L', eR, eQ, rfl⟩ := exists_trianglePaths_eq (D := markedMulti U.multi X) (i := 0) (j := 2)
    (l := 1) (by decide) (by decide) (L 0 2) (L 2 1) P'
  obtain ⟨F', hF', e⟩ := exists_surfaceUpper_eq (M := U.multi) (i := 0) (j := 2) (l := 1) (W := W)
    (mem_singleton _) hl (HX X).corner hR₀ hQ₀ ⟨hK.joins, fun t => U.isPath (hK.isPath t), hK.bot,
      hK.top, hK.members⟩ eR eQ hF
  obtain ⟨h₀, O₁, hO₁, O₂, hO₂, n⟩ := exists_nhds_sigmaHom_surfaceUpper (M := U.multi) T (W := W) hc
    HU (fun X => (HX X).corner) (L₀ := L) hQ₀ hθ (isLowPath_of_isRegularPath hR₀ _) hP hF
  obtain ⟨h₀', O₁', hO₁', O₂', hO₂', n'⟩ := exists_nhds_sigmaHom_surfaceUpper (M := U.multi) T
    (W := W) hc HU (fun X => (HX X).corner) (L₀ := L') (by rwa [eQ]) (by rwa [eQ])
      (by rw [eR]; exact isLowPath_of_isRegularPath hR₀ _) hP' hF'
  have he : sigmaHom (ClassComplex.hom _ h₀') =
      sigmaHom (ClassComplex.hom _ h₀ ≫ ClassComplex.hom _ h) :=
    (sigmaHom_hom_eq (h' := h.comp h₀) (congrArg _ eR) rfl (heq_of_eq (e θ))).trans
      (congrArg sigmaHom (ClassComplex.hom_comp h₀ h).symm)
  -- regular paths near the two paths
  have near := fun {P₀ : SurfacePath D X} (hP₀ : (markedData X A).IsPath P₀)
      {O} (hO : O ∈ 𝓝 P₀) => eventually_nhds_pullbackPath_mem (M := U.multi) T U.nearDiagonal_subset
    (isContinuousCurve_const hP₀) (fun _ => hP₀.1) hO
  obtain ⟨a, n, n', ⟨R, hR, hRO⟩, u, u'⟩ := (n.and (n'.and ((T.eventually_exists_isRegularPath hc
    (i := 0) (j := 2) (by decide) hp hp' hR₀.path (inter_mem hO₁ (eR ▸ hO₁'))).and
      ((near hK.isPath_bot hO₂).and (near hK.isPath_top hO₂'))))).exists
  obtain ⟨V, hV, V', hV', hVV⟩ := mem_prod_iff.1
    ((signedTheory H hk hS).eventually_iso_eq_pathIso ⟨A₀, ⟨_, hP₀⟩⟩ ⟨A₀', ⟨_, hP₀'⟩⟩)
  obtain ⟨P, hP, hPA, hPA₀⟩ := exists_isSurfaceRegular_pair hK.isPath_bot hP₀.1 (inter_mem u hV)
  obtain ⟨P', hP', hPA', hPA₀'⟩ :=
    exists_isSurfaceRegular_pair hK.isPath_top hP₀'.1 (inter_mem u' hV')
  have hU : ∀ {P : SurfacePath D X}, IsSurfaceRegular A P →
      (markedMultiData (M := U.multi) X U.data).IsRegularPath 3 0 1 (by decide) P := fun h =>
    IsSurfaceRegular.of_pair (M := U.multi) (i := 0) (j := 1) (hij := by decide) (A := A)
      U.metric_eq U.nearDiagonal_subset h
  obtain ⟨φ, hφ, eφ⟩ := n R P hR (hU hPA) hRO.1 (hP.1 hPA.path.1)
  obtain ⟨φ', hφ', eφ'⟩ := n' R P' hR (hU hPA') hRO.2 (hP'.1 hPA'.path.1)
  have := isIso_of_sigmaHom_eq eφ (H.isIso hGS (hG _ hS) hR (hU hPA) hφ)
  have key := sigmaHom_eq_inv_comp eφ (eφ'.trans he) ((HX X).comp_change U.metric_eq
    U.nearDiagonal_subset hR hφ hφ' (isSurfaceChange_changeIso hk hS hPA hPA'))
  rw [IsIso.inv_hom_id_assoc] at key
  have e₀ : ∀ (h₁ : (signedTheory H hk hS).IsRegular A P)
      (h₂ : (signedTheory H hk hS).IsRegular A P') (g₁ : (signedTheory H hk hS).IsRegular A₀ P)
      (g₂ : (signedTheory H hk hS).IsRegular A₀' P'),
      (signedTheory H hk hS).iso g₁ g₂ = (signedTheory H hk hS).change h₁ h₂ := by
    intro h₁ h₂ g₁ g₂
    rw [← RegularTheory.iso_trans _ g₁ h₁ g₂, RegularTheory.iso_self, Iso.refl_trans,
      ← RegularTheory.iso_trans _ h₁ h₂ g₂, RegularTheory.iso_self, Iso.trans_refl,
      RegularTheory.iso_eq_change]
  have e' := (congrArg sigmaIso (e₀ hPA hPA' hPA₀ hPA₀')).symm.trans
    (hVV (mk_mem_prod hP.2 hP'.2) hPA₀ hPA₀')
  exact eq_of_heq (Sigma.mk.inj ((congrArg (fun s : Σ Z : SignedGroup × SignedGroup, Z.1 ≅ Z.2 =>
    (⟨s.1, s.2.hom⟩ : Σ Z : SignedGroup × SignedGroup, Z.1 ⟶ Z.2)) e').symm.trans key)).2

end RefinedNotions.SignedNaturality
