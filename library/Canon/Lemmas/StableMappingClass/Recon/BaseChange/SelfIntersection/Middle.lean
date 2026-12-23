/-
The self-intersection along the cut between two spheres is that of the corners alone.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.DenseTests
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Corners
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Deformation
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.ForgetLoopPush
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.MiddleGerm
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Strata
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.CornerTests

/-!
# The corners along the cut between two spheres

With two further points the class of the cut between the two spheres in the node is carried by
that cut.  There the diagonal and the graph of the exchange deform away, so the functional of the
fibre product of non-separating gluing with itself sees the families of corners alone, each with
coefficient one.  By duality this is the statement of the self-intersection lifted to two points.

Route: the part near the two graphs is exact over the cut; the germ at the corners vanishes near
them, so tests in every open part of every family give its value.

## Main results

* `StableMappingClass.Recon.exists_killsRelCycles_graphs`: the two graphs deform away.
* `StableMappingClass.Recon.fibreValue_cup_eq_sum_corners`,
  `crossIntegral_mul_middleClass`: the functional on the cut.
* `StableMappingClass.Recon.nonsepNonsepLifted_of_tests`,
  `nonsepNonsepLifted_of_isDeligneMumford`: `NonsepNonsepLifted M`.
-/

open Set Topology DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

/-- A cocycle vanishing near one compact set is exact near its union with one whose closed parts
have no germs in its degree and the one below. -/
theorem exists_killsRelCycles_union_of_small {W : Type u} [TopologicalSpace W] [T2Space W] {k : ℕ}
    (hk : k ≠ 0) {A B N M₀ : Set W} (hA : IsCompact A) (hB : IsCompact B) (hN : IsOpen N)
    (hBN : B ⊆ N) {c : singularCochain W ℂ k} (hc : IsRelCocycleOn univ N c) (hM₀ : IsOpen M₀)
    (hAM₀ : A ⊆ M₀ ∩ N) (hc0 : IsVanishingOn c M₀)
    (hsmall : ∀ K, IsCompact K → K ⊆ B → ∀ j, k ≤ j + 1 → IsExactNear K j) :
    ∃ N', IsOpen N' ∧ A ∪ B ⊆ N' ∧ KillsRelCycles univ N' c := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨N', hN', hsub, -, h⟩ := killsRelCycles_union_of_isExactNear hA hB
    (hsmall _ (hA.inter hB) inter_subset_right b le_rfl) hc
    ⟨M₀ ∩ N, hM₀.inter hN, hAM₀, inter_subset_right,
      killsRelCycles_of_isVanishingOn (hc0.mono inter_subset_left)⟩
    (hsmall _ hB Subset.rfl (b + 1) (by omega) N hN hBN c hc)
  exact ⟨N', hN', hsub, h⟩

variable {M : ModuliIntersectionData.{1}} [∀ g n, T2Space (M.space g n)]
  [∀ g n, CompactSpace (M.space g n)] {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) (A : FamilyAtlases M e) {g g' n m : ℕ}

section Geometry

variable (M g' n) in
/-- The diagonal and the graph of the exchange of the branches. -/
abbrev exchangeGraphs : Set (M.space g' (n + 2) × M.space g' (n + 2)) :=
  {w | w.2 = w.1 ∨ w.2 = exchangeLast M g' n w.1}

omit [∀ g n, CompactSpace (M.space g n)] in
/-- It is closed. -/
theorem isClosed_exchangeGraphs : IsClosed (exchangeGraphs M g' n) :=
  (isClosed_eq continuous_snd continuous_fst).union
    (isClosed_eq continuous_snd ((exchangeLast M g' n).continuous.comp continuous_fst))

/-- The families of corners have a closed range. -/
theorem isClosed_iUnion_range_cornerPair :
    IsClosed (⋃ i, range (cornerPair M g' n i)) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range (cornerPair M g' n i).continuous).isClosed

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
include he in
/-- The fibre product is the two graphs and the corners. -/
theorem mem_exchangeGraphs_or_corner (h : g' + 1 = g) {w : M.space g' (n + 2) × M.space g' (n + 2)}
    (hw : M.glueNonsep (n := n) h w.1 = M.glueNonsep (n := n) h w.2) :
    w ∈ exchangeGraphs M g' n ∨ w ∈ ⋃ i, range (cornerPair M g' n i) := by
  rcases exists_corner_of_glueNonsep_eq he h hw with hw' | hw' | ⟨i, v, h₁, h₂⟩
  exacts [.inl (.inl hw'), .inl (.inr hw'), .inr (mem_iUnion.2 ⟨i, v, Prod.ext h₂ h₁⟩)]

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- **Over the middle cut no corner lies on either graph.** -/
theorem notMem_exchangeGraphs_of_corner (hM : M.IsDeligneMumford) (pt : M.space 0 3)
    {w : M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2)}
    (hw : w ∈ ⋃ i, range (cornerPair M g' (n + 2) i)) (hR : w.1 ∈ range (middleLift M pt)) :
    w.2 ≠ w.1 ∧ w.2 ≠ exchangeLast M g' (n + 2) w.1 := by
  obtain ⟨x, hx⟩ := hR
  obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hw
  have := not_isMiddle_cornerSnd hM i v (pt := pt) ⟨x, .inl hx.symm⟩
  refine ⟨fun he' => this ⟨x, .inl (he'.trans hx.symm)⟩, fun he' => this ⟨x, .inr ?_⟩⟩
  exact he'.trans (congrArg (exchangeLast M g' (n + 2)) hx.symm)

include he in
/-- **The two graphs deform away**: near them the pulled back cocycle of the graph is exact over
the middle cut. -/
theorem exists_killsRelCycles_graphs (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hs' : 2 < 2 * g' + (n + 2)) (pt : M.space 0 3)
    {T : singularCocyclesB ℂ (M.space g (n + 2) × M.space g' (n + 2 + 2)) ℂ
      (2 * (3 * g + (n + 2) - 3))}
    (hTg : IsGraphCocycle (A.isAtlas g' (n + 2 + 2)) (A.isAtlas g (n + 2))
      (M.glueNonsep (n := n + 2) h).hom T) :
    ∃ (uD : singularCochain (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2)) ℂ
        (2 * (3 * g + (n + 2) - 3))) (N : Set (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2))),
      IsOpen N ∧ range (middleLift M pt) ×ˢ univ ⊆ N ∧
      IsVanishingOn uD (exchangeGraphs M g' (n + 2))ᶜ ∧
      IsVanishingOn (uD - graphPull (M.glueNonsep (n := n + 2) h).hom T)
        (N \ ⋃ i, range (cornerPair M g' (n + 2) i)) ∧
      KillsRelCycles univ N uD := by
  obtain ⟨Lam, _, _, _, Φ, t₀, t₁, hne, hpath, hΦ, O, hO, hmem, hsol⟩ :=
    exists_deformation (n := n) hM h pt
  exact exists_killsRelCycles_middle (ξ := (M.glueNonsep (n := n + 2) h).hom)
    (k := 2 * (3 * g + (n + 2) - 3)) (by omega)
    (hTg.2.1.mono fun w hw => ⟨mem_univ w, by
      rintro ⟨p, rfl⟩
      exact hw rfl⟩)
    (mem_singularCocycles_iff.1 T.2) (L := middleLift M pt)
    (Function.LeftInverse.injective (g := forgetNew M hs')
      fun x => DFunLike.congr_fun (forgetNew_comp_middleLift hM hs' pt) x)
    (σ := exchangeLast M g' (n + 2)) isClosed_iUnion_range_cornerPair
    (fun w hw => mem_exchangeGraphs_or_corner he h hw)
    (fun w hw hR => notMem_exchangeGraphs_of_corner hM pt hw hR)
    (isAcyclicAt_of_isOrbifoldAtlas ((A.isAtlas g' (n + 2)).prod (A.isAtlas g' (n + 2 + 2))))
    (isAcyclicAt_of_isOrbifoldAtlas ((A.isAtlas g' (n + 2 + 2)).prod (A.isAtlas g' (n + 2 + 2))))
    hne hpath hΦ hO hmem hsol

end Geometry

section Values

variable (hM : M.IsDeligneMumford) (hT : CornerTests M) (h : g' + 1 = g) (hn : 1 ≤ n)
  (hs' : 2 < 2 * g' + (n + 2)) (pt : M.space 0 3) (hm : m + 2 = 3 * g' + (n + 2))
  {T : singularCocyclesB ℂ (M.space g (n + 2) × M.space g' (n + 2 + 2)) ℂ
    (2 * (3 * g + (n + 2) - 3))}
  (hTg : IsGraphCocycle (A.isAtlas g' (n + 2 + 2)) (A.isAtlas g (n + 2))
    (M.glueNonsep (n := n + 2) h).hom T)
include he hM hT hn hs' hTg

/-- **A germ vanishing near the two graphs and off the middle cut** has the sum of its integrals
over the families as value. -/
theorem fibreValue_eq_sum_corners_of_germ
    {c : singularCochain (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2)) ℂ (2 * m)}
    {v : singularCochain (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2)) ℂ
      (2 * (3 * g' + (n + 2 + 2) - 3) + 2 * (3 * g' + (n + 2 + 2) - 3))}
    (hv : IsGermExtension (graphPull (M.glueNonsep (n := n + 2) h).hom T)
      (fibreSet (M.glueNonsep (n := n + 2) h).hom (M.glueNonsep (n := n + 2) h).hom) c v)
    {M₀ : Set (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2))} (hM₀ : IsOpen M₀)
    (hsub₀ : exchangeGraphs M g' (n + 2) ∪ (range (middleLift M pt) ×ˢ univ)ᶜ ⊆ M₀)
    (hc0 : IsVanishingOn c M₀) :
    fibreValue (A.isAtlas g' (n + 2 + 2)) (A.isAtlas g' (n + 2 + 2)) v =
      ∑ᶠ i, pieceValue (fun i => A.isAtlas_cornerChart hm i) (cornerPair M g' (n + 2)) i c := by
  have hP := A.isAtlas g' (n + 2 + 2)
  set σ := exchangeLast M g' (n + 2)
  set ξ : C(M.space g' (n + 2 + 2), M.space g (n + 2)) := (M.glueNonsep (n := n + 2) h).hom
  have hgn : 2 < 2 * g + (n + 2) := by omega
  let Fx : Set (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2)) := {w | σ w.1 = w.1}
  have hFx : IsClosed Fx := isClosed_eq (σ.continuous.comp continuous_fst) continuous_fst
  have hS : IsClosed (fibreSet ξ ξ) :=
    isClosed_eq (ξ.continuous.comp continuous_fst) (ξ.continuous.comp continuous_snd)
  have hD : IsClosed (exchangeGraphs M g' (n + 2)) := isClosed_exchangeGraphs
  have hfix : ∀ w ∈ range (middleLift M (g' := g') (n := n) pt) ×ˢ univ, w ∉ Fx := by
    rintro w ⟨⟨x, hx⟩, -⟩ hw
    exact relabel_swap_middleLift_ne hM pt x x ((congrArg σ hx).trans (hw.trans hx.symm))
  obtain ⟨Nc, hNc, hSNc, hcc, -, -⟩ := id hv
  -- it is null near the small set
  obtain ⟨F, hF, hFcov⟩ := exists_cover_fibreSet_threeNodeSet (e := e g (n + 2)) (ξ := ξ)
    (p := ξ) hgn (m := m) (by omega) (by omega) (he.finite_fibre_glueNonsep h)
    (he.finite_fibre_glueNonsep h)
  have hA : IsCompact (fibreSet ξ ξ ∩ (exchangeGraphs M g' (n + 2) ∪ Fx)) :=
    (hS.inter (hD.union hFx)).isCompact
  have hB : IsCompact (fibreSet ξ ξ ∩ threeNodeSet (e g (n + 2)) ξ) :=
    (hS.inter (isClosed_threeNodeSet _ _ hgn)).isCompact
  obtain ⟨N', hN', hsub, hnull⟩ := exists_killsRelCycles_union_of_small (k := 2 * m) (by omega)
    hA hB hNc (inter_subset_left.trans hSNc) hcc hM₀
    (fun w hw => ⟨hsub₀ (hw.2.imp id fun hx hw' => hfix w hw' hx), hSNc hw.1⟩) hc0
    fun K hK hKB i hi => isExactNear_biUnion (2 * m - 1) F hF
      (fun _ _ w _ => isAcyclicAt_of_isOrbifoldAtlas (hP.prod hP) w) K hK (hKB.trans hFcov) i
      (by omega)
  refine fibreValue_eq_sum_of_denseTests _ (A.isAtlas g (n + 2)) _ _ (by omega) (by omega) hTg
    (cornerPair M g' (n + 2)) (fun i v => glueNonsep_cornerSnd he h i v)
    (S₁ := exchangeGraphs M g' (n + 2) ∪ Fx ∪ threeNodeSet (e g (n + 2)) ξ)
    ((hD.union hFx).union (isClosed_threeNodeSet _ _ hgn))
    (fun w hw => (mem_exchangeGraphs_or_corner he h hw.1).resolve_left
      fun hw' => hw.2 (.inl (.inl hw')))
    ?_ ?_ hv
    ⟨N', hN', fun w hw => hsub (hw.2.imp (fun h' => ⟨hw.1, h'⟩) fun h' => ⟨hw.1, h'⟩), hnull⟩
  · intro i l w w' hw heq
    refine (corner_eq_or_fixed he h (by omega) i l w w' (not_le.1 fun hle => hw (.inr ?_))
      (congrArg Prod.snd heq) (congrArg Prod.fst heq)).resolve_right fun hf => hw (.inl (.inr hf))
    show 3 ≤ moduliNodes (e g (n + 2) (ξ (cornerSnd M g' (n + 2) i w)))
    rw [show ξ (cornerSnd M g' (n + 2) i w) = ξ (cornerFst M g' (n + 2) i w) from
      (glueNonsep_cornerSnd he h i w).symm]
    exact hle
  · intro i O hO hne
    exact hT e he A g g' (n + 2) h (by omega) (by omega) m hm i O hO hne

/-- **On cocycles vanishing off the middle cut the fibre product is the families of corners.** -/
theorem fibreValue_cup_eq_sum_corners
    (φ : singularCocyclesB ℂ (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2)) ℂ (2 * m))
    (hφ : IsVanishingOn φ.1 (range (middleLift M pt) ×ˢ univ)ᶜ) :
    fibreValue (A.isAtlas g' (n + 2 + 2)) (A.isAtlas g' (n + 2 + 2))
        (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * (3 * g + (n + 2) - 3)) (2 * m)
          (2 * (3 * g' + (n + 2 + 2) - 3) + 2 * (3 * g' + (n + 2 + 2) - 3))
          (graphPull (M.glueNonsep (n := n + 2) h).hom T) φ.1) =
      ∑ᶠ i, pieceValue (fun i => A.isAtlas_cornerChart hm i) (cornerPair M g' (n + 2)) i φ.1 := by
  set hP := A.isAtlas g' (n + 2 + 2)
  set ξ : C(M.space g' (n + 2 + 2), M.space g (n + 2)) := (M.glueNonsep (n := n + 2) h).hom
  obtain ⟨uD, N, hN, hRN, hD0, hDu, hDk⟩ := exists_killsRelCycles_graphs he A hM h hs' pt hTg
  obtain ⟨c, v, hv, hval, ⟨M₀, hM₀, hsub₀, hc0⟩, hpc⟩ := exists_germ_of_exact_part
    (k := 2 * (3 * g + (n + 2) - 3)) (l := 2 * m)
    (n := 2 * (3 * g' + (n + 2 + 2) - 3) + 2 * (3 * g' + (n + 2 + 2) - 3))
    (by omega) (even_two_mul _) (by omega) (S := fibreSet ξ ξ)
    (isClosed_eq (ξ.continuous.comp continuous_fst) (ξ.continuous.comp continuous_snd))
    isClosed_iUnion_range_cornerPair isClosed_exchangeGraphs
    ((isCompact_range (middleLift M (g' := g') (n := n) pt).continuous).isClosed.prod
      isClosed_univ)
    (iUnion_subset fun i => range_subset_iff.2 fun w => glueNonsep_cornerSnd he h i w)
    (fun w hw => mem_exchangeGraphs_or_corner he h hw)
    (disjoint_left.2 fun w hw hw' =>
      hw'.1.elim (notMem_exchangeGraphs_of_corner hM pt hw.1 hw.2.1).1
        (notMem_exchangeGraphs_of_corner hM pt hw.1 hw.2.1).2)
    hN hRN (isRelCocycleOn_graphPull hP (A.isAtlas g (n + 2)) hTg (p := ξ)) hD0 hDu hDk
    (mem_singularCocycles_iff.1 φ.2) hφ
  rw [fibreValue, ← hval _ (singularChainBoundary_crossChain rfl
    hP.isIntegrationCycle.boundary_eq_zero hP.isIntegrationCycle.boundary_eq_zero)]
  refine (fibreValue_eq_sum_corners_of_germ he A hM hT h hn hs' pt hm hTg hv hM₀ hsub₀ hc0).trans
    (finsum_congr fun i => ?_)
  rw [pieceValue, pieceValue, hpc _ (cornerPair M g' (n + 2) i)
    (fun w => mem_iUnion.2 ⟨i, w, rfl⟩) _
    (A.isAtlas_cornerChart hm i).isIntegrationCycle.boundary_eq_zero]

/-- **The functional on classes carried by the middle cut sees the corners alone.** -/
theorem crossIntegral_mul_middleClass
    {k : ℕ} {t : singularCocyclesB ℂ (M.space g' (n + 2 + 2)) ℂ k}
    (ht : IsRelCocycleOn (range (middleLift M pt)) univ t.1)
    (C : ComplexCohomology (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2))) :
    (A.isAtlas g' (n + 2 + 2)).crossIntegral (A.isAtlas g' (n + 2 + 2))
        (ComplexCohomology.pullback
            ((M.glueNonsep (n := n + 2) h).hom.prodMap (ContinuousMap.id _))
            (ComplexCohomology.of _ (Submodule.Quotient.mk T)) *
          (C * pullFst (ComplexCohomology.of k (Submodule.Quotient.mk t)))) =
      ∑ i, (A.isAtlas_cornerChart hm i).integral (ComplexCohomology.pullback
        (cornerPair M g' (n + 2) i)
        (C * pullFst (ComplexCohomology.of k (Submodule.Quotient.mk t)))) := by
  classical
  set hP := A.isAtlas g' (n + 2 + 2)
  set hY := A.isAtlas g (n + 2)
  have hZ := fun i : CornerIndex g' (n + 2) => A.isAtlas_cornerChart hm i
  set ξ : C(M.space g' (n + 2 + 2), M.space g (n + 2)) := (M.glueNonsep (n := n + 2) h).hom
  let fst : C(M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2), M.space g' (n + 2 + 2)) :=
    ContinuousMap.fst
  let tP : singularCocyclesB ℂ (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2)) ℂ k :=
    singularCocycleMap ℂ ℂ k fst t
  have hfst : pullFst (Y := M.space g' (n + 2 + 2))
      (ComplexCohomology.of k (Submodule.Quotient.mk t)) =
        ComplexCohomology.of k (Submodule.Quotient.mk tP) := pullback_of_mk fst t
  rw [hfst]
  induction C using DirectSum.induction_on with
  | zero => simp
  | add C C' hC hC' => simp only [add_mul, mul_add, map_add, hC, hC', Finset.sum_add_distrib]
  | of j b =>
    rw [← DirectSum.lof_eq_of ℂ]
    change hP.crossIntegral hP (_ * (ComplexCohomology.of j b *
      ComplexCohomology.of k (Submodule.Quotient.mk tP))) =
        ∑ i, (hZ i).integral (ComplexCohomology.pullback (cornerPair M g' (n + 2) i)
          (ComplexCohomology.of j b * ComplexCohomology.of k (Submodule.Quotient.mk tP)))
    obtain ⟨φ₀, rfl⟩ := singularCohomologyB.exists_mk_eq b
    by_cases hj : j + k = 2 * m
    swap
    · refine ((congrArg (hP.crossIntegral hP) ((congrArg₂ (· * ·) (pullback_of_mk _ T)
        (of_mul_of_eq _ _)).trans (of_mul_of_eq _ _))).trans ?_).trans
          (Finset.sum_eq_zero fun i _ => (congrArg (hZ i).integral
            ((congrArg _ (of_mul_of_eq _ _)).trans (singularCohomologyRingMap_of ℂ _ _ _))).trans
              ((hZ i).integral_of_ne hj _)).symm
      rw [IsOrbifoldAtlas.crossIntegral, LinearMap.smul_apply, evalCycle_of_ne _ _ (by omega),
        smul_zero]
    obtain ⟨φ, hφ, hmul⟩ := exists_of_mul_of_mk hj φ₀ tP
    rw [hmul, crossIntegral_cup_eq hP hP ξ T (by omega) φ,
      ← finsum_eq_sum_of_fintype,
      finsum_congr fun i => integral_pullback_of hZ (cornerPair M g' (n + 2)) i φ]
    refine fibreValue_cup_eq_sum_corners he A hM hT h hn hs' pt hm hTg φ ?_
    rw [hφ]
    refine IsVanishingOn.cochainCupAux_right (LinearMap.mul ℂ ℂ) j (2 * m) φ₀.1 ?_
    rw [show tP.1 = singularCochainTransport ℂ fst k t.1 from
      (singularCochainTransport_eq_map fst t.1).symm]
    exact (isVanishingOn_transport fst ht.1).mono fun w hw =>
      ⟨mem_univ _, fun hw' => hw ⟨hw', mem_univ _⟩⟩

end Values

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- **Forgetting the two points commutes with exchanging the branches.** -/
theorem forgetNew_comp_exchangeLast (hM : M.IsDeligneMumford) (hs' : 2 < 2 * g' + (n + 2)) :
    (forgetNew M hs').comp (exchangeLast M g' (n + 2)) =
      (exchangeLast M g' n).comp (forgetNew M hs') := by
  have hπ : pairExchange n * Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 3)) =
      extendPerm (extendPerm (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))) *
        pairExchange n := by
    rw [Equiv.mul_swap_eq_swap_mul, extendPerm_swap, extendPerm_swap]
    congr 2 <;> simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]
  rw [forgetNew, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, exchangeLast,
    relabel_hom_comp, hπ, ← relabel_hom_comp, ← ContinuousMap.comp_assoc
      (M.forget (show 2 < 2 * g' + (n + 3) by omega)),
    forget_comp_relabel_extendPerm hM (show 2 < 2 * g' + (n + 3) by omega),
    ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc (M.forget hs'),
    forget_comp_relabel_extendPerm hM hs', ContinuousMap.comp_assoc]

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- **The pull-back of the push-forward seen on the middle cut**: it is that of the push-forward
with two further points, by the gluing with two spheres in the node. -/
theorem pullback_glueNonsep_eq_middle (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2)) (pt : M.space 0 3)
    (β : ComplexCohomology (M.space g n)) :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom β =
      ComplexCohomology.pullback (middleLift M pt)
        (ComplexCohomology.pullback (M.glueNonsep (n := n + 2) h).hom
          (ComplexCohomology.pullback (M.forget (show 2 < 2 * g + (n + 1) by omega))
            (ComplexCohomology.pullback (M.forget hs) β))) := by
  refine Eq.symm ((singularCohomologyRingMap_map ℂ _ _ _).trans ?_)
  refine (singularCohomologyRingMap_map ℂ _ _ _).trans ?_
  refine (singularCohomologyRingMap_map ℂ _ _ _).trans ?_
  rw [← forget_forget_comp_doubleSphere hM h hs hs' pt, ← glueNonsep_comp_middleLift h pt]

/-- **The push-forwards from the families of corners**, one for each family; those of the two
orders are equal for a class fixed by the exchange. -/
theorem isPushforward_corner (hM : M.IsDeligneMumford) (hm : m + 2 = 3 * g' + (n + 2))
    {z : ComplexCohomology (M.space g' (n + 2 + 2))}
    (hz : ComplexCohomology.pullback (exchangeLast M g' (n + 2)) z = z)
    {γ₁ : {z : Fin g' // (z : ℕ) + 1 = g'} → ComplexCohomology (M.space g' (n + 2 + 2))}
    {γ₂ : LegSplit g' (n + 2) 1 1 → ComplexCohomology (M.space g' (n + 2 + 2))}
    (hγ₁ : ∀ w : {z : Fin g' // (z : ℕ) + 1 = g'},
      IsPushforward (M.glueNonsep (n := n + 2 + 2) w.2).hom
        (M.integral (w.1 : ℕ) (n + 2 + 2 + 2)) (M.integral g' (n + 2 + 2))
        (ComplexCohomology.pullback (cornerSnd M g' (n + 2) (.inl w)) z) (γ₁ w))
    (hγ₂ : ∀ t : LegSplit g' (n + 2) 1 1,
      IsPushforward (labelGlue M t.genus_eq (splitPair t.label))
        (pairIntegral M t.genusFst (t.legs.card + 1 + 1) t.genusSnd (t.legsᶜ.card + 1 + 1))
        (M.integral g' (n + 2 + 2))
        (ComplexCohomology.pullback (cornerSnd M g' (n + 2) (.inr (t, false))) z) (γ₂ t))
    (i : CornerIndex g' (n + 2)) :
    IsPushforward (cornerFst M g' (n + 2) i) (A.isAtlas_cornerChart hm i).integral
      (M.integral g' (n + 2 + 2)) (ComplexCohomology.pullback (cornerSnd M g' (n + 2) i) z)
      (Sum.elim γ₁ (fun p => γ₂ p.1) i) := by
  rcases i with w | ⟨s, b⟩
  · obtain rfl : 3 * (w.1 : ℕ) + (n + 2 + 2 + 2) - 3 = m := by have := w.2; omega
    rw [show (A.isAtlas_cornerChart hm (.inl w)).integral =
        M.integral (w.1 : ℕ) (n + 2 + 2 + 2) from A.integral_eq _ _ (by omega)]
    exact hγ₁ w
  · have h₁ := s.stable_fst
    have h₂ := s.stable_snd
    rw [show (A.isAtlas_cornerChart hm (.inr (s, b))).integral = pairIntegral M s.genusFst
        (s.legs.card + 1 + 1) s.genusSnd (s.legsᶜ.card + 1 + 1) from
      A.integral_pairChart _ hM (by omega) (by omega)]
    refine (congrArg (fun x => IsPushforward _ _ _ x _) ?_).mp (hγ₂ s)
    cases b
    · rfl
    · refine (congrArg _ hz.symm).trans ((singularCohomologyRingMap_map ℂ _ _ z).trans ?_)
      rfl

/-- **The class of the middle cut**: supported on it, it turns integrals along the cut into
integrals over the curves with two further points. -/
theorem exists_middleClass (hM : M.IsDeligneMumford) (hn : 1 ≤ n) (hs' : 2 < 2 * g' + (n + 2))
    (pt : M.space 0 3) :
    ∃ t : singularCocyclesB ℂ (M.space g' (n + 2 + 2)) ℂ 4,
      IsRelCocycleOn (range (middleLift M pt)) univ t.1 ∧
      ∀ w c, M.integral g' (n + 2) (ComplexCohomology.pullback (middleLift M pt) w * c) =
        (A.isAtlas g' (n + 2 + 2)).integral (w * (ComplexCohomology.pullback (forgetNew M hs') c *
          ComplexCohomology.of 4 (Submodule.Quotient.mk t))) := by
  set hP := A.isAtlas g' (n + 2 + 2)
  obtain ⟨t₀, ht₀⟩ := (A.isAtlas g' (n + 2)).exists_isPushforward hP (middleLift M pt) (k := 4)
    (by omega) (by omega)
  obtain ⟨t, rfl, ht⟩ :=
    hP.exists_isRelCocycleOn_of_isPushforward (by omega) (k := 4) (by omega) ht₀
  refine ⟨t, ht, fun w c => ?_⟩
  have hπL : ComplexCohomology.pullback (middleLift M pt)
      (ComplexCohomology.pullback (forgetNew M hs') c) = c := by
    rw [singularCohomologyRingMap_map, forgetNew_comp_middleLift hM hs',
      singularCohomologyRingMap_id, AlgHom.id_apply]
  have h₁ := ht₀ (w * ComplexCohomology.pullback (forgetNew M hs') c)
  rw [one_mul, map_mul (ComplexCohomology.pullback (middleLift M pt)), hπL,
    A.integral_eq _ _ hs'] at h₁
  rw [← h₁]
  exact congrArg hP.integral
    ((commute_of_even ℂ ⟨2, rfl⟩ (Submodule.Quotient.mk t) _).eq.trans (mul_assoc _ _ _))

/-- **The pull-back of a push-forward as the functional of the fibre product**: the source of the
class tested against is the first factor, that of the class pushed forward the second. -/
theorem integral_pullback_mul_eq_fibreFunctional (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hs' : 2 < 2 * g' + (n + 2))
    {T : singularCocyclesB ℂ (M.space g (n + 2) × M.space g' (n + 2 + 2)) ℂ
      (2 * (3 * g + (n + 2) - 3))}
    (hTg : IsGraphCocycle (A.isAtlas g' (n + 2 + 2)) (A.isAtlas g (n + 2))
      (M.glueNonsep (n := n + 2) h).hom T)
    {z : ComplexCohomology (M.space g' (n + 2 + 2))} {β : ComplexCohomology (M.space g (n + 2))}
    (hβ : IsPushforward (M.glueNonsep (n := n + 2) h).hom (M.integral g' (n + 2 + 2))
      (M.integral g (n + 2)) z β) (ψ : ComplexCohomology (M.space g' (n + 2 + 2))) :
    (A.isAtlas g' (n + 2 + 2)).integral
        (ComplexCohomology.pullback (M.glueNonsep (n := n + 2) h).hom β * ψ) =
      (A.isAtlas g' (n + 2 + 2)).crossIntegral (A.isAtlas g' (n + 2 + 2))
        (ComplexCohomology.pullback
            ((M.glueNonsep (n := n + 2) h).hom.prodMap (ContinuousMap.id _))
            (ComplexCohomology.of _ (Submodule.Quotient.mk T)) *
          (pullSnd z * pullFst ψ)) := by
  have hsX : 2 < 2 * g' + (n + 2 + 2) := by omega
  have hsY : 2 < 2 * g + (n + 2) := by omega
  have := connectedSpace_space hM hsX
  have := connectedSpace_space hM hsY
  set hP := A.isAtlas g' (n + 2 + 2)
  set hY := A.isAtlas g (n + 2)
  have hPi : hP.integral = M.integral g' (n + 2 + 2) := A.integral_eq _ _ hsX
  have hYi : hY.integral = M.integral g (n + 2) := A.integral_eq _ _ hsY
  set ξ : C(M.space g' (n + 2 + 2), M.space g (n + 2)) := (M.glueNonsep (n := n + 2) h).hom
  set Γ := ComplexCohomology.pullback (ξ.prodMap (ContinuousMap.id _))
    (ComplexCohomology.of _ (Submodule.Quotient.mk T))
  let E : ComplexCohomology (M.space g' (n + 2 + 2) × M.space g' (n + 2 + 2)) →ₗ[ℂ] ℂ :=
    (hP.crossIntegral hP).comp (LinearMap.mulLeft ℂ Γ)
  have hE : ∀ k, Odd k → ∀ x, IsPureDegree k x → E x = 0 := by
    rintro k hk _ ⟨b, rfl⟩
    show hP.crossIntegral hP (Γ * ComplexCohomology.of k b) = 0
    refine (congrArg (hP.crossIntegral hP)
      ((congrArg (· * _) (pullback_of_mk _ T)).trans (of_mul_of_eq _ _))).trans ?_
    rw [IsOrbifoldAtlas.crossIntegral, LinearMap.smul_apply,
      evalCycle_of_ne _ _ (by obtain ⟨i, rfl⟩ := hk; omega), smul_zero]
  obtain ⟨β', hβ'⟩ := exists_isPushforward_space hM hsY ξ (M.integral g' (n + 2 + 2)) ψ
  have hκ : ∀ a b, (hY.prod hP).integral (pullFst a * pullSnd b) =
      1 * (hY.integral a * hP.integral b) := fun a b => by
    rw [hY.integral_prod hP, hY.crossIntegral_cross, one_mul]
  have hodd := integral_eq_zero_of_odd hM hsX
  show hP.integral (ComplexCohomology.pullback ξ β * ψ) = E (pullSnd z * pullFst ψ)
  rw [hPi, ← IsPushforward.apply_mul_left hodd (integral_eq_zero_of_odd hM hsY) hβ' β, hβ]
  obtain ⟨s, hs⟩ := exists_sum_degreePart z
  rw [hs, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := isPureDegree_degreePart p z
  rw [apply_mul_comm _ hodd hp, apply_mul_comm _ hE (hp.pullback _), ← hPi,
    integral_pullback_mul_eq_crossIntegral hP hY hP (by omega) hκ ξ ξ hTg.1
      (hPi.symm ▸ hYi.symm ▸ hβ') _, one_mul]
  rfl

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- **The self-intersection is the pull-back of the corners with two further points**, from the
tests of the corners. -/
theorem nonsepNonsepLifted_of_tests (hM : M.IsDeligneMumford) (hG : GluingBaseChange M)
    (hT : CornerTests M) : NonsepNonsepLifted M := by
  intro g g' n h hn hs' pt y hy γ₁ γ₂ hγ₁ hγ₂
  obtain ⟨e₀, -⟩ := id hM
  have : ∀ g n, T2Space (M.space g n) := fun g n => by
    have := t2Space g n
    exact (e₀ g n).symm.t2Space
  have : ∀ g n, CompactSpace (M.space g n) := compactSpace_space hM
  obtain ⟨e, he, ⟨A⟩⟩ := exists_familyAtlases M hM
  obtain ⟨m, hm⟩ : ∃ m, m + 2 = 3 * g' + (n + 2) := ⟨3 * g' + n, rfl⟩
  have hs : 2 < 2 * g + n := by omega
  set z := ComplexCohomology.pullback (forgetNew M hs') y
  have hz : ComplexCohomology.pullback (exchangeLast M g' (n + 2)) z = z := by
    refine (singularCohomologyRingMap_map ℂ _ _ y).trans ?_
    rw [forgetNew_comp_exchangeLast hM hs', ← singularCohomologyRingMap_map]
    exact congrArg _ hy
  have hβ := isPushforward_pullback_forgetNew hM hG h hs hs'
    (isPushforward_pushMap (exists_loopPush_space hM g n g' h hs') y)
  let γ : CornerIndex g' (n + 2) → ComplexCohomology (M.space g' (n + 2 + 2)) :=
    Sum.elim γ₁ fun p => γ₂ p.1
  have hγ := isPushforward_corner A hM hm hz hγ₁ hγ₂
  have hsum : ∑ z, γ₁ z + (2 : ℂ) • ∑ s, γ₂ s = ∑ i, γ i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.smul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun s _ => by simp [γ, two_smul])
  rw [pullback_glueNonsep_eq_middle hM h hs hs' pt, hsum, ← sub_eq_zero, ← map_sub]
  refine eq_zero_of_integral_mul hM hs' fun c => ?_
  obtain ⟨t, ht, hproj⟩ := exists_middleClass A hM hn hs' pt
  rw [hproj, sub_mul, map_sub, sub_eq_zero]
  obtain ⟨T, hTg⟩ := exists_isGraphCocycle (A.isAtlas g' (n + 2 + 2)) (A.isAtlas g (n + 2))
    (by omega) (M.glueNonsep (n := n + 2) h).hom
  have hC := crossIntegral_mul_middleClass he A hM hT h hn hs' pt hm hTg ht
    (pullSnd z * pullFst (ComplexCohomology.pullback (forgetNew M hs') c))
  rw [mul_assoc, ← map_mul] at hC
  refine (integral_pullback_mul_eq_fibreFunctional A hM h hs' hTg hβ _).trans (hC.trans ?_)
  rw [Finset.sum_mul, map_sum, A.integral_eq _ _ (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hγ i, map_mul]
  exact congrArg (A.isAtlas_cornerChart hm i).integral (congrArg₂ (· * ·)
    (singularCohomologyRingMap_map ℂ _ _ z) (singularCohomologyRingMap_map ℂ _ _ _))

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- **`NonsepNonsepLifted` holds on Deligne–Mumford data.** -/
theorem nonsepNonsepLifted_of_isDeligneMumford (hM : M.IsDeligneMumford)
    (hG : GluingBaseChange M) : NonsepNonsepLifted M :=
  nonsepNonsepLifted_of_tests hM hG (cornerTests_of_isDeligneMumford hM)

end StableMappingClass.Recon
