/-
A separating gluing pulled back by a non-separating one.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.FamilyAtlases
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Nodes
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.NonsepSep
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Strata

/-!
# Separating against non-separating gluing

The pull-back along a separating gluing of a push-forward along a non-separating one is the sum
of the push-forwards from the curves with a loop on either side of the node, each counted once,
as soon as each of these pieces has a test germ seen by it alone.

## Main results

* `pullback_labelGlue_loopPush_of_tests`: the base change on the pieces with the loop on a side.
* `isPushforward_loopSideSnd_of_relabel_fst`, `isPushforward_loopSideSnd_of_relabel_snd`: the
  pieces in the order of points of `SepNonsepPieces`.
* `sepNonsepPieces_of_tests`: the base change in that form.
-/

open DirectSum AlgebraicTopology Set ModuliIntersectionData StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

section Tests

variable {X Y P : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] [T2Space P] [CompactSpace P]
  {dX dY dP m : ℕ} {wX : X → ℕ} {cX : X → OrbifoldChart dX X} {wY : Y → ℕ}
  {cY : Y → OrbifoldChart dY Y} {wP : P → ℕ} {cP : P → OrbifoldChart dP P}
  {ι : Type} {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
  [∀ i, CompactSpace (Z i)] {wZ : ∀ i, Z i → ℕ} {cZ : ∀ i, Z i → OrbifoldChart m (Z i)}
  {hX : IsOrbifoldAtlas wX cX} {hY : IsOrbifoldAtlas wY cY} {hP : IsOrbifoldAtlas wP cP}
  {hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i)} {ξ : C(X, Y)} {p : C(P, Y)}
  {r : ∀ i, C(Z i, P × X)} {i : ι}

/-- A test germ off a set is one off every smaller set. -/
theorem HasUnitTest.mono {S S' : Set (P × X)} (h : HasUnitTest hX hY hP hZ ξ p r S i)
    (hS : S' ⊆ S) : HasUnitTest hX hY hP hZ ξ p r S' i := fun T hT =>
  let ⟨c, v, hcv, ⟨N, hN, hSN, hk⟩, hrest⟩ := h T hT
  ⟨c, v, hcv, ⟨N, hN, (inter_subset_inter_right _ hS).trans hSN, hk⟩, hrest⟩

end Tests

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  {g g' n g₁ n₁ g₂ n₂ : ℕ}

/-- The fibres of the map of a piece to the pairs of curves are finite. -/
theorem finite_fibre_loopSideSnd (he : IsGluingHomeomorph M e) (i : LoopSide g₁ g₂)
    (x : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :
    {w : LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i | loopSideSnd M g₁ n₁ g₂ n₂ i w = x}.Finite := by
  have hnew : ∀ {g k z : ℕ} (h : z + 1 = g) (y : M.space g (k + 1)),
      {w : M.space z (k + 2 + 1) | glueNonsepNew M (n := k) h w = y}.Finite := fun {g k z} h y =>
    (he.finite_fibre_glueNonsep h y).preimage (Function.LeftInverse.injective
      (g := fun v => M.relabel (g := z) (n := k + 3)
        (Fin.cycleIcc (Fin.last k).castSucc.castSucc (Fin.last (k + 2)))⁻¹ v)
      fun v => relabel_inv_apply _ v).injOn
  rcases i with z | z
  · exact finite_fibre_prodMap_id (hnew z.2) x
  · exact finite_fibre_id_prodMap (hnew z.2) x

/-- **Separating against non-separating gluing from test germs.** -/
theorem pullback_labelGlue_loopPush_of_tests (hM : M.IsDeligneMumford)
    (he : IsGluingHomeomorph M e) [∀ g n, T2Space (M.space g n)]
    [∀ g n, CompactSpace (M.space g n)] (h : g' + 1 = g) (hg : g₁ + g₂ = g)
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    {dX dY dP m : ℕ} (hdX : dX + 1 = dY) (hdP : dP + 1 = dY) (hdY : dY = 3 * g + n - 3)
    (hm : m + 2 = dY) {wX : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1) → ℕ}
    {cX : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1) →
      OrbifoldChart dX (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hX : IsOrbifoldAtlas wX cX) (hXI : hX.integral = pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
    {wY : M.space g n → ℕ} {cY : M.space g n → OrbifoldChart dY (M.space g n)}
    (hY : IsOrbifoldAtlas wY cY) (hYI : hY.integral = M.integral g n)
    {wP : M.space g' (n + 2) → ℕ} {cP : M.space g' (n + 2) → OrbifoldChart dP (M.space g' (n + 2))}
    (hP : IsOrbifoldAtlas wP cP) (hPI : hP.integral = M.integral g' (n + 2))
    {wZ : ∀ i : LoopSide g₁ g₂, LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i → ℕ}
    {cZ : ∀ i : LoopSide g₁ g₂, LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i →
      OrbifoldChart m (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i)}
    (hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i))
    (hZI : ∀ i, (hZ i).integral = pairIntegral M (loopSideType g₁ n₁ g₂ n₂ i).1.1
      (loopSideType g₁ n₁ g₂ n₂ i).1.2 (loopSideType g₁ n₁ g₂ n₂ i).2.1
      (loopSideType g₁ n₁ g₂ n₂ i).2.2)
    (htest : ∀ i, HasUnitTest hX hY hP hZ (labelGlue M hg l) (M.glueNonsep (n := n) h).hom
      (fun i => (loopSideFst M h hg l i).prodMk (loopSideSnd M g₁ n₁ g₂ n₂ i))
      (threeNodeSet (e g n) (labelGlue M hg l)) i)
    (y : ComplexCohomology (M.space g' (n + 2)))
    {γ : LoopSide g₁ g₂ → ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hγ : ∀ i, IsPushforward (loopSideSnd M g₁ n₁ g₂ n₂ i)
      (pairIntegral M (loopSideType g₁ n₁ g₂ n₂ i).1.1 (loopSideType g₁ n₁ g₂ n₂ i).1.2
        (loopSideType g₁ n₁ g₂ n₂ i).2.1 (loopSideType g₁ n₁ g₂ n₂ i).2.2)
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback (loopSideFst M h hg l i) y) (γ i)) :
    ComplexCohomology.pullback (labelGlue M hg l) (loopPush M h y) = ∑ i, γ i := by
  have hl := card_labels l
  have hgn : 2 < 2 * g + n := by omega
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂
  have := connectedSpace_space hM hgn
  have (i : LoopSide g₁ g₂) : ConnectedSpace (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i) := by
    have := connectedSpace_space hM (loopSideType_dim hg l h₁ h₂ i).1
    have := connectedSpace_space hM (loopSideType_dim hg l h₁ h₂ i).2.1
    infer_instance
  have hκ := hY.integral_prod hX
  have hcov : ∀ x w, labelGlue M hg l x = (M.glueNonsep (n := n) h).hom w →
      ∃ i z, loopSideFst M h hg l i z = w ∧ loopSideSnd M g₁ n₁ g₂ n₂ i z = x := fun x w hxw =>
    let ⟨i, z, hx, hw⟩ := exists_loopSide_of_glueNonsep_eq_labelGlue he h hg l w x hxw.symm
    ⟨i, z, hw, hx⟩
  have hβ : IsPushforward (M.glueNonsep (n := n) h).hom hP.integral hY.integral y
      (loopPush M h y) := by
    rw [hPI, hYI]
    exact isPushforward_pushMap (exists_loopPush_space hM g n g' h (by omega)) y
  have hγ' : ∀ i, IsPushforward (loopSideSnd M g₁ n₁ g₂ n₂ i) (hZ i).integral hX.integral
      (ComplexCohomology.pullback (loopSideFst M h hg l i) y) (γ i) := fun i => by
    rw [hZI, hXI]
    exact hγ i
  rw [← finsum_eq_sum_of_fintype]
  rcases eq_or_ne m 0 with hm0 | hm0
  · have (i : LoopSide g₁ g₂) : Subsingleton (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i) := by
      obtain ⟨s₁, s₂, hd⟩ := loopSideType_dim hg l h₁ h₂ i
      have h03 := subsingleton_space_zero_three hM
      obtain ⟨a₁, b₁⟩ : (loopSideType g₁ n₁ g₂ n₂ i).1.1 = 0 ∧
          (loopSideType g₁ n₁ g₂ n₂ i).1.2 = 3 := by omega
      obtain ⟨a₂, b₂⟩ : (loopSideType g₁ n₁ g₂ n₂ i).2.1 = 0 ∧
          (loopSideType g₁ n₁ g₂ n₂ i).2.2 = 3 := by omega
      rw [LoopSideSpace, a₁, b₁, a₂, b₂]
      infer_instance
    exact pullback_eq_sum_of_tests_points hX hY hP hZ (fun i => Classical.arbitrary _)
      (by omega) (by omega) hm0 hκ (by omega) hcov
      (fun i => (htest i).mono (empty_subset _)) hβ hγ'
  · refine pullback_eq_sum_of_tests hX hY hP hZ (by omega) (by omega) hm0 hκ (by omega)
      (fun i z => (glueNonsep_loopSideFst he h hg l i z).symm) hcov
      (isClosed_threeNodeSet (e g n) _ hgn) (fun i j z z' hz hF hS => ?_)
      (exists_cover_fibreSet_threeNodeSet hgn (by omega) hm0 (he.finite_fibre_labelGlue hg l)
        (he.finite_fibre_glueNonsep h))
      (fun i => exists_cover_preimage_threeNodeSet hgn (by omega) hm0
        (he.finite_fibre_labelGlue hg l) (finite_fibre_loopSideSnd he i))
      htest hβ hγ'
    have hsmall : moduliNodes (e g n (labelGlue M hg l (loopSideSnd M g₁ n₁ g₂ n₂ i z))) < 3 :=
      not_le.1 hz
    rw [← glueNonsep_loopSideFst he h hg l i z, he.moduliNodes_glueNonsep] at hsmall
    rcases i with i | i <;> simp only [loopSideFst] at hsmall <;>
      erw [he.moduliNodes_labelGlue] at hsmall <;>
      refine loopSide_eq_of_notMem_boundary he h hg l _ j z z' ?_ ?_ hS hF <;>
      refine he.moduliNodes_eq_zero_iff.1 ?_ <;> simp only [loopSideType] at * <;> omega

/-- A push-forward from a piece, its loop side relabelled. -/
theorem isPushforward_loopSideSnd_of_relabel_fst (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (z : {z : Fin g₁ // (z : ℕ) + 1 = g₁})
    {y : ComplexCohomology (M.space g' (n + 2))}
    {γ : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hγ : IsPushforward ((M.glueNonsep (n := n₁ + 1) z.2).hom.prodMap (ContinuousMap.id _))
      (pairIntegral M (z.1 : ℕ) (n₁ + 1 + 2) g₂ (n₂ + 1))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback
        ((labelGlue M (show (z.1 : ℕ) + g₂ = g' by have := z.2; omega) (addPairLeft l)).comp
          ((M.relabel (g := (z.1 : ℕ))
            (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2)))⁻¹).hom.prodMap
              (ContinuousMap.id _))) y) γ) :
    IsPushforward (loopSideSnd M g₁ n₁ g₂ n₂ (.inl z))
      (pairIntegral M (z.1 : ℕ) (n₁ + 2 + 1) g₂ (n₂ + 1)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback (loopSideFst M h hg l (.inl z)) y) γ := by
  intro a
  set σ := Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2))
  set R := (M.relabel (g := (z.1 : ℕ)) σ⁻¹).hom.prodMap
    (ContinuousMap.id (M.space g₂ (n₂ + 1)))
  have hR : (loopSideSnd M g₁ n₁ g₂ n₂ (.inl z)).comp R =
      (M.glueNonsep (n := n₁ + 1) z.2).hom.prodMap (ContinuousMap.id _) :=
    ContinuousMap.ext fun w => Prod.ext (congrArg (M.glueNonsep (n := n₁ + 1) z.2).hom
      (relabel_apply_inv σ w.1)) rfl
  have hint := pairIntegral_relabel_space hM (z.1 : ℕ) (n₁ + 2 + 1) g₂ (n₂ + 1)
    (by have := z.2; omega) h₂ σ⁻¹ 1
  rw [M.relabel_one] at hint
  refine (hγ a).trans (Eq.trans ?_ (hint
    (ComplexCohomology.pullback (loopSideFst M h hg l (.inl z)) y *
      ComplexCohomology.pullback (loopSideSnd M g₁ n₁ g₂ n₂ (.inl z)) a)))
  refine congrArg _ ((congrArg₂ (· * ·) ?_ ?_).trans
    (map_mul (ComplexCohomology.pullback R) _ _).symm)
  · exact (singularCohomologyRingMap_map ℂ _ R y).symm
  · rw [← hR]
    exact (singularCohomologyRingMap_map ℂ _ R a).symm

/-- The same on the other side. -/
theorem isPushforward_loopSideSnd_of_relabel_snd (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (z : {z : Fin g₂ // (z : ℕ) + 1 = g₂})
    {y : ComplexCohomology (M.space g' (n + 2))}
    {γ : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    (hγ : IsPushforward ((ContinuousMap.id _).prodMap (M.glueNonsep (n := n₂ + 1) z.2).hom)
      (pairIntegral M g₁ (n₁ + 1) (z.1 : ℕ) (n₂ + 1 + 2))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback
        ((labelGlue M (show g₁ + (z.1 : ℕ) = g' by have := z.2; omega) (addPairRight l)).comp
          ((ContinuousMap.id _).prodMap (M.relabel (g := (z.1 : ℕ))
            (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))⁻¹).hom)) y) γ) :
    IsPushforward (loopSideSnd M g₁ n₁ g₂ n₂ (.inr z))
      (pairIntegral M g₁ (n₁ + 1) (z.1 : ℕ) (n₂ + 2 + 1)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback (loopSideFst M h hg l (.inr z)) y) γ := by
  intro a
  set σ := Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2))
  set R := (ContinuousMap.id (M.space g₁ (n₁ + 1))).prodMap (M.relabel (g := (z.1 : ℕ)) σ⁻¹).hom
  have hR : (loopSideSnd M g₁ n₁ g₂ n₂ (.inr z)).comp R =
      (ContinuousMap.id _).prodMap (M.glueNonsep (n := n₂ + 1) z.2).hom :=
    ContinuousMap.ext fun w => Prod.ext rfl (congrArg (M.glueNonsep (n := n₂ + 1) z.2).hom
      (relabel_apply_inv σ w.2))
  have hint := pairIntegral_relabel_space hM g₁ (n₁ + 1) (z.1 : ℕ) (n₂ + 2 + 1)
    h₁ (by have := z.2; omega) 1 σ⁻¹
  rw [M.relabel_one] at hint
  refine (hγ a).trans (Eq.trans ?_ (hint
    (ComplexCohomology.pullback (loopSideFst M h hg l (.inr z)) y *
      ComplexCohomology.pullback (loopSideSnd M g₁ n₁ g₂ n₂ (.inr z)) a)))
  refine congrArg _ ((congrArg₂ (· * ·) ?_ ?_).trans
    (map_mul (ComplexCohomology.pullback R) _ _).symm)
  · exact (singularCohomologyRingMap_map ℂ _ R y).symm
  · rw [← hR]
    exact (singularCohomologyRingMap_map ℂ _ R a).symm

/-- **`SepNonsepPieces` from a test germ on each piece.** -/
theorem sepNonsepPieces_of_tests (hM : M.IsDeligneMumford) [∀ g n, T2Space (M.space g n)]
    [∀ g n, CompactSpace (M.space g n)] (he : IsGluingHomeomorph M e) (A : FamilyAtlases M e)
    (htest : ∀ g g' n g₁ n₁ g₂ n₂ (h : g' + 1 = g) (hg : g₁ + g₂ = g)
      (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
      (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : LoopSide g₁ g₂),
      HasUnitTest (A.isAtlas_pairChart (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂ + 1) rfl)
        (A.isAtlas g n) (A.isAtlas g' (n + 2))
        (fun j => A.isAtlas_pairChart (loopSideType_dim hg l h₁ h₂ j).2.2) (labelGlue M hg l)
        (M.glueNonsep (n := n) h).hom
        (fun j => (loopSideFst M h hg l j).prodMk (loopSideSnd M g₁ n₁ g₂ n₂ j))
        (threeNodeSet (e g n) (labelGlue M hg l)) i) :
    SepNonsepPieces M := by
  intro g' g₁ n₁ g₂ n₂ h h₁ h₂ y γ₁ γ₂ hγ₁ hγ₂
  rw [← labelGlue_blockLabel]
  have hdim := loopSideType_dim (g₁ := g₁) (g₂ := g₂) rfl
    (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)) h₁ h₂
  refine (pullback_labelGlue_loopPush_of_tests hM he h rfl _ h₁ h₂ (by omega) (by omega) rfl
    (by omega) (A.isAtlas_pairChart rfl) (A.integral_pairChart rfl hM h₁ h₂)
    (A.isAtlas _ _) (A.integral_eq _ _ (by omega)) (A.isAtlas _ _) (A.integral_eq _ _ (by omega))
    (fun j => A.isAtlas_pairChart (hdim j).2.2)
    (fun j => A.integral_pairChart _ hM (hdim j).1 (hdim j).2.1)
    (htest _ g' _ g₁ n₁ g₂ n₂ h rfl _ h₁ h₂) y (γ := Sum.elim γ₁ γ₂) ?_).trans
    (Fintype.sum_sum_type _)
  rintro (z | z)
  · exact isPushforward_loopSideSnd_of_relabel_fst hM h rfl _ h₁ h₂ z (hγ₁ z)
  · exact isPushforward_loopSideSnd_of_relabel_snd hM h rfl _ h₁ h₂ z (hγ₂ z)

end StableMappingClass.Recon
