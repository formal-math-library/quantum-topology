/-
A non-separating gluing pulled back by a separating one.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingCalculusOfParts
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Smooth
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.BaseChange
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.FamilyAtlases
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Nodes
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Strata

/-!
# Non-separating against separating gluing

A separating and a non-separating gluing meet in the curves with a loop on either side of a
separating node, once over the curves with two nodes.

## Main definitions

* `StableMappingClass.Recon.loopSideType`: the types of the two factors of the pieces.
* `StableMappingClass.Recon.NonsepSepTests M`: every piece has a test germ.

## Main results

* `exists_loopSide_of_glueNonsep_eq_labelGlue`, `loopSide_eq_of_notMem_boundary`: the pieces cover
  the fibre product, injectively over smooth factors.
* `glueNonsep_loopSideFst`: the two ways round a piece agree.
* `pullback_labelPush_eq_sum_of_tests`: the base change from a test germ for each piece.
* `nonsepSepPieces_of_tests`: the base change on Deligne–Mumford data.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g g' n g₁ n₁ g₂ n₂ : ℕ}

/-- The sides on which the loop can lie, with the genus left there. -/
abbrev LoopSide (g₁ g₂ : ℕ) : Type :=
  {z : Fin g₁ // (z : ℕ) + 1 = g₁} ⊕ {z : Fin g₂ // (z : ℕ) + 1 = g₂}

/-- The types of the two curves of a piece: the side of the loop has two more points. -/
def loopSideType (g₁ n₁ g₂ n₂ : ℕ) : LoopSide g₁ g₂ → (ℕ × ℕ) × ℕ × ℕ
  | .inl z => ((z.1, n₁ + 2 + 1), g₂, n₂ + 1)
  | .inr z => ((g₁, n₁ + 1), z.1, n₂ + 2 + 1)

variable (M : ModuliIntersectionData.{1})

/-- The product of the spaces of a piece. -/
abbrev LoopSideSpace (i : LoopSide g₁ g₂) : Type 1 :=
  M.space (loopSideType g₁ n₁ g₂ n₂ i).1.1 (loopSideType g₁ n₁ g₂ n₂ i).1.2 ×
    M.space (loopSideType g₁ n₁ g₂ n₂ i).2.1 (loopSideType g₁ n₁ g₂ n₂ i).2.2

/-- The map of a piece to the curves to be glued at the loop. -/
def loopSideFst (h : g' + 1 = g) (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    ∀ i : LoopSide g₁ g₂, C(LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i, M.space g' (n + 2))
  | .inl z => labelGlue M (show (z.1 : ℕ) + g₂ = g' by have := z.2; omega) (addPairLeft l)
  | .inr z => labelGlue M (show g₁ + (z.1 : ℕ) = g' by have := z.2; omega) (addPairRight l)

/-- The map of a piece to the pairs of curves to be glued at the separating node. -/
def loopSideSnd (g₁ n₁ g₂ n₂ : ℕ) :
    ∀ i : LoopSide g₁ g₂, C(LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i,
      M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))
  | .inl z => (glueNonsepNew M (n := n₁) z.2).prodMap (ContinuousMap.id _)
  | .inr z => (ContinuousMap.id _).prodMap (glueNonsepNew M (n := n₂) z.2)

variable {M} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) (h : g' + 1 = g) (hg : g₁ + g₂ = g)
  (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
include he

/-- **The pieces cover the fibre product.** -/
theorem exists_loopSide_of_glueNonsep_eq_labelGlue (x : M.space g' (n + 2))
    (y : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))
    (hxy : (M.glueNonsep (n := n) h).hom x = labelGlue M hg l y) :
    ∃ i w, loopSideSnd M g₁ n₁ g₂ n₂ i w = y ∧ loopSideFst M h hg l i w = x := by
  rcases he.exists_of_glueNonsep_eq_labelGlue h hxy with
    ⟨z, _, w, hx, hy⟩ | ⟨z, _, w, hx, hy⟩
  · exact ⟨.inl z, (w, y.2), Prod.ext hy rfl, hx⟩
  · exact ⟨.inr z, (y.1, w), Prod.ext rfl hy, hx⟩

/-- **The two ways round a piece agree.** -/
theorem glueNonsep_loopSideFst (i : LoopSide g₁ g₂)
    (w : LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i) :
    (M.glueNonsep (n := n) h).hom (loopSideFst M h hg l i w) =
      labelGlue M hg l (loopSideSnd M g₁ n₁ g₂ n₂ i w) := by
  obtain ⟨C, hx⟩ := exists_isPresentedIn (M := M) (e := e) (loopSideFst M h hg l i w)
  rcases i with z | z <;> obtain ⟨w₁, w₂⟩ := w
  · obtain ⟨a, b, V, hs⟩ := he.exists_isSplitAt_of_labelGlue (x₁ := w₁) (x₂ := w₂)
      (l := addPairLeft l) hx
    have h₁ := (he.presentedIn_glueNonsep (he.presentedIn_relabel hs.fst
      (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2)))) z.2).congr
      (P' := (C.nodePairs \ {s(a, b)}) ∩ V.sym2 ∪
        {s(C.mark (Fin.last n).castSucc, C.mark (Fin.last (n + 1)))})
      (by simp [cycleIcc_symm_one, cycleIcc_symm_two, addPairLeft_inl_last,
        addPairLeft_inl_castSucc_last])
      (m' := Fin.snoc (fun t => C.mark (l (Sum.inl t)).castSucc.castSucc) a) (fun t => by
        induction t using Fin.lastCases with
        | last => simp [cycleIcc_symm_zero]
        | cast t => simp [cycleIcc_symm_apply, addPairLeft_inl_castSucc]) rfl
    refine (he.presentedIn_glueNonsep hx h).eq ((he.presentedIn_labelGlue h₁ hs.snd
      Set.disjoint_sdiff_right hg l).congr ?_ (fun j => ?_) (Set.union_sdiff_cancel hs.subset))
    · simp only [Fin.snoc_last]
      rw [Set.union_right_comm _ {_} (_ ∩ (Set.univ \ V).sym2)]
      rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 hs.cover, Set.union_right_comm,
        Set.sdiff_union_self, Set.union_eq_left.2 (Set.singleton_subset_iff.2 hs.pair_mem)]
    · obtain ⟨t | t, rfl⟩ := l.surjective j
      · simp
      · simp [addPairLeft_inr]; rfl
  · obtain ⟨a, b, V, hs⟩ := he.exists_isSplitAt_of_labelGlue (x₁ := w₁) (x₂ := w₂)
      (l := addPairRight l) hx
    have h₂ := (he.presentedIn_glueNonsep (he.presentedIn_relabel hs.snd
      (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))) z.2).congr
      (P' := (C.nodePairs \ {s(a, b)}) ∩ (Set.univ \ V).sym2 ∪
        {s(C.mark (Fin.last n).castSucc, C.mark (Fin.last (n + 1)))})
      (by simp [cycleIcc_symm_one, cycleIcc_symm_two, addPairRight_inr_last,
        addPairRight_inr_castSucc_last])
      (m' := Fin.snoc (fun t => C.mark (l (Sum.inr t)).castSucc.castSucc) b) (fun t => by
        induction t using Fin.lastCases with
        | last => simp [cycleIcc_symm_zero]
        | cast t => simp [cycleIcc_symm_apply, addPairRight_inr_castSucc]) rfl
    refine (he.presentedIn_glueNonsep hx h).eq ((he.presentedIn_labelGlue hs.fst h₂
      Set.disjoint_sdiff_right hg l).congr ?_ (fun j => ?_) (Set.union_sdiff_cancel hs.subset))
    · simp only [Fin.snoc_last]
      rw [← Set.union_assoc (_ ∩ V.sym2)]
      rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 hs.cover, Set.union_right_comm,
        Set.sdiff_union_self, Set.union_eq_left.2 (Set.singleton_subset_iff.2 hs.pair_mem)]
    · obtain ⟨t | t, rfl⟩ := l.surjective j
      · simp [addPairRight_inl]; rfl
      · simp

/-- **They are met once at pairs of smooth curves.** -/
theorem loopSide_eq_of_notMem_boundary (i j : LoopSide g₁ g₂)
    (w : LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i) (w' : LoopSideSpace M (n₁ := n₁) (n₂ := n₂) j)
    (hw₁ : w.1 ∉ M.toModularGluingData.boundary _ _)
    (hw₂ : w.2 ∉ M.toModularGluingData.boundary _ _)
    (hη : loopSideSnd M g₁ n₁ g₂ n₂ j w' = loopSideSnd M g₁ n₁ g₂ n₂ i w)
    (hq : loopSideFst M h hg l j w' = loopSideFst M h hg l i w) :
    (⟨j, w'⟩ : Σ i, LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i) = ⟨i, w⟩ := by
  rcases i with z | z <;> rcases j with z' | z'
  · obtain rfl : z' = z := Subtype.ext (Fin.ext (by have := z.2; have := z'.2; omega))
    exact congrArg (Sigma.mk _)
      (he.labelGlue_eq_of_notMem_boundary (.inl (by omega)) hw₁ hw₂ hq.symm)
  · exact (hw₂ (Set.mem_of_eq_of_mem (congrArg Prod.snd hη).symm
      (glueNonsepNew_mem_boundary _ _))).elim
  · exact (hw₁ (Set.mem_of_eq_of_mem (congrArg Prod.fst hη).symm
      (glueNonsepNew_mem_boundary _ _))).elim
  · obtain rfl : z' = z := Subtype.ext (Fin.ext (by have := z.2; have := z'.2; omega))
    exact congrArg (Sigma.mk _)
      (he.labelGlue_eq_of_notMem_boundary (.inl (by omega)) hw₁ hw₂ hq.symm)

omit he in
/-- The dimensions of the pieces. -/
theorem loopSideType_dim (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : LoopSide g₁ g₂) :
    2 < 2 * (loopSideType g₁ n₁ g₂ n₂ i).1.1 + (loopSideType g₁ n₁ g₂ n₂ i).1.2 ∧
      2 < 2 * (loopSideType g₁ n₁ g₂ n₂ i).2.1 + (loopSideType g₁ n₁ g₂ n₂ i).2.2 ∧
      3 * (loopSideType g₁ n₁ g₂ n₂ i).1.1 + (loopSideType g₁ n₁ g₂ n₂ i).1.2 - 3 +
          (3 * (loopSideType g₁ n₁ g₂ n₂ i).2.1 + (loopSideType g₁ n₁ g₂ n₂ i).2.2 - 3) =
        3 * g + n - 5 := by
  have := card_labels l
  rcases i with z | z <;> have := z.2 <;> simp only [loopSideType] <;> omega

/-- **The base change from test germs**: the pull-back along the non-separating gluing of a
push-forward along the separating one is the sum of the push-forwards from the pieces, if every
piece has a test germ and the atlases have the given integrals. -/
theorem pullback_labelPush_eq_sum_of_tests (hM : M.IsDeligneMumford)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    [T2Space (M.space g' (n + 2))] [T2Space (M.space g n)]
    [T2Space (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))]
    [CompactSpace (M.space g' (n + 2))] [CompactSpace (M.space g n)]
    [CompactSpace (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))]
    [∀ i, T2Space (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) (i : LoopSide g₁ g₂))]
    [∀ i, CompactSpace (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) (i : LoopSide g₁ g₂))]
    {dX dY dP m : ℕ} (hdX : dX + 4 = 3 * g + n) (hdY : dY + 3 = 3 * g + n)
    (hdP : dP + 4 = 3 * g + n) (hm : m + 5 = 3 * g + n)
    {wX : M.space g' (n + 2) → ℕ} {cX : M.space g' (n + 2) → OrbifoldChart dX (M.space g' (n + 2))}
    {hX : IsOrbifoldAtlas wX cX} (hXi : hX.integral = M.integral g' (n + 2))
    {wY : M.space g n → ℕ} {cY : M.space g n → OrbifoldChart dY (M.space g n)}
    {hY : IsOrbifoldAtlas wY cY} (hYi : hY.integral = M.integral g n)
    {wP : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1) → ℕ}
    {cP : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1) →
      OrbifoldChart dP (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))}
    {hP : IsOrbifoldAtlas wP cP}
    (hPi : hP.integral = pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
    {wZ : ∀ i, LoopSideSpace M (n₁ := n₁) (n₂ := n₂) (i : LoopSide g₁ g₂) → ℕ}
    {cZ : ∀ i, LoopSideSpace M (n₁ := n₁) (n₂ := n₂) (i : LoopSide g₁ g₂) →
      OrbifoldChart m (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i)}
    {hZ : ∀ i, IsOrbifoldAtlas (wZ i) (cZ i)}
    (hZi : ∀ i, (hZ i).integral = pairIntegral M (loopSideType g₁ n₁ g₂ n₂ i).1.1
      (loopSideType g₁ n₁ g₂ n₂ i).1.2 (loopSideType g₁ n₁ g₂ n₂ i).2.1
      (loopSideType g₁ n₁ g₂ n₂ i).2.2)
    (htest : ∀ i, HasUnitTest hX hY hP hZ (M.glueNonsep (n := n) h).hom (labelGlue M hg l)
      (fun i => (loopSideSnd M g₁ n₁ g₂ n₂ i).prodMk (loopSideFst M h hg l i))
      (threeNodeSet (e g n) (M.glueNonsep (n := n) h).hom) i)
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)))
    (γ : ∀ _ : LoopSide g₁ g₂, ComplexCohomology (M.space g' (n + 2)))
    (hγ : ∀ i, IsPushforward (loopSideFst M h hg l i)
      (pairIntegral M (loopSideType g₁ n₁ g₂ n₂ i).1.1 (loopSideType g₁ n₁ g₂ n₂ i).1.2
        (loopSideType g₁ n₁ g₂ n₂ i).2.1 (loopSideType g₁ n₁ g₂ n₂ i).2.2)
      (M.integral g' (n + 2))
      (ComplexCohomology.pullback (loopSideSnd M g₁ n₁ g₂ n₂ i) y) (γ i)) :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (labelPush M hg l y) = ∑ i, γ i := by
  have hn := card_labels l
  have hsX : 2 < 2 * g' + (n + 2) := by omega
  have hsY : 2 < 2 * g + n := by omega
  have := connectedSpace_space hM hsX
  have := connectedSpace_space hM hsY
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂
  have : ∀ i, ConnectedSpace (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) (i : LoopSide g₁ g₂)) :=
    fun i => by
      have := connectedSpace_space hM (loopSideType_dim hg l h₁ h₂ i).1
      have := connectedSpace_space hM (loopSideType_dim hg l h₁ h₂ i).2.1
      infer_instance
  have hcov := exists_loopSide_of_glueNonsep_eq_labelGlue he h hg l
  have hκ : (hY.prod hX).integral = hY.crossIntegral hX := hY.integral_prod hX
  have hβ : IsPushforward (labelGlue M hg l) hP.integral hY.integral y (labelPush M hg l y) := by
    rw [hPi, hYi]
    exact isPushforward_pushMap (exists_labelPush_space hM g n _ _ _ _ hg l h₁ h₂) y
  have hγ' : ∀ i, IsPushforward (loopSideFst M h hg l i) (hZ i).integral hX.integral
      (ComplexCohomology.pullback (loopSideSnd M g₁ n₁ g₂ n₂ i) y) (γ i) := fun i => by
    rw [hZi, hXi]
    exact hγ i
  rw [← finsum_eq_sum_of_fintype]
  rcases eq_or_ne m 0 with hm0 | hm0
  · subst hm0
    have : ∀ i, Subsingleton (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) (i : LoopSide g₁ g₂)) :=
      fun i => (hZ i).subsingleton_of_dim_zero
    refine pullback_eq_sum_of_tests_points hX hY hP hZ (fun i => Classical.arbitrary _)
      (by omega) (by omega) rfl hκ (by omega) hcov (fun i T hT => ?_) hβ hγ'
    obtain ⟨c, v, hv, -, hne⟩ := htest i T hT
    exact ⟨c, v, hv, ⟨∅, isOpen_empty, by simp, killsRelCycles_empty _⟩, hne⟩
  refine pullback_eq_sum_of_tests hX hY hP hZ (by omega) (by omega) hm0 hκ (by omega)
    (glueNonsep_loopSideFst he h hg l) hcov (isClosed_threeNodeSet (e g n) _ hsY)
    (fun i j w w' hw hη hq => ?_)
    (exists_cover_fibreSet_threeNodeSet hsY (by omega) hm0 (he.finite_fibre_glueNonsep h)
      (he.finite_fibre_labelGlue hg l))
    (fun i => exists_cover_preimage_threeNodeSet hsY (by omega) hm0 (he.finite_fibre_glueNonsep h)
      fun x => by rcases i with z | z <;> exact he.finite_fibre_labelGlue _ _ x)
    htest hβ hγ'
  have hnodes : moduliNodes (e g n (M.glueNonsep (n := n) h (loopSideFst M h hg l i w))) < 3 :=
    not_le.1 hw
  rw [he.moduliNodes_glueNonsep] at hnodes
  have hsum : moduliNodes (e g' (n + 2) (loopSideFst M h hg l i w)) =
      moduliNodes (e _ _ w.1) + moduliNodes (e _ _ w.2) + 1 := by
    rcases i with z | z <;> exact he.moduliNodes_labelGlue _ _ w
  refine loopSide_eq_of_notMem_boundary he h hg l i j w w' ?_ ?_ hη hq <;>
    rw [← he.moduliNodes_eq_zero_iff] <;> omega

omit he

/-- **Every piece has a test germ**: for the atlases of Deligne–Mumford data and their products,
seen by that piece alone. -/
def NonsepSepTests (M : ModuliIntersectionData.{1}) : Prop :=
  ∀ [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)]
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n), IsGluingHomeomorph M e →
  ∀ (A : FamilyAtlases M e) g g' n (h : g' + 1 = g) g₁ n₁ g₂ n₂ (hg : g₁ + g₂ = g)
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (i : LoopSide g₁ g₂),
  HasUnitTest (A.isAtlas g' (n + 2)) (A.isAtlas g n)
    (A.isAtlas_pairChart (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂ + 1) rfl)
    (fun i : LoopSide g₁ g₂ => A.isAtlas_pairChart (loopSideType_dim hg l h₁ h₂ i).2.2)
    (M.glueNonsep (n := n) h).hom (labelGlue M hg l)
    (fun i => (loopSideSnd M g₁ n₁ g₂ n₂ i).prodMk (loopSideFst M h hg l i))
    (threeNodeSet (e g n) (M.glueNonsep (n := n) h).hom) i

/-- **Non-separating against separating gluing**, once every piece has a test germ. -/
theorem nonsepSepPieces_of_tests {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (htest : NonsepSepTests M) : NonsepSepPieces M := by
  intro g g' n h g₁ n₁ g₂ n₂ hg l h₁ h₂ y γ₁ γ₂ hγ₁ hγ₂
  obtain ⟨e₀, -⟩ := id hM
  have : ∀ g n, T2Space (M.space g n) := fun g n => by
    have := t2Space g n
    exact (e₀ g n).symm.t2Space
  have : ∀ g n, CompactSpace (M.space g n) := compactSpace_space hM
  obtain ⟨e, he, ⟨A⟩⟩ := exists_familyAtlases M hM
  have hn := card_labels l
  have hd := fun i => (loopSideType_dim hg l h₁ h₂ i).2.2
  refine (pullback_labelPush_eq_sum_of_tests he h hg l hM h₁ h₂ (by omega) (by omega) (by omega)
    (by omega) (hX := A.isAtlas g' (n + 2)) (A.integral_eq _ _ (by omega))
    (hY := A.isAtlas g n) (A.integral_eq _ _ (by omega))
    (hP := A.isAtlas_pairChart rfl) (A.integral_pairChart rfl hM h₁ h₂)
    (hZ := fun i => A.isAtlas_pairChart (hd i))
    (fun i => A.integral_pairChart (hd i) hM (loopSideType_dim hg l h₁ h₂ i).1
      (loopSideType_dim hg l h₁ h₂ i).2.1)
    (htest e he A g g' n h g₁ n₁ g₂ n₂ hg l h₁ h₂) y (Sum.elim γ₁ γ₂) (fun i => ?_)).trans
      (Fintype.sum_sum_type _)
  rcases i with z | z
  · exact hγ₁ z
  · exact hγ₂ z

end StableMappingClass.Recon
