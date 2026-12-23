import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Compressing.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# Boundary circles of compact surfaces

A compact connected surface with a null-homotopic boundary circle is contractible: a parallel
circle bounds a disc, which with the collar between the two is the whole surface. As the group of
a surface with boundary is torsion free, the boundary of a compact surface none of whose
components is simply connected is injective on fundamental groups.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.contractibleSpace_of_nullhomotopic_boundary`
* `Canon.IsTopologicalManifoldWithBoundary.isPi1Injective_manifoldBoundary_two`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- A compact connected surface with a null-homotopic boundary circle is contractible. -/
theorem IsTopologicalManifoldWithBoundary.contractibleSpace_of_nullhomotopic_boundary {S : Type*}
    [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    (h : IsTopologicalManifoldWithBoundary 2 S) (j : C(Circle, S)) (hji : Injective j)
    (hjb : ∀ z, j z ∈ manifoldBoundary 2 S)
    (hjo : IsOpen (Subtype.val ⁻¹' range j : Set (manifoldBoundary 2 S)))
    (hnull : j.Nullhomotopic) : ContractibleSpace S := by
  classical
  have := h.t2Space
  obtain ⟨U, k, -, hjU, hk, hk₀, hk₁, -⟩ := h.exists_collar (isCompact_range j.continuous)
  let jU : Circle → U := fun z => ⟨⟨j z, hjb z⟩, hjU _ (mem_range_self z)⟩
  have hjUc : Continuous jU := by fun_prop
  have hjUe : IsOpenEmbedding jU := by
    refine ⟨(hjUc.isClosedEmbedding fun z w e =>
      hji (congrArg (fun u : U => u.1.1) e)).isEmbedding, ?_⟩
    convert hjo.preimage (continuous_subtype_val : Continuous (Subtype.val : U → _)) using 1
    exact Subset.antisymm (range_subset_iff.2 fun z => ⟨z, rfl⟩) fun u ⟨z, hz⟩ =>
      ⟨z, Subtype.ext (Subtype.ext hz)⟩
  let K : Circle × Ico (0 : ℝ) 1 → S := k ∘ Prod.map jU id
  have hK : IsOpenEmbedding K := hk.comp (hjUe.prodMap IsOpenEmbedding.id)
  have hK₀ : ∀ z, K (z, ⟨0, by simp⟩) = j z := fun z => hk₀ (jU z)
  have hKb : ∀ p, K p ∈ manifoldBoundary 2 S → (p.2 : ℝ) = 0 := fun p hp => hk₁ _ hp
  let half : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  -- the parallel circle bounds a disc in the interior
  let R : C(Circle, manifoldInterior 2 S) := ⟨fun z => ⟨K (z, half), by_contra fun hb =>
    absurd (hKb _ hb) (by norm_num [half])⟩, (hK.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hKc : Continuous K := hK.continuous
  have hRn : R.Nullhomotopic := by
    refine h.nullhomotopic_interior R ?_
    obtain ⟨y, hy⟩ := hnull
    refine ⟨y, ContinuousMap.Homotopic.trans ⟨
      { toFun := fun q => K (q.2, ⟨(1 - (q.1 : ℝ)) / 2, by
          constructor <;> linarith [q.1.2.1, q.1.2.2]⟩)
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by
          simp only [Icc.coe_zero, sub_zero]
          rfl
        map_one_left := fun z => by
          simp only [Icc.coe_one, sub_self, zero_div]
          exact hK₀ z }⟩ hy⟩
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hRn
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let F' : ℂ → manifoldInterior 2 S := fun z =>
    if hz : e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then F ⟨e z, hz⟩ else R 1
  have hmem : ∀ z : closedBall (0 : ℂ) 1, e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z => by
      rw [mem_closedBall_zero_iff, e.norm_map]
      exact mem_closedBall_zero_iff.1 z.2
  have hF'c : ContinuousOn F' (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk hmem)).congr
      fun z => by
        show _ = dite _ _ _
        rw [dif_pos (hmem z)]
        rfl
  have hF'R : ∀ z : Circle, F' z = R z := fun z => by
    have hz : e (z : ℂ) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp [Circle.norm_coe]
    show dite _ _ _ = _
    rw [dif_pos hz]
    exact hF z hz
  have hR : F' '' sphere 0 1 = range R := Subset.antisymm
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (hF'R ⟨z, hz⟩).symm⟩)
    (by rintro _ ⟨z, rfl⟩; exact ⟨z, z.2, hF'R z⟩)
  have hX : HasPlaneCharts (manifoldInterior 2 S) :=
    hasPlaneCharts_of_manifoldInterior_eq_univ (manifoldInterior_manifoldInterior 2)
  obtain ⟨G, hG, hGR⟩ := exists_isDiscMap_of_injOn_sphere hX hF'c fun z hz w hw e' => by
    replace e' := (hF'R ⟨z, hz⟩).symm.trans (e'.trans (hF'R ⟨w, hw⟩))
    exact congrArg (fun u : Circle × Ico (0 : ℝ) 1 => (u.1 : ℂ))
      (hK.injective (congrArg Subtype.val e'))
  rw [hR] at hGR
  let g : ℂ → S := fun z => (G z : S)
  have hg : IsDiscMap g := ⟨continuous_subtype_val.comp_continuousOn hG.continuousOn,
    fun z hz w hw e' => hG.injOn hz hw (Subtype.ext e')⟩
  set D : Set S := g '' ball 0 1
  set Dc : Set S := g '' closedBall 0 1
  have hDo : IsOpen D := by
    rw [show D = Subtype.val '' (G '' ball 0 1) from (image_image _ _ _).symm]
    exact isOpen_manifoldInterior.isOpenMap_subtype_val _ (hG.isOpen_image_ball hX)
  have hDc : IsClosed Dc := hg.isCompact_image.isClosed
  have hrim : g '' sphere 0 1 = range fun z => K (z, half) := by
    rw [show g '' sphere 0 1 = Subtype.val '' (G '' sphere 0 1) from (image_image _ _ _).symm,
      hGR, ← range_comp]
    rfl
  have hDDc : Dc = D ∪ range fun z => K (z, half) := by
    rw [← hrim, ← image_union, ball_union_sphere]
  have hDrim : ∀ z, K (z, half) ∉ D := fun z hz => by
    obtain ⟨w, hw, hwe⟩ := hz
    obtain ⟨w', hw', hwe'⟩ := hrim.ge (mem_range_self z)
    obtain rfl := hg.injOn (ball_subset_closedBall hw) (sphere_subset_closedBall hw')
      (hwe.trans hwe'.symm)
    exact absurd (mem_ball_zero_iff.1 hw)
      (by rw [mem_sphere_zero_iff_norm.1 hw']; exact lt_irrefl 1)
  -- the two sides of the parallel circle in the collar
  have hside : ∀ J : Set (Ico (0 : ℝ) 1), IsPreconnected J → half ∉ J →
      K '' (univ ×ˢ J) ⊆ D ∨ K '' (univ ×ˢ J) ⊆ Dcᶜ := fun J hJ hhalf => by
    refine ((isPreconnected_univ.prod hJ).image K hKc.continuousOn).subset_or_subset hDo
      hDc.isOpen_compl (disjoint_compl_right.mono_left (hDDc ▸ subset_union_left)) ?_
    rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    by_cases hd : K (z, t) ∈ Dc
    · rcases hDDc.le hd with hd | ⟨w, hw⟩
      · exact Or.inl hd
      · obtain rfl : half = t := congrArg Prod.snd (hK.injective hw)
        exact absurd ht hhalf
    · exact Or.inr hd
  have hconn : ∀ s : Set ℝ, s ⊆ Ico 0 1 → IsPreconnected s →
      IsPreconnected (Subtype.val ⁻¹' s : Set (Ico (0 : ℝ) 1)) := fun s hs hs' =>
    IsInducing.subtypeVal.isPreconnected_image.1
      (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hs])
  have hN : ∀ p : Circle × Ico (0 : ℝ) 1, (p.2 : ℝ) < 1 / 2 → K p ∉ Dc := by
    have h' : K '' (univ ×ˢ (Subtype.val ⁻¹' Ico 0 (1 / 2))) ⊆ Dcᶜ := by
      refine (hside _ (hconn _ (Ico_subset_Ico le_rfl (by norm_num)) isPreconnected_Ico)
        (by simp [half])).resolve_left fun hsub => ?_
      obtain ⟨w, -, hw⟩ := hsub (mem_image_of_mem K
        (show ((1 : Circle), (⟨0, by simp⟩ : Ico (0 : ℝ) 1)) ∈ _ from ⟨trivial, by norm_num⟩))
      exact (hw.trans (hK₀ 1) ▸ hjb 1) (G w).2
    exact fun p hp => h' (mem_image_of_mem K ⟨trivial, p.2.2.1, hp⟩)
  have hM : ∀ p : Circle × Ico (0 : ℝ) 1, 1 / 2 < (p.2 : ℝ) → K p ∈ D := by
    obtain ⟨_, hq, q, rfl⟩ : (D ∩ range K).Nonempty := by
      have hcl : K (1, half) ∈ closure D := by
        obtain ⟨w, hw, hwe⟩ := hrim.ge (mem_range_self (1 : Circle))
        exact hwe ▸ hg.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hw).le
      rw [inter_comm]
      exact mem_closure_iff.1 hcl _ hK.isOpen_range (mem_range_self _)
    have hlt : 1 / 2 < (q.2 : ℝ) := by
      rcases lt_trichotomy (q.2 : ℝ) (1 / 2) with hlt | heq | hgt
      · exact absurd (hDDc.ge (Or.inl hq)) (hN q hlt)
      · exact absurd ((show q = (q.1, half) from Prod.ext rfl (Subtype.ext heq)) ▸ hq)
          (hDrim q.1)
      · exact hgt
    have h' : K '' (univ ×ˢ (Subtype.val ⁻¹' Ioo (1 / 2) 1)) ⊆ D := by
      refine (hside _ (hconn _ (Ioo_subset_Ico_self.trans (Ico_subset_Ico (by norm_num) le_rfl))
        isPreconnected_Ioo) (by simp [half])).resolve_right fun hsub => ?_
      exact hsub (mem_image_of_mem K ⟨trivial, hlt, q.2.2.2⟩) (hDDc.ge (Or.inl hq))
    exact fun p hp => h' (mem_image_of_mem K ⟨trivial, hp, p.2.2.2⟩)
  -- so the disc and the collar up to the circle are everything
  set Cl : Set S := K '' {p | (p.2 : ℝ) ≤ 1 / 2}
  have hClc : IsClosed Cl := by
    refine (IsCompact.image ?_ hKc).isClosed
    rw [show {p : Circle × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ 1 / 2} =
      univ ×ˢ (Subtype.val ⁻¹' Icc 0 (1 / 2)) from Set.ext fun p => by simp [p.2.2.1]]
    refine isCompact_univ.prod (IsInducing.subtypeVal.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (Icc_subset_Ico_right (by norm_num))]
    exact isCompact_Icc
  have hcov : Cl ∪ Dc = univ := by
    refine (IsClopen.eq_univ ⟨hClc.union hDc, ?_⟩ ⟨K (1, half),
      Or.inl ⟨_, le_refl (1 / 2 : ℝ), rfl⟩⟩)
    rw [show Cl ∪ Dc = range K ∪ D from ?_]
    · exact hK.isOpen_range.union hDo
    refine Subset.antisymm (union_subset (image_subset_range _ _ |>.trans subset_union_left) ?_) ?_
    · rw [hDDc]
      exact union_subset subset_union_right
        ((range_comp_subset_range (fun z => (z, half)) K).trans subset_union_left)
    · refine union_subset (range_subset_iff.2 fun p => ?_)
        ((hDDc ▸ subset_union_left : D ⊆ Dc).trans subset_union_right)
      rcases le_or_gt (p.2 : ℝ) (1 / 2) with hp | hp
      · exact Or.inl (mem_image_of_mem K hp)
      · exact Or.inr (hDDc.ge (Or.inl (hM p hp)))
  -- slide the collar to the disc, then shrink the disc
  have : Nonempty (Circle × Ico (0 : ℝ) 1) := ⟨(1, half)⟩
  classical
  let P := hK.toOpenPartialHomeomorph K
  let down : I × Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun q =>
    ⟨(1 - (q.1 : ℝ)) * min (q.2 : ℝ) (1 / 2) + q.1 * (1 / 2), by
      have := le_min q.2.2.1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have := min_le_right (q.2 : ℝ) (1 / 2)
      constructor <;> nlinarith [q.1.2.1, q.1.2.2]⟩
  let sl : I × S → S := fun q =>
    if q.2 ∈ Dc then q.2 else K ((P.symm q.2).1, down (q.1, (P.symm q.2).2))
  have hP : ∀ p, P.symm (K p) = p := fun p => P.left_inv (by simp [P])
  have hslK : ∀ u (p : Circle × Ico (0 : ℝ) 1), (p.2 : ℝ) ≤ 1 / 2 →
      sl (u, K p) = K (p.1, down (u, p.2)) := fun u p hp => by
    show (if K p ∈ Dc then K p else _) = _
    split_ifs with hd
    · refine congrArg K (Prod.ext rfl (Subtype.ext ?_))
      rw [le_antisymm hp (not_lt.1 fun hlt => hN p hlt hd)]
      simp only [down, le_antisymm hp (not_lt.1 fun hlt => hN p hlt hd), min_self]
      ring
    · rw [hP]
  have hslc : Continuous sl := by
    rw [← continuousOn_univ, show (univ : Set (I × S)) = univ ×ˢ Cl ∪ univ ×ˢ Dc by
      rw [← prod_union, hcov, univ_prod_univ]]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hClc) (isClosed_univ.prod hDc)
    · have hmaps : MapsTo Prod.snd (univ ×ˢ Cl : Set (I × S)) P.target := fun q hq => by
        simpa [P] using image_subset_range _ _ hq.2
      have hsy := P.continuousOn_symm.comp continuous_snd.continuousOn hmaps
      refine ((hKc.comp ((continuous_fst.comp continuous_snd).prodMk
        ((show Continuous down by fun_prop).comp (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd))))).comp_continuousOn
            (continuousOn_fst.prodMk hsy)).congr fun q hq => ?_
      obtain ⟨u, _⟩ := q
      obtain ⟨p, hp, rfl⟩ := hq.2
      simpa [hP] using hslK u p hp
    · exact continuousOn_snd.congr fun q hq => if_pos hq.2
  have hsl₀ : ∀ x, sl (0, x) = x := fun x => by
    rcases hcov.ge (mem_univ x) with ⟨p, hp, rfl⟩ | hx
    · rw [hslK 0 p hp]
      refine congrArg K (Prod.ext rfl (Subtype.ext ?_))
      show (1 - ((0 : I) : ℝ)) * min (p.2 : ℝ) (1 / 2) + ((0 : I) : ℝ) * (1 / 2) = p.2
      rw [min_eq_left (show (p.2 : ℝ) ≤ 1 / 2 from hp)]
      simp
    · exact if_pos hx
  have hsl₁ : ∀ x, sl (1, x) ∈ Dc := fun x => by
    rcases hcov.ge (mem_univ x) with ⟨p, hp, rfl⟩ | hx
    · rw [hslK 1 p hp, show down (1, p.2) = half from Subtype.ext (by simp [down, half])]
      exact hDDc.ge (Or.inr (mem_range_self p.1))
    · rw [show sl (1, x) = x from if_pos hx]
      exact hx
  have hinv := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hg.continuousOn hg.injOn
  let v : S → ℂ := fun x => invFunOn g (closedBall 0 1) (sl (1, x))
  have hv : ∀ q : I × S, (1 - (q.1 : ℝ)) • v q.2 ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [q.1.2.2])]
    exact mul_le_one₀ (by linarith [q.1.2.1]) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (invFunOn_mem (hsl₁ q.2)))
  have hvc : Continuous v := hinv.comp_continuous (hslc.comp (Continuous.prodMk_right 1)) hsl₁
  refine (contractible_iff_id_nullhomotopic S).2 ⟨g 0, ContinuousMap.Homotopic.trans
    (g := ⟨fun x => sl (1, x), hslc.comp (Continuous.prodMk_right 1)⟩)
    ⟨{ toFun := sl
       continuous_toFun := hslc
       map_zero_left := hsl₀
       map_one_left := fun x => rfl }⟩ ⟨
    { toFun := fun q => g ((1 - (q.1 : ℝ)) • v q.2)
      continuous_toFun := hg.continuousOn.comp_continuous (by fun_prop) hv
      map_zero_left := fun x => by
        simp only [Icc.coe_zero, sub_zero, one_smul]
        exact invFunOn_eq (hsl₁ x)
      map_one_left := fun x => by simp }⟩⟩

/-- The boundary of a compact surface none of whose components is simply connected is injective on
fundamental groups. -/
theorem IsTopologicalManifoldWithBoundary.isPi1Injective_manifoldBoundary_two {S : Type}
    [TopologicalSpace S] [CompactSpace S] (h : IsTopologicalManifoldWithBoundary 2 S)
    (hne : ∀ x : S, Nontrivial (FundamentalGroup S x)) :
    IsPi1Injective (manifoldBoundary 2 S) := by
  suffices key : ∀ a : C(Circle, manifoldBoundary 2 S), IsEmbedding a → IsClopen (range a) →
      Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 2 S, S)) (a 1)) by
    intro x
    obtain ⟨hA, ⟨ψ⟩⟩ := h.boundary_circles.2 x
    let a : C(Circle, manifoldBoundary 2 S) :=
      ⟨fun z => (ψ.symm (z * ψ ⟨x, mem_connectedComponent⟩)).1, by fun_prop⟩
    have hae : IsEmbedding a := IsEmbedding.subtypeVal.comp
      (ψ.symm.isEmbedding.comp (Homeomorph.mulRight _).isEmbedding)
    have har : range a = connectedComponent x := Subset.antisymm
      (range_subset_iff.2 fun z => Subtype.prop _) fun y hy =>
        ⟨ψ ⟨y, hy⟩ / ψ ⟨x, mem_connectedComponent⟩, by simp [a]⟩
    have h1 := key a hae (har ▸ hA)
    rwa [show a 1 = x by simp [a]] at h1
  intro a ha hac
  let ι : C(manifoldBoundary 2 S, S) := ⟨Subtype.val, continuous_subtype_val⟩
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  obtain ⟨l, rfl⟩ := (bijective_quotient_map_of_isClopen_range ha hac 1 1).2 q
  -- the component
  have : LocallyPathConnectedSpace S := h.locallyPathConnectedSpace
  set T : Set S := connectedComponent (a 1 : S)
  have hTc : IsClopen T := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let iT : C(T, S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hiT : IsOpenEmbedding iT := hTc.isOpen.isOpenEmbedding_subtypeVal
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc.isClosed.isCompact
  have hT : IsTopologicalManifoldWithBoundary 2 T := h.of_isOpenEmbedding hiT
  let b : C(Circle, T) := ⟨fun z => ⟨ι (a z), (isPreconnected_range
    (ι.comp a).continuous).subset_connectedComponent ⟨1, rfl⟩ ⟨z, rfl⟩⟩, by fun_prop⟩
  have hbb : ∀ z, b z ∈ manifoldBoundary 2 T := fun z =>
    (mem_manifoldBoundary_iff_of_isOpenEmbedding hiT (b z)).1 (a z).2
  have hbij := bijective_quotient_map_of_isClopen_range (j := iT) IsEmbedding.subtypeVal
    (show IsClopen (range (Subtype.val : T → S)) from Subtype.range_coe.symm ▸ hTc) (b 1) (b 1)
  have hbl : FundamentalGroup.map b 1 l = 1 := hbij.1 (by
    show (l.map b).map iT = (Path.Homotopic.Quotient.refl (b 1)).map iT
    rw [← Path.Homotopic.Quotient.map_comp]
    rw [← Path.Homotopic.Quotient.map_comp] at hq
    exact hq)
  have := hT.isFreeGroup_of_manifoldBoundary_nonempty ⟨_, hbb 1⟩ (b 1)
  have := isMulTorsionFree_of_isFreeGroup (G := FundamentalGroup T (b 1))
  obtain ⟨n, rfl⟩ := exists_zpow_circlePath l
  rw [map_zpow] at hbl
  rcases eq_or_ne n 0 with rfl | hn
  · exact map_one (FundamentalGroup.map a 1)
  exfalso
  have hg := zpow_left_injective hn (hbl.trans (one_zpow n).symm)
  have hturn : ((turnLoop.map b.continuous).circleCurve).Homotopic
      (Path.refl (b 1)).circleCurve :=
    homotopic_circleCurve (Path.Homotopic.Quotient.eq.1 hg)
  have hbn : b.Nullhomotopic := ⟨b 1, by
    convert hturn using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;> simp [Path.circleCurve_exp, turnLoop]⟩
  have hbo : IsOpen (Subtype.val ⁻¹' range b : Set (manifoldBoundary 2 T)) := by
    have hc : Continuous fun y : manifoldBoundary 2 T => (⟨iT y,
        (mem_manifoldBoundary_iff_of_isOpenEmbedding hiT y.1).2 y.2⟩ : manifoldBoundary 2 S) := by
      fun_prop
    convert hac.isOpen.preimage hc using 1
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, Subtype.ext (congrArg (fun w : T => (w : S)) hz)⟩,
      fun ⟨z, hz⟩ => ⟨z, Subtype.ext
        (congrArg (fun w : manifoldBoundary 2 S => (w : S)) hz)⟩⟩
  have := hT.contractibleSpace_of_nullhomotopic_boundary b (fun z w e =>
    ha.injective (Subtype.ext (congrArg (fun y : T => (y : S)) e))) hbb hbo hbn
  have : Subsingleton (FundamentalGroup S (a 1 : S)) :=
    Function.Surjective.subsingleton hbij.2
  exact not_subsingleton _ this

end Canon
