import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.TopHomology
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClassDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Manifold.SurfaceClass

/-!
# A separating surface is null-homologous

A two-sided closed surface that separates a closed connected orientable three-manifold cuts it
into two open sides overlapping in a collar. The fundamental class of the manifold comes from
neither side, as its local classes are generators, so the Mayer–Vietoris connecting map takes it
to a non-zero multiple of the class of the surface, which therefore dies in the manifold up to
torsion.

## Main results

* `Canon.singularHomologyMap_eq_zero_of_separating`
-/

noncomputable section

open Set Topology

namespace Canon

variable {N : Type} [TopologicalSpace N]

/-- A class of top degree that comes from a subspace missing a point is zero. -/
theorem singularHomologyMap_subtype_eq_zero [ConnectedSpace N] {m : ℕ} {a : singularHomology (m + 1) N}
    (ha : IsFundamentalClass (m + 1) N a) {U : Set N} {x : N} (hx : x ∉ U)
    (u : singularHomology (m + 1) U) :
    singularHomologyMap (m + 1) (subtypeInclusion U) u = 0 := by
  have := ha.1.t2Space
  have := ha.1.compactSpace
  obtain ⟨_⟩ := ha.1.exists_chartedSpace
  obtain ⟨z, rfl⟩ := cycleClass_surjective (X := N) (n := m) a
  obtain ⟨w, rfl⟩ := cycleClass_surjective (X := U) (n := m) u
  have hw : pushChain (subtypeInclusion U) (m + 1) w.1 ∈ singularCycles N m := by
    show singularBoundary N m _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary U m w.1 = 0 from w.2, map_zero]
  rw [singularHomologyMap_cycleClass (subtypeInclusion U) w hw]
  obtain ⟨k, hk⟩ := ha.bijective.2 (cycleClass N m ⟨_, hw⟩)
  obtain ⟨c, hc⟩ := (cycleClass_eq_zero_iff (k • z - ⟨_, hw⟩)).1
    (by rw [map_sub, map_zsmul]; exact sub_eq_zero.2 hk)
  have h1 : IsNullAway {x} (pushChain (subtypeInclusion U) (m + 1) w.1) :=
    isNullAway_of_mem
      (pushChain_mem (B := ({x} : Set N)ᶜ) (subtypeInclusion U)
        (fun (p : U) (hp : (p : N) = x) => hx (hp ▸ p.2)) _)
  obtain rfl : k = 0 := (ha.local_isomorphism x).2 k (by
    have h2 : IsNullAway {x} (k • z.1 - pushChain (subtypeInclusion U) (m + 1) w.1) := by
      rw [show k • z.1 - pushChain (subtypeInclusion U) (m + 1) w.1 =
        singularBoundary N (m + 1) c from hc.symm]
      exact isNullAway_boundary c
    simpa using h2.add h1)
  simpa using hk.symm

/-- A separating two-sided connected surface has sides with collar: two open sets that cover the
space, meet in a collar of the surface and each miss a point. -/
theorem IsTwoSided.exists_cover_of_not_isConnected [T2Space N] [ConnectedSpace N] {C : Set N}
    (h : IsTwoSided C) (hC : IsCompact C) (hCc : IsConnected C) (hsep : ¬ IsConnected Cᶜ) :
    ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ C ⊆ U ∩ V ∧ U ≠ univ ∧ V ≠ univ ∧
      ∃ r : C(↥(U ∩ V), C), ∃ s : C(C, ↥(U ∩ V)),
        (s.comp r).Homotopic (ContinuousMap.id _) ∧ ∀ x : C, ((s x : N)) = x := by
  obtain ⟨c, hc, hc0⟩ := h
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCc
  obtain ⟨x₀⟩ := (inferInstance : Nonempty C)
  have hval : Continuous fun p : C × Ioo (-1 : ℝ) 1 => (p.2 : ℝ) := by fun_prop
  have hmid : ∀ p, c p ∈ C ↔ (p.2 : ℝ) = 0 := fun p => by
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · simpa using (congrArg (fun q => (q.2 : ℝ)) (hc.injective (hc0 ⟨c p, hp⟩))).symm
    · rw [show p = (p.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext hp), hc0]
      exact p.1.2
  have hne : (Cᶜ : Set N).Nonempty :=
    ⟨c (x₀, ⟨1 / 2, by norm_num⟩), fun hp => by simpa using (hmid _).1 hp⟩
  obtain ⟨A, B, hA, hB, hAB, ⟨a, haC, haA⟩, ⟨b, hbC, hbB⟩, hd⟩ :
      ∃ A B : Set N, IsOpen A ∧ IsOpen B ∧ Cᶜ ⊆ A ∪ B ∧ (Cᶜ ∩ A).Nonempty ∧ (Cᶜ ∩ B).Nonempty ∧
        ¬ (Cᶜ ∩ (A ∩ B)).Nonempty := by
    have : ¬ IsPreconnected (Cᶜ : Set N) := fun hp => hsep ⟨hne, hp⟩
    simp only [IsPreconnected, not_forall] at this
    obtain ⟨A, B, h1, h2, h3, h4, h5, h6⟩ := this
    exact ⟨A, B, h1, h2, h3, h4, h5, h6⟩
  have hside : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Ioo (-1) 1 \ {0} →
      c '' {p | (p.2 : ℝ) ∈ I} ⊆ A ∨ c '' {p | (p.2 : ℝ) ∈ I} ⊆ B := by
    intro I hI hsub
    have hP : IsPreconnected (c '' {p | (p.2 : ℝ) ∈ I}) := by
      refine IsPreconnected.image ?_ _ hc.continuous.continuousOn
      rw [show {p : C × Ioo (-1 : ℝ) 1 | (p.2 : ℝ) ∈ I} = univ ×ˢ (Subtype.val ⁻¹' I) from
        Set.ext fun p => by simp]
      exact isPreconnected_univ.prod (hI.preimage_of_isOpenMap Subtype.val_injective
        isOpen_Ioo.isOpenMap_subtype_val (fun t ht => ⟨⟨t, (hsub ht).1⟩, rfl⟩))
    have hPC : c '' {p | (p.2 : ℝ) ∈ I} ⊆ Cᶜ := by
      rintro _ ⟨p, hp, rfl⟩ hpC
      exact (hsub hp).2 ((hmid p).1 hpC)
    by_contra hcon
    rw [not_or, not_subset, not_subset] at hcon
    obtain ⟨⟨p, hp, hpA⟩, ⟨q, hq, hqB⟩⟩ := hcon
    obtain ⟨y, hy, hy'⟩ := hP A B hA hB (hPC.trans hAB)
      ⟨q, hq, (hAB (hPC hq)).resolve_right hqB⟩ ⟨p, hp, (hAB (hPC hp)).resolve_left hpA⟩
    exact hd ⟨y, hPC hy, hy'⟩
  have hpos := hside (Ioo 0 1) isPreconnected_Ioo
    fun t ht => ⟨⟨by linarith [ht.1], ht.2⟩, ne_of_gt ht.1⟩
  have hneg := hside (Ioo (-1) 0) isPreconnected_Ioo
    fun t ht => ⟨⟨ht.1, by linarith [ht.2]⟩, ne_of_lt ht.2⟩
  -- not both halves of the collar lie on one side
  have hboth : ∀ A B : Set N, IsOpen A → IsOpen B → Cᶜ ⊆ A ∪ B → (Cᶜ ∩ B).Nonempty →
      ¬ (Cᶜ ∩ (A ∩ B)).Nonempty → c '' {p | (p.2 : ℝ) ∈ Ioo 0 1} ⊆ A →
      ¬ c '' {p | (p.2 : ℝ) ∈ Ioo (-1) 0} ⊆ A := by
    rintro A B hA hB hAB ⟨b, hbC, hbB⟩ hd hp hn
    obtain ⟨y, -, (⟨p, rfl⟩ | hyA), hyC, hyB⟩ := (isPreconnected_univ (α := N))
      (range c ∪ A) (Cᶜ ∩ B) (hc.isOpen_range.union hA) (hC.isClosed.isOpen_compl.inter hB)
      (fun y _ => (em (y ∈ C)).elim (fun hy => Or.inl (Or.inl ⟨_, hc0 ⟨y, hy⟩⟩))
        fun hy => (hAB hy).imp Or.inr fun h => ⟨hy, h⟩)
      ⟨c (x₀, ⟨0, by simp⟩), trivial, Or.inl (mem_range_self _)⟩ ⟨b, trivial, hbC, hbB⟩
    · rcases lt_trichotomy (p.2 : ℝ) 0 with h | h | h
      · exact hd ⟨_, hyC, hn ⟨p, ⟨p.2.2.1, h⟩, rfl⟩, hyB⟩
      · exact hyC ((hmid p).2 h)
      · exact hd ⟨_, hyC, hp ⟨p, ⟨h, p.2.2.2⟩, rfl⟩, hyB⟩
    · exact hd ⟨y, hyC, hyA, hyB⟩
  wlog hpA : c '' {p | (p.2 : ℝ) ∈ Ioo 0 1} ⊆ A generalizing A B a b
  · exact this B A hB hA (union_comm A B ▸ hAB) b hbC hbB (inter_comm A B ▸ hd) a haC haA
      (fun I h h' => (hside I h h').symm) hpos.symm hneg.symm (hpos.resolve_left hpA)
  have hnB : c '' {p | (p.2 : ℝ) ∈ Ioo (-1) 0} ⊆ B :=
    hneg.resolve_left (hboth A B hA hB hAB ⟨b, hbC, hbB⟩ hd hpA)
  let R : Set N := c '' {p | |(p.2 : ℝ)| < 1 / 2}
  have hR : IsOpen R := hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hCR : C ⊆ R := fun x hx => ⟨_, by simp, hc0 ⟨x, hx⟩⟩
  let U : Set N := (Cᶜ ∩ A) ∪ R
  let V : Set N := (Cᶜ ∩ B) ∪ R
  have hUV : U ∩ V = R := by
    refine subset_antisymm ?_ fun y hy => ⟨Or.inr hy, Or.inr hy⟩
    rintro y ⟨h1 | h1, h2 | h2⟩
    · exact absurd ⟨y, h1.1, h1.2, h2.2⟩ hd
    all_goals assumption
  have hout : ∀ p : C × Ioo (-1 : ℝ) 1, c p ∈ R → |(p.2 : ℝ)| < 1 / 2 := by
    rintro p ⟨q, hq, hqp⟩
    rwa [← hc.injective hqp]
  refine ⟨U, V, (hC.isClosed.isOpen_compl.inter hA).union hR,
    (hC.isClosed.isOpen_compl.inter hB).union hR, eq_univ_of_forall fun y => ?_,
    hUV.symm ▸ hCR, fun hU => ?_, fun hV => ?_, ?_⟩
  · by_cases hy : y ∈ C
    · exact Or.inl (Or.inr (hCR hy))
    · exact (hAB hy).imp (fun h => Or.inl ⟨hy, h⟩) fun h => Or.inl ⟨hy, h⟩
  · rcases (hU.symm ▸ mem_univ (c (x₀, ⟨-3 / 4, by norm_num⟩)) : _ ∈ U) with h | h
    · exact hd ⟨_, h.1, h.2, hnB ⟨_, by norm_num, rfl⟩⟩
    · exact absurd (hout _ h) (by norm_num)
  · rcases (hV.symm ▸ mem_univ (c (x₀, ⟨3 / 4, by norm_num⟩)) : _ ∈ V) with h | h
    · exact hd ⟨_, h.1, hpA ⟨_, by norm_num, rfl⟩, h.2⟩
    · exact absurd (hout _ h) (by norm_num)
  · let e := hc.isEmbedding.toHomeomorph
    have hsub : ∀ y : ↥(U ∩ V), (y : N) ∈ range c := fun y => by
      obtain ⟨p, -, hp⟩ := hUV.subset y.2
      exact ⟨p, hp⟩
    let inv : C(↥(U ∩ V), C × Ioo (-1 : ℝ) 1) :=
      ⟨fun y => e.symm ⟨y, hsub y⟩, e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    have hinv : ∀ y, c (inv y) = y := fun y =>
      congrArg Subtype.val (e.apply_symm_apply ⟨_, hsub y⟩)
    have hlt : ∀ y, |((inv y).2 : ℝ)| < 1 / 2 := fun y =>
      hout _ (hUV.subset ((hinv y).symm ▸ y.2))
    refine ⟨⟨fun y => (inv y).1, by fun_prop⟩,
      ⟨fun x => ⟨x, hUV.symm.subset (hCR x.2)⟩, by fun_prop⟩, ⟨?_⟩, fun x => rfl⟩
    refine
      { toFun := fun p => ⟨c ((inv p.2).1, ⟨(p.1 : ℝ) * (inv p.2).2, ?_⟩), hUV.symm.subset
          ⟨_, ?_, rfl⟩⟩
        continuous_toFun := ?_
        map_zero_left := fun y => Subtype.ext ?_
        map_one_left := fun y => Subtype.ext ?_ }
    · have h1 := (inv p.2).2.2
      have h2 := p.1.2.1
      have h3 := p.1.2.2
      constructor <;> nlinarith [h1.1, h1.2]
    · show |(p.1 : ℝ) * _| < 1 / 2
      rw [abs_mul, abs_of_nonneg p.1.2.1]
      nlinarith [hlt p.2, p.1.2.2, abs_nonneg ((inv p.2).2 : ℝ)]
    · exact ((hc.continuous.comp (((continuous_fst.comp inv.continuous).comp
        continuous_snd).prodMk (((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_subtype_val.comp (continuous_snd.comp inv.continuous)).comp
            continuous_snd)).subtype_mk _))).subtype_mk _)
    · show c ((inv y).1, _) = ((inv y).1 : N)
      simp only [Set.Icc.coe_zero, zero_mul]
      exact hc0 _
    · show c ((inv y).1, _) = (y : N)
      simp only [Set.Icc.coe_one, one_mul]
      exact hinv y

/-- **A separating surface is null-homologous** in a closed connected orientable three-manifold
whose second homology is torsion free. -/
theorem singularHomologyMap_eq_zero_of_separating [ConnectedSpace N]
    (hN : IsClosedTopologicalManifold 3 N) (ho : IsOrientableManifold 3 N)
    (htf : ∀ (k : ℤ) (x : singularHomology 2 N), k • x = 0 → k = 0 ∨ x = 0)
    {C : Set N} (h2 : IsTwoSided C) (hC : IsConnected C)
    (hsep : ¬ IsConnected Cᶜ) {c : singularHomology 2 C}
    (hc : IsFundamentalClass 2 C c) :
    singularHomologyMap 2 ⟨Subtype.val, continuous_subtype_val⟩ c = 0 := by
  have := hN.t2Space
  have := hN.compactSpace
  obtain ⟨a, ha⟩ := ho.exists_isFundamentalClass
    (manifoldBoundary_eq_empty_iff.2 hN.interior_eq_univ)
  have := hc.1.compactSpace
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hC
  obtain ⟨U, V, hU, hV, hcover, -, hUne, hVne, r, s, hsr, hs⟩ :=
    h2.exists_cover_of_not_isConnected (isCompact_iff_compactSpace.2 inferInstance)
      (isConnected_iff_connectedSpace.2 inferInstance) hsep
  set y := connectingMap hU hV hcover 2 ((reducedHomologyEquiv N 2).symm a)
  obtain ⟨k, hk⟩ := hc.bijective.2 (reducedHomologyEquiv C 1 (reducedMap r 2 y))
  let ι : C(C, N) := ⟨Subtype.val, continuous_subtype_val⟩
  have hzero : reducedMap ι 2 (reducedMap r 2 y) = 0 := by
    have h0 := (reducedMap_inclusion_connectingMap hU hV hcover
      ((reducedHomologyEquiv N 2).symm a)).1
    rw [← reducedMap_comp,
      show ι.comp r = ((subtypeInclusion (U ∩ V)).comp s).comp r from
        ContinuousMap.ext fun p => (hs (r p)).symm,
      ContinuousMap.comp_assoc,
      reducedMap_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hsr),
      show (subtypeInclusion (U ∩ V)).comp (ContinuousMap.id _) =
        (subtypeInclusion U).comp (ContinuousMap.inclusion inter_subset_left) from rfl,
      reducedMap_comp, h0, map_zero]
  have hk0 : k ≠ 0 := by
    rintro rfl
    have hr : reducedMap r 2 y = 0 := by simpa using hk.symm
    have hy : y = 0 := by
      rw [← reducedMap_id y, ← reducedMap_eq_of_homotopic hsr, reducedMap_comp, hr, map_zero]
    obtain ⟨u, v, huv⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcover hy
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hUne
    obtain ⟨x', hx'⟩ := (ne_univ_iff_exists_notMem _).1 hVne
    have he := congrArg (reducedHomologyEquiv N 2) huv
    rw [map_add, reducedHomologyEquiv_naturality, reducedHomologyEquiv_naturality,
      singularHomologyMap_subtype_eq_zero ha hx, singularHomologyMap_subtype_eq_zero ha hx',
      add_zero, AddEquiv.apply_symm_apply] at he
    exact one_ne_zero (ha.bijective.1 (a₁ := 1) (a₂ := 0) (by simp [← he]))
  refine (htf k _ ?_).resolve_left hk0
  rw [← map_zsmul, show k • c = _ from hk, ← reducedHomologyEquiv_naturality, hzero, map_zero]

end Canon

end
