/-
The images of the sections and their preimages under gluing.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSection
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Images
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionCommutes

/-!
# Where gluing meets the sections

A curve lies on the section at the point `i` exactly when the component of its last point is a
sphere with three special points, one of them the point `i`.  Gluing at another point changes
neither that component nor its special points, so the preimage of a section under gluing is the
section of the piece.

## Main definitions

* `StableMappingClass.Recon.HasSphereTail`: the component of one point is a sphere with three
  special points, one of them a second given point.

## Main results

* `mk_mem_range_moduliSection_iff`: the image of a section.
* `mem_range_moduliSection_of_glueSepMap_left`, `mem_range_moduliSection_of_glueSepMap_right`,
  `mem_range_moduliSection_of_glueNonsepMap`: the preimages.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {N N' : ℕ}

/-- The marked points and the points of the pairs. -/
def specialPoints (P : Set (Sym2 X)) (m : Fin N → X) : Set X :=
  range m ∪ {x | ∃ z ∈ P, x ∈ z}

/-- The component of the point `j` is a sphere with three special points, one of them the point
`i`. -/
def HasSphereTail (P : Set (Sym2 X)) (m : Fin N → X) (i j : Fin N) : Prop :=
  m i ∈ connectedComponent (m j) ∧ Surface.genus (connectedComponent (m j)) = 0 ∧
    (specialPoints P m ∩ connectedComponent (m j)).ncard = 3

/-- A sphere tail lives on a clopen part which carries all the special points meeting it. -/
theorem hasSphereTail_iff {φ : X → Z} (hφ : IsOpenEmbedding φ) (hc : IsClosed (range φ))
    {P : Set (Sym2 X)} {m : Fin N → X} {i j : Fin N} {Q : Set (Sym2 Z)} {m' : Fin N' → Z}
    {i' j' : Fin N'} (hi : m' i' = φ (m i)) (hj : m' j' = φ (m j))
    (hS : φ ⁻¹' specialPoints Q m' = specialPoints P m) :
    HasSphereTail Q m' i' j' ↔ HasSphereTail P m i j := by
  rw [HasSphereTail, HasSphereTail, hi, hj, ← image_connectedComponent_eq hφ hc,
    hφ.injective.mem_set_image, inter_comm, ← image_inter_preimage, hS,
    ncard_image_of_injective _ hφ.injective, inter_comm,
    ← genus_eq_of_homeomorph (hφ.isEmbedding.homeomorphImage (connectedComponent (m j)))]

variable [ChartedSpace ℂ X] [RiemannSurface X]

/-- A curve has a sphere tail as its presentations have. -/
theorem hasSphereTail_iff_of_isPresented {g : ℕ} {C : StableNodalCurve g N} {P : Set (Sym2 X)}
    {m : Fin N → X} (h : IsPresented C P m) {i j : Fin N} :
    HasSphereTail C.nodePairs C.mark i j ↔ HasSphereTail P m i j := by
  obtain ⟨e, he, hme⟩ := h
  refine hasSphereTail_iff (φ := e.toEquiv) (biholHomeomorph e).isOpenEmbedding
    (by rw [e.toEquiv.surjective.range_eq]; exact isClosed_univ) (hme i) (hme j) ?_
  ext x
  rw [← he]
  simp only [specialPoints, mem_preimage, mem_union, mem_range, mem_ofPred_eq, mem_image, hme,
    e.toEquiv.apply_eq_iff_eq]
  refine or_congr Iff.rfl ⟨?_, fun ⟨z, hz, hx⟩ => ⟨_, ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
  obtain ⟨y, hy, hxy⟩ := Sym2.mem_map.1 hx
  exact ⟨z, hz, e.toEquiv.injective hxy ▸ hy⟩

variable {g g' g₁ g₂ m n₁ n₂ : ℕ}

/-- **The image of the section at a point**: the curves with a sphere tail there. -/
theorem mk_mem_range_moduliSection_iff (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (q : StableNodalCurve.Moduli 0 3) (C : StableNodalCurve g (m + 2)) :
    .mk C ∈ range (moduliSection g i q) ↔
      HasSphereTail C.nodePairs C.mark i.castSucc (Fin.last (m + 1)) := by
  classical
  obtain ⟨S, hS, hSc, hS0⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  obtain rfl := Subsingleton.elim q (.mk S)
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨A, rfl⟩ := exists_mk_eq x
    obtain ⟨D, hD, hP⟩ := exists_presented_moduliSection (isPresented_self A) (isPresented_self S) i
    rw [hasSphereTail_iff_of_isPresented (hP.of_mk_eq (hD.symm.trans hx))]
    refine (hasSphereTail_iff (φ := (Sum.inr : S.carrier → A.carrier ⊕ S.carrier))
      (P := S.nodePairs) (m := S.mark) (i := 0) (j := 1) IsOpenEmbedding.inr isClosed_range_inr
      (by rw [update_self]) (by rw [update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last])
      ?_).2 ⟨?_, ?_, ?_⟩
    · ext y
      simp only [specialPoints, mem_preimage, mem_union, mem_range, mem_ofPred_eq, hS]
      constructor
      · rintro (⟨k, hk⟩ | ⟨z, (⟨w, -, rfl⟩ | ⟨w, hw, -⟩) | rfl, hy⟩)
        · induction k using Fin.lastCases with
          | last =>
            rw [update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last] at hk
            exact Or.inl ⟨1, Sum.inr_injective hk⟩
          | cast k =>
            rcases eq_or_ne k i with rfl | hki
            · rw [update_self] at hk
              exact Or.inl ⟨0, Sum.inr_injective hk⟩
            · rw [update_of_ne ((Fin.castSucc_injective _).ne hki), Fin.snoc_castSucc] at hk
              exact absurd hk Sum.inl_ne_inr
        · obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 hy
          exact absurd ha Sum.inl_ne_inr
        · exact hw.elim
        · rcases Sym2.mem_iff.1 hy with hy | hy
          exacts [absurd hy Sum.inr_ne_inl, Or.inl ⟨2, (Sum.inr_injective hy).symm⟩]
      · rintro (⟨k, rfl⟩ | ⟨z, hz, -⟩)
        · fin_cases k
          · exact Or.inl ⟨i.castSucc, by rw [update_self]; rfl⟩
          · exact Or.inl ⟨Fin.last (m + 1), by
              rw [update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last]; rfl⟩
          · exact Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_right _ _⟩
        · exact hz.elim
    · rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
    · rw [PreconnectedSpace.connectedComponent_eq_univ,
        genus_eq_of_homeomorph (Homeomorph.Set.univ _), hS0]
    · rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, specialPoints, hS]
      simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, union_empty]
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective S.injective_mark, Nat.card_fin]
  intro ht
  obtain ⟨hmK, hgK, hcard⟩ := ht
  set K := connectedComponent (C.mark (Fin.last (m + 1))) with hK
  have hKc : IsClopen K := isClopen_component C _
  have hspec : specialPoints C.nodePairs C.mark = range C.mark ∪ C.branchSet :=
    congrArg (range C.mark ∪ ·) (Set.ext fun y => mem_branchSet_iff.symm)
  rw [hspec] at hcard
  -- one pair leaves the component
  obtain ⟨a, r, har, hrK, haK⟩ : ∃ a r, s(a, r) ∈ C.nodePairs ∧ r ∈ K ∧ a ∉ K := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hg, hu⟩ := genus_eq_of_component_closed C (x := C.mark (Fin.last (m + 1)))
      fun z hz x hx hxK y hy => by
        induction z using Sym2.ind with
        | h u v =>
          rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
          exacts [hxK, hcon _ _ (Sym2.eq_swap ▸ hz) hxK, hcon _ _ hz hxK, hxK]
    rw [← hK] at hu
    rw [← hK, hgK] at hg
    have hd : Disjoint (range C.mark) C.branchSet :=
      disjoint_left.2 fun y ⟨l, hl⟩ hy => mark_notMem_branchSet C l (hl ▸ hy)
    rw [hu, inter_univ, ncard_union_eq hd (finite_range _) (finite_branchSet _),
      ← range_branch_eq C, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective C.injective_mark,
      Nat.card_range_of_injective C.injective_branch, Nat.card_prod, Nat.card_fin, Nat.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_bool] at hcard
    omega
  have hrb : r ∈ C.branchSet := mem_branchSet_iff.2 ⟨_, har, Sym2.mem_mk_right _ _⟩
  have hall : ({C.mark i.castSucc, C.mark (Fin.last (m + 1)), r} : Set C.carrier) =
      (range C.mark ∪ C.branchSet) ∩ K := by
    refine eq_of_subset_of_ncard_le ?_ ?_
      (((finite_range _).union (finite_branchSet _)).inter_of_left _)
    · rintro y (rfl | rfl | rfl)
      exacts [⟨Or.inl ⟨_, rfl⟩, hmK⟩, ⟨Or.inl ⟨_, rfl⟩, mem_connectedComponent⟩,
        ⟨Or.inr hrb, hrK⟩]
    · rw [hcard, ncard_insert_of_notMem, ncard_pair]
      · exact fun he => mark_notMem_branchSet C _ (he ▸ hrb)
      · rintro (he | he)
        exacts [(Fin.castSucc_lt_last _).ne (C.injective_mark he),
          mark_notMem_branchSet C _ (he ▸ hrb)]
  have honly : ∀ p ∈ C.branchSet, p ∈ K → p = r := fun p hp hpK => by
    rcases hall.symm.subset ⟨Or.inr hp, hpK⟩ with rfl | rfl | rfl
    exacts [absurd hp (mark_notMem_branchSet C _), absurd hp (mark_notMem_branchSet C _), rfl]
  -- forgetting the last point contracts the component
  obtain ⟨A, hA⟩ := exists_isStabilisation h C
  obtain ⟨φ, hφd, hφ, ⟨hsurj, hn, hm⟩ | ⟨P, rfl, -, -, hr, hn, hm⟩⟩ := hA
  · exfalso
    obtain ⟨x, hx⟩ := hsurj (C.mark (Fin.last (m + 1)))
    have hrange : IsClosed (range φ) := by rw [hsurj.range_eq]; exact isClosed_univ
    have himg := image_connectedComponent_eq hφ hrange x
    rw [hx, ← hK] at himg
    have hgen := genus_eq_of_homeomorph (hφ.isEmbedding.homeomorphImage (connectedComponent x))
    rw [himg, hgK] at hgen
    have hsub : φ '' ((range A.mark ∪ A.branchSet) ∩ connectedComponent x) ⊆
        ({C.mark i.castSucc, r} : Set C.carrier) := by
      rintro _ ⟨y, ⟨hy, hyc⟩, rfl⟩
      have hyK : φ y ∈ K := himg ▸ mem_image_of_mem φ hyc
      rcases hy with ⟨l, rfl⟩ | hy
      · rw [← hm l] at hyK ⊢
        rcases hall.symm.subset ⟨Or.inl ⟨_, rfl⟩, hyK⟩ with he | he | he
        · exact Or.inl he
        · exact absurd (C.injective_mark he) (Fin.castSucc_lt_last l).ne
        · exact absurd (he ▸ hrb) (mark_notMem_branchSet C _)
      · obtain ⟨z, hz, hyz⟩ := mem_branchSet_iff.1 hy
        exact Or.inr (honly _ (mem_branchSet_iff.2
          ⟨_, hn ▸ mem_image_of_mem _ hz, Sym2.mem_map.2 ⟨y, hyz, rfl⟩⟩) hyK)
    have h2 := (ncard_le_ncard hsub (toFinite _)).trans (ncard_insert_le _ _)
    rw [ncard_image_of_injective _ hφ.injective, ncard_singleton] at h2
    have h3 := three_le_genus_add_ncard A x
    omega
  -- the component is the sphere which the section glues
  rw [← hK] at hr hn hm
  have hout : ∀ x, φ x ∉ K := fun x => (Set.ext_iff.1 hr _).1 (mem_range_self x)
  have hnew : Sym2.map φ '' A.nodePairs = {z ∈ C.nodePairs | ∀ p ∈ z, p ∉ K} := by
    refine hn.trans (union_eq_left.2 ?_)
    rintro z ⟨x, y, p, q', hp, hq, hpq, -, -, hxp, hyq, -⟩
    exact absurd ((honly p (mem_branchSet_iff.2 ⟨_, hxp, Sym2.mem_mk_right _ _⟩) hp).trans
      (honly q' (mem_branchSet_iff.2 ⟨_, hyq, Sym2.mem_mk_right _ _⟩) hq).symm) hpq
  have hAi : φ (A.mark i) = a := by
    obtain ⟨hni, -⟩ | ⟨-, p, hp, hip⟩ := hm i
    · exact absurd hmK hni
    · exact eq_of_pairs ((honly p (mem_branchSet_iff.2 ⟨_, hip, Sym2.mem_mk_right _ _⟩) hp) ▸ hip)
        har
  have hAj : ∀ l, l ≠ i → φ (A.mark l) = C.mark l.castSucc := fun l hl => by
    obtain ⟨-, he⟩ | ⟨hlK, -⟩ := hm l
    · exact he
    · rcases hall.symm.subset ⟨Or.inl ⟨_, rfl⟩, hlK⟩ with he | he | he
      · exact absurd (Fin.castSucc_injective _ (C.injective_mark he)) hl
      · exact absurd (C.injective_mark he) (Fin.castSucc_lt_last l).ne
      · exact absurd (he ▸ hrb) (mark_notMem_branchSet C _)
  let U : TopologicalSpace.Opens C.carrier := ⟨K, hKc.isOpen⟩
  have : CompactSpace U :=
    have := C.compactSpace
    isCompact_iff_compactSpace.1 hKc.isClosed.isCompact
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  let mU : Fin 3 → U := ![⟨_, hmK⟩, ⟨_, mem_connectedComponent⟩, ⟨r, hrK⟩]
  have hmU : Injective mU := by
    have h01 : C.mark i.castSucc ≠ C.mark (Fin.last (m + 1)) := fun he =>
      (Fin.castSucc_lt_last i).ne (C.injective_mark he)
    have h2 : ∀ l, C.mark l ≠ r := fun l he => mark_notMem_branchSet C l (he ▸ hrb)
    intro u v huv
    have := congrArg Subtype.val huv
    fin_cases u <;> fin_cases v
    exacts [rfl, absurd this h01, absurd this (h2 _), absurd this.symm h01, rfl,
      absurd this (h2 _), absurd this.symm (h2 _), absurd this.symm (h2 _), rfl]
  obtain ⟨hsU, hcU⟩ := sum_genus_of_connected (X := U)
  obtain ⟨T, t, htP, htm⟩ := exists_stableNodalCurve (g := 0) (n := 3) (X := U) ∅ finite_empty
    (fun z hz => hz.elim) (fun z hz => hz.elim) mU hmU (fun _ z hz => hz.elim)
    (fun F hF _ x y => PreconnectedSpace.constant inferInstance hF)
    (by rw [hsU, hcU, show Surface.genus U = 0 from hgK, ncard_empty])
    (fun x => by
      rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ]
      simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, union_empty]
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hmU, Nat.card_fin]
      omega)
  have hval : IsOpenEmbedding (Subtype.val : U → C.carrier) := U.isOpen.isOpenEmbedding_subtypeVal
  have hbij : Bijective (Sum.elim φ (Subtype.val : U → C.carrier)) := by
    refine ⟨hφ.injective.sumElim Subtype.val_injective fun x y hxy => hout x (hxy ▸ y.2),
      fun z => ?_⟩
    by_cases hz : z ∈ K
    · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩
    · obtain ⟨x, rfl⟩ : z ∈ range φ := (Set.ext_iff.1 hr z).2 hz
      exact ⟨Sum.inl x, rfl⟩
  obtain ⟨f, hf⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_sumElim hφd ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero))
    (.of_continuous_injective_isOpenMap (hφ.continuous.sumElim continuous_subtype_val) hbij.1
      (hφ.isOpenMap.sumElim hval.isOpenMap)) hbij
  have hCP : IsPresented C (Sym2.map Sum.inl '' A.nodePairs ∪
      Sym2.map Sum.inr '' (∅ : Set (Sym2 U)) ∪ {s(Sum.inl (A.mark i), Sum.inr (mU 2))})
      (update (Fin.snoc (fun l => Sum.inl (A.mark l)) (Sum.inr (mU 1))) i.castSucc
        (Sum.inr (mU 0))) := by
    refine ⟨f, ?_, fun l => ?_⟩
    · simp only [image_union, image_empty, union_empty, image_singleton, ← image_comp, comp_def,
        Sym2.map_map, Sym2.map_mk, hf, Sum.elim_inl, Sum.elim_inr, hAi]
      refine Eq.trans (congrArg (· ∪ _) hnew) (Subset.antisymm ?_ fun z hz => ?_)
      · rintro z (hz | rfl)
        exacts [hz.1, har]
      · by_cases hzK : ∀ p ∈ z, p ∉ K
        · exact Or.inl ⟨hz, hzK⟩
        push Not at hzK
        obtain ⟨p, hpz, hpK⟩ := hzK
        obtain rfl := honly p (mem_branchSet_iff.2 ⟨z, hz, hpz⟩) hpK
        exact Or.inr (eq_of_mem_nodePairs hz har hpz (Sym2.mem_mk_right _ _))
    · rw [hf]
      induction l using Fin.lastCases with
      | last => rw [update_of_ne (Fin.castSucc_lt_last i).ne', Fin.snoc_last]; rfl
      | cast l =>
        rcases eq_or_ne l i with rfl | hl
        · rw [update_self]; rfl
        · rw [update_of_ne ((Fin.castSucc_injective _).ne hl), Fin.snoc_castSucc]
          exact (hAj l hl).symm
  obtain ⟨D, hD, hDP⟩ := exists_presented_moduliSection (isPresented_self A)
    (show IsPresented T (∅ : Set (Sym2 U)) mU from ⟨t, htP, htm⟩) i
  refine ⟨.mk A, ?_⟩
  rw [Subsingleton.elim (StableNodalCurve.Moduli.mk S) (.mk T), hD]
  exact hDP.mk_eq hCP rfl fun _ => rfl

section Glued

variable {Y : Type} [TopologicalSpace Y] {k l : ℕ} {f : Fin N → Fin k ⊕ Fin l}
  {a : Fin (k + 1) → X} {b : Fin (l + 1) → Y} {P : Set (Sym2 X)} {Q : Set (Sym2 Y)}

omit [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ X] [RiemannSurface X] in
/-- The special points of a separating gluing on the first piece. -/
theorem preimage_inl_specialPoints (hf : Surjective f) :
    Sum.inl ⁻¹' specialPoints
        (Sym2.map Sum.inl '' P ∪ Sym2.map Sum.inr '' Q ∪
          {s(Sum.inl (a (Fin.last k)), Sum.inr (b (Fin.last l)))})
        (fun j => Sum.elim (fun u => Sum.inl (a u.castSucc)) (fun u => Sum.inr (b u.castSucc))
          (f j)) = specialPoints P a := by
  ext x
  constructor
  · rintro (⟨j, hj⟩ | ⟨z, (⟨w, hw, rfl⟩ | ⟨w, -, rfl⟩) | rfl, hx⟩)
    · rcases hfj : f j with u | u <;> simp [hfj] at hj
      exact Or.inl ⟨_, hj⟩
    · obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hx
      exact Or.inr ⟨w, hw, Sum.inl_injective hyx ▸ hy⟩
    · obtain ⟨y, -, hyx⟩ := Sym2.mem_map.1 hx
      exact absurd hyx Sum.inr_ne_inl
    · rcases Sym2.mem_iff.1 hx with hx | hx
      exacts [Or.inl ⟨_, (Sum.inl_injective hx).symm⟩, absurd hx Sum.inl_ne_inr]
  · rintro (⟨u, rfl⟩ | ⟨w, hw, hx⟩)
    · induction u using Fin.lastCases with
      | last => exact Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_left _ _⟩
      | cast u =>
        obtain ⟨j, hj⟩ := hf (Sum.inl u)
        exact Or.inl ⟨j, by simp [hj]⟩
    · exact Or.inr ⟨_, Or.inl (Or.inl ⟨w, hw, rfl⟩), Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ X] [RiemannSurface X] in
/-- The special points of a separating gluing on the second piece. -/
theorem preimage_inr_specialPoints (hf : Surjective f) :
    Sum.inr ⁻¹' specialPoints
        (Sym2.map Sum.inl '' P ∪ Sym2.map Sum.inr '' Q ∪
          {s(Sum.inl (a (Fin.last k)), Sum.inr (b (Fin.last l)))})
        (fun j => Sum.elim (fun u => Sum.inl (a u.castSucc)) (fun u => Sum.inr (b u.castSucc))
          (f j)) = specialPoints Q b := by
  ext x
  constructor
  · rintro (⟨j, hj⟩ | ⟨z, (⟨w, -, rfl⟩ | ⟨w, hw, rfl⟩) | rfl, hx⟩)
    · rcases hfj : f j with u | u <;> simp [hfj] at hj
      exact Or.inl ⟨_, hj⟩
    · obtain ⟨y, -, hyx⟩ := Sym2.mem_map.1 hx
      exact absurd hyx Sum.inl_ne_inr
    · obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hx
      exact Or.inr ⟨w, hw, Sum.inr_injective hyx ▸ hy⟩
    · rcases Sym2.mem_iff.1 hx with hx | hx
      exacts [absurd hx Sum.inr_ne_inl, Or.inl ⟨_, (Sum.inr_injective hx).symm⟩]
  · rintro (⟨u, rfl⟩ | ⟨w, hw, hx⟩)
    · induction u using Fin.lastCases with
      | last => exact Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_right _ _⟩
      | cast u =>
        obtain ⟨j, hj⟩ := hf (Sum.inr u)
        exact Or.inl ⟨j, by simp [hj]⟩
    · exact Or.inr ⟨_, Or.inl (Or.inr ⟨w, hw, rfl⟩), Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] in
/-- Permuting the marks keeps the special points. -/
theorem specialPoints_comp_equiv (P : Set (Sym2 X)) (c : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    specialPoints P (fun j => c (σ j)) = specialPoints P c :=
  congrArg (· ∪ _) (EquivLike.range_comp c σ)

end Glued

/-- **Preimage of a section under gluing with the new point on the first curve.** -/
theorem mem_range_moduliSection_of_glueSepMap_left (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1)
    (h'' : n₁ + 1 + n₂ = m + 2) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (i : Fin n₁)
    (q : StableNodalCurve.Moduli 0 3) (x : StableNodalCurve.Moduli g₁ (n₁ + 2))
    (y : StableNodalCurve.Moduli g₂ (n₂ + 1))
    (hxy : relabelMap g (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last (m + 1)))⁻¹
        (glueSepMap h h'' (relabelMap g₁ (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1))) x,
          y)) ∈ range (moduliSection g (Fin.cast h' (Fin.castAdd n₂ i)) q)) :
    x ∈ range (moduliSection g₁ i.castSucc q) := by
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨A', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self A)
    (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
  obtain ⟨G, k₂, p₂⟩ := exists_presented_glueSepMap p₁ (isPresented_self B) h h''
  obtain ⟨R, k₃, p₃⟩ := exists_presented_relabelMap p₂
    (Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1)))⁻¹
  have := (card_components_le B).2
  rw [k₁, k₂, k₃, mk_mem_range_moduliSection_iff (by omega),
    hasSphereTail_iff_of_isPresented p₃] at hxy
  rw [mk_mem_range_moduliSection_iff h₁]
  refine (hasSphereTail_iff (φ := (Sum.inl : A.carrier → A.carrier ⊕ B.carrier))
    IsOpenEmbedding.inl isClosed_range_inl ?_ ?_ ?_).1 hxy
  · have hv := cycleIcc_apply_val (⟨n₁, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1))
      (Fin.cast h' (Fin.castAdd n₂ i)).castSucc (Fin.castSucc_lt_last _)
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_swap]
    rw [show finSumFinEquiv.symm (Fin.cast h''.symm
      (Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1))
        (Fin.cast h' (Fin.castAdd n₂ i)).castSucc)) = Sum.inl i.castSucc by
      rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega, Sum.elim_inl,
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))]
  · simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_swap]
    rw [Fin.cycleIcc_of_last (Fin.le_last _),
      show finSumFinEquiv.symm (Fin.cast h''.symm (⟨n₁, by omega⟩ : Fin (m + 2))) =
        Sum.inl (Fin.last n₁) by rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp),
      Sum.elim_inl, Equiv.swap_apply_left]
  · exact (preimage_inl_specialPoints (a := fun u => A.mark _) (b := B.mark)
      (f := fun j => finSumFinEquiv.symm (Fin.cast h''.symm _))
      ((finSumFinEquiv.symm.surjective.comp (finCongr h''.symm).surjective).comp
        (Equiv.surjective _))).trans (specialPoints_comp_equiv _ _ _)

/-- **Preimage of a section under gluing with the new point on the second curve.** -/
theorem mem_range_moduliSection_of_glueSepMap_right (h : g₁ + g₂ = g) (h' : n₁ + n₂ = m + 1)
    (h'' : n₁ + (n₂ + 1) = m + 2) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : Fin n₂)
    (q : StableNodalCurve.Moduli 0 3) (x : StableNodalCurve.Moduli g₁ (n₁ + 1))
    (y : StableNodalCurve.Moduli g₂ (n₂ + 2))
    (hxy : glueSepMap h h''
        (x, relabelMap g₂ (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))) y) ∈
          range (moduliSection g (Fin.cast h' (Fin.natAdd n₁ i)) q)) :
    y ∈ range (moduliSection g₂ i.castSucc q) := by
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨B', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self B)
    (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
  obtain ⟨R, k₂, p₂⟩ := exists_presented_glueSepMap (isPresented_self A) p₁ h h''
  have := (card_components_le A).2
  rw [k₁, k₂, mk_mem_range_moduliSection_iff (by omega),
    hasSphereTail_iff_of_isPresented p₂] at hxy
  rw [mk_mem_range_moduliSection_iff h₂]
  refine (hasSphereTail_iff (φ := (Sum.inr : B.carrier → A.carrier ⊕ B.carrier))
    IsOpenEmbedding.inr isClosed_range_inr ?_ ?_ ?_).1 hxy
  · simp only [Equiv.symm_swap]
    rw [show finSumFinEquiv.symm (Fin.cast h''.symm (Fin.cast h' (Fin.natAdd n₁ i)).castSucc) =
      Sum.inr i.castSucc by rw [Equiv.symm_apply_eq]; ext; simp, Sum.elim_inr,
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega))]
  · simp only [Equiv.symm_swap]
    rw [show finSumFinEquiv.symm (Fin.cast h''.symm (Fin.last (m + 1))) = Sum.inr (Fin.last n₂) by
      rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp), Sum.elim_inr,
      Equiv.swap_apply_left]
  · exact (preimage_inr_specialPoints (a := A.mark) (b := fun u => B.mark _)
      (f := fun j => finSumFinEquiv.symm (Fin.cast h''.symm j))
      (finSumFinEquiv.symm.surjective.comp (finCongr h''.symm).surjective)).trans
        (specialPoints_comp_equiv _ _ _)

/-- **Preimage of a section under non-separating gluing.** -/
theorem mem_range_moduliSection_of_glueNonsepMap (h : g' + 1 = g) (i : Fin (m + 1))
    (h₁ : 2 < 2 * g' + (m + 2 + 1)) (q : StableNodalCurve.Moduli 0 3)
    (x : StableNodalCurve.Moduli g' (m + 2 + 2))
    (hx : glueNonsepMap (n := m + 2) h (relabelMap g'
        (Fin.cycleIcc (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 1 + 2))) x) ∈
          range (moduliSection g i q)) :
    x ∈ range (moduliSection g' (m := m + 2) i.castSucc.castSucc q) := by
  set τ : Equiv.Perm (Fin (m + 2 + 2)) :=
    Fin.cycleIcc (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 1 + 2)) with hτ
  have hlast : τ.symm (Fin.last (m + 1)).castSucc.castSucc = Fin.last (m + 2 + 1) := by
    rw [Equiv.symm_apply_eq, hτ, Fin.cycleIcc_of_last (Fin.le_last _)]
  have hfix : τ.symm i.castSucc.castSucc.castSucc = i.castSucc.castSucc.castSucc := by
    rw [Equiv.symm_apply_eq, hτ, Fin.cycleIcc_of_lt (Fin.lt_def.2 (by simp; omega))]
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨A', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self A) τ
  obtain ⟨R, k₂, p₂⟩ := exists_presented_glueNonsepMap (n := m + 2) p₁ h
  rw [k₁, k₂, mk_mem_range_moduliSection_iff (by omega),
    hasSphereTail_iff_of_isPresented p₂] at hx
  rw [mk_mem_range_moduliSection_iff h₁]
  refine (hasSphereTail_iff (N := m + 2 + 2) (N' := m + 2) (φ := (id : A.carrier → A.carrier))
    (P := A.nodePairs) (m := A.mark)
    (i := i.castSucc.castSucc.castSucc) (j := Fin.last (m + 2 + 1)) IsOpenEmbedding.id ?_ ?_ ?_
      ?_).1 hx
  · simp
  · exact congrArg A.mark hfix
  · exact congrArg A.mark hlast
  rw [preimage_id]
  refine Eq.trans ?_ (specialPoints_comp_equiv _ A.mark τ.symm)
  ext y
  constructor
  · rintro (⟨j, hj⟩ | ⟨z, hz | rfl, hy⟩)
    · exact Or.inl ⟨_, hj⟩
    · exact Or.inr ⟨z, hz, hy⟩
    · rcases Sym2.mem_iff.1 hy with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨z, hz, hy⟩)
    · induction j using Fin.lastCases with
      | last => exact Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_right _ _⟩
      | cast j =>
        induction j using Fin.lastCases with
        | last => exact Or.inr ⟨_, Or.inr rfl, Sym2.mem_mk_left _ _⟩
        | cast j => exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨z, Or.inl hz, hy⟩

end StableMappingClass.Recon
