/-
Curves contracting a sphere on forgetting lie in the sections.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Components
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionCommutes

/-!
# Contracted spheres

A curve of which a sphere with the last point, the point `j` and one branch is contracted when
the last point is forgotten is the section at `j` of its stabilisation.  If a glued curve has a
smooth stabilisation, its piece with the last point is such a sphere.

## Main results

* `StableMappingClass.Recon.mk_eq_moduliSection`: such a curve is in the section.
* `StableMappingClass.Recon.component_of_smooth_piece`: a smooth piece is a component.
* `StableMappingClass.Recon.exists_sphere_piece`: the piece of the last point.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n m : ℕ}

/-- A curve of genus zero with three points, up to naming the numbers, has no node. -/
theorem nodes_eq_zero_of_zero_three {g' n' : ℕ} (C : StableNodalCurve g' n') (hg : g' = 0)
    (hn : n' = 3) : C.nodes = 0 := by
  subst hg hn
  exact (smooth_of_zero_three C).1

/-- **A smooth piece of a glued curve is a component**: it has the genus and the special points
of the piece, and the marked points of its legs. -/
theorem component_of_smooth_piece {ι : Type} {gs ns : ι → ℕ}
    {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} {C : StableNodalCurve g n} (hC : C.IsGluing Cs joins leg)
    (j : Fin n) (hv : (Cs (leg j).1).nodes = 0) :
    Surface.genus (connectedComponent (C.mark j)) = gs (leg j).1 ∧
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent (C.mark j)).ncard = ns (leg j).1 ∧
      ∀ k, C.mark k ∈ connectedComponent (C.mark j) ↔ (leg k).1 = (leg j).1 := by
  obtain ⟨hcov, i, hi, hb, hP, hm⟩ := hC
  set v := (leg j).1
  have h0 := nodePairs_eq_empty hv
  obtain ⟨hgen, hu⟩ := genus_eq_of_component_closed (Cs v) (x := (Cs v).mark (leg j).2)
    fun z hz => by simp [h0] at hz
  have := (Cs v).compactSpace
  have hconn : IsPreconnected (range (i v)) := by
    rw [← image_univ, ← hu]
    exact isPreconnected_connectedComponent.image _ (hi v).2.continuous.continuousOn
  have hcomp : connectedComponent (C.mark j) = range (i v) := by
    have hcl : IsClopen (range (i v)) :=
      ⟨(isCompact_range (hi v).2.continuous).isClosed, (hi v).2.isOpen_range⟩
    exact Subset.antisymm (hcl.connectedComponent_subset ⟨_, (hm j).symm⟩)
      (hconn.subset_connectedComponent ⟨_, (hm j).symm⟩)
  have hsame : ∀ (u : ι) (x : (Cs u).carrier), i u x ∈ range (i v) → u = v := by
    rintro u x ⟨y, hy⟩
    exact congrArg Sigma.fst (hb.1 (a₁ := ⟨u, x⟩) (a₂ := ⟨v, y⟩) hy.symm)
  refine ⟨?_, ?_, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · rw [hcomp, ← genus_eq_of_homeomorph (hi v).2.isEmbedding.toHomeomorph,
      ← genus_eq_of_homeomorph ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _))]
    omega
  · have hset : (range C.mark ∪ C.branchSet) ∩ range (i v) = i v '' range (Cs v).mark := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hy, x, rfl⟩
        have key : ∀ p : Σ u, Fin (ns u), i p.1 ((Cs p.1).mark p.2) = i v x →
            i v x ∈ i v '' range (Cs v).mark := by
          rintro ⟨u, k⟩ he
          obtain rfl := hsame u _ ⟨x, he.symm⟩
          exact ⟨_, ⟨k, rfl⟩, he⟩
        rcases hy with ⟨k, hk⟩ | hy
        · exact key (leg k) ((hm k).symm.trans hk)
        obtain ⟨z, hz, hxz⟩ := mem_branchSet_iff.1 hy
        rcases hP ▸ hz with hz | ⟨w, -, rfl⟩
        · obtain ⟨u, w, hw, rfl⟩ := mem_iUnion.1 hz
          obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hxz
          obtain rfl := hsame u y ⟨x, hyx.symm⟩
          simp [h0] at hw
        · obtain ⟨p, -, hp⟩ := Sym2.mem_map.1 hxz
          exact key p hp
      · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        refine ⟨?_, mem_range_self _⟩
        rcases hcov ⟨v, k⟩ with ⟨l, hl⟩ | ⟨z, hz, hk⟩
        · refine Or.inl ⟨l, (hm l).trans ?_⟩
          rw [hl]
        · exact Or.inr (mem_branchSet_iff.2 ⟨_, hP.ge (Or.inr ⟨z, hz, rfl⟩),
            Sym2.mem_map.2 ⟨⟨v, k⟩, hk, rfl⟩⟩)
    rw [hcomp, hset, ncard_image_of_injective _ (hi v).2.injective, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective (Cs v).injective_mark, Nat.card_fin]
  · exact hsame _ _ (hcomp ▸ hm k ▸ hk)
  · have : ∀ p : Σ u, Fin (ns u), p.1 = v → i p.1 ((Cs p.1).mark p.2) ∈ range (i v) := by
      rintro ⟨u, l⟩ rfl
      exact mem_range_self _
    rw [hcomp, hm k]
    exact this _ hk

/-- **The piece of the last point** of a glued curve with smooth stabilisation is a sphere with
three points, one of them marked. -/
theorem exists_sphere_piece {ι : Type} {gs ns : ι → ℕ}
    {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin (n + 1) → Σ v, Fin (ns v)} {C' : StableNodalCurve g (n + 1)}
    {C : StableNodalCurve g n} (h : 2 < 2 * g + n) (hC : C'.IsGluing Cs joins leg)
    (hj : joins.Nonempty) (hst : C'.IsStabilisation C) (h0 : C.nodes = 0) :
    ∃ j : Fin n, (leg j.castSucc).1 = (leg (Fin.last n)).1 ∧ gs (leg (Fin.last n)).1 = 0 ∧
      ns (leg (Fin.last n)).1 = 3 := by
  obtain ⟨s, -, -, ⟨-, hn, -⟩ | ⟨P, rfl, hg, hc, -, hn, -⟩⟩ := hst
  · refine absurd ?_ (nodes_ne_zero_of_isGluing hC hj)
    rw [← ncard_nodePairs, hn, nodePairs_eq_empty h0, image_empty, ncard_empty]
  rw [nodePairs_eq_empty h0, image_empty] at hn
  have hcard : (otherSpecial C').ncard = 2 := by
    rw [ncard_special_eq] at hc
    omega
  obtain ⟨a, r, hr, hrb, har, haP, q, -, hS, hq⟩ := exists_pair_data h hg hcard
  obtain ⟨j, rfl⟩ : ∃ j, q = C'.mark (Fin.castSucc j) := by
    refine hq.resolve_right ?_
    rintro ⟨-, b, hb, hba, hbP⟩
    have hqP : q ∈ otherSpecial C' := hS ▸ Or.inr rfl
    refine absurd (hn.symm.subset (Or.inr ⟨a, b, r, q, hr.2, hqP.2, ?_, haP, hbP, har, hb, rfl⟩))
      (notMem_empty _)
    exact fun hrq => hba (eq_of_pairs hb (hrq ▸ har))
  -- there is a single node
  have hone : ∀ z ∈ C'.nodePairs, z = s(a, r) := by
    intro z hz
    by_contra hne
    refine notMem_empty z (hn.symm.subset (Or.inl ⟨hz, fun p hp hpP => hne ?_⟩))
    have hpb := mem_branchSet_iff.2 ⟨z, hz, hp⟩
    have hpr : p = r :=
      ((by simpa using hS.subset ⟨Or.inr hpb, hpP⟩ : p = r ∨ p = _)).resolve_right
        fun hpq => mark_notMem_branchSet C' _ (hpq ▸ hpb)
    exact eq_of_mem_nodePairs hz har (hpr ▸ hp) (Sym2.mem_mk_right _ _)
  have hsmooth : ∀ v, (Cs v).nodes = 0 := by
    obtain ⟨-, i, hi, hb, hP, -⟩ := hC
    intro v
    by_contra hv
    obtain ⟨w, hw⟩ : (Cs v).nodePairs.Nonempty := ⟨_, ⟨0, Nat.pos_of_ne_zero hv⟩, rfl⟩
    obtain ⟨z, hz⟩ := hj
    have h1 := hone _ (hP.ge (Or.inl (mem_iUnion.2 ⟨v, mem_image_of_mem (Sym2.map (i v)) hw⟩)))
    have h2 := hone _ (hP.ge (Or.inr (mem_image_of_mem _ hz)))
    induction z using Sym2.ind with
    | h p p' =>
      have hp : i p.1 ((Cs p.1).mark p.2) ∈ Sym2.map (i v) w :=
        h1 ▸ h2 ▸ Sym2.mem_map.2 ⟨p, Sym2.mem_mk_left _ _, rfl⟩
      obtain ⟨x, hx, hxp⟩ := Sym2.mem_map.1 hp
      obtain ⟨u, k⟩ := p
      obtain ⟨rfl, hxk⟩ := Sigma.mk.inj_iff.1
        (hb.1 (a₁ := ⟨v, x⟩) (a₂ := ⟨u, (Cs u).mark k⟩) hxp)
      exact mark_notMem_branchSet (Cs v) k
        (mem_branchSet_iff.2 ⟨w, hw, eq_of_heq hxk ▸ hx⟩)
  obtain ⟨hgv, hnv, hlegs⟩ := component_of_smooth_piece hC (Fin.last n) (hsmooth _)
  refine ⟨j, (hlegs _).1 ?_, hgv ▸ hg, hnv ▸ hc⟩
  exact ((hS.symm.subset (Or.inr rfl)) : _ ∈ otherSpecial C').2

/-- **A curve contracting a sphere with the point `j` is the section at `j`** of its
stabilisation. -/
theorem mk_eq_moduliSection {C' : StableNodalCurve g (m + 2)} {C : StableNodalCurve g (m + 1)}
    (h : 2 < 2 * g + (m + 1)) (hst : C'.IsStabilisation C)
    (hg : Surface.genus (connectedComponent (C'.mark (Fin.last (m + 1)))) = 0)
    (hc : ((range C'.mark ∪ C'.branchSet) ∩
      connectedComponent (C'.mark (Fin.last (m + 1)))).ncard = 3)
    (j : Fin (m + 1)) (hjP : C'.mark j.castSucc ∈ connectedComponent (C'.mark (Fin.last (m + 1))))
    (q : StableNodalCurve.Moduli 0 3) :
    StableNodalCurve.Moduli.mk C' = moduliSection g j q (.mk C) := by
  obtain ⟨i, hid, hie, ⟨hs, hn, hm⟩ | ⟨P, rfl, -, -, hr', hn, hm⟩⟩ := hst
  · exact absurd hc (not_contracted_of_surjective hie hs hn hm hg)
  have hcard : (otherSpecial C').ncard = 2 := by
    rw [ncard_special_eq] at hc
    omega
  obtain ⟨a, r, hr, hrb, har, haP, u, hur, hS, hu⟩ := exists_pair_data h hg hcard
  set P := connectedComponent (C'.mark (Fin.last (m + 1))) with hP
  have hjr : C'.mark j.castSucc ≠ r := fun he => mark_notMem_branchSet C' _ (he ▸ hrb)
  obtain rfl : u = C'.mark j.castSucc :=
    (((hS.subset ⟨Or.inl ⟨j, rfl⟩, hjP⟩ : _ ∈ ({r, u} : Set C'.carrier))).resolve_left hjr).symm
  have honly : ∀ p ∈ P, p ∈ C'.branchSet → p = r := fun p hp hpb =>
    (show p ∈ ({r, C'.mark j.castSucc} : Set C'.carrier) from
      hS.subset ⟨Or.inr hpb, hp⟩).resolve_right
      fun hpq => mark_notMem_branchSet C' _ (hpq ▸ hpb)
  have hrP : r ∈ P := hr.2
  have hlastr : C'.mark (Fin.last (m + 1)) ≠ r :=
    fun he => mark_notMem_branchSet C' _ (he ▸ hrb)
  -- the sphere
  have := C'.compactSpace
  have hPo : IsClopen P := isClopen_component C' _
  let Y : TopologicalSpace.Opens C'.carrier := ⟨P, hPo.isOpen⟩
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hPo.isClosed.isCompact
  have : Nonempty Y := ⟨⟨r, hrP⟩⟩
  have : ConnectedSpace Y := Subtype.connectedSpace isConnected_connectedComponent
  let b : Fin 3 → Y :=
    ![⟨_, hjP⟩, ⟨C'.mark (Fin.last (m + 1)), mem_connectedComponent⟩, ⟨r, hrP⟩]
  have hb : Injective b := by
    have h01 : C'.mark j.castSucc ≠ C'.mark (Fin.last (m + 1)) := fun he =>
      (Fin.castSucc_lt_last j).ne (C'.injective_mark he)
    intro k l hkl
    have he := congrArg Subtype.val hkl
    fin_cases k <;> fin_cases l <;> first
      | rfl
      | exact absurd he h01
      | exact absurd he.symm h01
      | exact absurd he hjr
      | exact absurd he.symm hjr
      | exact absurd he hlastr
      | exact absurd he.symm hlastr
  obtain ⟨hsum, hcc⟩ := sum_genus_of_connected (X := Y)
  obtain ⟨S, eS, hSP, hSm⟩ := exists_stableNodalCurve (g := 0) (X := Y) ∅ finite_empty
    (fun z hz => hz.elim) (fun z hz => hz.elim) b hb (fun _ z hz => hz.elim)
    (fun F hF _ x y => PreconnectedSpace.constant inferInstance hF)
    (by rw [hsum, hcc, show Surface.genus Y = 0 from hg, ncard_empty])
    (fun x => by
      simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, union_empty,
        PreconnectedSpace.connectedComponent_eq_univ, inter_univ]
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hb, Nat.card_fin]
      omega)
  have hq : q = .mk S :=
    haveI := subsingleton_moduli_zero_three
    Subsingleton.elim _ _
  -- the curve is the disjoint union
  have hiP : ∀ x, i x ∉ P := fun x => hr'.subset (mem_range_self x)
  have hval : IsOpenEmbedding (Subtype.val : Y → C'.carrier) := Y.isOpen.isOpenEmbedding_subtypeVal
  have hbij : Bijective (Sum.elim i (Subtype.val : Y → C'.carrier)) := by
    refine ⟨hie.injective.sumElim Subtype.val_injective fun x y he => hiP x (he ▸ y.2),
      fun z => ?_⟩
    by_cases hz : z ∈ P
    · exact ⟨Sum.inr ⟨z, hz⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := hr'.symm.subset hz
      exact ⟨Sum.inl x, rfl⟩
  obtain ⟨f, hf⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_sumElim hid (contMDiff_subtype_val (n := 1).mdifferentiable one_ne_zero))
    (.of_continuous_injective_isOpenMap (hie.continuous.sumElim continuous_subtype_val) hbij.1
      (hie.isOpenMap.sumElim hval.isOpenMap)) hbij
  have himark : i (C.mark j) = a := by
    rcases hm j with ⟨hnP, -⟩ | ⟨-, p, hp, hz⟩
    · exact absurd hjP hnP
    · exact eq_of_pairs (honly p hp (mem_branchSet_iff.2 ⟨_, hz, Sym2.mem_mk_right _ _⟩) ▸ hz) har
  obtain ⟨D, hD, hDp⟩ := exists_presented_moduliSection (isPresented_self C)
    (⟨eS, hSP, hSm⟩ : IsPresented S ∅ b) j
  rw [hq, hD]
  refine IsPresented.mk_eq (⟨f, ?_, fun k => ?_⟩ : IsPresented C' _ _) hDp rfl fun _ => rfl
  · rw [image_empty, union_empty, image_union, ← image_comp, image_singleton]
    simp only [hf, comp_def, Sym2.map_map, Sum.elim_inl, Sym2.map_mk, Sum.elim_inr]
    rw [show (fun x => Sym2.map i x) '' C.nodePairs = _ from hn]
    ext z
    constructor
    · rintro ((⟨hz, -⟩ | ⟨a', b', p, p', hp, hp', hpp, -, -, hap, hbp, -⟩) | rfl)
      · exact hz
      · refine absurd ?_ hpp
        rw [honly p hp (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩),
          honly p' hp' (mem_branchSet_iff.2 ⟨_, hbp, Sym2.mem_mk_right _ _⟩)]
      · exact himark ▸ har
    · intro hz
      by_cases hzP : ∀ p ∈ z, p ∉ P
      · exact Or.inl (Or.inl ⟨hz, hzP⟩)
      push Not at hzP
      obtain ⟨p, hp, hpP⟩ := hzP
      obtain rfl := honly p hpP (mem_branchSet_iff.2 ⟨z, hz, hp⟩)
      exact Or.inr ((eq_of_mem_nodePairs hz har hp (Sym2.mem_mk_right _ _)).trans (himark ▸ rfl))
  · rw [hf]
    induction k using Fin.lastCases with
    | last =>
      rw [update_of_ne (Fin.castSucc_lt_last j).ne', Fin.snoc_last]
      rfl
    | cast k =>
      rcases eq_or_ne k j with rfl | hkj
      · rw [update_self]
        rfl
      rw [update_of_ne ((Fin.castSucc_injective _).ne hkj), Fin.snoc_castSucc]
      rcases hm k with ⟨-, hk⟩ | ⟨hkP, -⟩
      · exact hk.symm
      · refine absurd ?_ hkj
        refine Fin.castSucc_injective _ (C'.injective_mark ?_)
        exact (show _ ∈ ({r, C'.mark j.castSucc} : Set C'.carrier) from
          hS.subset ⟨Or.inl ⟨k, rfl⟩, hkP⟩).resolve_left fun he =>
            mark_notMem_branchSet C' _ (he ▸ hrb)

end StableMappingClass.Recon
