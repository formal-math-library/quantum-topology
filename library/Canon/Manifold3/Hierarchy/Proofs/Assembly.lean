/-
The algorithm that prints a hierarchy, from tests of the surfaces and the existence of plans.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoSound
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.PlanTest
import Canon.Manifold3.Hierarchy.Proofs.Plan
import Canon.Manifold3.Hierarchy.Proofs.RecordedMaps
import Canon.Manifold3.Hierarchy.Proofs.Sound
import Canon.Manifold3.TopologicalHaken.Proofs.ClosedInput

/-!
# The algorithm of hierarchies

A search runs through all plans of an input, moved to a list of tetrahedra.  A plan that passes
describes a hierarchy, given that coordinates which pass the test are those of a recorded witness
surface and that the cut list is homeomorphic to the manifold cut along it.  The test may count on
a property of the inputs that homeomorphisms and cuts keep, as irreducibility.  So the algorithm
exists as soon as every Haken manifold and every ball has a plan.

## Main results

* `NormalSurfaces.Haken.isHierarchyDescription_of_planTest`.
* `NormalSurfaces.Haken.exists_algorithm_hierarchy_of`.

This file contains lemmas and an auxiliary definition only.
-/

open Set Metric Topology Manifold3 NormalSurface AbstractSimplicialComplex
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken

/-- A list that passes the end test is a union of balls. -/
theorem nonempty_ball_of_endTest {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {es : List HomeoCert} (h : endTest d es = true) (x : tetrahedraSpace d) :
    Nonempty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨l, hl, hmem, hxl⟩ := exists_mem_componentsList x.2
  simp only [endTest, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨cert, -, hcert⟩ := h _ hmem
  obtain ⟨e⟩ := nonempty_homeomorph_of_homeoTest (isTetrahedronList_componentList hd hl)
    (fun m hm => by
      obtain rfl : m = [1, 2, 3, 4] := by simpa using hm
      decide) hcert
  obtain ⟨b⟩ := Hierarchy.nonempty_homeomorph_one
  have himg : Subtype.val '' connectedComponent x =
      (tetrahedraSpace (componentList d l) : Set (Fin (d.1 + 1) → ℝ)) := by
    rw [← connectedComponentIn_eq (ne_nil_and_le_of_isTetrahedronList hd) hl hxl,
      connectedComponentIn_eq_image x.2]
  exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himg)).trans
    (e.trans b.symm)⟩

/-- Labels in a member lie, moved up, in a member of four labels. -/
theorem exists_mem_quadList {c : ℕ × List (List ℕ)}
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) {k : List ℕ} (hk : k ∈ c.2)
    (s : Finset ℕ) (hs : s.Nonempty) (hsk : ∀ v ∈ s, v ≤ c.1 ∧ v ∈ k) :
    ∃ l ∈ (quadList c).2, ∀ v ∈ s, v + 1 ∈ l := by
  let s' : Finset (Fin (c.1 + 1)) := Finset.univ.filter fun v => (v : ℕ) ∈ s
  have hs' : s'.Nonempty := by
    obtain ⟨v, hv⟩ := hs
    exact ⟨⟨v, Nat.lt_succ_of_le (hsk v hv).1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  let x : Fin (c.1 + 1) → ℝ := fun v => if v ∈ s' then (s'.card : ℝ)⁻¹ else 0
  have hcard : (s'.card : ℝ) ≠ 0 := by exact_mod_cast hs'.card_pos.ne'
  have hx : x ∈ tetrahedraSpace c := by
    refine mem_tetrahedraSpace_iff.2 ⟨k, hk, ⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · simp only [x]
      split_ifs
      · positivity
      · exact le_rfl
    · simp only [x, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard
    · simp only [x]
      exact if_neg fun h : v ∈ s' => hv (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hsk _ (Finset.mem_filter.1 h).2).2⟩)
  rw [tetrahedraSpace_eq_iUnion_quadSets hM] at hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx
  obtain ⟨hq, hc⟩ := Finset.mem_filter.1 hq
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
  refine ⟨l.map Nat.succ, List.mem_map_of_mem (List.mem_filter.2 ⟨hl, ?_⟩), fun v hv => ?_⟩
  · obtain ⟨k', -, rfl⟩ := mem_tetraList.1 hl
    simpa [← card_filter_mem_sortLabels] using hc
  · by_contra hcon
    have h0 := hxq.2 ⟨v, Nat.lt_succ_of_le (hsk v hv).1⟩ fun h => hcon
      (List.mem_map_of_mem (Finset.mem_filter.1 h).2)
    simp only [x, s', Finset.mem_filter, Finset.mem_univ, true_and, if_pos hv] at h0
    exact hcard (inv_eq_zero.1 h0)

/-- A record read with labels one less is the record of the same surface. -/
theorem isRecordedBy_predLabels {X : Type} [TopologicalSpace X] {T : TriangulationB X}
    {ι : Fin T.numVertices → ℕ} (hone : ∀ i, 1 ≤ ι i) {w : List (List ℕ × ℕ × ℕ)}
    (hpos : ∀ p ∈ w, ∀ v ∈ p.1, 1 ≤ v) {S : Set X} (hw : IsRecordedBy T ι w S) :
    IsRecordedBy T (fun i => ι i - 1) (predLabels w) S := by
  let κ : Fin T.numVertices → ℕ := fun i => ι i - 1
  have hκ : ∀ i, κ i + 1 = ι i := fun i => Nat.sub_add_cancel (hone i)
  refine ⟨hw.1, fun s k => (hw.2 s k).trans ?_⟩
  rw [discWeight_eq_sum, discWeight_eq_sum, predLabels, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  refine if_congr (and_congr_left' ⟨fun h => ?_, fun h => ?_⟩) rfl rfl
  · ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (h.subset (List.mem_toFinset.2 hu))
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨ι i, List.mem_toFinset.1 (h.symm.subset (Finset.mem_image_of_mem _ hi)), rfl⟩
  · ext v
    simp only [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro hv
      have := hpos p hp v hv
      obtain ⟨i, hi, hiv⟩ := Finset.mem_image.1
        (h.subset (List.mem_toFinset.2 (List.mem_map_of_mem hv)))
      exact ⟨i, hi, by
        have := hκ i
        change κ i = v - 1 at hiv
        omega⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨u, hu, hui⟩ := List.mem_map.1
        (List.mem_toFinset.1 (h.symm.subset (Finset.mem_image_of_mem κ hi)))
      have := hpos p hp u hu
      have := hκ i
      change u - 1 = κ i at hui
      rwa [show ι i = u by omega]

variable {test : ℕ × List (List ℕ) → List ℕ → Bool}
  {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  (hcongr : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y], (X ≃ₜ Y) → P X → P Y)
  (hPO : ∀ {X : Type} [TopologicalSpace X], P X →
    TopManifold.IsTopologicalManifold 3 X ∧ Nonempty (TopManifold.Orientation 3 X))
  (hsound : ∀ d l, IsTetrahedronList d → P (tetrahedraSpace d) → test d l = true →
    IsTetrahedronList (cutList d l) ∧ P (tetrahedraSpace (cutList d l)) ∧
      ((cutPoints d l).length = (cutList d l).1 + 1 ∧
        ∀ a ∈ cutPoints d l, a.length = d.1 + 1 ∧ 0 < a.sum) ∧
      ∃ S Z : Set (tetrahedraSpace d), IsTopologicalHaken.IsWitness S ∧
        IsRecordedIn d (recordList d l) S ∧ IsCutAlong S Z ∧
          ∃ f : tetrahedraSpace (cutList d l) ≃ₜ Z, ∀ x,
            ((f x : tetrahedraSpace d) : Fin (d.1 + 1) → ℝ) =
              pointMap d.1 (cutPoints d l) (cutList d l).1 x)
include hcongr hPO hsound

/-- **A plan that passes describes a hierarchy.** -/
theorem isHierarchyDescription_of_planTest (s : List PlanStep) (es : List HomeoCert) :
    ∀ d : ℕ × List (List ℕ), IsTetrahedronList d → P (tetrahedraSpace d) →
      planTest test cutList d s es = true →
      IsHierarchyDescription d
        (d :: s.map (fun a => a.2.1), planRecords d s, planMaps cutPoints d s) := by
  induction s with
  | nil =>
    intro d hd hP h
    rw [planTest_nil] at h
    simpa [planRecords, planMaps, stepList] using
      isHierarchyDescription_nil (hPO hP).1 (hPO hP).2 (nonempty_ball_of_endTest hd h)
  | cons a s ih =>
    intro d hd hP h
    rw [planTest_cons, Bool.and_eq_true, stepCheck, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨htest, hlist⟩, hhomeo⟩, hrest⟩ := h
    obtain ⟨hcl, hcP, hpts, S, Z, hS, hw, hZ, f, hf⟩ := hsound d a.1 hd hP htest
    have hd' := isTetrahedronList_of_test hlist
    obtain ⟨g, hg, -⟩ := exists_isRecordedMap hcl hd' hhomeo f hf hpts
    rw [List.map_cons, planRecords_cons, planMaps_cons]
    exact isHierarchyDescription_cons (hPO hP).1 (hPO hP).2 hS hw hZ g hg
      (ih _ hd' (hcongr (f.trans g.symm) hcP) hrest)

omit hcongr hPO hsound in
/-- A surface recorded in the moved list is recorded in the input, with labels one less. -/
theorem isRecordedIn_quadList {c : ℕ × List (List ℕ)}
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    (e : tetrahedraSpace (quadList c) ≃ₜ tetrahedraSpace c)
    (he : ∀ (x : tetrahedraSpace (quadList c)) (v : Fin (c.1 + 1)),
      (e x : Fin (c.1 + 1) → ℝ) v = x.1 v.succ)
    {w : List (List ℕ × ℕ × ℕ)} (hpos : ∀ p ∈ w, ∀ v ∈ p.1, 1 ≤ v)
    {S : Set (tetrahedraSpace (quadList c))} (hw : IsRecordedIn (quadList c) w S) :
    IsRecordedIn c (predLabels w) (e '' S) := by
  classical
  obtain ⟨T, ι, ⟨hmono, hle, hlab, hfaces⟩, hlin, hw⟩ := hw
  have hone : ∀ i, 1 ≤ ι i := fun i => by
    obtain ⟨-, l, hl, hsub⟩ := (hfaces {i}).1 (T.singleton_mem i)
    exact ((isTetrahedronList_quadList l hl).2.2 _ (List.mem_toFinset.1
      (hsub (Finset.mem_image_of_mem _ (Finset.mem_singleton_self i))))).1
  let κ : Fin T.numVertices → ℕ := fun i => ι i - 1
  have hκ : ∀ i, κ i + 1 = ι i := fun i => Nat.sub_add_cancel (hone i)
  have hκn : ∀ i, κ i ≤ c.1 := fun i => by
    have : ι i ≤ c.1 + 1 := hle i
    have := hκ i
    omega
  have hback : ∀ l ∈ (quadList c).2, ∃ k ∈ c.2, ∀ v ∈ l, v - 1 ∈ k := fun l hl => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 (List.mem_filter.1 hm).1
    refine ⟨k, hk, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact (mem_sortLabels.1 hu).2
  have hlist : T.IsListedVia c κ := by
    refine ⟨fun i j h => ?_, hκn, fun k hk a ha hle' => ?_, fun s => ?_⟩
    · have := hmono h
      have := hκ i
      have := hκ j
      omega
    · obtain ⟨l, hl, hla⟩ := exists_mem_quadList hM hk {a} ⟨a, Finset.mem_singleton_self a⟩
        fun v hv => by
          rw [Finset.mem_singleton.1 hv]
          exact ⟨hle', ha⟩
      obtain ⟨i, hi⟩ := hlab l hl (a + 1) (hla a (Finset.mem_singleton_self a))
        (Nat.succ_le_succ hle')
      exact ⟨i, by simp [κ, hi]⟩
    · rw [hfaces]
      refine and_congr_right fun hs => ⟨fun ⟨l, hl, hsub⟩ => ?_, fun ⟨k, hk, hsub⟩ => ?_⟩
      · obtain ⟨k, hk, hlk⟩ := hback l hl
        refine ⟨k, hk, fun v hv => ?_⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        exact List.mem_toFinset.2
          (hlk _ (List.mem_toFinset.1 (hsub (Finset.mem_image_of_mem _ hi))))
      · obtain ⟨l, hl, hkl⟩ := exists_mem_quadList hM hk (s.image κ) (hs.image κ) fun v hv => by
          refine ⟨?_, List.mem_toFinset.1 (hsub hv)⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
          exact hκn i
        refine ⟨l, hl, fun v hv => ?_⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        exact List.mem_toFinset.2 (hκ i ▸ hkl _ (Finset.mem_image_of_mem _ hi))
  obtain ⟨hι', hr⟩ := map_triangulation e hlist
  exact ⟨{ T with toHomeomorph := T.toHomeomorph.trans e }, κ, hι', fun p v a ha => (he _ a).trans (hlin p v a.succ (by
    rw [Fin.val_succ, ha]
    exact hκ v)), hr _ S (isRecordedBy_predLabels hone hpos hw)⟩

/-- What is printed for a plan of an input. -/
def planOutput (c : ℕ × List (List ℕ)) (s : List PlanStep) :
    List (ℕ × List (List ℕ)) × List (List (List ℕ × ℕ × ℕ)) ×
      List (List (List ℕ) × List (List ℕ) × List (List ℕ)) :=
  (c :: s.map fun a => a.2.1,
    ((planRecords (quadList c) s).take 1).map predLabels ++ (planRecords (quadList c) s).drop 1,
    ((planMaps cutPoints (quadList c) s).take 1).map (fun m => (m.1, m.2.1.map List.tail, m.2.2)) ++
      (planMaps cutPoints (quadList c) s).drop 1)

omit hcongr hPO hsound in
/-- The print of a plan is computable. -/
theorem computable_planOutput : Computable₂ planOutput := by
  have hrec : Computable fun q : (ℕ × List (List ℕ)) × List PlanStep =>
      planRecords (quadList q.1) q.2 :=
    computable_planRecords.comp (primrec_quadList.to_comp.comp Computable.fst) Computable.snd
  have hpost : Primrec fun l : List (List (List ℕ × ℕ × ℕ)) =>
      (l.take 1).map predLabels ++ l.drop 1 :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_take.comp (Primrec.const 1) Primrec.id)
        (primrec_predLabels.comp Primrec.snd).to₂)
      (Primrec.list_drop.comp (Primrec.const 1) Primrec.id)
  have hmap : Computable fun q : (ℕ × List (List ℕ)) × List PlanStep =>
      planMaps cutPoints (quadList q.1) q.2 :=
    (computable_planMaps primrec_cutPoints).comp
      (primrec_quadList.to_comp.comp Computable.fst) Computable.snd
  have htail : Primrec fun l : List (List (List ℕ) × List (List ℕ) × List (List ℕ)) =>
      (l.take 1).map (fun m => (m.1, m.2.1.map List.tail, m.2.2)) ++ l.drop 1 :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_take.comp (Primrec.const 1) Primrec.id)
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair
          (Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.list_tail.comp Primrec.snd).to₂)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)
      (Primrec.list_drop.comp (Primrec.const 1) Primrec.id)
  exact ((Computable.list_cons.comp Computable.fst (Primrec.list_map Primrec.snd
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).to₂).to_comp).pair
      ((hpost.to_comp.comp hrec).pair (htail.to_comp.comp hmap))).to₂

/-- **A plan of the moved list prints a description of a hierarchy of the input.** -/
theorem isHierarchyDescription_planOutput {c : ℕ × List (List ℕ)}
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) (hP : P (tetrahedraSpace c))
    {s : List PlanStep}
    {es : List HomeoCert} (h : planTest test cutList (quadList c) s es = true) :
    IsHierarchyDescription c (planOutput c s) := by
  obtain ⟨e, he⟩ := exists_homeomorph_quadList hM
  cases s with
  | nil =>
    rw [planTest_nil] at h
    simp only [planOutput, planRecords, planMaps, stepList, List.length_nil, List.range_zero, List.map_nil,
      List.take_nil, List.drop_nil, List.append_nil]
    refine isHierarchyDescription_nil hM (hPO hP).2 fun x => ?_
    obtain ⟨b⟩ := nonempty_ball_of_endTest isTetrahedronList_quadList h (e.symm x)
    have himg : e.symm '' connectedComponent x = connectedComponent (e.symm x) := by
      simpa [connectedComponentIn_univ] using e.symm.image_connectedComponentIn (mem_univ x)
    exact ⟨((e.symm.image _).trans (Homeomorph.setCongr himg)).trans b⟩
  | cons a s =>
    rw [planTest_cons, Bool.and_eq_true, stepCheck, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨htest, hlist⟩, hhomeo⟩, hrest⟩ := h
    obtain ⟨hcl, hcP, hpts, S, Z, hS, hw, hZ, f, hf⟩ :=
      hsound _ a.1 isTetrahedronList_quadList (hcongr e.symm hP) htest
    have hd' := isTetrahedronList_of_test hlist
    obtain ⟨g, hg, hpt⟩ := exists_isRecordedMap hcl hd' hhomeo f hf hpts
    have hw' := isRecordedIn_quadList hM e he
      (fun p hp v hv => by
        simp only [recordList, List.mem_flatMap, List.mem_map, List.mem_range] at hp
        obtain ⟨t, ht, k, -, rfl⟩ := hp
        obtain ⟨k, hk, hkl⟩ := mem_tetraList.1 (List.getElem_mem ht)
        simp only [List.getD_eq_getElem _ _ ht, ← hkl, mem_sortLabels] at hv
        exact ((isTetrahedronList_quadList k hk).2.2 v hv.2).1) hw
    have hm := isRecordedMap_tail (c := c) hg hpt (fun x => by_contra fun hx => by
      obtain ⟨-, l, hl, hsupp⟩ := mem_tetrahedraSpace_list.1 x.2
      exact absurd ((isTetrahedronList_quadList l hl).2.2 _ (hsupp 0 hx)).1 (by simp)) e he
    simp only [planOutput, List.map_cons, planRecords_cons, planMaps_cons, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.map_nil, List.singleton_append]
    exact isHierarchyDescription_cons hM (hPO hP).2
      ⟨hS.1.image_homeomorph e, hS.2.1.image_homeomorph e, hS.2.2.image e⟩ hw'
      (TorusFamily.isCutAlong_image e hZ) (g.trans (e.image Z)) hm
      (isHierarchyDescription_of_planTest hcongr hPO hsound s es _ hd'
        (hcongr (f.trans g.symm) hcP) hrest)

omit hcongr hPO hsound in
/-- A computable test whose candidates are enumerated has a partial computable search. -/
private theorem exists_partrec_search {α β γ : Type} [Primcodable α] [Primcodable β]
    [Primcodable γ] {T : α → γ → Bool} {out : α → γ → β} (hT : Computable₂ T)
    (hout : Computable₂ out) :
    ∃ f : α →. β, Partrec f ∧
      ∀ a, (∃ q, T a q = true) → ∃ b, b ∈ f a ∧ ∃ q, T a q = true ∧ out a q = b := by
  let g : α → ℕ → Option β := fun a k => (Encodable.decode (α := γ) k).bind fun q =>
    bif T a q then some (out a q) else none
  have hg : Computable₂ g :=
    (Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable.cond (hT.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.option_some.comp (hout.comp (Computable.fst.comp Computable.fst)
          Computable.snd))
        (Computable.const none)).to₂).to₂
  refine ⟨fun a => Nat.rfindOpt (g a), Partrec.rfindOpt hg, fun a ⟨q, hq⟩ => ?_⟩
  have hdom : (Nat.rfindOpt (g a)).Dom :=
    Nat.rfindOpt_dom.2 ⟨Encodable.encode q, out a q, by simp [g, hq]⟩
  refine ⟨_, Part.get_mem hdom, ?_⟩
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  simp only [g, Option.mem_def, Option.bind_eq_some_iff] at hk
  obtain ⟨q', -, hq'⟩ := hk
  cases hp : T a q'
  · simp [hp] at hq'
  · simp only [hp, cond_true, Option.some.injEq] at hq'
    exact ⟨q', hp, hq'⟩

/-- **The algorithm of hierarchies, from the tests and the existence of plans.** -/
theorem exists_algorithm_hierarchy_of (htest : Computable₂ test)
    (hP : ∀ c : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c) ∨
      Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      P (tetrahedraSpace c))
    (hcomplete : ∀ c : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c) ∨
      Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ∃ (s : List PlanStep) (es : List HomeoCert), planTest test cutList (quadList c) s es = true) :
    ∃ f : ℕ × List (List ℕ) →. List (ℕ × List (List ℕ)) ×
        List (List (List ℕ × ℕ × ℕ)) × List (List (List ℕ) × List (List ℕ) × List (List ℕ)),
      Partrec f ∧
        ∀ c : ℕ × List (List ℕ), IsTopologicalHaken (tetrahedraSpace c) ∨
            Nonempty (tetrahedraSpace c ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ∃ out, out ∈ f c ∧ IsHierarchyDescription c out := by
  obtain ⟨f, hf, hspec⟩ := exists_partrec_search (γ := List PlanStep × List HomeoCert)
    (T := fun c q => planTest test cutList (quadList c) q.1 q.2) (out := fun c q => planOutput c q.1)
    ((computable_planTest htest primrec_cutList.to_comp).comp
      ((primrec_quadList.to_comp.comp Computable.fst).pair Computable.snd)).to₂
    (computable_planOutput.comp Computable.fst (Computable.fst.comp Computable.snd)).to₂
  refine ⟨f, hf, fun c hc => ?_⟩
  obtain ⟨s, es, hse⟩ := hcomplete c hc
  obtain ⟨_, hout, ⟨s', es'⟩, hp, rfl⟩ := hspec c ⟨(s, es), hse⟩
  refine ⟨_, hout, ?_⟩
  have hPc := hP c hc
  exact isHierarchyDescription_planOutput hcongr hPO hsound (hPO hPc).1 hPc hp

end NormalSurfaces.Haken
