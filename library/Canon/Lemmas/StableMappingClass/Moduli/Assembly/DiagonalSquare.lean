/-
Forgetting commutes with gluing a sphere at another point.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSection
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport

/-!
# The square of the two sections

Gluing a three-pointed sphere at a marked point commutes with forgetting another marked point.  So
on Deligne–Mumford intersection data the section `s₂ : M(1,2) → M(1,3)` at the second point, the
section `s : M(1,1) → M(1,2)` and the two maps forgetting the first point commute.

## Main results

* `IsPresented.isStabilisation_glue`: stabilisation commutes with gluing at another point.
* `forgetClass_relabelMap_glueSepMap_comm`: the same on isomorphism classes.
* `exists_sections_comm`: the square on Deligne–Mumford data, with the two normal classes.
-/

open Function Set Topology ModuliIntersectionData
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- **Stabilisation commutes with gluing at another point.**  `C'` has the points `0` and `1`, the
last is forgotten with stabilisation `C`, and a surface is glued at the point `0`. -/
theorem IsPresented.isStabilisation_glue {C' : StableNodalCurve g 2} {C : StableNodalCurve g 1}
    (hC : C'.IsStabilisation C) {D' : StableNodalCurve g 3} {D : StableNodalCurve g 2}
    {b : Fin 2 → Y} {b₀ : Y}
    (hD' : IsPresented D' (Sym2.map Sum.inl '' C'.nodePairs ∪ {s(Sum.inl (C'.mark 0), Sum.inr b₀)})
      ![Sum.inr (b 0), Sum.inr (b 1), Sum.inl (C'.mark 1)])
    (hD : IsPresented D (Sym2.map Sum.inl '' C.nodePairs ∪ {s(Sum.inl (C.mark 0), Sum.inr b₀)})
      fun j => Sum.inr (b j)) :
    D'.IsStabilisation D := by
  obtain ⟨e', he', hme'⟩ := hD'
  obtain ⟨e, he, hme⟩ := hD
  obtain ⟨i, hid, hio, hi⟩ := hC
  have hlast : D'.mark (Fin.last 2) = e'.toEquiv (Sum.inl (C'.mark 1)) := hme' 2
  have hfst : ∀ j : Fin 2, D'.mark j.castSucc = e'.toEquiv (Sum.inr (b j)) := fun j => by
    rw [hme']
    fin_cases j <;> rfl
  set φ : C'.carrier → D'.carrier := fun x => e'.toEquiv (Sum.inl x) with hφ
  set χ : Y → D'.carrier := fun y => e'.toEquiv (Sum.inr y) with hχ
  have hφe : IsOpenEmbedding φ := (biholHomeomorph e').isOpenEmbedding.comp IsOpenEmbedding.inl
  have hne : ∀ x y, φ x ≠ χ y := fun x y hxy => Sum.inl_ne_inr (e'.toEquiv.injective hxy)
  have hn' : D'.nodePairs = Sym2.map φ '' C'.nodePairs ∪ {s(φ (C'.mark 0), χ b₀)} := by
    rw [← he']
    simp only [image_union, ← image_comp, comp_def, Sym2.map_map, image_singleton, Sym2.map_mk]
    rfl
  set F : C.carrier ⊕ Y → C'.carrier ⊕ Y := Sum.map i id with hF
  have hFo : IsOpenEmbedding F := .of_continuous_injective_isOpenMap
    (hio.continuous.sumMap continuous_id) (hio.injective.sumMap injective_id)
    (hio.isOpenMap.sumMap IsOpenMap.id)
  have hFd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := mdifferentiable_sumElim
    (((ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero).comp hid)
    ((ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero)
  set I : D.carrier → D'.carrier := fun z => e'.toEquiv (F (e.toEquiv.symm z)) with hI
  have hIo : IsOpenEmbedding I := (biholHomeomorph e').isOpenEmbedding.comp
    (hFo.comp (biholHomeomorph e).symm.isOpenEmbedding)
  have hId : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) I :=
    e'.mdifferentiable_toFun.comp (hFd.comp e.mdifferentiable_invFun)
  have hIl : ∀ x, I (e.toEquiv (Sum.inl x)) = φ (i x) := fun x => by
    simp only [hI, Equiv.symm_apply_apply]
    rfl
  have hIr : ∀ y, I (e.toEquiv (Sum.inr y)) = χ y := fun y => by
    simp only [hI, Equiv.symm_apply_apply]
    rfl
  have hIn : Sym2.map I '' D.nodePairs =
      Sym2.map φ '' (Sym2.map i '' C.nodePairs) ∪ {s(φ (i (C.mark 0)), χ b₀)} := by
    rw [← he]
    simp only [image_union, ← image_comp, comp_def, Sym2.map_map, image_singleton, Sym2.map_mk,
      hIl, hIr]
  have hIm : ∀ j, D'.mark j.castSucc = I (D.mark j) := fun j => by rw [hme, hIr, hfst]
  rcases hi with ⟨hsurj, hnod, hmk⟩ | ⟨P, hP, hPg, hPc, hPr, hPn, hPm⟩
  · refine ⟨I, hId, hIo, Or.inl ⟨fun z => ?_, ?_, hIm⟩⟩
    · obtain ⟨x | y, rfl⟩ := e'.toEquiv.surjective z
      · obtain ⟨x, rfl⟩ := hsurj x
        exact ⟨_, hIl x⟩
      · exact ⟨_, hIr y⟩
    · rw [hIn, ← hnod, ← hmk 0, hn']
      rfl
  -- the component of the forgotten point is contracted
  have hP1 : C'.mark 1 ∈ P := hP ▸ mem_connectedComponent
  have hPc' : IsClopen P := hP ▸ isClopen_component C' _
  have hcomp : connectedComponent (D'.mark (Fin.last 2)) = φ '' P := by
    have := C'.compactSpace
    rw [hlast, hP]
    refine Subset.antisymm ?_ (hφe.continuous.image_connectedComponent_subset _)
    refine IsClopen.connectedComponent_subset ⟨?_, ?_⟩ ⟨_, mem_connectedComponent, rfl⟩
    · exact ((isClosed_connectedComponent).isCompact.image hφe.continuous).isClosed
    · exact hφe.isOpenMap _ (isClopen_component C' _).isOpen
  have hmem : ∀ x, φ x ∈ φ '' P ↔ x ∈ P := fun x => hφe.injective.mem_set_image
  have hout : ∀ y, χ y ∉ φ '' P := fun y ⟨x, _, hx⟩ => hne x y hx
  have hbr : ∀ x, φ x ∈ D'.branchSet ↔ x ∈ C'.branchSet ∨ x = C'.mark 0 := fun x => by
    rw [mem_branchSet_iff, mem_branchSet_iff, hn']
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩ | rfl, hz⟩
      · obtain ⟨x', hx', hxx⟩ := Sym2.mem_map.1 hz
        exact Or.inl ⟨w, hw, hφe.injective hxx ▸ hx'⟩
      · rcases Sym2.mem_iff.1 hz with hz | hz
        exacts [Or.inr (hφe.injective hz), absurd hz (hne _ _)]
    · rintro (⟨w, hw, hx⟩ | rfl)
      exacts [⟨_, Or.inl ⟨w, hw, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩,
        ⟨_, Or.inr rfl, Sym2.mem_mk_left _ _⟩]
  refine ⟨I, hId, hIo, Or.inr ⟨φ '' P, hcomp.symm, ?_, ?_, ?_, ?_, fun j => Or.inl ⟨?_, ?_⟩⟩⟩
  · rw [hcomp, ← genus_eq_of_homeomorph (hφe.isEmbedding.homeomorphImage P), hP]
    exact hPg
  · have hset : (range D'.mark ∪ D'.branchSet) ∩ φ '' P =
        φ '' ((range C'.mark ∪ C'.branchSet) ∩ P) := by
      ext z
      constructor
      · rintro ⟨hz, x, hx, rfl⟩
        refine ⟨x, ⟨?_, hx⟩, rfl⟩
        rcases hz with ⟨j, hj⟩ | hz
        · induction j using Fin.lastCases with
          | last => exact Or.inl ⟨1, hφe.injective (hlast.symm.trans hj)⟩
          | cast j => exact absurd (hj.symm.trans (hfst j)) (hne _ _)
        · rcases (hbr x).1 hz with h | h
          exacts [Or.inr h, Or.inl ⟨0, h.symm⟩]
      · rintro ⟨x, ⟨hx, hxP⟩, rfl⟩
        refine ⟨?_, x, hxP, rfl⟩
        rcases hx with ⟨j, rfl⟩ | hx
        · fin_cases j
          exacts [Or.inr ((hbr _).2 (Or.inr rfl)), Or.inl ⟨Fin.last 2, hlast⟩]
        · exact Or.inr ((hbr x).2 (Or.inl hx))
    rw [hset, ncard_image_of_injective _ hφe.injective, hPc]
  · ext z
    obtain ⟨x | y, rfl⟩ := e'.toEquiv.surjective z
    · change φ x ∈ range I ↔ φ x ∉ φ '' P
      rw [hmem, ← mem_compl_iff, ← hPr]
      refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨x', hx'⟩ => ⟨_, (hIl x').trans (congrArg φ hx')⟩⟩
      obtain ⟨x' | y', rfl⟩ := e.toEquiv.surjective w
      · exact ⟨x', hφe.injective ((hIl x').symm.trans hw)⟩
      · exact absurd ((hIr y').symm.trans hw).symm (hne _ _)
    · exact iff_of_true ⟨_, hIr y⟩ (hout y)
  · have hleft : ∀ {a p : C'.carrier}, s(a, p) ∈ C'.nodePairs →
        s(φ a, φ p) ∈ D'.nodePairs := fun h => by
      rw [hn']
      exact Or.inl ⟨_, h, rfl⟩
    have hnew : s(φ (C'.mark 0), χ b₀) ∈ D'.nodePairs := hn' ▸ Or.inr rfl
    have hold : ∀ w ∈ C'.nodePairs, (∀ p ∈ w, p ∉ P) →
        Sym2.map φ w ∈ {z ∈ D'.nodePairs | ∀ p ∈ z, p ∉ φ '' P} := fun w hw hwP =>
      ⟨hn' ▸ Or.inl ⟨w, hw, rfl⟩, fun p hp => by
        obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hp
        exact fun h => hwP x hx ((hmem x).1 h)⟩
    -- a branch at a point of the contracted component, seen in `D'`
    have hpart : ∀ {a p : D'.carrier}, p ∈ φ '' P → a ∉ φ '' P → s(a, p) ∈ D'.nodePairs →
        (∃ a' p', p' ∈ P ∧ a' ∉ P ∧ s(a', p') ∈ C'.nodePairs ∧ a = φ a' ∧ p = φ p') ∨
          (C'.mark 0 ∈ P ∧ a = χ b₀ ∧ p = φ (C'.mark 0)) := by
      rintro a p ⟨p', hp', rfl⟩ ha h
      rw [hn'] at h
      rcases h with ⟨w, hw, hwz⟩ | h
      · induction w using Sym2.ind with
        | h u v =>
          rcases Sym2.eq_iff.1 hwz with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · obtain rfl := hφe.injective hv
            exact Or.inl ⟨u, v, hp', fun h => ha (hu ▸ (hmem u).2 h), hw, hu.symm, rfl⟩
          · obtain rfl := hφe.injective hu
            exact Or.inl ⟨v, u, hp', fun h => ha (hv ▸ (hmem v).2 h), Sym2.eq_swap ▸ hw, hv.symm,
              rfl⟩
      · rcases Sym2.eq_iff.1 h with ⟨-, h'⟩ | ⟨h', h''⟩
        · exact absurd h' (hne _ _)
        · obtain rfl := hφe.injective h''
          exact Or.inr ⟨hp', h', rfl⟩
    rw [hIn, hPn]
    rcases hPm 0 with ⟨h0, h0i⟩ | ⟨h0, p₀, hp₀, h0p⟩
    · change C'.mark 0 ∉ P at h0
      change i (C.mark 0) = C'.mark 0 at h0i
      rw [h0i]
      ext z
      constructor
      · rintro (⟨w, ⟨hw, hwP⟩ | ⟨a, b', p, q, hp, hq, hpq, ha, hb', hap, hbq, rfl⟩, rfl⟩ | rfl)
        · exact Or.inl (hold w hw hwP)
        · exact Or.inr ⟨φ a, φ b', φ p, φ q, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hφe.injective.ne hpq,
            fun h => ha ((hmem _).1 h), fun h => hb' ((hmem _).1 h), hleft hap, hleft hbq, rfl⟩
        · refine Or.inl ⟨hnew, fun p hp => ?_⟩
          rcases Sym2.mem_iff.1 hp with rfl | rfl
          exacts [fun h => h0 ((hmem _).1 h), hout _]
      · rintro (⟨hz, hzP⟩ | ⟨a, b', p, q, hp, hq, hpq, ha, hb', hap, hbq, rfl⟩)
        · rw [hn'] at hz
          rcases hz with ⟨w, hw, rfl⟩ | hz
          · exact Or.inl ⟨w, Or.inl ⟨hw, fun p hp h => hzP _ (Sym2.mem_map.2 ⟨p, hp, rfl⟩)
              ((hmem p).2 h)⟩, rfl⟩
          · exact Or.inr hz
        · rcases hpart hp ha hap with ⟨a₁, p₁, hp₁, ha₁, hap₁, rfl, rfl⟩ | ⟨h, -⟩
          swap
          · exact absurd h h0
          rcases hpart hq hb' hbq with ⟨b₁, q₁, hq₁, hb₁, hbq₁, rfl, rfl⟩ | ⟨h, -⟩
          swap
          · exact absurd h h0
          exact Or.inl ⟨s(a₁, b₁), Or.inr ⟨a₁, b₁, p₁, q₁, hp₁, hq₁,
            fun h => hpq (congrArg φ h), ha₁, hb₁, hap₁, hbq₁, rfl⟩, rfl⟩
    · change C'.mark 0 ∈ P at h0
      have hi0 : i (C.mark 0) ∉ P := (Set.ext_iff.1 hPr _).1 (mem_range_self (C.mark 0))
      have hp0 : p₀ ∈ C'.branchSet := mem_branchSet_iff.2 ⟨_, h0p, Sym2.mem_mk_right _ _⟩
      -- the two marked points and one branch fill the sphere
      have huniq : ∀ p ∈ P, p ∈ C'.branchSet → p = p₀ := by
        intro p hp hpb
        by_contra hpp
        have h01 : C'.mark 0 ≠ C'.mark 1 := C'.injective_mark.ne (by decide)
        have hmb : ∀ j x, x ∈ C'.branchSet → C'.mark j ≠ x := fun j x hx hjx =>
          mark_notMem_branchSet C' j (hjx ▸ hx)
        have hsub : ({C'.mark 0, C'.mark 1, p₀, p} : Set C'.carrier) ⊆
            (range C'.mark ∪ C'.branchSet) ∩ P := by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨⟨Or.inl ⟨0, rfl⟩, h0⟩, ⟨Or.inl ⟨1, rfl⟩, hP1⟩, ⟨Or.inr hp0, hp₀⟩,
            Or.inr hpb, hp⟩
        have := ncard_le_ncard hsub (((finite_range _).union (finite_branchSet _)).inter_of_left _)
        rw [hPc, ncard_insert_of_notMem (by simp [h01, hmb 0 _ hp0, hmb 0 _ hpb]) (toFinite _),
          ncard_insert_of_notMem (by simp [hmb 1 _ hp0, hmb 1 _ hpb]) (toFinite _),
          ncard_pair (Ne.symm hpp)] at this
        omega
      have hapart : ∀ a, a ∉ P → ∀ p ∈ P, s(a, p) ∈ C'.nodePairs → a = i (C.mark 0) ∧ p = p₀ :=
        fun a _ p hp hap => by
          obtain rfl := huniq p hp (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩)
          exact ⟨eq_of_pairs hap h0p, rfl⟩
      have hne0 : φ p₀ ≠ φ (C'.mark 0) := fun h =>
        mark_notMem_branchSet C' 0 (hφe.injective h ▸ hp0)
      ext z
      constructor
      · rintro (⟨w, ⟨hw, hwP⟩ | ⟨a, b', p, q, hp, hq, hpq, ha, hb', hap, hbq, rfl⟩, rfl⟩ | rfl)
        · exact Or.inl (hold w hw hwP)
        · exact absurd ((hapart a ha p hp hap).2.trans (hapart b' hb' q hq hbq).2.symm) hpq
        · exact Or.inr ⟨φ (i (C.mark 0)), χ b₀, φ p₀, φ (C'.mark 0), ⟨_, hp₀, rfl⟩, ⟨_, h0, rfl⟩,
            hne0, fun h => hi0 ((hmem _).1 h), hout _, hleft h0p,
            Sym2.eq_swap ▸ hnew, rfl⟩
      · rintro (⟨hz, hzP⟩ | ⟨a, b', p, q, hp, hq, hpq, ha, hb', hap, hbq, rfl⟩)
        · rw [hn'] at hz
          rcases hz with ⟨w, hw, rfl⟩ | hz
          · exact Or.inl ⟨w, Or.inl ⟨hw, fun p hp h => hzP _ (Sym2.mem_map.2 ⟨p, hp, rfl⟩)
              ((hmem p).2 h)⟩, rfl⟩
          · exact absurd ((hmem _).2 h0) (hzP _ (hz ▸ Sym2.mem_mk_left _ _))
        · rcases hpart hp ha hap with ⟨a₁, p₁, hp₁, ha₁, hap₁, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
            rcases hpart hq hb' hbq with ⟨b₁, q₁, hq₁, hb₁, hbq₁, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
          · exact absurd (congrArg φ ((hapart a₁ ha₁ p₁ hp₁ hap₁).2.trans
              (hapart b₁ hb₁ q₁ hq₁ hbq₁).2.symm)) hpq
          · exact Or.inr (by rw [(hapart a₁ ha₁ p₁ hp₁ hap₁).1]; rfl)
          · exact Or.inr (by rw [(hapart b₁ hb₁ q₁ hq₁ hbq₁).1, Sym2.eq_swap]; rfl)
          · exact absurd rfl hpq
  · exact fun h => hout (b j) (by rwa [hfst] at h)
  · exact (hIm j).symm

/-- **Forgetting the first point commutes with gluing a sphere at the second.** -/
theorem forgetClass_relabelMap_glueSepMap_comm (h : 2 < 2 * g + 2) (h₁ : 2 < 2 * g + 1)
    (x : StableNodalCurve.Moduli g 2) {B : StableNodalCurve 0 3} (hB : B.nodePairs = ∅) :
    forgetClass h (relabelMap g (finRotate 3)⁻¹ (glueSepMap (g₁ := g) (n₁ := 1) (g₂ := 0)
        (n₂ := 2) (Nat.add_zero g) rfl (x, .mk B))) =
      glueSepMap (g₁ := g) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
        (forgetClass h₁ (relabelMap g (Equiv.swap 0 1) x), .mk B) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨C', hC', e₁, he₁, hm₁⟩ := exists_presented_relabelMap (isPresented_self C)
    (Equiv.swap 0 1)
  obtain ⟨C₁, hC₁⟩ := exists_isStabilisation h₁ C'
  have hCp : IsPresented C C'.nodePairs fun j => C'.mark ((Equiv.swap 0 1) j) := by
    refine ⟨biholSymm e₁, ?_, fun j => ?_⟩
    · rw [← he₁, ← image_comp]
      simp [biholSymm, Sym2.map_map, comp_def]
    · simp only [hm₁, Equiv.symm_swap, Equiv.swap_apply_self]
      exact (e₁.toEquiv.symm_apply_apply _).symm
  obtain ⟨D₀, hD₀, hP₀⟩ := exists_presented_glueSepMap (g := g) (n := 3) (n₁ := 1) (n₂ := 2)
    hCp (isPresented_self B) (Nat.add_zero g) rfl
  obtain ⟨D', hD', hP'⟩ := exists_presented_relabelMap hP₀ (finRotate 3)⁻¹
  obtain ⟨D, hD, hP⟩ := exists_presented_glueSepMap (g := g) (n := 2) (n₁ := 0) (n₂ := 2)
    (isPresented_self C₁) (isPresented_self B) (Nat.add_zero g) rfl
  rw [hC', forgetClass_eq h₁ hC₁, hD, hD₀, hD']
  refine forgetClass_eq h (IsPresented.isStabilisation_glue (b := fun j => B.mark j.castSucc)
    (b₀ := B.mark 2) hC₁ ?_ ?_)
  · obtain ⟨e', he', hme'⟩ := hP'
    refine ⟨e', ?_, fun j => (hme' j).trans (congrArg e'.toEquiv ?_)⟩
    · rw [hB, image_empty, union_empty] at he'
      exact he'
    · fin_cases j <;> rfl
  · obtain ⟨e, he, hme⟩ := hP
    refine ⟨e, ?_, fun j => (hme j).trans (congrArg e.toEquiv ?_)⟩
    · rw [hB, image_empty, union_empty] at he
      exact he
    · fin_cases j <;> rfl

/-- **The square of the sections at the points and the maps forgetting the first point**, with
the normal classes of the sections. -/
theorem exists_sections_comm {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) :
    ∃ pt : M.space 0 3,
      let s : C(M.space 1 1, M.space 1 2) :=
        (M.glueSep (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl).hom.comp
          ((ContinuousMap.id _).prodMk (ContinuousMap.const _ pt))
      let s₂ : C(M.space 1 2, M.space 1 3) :=
        (M.glueSep (g₁ := 1) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl).hom.comp
          ((ContinuousMap.id _).prodMk (ContinuousMap.const _ pt))
      let q : C(M.space 1 2, M.space 1 1) :=
        (M.forget (g := 1) (n := 1) (by norm_num)).comp (M.relabel (Equiv.swap 0 1)).hom
      let π : C(M.space 1 3, M.space 1 2) :=
        (M.forget (g := 1) (n := 2) (by norm_num)).comp (M.relabel (finRotate 3)⁻¹).hom
      q.comp s = ContinuousMap.id _ ∧ π.comp s₂ = s.comp q ∧
        IsMinusNormalClass s (M.integral 1 1) (M.integral 1 2) (M.psiClass (0 : Fin 1)) ∧
        IsMinusNormalClass s₂ (M.integral 1 2) (M.integral 1 3) (M.psiClass (1 : Fin 2)) := by
  obtain ⟨B, hB, hBc, hB0⟩ := exists_threePointedSphere
  obtain ⟨e, hr, hs, -, hf, -⟩ := exists_moduliHomeomorph hM
  obtain ⟨-, -, -, -, -, -, -, -, hψ⟩ := hM
  refine ⟨(e 0 3).symm (.mk B), ContinuousMap.ext fun x => (e 1 1).injective ?_,
    ContinuousMap.ext fun x => (e 1 2).injective ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_mk_eq (e 1 1 x)
    rw [ContinuousMap.id_apply, ← hC]
    refine (hf _ _ _ _).trans ?_
    refine (congrArg _ ((hr _ _ _ _).trans (congrArg _ ((hs _ _ _ _ _ _ _ _ _ _).trans ?_)))).trans
      (forgetClass_relabelMap_glueSepMap (by norm_num) C hB hBc hB0)
    exact congrArg _ (Prod.ext hC.symm ((e 0 3).apply_symm_apply _))
  · refine ((hf _ _ _ _).trans (congrArg _ ((hr _ _ _ _).trans (congrArg _
      ((hs _ _ _ _ _ _ _ _ _ _).trans (congrArg _ (show _ = (e 1 2 x, StableNodalCurve.Moduli.mk B)
        from Prod.ext rfl ((e 0 3).apply_symm_apply _)))))))).trans ?_
    refine (forgetClass_relabelMap_glueSepMap_comm (by norm_num) (by norm_num) (e 1 2 x) hB).trans
      (Eq.symm ((hs _ _ _ _ _ _ _ _ _ _).trans (congrArg _ (Prod.ext ?_
        ((e 0 3).apply_symm_apply _)))))
    exact (hf _ _ _ _).trans (congrArg _ (hr _ _ _ _))
  · refine hψ 1 0 0 ((e 0 3).symm (.mk B)) (by norm_num) _ fun x => ?_
    rw [show Equiv.swap (0 : Fin (0 + 1)) (Fin.last 0) = 1 from Equiv.swap_self _,
      show Equiv.swap (0 : Fin (0 + 1)).castSucc (Fin.last 0).castSucc = 1 from Equiv.swap_self _,
      M.relabel_one, M.relabel_one]
    rfl
  · refine hψ 1 1 1 ((e 0 3).symm (.mk B)) (by norm_num) _ fun x => ?_
    rw [show Equiv.swap (1 : Fin (1 + 1)) (Fin.last 1) = 1 from Equiv.swap_self _,
      show Equiv.swap (1 : Fin (1 + 1)).castSucc (Fin.last 1).castSucc = 1 from Equiv.swap_self _,
      M.relabel_one, M.relabel_one]
    rfl

end StableMappingClass.Moduli
