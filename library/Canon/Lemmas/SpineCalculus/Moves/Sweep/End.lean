/-
The end of a sweep.
-/
import Canon.Lemmas.SpineCalculus.Moves.SamePattern
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Lift

/-!
# The end of a sweep

When the whole star of a free vertex `v` has gone over to `w`, the state has the pattern of gluing
of the first triangulation with `w` for `v`, equals it off the star and lifts to its cone. So the
two are isotopic.

## Main results

* `SpineCalculus.SweepState.exists_carrying_of_hasLift`: an isotopy ends in a map that carries the
  start to the end of a sweep, each tetrahedron to the one in its place.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset Equiv
open scoped unitInterval

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v w : M}
  {X : Finset T.Tet} {L : Set (SplitEdge T)} {Y : LinkedTriangulation M}

namespace SweepState

open Classical in
/-- When all of the star has gone over, the tetrahedron in the place of a given one. -/
def fullTet (S : SweepState hT v w X L Y) (hX : ∀ u, u ∈ X ↔ ∃ a, cornerPoint hT u a = v) :
    T.Tet ≃ Y.tri.Tet where
  toFun u := S.role.symm (if h : u ∈ X then .inr (.inl ⟨u, h⟩) else .inl ⟨u, h⟩)
  invFun t := roleTet (S.role t)
  left_inv u := by
    simp only [Equiv.apply_symm_apply]
    split_ifs <;> rfl
  right_inv t := by
    obtain ⟨r, rfl⟩ := S.role.symm.surjective t
    refine congrArg S.role.symm ?_
    simp only [Equiv.apply_symm_apply]
    rcases r with u | u | f
    · simp [roleTet, u.2]
    · simp [roleTet, u.2]
    · obtain ⟨b, -, hb⟩ := f.2.1.exists_side false
      obtain ⟨b', -, hb'⟩ := f.2.1.exists_side true
      exact absurd ((hX _).2 ⟨b', hb'⟩) (f.2.2.1 ((hX _).2 ⟨b, hb⟩))

variable (S : SweepState hT v w X L Y) (hX : ∀ u, u ∈ X ↔ ∃ a, cornerPoint hT u a = v)

open Classical in
/-- What a tetrahedron is at the end. -/
theorem role_fullTet (u : T.Tet) :
    S.role (S.fullTet hX u) = if h : u ∈ X then .inr (.inl ⟨u, h⟩) else .inl ⟨u, h⟩ :=
  S.role.apply_symm_apply _

open Classical in
/-- The corners at the end. -/
theorem roleCorner_fullTet (u : T.Tet) (a : Fin 4) :
    roleCorner w (S.role (S.fullTet hX u)) a =
      if cornerPoint hT u a = v then w else cornerPoint hT u a := by
  rw [S.role_fullTet hX]
  split_ifs with h h' h' <;> simp [roleCorner]
  · simp [h']
  · simp [h']
  · exact absurd ((hX u).2 ⟨a, h'⟩) h

open Classical in
/-- The faces at the end. -/
theorem roleCell_fullTet (u : T.Tet) (a : Fin 4) :
    roleCell (S.role (S.fullTet hX u)) a =
      .inl (sideFace T u a, decide (∃ b, b ≠ a ∧ cornerPoint hT u b = v)) := by
  rw [S.role_fullTet hX]
  by_cases h : u ∈ X
  · obtain ⟨d, hd⟩ := (hX u).1 h
    rw [dif_pos h]
    refine congrArg (fun b => Sum.inl (sideFace T u a, b)) (decide_eq_decide.2 ?_)
    exact ⟨fun ha => ⟨d, fun e => ha (e ▸ hd), hd⟩,
      fun ⟨b, hb, hbv⟩ ha => hb (cornerPoint_injective hT u (hbv.trans ha.symm))⟩
  · rw [dif_neg h, decide_eq_false fun ⟨b, _, hb⟩ => h ((hX u).2 ⟨b, hb⟩)]
    rfl

open Classical in
/-- At the end glued sides are glued as at the start. -/
theorem keepsGluing_fullTet (s : T.Tet × Fin 4) :
    KeepsGluing (S.fullTet hX) (fun u => (S.num (S.fullTet hX u))⁻¹) s := by
  obtain ⟨t, a⟩ := s
  set e := S.fullTet hX
  set u := (T.neighbourSide t a).1
  set b := (T.neighbourSide t a).2
  have hnum : ∀ r d, S.num (e r) ((S.num (e r))⁻¹ d) = d := fun r d =>
    (S.num (e r)).apply_symm_apply d
  have hdeg : ∀ g : T.Edge, (univ.filter fun f => IsEdgeOfCut hT v X g f).card ≤ 2 := fun g => by
    rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    rintro f - ⟨hf, -⟩
    obtain ⟨b, -, hb⟩ := hf.1.exists_side false
    obtain ⟨b', -, hb'⟩ := hf.1.exists_side true
    exact hf.2.1 ((hX _).2 ⟨b, hb⟩) ((hX _).2 ⟨b', hb'⟩)
  have hne : u ≠ t := neighbourSide_fst_ne hT t a
  have hback : T.neighbourSide u b = (t, a) := T.neighbourSide_neighbourSide t a
  have hside : sideFace T u b = sideFace T t a := by
    obtain ⟨g, i, hg⟩ := T.exists_side_eq (t, a)
    obtain ⟨hg1, hg2⟩ := Prod.ext_iff.1 hg
    dsimp only at hg1 hg2
    simp only [u, b, ← hg1, ← hg2, sideFace]
    cases i <;> simp [neighbourSide_side_false, neighbourSide_side_true]
  have hcone : ∀ p q, (∃ d, d ≠ q ∧ cornerPoint hT p d = v) →
      ∃ d, d ≠ (T.neighbourSide p q).2 ∧ cornerPoint hT (T.neighbourSide p q).1 d = v := by
    rintro p q ⟨d, hd, hdv⟩
    exact ⟨T.gluingPerm p q d,
      fun h => hd ((T.gluingPerm p q).injective (h.trans (gluingPerm_apply_self T p q).symm)),
      (cornerPoint_neighbourSide hT hd).trans hdv⟩
  have hN : Y.tri.neighbourSide (e t) ((S.num (e t))⁻¹ a) = (e u, (S.num (e u))⁻¹ b) := by
    refine S.neighbourSide_eq hdeg (fun h => hne (e.injective (congrArg Prod.fst h)).symm) ?_
    rw [hnum, hnum, S.roleCell_fullTet hX, S.roleCell_fullTet hX, hside]
    refine congrArg (fun i => Sum.inl (sideFace T t a, i))
      (decide_eq_decide.2 ⟨fun h => ?_, hcone t a⟩)
    have := hcone u b h
    rwa [hback] at this
  refine ⟨hN, Equiv.ext fun d => ?_⟩
  obtain ⟨d, rfl⟩ := ((S.num (e t))⁻¹).surjective d
  show Y.tri.gluingPerm (e t) ((S.num (e t))⁻¹ a) ((S.num (e t))⁻¹ d) =
    (S.num (e u))⁻¹ (T.gluingPerm t a (((S.num (e t))⁻¹)⁻¹ ((S.num (e t))⁻¹ d)))
  rw [inv_inv, hnum]
  by_cases hd : d = a
  · rw [hd, gluingPerm_apply_self, gluingPerm_apply_self, hN]
  refine S.gluingPerm_eq (((S.num (e t))⁻¹).injective.ne hd) ?_
  rw [hN, hnum, hnum, S.roleCorner_fullTet hX, S.roleCorner_fullTet hX,
    cornerPoint_neighbourSide hT hd]

variable {X₀ : LinkedTriangulation M} {X : Finset X₀.tri.Tet}

/-- At the end of a sweep of a free vertex an isotopy ends in a map that carries the start to the
state, each tetrahedron to the one in its place with the same numbers of vertices. -/
theorem exists_carrying_of_hasLift [T2Space M]
    (S : SweepState X₀.quasiRegular v w X (linkNames X₀) Y) (hS : S.HasLift)
    (hX : ∀ u, u ∈ X ↔ ∃ a, cornerPoint X₀.quasiRegular u a = v)
    (hw : ∀ u a, cornerPoint X₀.quasiRegular u a ≠ w) (hfree : X₀.IsFree v) :
    ∃ h : I → M ≃ₜ M, Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
      ∃ C : LinkedTriangulation.Carrying (h 1) X₀ Y, ∀ u,
        C.tet u = S.fullTet hX u ∧ C.vertex u = (S.num (S.fullTet hX u))⁻¹ := by
  classical
  set e := S.fullTet hX
  let π : X₀.tri.Tet → Perm (Fin 4) := fun u => (S.num (e u))⁻¹
  have hnum : ∀ u d, S.num (e u) (π u d) = d := fun u d => (S.num (e u)).apply_symm_apply d
  have hrole : ∀ u, roleTet (S.role (e u)) = u := e.symm_apply_apply
  have hcorner : ∀ u a, cornerPoint Y.quasiRegular (e u) (π u a) =
      if cornerPoint X₀.quasiRegular u a = v then w else cornerPoint X₀.quasiRegular u a :=
    fun u a => by rw [S.corner_eq, hnum, S.roleCorner_fullTet hX]
  have hX' : ∀ u ∈ X, ∃ a, cornerPoint X₀.quasiRegular u a = v := fun u hu => (hX u).1 hu
  have hpat : ∀ t u x y, tetMap X₀.quasiRegular t x = tetMap X₀.quasiRegular u y ↔
      tetMap Y.quasiRegular (e t) (renamePoint (π t) x) =
        tetMap Y.quasiRegular (e u) (renamePoint (π u) y) :=
    tetMap_eq_iff_of_keepsGluing X₀.quasiRegular Y.quasiRegular (S.keepsGluing_fullTet hX)
  choose G hG using fun c : CornerAt X₀.quasiRegular v => hS (e c.1.1) c (hrole c.1.1).symm
  let g : (Σ _ : CornerAt X₀.quasiRegular v, stdSimplex ℝ (Fin 4)) → C(I, M) :=
    fun y => G y.1 (renamePoint (π y.1.1.1) y.2)
  have hg : Continuous g := by
    refine continuous_sigma fun c => (G c).continuous.comp ?_
    exact (Continuous.subtype_mk (f := fun x : stdSimplex ℝ (Fin 4) => fun a =>
      (x : Fin 4 → ℝ) ((π c.1.1).symm a)) (continuous_pi fun a =>
        (continuous_apply ((π c.1.1).symm a)).comp continuous_subtype_val) _ :)
  have hend : ∀ y, g y 1 = tetMap Y.quasiRegular (e y.1.1.1) (renamePoint (π y.1.1.1) y.2) :=
    fun y => (hG y.1 _).2.1
  have hbase : ∀ y, y.2.1 y.1.1.2 = 0 → g y = ray X₀.quasiRegular v y := by
    intro y hy
    refine ((hG y.1 _).2.2 fun a ha => ?_).trans ?_
    · obtain ⟨a, rfl⟩ := (π y.1.1.1).surjective a
      show y.2.1 ((π y.1.1.1).symm (π y.1.1.1 a)) = 0
      rw [Equiv.symm_apply_apply]
      rw [hcorner] at ha
      have hav : cornerPoint X₀.quasiRegular y.1.1.1 a = v := by
        by_contra h
        rw [if_neg h] at ha
        exact ha.elim h (hw _ _)
      rw [cornerPoint_injective _ _ (hav.trans y.1.2.symm)]
      exact hy
    · rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
  have hopen : ∀ y, 0 < y.2.1 y.1.1.2 → g y 1 ∈ openStar X₀.quasiRegular v ∧
      ray X₀.quasiRegular v y 1 ∈ openStar X₀.quasiRegular v := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [hend]
      refine S.mem_openStar hX' hw (a := π y.1.1.1 y.1.1.2) (.inr ?_) ?_
      · rw [hcorner, if_pos y.1.2]
      · show 0 < y.2.1 ((π y.1.1.1).symm (π y.1.1.1 y.1.1.2))
        rwa [Equiv.symm_apply_apply]
    · exact ⟨_, _, _, y.1.2, hy, (ray_one _ _ y).symm⟩
  have hends : ∀ y z, g y 1 = g z 1 ↔
      ray X₀.quasiRegular v y 1 = ray X₀.quasiRegular v z 1 := fun y z => by
    rw [hend, hend, ray_one, ray_one]
    exact (hpat _ _ _ _).symm
  have hiff : ∀ y z, g y = g z ↔ ray X₀.quasiRegular v y = ray X₀.quasiRegular v z := by
    intro y z
    rcases eq_or_lt_of_le (y.2.2.1 y.1.1.2) with hy | hy <;>
      rcases eq_or_lt_of_le (z.2.2.1 z.1.1.2) with hz | hz
    · rw [hbase y hy.symm, hbase z hz.symm]
    all_goals
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := (hends y z).1 (DFunLike.congr_fun h 1)
        refine ray_eq_of_mem_openStar (Set.mem_range_self y) (Set.mem_range_self z) h1 ?_
        first | exact (hopen y hy).2 | exact h1 ▸ (hopen z hz).2
      · have h1 := (hends y z).2 (DFunLike.congr_fun h 1)
        refine ray_eq_of_mem_openStar (hG y.1 _).1 (hG z.1 _).1 h1 ?_
        first | exact (hopen y hy).1 | exact h1 ▸ (hopen z hz).1
  have hrange : Set.range g = Set.range (ray X₀.quasiRegular v) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact (hG y.1 _).1
    rintro _ ⟨y, rfl⟩
    rcases eq_or_lt_of_le (y.2.2.1 y.1.1.2) with hy | hy
    · exact ⟨y, hbase y hy.symm⟩
    obtain ⟨t, z, hz⟩ := exists_tetMap_eq Y.quasiRegular (ray X₀.quasiRegular v y 1)
    obtain ⟨u, rfl⟩ := e.surjective t
    obtain ⟨x, rfl⟩ : ∃ x, renamePoint (π u) x = z :=
      ⟨renamePoint (π u)⁻¹ z, by rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]⟩
    have hu : ∃ a, cornerPoint X₀.quasiRegular u a = v := by
      by_contra hno
      have hu : u ∉ X := fun h => hno ((hX u).1 h)
      have hmap := S.map_old (e u) ⟨u, hu⟩ (by rw [S.role_fullTet hX, dif_neg hu])
        (renamePoint (π u) x)
      rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one] at hmap
      obtain ⟨b, hb, -⟩ := exists_tetMap_towardsVertex_eq X₀.quasiRegular y.1.2 hy
        ((ray_one _ _ y).symm.trans (hz.symm.trans hmap)) 1
      exact hno ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hu
    refine ⟨⟨⟨(u, a), ha⟩, x⟩, ray_eq_of_mem_openStar (hG _ _).1 (Set.mem_range_self y)
      ((hend _).trans hz) ?_⟩
    rw [hend, hz]
    exact (hopen y hy).2
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ :=
    exists_isotopy_of_starLift X₀.quasiRegular v hg hrange hiff hbase
  refine ⟨H, hH, hH0, ⟨e, π, fun t x => ?_, fun t a b hab => ?_⟩, fun u => ⟨rfl, rfl⟩⟩
  · by_cases ht : ∃ a, cornerPoint X₀.quasiRegular t a = v
    · obtain ⟨a, ha⟩ := ht
      exact (hH1 ⟨⟨(t, a), ha⟩, x⟩).trans (hend _)
    · have hu : t ∉ X := fun h => ht ((hX t).1 h)
      refine (hHfix 1 _ ?_).trans (Eq.symm ?_)
      · rintro ⟨u, a, y, ha, hy, he⟩
        obtain ⟨b, hb, -⟩ := exists_tetMap_towardsVertex_eq X₀.quasiRegular ha hy he 1
        exact ht ⟨b, hb⟩
      · refine (S.map_old (e t) ⟨t, hu⟩ (by rw [S.role_fullTet hX, dif_neg hu]) _).trans ?_
        rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one]
  · rw [S.link_iff _ _ _ ((π t).injective.ne hab), hnum, hnum, S.role_fullTet hX]
    have hmem : ∀ E, (Sum.inl (E, false) : SplitEdge X₀.tri) ∈ linkNames X₀ ↔ E ∈ X₀.linkEdges :=
      fun E => Function.Injective.mem_set_image fun p q h => congrArg Prod.fst (Sum.inl_injective h)
    by_cases h : t ∈ X
    · simp only [dif_pos h, roleEdge]
      by_cases hv : cornerPoint X₀.quasiRegular t a = v ∨ cornerPoint X₀.quasiRegular t b = v
      · refine iff_of_false ?_ fun hE => hfree.2 _ hE ?_
        · rintro ⟨E, -, hE⟩
          simp [hv] at hE
        · rw [edgeEnds_edgeOf _ hab, Sym2.mem_iff]
          exact hv.imp Eq.symm Eq.symm
      · rw [decide_eq_false hv]
        exact hmem _
    · simp only [dif_neg h, roleEdge]
      exact hmem _

end SweepState

end SpineCalculus
