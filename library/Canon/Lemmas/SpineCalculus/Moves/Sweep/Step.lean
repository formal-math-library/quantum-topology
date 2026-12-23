/-
One step of a sweep as a bistellar flip.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Flipped
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Roles

/-!
# A step of a sweep

In a state of a sweep the tetrahedra that a step removes form the patch of a bistellar flip, and
the triangulation after this flip is the next state, as soon as its link is named by the same set.

## Main definitions

* `SpineCalculus.SweepState.stepPatch`: the patch of the flip.
* `SpineCalculus.SweepState.newRole`: the tetrahedra after it in the next split.

## Main results

* `SpineCalculus.SweepState.cell_glueTo`, `SpineCalculus.SweepState.flipMap_vertex`: gluing and
  corners after the flip.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset Equiv
open SpineCalculus.Flip

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v w : M}
  {X : Finset T.Tet} {L : Set (SplitEdge T)} {Y : LinkedTriangulation M} {x : T.Tet} {c : Fin 4}

variable (T x c) in
/-- The number of a vertex from its place among the names beside `a`. -/
def fivePerm (a : Fin 5) : Perm (Fin 4) :=
  Equiv.ofBijective (fun j => fiveIndex T x c a (a.succAbove j))
    (Finite.injective_iff_bijective.1 fun i j h => Fin.succAbove_right_injective
      (fiveIndex_injOn (T := T) (x := x) (c := c) (Fin.succAbove_ne a i) (Fin.succAbove_ne a j) h))

namespace SweepState

variable (S : SweepState hT v w X L Y) (hc : cornerPoint hT x c = v) (hx : x ∉ X)

open Classical in
/-- The tetrahedron of the state that misses a name. -/
def stepTet (p : ↥(stepNames T X x c)) : Y.tri.Tet :=
  S.role.symm (stepRole ((stepNames_spec (hT := hT) hc hx p.1).1 p.2))

open Classical in
/-- The order of its vertices among the names. -/
def stepOrder (p : ↥(stepNames T X x c)) : Perm (Fin 4) :=
  (fivePerm T x c p.1).symm * S.num (S.stepTet hc hx p)

/-- The vertex of a name has the number of that name. -/
theorem num_stepTet (p : ↥(stepNames T X x c)) (b : Fin 4) :
    S.num (S.stepTet hc hx p) b = fiveIndex T x c p.1 (name p.1 (S.stepOrder hc hx p) b) := by
  conv_lhs => rw [← (fivePerm T x c p.1).apply_symm_apply (S.num (S.stepTet hc hx p) b)]
  rfl

/-- The side opposite the vertex of a name. -/
theorem num_place (p : ↥(stepNames T X x c)) {n : Fin 5} (hn : n ≠ p.1) :
    S.num (S.stepTet hc hx p) (place p.1 (S.stepOrder hc hx p) n) = fiveIndex T x c p.1 n := by
  rw [num_stepTet, name_place _ hn]

/-- The corner of a name is its point. -/
theorem cornerPoint_stepTet (p : ↥(stepNames T X x c)) (b : Fin 4) :
    cornerPoint Y.quasiRegular (S.stepTet hc hx p) b =
      fivePoint hT w x (name p.1 (S.stepOrder hc hx p) b) := by
  rw [S.corner_eq, num_stepTet, stepTet, Equiv.apply_symm_apply,
    roleCorner_stepRole hc _ (name_ne _ _ _)]

/-- The face of a side of a tetrahedron of the step. -/
theorem roleCell_stepTet (p : ↥(stepNames T X x c)) {n : Fin 5} (hn : n ≠ p.1) :
    roleCell (S.role (S.stepTet hc hx p))
      (S.num (S.stepTet hc hx p) (place p.1 (S.stepOrder hc hx p) n)) = fiveCell T x c p.1 n := by
  rw [num_place S hc hx p hn, stepTet, Equiv.apply_symm_apply, roleCell_stepRole hc _ hn]

/-- Different names have different tetrahedra. -/
theorem stepTet_injective : Function.Injective (S.stepTet hc hx) := fun _ _ h =>
  Subtype.ext (stepRole_injective hT _ _ (S.role.symm.injective h))

open Classical in
/-- The tetrahedra that a step removes are glued as a flip requires. -/
def stepPatch
    (hdeg : ∀ e : T.Edge, (univ.filter fun f => IsEdgeOfCut hT v X e f).card ≤ 2) :
    Patch Y.tri (stepNames T X x c) where
  tet := S.stepTet hc hx
  tet_injective := S.stepTet_injective hc hx
  order := S.stepOrder hc hx
  glue p q hpq := by
    have hne : p.1 ≠ q.1 := Subtype.coe_injective.ne hpq
    have h1 := S.neighbourSide_eq hdeg
      (a := place p.1 (S.stepOrder hc hx p) q.1) (a' := place q.1 (S.stepOrder hc hx q) p.1)
      (t := S.stepTet hc hx p) (t' := S.stepTet hc hx q)
      (fun h => hpq (S.stepTet_injective hc hx (congrArg Prod.fst h)))
      (by rw [S.roleCell_stepTet hc hx q hne, S.roleCell_stepTet hc hx p hne.symm,
        fiveCell_comm _ _ hne.symm])
    refine ⟨h1, Equiv.ext fun b => ?_⟩
    by_cases hb : b = place p.1 (S.stepOrder hc hx p) q.1
    · rw [hb, gluingPerm_apply_self, h1, corr_place _ _ hne]
    · refine cornerPoint_injective Y.quasiRegular (S.stepTet hc hx q) ?_
      have h2 := cornerPoint_neighbourSide Y.quasiRegular (t := S.stepTet hc hx p) hb
      rw [congrArg Prod.fst h1] at h2
      rw [h2, S.cornerPoint_stepTet, S.cornerPoint_stepTet, name_corr,
        Equiv.swap_apply_of_ne_of_ne (name_ne _ _ _)
          fun h => hb (by rw [← h, place_name])]

variable (hdeg : ∀ e : T.Edge,
  (@Finset.filter _ (IsEdgeOfCut hT v X e) (Classical.decPred _) univ).card ≤ 2)

/-- The order of the vertices of the new tetrahedra: that of the names. -/
abbrev stepOrd (T : GluedTetrahedra M) (X : Finset T.Tet) (x : T.Tet) (c : Fin 4) :
    ↥(stepNames T X x c)ᶜ → Perm (Fin 4) :=
  fun _ => 1

open Classical in
/-- What each tetrahedron after the flip is. -/
def newRole : (S.stepPatch hc hx hdeg).NewTet → SplitRole hT v (insert x X)
  | .inl t => keepRole hc hx (S.role t.1) fun a ha h => t.2 (by
      have hmem : a ∈ stepNames T X x c := by
        by_contra hn
        have h' := (stepNames_spec (hT := hT) hc hx a).2 hn
        simp only [stepNames, mem_filter, mem_univ, true_and, not_or] at hn
        rcases ha.cases with ⟨h4, -⟩ | ⟨-, -, hxX⟩ | ⟨i, -, -, rfl, hi, hf⟩
        · exact hn.1 h4
        · exact hx hxX
        · rw [isCutFace_sideFace_iff hc hi] at hf
          exact hn.2 ⟨i, rfl, hi, not_not.1 fun h => hx (hf.2 h)⟩
      exact ⟨⟨a, hmem⟩, S.role.injective (by
        show S.role (S.role.symm _) = _
        rw [Equiv.apply_symm_apply, ← h])⟩)
  | .inr q => stepRole ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2))

/-- The numbers of the vertices of the tetrahedra after the flip. -/
def newNum : (S.stepPatch hc hx hdeg).NewTet → Perm (Fin 4)
  | .inl t => S.num t.1
  | .inr q => fivePerm T x c q.1

/-- Different tetrahedra after the flip are different in the split. -/
theorem newRole_injective : Function.Injective (S.newRole hc hx hdeg) := by
  classical
  intro y y' h
  have hname := congrArg roleName h
  have hmix : ∀ (t : {t : Y.tri.Tet // t ∉ Set.range (S.stepPatch hc hx hdeg).tet})
      (q : ↥(stepNames T X x c)ᶜ),
      roleName (S.newRole hc hx hdeg (.inl t)) ≠ roleName (S.newRole hc hx hdeg (.inr q)) := by
    intro t q h
    simp only [newRole, roleName_keepRole] at h
    rcases roleName_stepRole ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2)) with
      ⟨-, h4⟩ | ⟨h', -⟩ | ⟨i, h', -, hi, hf⟩
    · exact mem_compl.1 q.2 (h4 ▸ by simp [stepNames])
    · rw [h'] at h
      rcases hr : S.role t.1 with u | u | f <;> rw [hr] at h <;> simp [roleName] at h
      exact hx (h ▸ u.2)
    · rw [h'] at h
      rcases hr : S.role t.1 with u | u | f <;> rw [hr] at h <;> simp [roleName] at h
      have hf' := f.2
      rw [h, isCutFace_sideFace_iff hc hi] at hf'
      rw [isCutFace_sideFace_iff hc hi] at hf
      simp [neighbourSide_fst_ne hT x i, hx] at hf hf'
      exact hf hf'
  rcases y with t | q <;> rcases y' with t' | q'
  · simp only [newRole, roleName_keepRole] at hname
    exact congrArg Sum.inl (Subtype.ext (S.role.injective (roleName_injective hname)))
  · exact absurd hname (hmix t q')
  · exact absurd hname.symm (hmix t' q)
  · exact congrArg Sum.inr (Subtype.ext (stepRole_injective hT
      ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2))
      ((stepNames_spec (hT := hT) hc hx q'.1).2 (mem_compl.1 q'.2)) h))

/-- Every tetrahedron of the next split is there after the flip. -/
theorem newRole_surjective : Function.Surjective (S.newRole hc hx hdeg) := by
  classical
  intro r'
  rcases exists_stepRole_or_keepRole (c := c) hc hx r' with ⟨a, ha, rfl⟩ | ⟨r, h, rfl⟩
  · have hmem : a ∉ stepNames T X x c := by
      simp only [stepNames, mem_filter, mem_univ, true_and]
      rintro (rfl | ⟨i, rfl, hi, hiX⟩)
      · rcases ha.cases with ⟨-, h⟩ | ⟨h, -⟩ | ⟨_, h, -⟩
        · exact h (mem_insert_self _ _)
        all_goals exact h rfl
      · rcases ha.cases with ⟨h4, -⟩ | ⟨-, h, -⟩ | ⟨j, -, -, hj, -, hf⟩
        · exact castSucc_ne_four i h4
        · exact hi (Fin.castSucc_injective _ h)
        · obtain rfl := Fin.castSucc_injective _ hj
          simp [isCutFace_sideFace_iff hc hi, hiX] at hf
    exact ⟨.inr ⟨a, mem_compl.2 hmem⟩, rfl⟩
  · have ht : S.role.symm r ∉ Set.range (S.stepPatch hc hx hdeg).tet := by
      rintro ⟨p, hp⟩
      exact h p.1 _ (S.role.symm.injective hp)
    refine ⟨.inl ⟨_, ht⟩, roleName_injective ?_⟩
    simp [newRole, roleName_keepRole]

/-- The corners, faces and maps carried by a side that takes the place of an old one. -/
theorem cell_corresp {z : Y.tri.Tet × Fin 4} {y : (S.stepPatch hc hx hdeg).NewTet × Fin 4}
    {φ : Perm (Fin 4)} (h : (S.stepPatch hc hx hdeg).Corresp (stepOrd T X x c) z y φ) :
    roleCell (S.newRole hc hx hdeg y.1) (S.newNum hc hx hdeg y.1 y.2) =
      roleCell (S.role z.1) (S.num z.1 z.2) := by
  classical
  cases h with
  | keep t a => exact roleCell_keepRole hc hx _ _
  | flip p q =>
    show roleCell (stepRole ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2)))
        (fiveIndex T x c q.1 (q.1.succAbove (place q.1 1 p.1))) =
      roleCell (S.role (S.stepTet hc hx p))
        (S.num (S.stepTet hc hx p) (place p.1 (S.stepOrder hc hx p) q.1))
    have hne : (p.1 : Fin 5) ≠ q.1 := Flip.Patch.coe_ne p q
    rw [S.roleCell_stepTet hc hx p hne.symm, show q.1.succAbove (place q.1 1 p.1) = p.1 from
      name_place 1 hne, roleCell_stepRole hc _ hne, fiveCell_comm _ _ hne.symm]

/-- The faces after the flip agree across each gluing. -/
theorem cell_glueTo {y y' : (S.stepPatch hc hx hdeg).NewTet × Fin 4} {ρ : Perm (Fin 4)}
    (h : (S.stepPatch hc hx hdeg).GlueTo (stepOrd T X x c) y y' ρ) :
    roleCell (S.newRole hc hx hdeg y'.1) (S.newNum hc hx hdeg y'.1 y'.2) =
      roleCell (S.newRole hc hx hdeg y.1) (S.newNum hc hx hdeg y.1 y.2) := by
  classical
  cases h with
  | inner q r hqr =>
    show roleCell (stepRole ((stepNames_spec (hT := hT) hc hx r.1).2 (mem_compl.1 r.2)))
        (fiveIndex T x c r.1 (r.1.succAbove (place r.1 1 q.1))) =
      roleCell (stepRole ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2)))
        (fiveIndex T x c q.1 (q.1.succAbove (place q.1 1 r.1)))
    have hne : q.1 ≠ r.1 := Subtype.coe_injective.ne hqr
    rw [show r.1.succAbove (place r.1 1 q.1) = q.1 from name_place 1 hne,
      show q.1.succAbove (place q.1 1 r.1) = r.1 from name_place 1 hne.symm,
      roleCell_stepRole hc _ hne, roleCell_stepRole hc _ hne.symm, fiveCell_comm _ _ hne.symm]
  | @outer z _ _ φ ψ h h' =>
    rw [S.cell_corresp hc hx hdeg h', S.cell_corresp hc hx hdeg h]
    exact S.cell_eq z.1 z.2

/-- The tetrahedra after the flip have the corners of the next split. The new vertex, which there is
when only `x` is removed, is to be `w`. -/
theorem flipMap_vertex (hP : (stepNames T X x c).Nonempty)
    (hcentre : stepNames T X x c = {4} → ∀ q : ↥(stepNames T X x c)ᶜ,
      (S.stepPatch hc hx hdeg).flipMap (stepOrd T X x c) Y.quasiRegular.1 hP (.inr q)
        ⟨Pi.single (place q.1 1 4) 1, single_mem_stdSimplex ℝ _⟩ = w)
    (y : (S.stepPatch hc hx hdeg).NewTet) (b : Fin 4) :
    (S.stepPatch hc hx hdeg).flipMap (stepOrd T X x c) Y.quasiRegular.1 hP y
        ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩ =
      roleCorner w (S.newRole hc hx hdeg y) (S.newNum hc hx hdeg y b) := by
  classical
  rcases y with t | q
  · simp only [newRole, roleCorner_keepRole]
    exact S.corner_eq t.1 b
  show _ = roleCorner w (stepRole ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2)))
    (fiveIndex T x c q.1 (q.1.succAbove b))
  rw [roleCorner_stepRole hc _ (Fin.succAbove_ne _ _)]
  by_cases hex : ∃ p : ↥(stepNames T X x c), (p.1 : Fin 5) ≠ q.1.succAbove b
  · obtain ⟨p, hp⟩ := hex
    set a := place p.1 (S.stepOrder hc hx p) (q.1.succAbove b) with ha
    have hφ : corr p.1 q.1 (S.stepOrder hc hx p) (stepOrd T X x c q) a = b := by
      refine name_injective q.1 1 ?_
      show name q.1 (stepOrd T X x c q) _ = q.1.succAbove b
      rw [name_corr, ha, name_place _ hp.symm,
        Equiv.swap_apply_of_ne_of_ne hp.symm (Fin.succAbove_ne _ _)]
    have hz : (Pi.single a 1 : Fin 4 → ℝ) (place p.1 (S.stepOrder hc hx p) q.1) = 0 := by
      refine Pi.single_eq_of_ne ?_ _
      rw [ha]
      exact fun e => Fin.succAbove_ne q.1 b
        (Flip.Patch.place_injOn hp.symm (Flip.Patch.coe_ne p q).symm e.symm)
    have h1 := Flip.Patch.flipMap_corresp Y.quasiRegular.1 hP
      (Flip.Patch.Corresp.flip (X := S.stepPatch hc hx hdeg) (ord := stepOrd T X x c) p q)
      ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ hz
    have h2 : renamePoint (corr p.1 q.1 (S.stepOrder hc hx p) (stepOrd T X x c q))
        ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ =
          ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩ := by
      refine (eq_renamePoint fun d => ?_).symm
      rw [← hφ]
      simp [Pi.single_apply]
    rw [show (stepOrd T X x c q) = (1 : Perm (Fin 4)) from rfl] at h2
    rw [← h2]
    refine h1.trans ((S.cornerPoint_stepTet hc hx p a).trans ?_)
    rw [ha, name_place _ hp.symm]
  · rw [not_exists] at hex
    have h4 : q.1.succAbove b = 4 := (not_not.1 (hex ⟨4, by simp [stepNames]⟩)).symm
    have hP4 : stepNames T X x c = {4} := eq_singleton_iff_unique_mem.2
      ⟨by simp [stepNames], fun a ha => (not_not.1 (hex ⟨a, ha⟩)).trans h4⟩
    have hb : place q.1 1 4 = b := by rw [← h4]; exact place_name q.1 1 b
    rw [h4]
    conv_lhs => rw [← hb]
    rw [hcentre hP4 q]
    simp [fivePoint]

end SweepState

end SpineCalculus
