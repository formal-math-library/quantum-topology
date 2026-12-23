/-
The next state of a sweep.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Linked
import Canon.Lemmas.SpineCalculus.Moves.Sweep.Step

/-!
# The next state of a sweep

When no edge that a step removes or makes is named in the link, the step is a flip of linked
triangulations, and the result is a state of the sweep at the larger set.

## Main definitions

* `SpineCalculus.SweepState.stepSite`: the step as a flip of linked triangulations.
* `SpineCalculus.SweepState.next`: the state after the step.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset Equiv
open SpineCalculus.Flip QuantumHyperbolic

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular} {v w : M}
  {X : Finset T.Tet} {L : Set (SplitEdge T)} {Y : LinkedTriangulation M} {x : T.Tet} {c : Fin 4}

variable (T X x c L) in
/-- No edge that the step at `x` removes or makes is named in `L`. -/
def IsLinkFreeStep : Prop :=
  ∀ m n : Fin 5, m ≠ n →
    (stepNames T X x c ⊆ {m, n} ∨ (stepNames T X x c)ᶜ ⊆ {m, n}) → fiveEdge T x c m n ∉ L

/-- The first name is always there. -/
theorem four_mem_stepNames : (4 : Fin 5) ∈ stepNames T X x c := by
  simp [stepNames]

/-- The number of `v` is never among the names before the step. -/
theorem castSucc_notMem_stepNames : c.castSucc ∉ stepNames T X x c := by
  simp only [stepNames, mem_filter, mem_univ, true_and, not_or, not_exists, not_and]
  exact ⟨castSucc_ne_four c, fun i h hi => absurd (Fin.castSucc_injective _ h).symm hi⟩

namespace SweepState

variable (S : SweepState hT v w X L Y) (hc : cornerPoint hT x c = v) (hx : x ∉ X)

open Classical in
/-- An edge of the tetrahedra of a step is in the link when its name is in `L`. -/
theorem edgeOf_stepTet_mem_iff (p : ↥(stepNames T X x c)) {m n : Fin 5} (hm : m ≠ p.1)
    (hn : n ≠ p.1) (hmn : m ≠ n) :
    edgeOf Y.tri (S.stepTet hc hx p) (place p.1 (S.stepOrder hc hx p) m)
        (place p.1 (S.stepOrder hc hx p) n) ∈ Y.linkEdges ↔ fiveEdge T x c m n ∈ L := by
  rw [S.link_iff _ _ _ fun h => hmn (by
      rw [← name_place (S.stepOrder hc hx p) hm, h, name_place _ hn]),
    S.num_place hc hx p hm, S.num_place hc hx p hn, stepTet, Equiv.apply_symm_apply,
    roleEdge_stepRole hc _ hm hn hmn]

variable (hdeg : ∀ e : T.Edge,
  (@Finset.filter _ (IsEdgeOfCut hT v X e) (Classical.decPred _) univ).card ≤ 2)
  (hw : ∀ a, cornerPoint hT x a ≠ w) (hL : IsLinkFreeStep T X L x c)

/-- A step as a flip of linked triangulations. -/
@[reducible]
def stepSite : Y.FlipSite (stepNames T X x c) where
  toPatch := S.stepPatch hc hx hdeg
  nonempty := ⟨4, four_mem_stepNames⟩
  nonempty_compl := ⟨c.castSucc, mem_compl.2 castSucc_notMem_stepNames⟩
  apex_ne h2 p q hpq he := by
    have hne : (q : Fin 5) ≠ p := Subtype.coe_injective.ne hpq.symm
    have he' : fivePoint hT w x (q : Fin 5) = fivePoint hT w x (p : Fin 5) := by
      have h1 := S.cornerPoint_stepTet hc hx p (place p.1 (S.stepOrder hc hx p) q)
      have h2 := S.cornerPoint_stepTet hc hx q (place q.1 (S.stepOrder hc hx q) p)
      rw [name_place _ hne] at h1
      rw [name_place _ hne.symm] at h2
      exact (h1.symm.trans he).trans h2
    have h4 : (q : Fin 5) = 4 ∨ (p : Fin 5) = 4 := by
      by_contra h
      rw [not_or] at h
      have : 3 ≤ #(stepNames T X x c) := by
        refine le_trans ?_ (card_le_card (show {(4 : Fin 5), (p : Fin 5), (q : Fin 5)} ⊆
          stepNames T X x c by simp [insert_subset_iff, four_mem_stepNames, p.2, q.2]))
        rw [card_insert_of_notMem (by simp [Ne.symm h.1, Ne.symm h.2]), card_pair hne.symm]
      omega
    rcases h4 with h4 | h4
    · obtain ⟨j, hj⟩ := exists_castSucc (h4 ▸ hne.symm : (p : Fin 5) ≠ 4)
      rw [h4, hj] at he'
      simp [fivePoint, castSucc_ne_four] at he'
      exact hw j he'.symm
    · obtain ⟨j, hj⟩ := exists_castSucc (h4 ▸ hne : (q : Fin 5) ≠ 4)
      rw [h4, hj] at he'
      simp [fivePoint, castSucc_ne_four] at he'
      exact hw j he'
  notMem e he hrem := by
    obtain ⟨p, m, n, hm, hn, hmn, hsub, rfl⟩ := hrem
    exact hL m n hmn (.inr hsub) ((S.edgeOf_stepTet_mem_iff hc hx p hm hn hmn).1 he)

variable [T2Space M]

/-- The linked triangulation after the step. -/
abbrev stepResult : LinkedTriangulation M :=
  (S.stepSite hc hx hdeg hw hL).flip (stepOrd T X x c)

open Classical in
/-- The state after a step. If the step removes `x` alone, the new vertex is to be `w`. -/
def next (hcentre : stepNames T X x c = {4} → point T hT.1 x stdSimplex.barycenter = w) :
    SweepState hT v w (insert x X) L (S.stepResult hc hx hdeg hw hL) where
  role := Equiv.ofBijective (S.newRole hc hx hdeg)
    ⟨S.newRole_injective hc hx hdeg, S.newRole_surjective hc hx hdeg⟩
  num := S.newNum hc hx hdeg
  corner_eq y b := by
    refine S.flipMap_vertex hc hx hdeg ⟨4, four_mem_stepNames⟩ (fun hP q => ?_) y b
    have hq : (q : Fin 5) ≠ 4 := fun h => mem_compl.1 q.2 (h ▸ four_mem_stepNames)
    let p : ↥(stepNames T X x c) := ⟨4, four_mem_stepNames⟩
    refine ((S.stepPatch hc hx hdeg).corner_flipped_centre (stepOrd T X x c) Y.quasiRegular.1
      ⟨4, four_mem_stepNames⟩ ⟨c.castSucc, mem_compl.2 castSucc_notMem_stepNames⟩ q
      (place q.1 1 4) p hP (name_place 1 hq.symm)).trans ?_
    have hold : S.role (S.stepTet hc hx p) = .inl ⟨x, hx⟩ := by
      simp [stepTet, stepRole, p]
    refine ((S.map_old _ _ hold stdSimplex.barycenter).trans ?_).trans (hcentre hP)
    exact congrArg (T.tetrahedronMap x) (Subtype.ext (funext fun a => rfl))
  cell_eq y b := by
    have h := (S.stepPatch hc hx hdeg).glueTo_partnerData (stepOrd T X x c) (y, b)
    have h1 := ((S.stepPatch hc hx hdeg).glue_flipped (stepOrd T X x c) Y.quasiRegular.1
      ⟨4, four_mem_stepNames⟩ ⟨c.castSucc, mem_compl.2 castSucc_notMem_stepNames⟩ h).1
    dsimp only at h1 ⊢
    rw [show (S.stepResult hc hx hdeg hw hL).tri.neighbourSide y b = _ from h1]
    exact S.cell_glueTo hc hx hdeg h
  map_old y u hy z := by
    have hname := congrArg roleName hy
    rcases y with t | q
    · replace hname : roleName (S.newRole hc hx hdeg (.inl t)) = _ := hname
      simp only [newRole, roleName_keepRole] at hname
      rcases hr : S.role t.1 with u' | u' | f <;> rw [hr] at hname <;> simp [roleName] at hname
      refine (S.map_old t.1 u' hr z).trans ?_
      obtain ⟨u, hu⟩ := u
      obtain ⟨u', hu'⟩ := u'
      dsimp only at hname
      subst hname
      rfl
    · replace hname : roleName (S.newRole hc hx hdeg (.inr q)) = _ := hname
      simp only [newRole] at hname
      rcases roleName_stepRole ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2)) with
        ⟨-, h⟩ | ⟨h, -⟩ | ⟨i, h, -⟩
      · exact absurd (h ▸ four_mem_stepNames) (mem_compl.1 q.2)
      all_goals rw [h] at hname; simp [roleName] at hname
  map_base y u hy a ha z hz := by
    have hname := congrArg roleName hy
    rcases y with t | q
    · replace hname : roleName (S.newRole hc hx hdeg (.inl t)) = _ := hname
      simp only [newRole, roleName_keepRole] at hname
      rcases hr : S.role t.1 with u' | u' | f <;> rw [hr] at hname <;> simp [roleName] at hname
      obtain ⟨u, hu⟩ := u
      obtain ⟨u', hu'⟩ := u'
      dsimp only at hname ha
      subst hname
      exact S.map_base t.1 ⟨u', hu'⟩ hr a ha z hz
    · replace hname : roleName (S.newRole hc hx hdeg (.inr q)) = _ := hname
      simp only [newRole] at hname
      rcases roleName_stepRole ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2)) with
        ⟨h, -⟩ | ⟨h, hqc⟩ | ⟨i, h, -⟩ <;> rw [h] at hname <;> simp [roleName] at hname
      obtain ⟨u, hu⟩ := u
      dsimp only at hname ha
      subst hname
      let p : ↥(stepNames T X x c) := ⟨4, four_mem_stepNames⟩
      have hpq : (p : Fin 5) ≠ q := Flip.Patch.coe_ne p q
      have hnum : S.newNum hc hx hdeg (.inr q) a = c :=
        cornerPoint_injective hT x (ha.trans hc.symm)
      have hroot : S.newNum hc hx hdeg (.inr q) (place q.1 1 4) = c := by
        show fiveIndex T x c q.1 (q.1.succAbove _) = c
        rw [show q.1.succAbove (place q.1 1 4) = 4 from name_place 1 hpq, hqc]
        simp [fiveIndex, castSucc_ne_four]
      obtain rfl : a = place q.1 1 4 :=
        (S.newNum hc hx hdeg (.inr q)).injective (hnum.trans hroot.symm)
      set φ := corr p.1 q.1 (S.stepOrder hc hx p) (stepOrd T X x c q) with hφ
      have hold : S.role (S.stepTet hc hx p) = .inl ⟨x, hx⟩ := by
        simp [stepTet, stepRole, p]
      have hperm : S.num (S.stepTet hc hx p) * φ⁻¹ = S.newNum hc hx hdeg (.inr q) := by
        refine Equiv.ext fun b => ?_
        rw [Perm.mul_apply, S.num_stepTet, hφ, corr_symm, name_corr]
        show fiveIndex T x c p.1 (Equiv.swap q.1 p.1 (q.1.succAbove b)) =
          fiveIndex T x c q.1 (q.1.succAbove b)
        have hne := Fin.succAbove_ne q.1 b
        generalize q.1.succAbove b = n at hne ⊢
        rw [hqc] at hne ⊢
        by_cases hn : n = 4
        · subst hn
          simp [p, fiveIndex, castSucc_ne_four, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hne hn]
          obtain ⟨j, rfl⟩ := exists_castSucc hn
          simp [p, fiveIndex, castSucc_ne_four]
      have hz' : (renamePoint φ⁻¹ z : Fin 4 → ℝ) (place p.1 (S.stepOrder hc hx p) q.1) = 0 := by
        show (z : Fin 4 → ℝ) (φ (place p.1 (S.stepOrder hc hx p) q.1)) = 0
        rw [hφ, corr_place _ _ hpq]
        exact hz
      have h1 : (S.stepPatch hc hx hdeg).flipMap (stepOrd T X x c) Y.quasiRegular.1
          ⟨4, four_mem_stepNames⟩ (.inr q) (renamePoint φ (renamePoint φ⁻¹ z)) =
            point Y.tri Y.quasiRegular.1 (S.stepTet hc hx p) (renamePoint φ⁻¹ z) :=
        Flip.Patch.flipMap_corresp Y.quasiRegular.1 ⟨4, four_mem_stepNames⟩
          (Flip.Patch.Corresp.flip (X := S.stepPatch hc hx hdeg) (ord := stepOrd T X x c) p q)
          (renamePoint φ⁻¹ z) hz'
      rw [renamePoint_renamePoint, mul_inv_cancel, renamePoint_one] at h1
      refine h1.trans ((S.map_old _ _ hold (renamePoint φ⁻¹ z)).trans ?_)
      rw [← hperm]
      rfl
  link_iff y a b hab := by
    rcases y with t | q
    · refine ((S.stepSite hc hx hdeg hw hL).mem_linkEdges_flip_iff (stepOrd T X x c)
        ((S.stepPatch hc hx hdeg).edgeSet_flipped_inl (stepOrd T X x c) _ _ _ t hab)).trans ?_
      rw [S.link_iff _ _ _ hab]
      show _ ↔ roleEdge (S.newRole hc hx hdeg (.inl t)) (S.num t.1 a) (S.num t.1 b) ∈ L
      simp only [newRole, roleEdge_keepRole]
    have hmn : name q.1 1 a ≠ name q.1 1 b := (name_injective q.1 1).ne hab
    have hname : roleEdge (S.newRole hc hx hdeg (.inr q)) (S.newNum hc hx hdeg (.inr q) a)
        (S.newNum hc hx hdeg (.inr q) b) = fiveEdge T x c (name q.1 1 a) (name q.1 1 b) :=
      roleEdge_stepRole hc ((stepNames_spec (hT := hT) hc hx q.1).2 (mem_compl.1 q.2))
        (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) hmn
    show _ ↔ roleEdge (S.newRole hc hx hdeg (.inr q)) (S.newNum hc hx hdeg (.inr q) a)
      (S.newNum hc hx hdeg (.inr q) b) ∈ L
    rw [hname]
    have hplace : ∀ i, place q.1 (stepOrd T X x c q) (name q.1 1 i) = i := fun i => place_name _ _ i
    by_cases hsub : stepNames T X x c ⊆ {name q.1 1 a, name q.1 1 b}
    · refine iff_of_false ?_ (hL _ _ hmn (.inl hsub))
      have h := (S.stepSite hc hx hdeg hw hL).edgeOf_notMem_linkEdges_flip (stepOrd T X x c) q hmn
        (name_ne _ _ _) (name_ne _ _ _) hsub
      rwa [hplace, hplace] at h
    · obtain ⟨p, hp, hp'⟩ := Finset.not_subset.1 hsub
      rw [mem_insert, mem_singleton, not_or] at hp'
      have h := (S.stepPatch hc hx hdeg).edgeSet_flipped_inr (stepOrd T X x c) Y.quasiRegular.1
        ⟨4, four_mem_stepNames⟩ ⟨c.castSucc, mem_compl.2 castSucc_notMem_stepNames⟩ ⟨p, hp⟩ q hmn
        (Ne.symm hp'.1) (Ne.symm hp'.2) (name_ne _ _ _) (name_ne _ _ _)
      rw [hplace, hplace] at h
      exact ((S.stepSite hc hx hdeg hw hL).mem_linkEdges_flip_iff (stepOrd T X x c) h).trans
        (S.edgeOf_stepTet_mem_iff hc hx ⟨p, hp⟩ (Ne.symm hp'.1) (Ne.symm hp'.2) hmn)

end SweepState

end SpineCalculus
