import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.GradedMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Ends
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Diagram

/-!
# Replacements with renamed marks

Renaming the marks of both diagrams of a replacement along relabellings that keep every crossing,
edge and circle gives a replacement of the same diagrams. A chain map of one gives a chain map of
the other that induces the same map in homology and is null only if the first is.

## Main definitions

* `DiagramMatching.Renamed`: two replacements that differ by such renamings;
* `DiagramMatching.renamedTo`: the replacement with renamed marks.

## Main results

* `LinkMarking.Follows.induces_id`: such a renaming induces the identity;
* `DiagramMatching.Renamed.exists_push`, `DiagramMatching.Renamed.exists_pull_apply`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram}

/-- The identity relabels the cube of a diagram by the identity. -/
lemma relabelCube_identity (x : CubeChain D) : relabelCube D.identityRelabelling x = x := by
  have hs : ∀ {k : ℕ} {e : Fin k ≃ Fin k}, e = Equiv.refl _ → ∀ S, orderUnit e S = 1 := by
    rintro k _ rfl S
    refine Units.ext ?_
    simp only [orderUnit, IsUnit.unit_spec, Units.val_one]
    exact Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
      if_neg fun h => lt_asymm h.1 h.2
  have hr : linkRowEquiv D.identityRelabelling = Equiv.refl _ := by
    refine Equiv.ext fun r => ?_
    induction r using Fin.addCases with
    | left r =>
      obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective r
      exact linkRowEquiv_castAdd _ c t
    | right f => exact linkRowEquiv_natAdd _ f
  funext t T
  have h := renameCube_apply_map_map (σ := Equiv.refl _)
    (φ := renameEquiv ℚ (relabelMark D.identityRelabelling))
    (e := linkRowEquiv D.identityRelabelling) x t T
  have hm : ⇑(relabelMark D.identityRelabelling) = id := by
    funext m
    rcases m with ⟨y, hy⟩ | f <;> rfl
  have hT : T.map (linkRowEquiv D.identityRelabelling).toEmbedding = T := by
    rw [hr]
    exact Finset.map_refl
  simp only [Equiv.refl_toEmbedding, Finset.map_refl, hT, hs rfl, hs hr, one_mul, Units.val_one,
    Int.cast_one, one_smul] at h
  refine h.trans ?_
  show rename (relabelMark D.identityRelabelling) (x t T) = x t T
  rw [hm, rename_id_apply]

namespace LinkMarking

variable {μ μ' : LinkMarking D} (R : Marking.Relabelling μ μ')

/-- A renaming and its inverse are chain maps. -/
lemma isChainMap_renameChains (h : ∀ k, 0 < μ.circleMarks k) (h' : ∀ k, 0 < μ'.circleMarks k)
    (n : ℕ) :
    (replacementOf h h' R).IsChainMap n 0 0 (renameChains R).toLinearMap ∧
      (replacementOf h h' R).symm.IsChainMap n 0 0 (renameChains R).symm.toLinearMap := by
  refine ⟨(isHomotopyEquivalence_renameChains h h' R n).1,
    renameInverse_isOutsideLinear h h' R, fun p i j v hv => ?_, ?_, 0,
    DiagramMatching.isOutsideLinear_zero _ _ _, DiagramMatching.isHomogeneous_zero _ _ _ _, ?_⟩
  · rw [add_zero, add_zero, add_zero]
    exact (renameChains_mem_part_iff R n).1
      ((congrArg (· ∈ μ'.part n p i j) ((renameChains R).apply_symm_apply v)).mpr hv)
  · refine Eq.trans ?_ ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans (one_smul _ _)).symm
    exact (symm_comp_of_comp R (totalDifferential_renameChains R n)).symm
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
    exact sub_eq_zero.2 (symm_comp_of_comp R (edgeDifferential_renameChains R n)).symm

end LinkMarking

namespace LinkMarking.Follows

variable {μ μ' : LinkMarking D} {R : Marking.Relabelling μ μ'}
  (hR : Follows R D.identityRelabelling) (h : ∀ k, 0 < μ.circleMarks k)
  (h' : ∀ k, 0 < μ'.circleMarks k) {n : ℕ}
include hR

/-- A renaming of marks that keeps crossings, edges and circles induces the identity. -/
theorem induces_id :
    (replacementOf h h' R).Induces n 0 (renameChains R).toLinearMap (GradedMap.id n D) := by
  refine ⟨rfl, fun i j w => ?_⟩
  obtain ⟨v, hv⟩ := μ.exists_isCycleOver h n w
  refine ⟨v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, ?_⟩
  have hc := (isHomotopyEquivalence_renameChains h h' R n).1.forget_mem_complexCycles
    (add_zero _) hv
  refine ⟨hc, ?_⟩
  have hsub := hR.forget_renameChains_sub_mem n h h' hv.1 hv.2.2.1
  rw [relabelCube_identity, hv.2.1] at hsub
  have key : ∀ j' : ℤ, j' = j → ∀ x (hx : x ∈ complexCycles n D i j'),
      x - (w : CubeChain D) ∈ factorizationBoundaries n D i j →
        GradedMap.id n D i j j' (Submodule.Quotient.mk w) =
          Submodule.Quotient.mk (⟨x, hx⟩ : complexCycles n D i j') := by
    rintro j' rfl x hx hd
    refine (LinearMap.congr_fun (dif_pos rfl) _).trans ((Submodule.Quotient.eq _).2 ?_)
    show (w : CubeChain D) - x ∈ complexBoundaries n D i j'
    rw [← neg_sub]
    exact neg_mem (Submodule.mem_sup_left hd)
  exact key _ (add_zero j) _ hc hsub

/-- The inverse renaming induces the identity. -/
theorem induces_id_symm :
    (replacementOf h h' R).symm.Induces n 0 (renameChains R).symm.toLinearMap
      (GradedMap.id n D) := by
  have hp : resolutionParity D + (0 : ZMod 2) = resolutionParity D := add_zero _
  have hi := (isChainMap_renameChains R h h' n).2
  refine ⟨rfl, fun i j w => ?_⟩
  obtain ⟨u, hu⟩ := μ'.exists_isCycleOver h' n w
  have hv := hi.isCycleOver hp hu
  refine ⟨u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, hi.forget_mem_complexCycles hp hu, ?_⟩
  have hv₁ : (renameChains R).symm u ∈ μ.part n (resolutionParity D) i j := by
    have := hi.2.1 _ _ _ hu.1
    rwa [add_zero, add_zero, add_zero] at this
  have hv₂ : μ.totalDifferential n ((renameChains R).symm u) = 0 := by
    refine (renameChains R).injective ?_
    rw [← totalDifferential_renameChains, (renameChains R).apply_symm_apply, hu.2.2.1, map_zero]
  have hsub := hR.forget_renameChains_sub_mem n h h' hv₁ hv₂
  rw [relabelCube_identity, (renameChains R).apply_symm_apply, hu.2.1] at hsub
  have key : ∀ j' : ℤ, j' = j → ∀ x (hx : x ∈ complexCycles n D i j'),
      (w : CubeChain D) - x ∈ factorizationBoundaries n D i j →
        GradedMap.id n D i j j' (Submodule.Quotient.mk w) =
          Submodule.Quotient.mk (⟨x, hx⟩ : complexCycles n D i j') := by
    rintro j' rfl x hx hd
    exact (LinearMap.congr_fun (dif_pos rfl) _).trans
      ((Submodule.Quotient.eq _).2 (Submodule.mem_sup_left hd))
  exact key _ (add_zero j) _ (hi.forget_mem_complexCycles hp hu) hsub

end LinkMarking.Follows

namespace DiagramMatching

open LinkMarking (Follows renameChains)

/-- The second replacement is the first with the marks of both diagrams renamed, every crossing,
edge and circle being kept. -/
structure Renamed (L L' : DiagramMatching D D') where
  /-- The renaming of the marks of the first diagram. -/
  left : Marking.Relabelling L.marking L'.marking
  /-- The renaming of the marks of the second diagram. -/
  right : Marking.Relabelling L.marking' L'.marking'
  left_follows : Follows left D.identityRelabelling
  right_follows : Follows right D'.identityRelabelling
  crossings_eq : L'.crossings = L.crossings
  mark_mem : ∀ m m', right.mark m' ∈ L'.marks (left.mark m) ↔ m' ∈ L.marks m
  arc_mem : ∀ j j', right.arc j' ∈ L'.arcs (left.arc j) ↔ j' ∈ L.arcs j

/-- A replacement read backwards keeps renamings. -/
def Renamed.symm {L L' : DiagramMatching D D'} (Q : L.Renamed L') :
    L.symm.Renamed L'.symm where
  left := Q.right
  right := Q.left
  left_follows := Q.right_follows
  right_follows := Q.left_follows
  crossings_eq := congrArg PEquiv.symm Q.crossings_eq
  mark_mem m m' :=
    (PEquiv.mem_iff_mem _).trans ((Q.mark_mem m' m).trans (PEquiv.mem_iff_mem _).symm)
  arc_mem j j' :=
    (PEquiv.mem_iff_mem _).trans ((Q.arc_mem j' j).trans (PEquiv.mem_iff_mem _).symm)

namespace Renamed

variable {L L' : DiagramMatching D D'} (R : L.Renamed L')

lemma crossing_left (c : Fin D.numCrossings) : LinkMarking.crossingEquiv R.left c = c :=
  Equiv.congr_fun R.left_follows.crossing c

lemma crossing_right (c : Fin D'.numCrossings) : LinkMarking.crossingEquiv R.right c = c :=
  Equiv.congr_fun R.right_follows.crossing c

lemma slotVariable_left (y : Fin D.numCrossings × Fin 4) :
    L'.marking.slotVariable y = rename R.left.mark (L.marking.slotVariable y) := by
  obtain ⟨m, m', hm, e, e'⟩ := (LinkMarking.replacementOf L.circleMarks_pos L'.circleMarks_pos
    R.left).slot_eq y.1 y.1 (congrArg some (R.crossing_left y.1)) y.2
  obtain rfl : R.left.mark m = m' := Option.some.inj hm
  rw [show L.marking.slotVariable y = X m from e, rename_X]
  exact e'

lemma slotVariable_right (y : Fin D'.numCrossings × Fin 4) :
    L'.marking'.slotVariable y = rename R.right.mark (L.marking'.slotVariable y) := by
  obtain ⟨m, m', hm, e, e'⟩ := (LinkMarking.replacementOf L.circleMarks_pos' L'.circleMarks_pos'
    R.right).slot_eq y.1 y.1 (congrArg some (R.crossing_right y.1)) y.2
  obtain rfl : R.right.mark m = m' := Option.some.inj hm
  rw [show L.marking'.slotVariable y = X m from e, rename_X]
  exact e'

lemma arcs_eq_none_iff (j : Fin L.marking.arcs.length) :
    L'.arcs (R.left.arc j) = none ↔ L.arcs j = none := by
  simp only [Option.eq_none_iff_forall_not_mem]
  exact ⟨fun h j' hj => h _ ((R.arc_mem j j').2 hj), fun h k hk => by
    obtain ⟨j', rfl⟩ := R.right.arc.surjective k
    exact h j' ((R.arc_mem j j').1 hk)⟩

lemma arcs_symm_eq_none_iff (j : Fin L.marking'.arcs.length) :
    L'.arcs.symm (R.right.arc j) = none ↔ L.arcs.symm j = none := by
  simp only [Option.eq_none_iff_forall_not_mem, PEquiv.mem_iff_mem]
  exact ⟨fun h i hi => h _ ((R.arc_mem i j).2 hi), fun h k hk => by
    obtain ⟨i, rfl⟩ := R.left.arc.surjective k
    exact h i ((R.arc_mem i j).1 hk)⟩

/-- The end of the renamed marking in place of one. -/
def endEquiv : L.marking.End ≃ L'.marking.End :=
  (Equiv.refl _).sumCongr (R.left.arc.prodCongr (Equiv.refl _))

lemma endVariable_endEquiv (e : L.marking.End) :
    L'.marking.endVariable (R.endEquiv e) = rename R.left.mark (L.marking.endVariable e) := by
  rcases e with y | ⟨j, q⟩
  · exact R.slotVariable_left y
  · show (if q then (L'.marking.arcs.get (R.left.arc j)).1
      else (L'.marking.arcs.get (R.left.arc j)).2) = _
    rw [R.left.get_arc]
    cases q <;> rfl

lemma isInnerEnd_endEquiv (e : L.marking.End) :
    L'.IsInnerEnd (R.endEquiv e) ↔ L.IsInnerEnd e := by
  rcases e with y | ⟨j, q⟩
  · show L'.crossings y.1 = none ↔ L.crossings y.1 = none
    rw [R.crossings_eq]
  · exact R.arcs_eq_none_iff j

lemma isBoundary_of_left {m : L.marking.InternalMark} (h : L'.IsBoundary (R.left.mark m)) :
    L.IsBoundary m := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨e, rfl⟩ := R.endEquiv.surjective e
  refine ⟨e, (R.isInnerEnd_endEquiv e).1 he, rename_injective _ R.left.mark.injective ?_⟩
  rw [← R.endVariable_endEquiv, hv, rename_X]

variable {n : ℕ} {p : ZMod 2} {q : ℤ}

/-- The renamings on the two sides, read from the renamed replacement. -/
abbrev leftReplacement : DiagramMatching D D :=
  LinkMarking.replacementOf L.circleMarks_pos L'.circleMarks_pos R.left

/-- The renaming on the second side. -/
abbrev rightReplacement : DiagramMatching D' D' :=
  LinkMarking.replacementOf L.circleMarks_pos' L'.circleMarks_pos' R.right

lemma crossings_le : L'.crossings ≤
    (R.leftReplacement.symm.crossings.trans L.crossings).trans R.rightReplacement.crossings := by
  intro c c' hc
  refine (PEquiv.mem_trans _ _ _ _).2 ⟨c', (PEquiv.mem_trans _ _ _ _).2
    ⟨c, (PEquiv.mem_iff_mem _).2 (congrArg some (R.crossing_left c)), R.crossings_eq ▸ hc⟩,
    congrArg some (R.crossing_right c')⟩

lemma crossings_le' : L.crossings ≤
    (R.leftReplacement.crossings.trans L'.crossings).trans R.rightReplacement.symm.crossings := by
  intro c c' hc
  refine (PEquiv.mem_trans _ _ _ _).2 ⟨c', (PEquiv.mem_trans _ _ _ _).2
    ⟨c, congrArg some (R.crossing_left c), R.crossings_eq.symm ▸ hc⟩,
    (PEquiv.mem_iff_mem _).2 (congrArg some (R.crossing_right c'))⟩

lemma marks_le : L'.marks ≤
    (R.leftReplacement.symm.marks.trans L.marks).trans R.rightReplacement.marks := by
  intro m m' hm
  obtain ⟨a, rfl⟩ := R.left.mark.surjective m
  obtain ⟨a', rfl⟩ := R.right.mark.surjective m'
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨a', (PEquiv.mem_trans _ _ _ _).2
    ⟨a, (PEquiv.mem_iff_mem _).2 rfl, (R.mark_mem a a').1 hm⟩, rfl⟩

lemma marks_le' : L.marks ≤
    (R.leftReplacement.marks.trans L'.marks).trans R.rightReplacement.symm.marks := by
  intro m m' hm
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨R.right.mark m', (PEquiv.mem_trans _ _ _ _).2
    ⟨R.left.mark m, rfl, (R.mark_mem m m').2 hm⟩, (PEquiv.mem_iff_mem _).2 rfl⟩

lemma arcs_le : L'.arcs ≤
    (R.leftReplacement.symm.arcs.trans L.arcs).trans R.rightReplacement.arcs := by
  intro m m' hm
  obtain ⟨a, rfl⟩ := R.left.arc.surjective m
  obtain ⟨a', rfl⟩ := R.right.arc.surjective m'
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨a', (PEquiv.mem_trans _ _ _ _).2
    ⟨a, (PEquiv.mem_iff_mem _).2 rfl, (R.arc_mem a a').1 hm⟩, rfl⟩

lemma arcs_le' : L.arcs ≤
    (R.leftReplacement.arcs.trans L'.arcs).trans R.rightReplacement.symm.arcs := by
  intro m m' hm
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨R.right.arc m', (PEquiv.mem_trans _ _ _ _).2
    ⟨R.left.arc m, rfl, (R.arc_mem m m').2 hm⟩, (PEquiv.mem_iff_mem _).2 rfl⟩

include R in
/-- `exists_push`, for any isomorphisms with the properties of the renamings. -/
private lemma push_aux {a : L.marking.Chain ≃ₗ[ℚ] L'.marking.Chain}
    {b : L.marking'.Chain ≃ₗ[ℚ] L'.marking'.Chain}
    (ha : R.leftReplacement.IsChainMap n 0 0 a.toLinearMap)
    (ha' : R.leftReplacement.symm.IsChainMap n 0 0 a.symm.toLinearMap)
    (hb : R.rightReplacement.IsChainMap n 0 0 b.toLinearMap)
    (hb' : R.rightReplacement.symm.IsChainMap n 0 0 b.symm.toLinearMap)
    (hi : R.leftReplacement.symm.Induces n 0 a.symm.toLinearMap (GradedMap.id n D))
    (hi' : R.rightReplacement.Induces n 0 b.toLinearMap (GradedMap.id n D'))
    (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) :
    (L.IsChainMap n p q f →
        L'.IsChainMap n p q (b.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap) ∧
          (resolutionParity D + p = resolutionParity D' → ∀ φ, L.Induces n q f φ →
            L'.Induces n q (b.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap) φ)) ∧
      (L'.IsNullHomotopic n p q (b.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap) ↔
        L.IsNullHomotopic n p q f) := by
  refine ⟨fun hf => ?_, fun hnull => ?_, fun hnull => ?_⟩
  · have h₁ := hf.comp (L := R.leftReplacement.symm) rfl ha'
    have h₂ := hb.comp (L := R.leftReplacement.symm.trans L rfl) rfl h₁
    rw [zero_add, add_zero, zero_add, add_zero] at h₂
    have hg : L'.IsChainMap n p q (b.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap) :=
      IsChainMap.restrict (L := (R.leftReplacement.symm.trans L rfl).trans R.rightReplacement rfl)
        h₂ (σ := L'.crossings) (hσ := R.crossings_le) (hslot := L'.slot_eq)
        (harc := L'.arc_eq) R.marks_le R.arcs_le
    refine ⟨hg, fun hp φ hφ => ?_⟩
    have i₁ := hφ.comp (L := R.leftReplacement.symm) rfl
      hi hf ha' (add_zero _) hp
    rw [zero_add, zero_add] at h₁
    rw [zero_add] at i₁
    have i₂ := hi'.comp (L := R.leftReplacement.symm.trans L rfl) rfl i₁ hb h₁ hp (add_zero _)
    rw [GradedMap.id_comp, GradedMap.comp_id, add_zero] at i₂
    exact i₂
  · have h₃ := hnull.comp (L := R.leftReplacement) rfl ha
    have h₄ := hb'.comp_isNullHomotopic (L := R.leftReplacement.trans L' rfl) rfl h₃
    rw [zero_add, add_zero, zero_add, add_zero] at h₄
    have h₅ : L.IsNullHomotopic n p q (b.symm.toLinearMap ∘ₗ
        (b.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap) ∘ₗ a.toLinearMap) :=
      IsNullHomotopic.restrict
      (L := (R.leftReplacement.trans L' rfl).trans R.rightReplacement.symm rfl)
      h₄ (σ := L.crossings) (hσ := R.crossings_le') (hslot := L.slot_eq)
      (harc := L.arc_eq) R.marks_le' R.arcs_le'
    rwa [show b.symm.toLinearMap ∘ₗ (b.toLinearMap ∘ₗ f ∘ₗ a.symm.toLinearMap) ∘ₗ
        a.toLinearMap = f from
      LinearMap.ext fun v => by simp] at h₅
  · have h₃ := hnull.comp (L := R.leftReplacement.symm) rfl ha'
    have h₄ := hb.comp_isNullHomotopic (L := R.leftReplacement.symm.trans L rfl) rfl h₃
    rw [zero_add, add_zero, zero_add, add_zero] at h₄
    exact IsNullHomotopic.restrict
      (L := (R.leftReplacement.symm.trans L rfl).trans R.rightReplacement rfl)
      h₄ (σ := L'.crossings) (hσ := R.crossings_le) (hslot := L'.slot_eq)
      (harc := L'.arc_eq) R.marks_le R.arcs_le

/-- The chain map of the renamed replacement given by one of the first. -/
abbrev push (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) :
    L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain :=
  (renameChains R.right).toLinearMap ∘ₗ f ∘ₗ (renameChains R.left).symm.toLinearMap

include R in
/-- A map carried along the renamings is a chain map and induces the same if the map is one, and
is null exactly when it is. -/
theorem push_spec (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) :
    (L.IsChainMap n p q f → L'.IsChainMap n p q (R.push f) ∧
        (resolutionParity D + p = resolutionParity D' → ∀ φ, L.Induces n q f φ →
          L'.Induces n q (R.push f) φ)) ∧
      (L'.IsNullHomotopic n p q (R.push f) ↔ L.IsNullHomotopic n p q f) :=
  have hl := LinkMarking.isChainMap_renameChains R.left L.circleMarks_pos L'.circleMarks_pos n
  have hr := LinkMarking.isChainMap_renameChains R.right L.circleMarks_pos' L'.circleMarks_pos' n
  R.push_aux hl.1 hl.2 hr.1 hr.2
    (R.left_follows.induces_id_symm L.circleMarks_pos L'.circleMarks_pos)
    (R.right_follows.induces_id L.circleMarks_pos' L'.circleMarks_pos') f

include R in
/-- A chain map of a replacement gives one of the renamed replacement that is the same up to the
renamings, induces the same map and is null exactly when it is. -/
theorem exists_push_apply {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain, L'.IsChainMap n p q g ∧
      (∀ v, g (renameChains R.left v) = renameChains R.right (f v)) ∧
      (∀ φ, L.Induces n q f φ → L'.Induces n q g φ) ∧
      (L'.IsNullHomotopic n p q g ↔ L.IsNullHomotopic n p q f) :=
  have h := R.push_spec (n := n) (p := p) (q := q) f
  ⟨_, (h.1 hf).1, fun v => congrArg (fun w => renameChains R.right (f w))
    ((renameChains R.left).symm_apply_apply v), (h.1 hf).2 hp, h.2⟩

include R in
/-- A chain map of a replacement gives one of the renamed replacement that induces the same map
and is null exactly when it is. -/
theorem exists_push {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain, L'.IsChainMap n p q g ∧
      (∀ φ, L.Induces n q f φ → L'.Induces n q g φ) ∧
      (L'.IsNullHomotopic n p q g ↔ L.IsNullHomotopic n p q f) :=
  have ⟨g, hg, _, h⟩ := R.exists_push_apply hf hp
  ⟨g, hg, h⟩

include R in
/-- `exists_pull_apply`, for any isomorphisms with the properties of the renamings. -/
private lemma exists_pull_aux {a : L.marking.Chain ≃ₗ[ℚ] L'.marking.Chain}
    {b : L.marking'.Chain ≃ₗ[ℚ] L'.marking'.Chain}
    (ha : R.leftReplacement.IsChainMap n 0 0 a.toLinearMap)
    (ha' : R.leftReplacement.symm.IsChainMap n 0 0 a.symm.toLinearMap)
    (hb : R.rightReplacement.IsChainMap n 0 0 b.toLinearMap)
    (hb' : R.rightReplacement.symm.IsChainMap n 0 0 b.symm.toLinearMap)
    (hi : R.leftReplacement.Induces n 0 a.toLinearMap (GradedMap.id n D))
    (hi' : R.rightReplacement.symm.Induces n 0 b.symm.toLinearMap (GradedMap.id n D'))
    {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain} (hg : L'.IsChainMap n p q g)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain, L.IsChainMap n p q f ∧
      (∀ v, g (a v) = b (f v)) ∧
      (∀ φ, L'.Induces n q g φ → L.Induces n q f φ) ∧
      (L.IsNullHomotopic n p q f → L'.IsNullHomotopic n p q g) := by
  have h₁ := hg.comp (L := R.leftReplacement) rfl ha
  have h₂ := hb'.comp (L := R.leftReplacement.trans L' rfl) rfl h₁
  rw [zero_add, add_zero, zero_add, add_zero] at h₂
  have hf : L.IsChainMap n p q (b.symm.toLinearMap ∘ₗ g ∘ₗ a.toLinearMap) :=
    IsChainMap.restrict (L := (R.leftReplacement.trans L' rfl).trans R.rightReplacement.symm rfl)
      h₂ (σ := L.crossings) (hσ := R.crossings_le') (hslot := L.slot_eq)
      (harc := L.arc_eq) R.marks_le' R.arcs_le'
  refine ⟨_, hf, fun v => by simp, fun φ hφ => ?_, fun hnull => ?_⟩
  · have i₁ := hφ.comp (L := R.leftReplacement) rfl
      hi hg ha (add_zero _) hp
    rw [zero_add, zero_add] at h₁
    rw [zero_add] at i₁
    have i₂ := hi'.comp (L := R.leftReplacement.trans L' rfl) rfl i₁ hb' h₁ hp (add_zero _)
    rw [GradedMap.id_comp, GradedMap.comp_id, add_zero] at i₂
    exact i₂
  · have h₃ := hnull.comp (L := R.leftReplacement.symm) rfl ha'
    have h₄ := hb.comp_isNullHomotopic (L := R.leftReplacement.symm.trans L rfl) rfl h₃
    rw [zero_add, add_zero, zero_add, add_zero] at h₄
    have h₅ : L'.IsNullHomotopic n p q (b.toLinearMap ∘ₗ
        (b.symm.toLinearMap ∘ₗ g ∘ₗ a.toLinearMap) ∘ₗ a.symm.toLinearMap) :=
      IsNullHomotopic.restrict
      (L := (R.leftReplacement.symm.trans L rfl).trans R.rightReplacement rfl)
      h₄ (σ := L'.crossings) (hσ := R.crossings_le) (hslot := L'.slot_eq)
      (harc := L'.arc_eq) R.marks_le R.arcs_le
    rwa [show b.toLinearMap ∘ₗ (b.symm.toLinearMap ∘ₗ g ∘ₗ a.toLinearMap) ∘ₗ
        a.symm.toLinearMap = g from
      LinearMap.ext fun v => by simp] at h₅



include R in
/-- A chain map of the renamed replacement gives one of the first that is the same up to the
renamings, induces the same map and is null only if it is. -/
theorem exists_pull_apply {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain}
    (hg : L'.IsChainMap n p q g)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain, L.IsChainMap n p q f ∧
      (∀ v, g (renameChains R.left v) = renameChains R.right (f v)) ∧
      (∀ φ, L'.Induces n q g φ → L.Induces n q f φ) ∧
      (L.IsNullHomotopic n p q f → L'.IsNullHomotopic n p q g) :=
  have hl := LinkMarking.isChainMap_renameChains R.left L.circleMarks_pos L'.circleMarks_pos n
  have hr := LinkMarking.isChainMap_renameChains R.right L.circleMarks_pos' L'.circleMarks_pos' n
  R.exists_pull_aux hl.1 hl.2 hr.1 hr.2
    (R.left_follows.induces_id L.circleMarks_pos L'.circleMarks_pos)
    (R.right_follows.induces_id_symm L.circleMarks_pos' L'.circleMarks_pos') hg hp

end Renamed

section Rename

open LinkMarking (crossingEquiv)

variable (L : DiagramMatching D D') {μ : LinkMarking D} {μ' : LinkMarking D'}
  (h : ∀ k, 0 < μ.circleMarks k) (h' : ∀ k, 0 < μ'.circleMarks k)
  (R : Marking.Relabelling L.marking μ) (R' : Marking.Relabelling L.marking' μ')

/-- The replacement with the marks of both diagrams renamed. -/
abbrev renamedTo : DiagramMatching D D' :=
  ((LinkMarking.replacementOf L.circleMarks_pos h R).symm.trans L rfl).trans
    (LinkMarking.replacementOf L.circleMarks_pos' h' R') rfl

lemma mem_sandwich {α β α' β' : Type*} (u : α ≃ α') (f : α ≃. β) (v : β ≃ β')
    {x : α} {y : β} :
    v y ∈ (u.toPEquiv.symm.trans f).trans v.toPEquiv (u x) ↔ y ∈ f x := by
  refine (PEquiv.mem_trans _ _ _ _).trans ⟨?_, fun hy => ⟨y, (PEquiv.mem_trans _ _ _ _).2
    ⟨x, (PEquiv.mem_iff_mem _).2 rfl, hy⟩, rfl⟩⟩
  rintro ⟨b, hb, he⟩
  obtain ⟨a, ha, hab⟩ := (PEquiv.mem_trans _ _ _ _).1 hb
  obtain rfl := u.injective (Option.some.inj ((PEquiv.mem_iff_mem _).1 ha))
  obtain rfl := v.injective (Option.some.inj he)
  exact hab

/-- It is renamed along the two renamings, when they keep crossings, edges and circles. -/
def renamedToRenamed (hR : Follows R D.identityRelabelling)
    (hR' : Follows R' D'.identityRelabelling) : L.Renamed (L.renamedTo h h' R R') where
  left := R
  right := R'
  left_follows := hR
  right_follows := hR'
  crossings_eq := PEquiv.ext fun c => Option.ext fun c' => by
    have e := mem_sandwich (crossingEquiv R) L.crossings (crossingEquiv R') (x := c) (y := c')
    rw [hR.crossing, hR'.crossing] at e
    show c' ∈ ((crossingEquiv R).toPEquiv.symm.trans L.crossings).trans
      (crossingEquiv R').toPEquiv c ↔ c' ∈ L.crossings c
    rw [hR.crossing, hR'.crossing]
    exact e
  mark_mem _ _ := mem_sandwich R.mark L.marks R'.mark
  arc_mem _ _ := mem_sandwich R.arc L.arcs R'.arc

end Rename

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
