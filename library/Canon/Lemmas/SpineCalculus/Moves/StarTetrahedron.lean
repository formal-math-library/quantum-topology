/-
Starring a tetrahedron by a 1–4 move.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Add
import Canon.Lemmas.SpineCalculus.Moves.Starring

/-!
# Starring a tetrahedron

A 1–4 move at a tetrahedron, with suitable orders of the new vertices, puts the cones from the
barycentre over the sides in its place: it stars the triangulation at the barycentre.

## Main definitions

* `SpineCalculus.LinkedTriangulation.coneFlip`: the 1–4 move with those orders.

## Main results

* `SpineCalculus.LinkedTriangulation.tetMap_coneFlip`: its new tetrahedra are the cones.
* `SpineCalculus.LinkedTriangulation.isStarring_coneFlip`: it stars at the barycentre.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus

/-- The order of the vertices of the cone from the centre over the side opposite `i`: the centre
takes the place of `i`. -/
def coneOrder (i : Fin 4) : Perm (Fin 4) :=
  Equiv.ofBijective (fun a => placeBeside i.succ (if a = i then 0 else a.succ))
    (by revert i; decide +kernel)

/-- The names of the vertices of a cone. -/
theorem name_coneOrder : ∀ i a : Fin 4,
    name i.succ (coneOrder i) a = if a = i then 0 else a.succ := by
  intro i a
  show i.succ.succAbove (placeBeside i.succ (if a = i then 0 else a.succ)) = _
  refine succAbove_placeBeside _ _ ?_
  revert i a
  decide

/-- The orders of the four cones. -/
abbrev coneOrders (q : ↥centreNameᶜ) : Perm (Fin 4) :=
  coneOrder (placeBeside 0 q)

/-- The name missed by the cone over the side opposite `i`. -/
def coneName (i : Fin 4) : ↥centreNameᶜ :=
  ⟨i.succ, mem_compl.2 fun h => Fin.succ_ne_zero i (mem_singleton.1 h)⟩

/-- Every new name is that of a cone. -/
theorem exists_coneName_eq (q : ↥centreNameᶜ) : ∃ i, coneName i = q := by
  have hq : (q : Fin 5) ≠ 0 := fun h => mem_compl.1 q.2 (mem_singleton.2 h)
  exact ⟨(q : Fin 5).pred hq, Subtype.ext (Fin.succ_pred _ hq)⟩

/-- The order at a cone. -/
theorem coneOrders_coneName : ∀ i, coneOrders (coneName i) = coneOrder i := by
  intro i
  refine congrArg coneOrder ?_
  show placeBeside 0 i.succ = i
  revert i
  decide +kernel

namespace LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M] (Z : LinkedTriangulation M) (z : Z.tri.Tet)

/-- The 1–4 move at a tetrahedron with the cones in their natural orders. -/
abbrev coneFlip : LinkedTriangulation M :=
  (Z.centreSite z 1).flip coneOrders

/-- A new tetrahedron of the 1–4 move is the cone from the barycentre. -/
theorem tetMap_coneFlip (i : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    tetMap (Z.coneFlip z).quasiRegular (.inr (coneName i)) x =
      tetMap Z.quasiRegular z (centreSubst i stdSimplex.barycenter x) := by
  set u := Patch.backWeights (P := centreName) coneOrders (by decide) (coneName i) x
  set w := weight ((coneName i : ↥centreNameᶜ) : Fin 5) (coneOrders (coneName i)) x with hw
  have hw0 : w 0 = (x : Fin 4 → ℝ) i := by
    rw [hw, coneOrders_coneName]
    show weight i.succ (coneOrder i) x 0 = _
    rw [← weight_name i.succ (coneOrder i) x i, name_coneOrder, if_pos rfl]
  have hws : ∀ a : Fin 4, w a.succ = if a = i then 0 else (x : Fin 4 → ℝ) a := by
    intro a
    rw [hw, coneOrders_coneName]
    show weight i.succ (coneOrder i) x a.succ = _
    split_ifs with h
    · rw [h, weight_self]
    · rw [← weight_name i.succ (coneOrder i) x a, name_coneOrder, if_neg h]
  have hP : centreNameᶜᶜ.Nonempty := by decide
  have hl : least hP w = (x : Fin 4 → ℝ) i := by
    obtain ⟨v, hv, he⟩ := (centreNameᶜᶜ).exists_mem_eq_inf' hP w
    obtain rfl : v = 0 := by simpa using hv
    exact he.trans hw0
  have hu0 : u.1 0 = 0 := by
    show shift hP w 0 = 0
    rw [shift, if_neg (by decide), hl, hw0, sub_self]
  refine (landing_eq ((Z.centreSite z 1).agree_point Z.quasiRegular.1) u centrePole hu0).trans
    (congrArg (tetMap Z.quasiRegular z) (Subtype.ext (funext fun a => ?_)))
  show shift hP w (name 0 1 a) = (centreSubst i stdSimplex.barycenter x : Fin 4 → ℝ) a
  rw [show name 0 1 a = a.succ from rfl, shift,
    if_pos (mem_compl.2 fun h => Fin.succ_ne_zero a (mem_singleton.1 h)), hl, hws,
    centreSubst_apply, barycenter_four]
  simp [card_compl]
  ring

/-- A tetrahedron outside the move keeps its points. -/
theorem tetMap_coneFlip_inl (t : {t // t ∉ Set.range (Z.centreSite z 1).tet})
    (x : stdSimplex ℝ (Fin 4)) :
    tetMap (Z.coneFlip z).quasiRegular (.inl t) x = tetMap Z.quasiRegular t.1 x :=
  rfl

/-- The 1–4 move stars at the barycentre. -/
theorem isStarring_coneFlip :
    Z.IsStarring (tetMap Z.quasiRegular z stdSimplex.barycenter) (Z.coneFlip z) := by
  refine ⟨(Z.centreSite z 1).carrier_flip _, ?_⟩
  rintro (t | q)
  · refine ⟨_, ⟨t.1, Or.inl ⟨rfl, fun y hy => t.2 ⟨centrePole, ?_⟩⟩⟩, 1, fun x => by
      rw [renamePoint_one]; exact Z.tetMap_coneFlip_inl z t x⟩
    exact (eq_of_tetMap_eq_of_forall_ne_zero Z.quasiRegular
      (renamePoint_barycenter_ne_zero 1) hy.symm).1
  · obtain ⟨i, rfl⟩ := exists_coneName_eq q
    refine ⟨_, ⟨z, Or.inr ⟨stdSimplex.barycenter, i, rfl, renamePoint_barycenter_ne_zero 1 i,
      rfl⟩⟩, 1,
      fun x => ?_⟩
    rw [renamePoint_one]
    exact Z.tetMap_coneFlip z i x

end LinkedTriangulation

end SpineCalculus

end
