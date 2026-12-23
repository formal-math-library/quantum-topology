/-
The CW complex over a space that has a cell for every sphere over a disc.
-/
import Canon.CobordismProgram.BaseChange.Proofs.CWApproximation
import Canon.Published3.Topology.CWApproximation

/-!
# The CW complex with all fillings

The proof of CW approximation starts with the points of a space `B` and attaches a cell for every
sphere that lies over the boundary of a disc in `B`, one dimension after the other. The union of the
stages is an official CW approximation of `B`.

## Main results

* `Published3.Links.FillingTower.exists_homotopic_skeleton`: a map of the boundary of a cube into a
  CW complex can be deformed into the skeleton of its dimension.
* `Published3.Links.FillingTower.isWeakHomotopyEquiv_of_fillings`: a CW complex in which all spheres
  over discs can be filled.
* `Published3.Links.FillingTower.exists_isCWApproximation_tower`: the approximation.
-/

open Set Metric Topology Topology.RelCWComplex CobordismGeneral.StructureGroup
  CobordismProgram.BaseChange WeakEquivalence
open scoped unitInterval Topology.Homotopy

namespace Published3.Links.FillingTower

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {m : ℕ}

/-- Every map of the boundary of a cube into a CW complex is homotopic to a map into the skeleton of
the dimension of this boundary. -/
theorem exists_homotopic_skeleton (a : C(Cube.boundary (Fin (m + 1)), X)) :
    ∃ a' : C(Cube.boundary (Fin (m + 1)), X), a'.Homotopic a ∧
      ∀ z, a' z ∈ (skeleton (univ : Set X) (m : ℕ∞) : Set X) := by
  classical
  -- the faces other than the top one go to a vertex `p`
  obtain ⟨x, a₁, ha₁, hx⟩ := exists_homotopic_const_cubeJ a
  obtain ⟨p, hp, ⟨P⟩⟩ := exists_homotopicRel_skeleton (ContinuousMap.const (Fin 0 → I) x)
  obtain ⟨a₂, ha₂, hP⟩ := exists_homotopic_extend a₁ ⟨fun q => P (q.1, default), by fun_prop⟩
    fun z hz => (P.apply_zero _).trans (hx z hz).symm
  have hJ (z : Cube.boundary (Fin (m + 1))) (hz : z.1 ∈ cubeJ m) : a₂ z = p default :=
    (hP z hz).trans (P.apply_one _)
  have hpm : p default ∈ (skeleton (univ : Set X) (m : ℕ∞) : Set X) :=
    skeleton_mono (by simp) (hp ⟨_, rfl⟩)
  -- the top face is deformed into the skeleton
  let top : C(Fin m → I, Cube.boundary (Fin (m + 1))) :=
    ⟨fun s => ⟨_, cons_mem_boundary_of_eq (Or.inr rfl) s⟩,
      (continuous_cons.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  obtain ⟨v, hv, ⟨F⟩⟩ := exists_homotopicRel_skeleton (a₂.comp top)
  have hF (t : I) {s : Fin m → I} (hs : s ∈ Cube.boundary (Fin m)) : F (t, s) = p default := by
    have h := hJ (top s) (Or.inr (hs.imp fun j hj => by simpa [top] using hj))
    exact (F.eq_fst t (show a₂ (top s) ∈ _ from h ▸ hpm)).trans h
  let H (q : I × Cube.boundary (Fin (m + 1))) : X :=
    if q.2.1 0 = 1 then F (q.1, Fin.tail q.2.1) else p default
  have hH (q) (hq : lensScale q.2.1 = 0) : H q = p default := by
    by_cases h : q.2.1 0 = 1
    · exact (if_pos h).trans (hF _ (((mem_cubeJ_iff _).2 hq).resolve_left (by simp [h])))
    · exact if_neg h
  have hv₁ : Continuous fun q : I × Cube.boundary (Fin (m + 1)) => q.2.1 := by fun_prop
  have h₁ : ContinuousOn H {q | q.2.1 0 = 1} := (F.continuous.comp
    (continuous_fst.prodMk (continuous_tail.comp hv₁))).continuousOn.congr fun q hq => if_pos hq
  have h₂ : ContinuousOn H {q | lensScale q.2.1 = 0} := continuousOn_const.congr hH
  have hc : Continuous H := continuousOn_univ.1 <| (h₁.union_of_isClosed h₂
    (isClosed_eq ((continuous_apply 0).comp hv₁) continuous_const)
    (isClosed_eq (continuous_lensScale.comp hv₁) continuous_const)).mono fun q _ =>
      ((mem_boundary_iff _).1 q.2.2).symm.imp id (mem_cubeJ_iff _).1
  have h₀ (z) : H (0, z) = a₂ z := by
    by_cases h : z.1 0 = 1
    · refine (if_pos h).trans ((F.apply_zero _).trans (congrArg a₂ (Subtype.ext ?_)))
      exact (congrArg (Fin.cons · _) h.symm).trans (Fin.cons_self_tail z.1)
    · exact (if_neg h).trans (hJ z (((mem_boundary_iff _).1 z.2).resolve_right h)).symm
  refine ⟨⟨fun z => H (1, z), by fun_prop⟩, .trans (.symm ⟨⟨H, hc⟩, h₀, fun _ => rfl⟩)
    (ha₂.trans ha₁), fun z => ?_⟩
  by_cases h : z.1 0 = 1
  · exact mem_of_eq_of_mem ((if_pos h).trans (F.apply_one _)) (hv ⟨_, rfl⟩)
  · exact mem_of_eq_of_mem (if_neg h) hpm

/-- A map from a CW complex onto a space is a weak homotopy equivalence if each sphere in a skeleton
over the boundary of a disc of the next dimension bounds a disc over that one. -/
theorem isWeakHomotopyEquiv_of_fillings {B : Type} [TopologicalSpace B] {f : C(X, B)}
    (hf : Function.Surjective f) (hfill : ∀ (k : ℕ) (a : C(sphere (0 : Fin (k + 1) → ℝ) 1, X))
      (b : C(closedBall (0 : Fin (k + 1) → ℝ) 1, B)),
      (∀ s, a s ∈ (skeleton (univ : Set X) (k : ℕ∞) : Set X)) →
      (∀ s, f (a s) = b ⟨s, sphere_subset_closedBall s.2⟩) →
      ∃ A : C(closedBall (0 : Fin (k + 1) → ℝ) 1, X),
        (∀ s : sphere (0 : Fin (k + 1) → ℝ) 1, A ⟨s, sphere_subset_closedBall s.2⟩ = a s) ∧
          ∀ y, f (A y) = b y) : f.IsWeakHomotopyEquiv := by
  refine isWeakHomotopyEquiv_of_fills fun k => ?_
  cases k with
  | zero =>
    intro a b h h₀ h₁
    have : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun z => z.2.elim fun i _ => i.elim0⟩
    obtain ⟨x, hx⟩ := hf (b default)
    exact ⟨.const _ x, ⟨fun q => b q.1, by fun_prop⟩, isEmptyElim,
      fun y => (congrArg b (Subsingleton.elim y default)).trans hx.symm, fun _ => rfl, isEmptyElim⟩
  | succ m =>
    intro a
    obtain ⟨a', ha, hs⟩ := exists_homotopic_skeleton a
    refine Fills.of_homotopic (fun b h h₀ h₁ => ?_) ha
    obtain ⟨G, hG, hG₁⟩ := exists_extension_sides_top h b h₁
    let cube (y : Fin (m + 1) → ℝ) : Fin (m + 1) → I := Fin.cons (discToCube y).1 (discToCube y).2
    have hcube : Continuous cube := continuous_cons.comp continuous_discToCube
    have hmem (y : sphere (0 : Fin (m + 1) → ℝ) 1) : cube y ∈ Cube.boundary (Fin (m + 1)) :=
      (discToCube_mem_boundary y).elim (fun e => cons_mem_boundary_of_eq e _)
        fun e => cons_mem_boundary_of_mem e _
    obtain ⟨A, hA, hfA⟩ := hfill m
      ⟨fun y => a' ⟨_, hmem y⟩,
        a'.continuous.comp ((hcube.comp continuous_subtype_val).subtype_mk _)⟩
      ⟨fun y => G (cube y, 0), by fun_prop⟩ (fun _ => hs _) fun y => ((hG _ 0).trans (h₀ _)).symm
    let disc (y : Fin (m + 1) → I) : closedBall (0 : Fin (m + 1) → ℝ) 1 :=
      ⟨cubeToDisc (y 0, Fin.tail y), cubeToDisc_mem_closedBall _⟩
    have hdisc (y : Fin (m + 1) → I) : cube (disc y) = y := by
      simp [cube, disc, discToCube_cubeToDisc, Fin.cons_self_tail]
    have hdc : Continuous disc := (continuous_cubeToDisc.comp
      ((continuous_apply 0).prodMk continuous_tail)).subtype_mk _
    refine ⟨⟨fun y => A (disc y), by fun_prop⟩, G, fun z => ?_, fun y => ?_, hG₁, hG⟩
    · exact (hA ⟨_, cubeToDisc_mem_sphere (mem_boundary_succ z.2)⟩).trans
        (congrArg a' (Subtype.ext (hdisc z)))
    · exact ((hfA _).trans (congrArg (fun y => G (y, 0)) (hdisc y))).symm

/-- **CW approximation.** The map to `B` from the union of the stages, which is given by the maps of
the stages, is an official CW approximation. -/
theorem exists_isCWApproximation_tower (B : Type) [TopologicalSpace B] :
    ∃ f : C((SpaceOver.tower B).Space, B),
      (∀ k x, f ((SpaceOver.tower B).incl k x) = (SpaceOver.stage B k).hom x) ∧
        IsCWApproximation f := by
  let T := SpaceOver.tower B
  let step (k : ℕ) := (SpaceOver.nonempty_step (SpaceOver.stage B k) (k + 1)).some
  let := T.cwComplex
  obtain ⟨f, hf⟩ := T.toTower.exists_desc (fun k => (SpaceOver.stage B k).hom.hom)
    fun k x => (step k).map_incl x
  refine ⟨f, hf, ⟨{ toCWComplex := T.cwComplex }⟩, isWeakHomotopyEquiv_of_fillings
    (fun b => ⟨T.incl 0 b, hf 0 b⟩) fun k a b ha hab => ?_⟩
  rw [T.skeleton_eq_range] at ha
  choose a₀ ha₀ using ha
  have hc : Continuous a₀ := (Tower.isClosedEmbedding_incl T.isClosedEmbedding_step
    k).isInducing.continuous_iff.2 (a.continuous.congr fun s => (ha₀ s).symm)
  let p : SpaceOver.Filling (SpaceOver.stage B k) (k + 1) :=
    ⟨(⟨a₀, hc⟩, b), fun s => (hf k _).symm.trans ((congrArg f (ha₀ s)).trans (hab s))⟩
  exact ⟨(T.incl (k + 1)).comp ((step k).cell p), fun s => (congrArg (T.incl (k + 1))
    ((step k).boundary p s)).trans ((T.incl_step k _).trans (ha₀ s)),
    fun y => (hf (k + 1) _).trans ((step k).map_cell p y)⟩

end Published3.Links.FillingTower
