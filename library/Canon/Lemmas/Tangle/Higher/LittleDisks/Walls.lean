import Canon.Lemmas.AdditionalLemmas.PBordSegal.Constant
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SmoothHomotopy
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.Tangle.Higher.LittleDisks.WalledTuple

/-!
# Little disks and tangles without their walls

A placement of little disks between walls is an operator of the little disks operad whose outputs
are the cells, together with walls between which its disks lie.  The walls are a contractible
choice: walls and disks are moved to standard ones along straight lines.  The same holds for tuples
of tangles in the disk between walls.

## Main definitions

* `HigherTangle.DiskFamily.mix`: convex combinations of families of little disks.
* `HigherTangle.DiskPlacement.standard`: fixed walls with a disk in every cell.
* `HigherTangle.forgetWalls K`: the map of the placements in the cells of `K` to the operators with
  these cells as outputs.
* `HigherTangle.forgetTupleWalls m k P Q`: the map of the walled tuples for `P` to the tuples of
  tangles.

## Main results

* `HigherTangle.isWeakEquivalence_forgetWalls`, `HigherTangle.isWeakEquivalence_forgetTupleWalls`.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat
open AdditionalLemmas.PBordSegal (mix mix_zero mix_one mk_eq_mk_of_smooth)

namespace HigherTangle

variable {m l l' p q : ℕ}

/-- The convex combination of two families of little disks, with the weight
`smoothTransition (τ s)` on the second one. -/
noncomputable def DiskFamily.mix {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ)
    (d d' : DiskFamily m l) : DiskFamily m l :=
  ⟨fun s =>
    { radius := (1 - Real.smoothTransition (τ s)) * (d.disk s).radius +
        Real.smoothTransition (τ s) * (d'.disk s).radius
      centre := (1 - Real.smoothTransition (τ s)) • (d.disk s).centre +
        Real.smoothTransition (τ s) • (d'.disk s).centre
      radius_pos := convex_Ioi (0 : ℝ) (d.disk s).radius_pos (d'.disk s).radius_pos
        (sub_nonneg.2 (Real.smoothTransition.le_one (τ s)))
        (Real.smoothTransition.nonneg (τ s)) (sub_add_cancel _ _)
      radius_add_norm_le := by
        have h0 := Real.smoothTransition.nonneg (τ s)
        have h1 := sub_nonneg.2 (Real.smoothTransition.le_one (τ s))
        have h := norm_add_le ((1 - Real.smoothTransition (τ s)) • (d.disk s).centre)
          (Real.smoothTransition (τ s) • (d'.disk s).centre)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1] at h
        nlinarith [mul_le_mul_of_nonneg_left (d.disk s).radius_add_norm_le h1,
          mul_le_mul_of_nonneg_left (d'.disk s).radius_add_norm_le h0]
      radius_eq_one := fun h => by
        rw [(d.disk s).radius_eq_one h, (d'.disk s).radius_eq_one h]
        ring },
    by
      have h := hτ.comp_contDiff Real.smoothTransition.contDiff
      exact (((ExtSimplex.isSmooth_const 1).sub h).mul d.2.1).add (h.mul d'.2.1),
    by
      have h := hτ.comp_contDiff Real.smoothTransition.contDiff
      exact (((ExtSimplex.isSmooth_const 1).sub h).smul d.2.2).add (h.smul d'.2.2)⟩

/-- The convex combination begins with the first family. -/
theorem DiskFamily.mix_zero (d d' : DiskFamily m l) :
    DiskFamily.mix (ExtSimplex.isSmooth_const 0) d d' = d := by
  refine DiskFamily.ext (funext fun s => ?_)
  ext <;> simp [DiskFamily.mix]

/-- The convex combination ends with the second family. -/
theorem DiskFamily.mix_one (d d' : DiskFamily m l) :
    DiskFamily.mix (ExtSimplex.isSmooth_const 1) d d' = d' := by
  refine DiskFamily.ext (funext fun s => ?_)
  ext <;> simp [DiskFamily.mix]

variable (K : Fin m → SimplexCategory)

/-- The radius of the standard disks in the cells of a multi-index. -/
noncomputable def standardRadius : ℝ :=
  (1 + ∑ j, 4 * ((K j).len : ℝ))⁻¹

/-- The radius is positive. -/
theorem standardRadius_pos : 0 < standardRadius K := by
  have h : (0 : ℝ) ≤ ∑ j, 4 * ((K j).len : ℝ) := Finset.sum_nonneg fun j _ => by positivity
  exact inv_pos.2 (by linarith)

/-- Fixed walls, with gaps between them. -/
noncomputable def standardWalls (l : ℕ) (j : Fin m) : IntSimplex (K j).len l where
  a c _ := standardRadius K * (4 * (c : ℕ))
  b c _ := standardRadius K * (4 * (c : ℕ) + 2)
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt c _ := mul_lt_mul_of_pos_left (by linarith) (standardRadius_pos K)
  a_mono c c' h _ := by
    have h' : ((c : ℕ) : ℝ) ≤ (c' : ℕ) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left (by linarith) (standardRadius_pos K).le
  b_mono c c' h _ := by
    have h' : ((c : ℕ) : ℝ) ≤ (c' : ℕ) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_left (by linarith) (standardRadius_pos K).le

/-- The norm of a point is at most the sum of the absolute values of its coordinates. -/
theorem norm_le_sum_abs (x : EuclideanSpace ℝ (Fin m)) : ‖x‖ ≤ ∑ j, |x j| := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_left (Finset.sum_nonneg fun k _ => abs_nonneg _)).2 ?_
  simpa using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |x k|)
    fun k _ => abs_nonneg _

/-- A fixed disk in each cell. -/
noncomputable def standardDisk (l : ℕ) (c : DeltaN.Cell K) : DiskFamily m l :=
  ⟨fun _ =>
    { radius := standardRadius K
      centre := WithLp.toLp 2 fun j => standardRadius K * (4 * (c j : ℕ) + 3)
      radius_pos := standardRadius_pos K
      radius_add_norm_le := by
        have hpos := standardRadius_pos K
        refine (add_le_add_right (norm_le_sum_abs _) _).trans ?_
        have h : ∀ j, |standardRadius K * (4 * ((c j : ℕ) : ℝ) + 3)| ≤
            standardRadius K * (4 * ((K j).len : ℝ)) := fun j => by
          have hc : ((c j : ℕ) : ℝ) + 1 ≤ (K j).len := by exact_mod_cast (c j).isLt
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
        refine (add_le_add_right (Finset.sum_le_sum fun j _ => h j) _).trans ?_
        rw [← Finset.mul_sum, ← mul_one_add, standardRadius]
        refine (inv_mul_cancel₀ ?_).le
        exact (inv_pos.1 hpos).ne'
      radius_eq_one := fun h => by
        rcases isEmpty_or_nonempty (Fin m) with _ | ⟨⟨j⟩⟩
        · simp [standardRadius]
        · exact absurd (congrArg (fun x : EuclideanSpace ℝ (Fin m) => x j)
            (h.elim (WithLp.toLp 2 fun _ => 1) 0)) one_ne_zero },
    ExtSimplex.isSmooth_const _, ExtSimplex.isSmooth_const _⟩

section Narrow

variable {K} {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ)

/-- The disk that shrinks from the whole unit disk to the standard disk in a cell. -/
noncomputable abbrev narrow (c : DeltaN.Cell K) : DiskFamily m l :=
  DiskFamily.mix hτ (DiskFamily.id m l) (standardDisk K l c)

/-- A disk between walls that is moved by the shrinking disk lies between the moving walls. -/
theorem between_narrow {I : ∀ j, IntSimplex (K j).len l} {c : DeltaN.Cell K} {d : DiskFamily m l}
    {s : ExtSimplex l} {j : Fin m}
    (h : (I j).b (c j).castSucc s ≤ (d.disk s).centre j - (d.disk s).radius ∧
      (d.disk s).centre j + (d.disk s).radius ≤ (I j).a (c j).succ s) :
    (mix τ hτ (I j) (standardWalls K l j)).b (c j).castSucc s ≤
        (((narrow hτ c).comp d).disk s).centre j - (((narrow hτ c).comp d).disk s).radius ∧
      (((narrow hτ c).comp d).disk s).centre j + (((narrow hτ c).comp d).disk s).radius ≤
        (mix τ hτ (I j) (standardWalls K l j)).a (c j).succ s := by
  have h0 := Real.smoothTransition.nonneg (τ s)
  have h1 := sub_nonneg.2 (Real.smoothTransition.le_one (τ s))
  have hpos := standardRadius_pos K
  have hn := (PiLp.norm_apply_le (d.disk s).centre j).trans
    (le_sub_iff_add_le'.2 (d.disk s).radius_add_norm_le)
  rw [Real.norm_eq_abs, abs_le] at hn
  have e1 := mul_nonneg h1 (sub_nonneg.2 h.1)
  have e2 := mul_nonneg h1 (sub_nonneg.2 h.2)
  have e3 := mul_nonneg (mul_nonneg h0 hpos.le) (sub_nonneg.2 hn.1)
  have e4 := mul_nonneg (mul_nonneg h0 hpos.le) (sub_nonneg.2 hn.2)
  have hr : (((narrow hτ c).comp d).disk s).radius = (1 - Real.smoothTransition (τ s) +
      Real.smoothTransition (τ s) * standardRadius K) * (d.disk s).radius := by
    simp [DiskFamily.comp, DiskFamily.mix, DiskFamily.id, standardDisk, Operad.LittleDisk.comp]
  have hx : (((narrow hτ c).comp d).disk s).centre j = (1 - Real.smoothTransition (τ s) +
      Real.smoothTransition (τ s) * standardRadius K) * (d.disk s).centre j +
        Real.smoothTransition (τ s) * (standardRadius K * (4 * ((c j : ℕ) : ℝ) + 3)) := by
    simp [DiskFamily.comp, DiskFamily.mix, DiskFamily.id, standardDisk, Operad.LittleDisk.comp]
  rw [hr, hx]
  constructor
  · change (1 - Real.smoothTransition (τ s)) * (I j).b (c j).castSucc s +
      Real.smoothTransition (τ s) * (standardRadius K * (4 * ((c j : ℕ) : ℝ) + 2)) ≤ _
    linarith
  · change _ ≤ (1 - Real.smoothTransition (τ s)) * (I j).a (c j).succ s +
      Real.smoothTransition (τ s) * (standardRadius K * (4 * (((c j).succ : ℕ) : ℝ)))
    rw [Fin.val_succ, Nat.cast_succ]
    linarith

end Narrow

/-- Disks between the walls of different cells are apart. -/
theorem apart_of_between {K : Fin m → SimplexCategory} {I : ∀ j, IntSimplex (K j).len l}
    {c c' : DeltaN.Cell K} (hc : c ≠ c') {d d' : DiskFamily m l} {s : ExtSimplex l}
    (h : ∀ j, (I j).b (c j).castSucc s ≤ (d.disk s).centre j - (d.disk s).radius ∧
      (d.disk s).centre j + (d.disk s).radius ≤ (I j).a (c j).succ s)
    (h' : ∀ j, (I j).b (c' j).castSucc s ≤ (d'.disk s).centre j - (d'.disk s).radius ∧
      (d'.disk s).centre j + (d'.disk s).radius ≤ (I j).a (c' j).succ s) :
    (d.disk s).Apart (d'.disk s) := by
  rw [Operad.LittleDisk.apart_iff]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  refine le_trans ?_ (PiLp.norm_apply_le ((d.disk s).centre - (d'.disk s).centre) j)
  change _ ≤ |(d.disk s).centre j - (d'.disk s).centre j|
  rcases lt_or_gt_of_ne hj with hj | hj
  · have h1 := (I j).a_mono (c j).succ (c' j).castSucc (Fin.succ_le_castSucc_iff.2 hj) s
    have h2 := (I j).lt (c' j).castSucc s
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith [(h j).2, (h' j).1]
  · have h1 := (I j).a_mono (c' j).succ (c j).castSucc (Fin.succ_le_castSucc_iff.2 hj) s
    have h2 := (I j).lt (c j).castSucc s
    refine le_trans ?_ (le_abs_self _)
    linarith [(h j).1, (h' j).2]

/-- The standard disks lie between the standard walls. -/
theorem between_standardDisk {K : Fin m → SimplexCategory} (c : DeltaN.Cell K) (s : ExtSimplex l)
    (j : Fin m) : (standardWalls K l j).b (c j).castSucc s ≤
        ((standardDisk K l c).disk s).centre j - ((standardDisk K l c).disk s).radius ∧
      ((standardDisk K l c).disk s).centre j + ((standardDisk K l c).disk s).radius ≤
        (standardWalls K l j).a (c j).succ s := by
  constructor
  · change standardRadius K * (4 * ((c j : ℕ) : ℝ) + 2) ≤
      standardRadius K * (4 * ((c j : ℕ) : ℝ) + 3) - standardRadius K
    linarith
  · change standardRadius K * (4 * ((c j : ℕ) : ℝ) + 3) + standardRadius K ≤
      standardRadius K * (4 * (((c j).succ : ℕ) : ℝ))
    rw [Fin.val_succ, Nat.cast_succ]
    linarith

namespace DiskPlacement

variable {K}

/-- The placement whose walls and disks move to standard ones along straight lines. -/
noncomputable def straighten {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ)
    (w : DiskPlacement m l p K) : DiskPlacement m l p K where
  I j := mix τ hτ (w.I j) (standardWalls K l j)
  part i := (w.part i).map fun x => (x.1, (narrow hτ x.1).comp x.2)
  apart i i' y y' h h' hne s := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h'
    by_cases hc : x.1 = x'.1
    · rw [hc]
      exact (narrow hτ x'.1).apart_comp (w.apart i i' x x' hx hx' hne s)
    · exact apart_of_between hc (fun j => between_narrow hτ (w.between i x hx s j))
        fun j => between_narrow hτ (w.between i' x' hx' s j)
  between i y h s j := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact between_narrow hτ (w.between i x hx s j)

/-- The operator of a placement pulled back along a map of vertex sets. -/
theorem toOperator_spatial (φ : Fin (l' + 1) → Fin (l + 1)) (w : DiskPlacement m l p K) :
    (w.spatial φ).toOperator = w.toOperator.restrict φ := by
  refine DiskOperator.ext (funext fun i => ?_)
  change ((w.part i).map _).map _ = ((w.part i).map _).map _
  rcases w.part i with _ | x <;> rfl

/-- The operator of a placement after an operator is the composite. -/
theorem toOperator_operate (f : DiskOperator m l p q) (w : DiskPlacement m l q K) :
    (w.operate f).toOperator = f.comp w.toOperator := by
  refine DiskOperator.ext (funext fun i => ?_)
  change ((f.part i).bind fun x => (w.part x.1).map _).map _ = (f.part i).bind fun x =>
    ((w.part x.1).map _).map _
  rcases f.part i with _ | x
  · rfl
  · change ((w.part x.1).map _).map _ = ((w.part x.1).map _).map _
    rcases w.part x.1 with _ | y <;> rfl

/-- The standard placement of one disk in each cell. -/
noncomputable def standard (K : Fin m → SimplexCategory) (l : ℕ) :
    DiskPlacement m l (DeltaN.numCells K) K where
  I := standardWalls K l
  part i := some ((DeltaN.cellEquiv K).symm i, standardDisk K l ((DeltaN.cellEquiv K).symm i))
  apart i i' y y' h h' hne s := by
    obtain rfl := Option.some.inj h
    obtain rfl := Option.some.inj h'
    exact apart_of_between (fun hc => hne ((DeltaN.cellEquiv K).symm.injective hc))
      (between_standardDisk _ s) (between_standardDisk _ s)
  between i y h s j := by
    obtain rfl := Option.some.inj h
    exact between_standardDisk _ s j

/-- The straightening commutes with pullbacks. -/
theorem spatial_straighten {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ)
    (φ : Fin (l' + 1) → Fin (l + 1)) (w : DiskPlacement m l p K) :
    (w.straighten hτ).spatial φ = (w.spatial φ).straighten (hτ.comp_map φ) := by
  refine DiskPlacement.ext rfl (funext fun i => ?_)
  change ((w.part i).map _).map _ = ((w.part i).map _).map _
  rcases w.part i with _ | x <;> rfl

/-- The straightening begins with the placement. -/
theorem straighten_zero (w : DiskPlacement m l p K) :
    w.straighten (ExtSimplex.isSmooth_const 0) = w := by
  refine DiskPlacement.ext (funext fun j => mix_zero _ _) (funext fun i => ?_)
  change (w.part i).map _ = w.part i
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · refine congrArg (fun z => some (c, z)) ?_
    rw [narrow, DiskFamily.mix_zero]
    refine DiskFamily.ext (funext fun s => ?_)
    ext <;> simp [DiskFamily.comp, DiskFamily.id, Operad.LittleDisk.comp]

/-- The straightening ends with the standard placement after the operator of the placement. -/
theorem straighten_one (w : DiskPlacement m l p K) :
    w.straighten (ExtSimplex.isSmooth_const 1) = (standard K l).operate w.toOperator := by
  refine DiskPlacement.ext (funext fun j => mix_one _ _) (funext fun i => ?_)
  change (w.part i).map _ = ((w.part i).map _).bind _
  rcases w.part i with _ | ⟨c, d⟩
  · rfl
  · change some (c, (narrow _ c).comp d) = some ((DeltaN.cellEquiv K).symm (DeltaN.cellEquiv K c),
      (standardDisk K l ((DeltaN.cellEquiv K).symm (DeltaN.cellEquiv K c))).comp d)
    rw [Equiv.symm_apply_apply, narrow, DiskFamily.mix_one]

end DiskPlacement

/-- The operator that moves the outputs, numbered by the cells, into the shrinking disks. -/
noncomputable def narrowing {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) :
    DiskOperator m l (DeltaN.numCells K) (DeltaN.numCells K) :=
  ⟨fun i => some (i, narrow hτ ((DeltaN.cellEquiv K).symm i)), fun i i' j d d' h h' hne => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h h'
    exact absurd (h.1.trans h'.1.symm) hne⟩

/-- The shrinking disks begin with the unit disk. -/
theorem narrowing_zero : narrowing K (ExtSimplex.isSmooth_const (l := l) 0) =
    DiskOperator.id m l (DeltaN.numCells K) :=
  DiskOperator.ext (funext fun i => congrArg (fun z => some (i, z)) (DiskFamily.mix_zero _ _))

/-- The shrinking disks end with the standard ones. -/
theorem narrowing_one : narrowing K (ExtSimplex.isSmooth_const (l := l) 1) =
    (DiskPlacement.standard K l).toOperator := by
  refine DiskOperator.ext (funext fun i => ?_)
  change some (i, narrow _ _) = some (DeltaN.cellEquiv K ((DeltaN.cellEquiv K).symm i), _)
  rw [Equiv.apply_symm_apply, narrow, DiskFamily.mix_one]

/-- The map of the placements in the cells of a multi-index to the operators whose outputs are
these cells. -/
noncomputable def forgetWalls (K : (Fin m → SimplexCategory)ᵒᵖ) :
    (placements m).flip.obj K ⟶ coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
      (DiskOperators.degrees m (DeltaN.numCells K.unop)) where
  app o :=
    { app := fun L => TypeCat.ofHom fun x =>
        (⟨x.1, x.2.toOperator⟩ : DiskOperators.Hom o.unop ⟨L.unop, DeltaN.numCells K.unop⟩)
      naturality := fun L L' φ => by
        ext x : 3
        exact DiskOperators.Hom.ext rfl
          ((x.2.toOperator_spatial φ.unop.toOrderHom).trans (DiskOperator.comp_id _).symm) }
  naturality o o' f := by
    ext L x : 4
    exact DiskOperators.Hom.ext rfl (DiskPlacement.toOperator_operate _ x.2)

/-- The map of the operators whose outputs are the cells to the placements that puts their disks
into the standard ones. -/
noncomputable def addWalls (K : (Fin m → SimplexCategory)ᵒᵖ) (o : (DiskOperators m)ᵒᵖ) :
    (coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
      (DiskOperators.degrees m (DeltaN.numCells K.unop))).obj o ⟶
        ((placements m).flip.obj K).obj o where
  app L := TypeCat.ofHom fun (x : DiskOperators.Hom o.unop ⟨L.unop, DeltaN.numCells K.unop⟩) =>
    (x.1, (DiskPlacement.standard K.unop L.unop.len).operate x.2)
  naturality L L' φ := by
    ext (x : DiskOperators.Hom o.unop ⟨L.unop, DeltaN.numCells K.unop⟩) : 3
    refine Prod.ext rfl ?_
    refine (congrArg (DiskPlacement.standard K.unop L'.unop.len).operate
      (DiskOperator.comp_id _)).trans ?_
    exact ((DiskPlacement.standard K.unop L.unop.len).spatial_operate φ.unop.toOrderHom x.2).symm

/-- **The walls of a placement** are a contractible choice. -/
theorem isWeakEquivalence_forgetWalls (K : (Fin m → SimplexCategory)ᵒᵖ) (o : (DiskOperators m)ᵒᵖ) :
    IsWeakEquivalence ((forgetWalls K).app o) := by
  refine isWeakEquivalence_of_homotopyInverse _ (addWalls K o) ?_ ?_
  · refine (mk_eq_mk_of_smooth (A := ((placements m).flip.obj K).obj o)
      (B := ((placements m).flip.obj K).obj o) (fun {L} σ τ hτ => (σ.1, σ.2.straighten hτ))
      (fun θ σ τ hτ => ?_) (fun σ => ?_) fun {L} σ => ?_).symm
    · exact Prod.ext rfl (σ.2.spatial_straighten hτ θ.unop.toOrderHom)
    · exact Prod.ext rfl σ.2.straighten_zero
    · exact Prod.ext rfl σ.2.straighten_one
  · let C := (coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
      (DiskOperators.degrees m (DeltaN.numCells K.unop))).obj o
    refine (mk_eq_mk_of_smooth (A := C) (B := C)
      (fun {L} (σ : DiskOperators.Hom o.unop ⟨L.unop, DeltaN.numCells K.unop⟩) τ hτ =>
        (⟨σ.1, σ.2.comp (narrowing K.unop hτ)⟩ :
          DiskOperators.Hom o.unop ⟨L.unop, DeltaN.numCells K.unop⟩))
      (fun {L L'} θ (σ : DiskOperators.Hom o.unop ⟨L.unop, DeltaN.numCells K.unop⟩) τ hτ => ?_)
      (fun {L} (σ : DiskOperators.Hom o.unop ⟨L.unop, DeltaN.numCells K.unop⟩) => ?_)
      fun {L} (σ : DiskOperators.Hom o.unop ⟨L.unop, DeltaN.numCells K.unop⟩) => ?_).symm
    · refine DiskOperators.Hom.ext rfl ((DiskOperator.comp_id _).trans ?_)
      refine (σ.2.restrict_comp_comp θ.unop.toOrderHom _).trans ?_
      exact congrArg (fun f => DiskOperator.comp f (narrowing K.unop (hτ.comp_map _)))
        (DiskOperator.comp_id (σ.2.restrict θ.unop.toOrderHom)).symm
    · exact DiskOperators.Hom.ext rfl
        ((congrArg σ.2.comp (narrowing_zero K.unop)).trans (DiskOperator.comp_id σ.2))
    · exact DiskOperators.Hom.ext rfl ((congrArg σ.2.comp (narrowing_one K.unop)).trans
        (DiskPlacement.toOperator_operate σ.2 _).symm)

/-! ### Walled tuples -/

section Tuples

variable {K} {k : ℕ} {kk : Fin (0 + k) → ℕ} {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ)

/-- A point of the unit ball between walls is moved between the moving walls by the shrinking
disk. -/
theorem inGap_narrow {I : ∀ j, IntSimplex (K j).len l} {c : DeltaN.Cell K} {s : ExtSimplex l}
    {j : Fin m} {t : ℝ} (h : (I j).InGap (c j) s t) (ht : |t| < 1) :
    (mix τ hτ (I j) (standardWalls K l j)).InGap (c j) s
      (((narrow hτ c).disk s).radius * t + ((narrow hτ c).disk s).centre j) := by
  have h0 := Real.smoothTransition.nonneg (τ s)
  have h1 := sub_nonneg.2 (Real.smoothTransition.le_one (τ s))
  have hpos := standardRadius_pos K
  rw [abs_lt] at ht
  have hr : ((narrow hτ c).disk s).radius = 1 - Real.smoothTransition (τ s) +
      Real.smoothTransition (τ s) * standardRadius K := by
    simp [DiskFamily.mix, DiskFamily.id, standardDisk]
  have hx : ((narrow hτ c).disk s).centre j =
      Real.smoothTransition (τ s) * (standardRadius K * (4 * ((c j : ℕ) : ℝ) + 3)) := by
    simp [DiskFamily.mix, DiskFamily.id, standardDisk]
  rw [hr, hx]
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - Real.smoothTransition (τ s)) * x +
      Real.smoothTransition (τ s) * y := fun hx hy =>
    convex_Ioi (0 : ℝ) hx hy h1 h0 (sub_add_cancel _ _)
  constructor
  · change (1 - Real.smoothTransition (τ s)) * (I j).b (c j).castSucc s +
      Real.smoothTransition (τ s) * (standardRadius K * (4 * ((c j : ℕ) : ℝ) + 2)) < _
    have h2 := key (sub_pos.2 h.1) (mul_pos hpos (neg_lt_iff_pos_add.1 ht.1))
    linarith
  · change _ < (1 - Real.smoothTransition (τ s)) * (I j).a (c j).succ s +
      Real.smoothTransition (τ s) * (standardRadius K * (4 * (((c j).succ : ℕ) : ℝ)))
    rw [Fin.val_succ, Nat.cast_succ]
    have h2 := key (sub_pos.2 h.2) (mul_pos hpos (sub_pos.2 ht.2))
    linarith

/-- The walled tuple whose walls and tangles move to standard ones along straight lines. -/
noncomputable def WalledTuple.straighten (w : WalledTuple m k K kk l) : WalledTuple m k K kk l where
  I j := mix τ hτ (w.I j) (standardWalls K l j)
  tuple := w.tuple.operate (narrowing K hτ)
  inGap c x hx j := by
    obtain ⟨i, d, h, hxd⟩ := (DiskTuple.mem_operateAt_iff _ _ _ x).1 hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [Equiv.symm_apply_apply] at hxd
    have hd := w.tuple.inDisk _ _ hxd
    have hg := inGap_narrow hτ (w.inGap c _ hxd j) ((PiLp.norm_apply_le _ j).trans_lt
      (mem_ball_zero_iff.1 hd))
    have hr := ((narrow hτ c).disk x.2.2).radius_pos.ne'
    have e : x.1 j = ((narrow hτ c).disk x.2.2).radius * (((narrow hτ c).disk x.2.2).radius⁻¹ *
        (x.1 j - ((narrow hτ c).disk x.2.2).centre j)) + ((narrow hτ c).disk x.2.2).centre j := by
      field_simp
      ring
    rw [e]
    exact hg

/-- The map that forgets the walls of tuples of tangles. -/
noncomputable def forgetTupleWalls (m k : ℕ) (P : Fin m → SimplexCategory)
    (Q : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    (walledTuples m k P).obj Q ⟶ DiskOperators.degrees m (DeltaN.numCells P) ⋙
      littleDisksTang m k ⋙ (evaluation _ _).obj Q where
  app L := TypeCat.ofHom fun w => w.tuple
  naturality L L' φ := by
    ext w : 3
    exact (DiskTuple.operate_id _).symm

/-- The map that puts tuples of tangles into the standard disks between the standard walls. -/
noncomputable def addTupleWalls (m k : ℕ) (P : Fin m → SimplexCategory)
    (Q : (Fin (0 + k) → SimplexCategory)ᵒᵖ) :
    DiskOperators.degrees m (DeltaN.numCells P) ⋙ littleDisksTang m k ⋙ (evaluation _ _).obj Q ⟶
      (walledTuples m k P).obj Q where
  app L := TypeCat.ofHom fun T => (DiskPlacement.standard P L.unop.len).fill T
  naturality L L' φ := by
    ext T : 3
    refine WalledTuple.ext rfl ?_
    refine Eq.trans ?_ (DiskTuple.spatial_operate φ.unop.toOrderHom
      (DiskPlacement.standard P L.unop.len).toOperator T).symm
    exact congrArg (DiskTuple.operate _) (DiskTuple.operate_id _)

/-- **The walls of tuples of tangles** are a contractible choice. -/
theorem isWeakEquivalence_forgetTupleWalls (m k : ℕ) (P : Fin m → SimplexCategory)
    (Q : (Fin (0 + k) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (forgetTupleWalls m k P Q) := by
  refine isWeakEquivalence_of_homotopyInverse _ (addTupleWalls m k P Q) ?_ ?_
  · refine (mk_eq_mk_of_smooth (A := (walledTuples m k P).obj Q) (B := (walledTuples m k P).obj Q)
      (fun {L} w τ hτ => w.straighten hτ) (fun θ w τ hτ => ?_) (fun w => ?_) fun {L} w => ?_).symm
    · exact WalledTuple.ext rfl (w.tuple.spatial_operate θ.unop.toOrderHom _)
    · exact WalledTuple.ext (funext fun j => mix_zero _ _)
        ((congrArg (DiskTuple.operate · w.tuple) (narrowing_zero P)).trans w.tuple.operate_id)
    · exact WalledTuple.ext (funext fun j => mix_one _ _)
        (congrArg (DiskTuple.operate · w.tuple) (narrowing_one P))
  · let C := DiskOperators.degrees m (DeltaN.numCells P) ⋙ littleDisksTang m k ⋙
      (evaluation _ _).obj Q
    refine (mk_eq_mk_of_smooth (A := C) (B := C)
      (fun {L} (T : DiskTuple m k _ L.unop.len (DeltaN.numCells P)) τ hτ =>
        (T.operate (narrowing P hτ) : DiskTuple m k _ L.unop.len (DeltaN.numCells P)))
      (fun {L L'} θ (T : DiskTuple m k _ L.unop.len (DeltaN.numCells P)) τ hτ => ?_)
      (fun {L} (T : DiskTuple m k _ L.unop.len (DeltaN.numCells P)) => ?_)
      fun {L} (T : DiskTuple m k _ L.unop.len (DeltaN.numCells P)) => ?_).symm
    · refine (DiskTuple.operate_id _).trans ((T.spatial_operate θ.unop.toOrderHom _).trans ?_)
      exact congrArg (DiskTuple.operate (narrowing P (hτ.comp_map _))) (DiskTuple.operate_id _).symm
    · exact (congrArg (DiskTuple.operate · T) (narrowing_zero P)).trans T.operate_id
    · exact congrArg (DiskTuple.operate · T) (narrowing_one P)

end Tuples

end HigherTangle
