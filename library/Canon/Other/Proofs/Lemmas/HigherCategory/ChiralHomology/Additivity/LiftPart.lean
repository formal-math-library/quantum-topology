import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.GridSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.LiftDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsInert

/-!
# Families factoring through an inert lift

An inert lift over a partial grid `Y` all whose discs go into `Y` cancels in composition, so the
families into `Y` factoring through it along its pointed map are contractible.

## Main definitions

* `Canon.PartialGrid.liftPart`

## Main results

* `Canon.PartialGrid.cancels_of_forall_ne_none`
* `Canon.PartialGrid.isContractibleSSet_liftPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.PartialGrid

open coherentNerve

variable {n : ℕ} {m : SegalGamma} {X Y : PartialGrid n} {f : X ⟶ Y} {l : ℕ}

theorem exists_occupiedMap_eq (hf : ∀ t, (occupiedMap f).toFun t ≠ none) (t : Fin X.size.card) :
    ∃ c, (occupiedMap f).toFun t = some c :=
  Option.ne_none_iff_exists'.1 (hf t)

theorem compCentre_family (z : RectilinearFamily n m X.size l) {i : Fin m.card}
    {t : Fin X.size.card} {c : Fin Y.size.card} (ht : z.map.toFun i = some t)
    (hc : (occupiedMap f).toFun t = some c) (p : TopologicalSimplex l) :
    (z.comp (family f l)).centre i p = Y.radius⁻¹ • (X.centre t - Y.centre c) +
      (if n = 0 then 1 else X.radius / Y.radius) • z.centre i p := by
  show z.compCentre (family f l) i p = _
  simp [RectilinearFamily.compCentre, ht, family, hc]

theorem compRadius_family (z : RectilinearFamily n m X.size l) {i : Fin m.card}
    {t : Fin X.size.card} {c : Fin Y.size.card} (ht : z.map.toFun i = some t)
    (hc : (occupiedMap f).toFun t = some c) (p : TopologicalSimplex l) :
    (z.comp (family f l)).radius i p =
      (if n = 0 then 1 else X.radius / Y.radius) * z.radius i p := by
  show z.compRadius (family f l) i p = _
  simp [RectilinearFamily.compRadius, ht, family, hc]

/-- Families into a grid all whose discs go into `Y` are known by their composites. -/
theorem comp_family_injective (hf : ∀ t, (occupiedMap f).toFun t ≠ none) :
    Function.Injective fun z : RectilinearFamily n m X.size l ↦ z.comp (family f l) := by
  intro z z' e
  replace e : z.comp (family f l) = z'.comp (family f l) := e
  have hρ : (if n = 0 then 1 else X.radius / Y.radius) ≠ 0 := by
    split_ifs
    · exact one_ne_zero
    · exact (div_pos X.radius_pos Y.radius_pos).ne'
  have hc := fun i p ↦ congrArg (fun w : RectilinearFamily n m Y.size l ↦ w.centre i p) e
  have hr := fun i p ↦ congrArg (fun w : RectilinearFamily n m Y.size l ↦ w.radius i p) e
  have hb : ∀ i, (z.map.toFun i).bind (occupiedMap f).toFun =
      (z'.map.toFun i).bind (occupiedMap f).toFun := fun i ↦
    congrArg (fun w : RectilinearFamily n m Y.size l ↦ w.map.toFun i) e
  have hmap : ∀ i, z.map.toFun i = z'.map.toFun i := fun i ↦ by
    rcases h : z.map.toFun i with - | t <;> rcases h' : z'.map.toFun i with - | t'
    · rfl
    · exact absurd (by simpa [h, h'] using (hb i).symm) (hf t')
    · exact absurd (by simpa [h, h'] using hb i) (hf t)
    refine congrArg some (by_contra fun hne ↦ ?_)
    obtain ⟨c, hcf⟩ := exists_occupiedMap_eq hf t
    have hcf' : (occupiedMap f).toFun t' = some c := by
      have := hb i
      rw [h, h'] at this
      exact this.symm.trans hcf
    have hn : n ≠ 0 := by
      rintro rfl
      exact hne (X.cell_injective (finPiFinEquiv.symm.injective (Subsingleton.elim _ _)))
    let p : TopologicalSimplex l := stdSimplex.vertex 0
    have he := hc i p
    rw [compCentre_family z h hcf, compCentre_family z' h' hcf', if_neg hn, div_eq_inv_mul,
      mul_smul, mul_smul, ← smul_add, ← smul_add] at he
    have he' := smul_right_injective _ (inv_ne_zero Y.radius_pos.ne') he
    have hb₁ : ∀ (w : RectilinearFamily n m X.size l) (u : Fin X.size.card),
        w.map.toFun i = some u → dist (X.centre u - Y.centre c + X.radius • w.centre i p)
          (X.centre u - Y.centre c) < X.radius := fun w u hu ↦ by
      have h₁ := w.inside i p (by simp [hu])
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg X.radius_pos.le]
      nlinarith [w.radius_pos i p, X.radius_pos]
    have h₁ := hb₁ z t h
    have h₂ := hb₁ z' t' h'
    rw [show X.centre t - Y.centre c + X.radius • z.centre i p =
      X.centre t' - Y.centre c + X.radius • z'.centre i p from he'] at h₁
    have hd : dist (X.centre t - Y.centre c) (X.centre t' - Y.centre c) =
        dist (X.centre t) (X.centre t') := dist_sub_right _ _ _
    linarith [X.two_radius_le_dist hne, dist_triangle_left (X.centre t - Y.centre c)
      (X.centre t' - Y.centre c) (X.centre t' - Y.centre c + X.radius • z'.centre i p)]
  refine RectilinearFamily.ext (SegalGamma.Hom.ext (funext hmap)) (funext fun i ↦ ?_)
    (funext fun i ↦ ?_)
  · rcases h : z.map.toFun i with - | t
    · rw [z.centre_of_none i h, z'.centre_of_none i ((hmap i).symm.trans h)]
    obtain ⟨c, hcf⟩ := exists_occupiedMap_eq hf t
    refine ContinuousMap.ext fun p ↦ smul_right_injective _ hρ ?_
    have := hc i p
    rw [compCentre_family z h hcf, compCentre_family z' ((hmap i).symm.trans h) hcf] at this
    exact add_left_cancel this
  · rcases h : z.map.toFun i with - | t
    · rw [z.radius_of_none i h, z'.radius_of_none i ((hmap i).symm.trans h)]
    obtain ⟨c, hcf⟩ := exists_occupiedMap_eq hf t
    refine ContinuousMap.ext fun p ↦ mul_left_cancel₀ hρ ?_
    have := hr i p
    rwa [compRadius_family z h hcf, compRadius_family z' ((hmap i).symm.trans h) hcf] at this

/-- The arrows of grids all whose discs go into `Y` cancel. -/
theorem cancels_of_forall_ne_none (g : Under (op Y))
    (hg : ∀ t, (occupiedMap g.hom.unop).toFun t ≠ none) :
    Cancels (toLittleDiscs n).op (discsVertex n m) g :=
  fun L ↦ comp_family_injective (l := L.unop.len) hg

variable (w : InertLift m Y)

/-- The map to `Y` of a lift. -/
noncomputable abbrev liftHom : w.obj.right.left ⟶ Y :=
  w.obj.right.hom

/-- The families into `Y` factoring through a lift along its pointed map. -/
noncomputable def liftPart : (LittleDiscs.homSpace n m Y.size).Subcomplex where
  obj L := {x | ∃ y : RectilinearFamily n m w.obj.right.left.size L.unop.len,
    y.map = w.obj.hom ∧ y.comp (family (liftHom w) L.unop.len) = x}
  map {L L'} g := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.comap (TopologicalSimplex.map g.unop), hy, (RectilinearFamily.comap_comp y
      (family (liftHom w) L.unop.len) (TopologicalSimplex.map g.unop)).symm⟩

/-- A family factoring through a lift has the pointed map of the lift followed by its map. -/
theorem map_of_mem_liftPart {L : SimplexCategoryᵒᵖ} {x : (LittleDiscs.homSpace n m Y.size).obj L}
    (h : x ∈ (liftPart w).obj L) :
    RectilinearFamily.map x = w.obj.hom ≫ occupiedMap (liftHom w) := by
  obtain ⟨y, hy, rfl⟩ := h
  exact congrArg (· ≫ _) hy

variable {w}

/-- A map of lifts gives an inclusion of the families factoring through them. -/
theorem liftPart_mono {w' : InertLift m Y} (u : w ⟶ w') : liftPart w ≤ liftPart w' := by
  rintro L _ ⟨y, hy, rfl⟩
  let g := u.hom.right.left
  refine ⟨y.comp (family g L.unop.len), (congrArg (· ≫ _) hy).trans (StructuredArrow.w u.hom), ?_⟩
  rw [RectilinearFamily.comp_assoc]
  refine congrArg (RectilinearFamily.comp y) ?_
  exact ((toLittleDiscs n).map_comp g (liftHom w') L).symm.trans
    (congrArg (fun h ↦ (toLittleDiscs n).map h L) (Over.w u.hom.right))

variable (w)

/-- Composition with the map of a lift. -/
noncomputable def toLiftPart :
    (LittleDiscs.mapPart n m w.obj.right.left.size (· = w.obj.hom) : SSet.{0}) ⟶
      (liftPart w : SSet.{0}) where
  app L := ↾fun y ↦ ⟨RectilinearFamily.comp y.1 (family (liftHom w) L.unop.len), y.1, y.2, rfl⟩
  naturality L L' g := ConcreteCategory.hom_ext _ _ fun y ↦ by
    refine Subtype.ext ?_
    exact (RectilinearFamily.comap_comp y.1 (family (liftHom w) L.unop.len) _).symm

/-- **The families factoring through an inert lift are contractible.** -/
theorem isContractibleSSet_liftPart (hw : ∀ t, (occupiedMap (liftHom w)).toFun t ≠ none) :
    IsContractibleSSet (liftPart w : SSet.{0}) := by
  have : IsIso (toLiftPart w) := by
    have : ∀ L, IsIso ((toLiftPart w).app L) := fun L ↦ (isIso_iff_bijective _).2
      ⟨fun y y' e ↦ Subtype.ext (comp_family_injective hw (congrArg Subtype.val e)),
        fun ⟨_, y, hy, rfl⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact .of_isWeakEquivalence (toLiftPart w) (.of_isIso _)
    (LittleDiscs.isContractibleSSet_mapPart_eq n w.property)

end Canon.PartialGrid
