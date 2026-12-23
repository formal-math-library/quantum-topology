import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismSingularities.Proofs.Assembly.Collapse
import Canon.CobordismSingularities.Proofs.Looping.Shapes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedBoxes

/-!
# Cones as attached boxes

An arrow out of the unit is a box whose faces are units or the target.  So arrows out of the unit
that are attached along their targets are attached as boxes along their boundaries.

## Main definitions

* `CobordismSingularities.coneBoundary i`: the targets and units in an arrow out of the unit.

## Main results

* `CobordismSingularities.areAttached_of_arrows`: arrows out of the unit as boxes.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace CobordismSingularities

open Looping (basePart index_zero_hom_ext isLocal_corepMap_zero)

variable {N : ℕ} {i : Fin N}

/-- The map of a box to its pointed cell sends to the unit what is in the part. -/
theorem UnitPart.elementMap_top_apply {c : Fin N → SimplexCategory} (B : UnitPart c) {d : Index N}
    (f : topIndex c ⟶ d) (l : SimplexCategoryᵒᵖ) [Decidable (B.Mem f.2.unop)] :
    (((elementMap B.top).app d).app l f).down.1 =
      (f.2.unop, if B.Mem f.2.unop then 0 else f.1.hom.toFun (1 : Fin 2)) := by
  classical
  refine Prod.ext (Category.comp_id _) ?_
  show (if B.Mem (f.2.unop ≫ 𝟙 c) then (0 : Fin (Nat.succ d.1))
    else f.1.hom.toFun (if B.Mem (𝟙 c) then (0 : Fin 2) else 1)) = _
  rw [Category.comp_id]
  split_ifs with h h'
  · rfl
  · exact absurd (Category.comp_id f.2.unop ▸ B.comp f.2.unop h') h
  · rfl

/-- With a label the looped faces are those constant in a direction up to `i`. -/
theorem face_mem_loopedFaces_iff {c : Fin N → SimplexCategory} {d : Index N}
    {f : topIndex c ⟶ d} : face f ∈ loopedFaces (Set.Iic i) c ↔
      (f.1.hom.toFun (1 : Fin 2) ≠ (0 : Fin (Nat.succ d.1)) →
        (UnitPart.looped (i.val + 1) c).Mem f.2.unop) := by
  refine imp_congr mem_labels (exists_congr fun k => and_congr Nat.lt_succ_iff.symm ?_)
  refine Finset.card_le_one.trans ⟨fun h => ⟨vertexMap f k 0, fun x =>
    h _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ 0))⟩, ?_⟩
  rintro ⟨a, ha⟩ x hx y hy
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hy
  exact (ha x).trans (ha y).symm

/-- The values of a map out of a corepresented diagram lie in every subdiagram that contains its
value at the identity. -/
theorem mem_app_of_mem_app_id {F : Diagram N} {d e : Index N} (u : corep d ⟶ F) {s : Sub F}
    {l : SimplexCategoryᵒᵖ} (h : s.Mem ((u.app d).app l (𝟙 d))) (f : d ⟶ e) :
    s.Mem ((u.app e).app l f) := by
  refine (congrArg s.Mem ?_).mp (s.mem_app f h)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality f) l) (𝟙 d)).symm.trans ?_
  exact congrArg ((u.app e).app l) (Category.id_comp f)

/-- A map with values in the range of a monomorphism factors through it. -/
theorem exists_comp_eq_of_mem_range {W X Y : Diagram N} (r : X ⟶ Y) [Mono r] (f : W ⟶ Y)
    (h : ∀ {d : Index N} {l} (z : (W.obj d).obj l), (Sub.range r).Mem ((f.app d).app l z)) :
    ∃ s, s ≫ r = f := by
  have := Sub.isIso_lift r (Sub.range r) (fun z => ⟨z, rfl⟩)
    (fun {_ _} => (mono_iff_injective _).1 inferInstance) fun _ h => h
  refine ⟨Sub.lift f (Sub.range r) h ≫ inv (Sub.lift r (Sub.range r) fun z => ⟨z, rfl⟩), ?_⟩
  rw [Category.assoc, (IsIso.inv_comp_eq _).2 (Sub.lift_ι r (Sub.range r) fun z => ⟨z, rfl⟩).symm,
    Sub.lift_ι]

/-- The targets and the units in an arrow out of the unit. -/
def coneBoundary (i : Fin N) :
    Sub (pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex N (i.val + 1)))) :=
  Sub.union (Sub.range (targetCells i)) (Sub.range (basePart _))

/-- They are the constant morphisms and the base points. -/
theorem mem_coneBoundary_iff {d : Index N} {l : SimplexCategoryᵒᵖ}
    {z : ((pointedCellDiagram.{0}
      (UnitPart.outOfUnit i (morphismIndex N (i.val + 1)))).obj d).obj l} :
    (coneBoundary i).Mem z ↔
      (z.down.1.2 ≠ 0 → (UnitPart.looped (i.val + 1) _).Mem z.down.1.1) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro (⟨y, rfl⟩ | ⟨a, rfl⟩) h
    · exact ⟨i, Nat.lt_succ_self _, ((y.down.1.1 ≫ targetHom i) i).toOrderHom 0, fun _ =>
        Fin.ext ((targetHom_self_val i _).trans (targetHom_self_val i _).symm)⟩
    · exact (h rfl).elim
  by_cases h0 : z.down.1.2 = 0
  · exact Or.inr ⟨(SegalGamma.unitHom _, z.down.1.1.op),
      ULift.ext _ _ (Subtype.ext (Prod.ext rfl h0.symm))⟩
  have hB := mt z.down.2 h0
  obtain ⟨k, hk, b, hb⟩ := h h0
  obtain rfl : k = i := by
    by_contra hne
    exact hB (Or.inl ⟨k, lt_of_le_of_ne (Nat.lt_succ_iff.1 hk) fun e => hne (Fin.ext e), b, hb⟩)
  obtain ⟨ψ, hψ⟩ := exists_comp_targetHom k z.down.1.1 fun x => by
    have h₁ : b.val ≠ 0 := fun e => hB (Or.inr fun y => (hb y).trans (Fin.ext e))
    have h₂ := b.isLt
    have h₃ : (morphismIndex N (k.val + 1) k).len = 1 := by
      rw [morphismIndex_of_lt (Nat.lt_succ_self k.val)]
    rw [hb x]
    omega
  exact Or.inl ⟨ULift.up ⟨(ψ, z.down.1.2), fun h => z.down.2
    (hψ ▸ (outOfUnit_comp_targetHom k ψ).2 h)⟩, ULift.ext _ _ (Subtype.ext (Prod.ext hψ rfl))⟩

/-- Locally they are the target. -/
theorem exists_isLocal_targetCells (i : Fin N) :
    ∃ t : pointedCellDiagram (UnitPart.looped i.val (morphismIndex N i.val)) ⟶
        (coneBoundary i).toDiagram, t ≫ (coneBoundary i).ι = targetCells i ∧ IsLocal t := by
  let f : Index.mk 0 (morphismIndex N (i.val + 1)) ⟶ Index.mk 0 (morphismIndex N i.val) :=
    (𝟙 _, (targetHom i).op)
  let V := Sub.range (targetCells i)
  let U := Sub.preimage (basePart (UnitPart.outOfUnit i (morphismIndex N (i.val + 1)))) V
  have hV : ∀ {d : Index N} {l} (z : ((pointedCellDiagram.{0} (UnitPart.looped i.val
      (morphismIndex N i.val))).obj d).obj l), V.Mem (((targetCells i).app d).app l z) :=
    fun z => ⟨z, rfl⟩
  have hU : ∀ {d : Index N} {l} (a : ((corep (Index.mk 0 (morphismIndex N i.val))).obj d).obj l),
      U.Mem (((corepMap f).app d).app l a) := fun {d _} a =>
    ⟨ULift.up ⟨((show Index.mk 0 _ ⟶ d from a).2.unop, 0), fun _ => rfl⟩, rfl⟩
  have := Sub.isIso_lift (targetCells i) V hV
    (fun {_ _} => (mono_iff_injective _).1 inferInstance) fun _ h => h
  have := Sub.isIso_lift (corepMap f) U hU
    (fun {d _} _ _ e => index_zero_hom_ext (comp_targetHom_injective i
      (congrArg (fun b : Index.mk 0 _ ⟶ d => b.2.unop) e)))
    fun _ ⟨y, hy⟩ => ⟨(SegalGamma.unitHom _, y.down.1.1.op),
      index_zero_hom_ext (congrArg (fun q => q.down.1.1) hy)⟩
  have h : IsLocal U.ι := (isLocal_of_isIso (Sub.lift (corepMap f) U hU)).of_comp_left
    (isLocal_corepMap_zero f)
  have hVU : V ≤ coneBoundary i := fun _ _ _ => Or.inl
  exact ⟨Sub.lift (targetCells i) V hV ≫ Sub.homOfLE hVU, rfl, (isLocal_of_isIso _).comp
    (Sub.isLocal_of_attach (basePart _) hVU (fun z => Or.inr ⟨z, rfl⟩) (fun _ h => h)
      (fun _ _ _ _ e => index_zero_hom_ext (congrArg (fun q => q.down.1.1) e)) h)⟩

/-- **An arrow out of the unit as a box with its faces at the unit or the target.** -/
theorem exists_isPushout_cone (i : Fin N) :
    ∃ p : (part (loopedFaces (Set.Iic i) (morphismIndex N (i.val + 1)))).toDiagram ⟶
        (coneBoundary i).toDiagram,
      IsPushout p (part _).ι (coneBoundary i).ι
        (elementMap (UnitPart.outOfUnit i (morphismIndex N (i.val + 1))).top) := by
  classical
  let B := UnitPart.outOfUnit i (morphismIndex N (i.val + 1))
  let t := elementMap B.top
  have ht : ∀ {d : Index N} {l} (f : topIndex (morphismIndex N (i.val + 1)) ⟶ d),
      ((t.app d).app l f).down.1 =
        (f.2.unop, if B.Mem f.2.unop then 0 else f.1.hom.toFun (1 : Fin 2)) :=
    fun {d l} f => B.elementMap_top_apply f l
  have hmem : ∀ {d : Index N} {l} (f : topIndex (morphismIndex N (i.val + 1)) ⟶ d),
      (coneBoundary i).Mem ((t.app d).app l f) ↔
        face f ∈ loopedFaces (Set.Iic i) (morphismIndex N (i.val + 1)) := fun {d l} f => by
    rw [face_mem_loopedFaces_iff, mem_coneBoundary_iff, ht f]
    by_cases h : B.Mem f.2.unop
    · exact iff_of_true (fun _ => looped_succ_of_outOfUnit i _ h)
        fun _ => looped_succ_of_outOfUnit i _ h
    · simp only [if_neg h]
  have hpre : Sub.preimage t (coneBoundary i) =
      part (loopedFaces (Set.Iic i) (morphismIndex N (i.val + 1))) :=
    Sub.ext fun {d _} f => hmem (d := d) f
  rw [← hpre]
  have hB : ∀ {d : Index N} {l} {f : topIndex (morphismIndex N (i.val + 1)) ⟶ d},
      ¬ (coneBoundary i).Mem ((t.app d).app l f) →
        ((t.app d).app l f).down.1 = (f.2.unop, f.1.hom.toFun (1 : Fin 2)) := fun {d l f} h =>
    (ht f).trans (congrArg (Prod.mk _) (if_neg fun hB => h ((hmem f).2
      (face_mem_loopedFaces_iff.2 fun _ => looped_succ_of_outOfUnit i _ hB))))
  have sq := Sub.isPushout_attach t (V := coneBoundary i) (W := Sub.full _)
    (fun _ _ _ _ => trivial) (fun _ => trivial)
    (fun {d l} z _ => Or.inr ⟨labelArrow d z.down.1.1 z.down.1.2, ULift.ext _ _ (Subtype.ext
      ((ht (d := d) _).trans (Prod.ext rfl (ite_eq_right_iff.2 fun h => (z.down.2 h).symm))))⟩)
    fun {d l} f f' hf hf' e => by
      have e' := (hB (d := d) hf).symm.trans ((congrArg (fun z => z.down.1) e).trans
        (hB (d := d) hf'))
      refine Prod.ext (SegalGamma.hom_ext fun s => ?_) (Quiver.Hom.unop_inj (congrArg Prod.fst e'))
      induction s using Fin.cases with
      | zero => exact f.1.hom.map_point.trans f'.1.hom.map_point.symm
      | succ s =>
        obtain rfl : s = 0 := Subsingleton.elim (α := Fin 1) s 0
        exact congrArg Prod.snd e'
  have := Sub.isIso_ι_full (pointedCellDiagram.{0} B)
  refine ⟨Sub.lift ((Sub.preimage t (coneBoundary i)).ι ≫ t) (coneBoundary i) fun z => z.2, ?_⟩
  exact sq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (Sub.full _).ι)
    (by simp) (by simp) (by simp; rfl) (by simp; rfl)

variable {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {ι : B ⟶ A}
  {J : Type} {p : J → ((A.obj (1 : ℕ)).obj (op (morphismIndex N (i.val + 1)))) _⦋0⦌}
  {hp : ∀ j, (UnitPart.outOfUnit i (morphismIndex N (i.val + 1))).IsTrivialOn (p j)}
  {q : J → ((B.obj (1 : ℕ)).obj (op (morphismIndex N i.val))) _⦋0⦌}
  {hq : ∀ j, (UnitPart.looped i.val (morphismIndex N i.val)).IsTrivialOn (q j)}

/-- **Arrows out of the unit as boxes.**  Where arrows out of the unit are attached along their
targets, they are attached as boxes along their boundaries. -/
theorem areAttached_of_arrows (hC : IsTarget C) [Mono (Functor.uncurry.map ι)]
    (h₀ : ∀ (l : (Fin N → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ),
      Function.Surjective (((ι.app (0 : ℕ)).app l).app L))
    (h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j))
    (hc : IsCocartesianFor C (closedCellsMap i hq) (sigmaMap fun _ : J => targetCells i)
      (Functor.uncurry.map ι) (arrowCellsMap i hp)) :
    AreAttached C (Functor.uncurry.map ι)
      (part (loopedFaces (Set.Iic i) (morphismIndex N (i.val + 1)))).ι fun j =>
        CobordismLow.Slices.elementMap (F := Functor.uncurry.obj A)
          (d := topIndex (morphismIndex N (i.val + 1))) (p j) := by
  let P := UnitPart.outOfUnit i (morphismIndex N (i.val + 1))
  let r := Functor.uncurry.map ι
  let a j := P.cellNat (p j) (hp j)
  have ha : ∀ j, elementMap P.top ≫ a j = elementMap (F := Functor.uncurry.obj A)
      (d := topIndex (morphismIndex N (i.val + 1))) (p j) := fun j => by
    rw [CobordismGeneral.Slices.elementMap_comp]
    exact congrArg elementMap ((congrArg (fun t => (t.app _).app _ P.top)
      (UnitPart.cellNat_eq_cellHom (p j) (hp j)
        (UnitPart.mem_trivialCells_of_isTrivialOn (hp j)))).trans (UnitPart.cellHom_app_top _ _))
  have hw : ∀ j, (UnitPart.looped i.val _).cellNat (q j) (hq j) ≫ r = targetCells i ≫ a j :=
    fun j => congrArg (sigmaι j ≫ ·) (pairsDiagramSquare (hp := hp) (hq := hq) h)
  have hr : ∀ j {d : Index N} {l} (z : ((pointedCellDiagram.{0} P).obj d).obj l),
      (coneBoundary i).Mem z → (Sub.range r).Mem (((a j).app d).app l z) := by
    rintro j d l _ (⟨y, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨(((UnitPart.looped i.val _).cellNat (q j) (hq j)).app d).app l y, ?_⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hw j) d) l) y
    · exact mem_app_of_mem_app_id (s := Sub.range r) (basePart P ≫ a j) (h₀ _ _ _) b
  choose s hs using fun j => exists_comp_eq_of_mem_range r ((coneBoundary i).ι ≫ a j)
    fun z => hr j z.1 z.2
  obtain ⟨t, wt, ht⟩ := exists_isLocal_targetCells i
  have wt' := wt.trans (Category.comp_id _).symm
  have h₁ : AreAttached C r (coneBoundary i).ι a := by
    refine (areAttached_iff_of_isCocartesianFor hC wt' ((isCocartesianFor_iff_bottom
      (.of_isLocal ht hC) wt').2 (.of_isLocal (isLocal_of_isIso _) hC)) hs).2 ?_
    simp only [Category.id_comp]
    exact ⟨_, hw, hc⟩
  obtain ⟨p', sq⟩ := exists_isPushout_cone i
  exact (congrArg (AreAttached C r _) (funext ha)).mp
    ((areAttached_iff_of_isCocartesianFor hC sq.w (isCocartesianFor_of_isPushout hC sq) hs).1 h₁)

end CobordismSingularities

end
