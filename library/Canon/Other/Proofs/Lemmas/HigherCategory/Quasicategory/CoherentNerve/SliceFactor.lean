import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Factor

/-!
# Factoring slices of coherent nerves over a vertex

Arrows to a vertex which can be cancelled cut out subcomplexes of the slice over it: the simplices
whose maps to the last vertex factor through the arrow. A simplex of the slice in the parts of an
increasing family of arrows fills, for every map to the triangle, a simplex which runs from the
simplex through the sources of the arrows to the vertex.

## Main definitions

* `Canon.coherentNerve.landing`
* `Canon.coherentNerve.fill`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m m' : SimplexCategoryᵒᵖ}

/-- An arrow to an object as one to an equal object. -/
def Sub.ofEq {B B' : C} (e : B = B') (D : Sub B) : Sub B' :=
  e ▸ D

theorem Sub.ofEq_heq {B B' : C} (e : B = B') (D : Sub B) : D.ofEq e ≍ D := by
  subst e
  rfl

theorem Sub.refl_heq {B B' : C} (e : B = B') : Sub.refl B ≍ Sub.refl B' := by
  subst e
  rfl

/-- A simplex assigns identities to the paths from a vertex to itself. -/
theorem map_self_eq_eId (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (x : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) (L : SimplexCategoryᵒᵖ)
    (p : (nerve (x ⟶ x)).obj L) :
    (σ.map x x).app L p = (eId SSet.{0} (objAt σ x)).app L PUnit.unit := by
  refine Eq.trans ?_ (congr_arg (fun F ↦ F.app L PUnit.unit) (σ.map_id x))
  have : Subsingleton (x ⟶ x) := ⟨fun p q ↦ SimplicialThickening.hom_ext _ _ _ _ fun t ↦
    ⟨fun h ↦ (le_antisymm (p.left_le _ h) (p.le_right _ h)) ▸ q.left,
      fun h ↦ (le_antisymm (q.left_le _ h) (q.le_right _ h)) ▸ p.left⟩⟩
  have : ∀ a b : x ⟶ x, Subsingleton (a ⟶ b) := fun _ _ ↦
    ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ ↦ rfl⟩
  exact congrArg ((σ.map x x).app L) (CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _)
    fun _ _ _ ↦ Subsingleton.helim
      (congrArg₂ (· ⟶ ·) (Subsingleton.elim _ _) (Subsingleton.elim _ _)) _ _)

variable (v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌))

/-- The object at a vertex. -/
abbrev point : C :=
  objAt v ⟨⟨0⟩⟩

variable {v}

/-- The last object of a simplex of the slice is that at the vertex. -/
theorem point_eq (x : (SSet.overVertex v).obj m)
    (w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))))
    (hw : w.as.down = Fin.last _) : point v = objAt x.1 w := by
  obtain ⟨⟨w⟩⟩ := w
  obtain rfl : w = Fin.last _ := hw
  exact (congrArg (fun s ↦ objAt s ⟨⟨0⟩⟩) x.2).symm

/-- The extension of a map by a last vertex sends no other vertex to the last one. -/
theorem extendLast_ne_last {a b : SimplexCategory} (f : a ⟶ b) {i : Fin (a.len + 1 + 1)}
    (hi : i ≠ Fin.last _) : (SSet.overVertex.extendLast f).toOrderHom i ≠ Fin.last _ := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
  rw [SSet.overVertex.extendLast_castSucc]
  exact (Fin.castSucc_lt_last _).ne

/-- The simplices of the slice whose maps to the last vertex factor through an arrow. -/
def landing (D : Sub (point v)) : (SSet.overVertex v).Subcomplex where
  obj m := {x | ∀ (z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))))
    (e : point v = objAt x.1 w) (_ : w.as.down = Fin.last _) (_ : z.as.down ≠ Fin.last _)
    (L : SimplexCategoryᵒᵖ)
    (p : (nerve (z ⟶ w)).obj L), ∃ ψ : (objAt x.1 z ⟶[SSet.{0}] (D.ofEq e).obj).obj L,
      compAt ψ (constAt (D.ofEq e).hom L) = (x.1.map z w).app L p}
  map {m m'} g x hx z w e hw hz L p := by
    let F := SimplicialThickening.functor (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap
    exact hx (F.obj z) (F.obj w) e ((congrArg (SSet.overVertex.extendLast g.unop).toOrderHom
      hw).trans (SSet.overVertex.extendLast_last g.unop)) (extendLast_ne_last g.unop hz) L
      ((F.map z w).app L p)

/-- Each arrow factors through the later ones. -/
def IsMonotone {n : ℕ} (D : Fin n → Sub (point v)) : Prop :=
  ∀ i j, i ≤ j → ∃ φ : ((D i).obj ⟶[SSet.{0}] (D j).obj).obj (op ⦋0⦌),
    compAt φ (D j).hom = (D i).hom

/-- The map of the triangle to the edge sending its last two vertices to the second one. -/
abbrev endsMap : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.σ 1

/-- A simplex of the slice with the last vertex in place of all vertices not over the first one
of the triangle. -/
noncomputable abbrev base (x : (SSet.overVertex v).obj m) (τ : m.unop ⟶ ⦋2⦌) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m :=
  (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
    (SSet.overVertex.collapseMap m.unop (τ ≫ endsMap)).op x.1

theorem endsMap_eq_zero_iff {a : Fin 3} : endsMap.toOrderHom a = 0 ↔ a = 0 := by
  fin_cases a <;> decide

theorem collapseMap_eq_last {τ : m.unop ⟶ ⦋2⦌} {i : Fin (m.unop.len + 1)}
    (h : τ.toOrderHom i ≠ 0) :
    (SSet.overVertex.collapseMap m.unop (τ ≫ endsMap)).toOrderHom i = Fin.last _ :=
  if_neg fun h' ↦ h (endsMap_eq_zero_iff.1 h')

/-- At the vertices over the middle of the triangle the given arrows, identities elsewhere. -/
noncomputable def corner (x : (SSet.overVertex v).obj m) (D : Fin (m.unop.len + 1) → Sub (point v))
    (τ : m.unop ⟶ ⦋2⦌) (i : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) :
    Sub (objAt (base x τ) i) :=
  if h : τ.toOrderHom i.as.down = 1 then
    (D i.as.down).ofEq (point_eq x
      ((SimplicialThickening.functor
        (SSet.overVertex.collapseMap m.unop (τ ≫ endsMap)).toOrderHom.uliftMap).obj i)
      (collapseMap_eq_last (h ▸ by decide)))
  else Sub.refl _

theorem corner_heq_of_eq (x : (SSet.overVertex v).obj m) (D : Fin (m.unop.len + 1) → Sub (point v))
    (τ : m.unop ⟶ ⦋2⦌) (i : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))))
    (h : τ.toOrderHom i.as.down = 1) : corner x D τ i ≍ D i.as.down :=
  (heq_of_eq (dif_pos h)).trans (Sub.ofEq_heq _ _)

theorem corner_of_ne (x : (SSet.overVertex v).obj m) (D : Fin (m.unop.len + 1) → Sub (point v))
    (τ : m.unop ⟶ ⦋2⦌) (i : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))))
    (h : τ.toOrderHom i.as.down ≠ 1) : corner x D τ i = Sub.refl _ :=
  dif_neg h

/-- Arrows with one factoring through the other factor the identities at a vertex. -/
theorem exists_lift_self (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    {a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))} (hab : a = b) {A : C}
    (ea : A = objAt σ a) (eb : A = objAt σ b) (D D' : Sub A)
    (hD : ∃ φ : (D.obj ⟶[SSet.{0}] D'.obj).obj (op ⦋0⦌), compAt φ D'.hom = D.hom)
    (L : SimplexCategoryᵒᵖ) (p : (nerve (a ⟶ b)).obj L) :
    ∃ ψ, compAt ψ (constAt (D'.ofEq eb).hom L) =
      compAt (constAt (D.ofEq ea).hom L) ((σ.map a b).app L p) := by
  subst hab ea
  obtain ⟨φ, hφ⟩ := hD
  refine ⟨constAt φ L, ?_⟩
  rw [map_self_eq_eId σ a L p]
  refine Eq.trans ?_ (coherentTriangle.comp_eId_apply _).symm
  exact (map_compAt _ φ D'.hom).symm.trans (congrArg (fun f ↦ constAt f L) hφ)

variable {x : (SSet.overVertex v).obj m} {D : Fin (m.unop.len + 1) → Sub (point v)}
  {τ : m.unop ⟶ ⦋2⦌}

/-- A simplex in the parts of an increasing family of arrows factors through them. -/
theorem lifts_corner (hD : IsMonotone D) (hx : ∀ i, x ∈ (landing (D i)).obj m) :
    Lifts (base x τ) (corner x D τ) := by
  intro a b L p
  let F := SimplicialThickening.functor
    (SSet.overVertex.collapseMap m.unop (τ ≫ endsMap)).toOrderHom.uliftMap
  have hab : a.as.down ≤ b.as.down := ULift.down_le.2
    (SimplicialThickening.Path.le (i := a.as) (j := b.as) (p.obj 0))
  by_cases hb : τ.toOrderHom b.as.down = 1
  · have eb : corner x D τ b = (D b.as.down).ofEq
        (point_eq x (F.obj b) (collapseMap_eq_last (hb ▸ by decide))) := dif_pos hb
    rw [eb]
    by_cases ha : τ.toOrderHom a.as.down = 1
    · have ea : corner x D τ a = (D a.as.down).ofEq
          (point_eq x (F.obj a) (collapseMap_eq_last (ha ▸ by decide))) := dif_pos ha
      rw [ea]
      exact exists_lift_self (σ := x.1) (congrArg (fun i ↦ (⟨⟨i⟩⟩ : SimplicialThickening _))
        ((collapseMap_eq_last (ha ▸ by decide)).trans
          (collapseMap_eq_last (hb ▸ by decide)).symm)) _ _ _ _ (hD _ _ hab) L
          ((F.map a b).app L p)
    · have ea : corner x D τ a = Sub.refl _ := dif_neg ha
      rw [ea]
      have ha0 : τ.toOrderHom a.as.down = 0 := by
        have h := τ.toOrderHom.monotone hab
        rw [hb] at h
        revert h ha
        generalize τ.toOrderHom a.as.down = c
        fin_cases c <;> decide
      have hne : (F.obj a).as.down ≠ Fin.last _ := by
        show (if endsMap.toOrderHom (τ.toOrderHom a.as.down) = 0 then _ else _) ≠ _
        rw [if_pos (endsMap_eq_zero_iff.2 ha0)]
        exact (Fin.castSucc_lt_last _).ne
      obtain ⟨ψ, hψ⟩ := hx b.as.down (F.obj a) (F.obj b) _
        (collapseMap_eq_last (hb ▸ by decide)) hne L ((F.map a b).app L p)
      refine ⟨ψ, hψ.trans ?_⟩
      exact ((congrArg (fun f ↦ compAt f _) (constAt_eId _ L)).trans
        (coherentTriangle.eId_comp_apply _)).symm
  · have eb : corner x D τ b = Sub.refl _ := dif_neg hb
    rw [eb]
    refine ⟨compAt (constAt (corner x D τ a).hom L) (((base x τ).map a b).app L p), ?_⟩
    exact (congrArg (compAt _) (constAt_eId _ L)).trans (coherentTriangle.comp_eId_apply _)

/-- The simplex which runs from a simplex of the slice through the sources of the arrows at the
middle to the vertex. -/
noncomputable def fill (x : (SSet.overVertex v).obj m) (D : Fin (m.unop.len + 1) → Sub (point v))
    (τ : m.unop ⟶ ⦋2⦌) (hD : IsMonotone D) (hx : ∀ i, x ∈ (landing (D i)).obj m) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m :=
  lift (base x τ) (corner x D τ) (lifts_corner hD hx)

theorem base_map (g : m ⟶ m') (x : (SSet.overVertex v).obj m) (τ : m.unop ⟶ ⦋2⦌) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g (base x τ) =
      base ((SSet.overVertex v).map g x) (g.unop ≫ τ) := by
  show _ = (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map _
    ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SSet.overVertex.extendLast g.unop).op x.1)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  refine congrArg (fun k ↦ (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map k x.1)
    (Quiver.Hom.unop_inj ?_)
  ext i : 3
  show (if endsMap.toOrderHom (τ.toOrderHom (g.unop.toOrderHom i)) = 0 then
      (g.unop.toOrderHom i).castSucc else Fin.last _) =
    (SSet.overVertex.extendLast g.unop).toOrderHom
      (if endsMap.toOrderHom (τ.toOrderHom (g.unop.toOrderHom i)) = 0 then i.castSucc
        else Fin.last _)
  split_ifs
  · exact (SSet.overVertex.extendLast_castSucc g.unop i).symm
  · exact (SSet.overVertex.extendLast_last g.unop).symm

/-- Restricting a filled simplex fills the restricted data. -/
theorem map_fill (g : m ⟶ m') (hD : IsMonotone D) (hx : ∀ i, x ∈ (landing (D i)).obj m)
    (hD' : IsMonotone (D ∘ g.unop.toOrderHom))
    (hx' : ∀ i, (SSet.overVertex v).map g x ∈ (landing (D (g.unop.toOrderHom i))).obj m') :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g (fill x D τ hD hx) =
      fill ((SSet.overVertex v).map g x) (D ∘ g.unop.toOrderHom) (g.unop ≫ τ) hD' hx' := by
  rw [fill, map_lift]
  refine lift_congr (base_map g x τ) (fun a ↦ ?_) _ _
  let a' := (SimplicialThickening.functor g.unop.toOrderHom.uliftMap).obj a
  show corner x D τ a' ≍ corner ((SSet.overVertex v).map g x) (D ∘ g.unop.toOrderHom)
    (g.unop ≫ τ) a
  by_cases h : τ.toOrderHom a'.as.down = 1
  · exact (corner_heq_of_eq x D τ a' h).trans
      (corner_heq_of_eq _ (D ∘ g.unop.toOrderHom) (g.unop ≫ τ) a h).symm
  · exact (heq_of_eq (corner_of_ne x D τ a' h)).trans
      ((Sub.refl_heq (congrArg (fun s ↦ objAt s a) (base_map g x τ))).trans
        (heq_of_eq (corner_of_ne _ _ (g.unop ≫ τ) a h)).symm)

end Canon.coherentNerve
