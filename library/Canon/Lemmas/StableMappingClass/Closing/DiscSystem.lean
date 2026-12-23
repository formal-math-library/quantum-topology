/-
The capping system of the models of holed surface mapping class groups.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.PeakReduction
import Canon.Lemmas.StableMappingClass.Closing.DiscGroup
import Canon.Lemmas.StableMappingClass.Closing.System
import Canon.Lemmas.Surface.SurfaceGroupInvolved.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# The capping system of the disc groups

Filling a hole, doubling a hole and keeping holes are monotone maps of holes, so the groups
`discGroup g p` form a capping system over the group of outer automorphisms of the closed surface
group that come from the surface with one hole.

## Main definitions

* `StableMappingClass.Closing.closeHom g p`: the map to the closed surface group.
* `StableMappingClass.Closing.discOut g p`: the action on the closed surface group up to
  conjugation.
* `StableMappingClass.Closing.discSystem g`: the capping system.
-/

noncomputable section

namespace StableMappingClass.Closing

variable {g p q : ℕ}

/-! ### The action on the closed surface group -/

/-- Filling all holes. -/
def closeHom (g p : ℕ) : holedGroup g p →* Surface.surfaceGroup g :=
  liftHom (fun x => PresentedGroup.of x) fun _ => 1

/-- The values of `closeHom` satisfy the relation. -/
theorem lift_of_surfaceRelator (g : ℕ) :
    FreeGroup.lift (PresentedGroup.of (rels := {Surface.surfaceRelator g}))
      (Surface.surfaceRelator g) = 1 := by
  rw [Surface.surfaceGroup.lift_surfaceRelator]
  exact Surface.surfaceGroup.prod_handles

/-- Filling kills every loop of a hole. -/
@[simp]
theorem closeHom_circle (j : Fin (p + 1)) : closeHom g p (circle g p j) = 1 :=
  liftHom_circle _ _ (by simp [lift_of_surfaceRelator]) j

/-- Filling keeps the handles. -/
@[simp]
theorem closeHom_handle (x : Fin g ⊕ Fin g) :
    closeHom g p (FreeGroup.of (Sum.inl x)) = PresentedGroup.of x :=
  liftHom_handle _ _ x

/-- Filling is natural in the holes. -/
theorem closeHom_holedMap (θ : Fin (q + 1) →o Fin (p + 1)) (y : holedGroup g p) :
    closeHom g q (holedMap g θ y) = closeHom g p y := by
  refine congrArg (fun f : holedGroup g p →* Surface.surfaceGroup g => f y)
    (?_ : (closeHom g q).comp (holedMap g θ) = closeHom g p)
  refine holedGroup_hom_ext (fun x => by simp) fun i => ?_
  rw [MonoidHom.comp_apply, holedMap_circle, map_fibreProd, closeHom_circle]
  exact List.prod_eq_one fun z hz => (List.mem_map.1 hz).elim fun _ h =>
    h.2.symm.trans (closeHom_circle _)

/-- The endomorphism of the closed surface group of a framed automorphism. -/
def closeEnd (s : framedAut g p) : Surface.surfaceGroup g →* Surface.surfaceGroup g :=
  PresentedGroup.toGroup (f := fun x => closeHom g p (s.1.right (FreeGroup.of (Sum.inl x))))
    fun r hr => by
      have h := map_relation ((closeHom g p).comp s.1.right.toMonoidHom)
      rw [List.prod_eq_one fun z hz => ?_, mul_one] at h
      · rw [Set.mem_singleton_iff.1 hr]
        exact h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
      simp [s.2 j]

/-- The induced endomorphism intertwines. -/
theorem closeEnd_closeHom (s : framedAut g p) (y : holedGroup g p) :
    closeEnd s (closeHom g p y) = closeHom g p (s.1.right y) := by
  refine congrArg (fun f : holedGroup g p →* Surface.surfaceGroup g => f y)
    (?_ : (closeEnd s).comp (closeHom g p) = (closeHom g p).comp s.1.right.toMonoidHom)
  exact holedGroup_hom_ext (fun x => by simp [closeEnd]) fun j => by simp [s.2 j]

/-- The induced endomorphism of a product. -/
theorem closeEnd_mul (s t : framedAut g p) : closeEnd (s * t) = (closeEnd s).comp (closeEnd t) :=
  PresentedGroup.ext fun x => by
    rw [MonoidHom.comp_apply, ← closeHom_handle (p := p) x, closeEnd_closeHom,
      closeEnd_closeHom, closeEnd_closeHom]
    rfl

/-- The induced endomorphism of the identity. -/
theorem closeEnd_one : closeEnd (1 : framedAut g p) = MonoidHom.id _ :=
  PresentedGroup.ext fun x => by
    rw [MonoidHom.id_apply, ← closeHom_handle (p := p) x, closeEnd_closeHom]
    rfl

/-- The induced automorphism of the closed surface group. -/
def closeAut (g p : ℕ) : framedAut g p →* MulAut (Surface.surfaceGroup g) :=
  MonoidHom.mk'
    (fun s => (closeEnd s).toMulEquiv (closeEnd s⁻¹)
      (by rw [← closeEnd_mul, inv_mul_cancel, closeEnd_one])
      (by rw [← closeEnd_mul, mul_inv_cancel, closeEnd_one]))
    fun s t => MulEquiv.ext fun x =>
      congrArg (fun f : Surface.surfaceGroup g →* Surface.surfaceGroup g => f x) (closeEnd_mul s t)

/-- The induced automorphism as a map. -/
@[simp]
theorem closeAut_apply (s : framedAut g p) (x : Surface.surfaceGroup g) :
    closeAut g p s x = closeEnd s x := rfl

/-- The automorphisms of the closed surface group up to conjugation. -/
abbrev SurfaceOut (g : ℕ) : Type :=
  MulAut (Surface.surfaceGroup g) ⧸
    (MulAut.conj : Surface.surfaceGroup g →* MulAut (Surface.surfaceGroup g)).range

/-- The action of a disc group on the closed surface group, up to conjugation. -/
def discOut (g p : ℕ) : discGroup g p →* SurfaceOut g :=
  QuotientGroup.map _ _ (closeAut g p) <| by
    rintro _ ⟨x, rfl⟩
    refine ⟨closeHom g p x, MulEquiv.toMonoidHom_injective (PresentedGroup.ext fun y => ?_)⟩
    simp only [MulEquiv.coe_toMonoidHom, closeAut_apply, MulAut.conj_apply]
    rw [← closeHom_handle (p := p) y, closeEnd_closeHom]
    simp

/-- The action is natural in the holes. -/
theorem discOut_discMap (θ : Fin (q + 1) →o Fin (p + 1)) :
    (discOut g q).comp (discMap g θ) = discOut g p :=
  QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun s => by
    refine congrArg QuotientGroup.mk
      (MulEquiv.toMonoidHom_injective (PresentedGroup.ext fun y => ?_))
    simp only [MulEquiv.coe_toMonoidHom, closeAut_apply]
    conv_lhs => rw [← closeHom_handle (p := q) y, closeEnd_closeHom, framedMap_right,
      transportEnd, liftHom_handle, closeHom_holedMap]
    rw [← closeHom_handle (p := p) y, closeEnd_closeHom]

/-! ### The maps of holes -/

/-- Omitting the hole `i`. -/
def skipMap (p : ℕ) (i : Fin (p + 2)) : Fin (p + 1) →o Fin (p + 2) :=
  ⟨i.succAbove, (Fin.strictMono_succAbove i).monotone⟩

/-- Doubling the hole `i`. -/
def doubleMap (p : ℕ) (i : Fin (p + 1)) : Fin (p + 2) →o Fin (p + 1) :=
  ⟨i.predAbove, Fin.predAbove_right_monotone i⟩

/-- The values of omitting a hole. -/
theorem skipMap_val (i : Fin (p + 2)) (x : Fin (p + 1)) :
    (skipMap p i x : ℕ) = if (x : ℕ) < i then (x : ℕ) else x + 1 := by
  simp only [skipMap, OrderHom.coe_mk, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- The values of doubling a hole. -/
theorem doubleMap_val (i : Fin (p + 1)) (x : Fin (p + 2)) :
    (doubleMap p i x : ℕ) = if (i : ℕ) < x then (x : ℕ) - 1 else x := by
  simp only [doubleMap, OrderHom.coe_mk, Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- Keeping the hole `k`. -/
def keepMap (p : ℕ) (k : Fin (p + 1)) : Fin 1 →o Fin (p + 1) :=
  ⟨fun _ => k, monotone_const⟩

/-- Keeping the hole `k` and the last one. -/
def keepLastMap (p : ℕ) (k : Fin (p + 1)) : Fin (1 + 1) →o Fin (p + 2) :=
  ⟨fun x => if x = 0 then k.castSucc else Fin.last (p + 1), fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.le_last]⟩

/-- The values of keeping a hole and the last one. -/
theorem keepLastMap_val (k : Fin (p + 1)) (x : Fin (1 + 1)) :
    (keepLastMap p k x : ℕ) = if (x : ℕ) = 0 then (k : ℕ) else p + 1 := by
  fin_cases x <;> simp [keepLastMap, DFunLike.coe]

/-- The outer automorphisms coming from the surface with one hole. -/
abbrev closedGroup (g : ℕ) : Subgroup (SurfaceOut g) := (discOut g 0).range

/-- The action on the closed surface group lands in the image of the surface with one hole. -/
theorem discOut_mem (x : discGroup g p) : discOut g p x ∈ closedGroup g :=
  ⟨discMap g (keepMap p 0) x,
    congrArg (fun f : discGroup g p →* SurfaceOut g => f x) (discOut_discMap (keepMap p 0))⟩

/-- Maps of disc groups of two composed maps of holes agree when the composites agree. -/
theorem discMap_comp_eq {a b c d : ℕ} {θ : Fin (b + 1) →o Fin (a + 1)}
    {η : Fin (c + 1) →o Fin (b + 1)} {θ' : Fin (d + 1) →o Fin (a + 1)}
    {η' : Fin (c + 1) →o Fin (d + 1)} (h : ∀ x, θ (η x) = θ' (η' x)) :
    (discMap g η).comp (discMap g θ) = (discMap g η').comp (discMap g θ') := by
  rw [discMap_comp, discMap_comp]
  exact congrArg _ (OrderHom.ext _ _ (funext h))

/-- A composite of maps of disc groups is the map of the composite. -/
theorem discMap_comp_map {a b c : ℕ} {θ : Fin (b + 1) →o Fin (a + 1)}
    {η : Fin (c + 1) →o Fin (b + 1)} {μ : Fin (c + 1) →o Fin (a + 1)}
    (h : ∀ x, θ (η x) = μ x) : (discMap g η).comp (discMap g θ) = discMap g μ := by
  rw [discMap_comp]
  exact congrArg _ (OrderHom.ext _ _ (funext h))

/-- A composite of maps of disc groups whose maps of holes compose to the identity. -/
theorem discMap_comp_id {a b : ℕ} {θ : Fin (b + 1) →o Fin (a + 1)}
    {η : Fin (a + 1) →o Fin (b + 1)} (h : ∀ x, θ (η x) = x) :
    (discMap g η).comp (discMap g θ) = MonoidHom.id _ :=
  (discMap_comp_map (μ := OrderHom.id) h).trans discMap_id

/-- **The disc groups form a capping system** over the closed group. -/
def discSystem (g : ℕ) : CappingSystem (closedGroup g) where
  G p := discGroup g p
  π p := (discOut g p).codRestrict _ discOut_mem
  face p i := discMap g (skipMap p i)
  deg p i := discMap g (doubleMap p i)
  keep p k := discMap g (keepMap p k)
  keepLast p k := discMap g (keepLastMap p k)
  π_face p i := MonoidHom.ext fun x => Subtype.ext
    (congrArg (fun f : discGroup g (p + 1) →* SurfaceOut g => f x) (discOut_discMap (skipMap p i)))
  π_deg p i := MonoidHom.ext fun x => Subtype.ext
    (congrArg (fun f : discGroup g p →* SurfaceOut g => f x) (discOut_discMap (doubleMap p i)))
  π_keep p k := MonoidHom.ext fun x => Subtype.ext
    (congrArg (fun f : discGroup g p →* SurfaceOut g => f x) (discOut_discMap (keepMap p k)))
  face_face p i j h := discMap_comp_eq fun x => by
    simp only [Fin.ext_iff, skipMap_val, Fin.val_succ, Fin.val_castSucc, Fin.le_def] at *
    split_ifs <;> omega
  face_deg_lt p i j h := discMap_comp_eq fun x => by
    simp only [Fin.ext_iff, skipMap_val, doubleMap_val, Fin.val_succ, Fin.val_castSucc,
      Fin.le_def] at *
    split_ifs <;> omega
  face_deg_self p j := discMap_comp_id fun x => by
    simp only [Fin.ext_iff, skipMap_val, doubleMap_val, Fin.val_castSucc]
    split_ifs <;> omega
  face_deg_succ p j := discMap_comp_id fun x => by
    simp only [Fin.ext_iff, skipMap_val, doubleMap_val, Fin.val_succ]
    split_ifs <;> omega
  face_deg_gt p i j h := discMap_comp_eq fun x => by
    simp only [Fin.ext_iff, skipMap_val, doubleMap_val, Fin.val_succ, Fin.val_castSucc,
      Fin.lt_def] at *
    split_ifs <;> omega
  keep_zero := (congrArg _ (OrderHom.ext _ _ (funext fun x =>
      Fin.ext (by have := x.isLt; simp [keepMap])))).trans
    discMap_id
  keep_face p i k := discMap_comp_map fun x => rfl
  keep_deg p i := discMap_comp_map fun x => by
    simp only [Fin.ext_iff, keepMap, OrderHom.coe_mk, doubleMap_val, Fin.val_castSucc]
    split_ifs <;> omega
  keepLast_face p i k := discMap_comp_map fun x => by
    simp only [Fin.ext_iff, keepLastMap_val, skipMap_val, Fin.val_castSucc,
      show i.succAbove k = skipMap p i k from rfl]
    split_ifs <;> omega
  face_one_keepLast p k := discMap_comp_eq fun x => by
    obtain rfl := Fin.fin_one_eq_zero x
    simpa [Fin.ext_iff, keepMap, keepLastMap_val, skipMap_val] using Nat.le_of_lt_succ k.isLt
  face_zero_keepLast p k := discMap_comp_map fun x => by
    obtain rfl := Fin.fin_one_eq_zero x
    simp [Fin.ext_iff, keepMap, keepLastMap_val, skipMap_val]

end StableMappingClass.Closing
