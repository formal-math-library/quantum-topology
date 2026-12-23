/-
Automorphisms of the group of a holed surface that preserve the holes with their framings.
-/
import Canon.Lemmas.StableMappingClass.Closing.Circles
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# Framed automorphisms of holed surface groups

A framed automorphism of `holedGroup g p` is an automorphism `φ` together with elements `w j`
such that `φ (c j) = (w j)⁻¹ · c j · w j` for the loops of all `p + 1` holes.  Their quotient by
the inner ones is the algebraic disc group; this file makes no comparison with mapping classes
of surfaces.  The groups are functorial in monotone maps of holes.

## Main definitions

* `StableMappingClass.Closing.framedAut g p`: the group of framed automorphisms.
* `StableMappingClass.Closing.framedMap θ`: the homomorphism of a monotone map of holes.
* `StableMappingClass.Closing.discGroup g p`: framed automorphisms modulo the inner ones.
* `StableMappingClass.Closing.discMap θ`: the homomorphism on the quotients.
-/

noncomputable section

namespace StableMappingClass.Closing

variable {g p q r : ℕ}

/-- Automorphisms act entrywise on tuples. -/
def tupleAut (g p : ℕ) : MulAut (holedGroup g p) →* MulAut (Fin (p + 1) → holedGroup g p) where
  toFun φ := MulEquiv.piCongrRight fun _ => φ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The entrywise action, evaluated. -/
@[simp]
theorem tupleAut_apply (φ : MulAut (holedGroup g p)) (w : Fin (p + 1) → holedGroup g p)
    (j : Fin (p + 1)) : tupleAut g p φ w j = φ (w j) := rfl

/-- Pairs of a tuple of conjugators and an automorphism. -/
abbrev FramedPair (g p : ℕ) : Type :=
  (Fin (p + 1) → holedGroup g p) ⋊[tupleAut g p] MulAut (holedGroup g p)

/-- The framed automorphisms: `φ` moves the loop of each hole by the given conjugator. -/
def framedAut (g p : ℕ) : Subgroup (FramedPair g p) where
  carrier := {s | ∀ j, s.right (circle g p j) = (s.left j)⁻¹ * circle g p j * s.left j}
  one_mem' j := by simp
  mul_mem' {s t} hs ht j := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Pi.mul_apply,
      tupleAut_apply, MulAut.mul_apply, ht j, map_mul, map_inv, hs j]
    group
  inv_mem' {s} hs j := by
    simp only [SemidirectProduct.inv_left, SemidirectProduct.inv_right, tupleAut_apply,
      Pi.inv_apply]
    apply s.right.injective
    simp only [MulAut.apply_inv_self, map_mul, map_inv, hs j]
    group

/-! ### Functoriality in the holes -/

/-- The values of the transported automorphism satisfy the relation. -/
theorem mapValues_relation (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p) :
    FreeGroup.lift (fun x => holedMap g θ (s.1.right (FreeGroup.of (Sum.inl x))))
        (Surface.surfaceRelator g) *
      (List.ofFn fun j =>
        (holedMap g θ (s.1.left (θ j)))⁻¹ * circle g q j * holedMap g θ (s.1.left (θ j))).prod =
      1 := by
  have h := map_relation ((holedMap g θ).comp s.1.right.toMonoidHom)
  convert h using 2
  · rfl
  rw [← prod_fibreProd θ]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, s.2 i, map_mul, map_mul, map_inv,
    holedMap_circle]
  have e := map_fibreProd (MulAut.conj (holedMap g θ (s.1.left i))⁻¹) θ (circle g q) i
  simp only [MulAut.conj_apply, inv_inv] at e
  rw [e]
  exact fibreProd_congr fun j hj => by rw [hj]

/-- The endomorphism transported along a monotone map of holes. -/
def transportEnd (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p) :
    holedGroup g q →* holedGroup g q :=
  liftHom (fun x => holedMap g θ (s.1.right (FreeGroup.of (Sum.inl x)))) fun j =>
    (holedMap g θ (s.1.left (θ j)))⁻¹ * circle g q j * holedMap g θ (s.1.left (θ j))

/-- The transported endomorphism moves every loop by the transported conjugator. -/
theorem transportEnd_circle (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p)
    (j : Fin (q + 1)) :
    transportEnd θ s (circle g q j) =
      (holedMap g θ (s.1.left (θ j)))⁻¹ * circle g q j * holedMap g θ (s.1.left (θ j)) :=
  liftHom_circle _ _ (mapValues_relation θ s) j

/-- The transported endomorphism intertwines. -/
theorem transportEnd_holedMap (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p)
    (x : holedGroup g p) :
    transportEnd θ s (holedMap g θ x) = holedMap g θ (s.1.right x) := by
  have h : (transportEnd θ s).comp (holedMap g θ) =
      (holedMap g θ).comp s.1.right.toMonoidHom := by
    refine holedGroup_hom_ext (fun y => ?_) fun i => ?_
    · simp [transportEnd]
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, s.2 i,
        holedMap_circle, map_fibreProd, map_mul, map_mul, map_inv, holedMap_circle]
      have e := map_fibreProd (MulAut.conj (holedMap g θ (s.1.left i))⁻¹) θ (circle g q) i
      simp only [MulAut.conj_apply, inv_inv] at e
      rw [e]
      exact fibreProd_congr fun j hj => by rw [transportEnd_circle, hj]
  exact congrArg (fun f : holedGroup g p →* holedGroup g q => f x) h

/-- Transport of a product. -/
theorem transportEnd_mul (θ : Fin (q + 1) →o Fin (p + 1)) (s t : framedAut g p) :
    transportEnd θ (s * t) = (transportEnd θ s).comp (transportEnd θ t) := by
  refine holedGroup_hom_ext (fun y => ?_) fun j => ?_
  · rw [MonoidHom.comp_apply, transportEnd, liftHom_handle]
    conv_rhs => rw [transportEnd, transportEnd, liftHom_handle, ← transportEnd,
      transportEnd_holedMap]
    rfl
  · simp only [MonoidHom.comp_apply, transportEnd_circle, map_mul, map_inv, transportEnd_holedMap,
      Subgroup.coe_mul, SemidirectProduct.mul_left, Pi.mul_apply, tupleAut_apply]
    group

/-- Transport of the identity. -/
theorem transportEnd_one (θ : Fin (q + 1) →o Fin (p + 1)) :
    transportEnd θ (1 : framedAut g p) = MonoidHom.id _ := by
  refine holedGroup_hom_ext (fun y => ?_) fun j => ?_
  · simp [transportEnd]
  · simp [transportEnd_circle]

/-- The transported automorphism. -/
def transportAut (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p) :
    MulAut (holedGroup g q) :=
  (transportEnd θ s).toMulEquiv (transportEnd θ s⁻¹)
    (by rw [← transportEnd_mul, inv_mul_cancel, transportEnd_one])
    (by rw [← transportEnd_mul, mul_inv_cancel, transportEnd_one])

/-- The transported pair. -/
def transportPair (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p) : framedAut g q :=
  ⟨⟨fun j => holedMap g θ (s.1.left (θ j)), transportAut θ s⟩, fun j => transportEnd_circle θ s j⟩

/-- The homomorphism of framed automorphisms of a monotone map of holes. -/
def framedMap (g : ℕ) (θ : Fin (q + 1) →o Fin (p + 1)) : framedAut g p →* framedAut g q :=
  MonoidHom.mk' (transportPair θ) fun s t => by
    refine Subtype.ext (SemidirectProduct.ext ?_ (MulEquiv.ext fun x => ?_))
    · funext j
      change holedMap g θ ((s * t).1.left (θ j)) =
        holedMap g θ (s.1.left (θ j)) * transportEnd θ s (holedMap g θ (t.1.left (θ j)))
      rw [transportEnd_holedMap, ← map_mul]
      rfl
    · exact congrArg (fun f : holedGroup g q →* holedGroup g q => f x) (transportEnd_mul θ s t)

/-- The conjugators of a transported pair. -/
@[simp]
theorem framedMap_left (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p) (j : Fin (q + 1)) :
    (framedMap g θ s).1.left j = holedMap g θ (s.1.left (θ j)) := rfl

/-- The automorphism of a transported pair. -/
@[simp]
theorem framedMap_right (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p)
    (x : holedGroup g q) : (framedMap g θ s).1.right x = transportEnd θ s x := rfl

/-- A framed automorphism is determined by the conjugators and the values on the handles. -/
theorem framedAut_ext {s t : framedAut g p} (h : ∀ j, s.1.left j = t.1.left j)
    (h' : ∀ x, s.1.right (FreeGroup.of (Sum.inl x)) = t.1.right (FreeGroup.of (Sum.inl x))) :
    s = t := by
  refine Subtype.ext (SemidirectProduct.ext (funext h) (MulEquiv.toMonoidHom_injective ?_))
  exact holedGroup_hom_ext h' fun j => by
    simp only [MulEquiv.coe_toMonoidHom, s.2 j, t.2 j, h j]

/-- The identity of the holes gives the identity. -/
theorem framedMap_id : framedMap g (OrderHom.id : Fin (p + 1) →o Fin (p + 1)) = MonoidHom.id _ :=
  MonoidHom.ext fun s => framedAut_ext (fun j => by simp [holedMap_id]) fun x => by
    simp [transportEnd, holedMap_id]

/-- `framedMap` is functorial. -/
theorem framedMap_comp (θ : Fin (q + 1) →o Fin (p + 1)) (η : Fin (r + 1) →o Fin (q + 1)) :
    (framedMap g η).comp (framedMap g θ) = framedMap g (θ.comp η) :=
  MonoidHom.ext fun s => framedAut_ext (fun j => by simp [holedMap_holedMap]) fun x => by
    simp [transportEnd, holedMap_holedMap]

/-! ### Inner pairs and the quotient -/

/-- The inner framed automorphism of an element. -/
def innerPair (g p : ℕ) : holedGroup g p →* framedAut g p :=
  MonoidHom.mk'
    (fun x => ⟨⟨fun _ => x⁻¹, MulAut.conj x⟩, fun j => by simp [MulAut.conj_apply]⟩)
    fun x y => by
      refine Subtype.ext (SemidirectProduct.ext (funext fun j => ?_) (map_mul _ x y))
      simp [MulAut.conj_apply]
      group

/-- The conjugators of an inner pair. -/
@[simp]
theorem innerPair_left (x : holedGroup g p) (j : Fin (p + 1)) :
    (innerPair g p x).1.left j = x⁻¹ := rfl

/-- The automorphism of an inner pair. -/
@[simp]
theorem innerPair_right (x y : holedGroup g p) :
    (innerPair g p x).1.right y = x * y * x⁻¹ := rfl

/-- The inner pairs form a normal subgroup. -/
instance : (innerPair g p).range.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ s
    refine ⟨s.1.right x, eq_mul_inv_of_mul_eq ?_⟩
    refine Subtype.ext (SemidirectProduct.ext (funext fun j => ?_) (MulEquiv.ext fun y => ?_))
    · simp
      group
    · simp [MulAut.mul_apply]

/-- The model of the mapping class group of the surface of genus `g` with `p + 1` holes. -/
abbrev discGroup (g p : ℕ) : Type := framedAut g p ⧸ (innerPair g p).range

/-- Transporting an inner pair gives an inner pair. -/
theorem framedMap_innerPair (θ : Fin (q + 1) →o Fin (p + 1)) (x : holedGroup g p) :
    framedMap g θ (innerPair g p x) = innerPair g q (holedMap g θ x) :=
  framedAut_ext (fun j => by simp) fun y => by simp [transportEnd]

/-- The homomorphism of the models of a monotone map of holes. -/
def discMap (g : ℕ) (θ : Fin (q + 1) →o Fin (p + 1)) : discGroup g p →* discGroup g q :=
  QuotientGroup.map _ _ (framedMap g θ) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (framedMap_innerPair θ x).symm⟩

/-- The value on a class. -/
@[simp]
theorem discMap_mk (θ : Fin (q + 1) →o Fin (p + 1)) (s : framedAut g p) :
    discMap g θ (QuotientGroup.mk s) = QuotientGroup.mk (framedMap g θ s) := rfl

/-- The identity of the holes gives the identity. -/
theorem discMap_id : discMap g (OrderHom.id : Fin (p + 1) →o Fin (p + 1)) = MonoidHom.id _ :=
  QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun s => by simp [framedMap_id]

/-- `discMap` is functorial. -/
theorem discMap_comp (θ : Fin (q + 1) →o Fin (p + 1)) (η : Fin (r + 1) →o Fin (q + 1)) :
    (discMap g η).comp (discMap g θ) = discMap g (θ.comp η) :=
  QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun s => by simp [← framedMap_comp]

end StableMappingClass.Closing
