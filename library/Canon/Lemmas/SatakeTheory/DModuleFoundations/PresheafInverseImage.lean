import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The presheaf inverse image of a presheaf of rings

For a continuous map `f : X ⟶ Y` a section over `U` of the presheaf inverse image `f⁻¹A` of a
presheaf of rings comes from a section of `A` over some open `V` with `U ⊆ f⁻¹V`. Ring homomorphisms
`A(V) → E` for all these `V`, compatible with restriction, are one ring homomorphism `f⁻¹A(U) → E`.

## Main results

* `SatakeTheory.exists_toInverseImage_eq`: every section comes from one on `Y`.
* `SatakeTheory.existsUnique_ringHom`: ring homomorphisms out of the sections over an open.
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace SatakeTheory

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (A : Y.Presheaf RingCat.{u})

/-- The presheaf inverse image of a presheaf of rings. -/
abbrev inverseImage : X.Presheaf RingCat.{u} :=
  (TopCat.Presheaf.pullback RingCat f).obj A

/-- A section over `V`, as one of the inverse image over an open inside `f⁻¹V`. -/
def toInverseImage {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) :
    A.obj (op V) →+* (inverseImage f A).obj (op U) :=
  (((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat f).unit.app A).app (op V) ≫
    (inverseImage f A).map (homOfLE h).op).hom

variable {f A}

/-- A section and its restriction on `Y` give the same section of the inverse image. -/
theorem toInverseImage_map {U : Opens X} {V V' : Opens Y} (hV : V' ≤ V)
    (h : U ≤ (Opens.map f).obj V') (a : A.obj (op V)) :
    toInverseImage f A h (A.map (homOfLE hV).op a) =
      toInverseImage f A (h.trans ((Opens.map f).map (homOfLE hV)).le) a := by
  have e := ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat f).unit.app A).naturality
    (homOfLE hV).op
  change (A.map (homOfLE hV).op ≫ _ ≫ (inverseImage f A).map (homOfLE h).op).hom a = _
  rw [reassoc_of% e]
  change (_ ≫ (inverseImage f A).map ((Opens.map f).map (homOfLE hV)).op ≫
    (inverseImage f A).map (homOfLE h).op).hom a = _
  rw [← Functor.map_comp]
  rfl

/-- Restriction on `X` of a section that comes from `Y`. -/
theorem map_toInverseImage {U U' : Opens X} {V : Opens Y} (hU : U' ≤ U)
    (h : U ≤ (Opens.map f).obj V) (a : A.obj (op V)) :
    (inverseImage f A).map (homOfLE hU).op (toInverseImage f A h a) =
      toInverseImage f A (hU.trans h) a := by
  change ((_ ≫ (inverseImage f A).map (homOfLE h).op) ≫ (inverseImage f A).map (homOfLE hU).op).hom
    a = _
  rw [Category.assoc, ← Functor.map_comp]
  rfl

section Pairs

variable {U : Opens X} {E : Type u} [Ring E]
  (γ : ∀ V : Opens Y, U ≤ (Opens.map f).obj V → (A.obj (op V) →+* E))

/-- A section over `V ⊇ f W` as one of the inverse image over `W`, with its value in `E` if `W`
contains `U`. -/
def sectionPair {W : Opens X} {V : Opens Y} (h : W ≤ (Opens.map f).obj V) :
    A.obj (op V) →+* (inverseImage f A).obj (op W) × (PLift (U ≤ W) → E) :=
  (toInverseImage f A h).prod (RingHom.pi fun hU => γ V (hU.down.trans h))

variable {γ} (hγ : ∀ (V V' : Opens Y) (hV : V' ≤ V) (h : U ≤ (Opens.map f).obj V')
  (a : A.obj (op V)), γ V' h (A.map (homOfLE hV).op a) =
    γ V (h.trans ((Opens.map f).map (homOfLE hV)).le) a)
include hγ

theorem sectionPair_map {W : Opens X} {V V' : Opens Y} (hV : V' ≤ V)
    (h : W ≤ (Opens.map f).obj V') (a : A.obj (op V)) :
    sectionPair γ h (A.map (homOfLE hV).op a) =
      sectionPair γ (h.trans ((Opens.map f).map (homOfLE hV)).le) a :=
  Prod.ext (toInverseImage_map hV h a) (funext fun hU => hγ V V' hV (hU.down.trans h) a)

/-- The pairs that come from a section on `Y`. -/
def pairs (W : Opens X) :
    Subring ((inverseImage f A).obj (op W) × (PLift (U ≤ W) → E)) where
  carrier := {p | ∃ (V : Opens Y) (h : W ≤ (Opens.map f).obj V) (a : A.obj (op V)),
    sectionPair γ h a = p}
  one_mem' := ⟨⊤, le_top, 1, map_one _⟩
  zero_mem' := ⟨⊤, le_top, 0, map_zero _⟩
  neg_mem' := fun ⟨V, h, a, ha⟩ => ⟨V, h, -a, (map_neg _ _).trans (congrArg _ ha)⟩
  add_mem' := fun ⟨V, h, a, ha⟩ ⟨V', h', a', ha'⟩ =>
    ⟨V ⊓ V', le_inf h h', A.map (homOfLE inf_le_left).op a + A.map (homOfLE inf_le_right).op a',
      (map_add _ _ _).trans (congrArg₂ (· + ·) ((sectionPair_map hγ inf_le_left _ a).trans ha)
        ((sectionPair_map hγ inf_le_right _ a').trans ha'))⟩
  mul_mem' := fun ⟨V, h, a, ha⟩ ⟨V', h', a', ha'⟩ =>
    ⟨V ⊓ V', le_inf h h', A.map (homOfLE inf_le_left).op a * A.map (homOfLE inf_le_right).op a',
      (map_mul _ _ _).trans (congrArg₂ (· * ·) ((sectionPair_map hγ inf_le_left _ a).trans ha)
        ((sectionPair_map hγ inf_le_right _ a').trans ha'))⟩

/-- Restriction of pairs. -/
def restrictPair {W W' : Opens X} (h : W' ≤ W) : pairs hγ W →+* pairs hγ W' where
  toFun p := ⟨((inverseImage f A).map (homOfLE h).op p.1.1, fun hU => p.1.2 ⟨hU.down.trans h⟩), by
    obtain ⟨_, V, hV, a, rfl⟩ := p
    exact ⟨V, h.trans hV, a, Prod.ext (map_toInverseImage h hV a).symm rfl⟩⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul _ _ _) rfl)
  map_zero' := Subtype.ext (Prod.ext (map_zero _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) rfl)

/-- The presheaf of pairs. -/
def pairPresheaf : X.Presheaf RingCat.{u} where
  obj W := RingCat.of (pairs hγ W.unop)
  map i := RingCat.ofHom (restrictPair hγ i.unop.le)
  map_id W := RingCat.hom_ext (RingHom.ext fun p => Subtype.ext (Prod.ext
    (congrArg (fun φ => φ.hom p.1.1) ((inverseImage f A).map_id W)) rfl))
  map_comp i j := RingCat.hom_ext (RingHom.ext fun p => Subtype.ext (Prod.ext
    (congrArg (fun φ => φ.hom p.1.1) ((inverseImage f A).map_comp i j)) rfl))

/-- The pair of a section on `Y`. -/
def toPairs : A ⟶ (TopCat.Presheaf.pushforward RingCat f).obj (pairPresheaf hγ) where
  app V := RingCat.ofHom ((sectionPair γ (le_refl ((Opens.map f).obj V.unop))).codRestrict
    (pairs hγ _) fun a => ⟨V.unop, le_rfl, a, rfl⟩)
  naturality _ _ i := RingCat.hom_ext (RingHom.ext fun a => Subtype.ext
    ((sectionPair_map hγ i.unop.le le_rfl a).trans (Prod.ext
      (map_toInverseImage ((Opens.map f).map i.unop).le le_rfl a).symm rfl)))

/-- The first component of a pair. -/
def pairFst : pairPresheaf hγ ⟶ inverseImage f A where
  app W := RingCat.ofHom ((RingHom.fst _ _).comp (pairs hγ W.unop).subtype)

/-- The pair of a section of the inverse image. -/
def pairOf : inverseImage f A ⟶ pairPresheaf hγ :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat f).homEquiv _ _).symm (toPairs hγ)

theorem pairOf_fst : pairOf hγ ≫ pairFst hγ = 𝟙 _ := by
  apply ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, pairOf, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
  refine NatTrans.ext (funext fun V => RingCat.hom_ext (RingHom.ext fun a => ?_))
  change ((inverseImage f A).map (𝟙 _)).hom _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem pairOf_toInverseImage {W : Opens X} {V : Opens Y} (h : W ≤ (Opens.map f).obj V)
    (a : A.obj (op V)) :
    (((pairOf hγ).app (op W)).hom (toInverseImage f A h a)).1 = sectionPair γ h a := by
  have e : (TopCat.Presheaf.pullbackPushforwardAdjunction RingCat f).unit.app A ≫
      (TopCat.Presheaf.pushforward RingCat f).map (pairOf hγ) = toPairs hγ :=
    (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have n := congrArg (fun φ => φ.hom (((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat
    f).unit.app A).app (op V) a)) ((pairOf hγ).naturality (homOfLE h).op)
  refine (congrArg Subtype.val n).trans ?_
  refine (congrArg (fun φ : A ⟶ (TopCat.Presheaf.pushforward RingCat f).obj
    (pairPresheaf hγ) => (restrictPair hγ h ((φ.app (op V)).hom a)).1) e).trans ?_
  exact Prod.ext (map_toInverseImage h le_rfl a) rfl

end Pairs

/-- Every section of the inverse image over `U` comes from one over some `V` with `U ⊆ f⁻¹V`. -/
theorem exists_toInverseImage_eq {U : Opens X} (b : (inverseImage f A).obj (op U)) :
    ∃ (V : Opens Y) (h : U ≤ (Opens.map f).obj V) (a : A.obj (op V)),
      toInverseImage f A h a = b := by
  have hγ : ∀ (V V' : Opens Y) (hV : V' ≤ V) (h : U ≤ (Opens.map f).obj V') (a : A.obj (op V)),
      (toInverseImage f A h) (A.map (homOfLE hV).op a) =
        toInverseImage f A (h.trans ((Opens.map f).map (homOfLE hV)).le) a :=
    fun V V' hV h a => toInverseImage_map hV h a
  obtain ⟨V, h, a, e⟩ := (((pairOf (γ := fun V h => toInverseImage f A h) hγ).app (op U)).hom b).2
  exact ⟨V, h, a, (congrArg Prod.fst e).trans
    (congrArg (fun φ => (φ.app (op U)).hom b) (pairOf_fst hγ))⟩

/-- Compatible ring homomorphisms out of the sections over the opens `V` with `U ⊆ f⁻¹V` are one
ring homomorphism out of the sections of the inverse image over `U`. -/
theorem existsUnique_ringHom {U : Opens X} {E : Type u} [Ring E]
    (γ : ∀ V : Opens Y, U ≤ (Opens.map f).obj V → (A.obj (op V) →+* E))
    (hγ : ∀ (V V' : Opens Y) (hV : V' ≤ V) (h : U ≤ (Opens.map f).obj V') (a : A.obj (op V)),
      γ V' h (A.map (homOfLE hV).op a) = γ V (h.trans ((Opens.map f).map (homOfLE hV)).le) a) :
    ∃! μ : (inverseImage f A).obj (op U) →+* E, ∀ (V : Opens Y) (h : U ≤ (Opens.map f).obj V)
      (a : A.obj (op V)), μ (toInverseImage f A h a) = γ V h a := by
  let μ : (inverseImage f A).obj (op U) →+* E :=
    (Pi.evalRingHom (fun _ : PLift (U ≤ U) => E) ⟨le_rfl⟩).comp ((RingHom.snd _ _).comp
      ((pairs hγ U).subtype.comp ((pairOf hγ).app (op U)).hom))
  have hμ : ∀ (V : Opens Y) (h : U ≤ (Opens.map f).obj V) (a : A.obj (op V)),
      μ (toInverseImage f A h a) = γ V h a := fun V h a =>
    congrArg (fun p => p.2 ⟨le_rfl⟩) (pairOf_toInverseImage hγ h a)
  refine ⟨μ, hμ, fun ν hν => RingHom.ext fun b => ?_⟩
  obtain ⟨V, h, a, rfl⟩ := exists_toInverseImage_eq b
  exact (hν V h a).trans (hμ V h a).symm

end SatakeTheory
