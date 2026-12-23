import Canon.Other.Proofs.Lemmas.Algebra.BalancedTensor.Induced
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The parts of induced and restricted modules

Let `f : B → A` be a map of algebras and `e` an element of `A` that commutes with the image of `B`.
The part of an induced module fixed by right multiplication with `e`, and the part of a restricted
module fixed by `e`, are the modules of a refined induction and restriction. For an idempotent `e`
there are a unit and a counit between them, and for `g : A → C` an element `z` of `C` that commutes
with the image of `B` gives a map between two inductions in a row.

## Main definitions

* `Canon.InductionPart.inducedObj`, `Canon.InductionPart.restrictedObj`: the parts.
* `Canon.InductionPart.unitMap`, `Canon.InductionPart.counitLift`: the unit and the counit.
* `Canon.InductionPart.crossLift`: the map of two inductions in a row.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.InductionPart

universe u w

variable {k : Type u} [CommRing k] {B A C : Type w} [Ring B] [Algebra k B] [Ring A] [Algebra k A]
  [Ring C] [Algebra k C] (f : B →ₐ[k] A) {N N' : ModuleCat.{w} B}

/-- The induced module. -/
abbrev induced (N : ModuleCat.{w} B) : ModuleCat.{w} A :=
  ModuleCat.of _ (BalancedTensor.Induced f (Algebra.lsmul k k N))

variable (N) in
/-- The pure tensors of `induced`. -/
def tmul : A →+ N →+ induced f N :=
  BalancedTensor.Induced.tmul _ _

variable {f}

lemma smul_tmul (r u : A) (x : N) : r • tmul f N u x = tmul f N (r * u) x :=
  BalancedTensor.Induced.smul_tmul r u x

lemma tmul_mul (u : A) (b : B) (x : N) : tmul f N (u * f b) x = tmul f N u (b • x) :=
  BalancedTensor.Induced.tmul_mul u b x

lemma induced_induction {motive : induced f N → Prop} (p : induced f N) (zero : motive 0)
    (pure : ∀ u x, motive (tmul f N u x))
    (add : ∀ p q, motive p → motive q → motive (p + q)) : motive p :=
  BalancedTensor.Induced.induction p zero pure add

/-- The map out of an induced module given by a map of the module. -/
def lift {V : ModuleCat.{w} A} (h : N →+ V) (hb : ∀ b x, h (b • x) = f b • h x) :
    induced f N →ₗ[A] V :=
  BalancedTensor.Induced.lift (RingHom.id A) h hb

@[simp] lemma lift_tmul {V : ModuleCat.{w} A} (h : N →+ V)
    (hb : ∀ b x, h (b • x) = f b • h x) (u : A) (x : N) :
    lift h hb (tmul f N u x) = u • h x :=
  BalancedTensor.Induced.lift_tmul h hb u x

variable (N) in
/-- Right multiplication by an element that commutes with the image of `B`. -/
def mulRight (z : A) (hz : ∀ b, Commute (f b) z) : induced f N →ₗ[A] induced f N :=
  lift (tmul f N z) fun b x => by rw [smul_tmul, (hz b).eq, tmul_mul]

@[simp] lemma mulRight_tmul (z : A) (hz : ∀ b, Commute (f b) z) (u : A) (x : N) :
    mulRight N z hz (tmul f N u x) = tmul f N (u * z) x := by
  rw [mulRight, lift_tmul, smul_tmul]

/-- Induced modules are functorial. -/
def inducedMap (h : N ⟶ N') : induced f N →ₗ[A] induced f N' :=
  lift ((tmul f N' 1).comp h.hom.toAddMonoidHom) fun b x => by
    show tmul f N' 1 (h.hom (b • x)) = f b • tmul f N' 1 (h.hom x)
    rw [smul_tmul, mul_one, h.hom.map_smul, ← tmul_mul, one_mul]

@[simp] lemma inducedMap_tmul (h : N ⟶ N') (u : A) (x : N) :
    inducedMap (f := f) h (tmul f N u x) = tmul f N' u (h.hom x) := by
  rw [inducedMap, lift_tmul]
  show u • tmul f N' 1 (h.hom x) = _
  rw [smul_tmul, mul_one]

/-- Maps of modules commute with right multiplications. -/
lemma inducedMap_mulRight (h : N ⟶ N') (z : A) (hz : ∀ b, Commute (f b) z) (p : induced f N) :
    inducedMap h (mulRight N z hz p) = mulRight N' z hz (inducedMap h p) := by
  induction p using induced_induction with
  | zero => simp
  | pure u x => rw [mulRight_tmul, inducedMap_tmul, inducedMap_tmul, mulRight_tmul]
  | add s t hs ht => simp only [map_add, hs, ht]

variable {e : A} (he : ∀ b, Commute (f b) e)

variable (N) in
/-- The part of an induced module fixed by right multiplication with `e`. -/
def inducedPart : Submodule A (induced f N) :=
  LinearMap.eqLocus (mulRight N e he) LinearMap.id

lemma mem_inducedPart {p : induced f N} : p ∈ inducedPart N he ↔ mulRight N e he p = p :=
  Iff.rfl

variable (N) in
lemma tmul_mem_inducedPart (u : A) (hu : u * e = u) (x : N) :
    tmul f N u x ∈ inducedPart N he := by
  rw [mem_inducedPart, mulRight_tmul, hu]

variable (N) in
/-- The induced part, as an object. -/
abbrev inducedObj : ModuleCat.{w} A := ModuleCat.of _ (inducedPart N he)

/-- The induced part is functorial. -/
def inducedPartMap (h : N ⟶ N') : inducedObj N he ⟶ inducedObj N' he :=
  ModuleCat.ofHom <| (inducedMap h).restrict fun p hp => by
    rw [mem_inducedPart] at hp ⊢
    rw [← inducedMap_mulRight, hp]

@[simp] lemma coe_inducedPartMap (h : N ⟶ N') (p : inducedPart N he) :
    ((inducedPartMap he h).hom p).1 = inducedMap h p.1 :=
  rfl

lemma inducedPartMap_id : inducedPartMap he (𝟙 N) = 𝟙 (inducedObj N he) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => Subtype.ext ?_)
  show inducedMap (𝟙 N) p.1 = p.1
  induction p.1 using induced_induction with
  | zero => simp
  | pure u x => rw [inducedMap_tmul]; rfl
  | add s t hs ht => simp only [map_add, hs, ht]

lemma inducedPartMap_comp {N'' : ModuleCat.{w} B} (h : N ⟶ N') (h' : N' ⟶ N'') :
    inducedPartMap he (h ≫ h') = inducedPartMap he h ≫ inducedPartMap he h' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => Subtype.ext ?_)
  show inducedMap (h ≫ h') p.1 = inducedMap h' (inducedMap h p.1)
  induction p.1 using induced_induction with
  | zero => simp
  | pure u x => rw [inducedMap_tmul, inducedMap_tmul, inducedMap_tmul]; rfl
  | add s t hs ht => simp only [map_add, hs, ht]

lemma inducedPartMap_add (h h' : N ⟶ N') :
    inducedPartMap he (h + h') = inducedPartMap he h + inducedPartMap he h' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => Subtype.ext ?_)
  show inducedMap (h + h') p.1 = inducedMap h p.1 + inducedMap h' p.1
  induction p.1 using induced_induction with
  | zero => simp
  | pure u x => rw [inducedMap_tmul, inducedMap_tmul, inducedMap_tmul, ← map_add]; rfl
  | add s t hs ht => simp only [map_add, hs, ht]; abel

lemma inducedPartMap_smul (c : k) (h : N ⟶ N') :
    inducedPartMap he (c • h) = c • inducedPartMap he h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => Subtype.ext ?_)
  show inducedMap (c • h) p.1 = algebraMap k A c • inducedMap h p.1
  induction p.1 using induced_induction with
  | zero => simp
  | pure u x =>
    rw [inducedMap_tmul, inducedMap_tmul, smul_tmul, Algebra.commutes, ← AlgHom.commutes f,
      tmul_mul]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht, smul_add]

/-- Right multiplication with an element that commutes with `e`, on the part of `e`. -/
def mulRightPart (z : A) (hz : ∀ b, Commute (f b) z) (hze : Commute z e) (N : ModuleCat.{w} B) :
    inducedObj N he ⟶ inducedObj N he :=
  ModuleCat.ofHom <| (mulRight N z hz).restrict fun p hp => by
    rw [mem_inducedPart] at hp ⊢
    conv_rhs => rw [← hp]
    clear hp
    induction p using induced_induction with
    | zero => simp
    | pure u x =>
      rw [mulRight_tmul, mulRight_tmul, mulRight_tmul, mulRight_tmul, mul_assoc, mul_assoc,
        hze.eq]
    | add s t hs ht => simp only [map_add, hs, ht]

lemma mulRightPart_natural (z : A) (hz : ∀ b, Commute (f b) z) (hze : Commute z e)
    (h : N ⟶ N') : inducedPartMap he h ≫ mulRightPart he z hz hze N' =
      mulRightPart he z hz hze N ≫ inducedPartMap he h :=
  ModuleCat.hom_ext (LinearMap.ext fun p => Subtype.ext (inducedMap_mulRight h z hz p.1).symm)

/-- The part of a module fixed by `e`, over `B`. -/
def restrictedPart (M : ModuleCat.{w} A) :
    Submodule B ((ModuleCat.restrictScalars f.toRingHom).obj M) where
  carrier := {x | e • (show M from x) = (show M from x)}
  add_mem' {x y} hx hy := by
    show e • ((show M from x) + (show M from y)) = _
    rw [smul_add, hx, hy]
    rfl
  zero_mem' := smul_zero e (A := M)
  smul_mem' b x hx := by
    show e • (f b • (show M from x)) = f b • _
    rw [smul_smul, ← (he b).eq, ← smul_smul, hx]

/-- The restricted part, as an object. -/
abbrev restrictedObj (M : ModuleCat.{w} A) : ModuleCat.{w} B :=
  ModuleCat.of _ (restrictedPart he M)

/-- The map of restricted parts. -/
def restrictedPartMap {M M' : ModuleCat.{w} A} (h : M ⟶ M') :
    restrictedObj he M ⟶ restrictedObj he M' :=
  ModuleCat.ofHom <| ((ModuleCat.restrictScalars f.toRingHom).map h).hom.restrict fun _ hx =>
    (h.hom.map_smul _ _).symm.trans (congrArg h.hom hx)

lemma restrictedPartMap_smul {M M' : ModuleCat.{w} A} (c : k) (h : M ⟶ M') :
    restrictedPartMap he (c • h) = c • restrictedPartMap he h :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext <| by
    show algebraMap k A c • h.hom x.1 = f (algebraMap k B c) • h.hom x.1
    rw [AlgHom.commutes])

variable (he2 : e * e = e)

variable (N) in
/-- An element tensored with `e`. -/
def unitElem : N →+ inducedPart N he where
  toFun x := ⟨tmul f N e x, tmul_mem_inducedPart N he e he2 x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

@[simp] lemma coe_unitElem (x : N) : (unitElem N he he2 x).1 = tmul f N e x := rfl

lemma unitElem_smul (b : B) (x : N) :
    unitElem N he he2 (b • x) = f b • unitElem N he he2 x := by
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, coe_unitElem, coe_unitElem, smul_tmul, (he b).eq, tmul_mul]

/-- The unit. -/
def unitMap (N : ModuleCat.{w} B) : N ⟶ restrictedObj he (inducedObj N he) :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨unitElem N he he2 x, Subtype.ext <| by
        show e • (unitElem N he he2 x).1 = (unitElem N he he2 x).1
        rw [coe_unitElem, smul_tmul, he2]⟩
      map_add' := fun x y => Subtype.ext (map_add (unitElem N he he2) x y)
      map_smul' := fun b x => Subtype.ext (unitElem_smul he he2 b x) }

lemma unitMap_natural (h : N ⟶ N') :
    h ≫ unitMap he he2 N' = unitMap he he2 N ≫ restrictedPartMap he (inducedPartMap he h) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (Subtype.ext
    (inducedMap_tmul h e x).symm))

lemma inducedPartMap_unitElem (h : N ⟶ N') (x : N) :
    (inducedPartMap he h).hom (unitElem N he he2 x) = unitElem N' he he2 (h.hom x) :=
  Subtype.ext (inducedMap_tmul h e x)

/-- An element of the part of `e` is reached from the images of the unit. -/
lemma tmul_mul_eq_smul_unitElem (u : A) (x : N) :
    tmul f N (u * e) x = (u • unitElem N he he2 x).1 := by
  rw [Submodule.coe_smul, coe_unitElem, smul_tmul]

/-- Maps out of an induced part are determined on the images of the unit. -/
lemma inducedObj_hom_ext {V : ModuleCat.{w} A} {φ ψ : inducedObj N he ⟶ V}
    (h : ∀ x, φ.hom (unitElem N he he2 x) = ψ.hom (unitElem N he he2 x)) : φ = ψ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
  suffices key : ∀ (q : induced f N), ∀ hq : mulRight N e he q ∈ inducedPart N he,
      φ.hom ⟨mulRight N e he q, hq⟩ = ψ.hom ⟨mulRight N e he q, hq⟩ by
    have h1 := key p.1 (by rw [(mem_inducedPart he).1 p.2]; exact p.2)
    rwa [show (⟨mulRight N e he p.1, _⟩ : inducedPart N he) = p from Subtype.ext p.2] at h1
  intro q
  induction q using induced_induction with
  | zero =>
    intro hq
    rw [show (⟨mulRight N e he 0, hq⟩ : inducedPart N he) = 0 from Subtype.ext (map_zero _),
      map_zero, map_zero]
  | pure u x =>
    intro hq
    rw [show (⟨mulRight N e he (tmul f N u x), hq⟩ : inducedPart N he) =
        u • unitElem N he he2 x from
      Subtype.ext ((mulRight_tmul e he u x).trans (tmul_mul_eq_smul_unitElem he he2 u x)),
      φ.hom.map_smul,
      ψ.hom.map_smul, h]
  | add s t hs ht =>
    intro hq
    have hm (r : induced f N) : mulRight N e he r ∈ inducedPart N he := by
      rw [mem_inducedPart]
      induction r using induced_induction with
      | zero => simp
      | pure u x => rw [mulRight_tmul, mulRight_tmul, mul_assoc, he2]
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [show (⟨mulRight N e he (s + t), hq⟩ : inducedPart N he) =
      ⟨_, hm s⟩ + ⟨_, hm t⟩ from Subtype.ext (map_add _ _ _), map_add, map_add, hs, ht]

lemma mulRightPart_unitElem (z : A) (hz : ∀ b, Commute (f b) z) (hze : Commute z e) (x : N) :
    (mulRightPart he z hz hze N).hom (unitElem N he he2 x) = z • unitElem N he he2 x := by
  refine Subtype.ext ?_
  show mulRight N z hz (tmul f N e x) = z • tmul f N e x
  rw [mulRight_tmul, smul_tmul, hze.eq]

/-- An element of `A` acting on a restricted part. -/
def counitLift (M : ModuleCat.{w} A) : induced f (restrictedObj he M) →ₗ[A] M :=
  lift { toFun := fun x => (show M from x.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun _ _ => rfl

lemma counitLift_tmul (M : ModuleCat.{w} A) (u : A) (x : restrictedObj he M) :
    counitLift he M (tmul f _ u x) = u • (show M from x.1) :=
  lift_tmul _ _ u x

/-- The counit. -/
def counitMap (M : ModuleCat.{w} A) : inducedObj (restrictedObj he M) he ⟶ M :=
  ModuleCat.ofHom ((counitLift he M).comp (inducedPart _ he).subtype)

lemma counitMap_natural {M M' : ModuleCat.{w} A} (h : M ⟶ M') :
    inducedPartMap he (restrictedPartMap he h) ≫ counitMap he M' = counitMap he M ≫ h := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
  show counitLift he M' (inducedMap (restrictedPartMap he h) p.1) =
    h.hom (counitLift he M p.1)
  induction p.1 using induced_induction with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | pure u x =>
    rw [inducedMap_tmul, counitLift_tmul, counitLift_tmul, LinearMap.map_smul]
    rfl
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

lemma counitMap_unitElem (M : ModuleCat.{w} A) (x : restrictedObj he M) :
    (counitMap he M).hom (unitElem (restrictedObj he M) he he2 x) = (show M from x.1) :=
  (counitLift_tmul he M e x).trans x.2

/-- The zigzag on an induced part. -/
lemma inducedPartMap_unitMap_counitMap (N : ModuleCat.{w} B) :
    inducedPartMap he (unitMap he he2 N) ≫ counitMap he (inducedObj N he) = 𝟙 _ := by
  refine inducedObj_hom_ext he he2 fun x => ?_
  show (counitMap he _).hom ((inducedPartMap he (unitMap he he2 N)).hom _) = _
  rw [inducedPartMap_unitElem, counitMap_unitElem]
  rfl

/-- The zigzag on a restricted part. -/
lemma unitMap_restrictedPartMap_counitMap (M : ModuleCat.{w} A) :
    unitMap he he2 (restrictedObj he M) ≫ restrictedPartMap he (counitMap he M) = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (counitMap_unitElem he he2 M x))

/-! ### Two inductions in a row -/

variable {g : A →ₐ[k] C} {e' : A} (he' : ∀ b, Commute (f b) e') {e₂ e₂' : C}
  (he₂ : ∀ x, Commute (g x) e₂) (he₂' : ∀ x, Commute (g x) e₂') {z : C}
  (hz : ∀ b, Commute (g (f b)) z) (hze : z * e₂ = z)

variable (N) in
/-- `x ↦ z ⊗ (e ⊗ x)`. -/
def crossElem : N →+ inducedPart (inducedObj N he) he₂ where
  toFun x := ⟨tmul g (inducedObj N he) z (unitElem N he he2 x),
    tmul_mem_inducedPart (inducedObj N he) he₂ z hze _⟩
  map_zero' := Subtype.ext ((congrArg (tmul g (inducedObj N he) z)
    (map_zero (unitElem N he he2))).trans (map_zero (tmul g (inducedObj N he) z)))
  map_add' x y := Subtype.ext ((congrArg (tmul g (inducedObj N he) z)
    (map_add (unitElem N he he2) x y)).trans (map_add (tmul g (inducedObj N he) z) _ _))

@[simp] lemma coe_crossElem (x : N) :
    (crossElem N he he2 he₂ hze x).1 = tmul g (inducedObj N he) z (unitElem N he he2 x) :=
  rfl

include hz in
lemma crossElem_smul (b : B) (x : N) :
    crossElem N he he2 he₂ hze (b • x) = g (f b) • crossElem N he he2 he₂ hze x := by
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, coe_crossElem, coe_crossElem, unitElem_smul, smul_tmul, (hz b).eq,
    tmul_mul]

variable (N) in
/-- `v ⊗ x ↦ g v z ⊗ (e ⊗ x)`. -/
def crossInner : induced f N →ₛₗ[g.toRingHom] inducedPart (inducedObj N he) he₂ :=
  BalancedTensor.Induced.lift g.toRingHom (crossElem N he he2 he₂ hze)
    fun b x => crossElem_smul he he2 he₂ hz hze b x

lemma crossInner_tmul (v : A) (x : N) :
    crossInner N he he2 he₂ hz hze (tmul f N v x) = g v • crossElem N he he2 he₂ hze x :=
  BalancedTensor.Induced.lift_tmul _ _ v x

variable (N) in
/-- The map `u ⊗ (v ⊗ x) ↦ u g(v) z ⊗ (e ⊗ x)`. -/
def crossLift : induced g (inducedObj N he') →ₗ[C] inducedObj (inducedObj N he) he₂ :=
  lift ((crossInner N he he2 he₂ hz hze).toAddMonoidHom.comp
      (inducedPart N he').subtype.toAddMonoidHom)
    fun b p => (crossInner N he he2 he₂ hz hze).map_smulₛₗ b p.1

lemma crossLift_tmul (u : C) (p : inducedObj N he') :
    crossLift N he he2 he' he₂ hz hze (tmul g _ u p) =
      u • crossInner N he he2 he₂ hz hze p.1 :=
  lift_tmul _ _ u p

/-- The map between two inductions in a row. -/
def crossMap (N : ModuleCat.{w} B) :
    inducedObj (inducedObj N he') he₂' ⟶ inducedObj (inducedObj N he) he₂ :=
  ModuleCat.ofHom ((crossLift N he he2 he' he₂ hz hze).comp (inducedPart _ he₂').subtype)

variable (he'2 : e' * e' = e') (he₂2 : e₂ * e₂ = e₂) (he₂'2 : e₂' * e₂' = e₂')

/-- The map on the elements tensored twice with the idempotents. -/
lemma crossMap_unitElem (x : N) :
    (crossMap he he2 he' he₂ he₂' hz hze N).hom
        (unitElem (inducedObj N he') he₂' he₂'2 (unitElem N he' he'2 x)) =
      (e₂' * g e' * z) • unitElem (inducedObj N he) he₂ he₂2 (unitElem N he he2 x) := by
  show crossLift N he he2 he' he₂ hz hze (tmul g (inducedObj N he') e₂' (unitElem N he' he'2 x)) = _
  rw [crossLift_tmul, coe_unitElem, crossInner_tmul]
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, coe_crossElem, coe_unitElem,
    smul_tmul, smul_tmul, smul_tmul, mul_assoc (e₂' * g e'), hze, mul_assoc]

lemma crossInner_natural (h : N ⟶ N') (r : induced f N) :
    crossInner N' he he2 he₂ hz hze (inducedMap h r) =
      (inducedPartMap he₂ (inducedPartMap he h)).hom (crossInner N he he2 he₂ hz hze r) := by
  induction r using induced_induction with
  | zero => rw [map_zero, map_zero, map_zero]; exact (map_zero _).symm
  | pure v x =>
    rw [inducedMap_tmul, crossInner_tmul, crossInner_tmul,
      (inducedPartMap he₂ (inducedPartMap he h)).hom.map_smul]
    refine congrArg (g v • ·) (Subtype.ext ?_)
    rw [coe_crossElem, coe_inducedPartMap, coe_crossElem, inducedMap_tmul]
    exact congrArg _ (Subtype.ext (inducedMap_tmul h _ x).symm)
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]; exact (map_add _ _ _).symm

lemma crossMap_natural (h : N ⟶ N') :
    inducedPartMap he₂' (inducedPartMap he' h) ≫ crossMap he he2 he' he₂ he₂' hz hze N' =
      crossMap he he2 he' he₂ he₂' hz hze N ≫ inducedPartMap he₂ (inducedPartMap he h) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
  show crossLift N' he he2 he' he₂ hz hze (inducedMap (inducedPartMap he' h) p.1) =
    (inducedPartMap he₂ (inducedPartMap he h)).hom (crossLift N he he2 he' he₂ hz hze p.1)
  induction p.1 using induced_induction with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | pure u q =>
    rw [inducedMap_tmul, crossLift_tmul, crossLift_tmul,
      (inducedPartMap he₂ (inducedPartMap he h)).hom.map_smul]
    exact congrArg (u • ·) (crossInner_natural he he2 he₂ hz hze h q.1)
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

end Canon.InductionPart

end
