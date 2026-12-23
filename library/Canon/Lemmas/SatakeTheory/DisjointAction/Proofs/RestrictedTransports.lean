import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FibreProductAdjointable
import Canon.Lemmas.SatakeTheory.DisjointAction.RestrictedObjects

/-!
# Transport of restricted objects

When a condition on the objects over operations is kept by all morphisms and reflected along a map
of operations, transport of restricted objects along it is an equivalence, or universally left
adjointable on de Rham prestacks, as soon as transport of all objects along its image is.

## Main results

* `SatakeTheory.DisjointAction.RestrictedObject.isEquivalence_fiber_operationTransport`
* `SatakeTheory.DisjointAction.RestrictedObject.isUniversallyLeftAdjointable_operationTransport`
-/

universe u

open CategoryTheory SSet DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq fiberProduct fiberProductSnd
  FiberProductPoint)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.DisjointAction

section BackLifts

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

include hlift hfac in
/-- **Backward lifts along an equivalence**: when transport along a map of operations is an
equivalence over an algebra, every object over the target is the end of a map over it, through
which those over the same map factor uniquely. -/
theorem exists_backLift_of_isEquivalence {ρ σ : B} (f : ρ ⟶ σ) (R : CommAlgCat.{u} k)
    (hE : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport p hlift hfac f) R)).IsEquivalence)
    (b : C) (hb : (p.obj b).1 = σ) (hR : (p.obj b).2 = R) :
    ∃ (a : C) (m : a ⟶ b), IsMapOver p f m ∧ ∀ (a' : C) (g : a' ⟶ b), IsMapOver p f g →
      ∃! χ : a' ⟶ a, IsMapOver p (𝟙 ρ) χ ∧ χ ≫ m = g := by
  let T := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
    (operationTransport p hlift hfac f) R)
  let t := fun a : (operationFibre p hlift hfac ρ).p.Fiber R => transportHom p hlift f a.1
  have ht : ∀ a, IsMapOver p f (t a) := fun a => isMapOver_transportHom hlift f a.1
  have spec : ∀ {a b} (φ : a ⟶ b), t a ≫ (T.map φ).1.1 = φ.1.1 ≫ t b := fun φ =>
    (existsUnique_transportMap p hlift hfac f φ.1).choose_spec.1.2
  let b' : (operationFibre p hlift hfac σ).p.Fiber R := ⟨⟨b, hb⟩, hR⟩
  let A := T.objPreimage b'
  let e := T.objObjPreimageIso b'
  refine ⟨A.1.1, t A ≫ e.hom.1.1, ((ht A).comp (isMapOver_of_fiber hlift hfac e.hom)).congr
    (Category.comp_id f), fun a' g hg => ?_⟩
  let A' : (operationFibre p hlift hfac ρ).p.Fiber R :=
    ⟨⟨a', hg.choose⟩, hg.choose_spec.choose_spec.choose.trans hR⟩
  obtain ⟨ξ, ⟨hξ, hξ'⟩, hu⟩ := IsMapOver.existsUnique_factor hfac (g := 𝟙 σ) (ht A')
    (hg.congr (Category.comp_id f).symm)
  obtain ⟨φ, hφ⟩ := exists_fiberHom hlift hfac (a := T.obj A') (b := b') hξ
  have key : ∀ ψ : A' ⟶ A, ψ.1.1 ≫ t A ≫ e.hom.1.1 = t A' ≫ (T.map ψ ≫ e.hom).1.1 := fun ψ =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.1.1) (spec ψ).symm).trans
      (Category.assoc _ _ _))
  refine ⟨(T.preimage (φ ≫ e.inv)).1.1, ⟨isMapOver_of_fiber hlift hfac _, ?_⟩,
    fun χ ⟨hχ, hχ'⟩ => ?_⟩
  · rw [key, T.map_preimage, Category.assoc, e.inv_hom_id, Category.comp_id, hφ, hξ']
  · obtain ⟨ψ, rfl⟩ := exists_fiberHom hlift hfac (a := A') (b := A) hχ
    have h : T.map ψ ≫ e.hom = φ := Subtype.ext (Subtype.ext ((hu _
      ⟨isMapOver_of_fiber hlift hfac _, (key ψ).symm.trans hχ'⟩).trans hφ.symm))
    rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id, T.preimage_map]

omit hlift hfac in
/-- A map over a map of operations that fixes the algebra is a lift of it. -/
theorem isHomLift_of_isMapOver {ρ σ : B} {f : ρ ⟶ σ} {a b : C} {m : a ⟶ b}
    (h : IsMapOver p f m) : p.IsHomLift (Prod.mkHom f (𝟙 (p.obj b).2)) m := by
  obtain ⟨ha, hb, h, e⟩ := h
  refine IsHomLift.of_fac' p _ _ (Prod.ext ha h) (Prod.ext hb rfl) (e.trans (Prod.ext ?_ ?_))
  · simp
  · simp

end BackLifts

namespace RestrictedObject

variable {k : Type u} [CommRing k] {B B' : Type (u + 1)} [Category.{0} B] [Category.{0} B']
  {C : Type (u + 1)} [Category.{u} C] {F : B' ⥤ B} {p : C ⥤ B × CommAlgCat.{u} k}
  {Q : ∀ (ρ : B') (c : C), (p.obj c).1 = F.obj ρ → Prop}

/-- The map of objects of a morphism over a map of operations. -/
theorem isMapOver_object {ρ σ : B'} {f : ρ ⟶ σ} {a b : RestrictedObject F p Q} {φ : a ⟶ b}
    (h : IsMapOver (toBase F p Q) f φ) : IsMapOver p (F.map f) φ.object := by
  obtain ⟨rfl, rfl, h, e⟩ := h
  have e₁ : φ.operation = f := (congrArg Prod.fst e).trans (by simp)
  subst e₁
  exact ⟨a.over, b.over, h, Prod.ext φ.over
    (congrArg (fun z : (toBase F p Q).obj a ⟶ (toBase F p Q).obj b => z.2) e)⟩

/-- A map of objects over the image of a map of operations gives a morphism over it. -/
theorem exists_hom_of_isMapOver {a b : RestrictedObject F p Q} (f : a.operation ⟶ b.operation)
    {m : a.object ⟶ b.object} (h : IsMapOver p (F.map f) m) :
    ∃ φ : a ⟶ b, φ.object = m ∧ IsMapOver (toBase F p Q) f φ := by
  obtain ⟨_, _, h, e⟩ := h
  refine ⟨⟨f, m, congrArg Prod.fst e⟩, rfl, rfl, rfl, h, Prod.ext ?_ ?_⟩
  · simp [toBase]
  · exact congrArg (fun z : p.obj a.object ⟶ p.obj b.object => z.2) e

/-- Morphisms over one map of operations with equal maps of objects are equal. -/
theorem ext_of_isMapOver {ρ σ : B'} {f : ρ ⟶ σ} {a b : RestrictedObject F p Q} {φ ψ : a ⟶ b}
    (hφ : IsMapOver (toBase F p Q) f φ) (hψ : IsMapOver (toBase F p Q) f ψ)
    (h : φ.object = ψ.object) : φ = ψ :=
  hom_ext (isHomLift_of_isMapOver hφ) (isHomLift_of_isMapOver hψ) h

variable (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hQ : ∀ {ρ σ : B'} (e : ρ ⟶ σ) {c d : C} (φ : c ⟶ d) (hc : (p.obj c).1 = F.obj ρ)
    (hd : (p.obj d).1 = F.obj σ), (p.map φ).1 = eqToHom hc ≫ F.map e ≫ eqToHom hd.symm →
      Q ρ c hc → Q σ d hd)
  {ρ σ : B'} (f : ρ ⟶ σ)
  (hf : ∀ {R : CommAlgCat.{u} k} {c d : C} (φ : c ⟶ d),
    p.IsHomLift (Prod.mkHom (F.map f) (𝟙 R)) φ → ∀ hc hd, Q σ d hd → Q ρ c hc)

include hf in
/-- **Transport of restricted objects is an equivalence** over an algebra when that of all objects
is. -/
theorem isEquivalence_fiber_operationTransport (R : CommAlgCat.{u} k)
    (hE : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport p hlift hfac (F.map f)) R)).IsEquivalence) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (operationTransport (toBase F p Q) (exists_isHomLift hlift hQ) (existsUnique_factor hfac)
        f) R)).IsEquivalence := by
  refine isEquivalence_fiber_operationTransport_of_backLift _ _ f R fun b hb hR => ?_
  obtain rfl : b.operation = σ := hb
  obtain ⟨a, m, hm, hu⟩ := exists_backLift_of_isEquivalence hlift hfac (F.map f) R hE b.object
    b.over hR
  let a' : RestrictedObject F p Q := ⟨ρ, a, hm.choose,
    hf m (isHomLift_of_isMapOver hm) _ b.over b.property⟩
  obtain ⟨φ, e, hφ⟩ := exists_hom_of_isMapOver (a := a') (b := b) f hm
  refine ⟨a', φ, hφ, fun c g hg => ?_⟩
  obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := hu c.object g.object (isMapOver_object hg)
  obtain ⟨τ, c, hc, hc'⟩ := c
  obtain rfl : τ = ρ := hg.choose
  obtain ⟨ξ, e', hξ⟩ := exists_hom_of_isMapOver (a := ⟨τ, c, hc, hc'⟩) (b := a') (𝟙 τ)
    (hχ.congr (F.map_id τ).symm)
  refine ⟨ξ, ⟨hξ, ext_of_isMapOver ((hξ.comp hφ).congr (Category.id_comp f)) hg ?_⟩,
    fun ξ' ⟨h₁, h₂⟩ => ext_of_isMapOver h₁ hξ ?_⟩
  · exact (congrArg₂ (· ≫ ·) e' e).trans hχ'
  · refine (hu ξ'.object ⟨(isMapOver_object h₁).congr (F.map_id τ), ?_⟩).trans e'.symm
    exact (congrArg (ξ'.object ≫ ·) e.symm).trans (congrArg Hom.object h₂)

variable (ρ) in
/-- The objects under the restricted objects over an operation. -/
def toFibre : (operationFibre (toBase F p Q) (exists_isHomLift hlift hQ) (existsUnique_factor hfac)
      ρ).toBasedCategory ⥤ᵇ (operationFibre p hlift hfac (F.obj ρ)).toBasedCategory where
  obj a := ⟨a.1.object, a.1.over.trans (congrArg F.obj a.2)⟩
  map {a b} φ := ⟨φ.1.object, IsHomLift.of_fac' _ _ _ (a.1.over.trans (congrArg F.obj a.2))
    (b.1.over.trans (congrArg F.obj b.2)) (φ.1.over.trans (by
      have h : φ.1.operation = eqToHom (a.2.trans b.2.symm) := fiber_map_fst (toBase F p Q) φ
      rw [h, eqToHom_map]
      simp))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- Restricted objects have the maps of the objects under them. -/
theorem toFibre_bijective (a b : OperationObjects (toBase F p Q) ρ) :
    Function.Bijective fun φ : a ⟶ b => (toFibre hlift hfac hQ ρ).map φ := by
  refine ⟨fun φ ψ h => Subtype.ext (Hom.ext ((fiber_map_fst (toBase F p Q) φ).trans
    (fiber_map_fst (toBase F p Q) ψ).symm) (congrArg Subtype.val h)), fun m => ?_⟩
  have hm := fiber_map_fst p m
  let φ : a.1 ⟶ b.1 := ⟨eqToHom (a.2.trans b.2.symm), m.1, hm.trans (by
    rw [eqToHom_map]
    simp)⟩
  refine ⟨⟨φ, IsHomLift.of_fac' _ _ _ a.2 b.2 ?_⟩, rfl⟩
  change eqToHom (a.2.trans b.2.symm) = _
  simp

/-- The image of an object maps to the object of the image of the restricted object. -/
theorem exists_compare (a : OperationObjects (toBase F p Q) ρ) :
    ∃ θ : (operationTransport p hlift hfac (F.map f)).obj ((toFibre hlift hfac hQ ρ).obj a) ⟶
        (toFibre hlift hfac hQ σ).obj ((operationTransport (toBase F p Q)
          (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f).obj a),
      (operationFibre p hlift hfac (F.obj σ)).p.IsHomLift (𝟙 (p.obj a.1.object).2) θ ∧
        transportHom p hlift (F.map f) ((toFibre hlift hfac hQ ρ).obj a) ≫ θ.1 =
          (transportHom (toBase F p Q) (exists_isHomLift hlift hQ) f a).object := by
  let T := operationTransport (toBase F p Q) (exists_isHomLift hlift hQ)
    (existsUnique_factor hfac) f
  obtain ⟨_, _, -, h⟩ := isHomLift_object
    (isHomLift_transportHom (exists_isHomLift hlift hQ) f a (R := (p.obj a.1.object).2) rfl)
  exact @exists_transport_factor _ _ _ _ _ _ _ hlift hfac _ _ (F.map f) _
    ((toFibre hlift hfac hQ ρ).obj a) rfl ((toFibre hlift hfac hQ σ).obj (T.obj a))
    (transportObj_snd (toBase F p Q) (exists_isHomLift hlift hQ) f a).symm _ h

/-- The chosen comparison of the two transports. -/
def compare (a : OperationObjects (toBase F p Q) ρ) :
    (operationTransport p hlift hfac (F.map f)).obj ((toFibre hlift hfac hQ ρ).obj a) ⟶
      (toFibre hlift hfac hQ σ).obj ((operationTransport (toBase F p Q)
        (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f).obj a) :=
  (exists_compare hlift hfac hQ f a).choose

/-- It lies over the identity of the algebra. -/
theorem isHomLift_compare (a : OperationObjects (toBase F p Q) ρ) :
    (operationFibre p hlift hfac (F.obj σ)).p.IsHomLift (𝟙 (p.obj a.1.object).2)
      (compare hlift hfac hQ f a) :=
  (exists_compare hlift hfac hQ f a).choose_spec.1

/-- It is compatible with the maps to the images. -/
theorem transportHom_compare (a : OperationObjects (toBase F p Q) ρ) :
    transportHom p hlift (F.map f) ((toFibre hlift hfac hQ ρ).obj a) ≫
        (compare hlift hfac hQ f a).1 =
      (transportHom (toBase F p Q) (exists_isHomLift hlift hQ) f a).object :=
  (exists_compare hlift hfac hQ f a).choose_spec.2

/-- It is natural. -/
theorem compare_naturality {a b : OperationObjects (toBase F p Q) ρ} (φ : a ⟶ b) :
    (operationTransport p hlift hfac (F.map f)).map ((toFibre hlift hfac hQ ρ).map φ) ≫
        compare hlift hfac hQ f b =
      compare hlift hfac hQ f a ≫ (toFibre hlift hfac hQ σ).map ((operationTransport (toBase F p Q)
        (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f).map φ) := by
  let r := toFibre hlift hfac hQ ρ
  let T := operationTransport (toBase F p Q) (exists_isHomLift hlift hQ)
    (existsUnique_factor hfac) f
  have hs : ∀ c : OperationObjects (toBase F p Q) ρ, (p.map (compare hlift hfac hQ f c).1).2 =
      eqToHom ((transportObj_snd p hlift (F.map f) (r.obj c)).symm.trans
        (transportObj_snd (toBase F p Q) (exists_isHomLift hlift hQ) f c)) := fun c => by
    have := isHomLift_compare hlift hfac hQ f c
    exact (IsHomLift.fac' (operationFibre p hlift hfac (F.obj σ)).p (𝟙 (p.obj c.1.object).2)
      (compare hlift hfac hQ f c)).trans (by simp)
  refine Subtype.ext (factor_ext hfac (transportHom p hlift (F.map f) (r.obj a))
    (map_ext_of_snd ?_) ?_)
  · have h₁ := transport_map_snd hlift hfac (F.map f) (r.map φ)
    have h₂ : (p.map (T.map φ).1.object).2 = _ :=
      transport_map_snd (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f φ
    change (p.map (_ ≫ (compare hlift hfac hQ f b).1)).2 =
      (p.map ((compare hlift hfac hQ f a).1 ≫ (T.map φ).1.object)).2
    rw [p.map_comp, p.map_comp]
    change (p.map _).2 ≫ (p.map _).2 = (p.map _).2 ≫ (p.map _).2
    rw [h₁, h₂, hs, hs]
    change (eqToHom _ ≫ (p.map φ.1.object).2 ≫ eqToHom _) ≫ eqToHom _ =
      eqToHom _ ≫ eqToHom _ ≫ (p.map φ.1.object).2 ≫ eqToHom _
    simp
  · calc _ = (r.map φ).1 ≫ transportHom p hlift (F.map f) (r.obj b) ≫
          (compare hlift hfac hQ f b).1 := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (transportHom_map hlift hfac (F.map f) (r.map φ)).symm).trans (Category.assoc _ _ _))
      _ = φ.1.object ≫ (transportHom (toBase F p Q) (exists_isHomLift hlift hQ) f b).object :=
        congrArg (φ.1.object ≫ ·) (transportHom_compare hlift hfac hQ f b)
      _ = (transportHom (toBase F p Q) (exists_isHomLift hlift hQ) f a).object ≫
          (T.map φ).1.object := congrArg Hom.object
            (transportHom_map (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f φ)
      _ = _ := (congrArg (· ≫ _) (transportHom_compare hlift hfac hQ f a).symm).trans
        (Category.assoc _ _ _)

/-- It is invertible. -/
theorem isIso_compare (a : OperationObjects (toBase F p Q) ρ) :
    IsIso (compare hlift hfac hQ f a) := by
  have := isHomLift_compare hlift hfac hQ f a
  have := (operationFibre p hlift hfac (F.obj σ)).isStronglyCocartesian_of_isHomLift
    (𝟙 (p.obj a.1.object).2) (compare hlift hfac hQ f a)
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso
    (operationFibre p hlift hfac (F.obj σ)).p (𝟙 (p.obj a.1.object).2) (compare hlift hfac hQ f a)

/-- **Restricted objects are objects with a restricted image.** -/
def squareLift : (operationFibre (toBase F p Q) (exists_isHomLift hlift hQ)
      (existsUnique_factor hfac) ρ).toBasedCategory ⥤ᵇ
    (fiberProduct (operationTransport p hlift hfac (F.map f))
      ((toFibre hlift hfac hQ σ).comp (BasedFunctor.id _))).toBasedCategory where
  obj a :=
    { fst := (toFibre hlift hfac hQ ρ).obj a
      snd := (operationTransport (toBase F p Q) (exists_isHomLift hlift hQ)
        (existsUnique_factor hfac) f).obj a
      iso := @asIso _ _ _ _ (compare hlift hfac hQ f a) (isIso_compare hlift hfac hQ f a)
      isHomLift := isHomLift_compare hlift hfac hQ f a }
  map φ :=
    { fst := (toFibre hlift hfac hQ ρ).map φ
      snd := (operationTransport (toBase F p Q) (exists_isHomLift hlift hQ)
        (existsUnique_factor hfac) f).map φ
      w := compare_naturality hlift hfac hQ f φ }
  map_id a := FiberProductPoint.Hom.ext rfl ((operationTransport (toBase F p Q)
    (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f).map_id a)
  map_comp φ ψ := FiberProductPoint.Hom.ext rfl ((operationTransport (toBase F p Q)
    (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f).map_comp φ ψ)
  w := rfl

include hf in
/-- This is an equivalence over every algebra when the condition is reflected. -/
theorem isEquivalence_fiber_squareLift (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (squareLift hlift hfac hQ f) R)).IsEquivalence := by
  let L := squareLift hlift hfac hQ f
  let E := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq L R)
  let r := toFibre hlift hfac hQ
  let T := operationTransport (toBase F p Q) (exists_isHomLift hlift hQ)
    (existsUnique_factor hfac) f
  have : E.Faithful := ⟨fun {a b φ ψ} h => Subtype.ext ((toFibre_bijective hlift hfac hQ a.1 b.1).1
    (congrArg (fun m : E.obj a ⟶ E.obj b => m.1.fst) h))⟩
  have : E.Full := ⟨fun {a b} m => by
    obtain ⟨φ, hφ⟩ := (toFibre_bijective hlift hfac hQ a.1 b.1).2 m.1.fst
    have := m.2
    have hm := IsHomLift.fac' (fiberProduct (operationTransport p hlift hfac (F.map f))
      ((r σ).comp (BasedFunctor.id _))).p (𝟙 R) m.1
    have hl : (operationFibre (toBase F p Q) (exists_isHomLift hlift hQ)
        (existsUnique_factor hfac) ρ).p.IsHomLift (𝟙 R) φ := IsHomLift.of_fac' _ _ _ a.2 b.2
      ((congrArg (fun z : (r ρ).obj a.1 ⟶ (r ρ).obj b.1 => (p.map z.1).2) hφ).trans hm)
    refine ⟨⟨φ, hl⟩, Subtype.ext (FiberProductPoint.Hom.ext hφ
      ((toFibre_bijective hlift hfac hQ (T.obj a.1) (T.obj b.1)).1 ?_))⟩
    have := isIso_compare hlift hfac hQ f a.1
    refine (cancel_epi (compare hlift hfac hQ f a.1)).1 ?_
    refine (compare_naturality hlift hfac hQ f φ).symm.trans (Eq.trans ?_ m.1.w)
    exact congrArg (fun z => (operationTransport p hlift hfac (F.map f)).map z ≫
      compare hlift hfac hQ f b.1) hφ⟩
  have : E.EssSurj := ⟨fun P => by
    let FP := fiberProduct (operationTransport p hlift hfac (F.map f))
      ((r σ).comp (BasedFunctor.id _))
    let U : OperationObjects p (F.obj ρ) := P.1.fst
    let Y : OperationObjects (toBase F p Q) σ := P.1.snd
    have hU : (p.obj U.1).2 = R := P.2
    have hi : (operationFibre p hlift hfac (F.obj σ)).p.IsHomLift (𝟙 R) P.1.iso.hom := by
      have := P.1.isHomLift
      rwa [show (operationFibre p hlift hfac (F.obj ρ)).p.obj P.1.fst = R from hU] at this
    have hUQ : Q ρ U.1 U.2 := hf _ (isHomLift_transportHom_comp hlift hfac (F.map f) U hU
      P.1.iso.hom) U.2 (Y.1.over.trans (congrArg F.obj Y.2))
        ((condition_congr Y.2 rfl Y.1.over _).1 Y.1.property)
    let a : (operationFibre (toBase F p Q) (exists_isHomLift hlift hQ)
      (existsUnique_factor hfac) ρ).p.Fiber R := ⟨⟨⟨ρ, U.1, U.2, hUQ⟩, rfl⟩, hU⟩
    have := isIso_compare hlift hfac hQ f a.1
    obtain ⟨β, hβ⟩ := (toFibre_bijective hlift hfac hQ (T.obj a.1) Y).2
      (inv (compare hlift hfac hQ f a.1) ≫ P.1.iso.hom)
    let m : L.obj a.1 ⟶ P.1 := ⟨𝟙 U, β, by
      refine (congrArg (· ≫ P.1.iso.hom) (CategoryTheory.Functor.map_id _ U)).trans
        ((Category.id_comp _).trans (Eq.trans ?_
          (congrArg (compare hlift hfac hQ f a.1 ≫ ·) hβ).symm))
      rw [IsIso.hom_inv_id_assoc]⟩
    have hm : FP.p.IsHomLift (𝟙 R) m := IsHomLift.of_fac' FP.p _ _ hU P.2
      ((FP.p.map_id P.1).trans (by simp; rfl))
    have := FP.isStronglyCocartesian_of_isHomLift (𝟙 R) m
    have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso FP.p (𝟙 R) m
    have : FP.p.IsHomLift (𝟙 R) (asIso m).hom := hm
    have hinv := IsHomLift.lift_id_inv FP.p R (asIso m)
    exact ⟨a, ⟨⟨⟨m, hm⟩, ⟨(asIso m).inv, hinv⟩, Subtype.ext (asIso m).hom_inv_id,
      Subtype.ext (asIso m).inv_hom_id⟩⟩⟩⟩
  exact { }

include hf in
/-- **Transport of restricted objects is universally left adjointable** with that of all
objects. -/
theorem isUniversallyLeftAdjointable_operationTransport [Algebra ℚ k]
    [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    (hU : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport p hlift hfac (F.map f)))) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap (operationTransport
      (toBase F p Q) (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f)) := by
  let L := squareLift hlift hfac hQ f
  let S := fiberProductSnd (operationTransport p hlift hfac (F.map f))
    ((toFibre hlift hfac hQ σ).comp (BasedFunctor.id _))
  have hL : Prestack.IsPointwiseEquivalence (ClassicalPrestack.deRhamMap L) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R _ => isEquivalence_fiber_squareLift hlift hfac hQ f hf R
  have hS : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap S) :=
    isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd hU _
  have he : ClassicalPrestack.deRhamMap (operationTransport (toBase F p Q)
      (exists_isHomLift hlift hQ) (existsUnique_factor hfac) f) =
        ClassicalPrestack.deRhamMap L ≫ ClassicalPrestack.deRhamMap S :=
    LanglandsSpectral.deRhamMap_comp' L S
  rw [he, Prestack.isUniversallyLeftAdjointable_iff_forall]
  exact fun A t => (Prestack.hasKeptUniversalArrows_comp_iff hL (ClassicalPrestack.deRhamMap S)
    t).2 (Prestack.isUniversallyLeftAdjointable_iff_forall.1 hS A t)

end RestrictedObject

end SatakeTheory.DisjointAction

end
