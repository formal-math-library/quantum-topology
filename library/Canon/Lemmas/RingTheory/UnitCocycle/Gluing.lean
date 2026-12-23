import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Cocycles of units on a category over algebras

A functor `B` from a category to commutative algebras has cocycles of units: a unit at the target
of each morphism, multiplicative under composition.  If the morphisms factor over factorisations
of the maps of algebras, the algebra of every object has localisations lifting to morphisms, and a
class of objects closed under morphisms covers every object locally, a cocycle that is a
coboundary between objects of the class is a coboundary everywhere: the local units glue by the
sheaf property of the structure sheaf.

## Main definitions

* `UnitCocycle.push B f`, `UnitCocycle.IsCocycle B c`, `UnitCocycle.IsCoboundaryOn B P c`.

## Main results

* `UnitCocycle.IsCocycle.isCoboundaryOn_of_cover`.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace UnitCocycle

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] (B : C ⥤ CommAlgCat.{u} k)

/-- A unit pushed along a morphism. -/
abbrev push {p q : C} (f : p ⟶ q) : (B.obj p)ˣ →* (B.obj q)ˣ :=
  Units.map (B.map f).hom.toRingHom.toMonoidHom

theorem push_push {p q r : C} (f : p ⟶ q) (g : q ⟶ r) (a : (B.obj p)ˣ) :
    push B g (push B f a) = push B (f ≫ g) a :=
  Units.ext (ConcreteCategory.congr_hom (B.map_comp f g) (a : B.obj p)).symm

/-- A cocycle of units: a unit at the target of each morphism, multiplicative under
composition. -/
def IsCocycle (c : ∀ ⦃p q : C⦄, (p ⟶ q) → (B.obj q)ˣ) : Prop :=
  ∀ ⦃p q r : C⦄ (f : p ⟶ q) (g : q ⟶ r), c (f ≫ g) = push B g (c f) * c g

/-- The cocycle is a coboundary on the morphisms between objects of the class. -/
def IsCoboundaryOn (P : C → Prop) (c : ∀ ⦃p q : C⦄, (p ⟶ q) → (B.obj q)ˣ) : Prop :=
  ∃ u : ∀ p, (B.obj p)ˣ, ∀ ⦃p q : C⦄ (f : p ⟶ q), P p → P q → c f = (push B f (u p))⁻¹ * u q

/-- A map out of a localisation over the map to its source. -/
theorem exists_lift_away {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {a : R}
    (φ : R →+* S) (h : let := φ.toAlgebra; IsLocalization.Away a S) (ψ : R →+* T)
    (hψ : IsUnit (ψ a)) : ∃ χ : S →+* T, χ.comp φ = ψ ∧ ∀ χ' : S →+* T, χ'.comp φ = ψ → χ' = χ := by
  let := φ.toAlgebra
  have : IsLocalization.Away a S := h
  exact ⟨IsLocalization.Away.lift a hψ, IsLocalization.Away.lift_comp a hψ, fun χ' h' =>
    IsLocalization.ringHom_ext (Submonoid.powers a)
      (h'.trans (IsLocalization.Away.lift_comp a hψ).symm)⟩

/-- A map of rings that is a localisation at an element makes it a unit. -/
theorem isUnit_of_away {R S : Type*} [CommRing R] [CommRing S] {a : R} (φ : R →+* S)
    (h : let := φ.toAlgebra; IsLocalization.Away a S) : IsUnit (φ a) := by
  let := φ.toAlgebra
  have : IsLocalization.Away a S := h
  exact IsLocalization.Away.algebraMap_isUnit a

/-- Elements agreeing in localisations at elements generating the unit ideal are equal. -/
theorem eq_of_forall_away {R : Type*} [CommRing R] {s : Set R} (hs : Ideal.span s = ⊤) {x y : R}
    {S : s → Type*} [∀ a, CommRing (S a)] (φ : ∀ a, R →+* S a)
    (h : ∀ a, let := (φ a).toAlgebra; IsLocalization.Away (a : R) (S a))
    (e : ∀ a, φ a x = φ a y) : x = y := by
  refine Localization.algebraMap_injective_of_span_eq_top s hs (funext fun a => ?_)
  obtain ⟨χ, hχ, -⟩ := exists_lift_away (φ a) (h a) (algebraMap R (Localization.Away (a : R)))
    (IsLocalization.Away.algebraMap_isUnit (a : R))
  exact ((RingHom.congr_fun hχ x).symm.trans (congrArg χ (e a))).trans (RingHom.congr_fun hχ y)

/-- **Units glue**: units of localisations at elements generating the unit ideal that agree in
some localisation at each product come from a unit. -/
theorem exists_unit_of_away {R : Type u} [CommRing R] {s : Set R} (hs : Ideal.span s = ⊤)
    {S : s → Type u} [∀ a, CommRing (S a)] (φ : ∀ a, R →+* S a)
    (hφ : ∀ a, let := (φ a).toAlgebra; IsLocalization.Away (a : R) (S a)) (x : ∀ a, (S a)ˣ)
    (hx : ∀ a b : s, ∃ (T : Type u) (_ : CommRing T) (ψ : R →+* T)
      (_ : let := ψ.toAlgebra; IsLocalization.Away (a * b : R) T) (χa : S a →+* T)
      (χb : S b →+* T), χa.comp (φ a) = ψ ∧ χb.comp (φ b) = ψ ∧
        Units.map χa.toMonoidHom (x a) = Units.map χb.toMonoidHom (x b)) :
    ∃ U : Rˣ, ∀ a, Units.map (φ a).toMonoidHom U = x a := by
  have hchoice : ∀ a : s, ∃ σ : S a →+* Localization.Away (a : R),
      σ.comp (φ a) = algebraMap R _ ∧ Function.Injective σ := fun a => by
    obtain ⟨σ, hσ, -⟩ := exists_lift_away (φ a) (hφ a) (algebraMap R (Localization.Away (a : R)))
      (IsLocalization.Away.algebraMap_isUnit (a : R))
    obtain ⟨χ, -, huniq⟩ := exists_lift_away (φ a) (hφ a) (φ a) (isUnit_of_away _ (hφ a))
    let τ : Localization.Away (a : R) →+* S a :=
      IsLocalization.Away.lift (S := Localization.Away (a : R)) (a : R) (isUnit_of_away _ (hφ a))
    have e : τ.comp σ = RingHom.id _ := (huniq (τ.comp σ) (by
      rw [RingHom.comp_assoc, hσ]; exact IsLocalization.Away.lift_comp _ _)).trans
        (huniq (RingHom.id _) (RingHom.id_comp _)).symm
    exact ⟨σ, hσ, Function.LeftInverse.injective (g := τ) (RingHom.congr_fun e)⟩
  choose σ hσ hσi using hchoice
  have compat : ∀ a b : s, ∀ (y : S a) (y' : S b),
      (∀ {T : Type u} [CommRing T] (ψ : R →+* T) (χa : S a →+* T) (χb : S b →+* T),
        χa.comp (φ a) = ψ → χb.comp (φ b) = ψ →
        Units.map χa.toMonoidHom (x a) = Units.map χb.toMonoidHom (x b) → χa y = χb y') →
      IsLocalization.Away.awayToAwayRight (P := Localization.Away (a * b : R)) (a : R) b (σ a y) =
        IsLocalization.Away.awayToAwayLeft (P := Localization.Away (a * b : R)) (b : R) a
          (σ b y') := by
    intro a b y y' h
    obtain ⟨T, _, ψ, hψ, χa, χb, hχa, hχb, hab⟩ := hx a b
    have hu : IsUnit (algebraMap R (Localization.Away (a * b : R)) (a * b : R)) :=
      IsLocalization.Away.algebraMap_isUnit _
    obtain ⟨τ, hτ, -⟩ := exists_lift_away ψ hψ (algebraMap R (Localization.Away (a * b : R))) hu
    rw [map_mul] at hu
    obtain ⟨_, -, ua⟩ := exists_lift_away (φ a) (hφ a)
      (algebraMap R (Localization.Away (a * b : R))) (isUnit_of_mul_isUnit_left hu)
    obtain ⟨_, -, ub⟩ := exists_lift_away (φ b) (hφ b)
      (algebraMap R (Localization.Away (a * b : R))) (isUnit_of_mul_isUnit_right hu)
    have ea := (ua ((IsLocalization.Away.awayToAwayRight (S := Localization.Away (a : R))
      (P := Localization.Away (a * b : R)) (a : R) (b : R)).comp (σ a)) (by
      rw [RingHom.comp_assoc, hσ a]
      exact RingHom.ext fun z => IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away (a : R))
        (P := Localization.Away (a * b : R)) (a : R) (b : R) z)).trans
      (ua (τ.comp χa) (by rw [RingHom.comp_assoc, hχa, hτ])).symm
    have eb := (ub ((IsLocalization.Away.awayToAwayLeft (S := Localization.Away (b : R))
      (P := Localization.Away (a * b : R)) (b : R) (a : R)).comp (σ b)) (by
      rw [RingHom.comp_assoc, hσ b]
      exact RingHom.ext fun z => IsLocalization.Away.awayToAwayLeft_eq (S := Localization.Away (b : R))
        (P := Localization.Away (a * b : R)) (b : R) (a : R) z)).trans
      (ub (τ.comp χb) (by rw [RingHom.comp_assoc, hχb, hτ])).symm
    exact (RingHom.congr_fun ea y).trans
      ((congrArg τ (h ψ χa χb hχa hχb hab)).trans (RingHom.congr_fun eb y').symm)
  obtain ⟨r, hr, -⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs
    (fun a => σ a (x a : S a)) fun a b =>
      compat a b (x a : S a) (x b : S b) fun _ _ _ _ _ h => congrArg Units.val h
  obtain ⟨r', hr', -⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top s hs
    (fun a => σ a ((x a)⁻¹ : (S a)ˣ)) fun a b =>
      compat a b ((x a)⁻¹ : (S a)ˣ) ((x b)⁻¹ : (S b)ˣ) fun _ _ _ _ _ h =>
        congrArg Units.val (((map_inv _ _).trans (congrArg _ h)).trans (map_inv _ _).symm)
  have hrr' : r * r' = 1 := Localization.algebraMap_injective_of_span_eq_top s hs
    (funext fun a => by
      change algebraMap R (Localization.Away (a : R)) (r * r') = algebraMap R _ 1
      rw [map_mul, hr a, hr' a, ← map_mul, Units.mul_inv, map_one, map_one])
  exact ⟨⟨r, r', hrr', by rw [mul_comm, hrr']⟩, fun a => Units.ext (hσi a
    ((RingHom.congr_fun (hσ a) r).trans (hr a)))⟩

variable {B}

/-- A map of algebras over two morphisms from one object lifts to a morphism. -/
theorem exists_hom_of_comp
    (hfac : ∀ ⦃p q q' : C⦄ (f : p ⟶ q) (f' : p ⟶ q') (h : B.obj q ⟶ B.obj q'),
      B.map f ≫ h = B.map f' → ∃ m : q ⟶ q', B.map m = h ∧ f ≫ m = f')
    {p q z : C} (g : p ⟶ q) (n : p ⟶ z) (χ : B.obj q →+* B.obj z)
    (hχ : χ.comp (B.map g).hom.toRingHom = (B.map n).hom.toRingHom) :
    ∃ m : q ⟶ z, (B.map m).hom.toRingHom = χ ∧ g ≫ m = n := by
  let h : B.obj q ⟶ B.obj z := CommAlgCat.ofHom
    { χ with
      commutes' := fun t => by
        have := RingHom.congr_fun hχ (algebraMap k (B.obj p) t)
        simpa using this }
  obtain ⟨m, hm, hgm⟩ := hfac g n h
    (CommAlgCat.hom_ext (AlgHom.ext fun y => RingHom.congr_fun hχ y))
  exact ⟨m, by rw [hm]; rfl, hgm⟩

/-- **A cocycle that is a coboundary on a class covering every object is a coboundary.** -/
theorem IsCocycle.isCoboundaryOn_of_cover {c : ∀ ⦃p q : C⦄, (p ⟶ q) → (B.obj q)ˣ}
    (hc : IsCocycle B c) {P : C → Prop}
    (hfac : ∀ ⦃p q q' : C⦄ (f : p ⟶ q) (f' : p ⟶ q') (h : B.obj q ⟶ B.obj q'),
      B.map f ≫ h = B.map f' → ∃ m : q ⟶ q', B.map m = h ∧ f ≫ m = f')
    (haway : ∀ (p : C) (a : B.obj p), ∃ (q : C) (g : p ⟶ q),
      let := (B.map g).hom.toRingHom.toAlgebra; IsLocalization.Away a (B.obj q))
    (hclosed : ∀ ⦃p q : C⦄, (p ⟶ q) → P p → P q)
    (hcover : ∀ p : C, ∃ s : Set (B.obj p), Ideal.span s = ⊤ ∧ ∀ a ∈ s, ∃ (q : C) (g : p ⟶ q),
      P q ∧ let := (B.map g).hom.toRingHom.toAlgebra; IsLocalization.Away a (B.obj q))
    (hP : IsCoboundaryOn B P c) : IsCoboundaryOn B (fun _ => True) c := by
  obtain ⟨u, hu⟩ := hP
  -- the value wanted at the target of a morphism into the class
  let w : ∀ ⦃p q : C⦄, (p ⟶ q) → (B.obj q)ˣ := fun p q g => (c g)⁻¹ * u q
  have hw : ∀ ⦃p q z : C⦄ (g : p ⟶ q) (m : q ⟶ z), P q → w (g ≫ m) = push B m (w g) := by
    intro p q z g m hq
    simp only [w, hc g m, map_mul, map_inv, hu m hq (hclosed m hq)]
    simp [mul_comm, mul_left_comm]
  have main : ∀ p : C, ∃ U : (B.obj p)ˣ, ∀ ⦃q : C⦄ (g : p ⟶ q), P q → push B g U = w g := by
    intro p
    obtain ⟨s, hs, hsq⟩ := hcover p
    choose q g hq hg using hsq
    obtain ⟨U, hU⟩ := exists_unit_of_away hs (S := fun a => B.obj (q a a.2))
      (fun a => (B.map (g a a.2)).hom.toRingHom) (fun a => hg a a.2)
      (fun a => w (g a a.2)) fun a b => by
        obtain ⟨z, n, hn⟩ := haway p (a * b : B.obj p)
        have hab := isUnit_of_away _ hn
        rw [map_mul] at hab
        obtain ⟨χa, hχa, -⟩ := exists_lift_away _ (hg a a.2) (B.map n).hom.toRingHom
          (isUnit_of_mul_isUnit_left hab)
        obtain ⟨χb, hχb, -⟩ := exists_lift_away _ (hg b b.2) (B.map n).hom.toRingHom
          (isUnit_of_mul_isUnit_right hab)
        obtain ⟨ma, rfl, hga⟩ := exists_hom_of_comp hfac _ _ χa hχa
        obtain ⟨mb, rfl, hgb⟩ := exists_hom_of_comp hfac _ _ χb hχb
        refine ⟨B.obj z, inferInstance, _, hn, _, _, hχa, hχb, ?_⟩
        change push B ma (w (g a a.2)) = push B mb (w (g b b.2))
        rw [← hw _ _ (hq a a.2), ← hw _ _ (hq b b.2), hga, hgb]
    refine ⟨U, fun q₀ g₀ hq₀ => Units.ext ?_⟩
    -- compare on the cover of the target
    let s' : Set (B.obj q₀) := (B.map g₀).hom.toRingHom '' s
    have hs' : Ideal.span s' = ⊤ := by rw [← Ideal.map_span, hs, Ideal.map_top]
    choose z n hn using fun b : s' => haway q₀ b
    refine eq_of_forall_away hs' (fun b => (B.map (n b)).hom.toRingHom) hn fun b => ?_
    obtain ⟨_, a, ha, rfl⟩ := b
    let n₀ := n ⟨_, a, ha, rfl⟩
    obtain ⟨χ, hχ, -⟩ := exists_lift_away _ (hg a ha) (B.map (g₀ ≫ n₀)).hom.toRingHom
      (by
        have e : (B.map (g₀ ≫ n₀)).hom.toRingHom a =
            (B.map n₀).hom.toRingHom ((B.map g₀).hom.toRingHom a) :=
          ConcreteCategory.congr_hom (B.map_comp g₀ n₀) a
        rw [e]
        exact isUnit_of_away _ (hn ⟨_, a, ha, rfl⟩))
    obtain ⟨m, rfl, hgm⟩ := exists_hom_of_comp hfac _ _ χ hχ
    have key : push B n₀ (push B g₀ U) = push B n₀ (w g₀) := by
      rw [push_push, ← hgm, ← push_push,
        show push B (g a ha) U = w (g a ha) from hU ⟨a, ha⟩, ← hw _ _ (hq a ha), hgm, hw _ _ hq₀]
    exact congrArg Units.val key
  choose U hU using main
  refine ⟨U, fun p p' f _ _ => ?_⟩
  obtain ⟨s, hs, hsq⟩ := hcover p'
  choose q g hq hg using hsq
  suffices push B f (U p) * c f = U p' by rw [← this, inv_mul_cancel_left]
  refine Units.ext (eq_of_forall_away hs (fun a => (B.map (g a a.2)).hom.toRingHom)
    (fun a => hg a a.2) fun a => congrArg Units.val
      (?_ : push B (g a a.2) (push B f (U p) * c f) = push B (g a a.2) (U p')))
  rw [map_mul, push_push, hU p _ (hq a a.2), hU p' _ (hq a a.2)]
  simp only [w, hc f (g a a.2), mul_inv_rev]
  rw [mul_right_comm _ (u _), inv_mul_cancel_right]

end UnitCocycle

end
