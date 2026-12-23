import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearCoordinates

/-!
# Linear stacks whose characters are not trivial

Let a torus act on an affine space by characters, some of which may be trivial. Add a factor to the
torus that acts on all coordinates by multiplication. Then no character is trivial, and the
quotient for the first torus is the line bundle of the character of the new factor, without its zero
section, over the quotient for the larger torus.

## Main definitions

* `WebsterWilliamson.linearStack.homogeneous`: the characters of the larger torus.
* `WebsterWilliamson.linearStack.scalingCharacter`: the character of the new factor.
* `WebsterWilliamson.linearStack.unitSection`: the map between the two quotients.

## Main results

* `WebsterWilliamson.linearStack.isAffineBundle_unitSection`: the two quotients agree.
* `WebsterWilliamson.linearStack.pullback_unitSection`: the coordinates agree.
-/

noncomputable section

namespace WebsterWilliamson

open QuotientStack

namespace linearStack

variable {ι κ : Type} (χ : ι → κ → ℤ)

/-- The characters of the torus with a new factor, which acts by multiplication. -/
def homogeneous (i : ι) (l : Option κ) : ℤ :=
  l.elim 1 (χ i)

theorem homogeneous_ne_zero (i : ι) : homogeneous χ i ≠ 0 := fun h ↦
  one_ne_zero (congrFun h none)

variable [Fintype κ]

theorem torusCharacter_homogeneous {A : Type*} [CommRing A] (i : ι) (t : Option κ → Aˣ) :
    torusCharacter (homogeneous χ) A i t = t none * torusCharacter χ A i fun l ↦ t (some l) := by
  simp [torusCharacter_apply, Fintype.prod_option, homogeneous]

variable (k : Type) [CommRing k]

/-- The character of the new factor. -/
def scalingCharacter : Character (linearStack (homogeneous χ) ∅ k) :=
  exponentCharacter (homogeneous χ) k ∅ fun l ↦ l.elim 1 0

theorem scalingCharacter_value {A : Type} [CommRing A] [Algebra k A] (t : Option κ → Aˣ) :
    (scalingCharacter χ k).value A t = t none := by
  refine (torusCharacter_apply _ _ _).trans ?_
  simp [Fintype.prod_option]

variable (κ) in
/-- The inclusion of the torus into the torus with a new factor. -/
def oneCons (A : Type*) [CommRing A] : (κ → Aˣ) →* (Option κ → Aˣ) :=
  MonoidHom.pi fun l ↦ l.elim 1 (Pi.evalMonoidHom fun _ ↦ Aˣ)

/-- The quotient by the torus as the line bundle of the character of the new factor without its zero
section. -/
def unitSection : Map (linearStack χ ∅ k) (scalingCharacter χ k).puncture where
  onGroup A _ _ := oneCons κ A
  onPoints x := (scalingCharacter χ k).point x 1
  onGroup_mapGroup f g := funext fun l ↦ by
    cases l
    · exact (map_one (Units.map f.toRingHom.toMonoidHom)).symm
    · rfl
  onPoints_mapPoint f x := Prod.ext rfl (map_one (Units.map f.toRingHom.toMonoidHom)).symm
  onPoints_smul {A} _ _ t x := by
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) ?_
    · exact congrArg (fun u : Aˣ ↦ u * (x : openPoints ∅ A).1 i)
        ((torusCharacter_homogeneous χ i (oneCons κ A t)).trans (one_mul _)).symm
    · exact ((congrArg (· * 1) (scalingCharacter_value χ k (oneCons κ A t))).trans (one_mul _)).symm

/-- The coordinates correspond. -/
theorem pullback_unitSection (i : ι) : ((coordinate (homogeneous χ) ∅ k i).pullback
    (scalingCharacter χ k).projection).pullback (unitSection χ k) = coordinate χ ∅ k i :=
  rfl

/-- The two quotients agree. -/
theorem isAffineBundle_unitSection : (unitSection χ k).IsAffineBundle Empty := by
  intro A _ _ y
  let v : openPoints (∅ : Set (Finset ι)) A := y.1
  let z : Aˣ := y.2
  let x {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (_ : Empty → C) :
      (linearStack χ ∅ k).Points C :=
    (⟨fun i ↦ f ((z⁻¹ : Aˣ) * v.1 i), fun _ h ↦ h.elim⟩ : openPoints (∅ : Set (Finset ι)) C)
  let h {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (_ : Empty → C) :
      (scalingCharacter χ k).puncture.Group C :=
    (fun l ↦ l.elim (Units.map f.toRingHom.toMonoidHom z) 1 : Option κ → Cˣ)
  refine ⟨_, _, Map.IsUniversal.of_family (φ := unitSection χ k) (y := y) (x := @x) (h := @h)
    (fun _ _ _ ↦ rfl) (fun g f _ ↦ funext fun l ↦ ?_) (fun {C} _ _ f _ ↦ ?_) ?_⟩
  · cases l
    · rfl
    · exact map_one (Units.map g.toRingHom.toMonoidHom)
  · let u : Option κ → Cˣ := fun l ↦ l.elim (Units.map f.toRingHom.toMonoidHom z) 1
    have hu : (fun l ↦ u (some l)) = 1 := rfl
    refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) ?_
    · change (torusCharacter (homogeneous χ) C i u : C) * f ((z⁻¹ : Aˣ) * v.1 i) = f (v.1 i)
      rw [torusCharacter_homogeneous, hu, map_one, mul_one]
      change f z * f _ = _
      rw [← map_mul, z.mul_inv_cancel_left]
    · exact (congrArg (· * 1) (scalingCharacter_value χ k u)).trans (mul_one _)
  · intro C _ _ f x' h' hx'
    let t : Option κ → Cˣ := h'
    let w : openPoints (∅ : Set (Finset ι)) C := x'
    have ht : t none = Units.map f.toRingHom.toMonoidHom z :=
      ((mul_one _).trans (scalingCharacter_value χ k t)).symm.trans (congrArg Prod.snd hx')
    have hw (i : ι) : (torusCharacter (homogeneous χ) C i t : C) * w.1 i = f (v.1 i) :=
      congrFun (congrArg Subtype.val (congrArg Prod.fst hx')) i
    refine ⟨(Empty.elim, fun l ↦ t (some l)), ⟨Subtype.ext (funext fun i ↦ ?_), funext fun l ↦ ?_⟩,
      fun σ hσ ↦ Prod.ext (funext fun i ↦ i.elim) (funext fun l ↦ ?_)⟩
    · change (torusCharacter χ C i fun l ↦ t (some l) : C) * w.1 i = f ((z⁻¹ : Aˣ) * v.1 i)
      rw [map_mul, ← hw, torusCharacter_homogeneous, ht, Units.val_mul, mul_assoc]
      change _ = f _ * (f z * _)
      rw [← mul_assoc, ← map_mul, z.inv_mul, map_one, one_mul]
    · cases l
      · exact (mul_one _).trans ht.symm
      · exact one_mul _
    · exact (one_mul _).symm.trans (congrFun hσ.2 (some l))

end linearStack

end WebsterWilliamson
