import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops

/-!
# Chains with a frame of the first bundle

A chain of modifications at one point with a coordinate and a frame of its first bundle is a family
of loops, up to arcs on the right: the other bundles.  These chains are a functor of sets on
algebras, and they are a torsor over all chains.

## Main definitions

* `SatakeTheory.OneLabel.framedChains k H n`: the prestack of chains of `n` bundles after a framed one.
* `SatakeTheory.OneLabel.framedToLoops`: the functor to all chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.OneLabel

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- Bundles on the disc with a coordinate, compared off the point with a framed one: a loop for each
of them. -/
structure FramedChain (n : ℕ) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The loops. -/
  loop : Fin n → LoopGroup k H base

namespace FramedChain

variable {k H} {n : ℕ}

/-- A map of the algebras is one of framed chains when it changes the loops by arcs. -/
@[ext]
structure Hom (P Q : FramedChain k H n) where
  /-- The map of the algebras. -/
  base : P.base ⟶ Q.base
  isArc (i : Fin n) : (Q.loop i)⁻¹ * (DiscChange.ofUnit base 1).loops H (P.loop i) ∈
    (ArcGroup.toLoopGroup k H Q.base).range

instance : Category (FramedChain k H n) where
  Hom := Hom
  id P := ⟨𝟙 P.base, fun i => by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, inv_mul_cancel]
    exact one_mem _⟩
  comp {P Q R} f g := ⟨f.base ≫ g.base, fun i => by
    obtain ⟨a, ha⟩ := f.isArc i
    have h := mul_mem (g.isArc i) (⟨_, ((DiscChange.ofUnit g.base 1).loops_toLoopGroup H a).symm⟩ :
      (DiscChange.ofUnit g.base 1).loops H (ArcGroup.toLoopGroup k H Q.base a) ∈
        (ArcGroup.toLoopGroup k H R.base).range)
    rw [ha, map_mul, map_inv] at h
    rw [DiscChange.ofUnit_comp_one, DiscChange.loops_comp]
    convert h using 1
    group⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The chain over another algebra. -/
def push (P : FramedChain k H n) {S : CommAlgCat.{u} k} (φ : P.base ⟶ S) : FramedChain k H n :=
  ⟨S, fun i => (DiscChange.ofUnit φ 1).loops H (P.loop i)⟩

/-- The map to it. -/
def toPush (P : FramedChain k H n) {S : CommAlgCat.{u} k} (φ : P.base ⟶ S) : P ⟶ P.push φ :=
  have h (g : LoopGroup k H S) : g⁻¹ * g ∈ (ArcGroup.toLoopGroup k H S).range := by
    rw [inv_mul_cancel]
    exact one_mem _
  ⟨φ, fun _ => h _⟩

/-- Morphisms factor uniquely along maps of algebras. -/
theorem existsUnique_hom {P Q R : FramedChain k H n} (f : P ⟶ Q) (φ : Q.base ⟶ R.base) (g : P ⟶ R)
    (h : Hom.base g = Hom.base f ≫ φ) : ∃! χ : Q ⟶ R, Hom.base χ = φ ∧ f ≫ χ = g := by
  refine ⟨⟨φ, fun i => ?_⟩, ⟨rfl, Hom.ext h.symm⟩, fun χ hχ => Hom.ext hχ.1⟩
  obtain ⟨a, ha⟩ := Hom.isArc f i
  have h' := mul_mem (Hom.isArc g i) (inv_mem (⟨_, ((DiscChange.ofUnit φ 1).loops_toLoopGroup H
    a).symm⟩ : (DiscChange.ofUnit φ 1).loops H (ArcGroup.toLoopGroup k H Q.base a) ∈
      (ArcGroup.toLoopGroup k H R.base).range))
  rw [ha, h, DiscChange.ofUnit_comp_one, DiscChange.loops_comp, map_mul, map_inv] at h'
  convert h' using 1
  group

variable (k H n) in
/-- The framed chains over all algebras. -/
@[reducible] def overAlgebras : BasedCategory (CommAlgCat.{u} k) :=
  BasedCategory.ofFunctor
    { obj := fun P : FramedChain k H n => P.base
      map := fun f => Hom.base f }

variable (k H n) in
/-- **The chain of the framed bundle and the others.** -/
def chain : overAlgebras k H n ⥤ᵇ LoopChain.overAlgebras k H (Fin (n + 1)) where
  toFunctor :=
    { obj := fun P : FramedChain k H n => (⟨P.base, Fin.cons 1 P.loop⟩ : LoopChain k H _)
      map := fun {P Q} f => (⟨DiscChange.ofUnit (Hom.base f) 1, 1, fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · change (1 : LoopGroup k H Q.base)⁻¹ * 1 * (DiscChange.ofUnit (Hom.base f) 1).loops H 1 ∈ _
          rw [map_one, mul_one, inv_one, mul_one]
          exact one_mem _
        · change (Q.loop i)⁻¹ * 1 * (DiscChange.ofUnit (Hom.base f) 1).loops H (P.loop i) ∈ _
          rw [mul_one]
          exact Hom.isArc f i⟩ :
            LoopChain.Hom ⟨P.base, Fin.cons 1 P.loop⟩ ⟨Q.base, Fin.cons 1 Q.loop⟩)
      map_id := fun P => LoopChain.Hom.ext DiscChange.ofUnit_id_one rfl
      map_comp := fun {P Q R} f g => LoopChain.Hom.ext (DiscChange.ofUnit_comp_one _ _) (by
        change (1 : LoopGroup k H R.base) = 1 * (DiscChange.ofUnit (Hom.base g) 1).loops H 1
        rw [map_one, one_mul]) }
  w := rfl

end FramedChain

/-- The prestack of chains with a framed first bundle. -/
def framedChains (n : ℕ) : ClassicalPrestack k where
  toBasedCategory := FramedChain.overAlgebras k H n
  exists_lift P _ φ := ⟨FramedChain.push P φ, FramedChain.toPush P φ, IsHomLift.map
    (FramedChain.overAlgebras k H n).p (FramedChain.toPush P φ : P ⟶ FramedChain.push P φ)⟩
  isStronglyCocartesian f := ClassicalPrestack.isStronglyCocartesian_of_unique _ f
    fun φ g h => FramedChain.existsUnique_hom f φ g h

/-- **Framed chains are chains.** -/
@[reducible] def framedToLoops (n : ℕ) :
    (framedChains k H n).toBasedCategory ⥤ᵇ (loopPrestack k H (Fin (n + 1))).toBasedCategory :=
  FramedChain.chain k H n

end SatakeTheory.OneLabel

end
