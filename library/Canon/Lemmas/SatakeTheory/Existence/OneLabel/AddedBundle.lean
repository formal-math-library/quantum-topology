import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopPrestack

/-!
# One more bundle in the chains of a prestack

The points of a prestack with chains of loops, with one more loop each, form a prestack: the strict
fibre product with the chains with one more bundle.

## Main definitions

* `SatakeTheory.OneLabel.addedBundle ℓ`, with `SatakeTheory.OneLabel.addedPoint` and
  `SatakeTheory.OneLabel.addedChain`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.OneLabel

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {I : Type}
  {T : ClassicalPrestack k}

/-- The chain of loops of a point. -/
abbrev chainAt (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (a : T.obj) :
    LoopChain k H I :=
  ℓ.obj a

/-- The morphism of chains of a morphism of points. -/
abbrev chainHom (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) {a b : T.obj} (f : a ⟶ b) :
    LoopChain.Hom (chainAt ℓ a) (chainAt ℓ b) :=
  ℓ.map f

/-- A point whose chain of loops has one more bundle. -/
structure AddedBundle (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) where
  /-- The point. -/
  point : T.obj
  /-- The frame of the new bundle. -/
  loop : LoopGroup k H (chainAt ℓ point).base

namespace AddedBundle

variable {ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I}

/-- The chain with the new bundle. -/
def chain (x : AddedBundle ℓ) : LoopChain k H (Option I) where
  base := (chainAt ℓ x.point).base
  loop o := o.elim x.loop (chainAt ℓ x.point).loop

/-- A morphism of points that changes the frame of the new bundle by an arc. -/
@[ext]
structure Hom (x y : AddedBundle ℓ) where
  /-- The morphism of points. -/
  point : x.point ⟶ y.point
  isArc : y.loop⁻¹ * (chainHom ℓ point).shift * (chainHom ℓ point).change.loops H x.loop ∈
      (ArcGroup.toLoopGroup k H (chainAt ℓ y.point).base).range

variable {x y z : AddedBundle ℓ}

/-- The morphism of chains. -/
def Hom.chain (f : Hom x y) : x.chain ⟶ y.chain where
  change := (chainHom ℓ f.point).change
  shift := (chainHom ℓ f.point).shift
  isArc o := match o with
    | none => f.isArc
    | some i => (chainHom ℓ f.point).isArc i

/-- A morphism of points with a morphism of chains. -/
def Hom.mk' (f : x.point ⟶ y.point) (c : x.chain ⟶ y.chain)
    (h : (LoopChain.restrict some).map c = ℓ.map f) : Hom x y :=
  ⟨f, by
    have := LoopChain.Hom.isArc c none
    rw [show chainHom ℓ f = (LoopChain.restrict some).map c from h.symm]
    exact this⟩

instance : Category (AddedBundle ℓ) where
  Hom := Hom
  id x := Hom.mk' (𝟙 x.point) (𝟙 x.chain)
    (((LoopChain.restrict some).map_id _).trans (ℓ.map_id _).symm)
  comp f g := Hom.mk' (f.point ≫ g.point) (f.chain ≫ g.chain) (ℓ.map_comp f.point g.point).symm
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (ℓ) in
/-- The point under it. -/
def forget : AddedBundle ℓ ⥤ T.obj where
  obj x := x.point
  map f := Hom.point f

/-- The chains with the new bundle. -/
def toChain : AddedBundle ℓ ⥤ LoopChain k H (Option I) where
  obj x := x.chain
  map f := Hom.chain f
  map_id x := LoopChain.Hom.ext
    (congrArg (fun c : LoopChain.Hom (chainAt ℓ _) (chainAt ℓ _) => c.change) (ℓ.map_id x.point))
    (congrArg (fun c : LoopChain.Hom (chainAt ℓ _) (chainAt ℓ _) => c.shift) (ℓ.map_id x.point))
  map_comp f g := LoopChain.Hom.ext
    (congrArg (fun c : LoopChain.Hom (chainAt ℓ _) (chainAt ℓ _) => c.change)
      (ℓ.map_comp (Hom.point f) (Hom.point g)))
    (congrArg (fun c : LoopChain.Hom (chainAt ℓ _) (chainAt ℓ _) => c.shift)
      (ℓ.map_comp (Hom.point f) (Hom.point g)))

/-- Morphisms that change the new frame by an arc cancel. -/
theorem isArc_of_comp (f : x ⟶ y) (f' : x ⟶ z) {χ : y.point ⟶ z.point}
    (h : Hom.point f ≫ χ = Hom.point f') :
    z.loop⁻¹ * (chainHom ℓ χ).shift * (chainHom ℓ χ).change.loops H y.loop ∈
      (ArcGroup.toLoopGroup k H (chainAt ℓ z.point).base).range := by
  obtain ⟨a, ha⟩ := Hom.isArc f
  let c := (chainHom ℓ χ).change
  have h' := mul_mem (Hom.isArc f') (inv_mem (⟨_, (c.loops_toLoopGroup H a).symm⟩ :
    c.loops H (ArcGroup.toLoopGroup k H _ a) ∈
      (ArcGroup.toLoopGroup k H (chainAt ℓ z.point).base).range))
  rw [← h, show chainHom ℓ (Hom.point f ≫ χ) = ℓ.map (Hom.point f) ≫ ℓ.map χ from ℓ.map_comp _ _,
    ha, map_mul, map_mul, map_inv] at h'
  convert h' using 1
  change _ * _ * c.loops H y.loop = _ * ((chainHom ℓ χ).shift * c.loops H
    (chainHom ℓ (Hom.point f)).shift) * c.loops H ((chainHom ℓ (Hom.point f)).change.loops H
      x.loop) * _
  group

end AddedBundle

/-- The points whose chain of loops has one more bundle, as a prestack. -/
def addedBundle (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (AddedBundle.forget ℓ ⋙ T.p)
  exists_lift x S f := by
    obtain ⟨b, φ, hφ⟩ := T.exists_lift x.point (f : T.p.obj x.point ⟶ S)
    let y : AddedBundle ℓ := ⟨b, (chainHom ℓ φ).shift * (chainHom ℓ φ).change.loops H x.loop⟩
    let m : x ⟶ y := (⟨φ, by
      change (_ * _)⁻¹ * _ * _ ∈ _
      rw [mul_assoc, inv_mul_cancel]
      exact one_mem _⟩ : AddedBundle.Hom x y)
    exact ⟨y, m, IsHomLift.of_fac' (AddedBundle.forget ℓ ⋙ T.p) f m rfl
      (@IsHomLift.codomain_eq _ _ _ _ T.p _ _ _ _ _ φ hφ)
      (@IsHomLift.fac' _ _ _ _ T.p _ _ _ _ _ φ hφ)⟩
  isStronglyCocartesian {x y} f :=
    ClassicalPrestack.isStronglyCocartesian_of_unique _ f fun {z} g f' h => by
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ :=
        T.existsUnique_factor (AddedBundle.Hom.point f) (AddedBundle.Hom.point f') g h.symm
      exact ⟨AddedBundle.Hom.mk χ (AddedBundle.isArc_of_comp f f' hc),
        ⟨hχ, AddedBundle.Hom.ext hc⟩, fun χ' hχ' => AddedBundle.Hom.ext
          (hu (AddedBundle.Hom.point χ') ⟨hχ'.1, congrArg AddedBundle.Hom.point hχ'.2⟩)⟩

/-- The points under them. -/
def addedPoint (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) :
    (addedBundle ℓ).toBasedCategory ⥤ᵇ T.toBasedCategory where
  toFunctor := AddedBundle.forget ℓ
  w := rfl

/-- Their chains with the new bundle. -/
def addedChain (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) :
    (addedBundle ℓ).toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H (Option I) where
  toFunctor := AddedBundle.toChain
  w := congrArg (AddedBundle.forget ℓ ⋙ ·) ℓ.w

theorem addedChain_restrict (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) :
    (addedChain ℓ).comp (LoopChain.restrict some) = (addedPoint ℓ).comp ℓ :=
  rfl

end SatakeTheory.OneLabel
end
