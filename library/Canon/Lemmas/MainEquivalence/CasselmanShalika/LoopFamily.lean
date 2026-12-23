import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction

/-!
# Families of loops

Loops at the points of a prestack, natural in the points, give points of the affine Grassmannian,
and they translate it.

## Main definitions

* `SatakeTheory.OneLabel.LoopFamily H Z`: families of loops over `Z`.
* `SatakeTheory.OneLabel.LoopFamily.ofLoop`: the family of a loop over an algebra.
* `SatakeTheory.OneLabel.LoopFamily.ofGround`: the family over a point of a loop over `k`.
* `SatakeTheory.OneLabel.LoopFamily.point`: the points of the affine Grassmannian.
* `SatakeTheory.OneLabel.LoopFamily.translate`: the translation of chains with a framed first bundle.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry
open DerivedGeometry.ClassicalPrestack (ofFunctor)

namespace SatakeTheory.OneLabel

variable {k : Type u} [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- Loops at the points of a prestack, natural in the points. -/
structure LoopFamily (Z : ClassicalPrestack k) where
  /-- The loop at a point. -/
  loop (z : Z.obj) : LoopGroup k H (Z.p.obj z)
  loops_loop {z z' : Z.obj} (f : z ⟶ z') :
    (DiscChange.ofUnit (Z.p.map f) 1).loops H (loop z) = loop z'

namespace LoopFamily

variable {H} {Z : ClassicalPrestack k}

/-- The family of the images of a loop over an algebra. -/
def ofLoop {A : CommAlgCat.{u} k} (g : LoopGroup k H A) :
    LoopFamily H (ofFunctor (coyoneda.obj (op A))) where
  loop z := (DiscChange.ofUnit z.2 1).loops H g
  loops_loop {z z'} f := by
    have h : z.2 ≫ f.1 = z'.2 := f.2
    rw [← h, DiscChange.ofUnit_comp_one]
    rfl

private theorem loops_ofId {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : LoopGroup k H (CommAlgCat.of k k)) :
    (DiscChange.ofUnit f 1).loops H
        ((DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k R)) 1).loops H g) =
      (DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k S)) 1).loops H g := by
  have h : CommAlgCat.ofHom (Algebra.ofId k R) ≫ f = CommAlgCat.ofHom (Algebra.ofId k S) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  rw [← h, DiscChange.ofUnit_comp_one]
  rfl

/-- The family over a point of a loop over the ground ring. -/
def ofGround (g : LoopGroup k H (CommAlgCat.of k k)) : LoopFamily H (ClassicalPrestack.base k) where
  loop (R : CommAlgCat.{u} k) :=
    (DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k R)) 1).loops H g
  loops_loop f := loops_ofId f g

variable (u : LoopFamily H Z)

/-- The classes of the loops in the affine Grassmannian. -/
def point : Z.toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory where
  toFunctor :=
    { obj := fun z => (⟨Z.p.obj z, fun _ => u.loop z⟩ : FramedChain k H 1)
      map := fun {z z'} f => (⟨Z.p.map f, fun _ => by
        rw [u.loops_loop, inv_mul_cancel]
        exact one_mem _⟩ : FramedChain.Hom ⟨_, fun _ => u.loop z⟩ ⟨_, fun _ => u.loop z'⟩)
      map_id := fun z => FramedChain.Hom.ext (Z.p.map_id z)
      map_comp := fun f g => FramedChain.Hom.ext (Z.p.map_comp f g) }
  w := rfl

omit u in
private theorem inv_mul_loops_mem_range {R R' S S' : CommAlgCat.{u} k} (e : S = R) (e' : S' = R')
    {φ : R ⟶ R'} {ψ : S ⟶ S'} (hψ : ψ = eqToHom e ≫ φ ≫ eqToHom e'.symm) {v : LoopGroup k H R}
    {v' : LoopGroup k H R'} (hv : (DiscChange.ofUnit φ 1).loops H v = v') {g : LoopGroup k H S}
    {g' : LoopGroup k H S'}
    (h : g'⁻¹ * (DiscChange.ofUnit ψ 1).loops H g ∈ (ArcGroup.toLoopGroup k H S').range) :
    (v' * (DiscChange.ofUnit (eqToHom e') 1).loops H g')⁻¹ * (DiscChange.ofUnit φ 1).loops H
        (v * (DiscChange.ofUnit (eqToHom e) 1).loops H g) ∈
      (ArcGroup.toLoopGroup k H R').range := by
  subst e e' hv
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id] at hψ
  subst hψ
  rw [eqToHom_refl, eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.ofUnit_id_one,
    DiscChange.loops_id, DiscChange.loops_id, map_mul]
  convert h using 1
  group

/-- **The translation of framed chains** by the loops of a family. -/
def translate (n : ℕ) : (Z.prod (framedChains k H n)).toBasedCategory ⥤ᵇ
    (framedChains k H n).toBasedCategory where
  toFunctor :=
    { obj := fun P => (⟨Z.p.obj P.fst, fun i => u.loop P.fst *
        (DiscChange.ofUnit (eqToHom P.base_eq) 1).loops H (P.snd.loop i)⟩ : FramedChain k H n)
      map := fun {P Q} f => ⟨Z.p.map f.fst, fun i => by
        have := ClassicalPrestack.FiberProductPoint.isHomLift_snd f
        exact inv_mul_loops_mem_range P.base_eq Q.base_eq
          (IsHomLift.fac' (framedChains k H n).p (Z.p.map f.fst) f.snd) (u.loops_loop f.fst)
          (FramedChain.Hom.isArc f.snd i)⟩
      map_id := fun z => FramedChain.Hom.ext (Z.p.map_id _)
      map_comp := fun f g => FramedChain.Hom.ext (Z.p.map_comp f.fst g.fst) }
  w := rfl

end LoopFamily

end SatakeTheory.OneLabel

end
