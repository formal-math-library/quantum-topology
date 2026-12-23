import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.ReducedTargets
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.StrictPairs
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.ChainPoints

/-!
# Chosen lifts and strict points, for cheap affine points

A chain of tuples of D-modules with points of finite type of its last scheme gives strict points
and, through the reductions, affine points at chosen lifts.  At each tuple the two points agree on
the reduction, so they are isomorphic by identities of the tuples and algebras.

## Main definitions and results

* `SatakeTheory.SmoothCrystalsLight.strictToAffine`: strict points as affine points;
* `SatakeTheory.SmoothCrystalsLight.AffineCrystalPoint.exists_iso_of_reducedData`: points that agree
  on the reduction are isomorphic;
* `SatakeTheory.SmoothCrystalsLight.reductionPairs.chainAt_reducedData`: the chosen lifts and the
  strict points agree on the reductions.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeAlgebras)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- Strict points as affine points. -/
def strictToAffine (hP : P ≤ qcsSchemes k) : DTuplePoint hP ⥤ AffineCrystalPoint P :=
  IndexedCrystalPoint.functorMk (Comma.fst _ _) (Comma.snd _ _)
    (fun z => z.hom.unop.hom) (fun θ => ((DTuplePoint.toCrystalPoint hP).map θ).close)

namespace IndexedCrystalPoint

variable {Q : ObjectProperty (Over (Spec (CommRingCat.of k)))} {T : Type (u + 1)} [Category.{u} T]

variable (P) in
/-- The tuple and the index of an indexed point. -/
def tupleIndex (S : T ⥤ Q.FullSubcategoryᵒᵖ) : IndexedCrystalPoint P S ⥤ DModuleTuple P × T :=
  Functor.prod' (pointTuple P S) (base P S ⋙ CategoryTheory.Prod.fst _ _)

instance (S : T ⥤ Q.FullSubcategoryᵒᵖ) : (tupleIndex P S).Faithful :=
  ⟨fun h => hom_ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

/-- A map in a product whose two components are identities is one. -/
theorem eq_eqToHom_of_components {C D : Type*} [Category* C] [Category* D] {x y : C × D}
    (h₁ : x.1 = y.1) (h₂ : x.2 = y.2) (f : x ⟶ y) (e₁ : f.1 = eqToHom h₁)
    (e₂ : f.2 = eqToHom h₂) : ∃ h, f = eqToHom h := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  obtain rfl : a = c := h₁
  obtain rfl : b = d := h₂
  exact ⟨rfl, Prod.ext e₁ e₂⟩

/-- Close points of one tuple at one index are isomorphic, by identities. -/
theorem exists_iso_of_close {S : T ⥤ Q.FullSubcategoryᵒᵖ} (t : DModuleTuple P) (a : T)
    (p : Bool → ((S.obj a).unop.obj ⟶ t.base.obj))
    (h : ∀ i j, InfinitesimallyClose (p i).left (p j).left) :
    ∃ (f : (⟨t, a, p false⟩ : IndexedCrystalPoint P S) ≅ ⟨t, a, p true⟩) (hf : _),
      (tupleIndex P S).map f.hom = eqToHom hf := by
  let G : Codiscrete Bool ⥤ IndexedCrystalPoint P S :=
    functorMk ((Functor.const _).obj t) ((Functor.const _).obj a) (fun i => p i.as)
      fun {i j} _ => by
      have e₁ : (S.map (𝟙 a)).unop.hom ≫ p i.as = p i.as := by
        rw [S.map_id]
        exact Category.id_comp _
      have e₂ : p j.as ≫ (𝟙 t : t ⟶ t).1.base = p j.as := Category.comp_id _
      exact (congrArg₂ (fun a b => InfinitesimallyClose a.left b.left) e₁ e₂).mpr (h i.as j.as)
  exact ⟨G.mapIso (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)),
    eq_eqToHom_of_components rfl rfl _ (eqToHom_refl t rfl).symm (eqToHom_refl a rfl).symm⟩

end IndexedCrystalPoint

namespace AffineCrystalPoint

variable (P) in
/-- The tuple and the algebra of an affine point. -/
abbrev tupleIndex : AffineCrystalPoint P ⥤ DModuleTuple P × CommAlgCat.{u} k :=
  IndexedCrystalPoint.tupleIndex P (affineSchemes k)

variable (P) in
/-- A tuple, an algebra and a point of the tuple's scheme in the reduction. -/
abbrev ReducedData : Type (u + 1) :=
  Σ p : DModuleTuple P × CommAlgCat.{u} k,
    (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj p.2)) ⟶
      p.1.base.obj

/-- An affine point on the reduction of its algebra. -/
def reducedData (z : AffineCrystalPoint P) : ReducedData P :=
  ⟨(z.tuple, z.index), reductionSpec z.index ≫ z.point⟩

/-- **Affine points that agree on the reduction are isomorphic**, by identities of the tuples and
algebras. -/
theorem exists_iso_of_reducedData {z w : AffineCrystalPoint P}
    (h : reducedData z = reducedData w) :
    ∃ (f : z ≅ w) (hf : _), (tupleIndex P).map f.hom = eqToHom hf := by
  obtain ⟨t, a, p⟩ := z
  obtain ⟨t', a', p'⟩ := w
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  refine IndexedCrystalPoint.exists_iso_of_close (S := affineSchemes k) t a
    (fun i => bif i then p' else p) fun i j => ?_
  refine infinitesimallyClose_of_reductionSpec ?_
  cases i <;> cases j
  · rfl
  · exact eq_of_heq h₂
  · exact (eq_of_heq h₂).symm
  · rfl

end AffineCrystalPoint

open SatakeTheory.RankOne.SmoothCrystalsLight.AffineCrystalPoint

namespace reductionPairs

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] (hP : P ≤ qcsSchemes k) {n : ℕ}
  (σ : ComposableArrows (DModuleTuple P) n) (c : ComposableArrows P.FullSubcategoryᵒᵖ n)
  (e : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c)
  (t : ComposableArrows ((finiteTypeAlgebras k).ι ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj
    (c.obj (Fin.last n)).unop.obj).Elements n)

/-- The two chains have the same tuples and algebras. -/
theorem chainAt_tupleIndex :
    chainAt σ c e (t ⋙ toReductionPoint _) ⋙ tupleIndex P =
      (dPointPairs.chainAt hP σ c e (t ⋙ elementsBaseMap _ _) ⋙ strictToAffine hP) ⋙
        tupleIndex P := by
  subst e
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- **The chosen lifts and the strict points agree on the reductions.** -/
theorem chainAt_reducedData (i : Fin (n + 1)) :
    reducedData ((chainAt σ c e (t ⋙ toReductionPoint _)).obj i) =
      reducedData ((dPointPairs.chainAt hP σ c e (t ⋙ elementsBaseMap _ _) ⋙
        strictToAffine hP).obj i) := by
  subst e
  refine congrArg (Sigma.mk (σ.obj i, (t.obj i).1.obj))
    ((ReductionPoint.reduction_pointLift _ _).trans ?_)
  exact Category.assoc _ _ _

end reductionPairs

end SatakeTheory.RankOne.SmoothCrystalsLight

end
