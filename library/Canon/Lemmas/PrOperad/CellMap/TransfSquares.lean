/-
The squares of a natural equivalence between maps to the simplicial set of locally presentable
linear categories.
-/
import Canon.Lemmas.PrOperad.CellMap.EdgeGauge
import Canon.Lemmas.PrOperad.CellMap.Cylinder
import Canon.PrTensor.OperadPairs

/-!
# Components and squares of a natural equivalence

* `CellMap.exists_inverses`: the morphism of an edge that goes to an invertible edge has a left
  and a right inverse up to isomorphism;
* `CellMap.exists_component_inverses`, `CellMap.nonempty_transf_square`: the components of data
  on a cylinder, read between given families, and their squares at the edges.
* `PrTensor.PrOp.Fam.exists_equivalence_of_inverses`: a morphism of one-member families with
  such inverses is an equivalence of categories.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {C D : Pr.{w, w, w+1} k}

/-- The product of a one-member family is the category of its member. -/
def singleValCompInclIso (C : Pr.{w, w, w+1} k) :
    singleVal C ⋙ (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier : C.carrier ⥤ (single C).total) ≅
      𝟭 (single C).total :=
  NatIso.pi' fun j => eqToIso (by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl)

/-- Morphisms of one-member families with composite isomorphic to the identity give such
functors. -/
def toFunctorCompIso {E : Pr.{w, w, w+1} k} {f : single C ⟶ single D} {g : single D ⟶ single E}
    {h : single C ⟶ single E} (a : f ≫ g ⟶ h) :
    Hom.toFunctor f ⋙ Hom.toFunctor g ≅ Hom.toFunctor h :=
  Functor.isoWhiskerLeft ((Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier :
      C.carrier ⥤ (single C).total) ⋙ Hom.functor f)
    (Functor.isoWhiskerRight (singleValCompInclIso D) (Hom.multi g)) ≪≫
    Functor.isoWhiskerLeft (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier :
      C.carrier ⥤ (single C).total) (Hom.multiIso a)

/-- A morphism of one-member families with a left and a right inverse up to isomorphism is an
equivalence of categories. -/
theorem exists_equivalence_of_inverses (f : single C ⟶ single D) {g l : single D ⟶ single C}
    (a : f ≫ g ⟶ 𝟙 _) (b : l ≫ f ⟶ 𝟙 _) :
    ∃ e : C.carrier ≌ D.carrier, Nonempty (e.functor ≅ Hom.toFunctor f) :=
  let u : Hom.toFunctor f ⋙ Hom.toFunctor g ≅ 𝟭 _ := toFunctorCompIso a
  let v : Hom.toFunctor l ⋙ Hom.toFunctor f ≅ 𝟭 _ := toFunctorCompIso b
  let c : Hom.toFunctor g ≅ Hom.toFunctor l :=
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight v.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ u ≪≫ Functor.rightUnitor _
  ⟨CategoryTheory.Equivalence.mk (Hom.toFunctor f) (Hom.toFunctor g) u.symm
    (Functor.isoWhiskerRight c _ ≪≫ v), ⟨Iso.refl _⟩⟩

end PrTensor.PrOp.Fam

namespace FactorizationHomology.Bridge.CellMap

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- The morphism of an edge that goes to an invertible edge has inverses up to isomorphism. -/
theorem exists_inverses {L : SSet.{w + 2}} (F : L ⟶ PrOp.{w} k) {u v : L _⦋0⦌}
    (e : SSet.Edge u v) (he : IsInvertibleEdge (e.map F)) :
    ∃ g l : (ofHom F).obj v ⟶ (ofHom F).obj u,
      Nonempty ((ofHom F).map e ≫ g ⟶ 𝟙 _) ∧ Nonempty (l ≫ (ofHom F).map e ⟶ 𝟙 _) := by
  have hF : ofHom F = (ofHom (𝟙 (PrOp.{w} k))).comap F :=
    (congrArg ofHom (Category.comp_id F)).symm.trans (ofHom_comp _ F)
  rw [hF]
  obtain ⟨g, l, ⟨t⟩, ⟨t'⟩⟩ := he
  exact ⟨(ofHom (𝟙 (PrOp.{w} k))).map g, (ofHom (𝟙 (PrOp.{w} k))).map l,
    ⟨Groupoid.inv ((ofHom (𝟙 (PrOp.{w} k))).cell t) ≫
      eqToHom ((ofHom (𝟙 (PrOp.{w} k))).map_id _)⟩,
    ⟨Groupoid.inv ((ofHom (𝟙 (PrOp.{w} k))).cell t') ≫
      eqToHom ((ofHom (𝟙 (PrOp.{w} k))).map_id _)⟩⟩

variable {K : SSet.{w + 2}} (h : K ⊗ Δ[1] ⟶ PrOp.{w} k)

/-- A component of an invertible transformation, read between given families, has inverses up
to isomorphism. -/
theorem exists_component_inverses (hh : IsInvertibleTransformation h) (a : K _⦋0⦌)
    {X X' : PrOp.Fam.{w} k} (hX : (ofHom h).obj ((endAt K 0).app _ a) = X)
    (hX' : (ofHom h).obj ((endAt K 1).app _ a) = X') :
    ∃ g l : X' ⟶ X,
      Nonempty ((readHom hX hX').obj ((ofHom h).transf.app a) ≫ g ⟶ 𝟙 _) ∧
        Nonempty (l ≫ (readHom hX hX').obj ((ofHom h).transf.app a) ⟶ 𝟙 _) := by
  subst hX hX'
  refine exists_inverses h (slant (SSet.Edge.id a))
    (isInvertibleEdge_of_edge_eq ?_ (hh a))
  exact congrArg (h.app (op ⦋1⦌)) (Prod.ext
    (congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ => K.map q.op a) (SimplexCategory.isTerminalZero.hom_ext _ _))
    (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

/-- The square of the components at an edge, read between given families. -/
theorem nonempty_transf_square {a b : K _⦋0⦌} (e : SSet.Edge a b) {X X' Y Y' : PrOp.Fam.{w} k}
    (hX : (ofHom h).obj ((endAt K 0).app _ a) = X)
    (hX' : (ofHom h).obj ((endAt K 1).app _ a) = X')
    (hY : (ofHom h).obj ((endAt K 0).app _ b) = Y)
    (hY' : (ofHom h).obj ((endAt K 1).app _ b) = Y') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : (endAt K 0 ≫ h).app _ e.edge = PrOp.edge f)
    (hf' : (endAt K 1 ≫ h).app _ e.edge = PrOp.edge f') :
    Nonempty ((readHom hX hX').obj ((ofHom h).transf.app a) ≫ f' ⟶
      f ≫ (readHom hY hY').obj ((ofHom h).transf.app b)) := by
  have h₀ := arr_eq_of_app_edge _ e f hf
  have h₁ := arr_eq_of_app_edge _ e f' hf'
  rw [ofHom_comp] at h₀ h₁
  subst hX hX' hY hY'
  obtain rfl := Arr.hom_eq_of_eq h₀
  obtain rfl := Arr.hom_eq_of_eq h₁
  exact ⟨(ofHom h).transf.nat e⟩

/-- An edge of an end of a cylinder gives the families at its ends. -/
theorem obj_eq_of_app_edge (ε : Fin 2) {a b : K _⦋0⦌} (e : SSet.Edge a b)
    {X Y : PrOp.Fam.{w} k} {f : X ⟶ Y} (hf : (endAt K ε ≫ h).app _ e.edge = PrOp.edge f) :
    (ofHom h).obj ((endAt K ε).app _ a) = X ∧ (ofHom h).obj ((endAt K ε).app _ b) = Y := by
  have h₀ := arr_eq_of_app_edge _ e f hf
  rw [ofHom_comp] at h₀
  exact ⟨congrArg Arr.src h₀, congrArg Arr.tgt h₀⟩

end FactorizationHomology.Bridge.CellMap

end
