import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartClasses

/-!
# The classes of the convolution pairing

The families of classes living on the parts of given relative dimension are stable under maps
before and after them. Along the composition of graphs, with the dimension of the jets of an even
level as shift, they live in even degrees.

## Main results

* `LanglandsSatake.gradedPre_mem_codimensionClasses`,
  `LanglandsSatake.gradedPost_mem_codimensionClasses`
* `LanglandsSatake.isEven_of_mem_codimensionClasses_graphComp`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Stability

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] {f : X ⟶ Y} {δ : ℕ}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {x : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n}

/-- The families living on the parts are stable under maps before them. -/
theorem gradedPre_mem_codimensionClasses
    (g : (transferBimodule f).sheafTensorOnSheaves.obj M' ⟶
      (transferBimodule f).sheafTensorOnSheaves.obj M)
    (hx : x ∈ codimensionClasses f δ M N) : gradedPre g x ∈ codimensionClasses f δ M' N :=
  mem_codimensionClasses_iff_post.2 fun n => by
    rw [gradedPre, Ext.comp_assoc_of_third_deg_zero, mem_codimensionClasses_iff_post.1 hx n]

/-- The families living on the parts are stable under maps after them. -/
theorem gradedPost_mem_codimensionClasses (g : N ⟶ N') (hx : x ∈ codimensionClasses f δ M N) :
    gradedPost x g ∈ codimensionClasses f δ M N' :=
  mem_codimensionClasses_iff.2 fun n => by
    rw [gradedPost, ← Ext.comp_assoc_of_third_deg_zero, mem_codimensionClasses_iff.1 hx n]

/-- A class vanishes in the degrees whose part is empty. -/
theorem eq_zero_of_codimensionLocus_eq_bot (hx : x ∈ codimensionClasses f δ M N) {n : ℕ}
    (h : codimensionLocus f δ n = ⊥) : x n = 0 := by
  have e := mem_codimensionClasses_iff.1 hx n
  rw [clopenProjection_congr h _ (by rw [Opens.coe_bot]; exact isClosed_empty),
    clopenProjection_bot] at e
  rw [← e]
  change (Ext.mk₀ (0 : _ ⟶ _)).comp (x n) (zero_add n) = 0
  rw [Ext.mk₀_zero, Ext.zero_comp]

/-- If the parts of odd degree are empty, the families living on the parts are even. -/
theorem isEven_of_mem_codimensionClasses
    (h : ∀ n, ∀ z ∈ codimensionLocus f δ n, Even n) (hx : x ∈ codimensionClasses f δ M N) :
    IsEven x := fun n hn =>
  eq_zero_of_codimensionLocus_eq_bot hx <| eq_bot_iff.2 fun z hz =>
    absurd (h n z hz) (Nat.not_even_iff_odd.2 hn)

end Stability

section GraphComp

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The dimension of the jets of an even level is even. -/
theorem even_jetsDimension_two_mul (b : ℕ) : Even (jetsDimension k H (2 * b)) :=
  (even_two_mul b).mul_right _

/-- **The classes of the convolution pairing are even**: those living on the parts along the
composition of graphs, shifted by the dimension of the jets of an even level. -/
theorem isEven_of_mem_codimensionClasses_graphComp (a b c m : ℕ)
    [Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ a b).hom] [Smooth (graphAmbient ρ a c).hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c))}
    {N : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b))}
    {x : ∀ n, Ext ((transferBimodule (graphComp ρ a b c)).sheafTensorOnSheaves.obj M) N n}
    (hx : x ∈ codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * m)) M N) :
    IsEven x :=
  isEven_of_mem_codimensionClasses (X := graphAmbient ρ b c ⨯ graphAmbient ρ a b)
    (Y := graphAmbient ρ a c) (f := graphComp ρ a b c) (δ := jetsDimension k H (2 * m))
    (M := M) (N := N)
    (fun n z hz => even_of_mem_codimensionLocus_graphComp ρ a b c
      (δ := jetsDimension k H (2 * m)) (n := n) (even_jetsDimension_two_mul (k := k) (H := H) m)
      (x := z) hz) hx

end GraphComp

end SatakePackage.LanglandsSatake

end
