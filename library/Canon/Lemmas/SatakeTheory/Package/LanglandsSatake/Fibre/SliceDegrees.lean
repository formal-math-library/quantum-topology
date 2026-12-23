import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightProductDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightSpecialisation

/-!
# The degrees of the readings at a slice

A smooth map `p` of relative dimension one carries the part of dimension `n - e` back to that of
dimension `n - (e - 1)`, and so does the direct image from a slice. So reading a family of classes
at a slice commutes with the projections to the degrees, lowered by one on the family, and a family
whose reading has one degree has the degree below it when the reading is injective.

## Main results

* `LanglandsSatake.sliceImage_map_clopenProjection`
* `LanglandsSatake.gysinClass_degreeProjection`
* `LanglandsSatake.mem_degreeClasses_of_reading`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

/-- The value of a functor at a map, for equal data. -/
theorem map_eq_of_map_eq {C D : Type*} [Category* C] [Category* D] {j : C ⥤ D} {A A' B B' : C}
    {f' : A' ⟶ B'} {g' : j.obj A' ⟶ j.obj B'} (h : j.map f' = g') (hA : A = A') (hB : B = B')
    {f : A ⟶ B} (hf : HEq f f') {g : j.obj A ⟶ j.obj B} (hg : HEq g g') : j.map f = g := by
  subst hA hB
  obtain rfl := eq_of_heq hf
  exact h.trans (eq_of_heq hg).symm

/-- A reading carries an endomorphism to one that it lies over. -/
theorem gysinClass_comp_mk₀ {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasExt C] [HasExt D] (j : C ⥤ D) [j.Additive] [PreservesFiniteLimits j]
    [PreservesFiniteColimits j] {O L : D} {O₀ A : C} (γ : Ext O (j.obj O₀) 1)
    (cls : Ext L (j.obj A) 1) {n : ℕ} {z : Ext O₀ A n} {ξ : Ext O L n} (f : A ⟶ A) (g : L ⟶ L)
    {f' : j.obj A ⟶ j.obj A} (h : j.map f = f')
    (h' : (Ext.mk₀ g).comp cls (zero_add 1) = cls.comp (Ext.mk₀ f') (add_zero 1))
    (hz : gysinClass j γ (add_comm 1 n) z = ξ.comp cls rfl) :
    gysinClass j γ (add_comm 1 n) (z.comp (Ext.mk₀ f) (add_zero n)) =
      (ξ.comp (Ext.mk₀ g) (add_zero n)).comp cls rfl := by
  refine (gysinClass_postcomp j γ (add_comm 1 n) z (Ext.mk₀ f) (add_zero n)
    (add_zero (n + 1))).symm.trans ?_
  rw [hz, Ext.mapExactFunctor_mk₀, h]
  refine (Ext.comp_assoc ξ cls _ rfl (add_zero 1) (by omega)).trans ?_
  exact (congrArg (fun y => ξ.comp y rfl) h'.symm).trans
    (Ext.comp_assoc ξ _ cls (add_zero n) (zero_add 1) (by omega)).symm

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Z.hom] (p : Z ⟶ X) (s : Γ(Z.left, ⊤)) [(sliceImage p s).Additive]

/-- **The direct image from a slice carries the projection onto a part to that onto what lies
over it.** -/
theorem sliceImage_map_clopenProjection {W : X.left.Opens} (hW : IsClosed (W : Set X.left))
    (A : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (sliceImage p s).map ((clopenProjection _ hW).app A) =
      (clopenProjection (differentialOperatorSheaf Z) (W := p.left ⁻¹ᵁ W)
        (hW.preimage p.left.continuous)).app ((sliceImage p s).obj A) := by
  exact map_clopenProjection_of_isZeroOn (sliceImage p s) hW (hW.preimage p.left.continuous) A
    (isZeroOn_of_isZero_stalkAb fun y hy => isZero_stalkAb_sliceImage p s
      (Semipurity.isZero_stalkAb_of_isZeroOn
        (isZeroOn_extendFromOpen_of_disjoint (W := ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩)
          (Opens.ext (Set.inter_compl_self _)) A) hy))
    (isZeroOn_of_isZero_stalkAb fun y hy => isZero_stalkAb_sliceImage p s
      (Semipurity.isZero_stalkAb_of_isZeroOn
        (isZeroOn_extendFromOpen_of_disjoint (W := W)
          (Opens.ext (Set.compl_inter_self _)) A) hy))

/-- The same for a part that is equal to what lies over it. -/
theorem sliceImage_map_of_eq_clopenProjection {W : X.left.Opens} {W' : Z.left.Opens}
    (e : p.left ⁻¹ᵁ W = W') (hW : IsClosed (W : Set X.left)) (hW' : IsClosed (W' : Set Z.left))
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)} {f : A ⟶ A}
    (hf : f = (clopenProjection _ hW).app A) {f' : (sliceImage p s).obj A ⟶ (sliceImage p s).obj A}
    (hf' : f' = (clopenProjection _ hW').app ((sliceImage p s).obj A)) :
    (sliceImage p s).map f = f' := by
  subst e
  exact map_eq_of_map_eq (A := A) (B := A) (f := f) (g := f')
    (sliceImage_map_clopenProjection p s hW A) rfl rfl (heq_of_eq hf) (heq_of_eq hf')

variable [SmoothOfRelativeDimension 1 p.left] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)]
  {O L : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {O₀ A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (γ : Ext O ((sliceImage p s).obj O₀) 1) (cls : Ext L ((sliceImage p s).obj A) 1) {e : ℤ}
  {z : ∀ n, Ext O₀ A n} {ξ : ∀ n, Ext O L n}
  (hz : ∀ n, gysinClass (sliceImage p s) γ (add_comm 1 n) (z n) = (ξ n).comp cls rfl)

include hz

/-- **Reading at a slice commutes with the projections to the degrees.** -/
theorem gysinClass_degreeProjection (n : ℕ) :
    gysinClass (sliceImage p s) γ (add_comm 1 n) (degreeProjection e O₀ A z n) =
      (degreeProjection (e - 1) O L ξ n).comp cls rfl := by
  have hW := isClosed_degreeLocus (X := X) e n
  have hp : p.left ⁻¹ᵁ degreeLocus X e n = degreeLocus Z (e - 1) n := by
    simpa using preimage_degreeLocus p 1 e n
  have hW' := isClosed_degreeLocus (X := Z) (e - 1) n
  exact gysinClass_comp_mk₀ (sliceImage p s) γ cls (z := z n) (ξ := ξ n)
    ((clopenProjection _ hW).app A) ((clopenProjection _ hW').app L)
    (sliceImage_map_of_eq_clopenProjection p s hp hW hW' rfl rfl)
    (mk₀_clopenProjection_comp hW' cls) (hz n)

/-- **A family whose reading has degree `e` has degree `e - 1`**, when the reading is injective. -/
theorem mem_degreeClasses_of_reading
    (hinj : ∀ n, Function.Injective fun x : Ext O L n => x.comp cls (rfl : n + 1 = n + 1))
    (he : z ∈ degreeClasses e O₀ A) : ξ ∈ degreeClasses (e - 1) O L :=
  mem_degreeClasses_iff.2 <| funext fun n => by
    have h := gysinClass_degreeProjection p s γ cls (e := e) hz n
    rw [mem_degreeClasses_iff.1 he, hz n] at h
    exact hinj n h.symm

end SatakePackage.LanglandsSatake

end
