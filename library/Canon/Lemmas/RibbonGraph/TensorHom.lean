/-
The tensor product of morphisms of coloured ribbon diagrams over the square: juxtaposition of
isomorphism classes of diagrams and its bilinear extension (Cooke, Excision of skein categories
and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Juxtaposition of morphisms of ribbon diagrams

The juxtaposition of two diagrams is well defined on isomorphism classes, and it extends
bilinearly to the morphisms of the category of ribbon diagrams. It takes identities to
identities and commutes with composition.

* `RibbonGraphB.RibbonCat.tensorClass`: the juxtaposition of two isomorphism classes.
* `RibbonGraphB.RibbonCat.tensorHom`: the juxtaposition of morphisms, as a bilinear map.
* `RibbonGraphB.RibbonCat.tensorHom_idHom`: the juxtaposition of two identities is the identity.
* `RibbonGraphB.RibbonCat.stackHom_tensorHom`: the composite of two juxtapositions is the
  juxtaposition of the composites.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace RibbonCat

variable {k : Type w} [CommRing k] {A B A' B' : Boundary C}

/-- The juxtaposition of two isomorphism classes of diagrams: the class of a juxtaposition of a
diagram of the first class with a diagram of the second. -/
def tensorClass (a : Quot (Diagram.Isomorphic (A := A) (B := B)))
    (b : Quot (Diagram.Isomorphic (A := A') (B := B'))) :
    Quot (Diagram.Isomorphic (A := A.tensor A') (B := B.tensor B')) :=
  Quot.liftOn₂ a b
    (fun F G => Quot.mk _ (Classical.choose (F.exists_isTensor G)))
    (fun F G G' h => Quot.sound (Diagram.IsTensor.isomorphic_congr (Relation.EqvGen.refl F) h
      (Classical.choose_spec (F.exists_isTensor G))
      (Classical.choose_spec (F.exists_isTensor G'))))
    (fun F F' G h => Quot.sound (Diagram.IsTensor.isomorphic_congr h (Relation.EqvGen.refl G)
      (Classical.choose_spec (F.exists_isTensor G))
      (Classical.choose_spec (F'.exists_isTensor G))))

/-- The juxtaposition of the classes of two diagrams is the class of every juxtaposition of the
two. -/
theorem tensorClass_mk {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G H) :
    tensorClass (Quot.mk _ F) (Quot.mk _ G) = Quot.mk Diagram.Isomorphic H :=
  Quot.sound (Diagram.IsTensor.isomorphic_congr (Relation.EqvGen.refl F) (Relation.EqvGen.refl G)
    (Classical.choose_spec (F.exists_isTensor G)) h)

variable (k)

/-- The juxtaposition of morphisms of ribbon diagrams: the bilinear map that sends the classes
of two diagrams, with coefficient `1`, to their juxtaposition, with coefficient `1`. -/
def tensorHom : RibbonCat.Hom k A B →ₗ[k] RibbonCat.Hom k A' B' →ₗ[k]
    RibbonCat.Hom k (A.tensor A') (B.tensor B') :=
  Finsupp.linearCombination k fun a => Finsupp.lmapDomain k k (tensorClass a)

theorem tensorHom_single (a : Quot (Diagram.Isomorphic (A := A) (B := B)))
    (b : Quot (Diagram.Isomorphic (A := A') (B := B'))) (x y : k) :
    tensorHom k (Finsupp.single a x) (Finsupp.single b y) =
      Finsupp.single (tensorClass a b) (x * y) := by
  simp [tensorHom, Finsupp.linearCombination_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- The morphisms of two diagrams are juxtaposed to the morphism of every juxtaposition of the
two. -/
theorem tensorHom_toHom {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G H) :
    tensorHom k (F.toHom k) (G.toHom k) = H.toHom k := by
  unfold Diagram.toHom
  rw [tensorHom_single, tensorClass_mk h, one_mul]

/-- The juxtaposition of the identities of two boundaries is the identity of their tensor
product. -/
theorem tensorHom_idHom (A A' : Boundary C) :
    tensorHom k (idHom k A) (idHom k A') = idHom k (A.tensor A') := by
  obtain ⟨E, hE⟩ := A.exists_isVertical
  obtain ⟨E', hE'⟩ := A'.exists_isVertical
  obtain ⟨H, hH⟩ := E.exists_isTensor E'
  rw [idHom_eq k hE, idHom_eq k hE', tensorHom_toHom k hH, idHom_eq k (hH.isVertical hE hE')]

/-- Juxtaposition commutes with stacking on isomorphism classes. -/
theorem stackClass_tensorClass {A₁ B₁ D₁ A₂ B₂ D₂ : Boundary C}
    (a₁ : Quot (Diagram.Isomorphic (A := A₁) (B := B₁)))
    (a₂ : Quot (Diagram.Isomorphic (A := A₂) (B := B₂)))
    (b₁ : Quot (Diagram.Isomorphic (A := B₁) (B := D₁)))
    (b₂ : Quot (Diagram.Isomorphic (A := B₂) (B := D₂))) :
    stackClass (tensorClass a₁ a₂) (tensorClass b₁ b₂) =
      tensorClass (stackClass a₁ b₁) (stackClass a₂ b₂) := by
  obtain ⟨F₁, rfl⟩ := Quot.exists_rep a₁
  obtain ⟨F₂, rfl⟩ := Quot.exists_rep a₂
  obtain ⟨G₁, rfl⟩ := Quot.exists_rep b₁
  obtain ⟨G₂, rfl⟩ := Quot.exists_rep b₂
  obtain ⟨S₁, h₁⟩ := F₁.exists_isStack G₁
  obtain ⟨S₂, h₂⟩ := F₂.exists_isStack G₂
  obtain ⟨TF, hF⟩ := F₁.exists_isTensor F₂
  obtain ⟨TG, hG⟩ := G₁.exists_isTensor G₂
  obtain ⟨TS, hS⟩ := S₁.exists_isTensor S₂
  rw [tensorClass_mk hF, tensorClass_mk hG, stackClass_mk h₁, stackClass_mk h₂,
    tensorClass_mk hS, stackClass_mk (Diagram.IsTensor.isStack h₁ h₂ hF hG hS)]

/-- The composite of two juxtapositions of morphisms is the juxtaposition of the composites. -/
theorem stackHom_tensorHom {A₁ B₁ D₁ A₂ B₂ D₂ : Boundary C} (f₁ : RibbonCat.Hom k A₁ B₁)
    (f₂ : RibbonCat.Hom k A₂ B₂) (g₁ : RibbonCat.Hom k B₁ D₁) (g₂ : RibbonCat.Hom k B₂ D₂) :
    stackHom k (tensorHom k f₁ f₂) (tensorHom k g₁ g₂) =
      tensorHom k (stackHom k f₁ g₁) (stackHom k f₂ g₂) := by
  induction f₁ using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | single a₁ x₁ =>
    induction f₂ using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
    | single a₂ x₂ =>
      induction g₁ using Finsupp.induction_linear with
      | zero => simp
      | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
      | single b₁ y₁ =>
        induction g₂ using Finsupp.induction_linear with
        | zero => simp
        | add g g' hg hg' => simp only [map_add, hg, hg']
        | single b₂ y₂ =>
          rw [tensorHom_single, tensorHom_single, stackHom_single, stackHom_single,
            stackHom_single, tensorHom_single, stackClass_tensorClass, mul_mul_mul_comm]

end RibbonCat

end RibbonGraphB

end
