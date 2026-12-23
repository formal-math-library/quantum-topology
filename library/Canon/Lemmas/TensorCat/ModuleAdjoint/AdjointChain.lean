/-
Bimodule functors between finite semisimple bimodule categories have adjoints of all orders
(Proposition 3.4.1 of Douglas, Schommer-Pries and Snyder).
-/
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.ModuleAdjoint.Bimodule
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.TC.Bicategory

/-!
# Adjoints of bimodule functors between finite semisimple bimodule categories

In the bicategory of finite bimodule categories between two finite tensor categories, a
2-morphism is a right exact bimodule functor and an adjunction has a unit and a counit that
are bimodule transformations.

* `linear_rightAdjoint`, `linear_leftAdjoint`: adjoints of linear functors are linear.
* `IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple`,
  `IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple`: a right exact linear functor between
  finite linear abelian categories has a right exact linear right adjoint when its target is
  semisimple, and a right exact linear left adjoint when its source is semisimple.
* `FinBimodCat.exists_rightAdjoint_of_adjunction`,
  `FinBimodCat.exists_leftAdjoint_of_adjunction`: Lemma 2.2.13 in the bicategory: a right
  exact linear adjoint of the functor underlying a 2-morphism underlies an adjoint
  2-morphism.
* `FinBimodCat.exists_rightAdjoint_of_isSemisimple`,
  `FinBimodCat.exists_leftAdjoint_of_isSemisimple`, `FinBimodCat.hasAdjointChain_of_isSemisimple`:
  Proposition 3.4.1: every bimodule functor between finite semisimple bimodule categories has
  a right and a left adjoint bimodule functor, hence is part of an infinite chain of
  adjunctions.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

section Linear

variable {k : Type w} [Semiring k] {A B : Type*} [Category A] [Preadditive A] [Linear k A]
  [Category B] [Preadditive B] [Linear k B] {F : A ⥤ B} {G : B ⥤ A}

/-- A right adjoint of a linear functor is linear. -/
theorem linear_rightAdjoint (adj : F ⊣ G) [F.Linear k] : G.Linear k where
  map_smul f r := by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_counit, adj.homEquiv_counit, F.map_smul, Linear.smul_comp,
      adj.counit_naturality, adj.counit_naturality, Linear.comp_smul]

/-- A left adjoint of a linear functor is linear. -/
theorem linear_leftAdjoint (adj : F ⊣ G) [G.Linear k] : F.Linear k where
  map_smul f r := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit, G.map_smul, Linear.comp_smul,
      adj.unit_naturality, adj.unit_naturality, Linear.smul_comp]

end Linear

section Semisimple

variable {M N : Type u} [Category.{v} M] [Preadditive M] [Category.{v} N] [Preadditive N]

/-- A right exact linear functor from a finite linear abelian category to a finite
semisimple linear abelian category has a right adjoint that is right exact linear. -/
theorem IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple {k : Type w} [Field k]
    [Linear k M] [Linear k N] [IsFiniteAbelian k M] [IsFiniteAbelian k N] [IsSemisimple N]
    {F : M ⥤ N} (hF : IsRightExactLinear k F) :
    ∃ G : N ⥤ M, Nonempty (F ⊣ G) ∧ IsRightExactLinear k G := by
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haM haN
  have hN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hadj : F.IsLeftAdjoint := hF.isLeftAdjoint hN
  obtain ⟨hadd, hlin, -⟩ := hF
  let adj := Adjunction.ofIsLeftAdjoint F
  have hGadd : F.rightAdjoint.Additive := adj.right_adjoint_additive
  exact ⟨F.rightAdjoint, ⟨adj⟩, hGadd, linear_rightAdjoint adj,
    preservesFiniteColimits_of_isSemisimple k F.rightAdjoint⟩

/-- A right exact linear functor from a finite semisimple linear abelian category to a
finite linear abelian category has a left adjoint that is right exact linear. -/
theorem IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple {k : Type v} [Field k]
    [Linear k M] [Linear k N] [IsFiniteAbelian k M] [IsFiniteAbelian k N] [IsSemisimple M]
    {F : M ⥤ N} (hF : IsRightExactLinear k F) :
    ∃ L : N ⥤ M, Nonempty (L ⊣ F) ∧ IsRightExactLinear k L := by
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haM haN
  have hN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨hadd, hlin, -⟩ := hF
  have hlim : PreservesFiniteLimits F := preservesFiniteLimits_of_isSemisimple k F
  have hadj : F.IsRightAdjoint := IsFiniteAbelian.isRightAdjoint_of_preservesFiniteLimits F hN
  let adj := Adjunction.ofIsRightAdjoint F
  have hLadd : F.leftAdjoint.Additive := adj.left_adjoint_additive
  have hLcolim : PreservesColimitsOfSize.{0, 0} F.leftAdjoint :=
    adj.leftAdjoint_preservesColimits
  exact ⟨F.leftAdjoint, ⟨adj⟩, hLadd, linear_leftAdjoint adj,
    PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩

end Semisimple

namespace FinBimodCat

section Bicategory

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- An adjunction between the functors underlying two 2-morphisms of the bicategory of
finite bimodule categories whose unit and counit are bimodule transformations is an
adjunction in the bicategory. -/
def adjunctionOfIsBimoduleTransformation {f : M ⟶ N} {g : N ⟶ M}
    (adj : f.toFunctor ⊣ g.toFunctor)
    (hunit : IsBimoduleTransformation C.carrier D.carrier (F := (𝟙 M : M ⟶ M).toFunctor)
      (G := (f ≫ g).toFunctor) adj.unit)
    (hcounit : IsBimoduleTransformation C.carrier D.carrier (F := (g ≫ f).toFunctor)
      (G := (𝟙 N : N ⟶ N).toFunctor) adj.counit) :
    Bicategory.Adjunction f g where
  unit := ⟨adj.unit, hunit⟩
  counit := ⟨adj.counit, hcounit⟩
  left_triangle := by
    apply BimoduleFunctor.hom_ext
    ext m
    simp [Bicategory.leftZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact adj.left_triangle_components m
  right_triangle := by
    apply BimoduleFunctor.hom_ext
    ext n
    simp [Bicategory.rightZigzag, bicategoricalComp]
    erw [Category.id_comp, Category.id_comp]
    exact adj.right_triangle_components n

/-- Lemma 2.2.13 for right adjoints, in the bicategory of finite bimodule categories: if
the functor underlying a 2-morphism `f` has a right adjoint `G` that is right exact linear,
then `G` underlies a 2-morphism that is right adjoint to `f`. -/
theorem exists_rightAdjoint_of_adjunction (f : M ⟶ N) {G : N.carrier ⥤ M.carrier}
    (adj : f.toFunctor ⊣ G) (hG : IsRightExactLinear k G) :
    ∃ g : N ⟶ M, g.toFunctor = G ∧ Nonempty (Bicategory.Adjunction f g) := by
  obtain ⟨_⟩ := C.rigid
  obtain ⟨_⟩ := D.rigid
  exact ⟨BimoduleFunctor.rightAdjoint f adj hG, rfl,
    ⟨adjunctionOfIsBimoduleTransformation (g := BimoduleFunctor.rightAdjoint f adj hG) adj
      (BimoduleFunctor.isBimoduleTransformation_unit_rightAdjoint f adj hG)
      (BimoduleFunctor.isBimoduleTransformation_counit_rightAdjoint f adj hG)⟩⟩

/-- Lemma 2.2.13 for left adjoints, in the bicategory of finite bimodule categories: if the
functor underlying a 2-morphism `f` has a left adjoint `L` that is right exact linear, then
`L` underlies a 2-morphism that is left adjoint to `f`. -/
theorem exists_leftAdjoint_of_adjunction (f : M ⟶ N) {L : N.carrier ⥤ M.carrier}
    (adj : L ⊣ f.toFunctor) (hL : IsRightExactLinear k L) :
    ∃ g : N ⟶ M, g.toFunctor = L ∧ Nonempty (Bicategory.Adjunction g f) := by
  obtain ⟨_⟩ := C.rigid
  obtain ⟨_⟩ := D.rigid
  exact ⟨BimoduleFunctor.leftAdjoint f adj hL, rfl,
    ⟨adjunctionOfIsBimoduleTransformation (f := BimoduleFunctor.leftAdjoint f adj hL) adj
      (BimoduleFunctor.isBimoduleTransformation_unit_leftAdjoint f adj hL)
      (BimoduleFunctor.isBimoduleTransformation_counit_leftAdjoint f adj hL)⟩⟩

/-- Proposition 3.4.1, right adjoints: a bimodule functor from a finite bimodule category
to a finite semisimple bimodule category has a right adjoint bimodule functor. -/
theorem exists_rightAdjoint_of_isSemisimple [IsSemisimple N.carrier] (f : M ⟶ N) :
    ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction f g) := by
  obtain ⟨G, ⟨adj⟩, hG⟩ :=
    IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple f.isRightExactLinear
  obtain ⟨g, -, h⟩ := exists_rightAdjoint_of_adjunction f adj hG
  exact ⟨g, h⟩

/-- If every 2-morphism between two finite bimodule categories, in either direction, has a
right adjoint and a left adjoint, then every 2-morphism between them is part of an infinite
chain of adjunctions. -/
theorem hasAdjointChain_of_forall_exists_adjunction
    (hr : ∀ f : M ⟶ N, ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction f g))
    (hr' : ∀ g : N ⟶ M, ∃ f : M ⟶ N, Nonempty (Bicategory.Adjunction g f))
    (hl : ∀ f : M ⟶ N, ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction g f))
    (hl' : ∀ g : N ⟶ M, ∃ f : M ⟶ N, Nonempty (Bicategory.Adjunction f g)) (f : M ⟶ N) :
    HasAdjointChain f := by
  choose r hr using hr
  choose r' hr' using hr'
  choose l hl using hl
  choose l' hl' using hl'
  let a : ℕ → (M ⟶ N) := fun n => (fun x => r' (r x))^[n] f
  let a' : ℕ → (M ⟶ N) := fun n => (fun x => l' (l x))^[n] f
  have ha : ∀ n, a (n + 1) = r' (r (a n)) := fun n => Function.iterate_succ_apply' _ n f
  have ha' : ∀ n, a' (n + 1) = l' (l (a' n)) := fun n => Function.iterate_succ_apply' _ n f
  refine ⟨fun n => Int.casesOn n a fun m => a' (m + 1),
    fun n => Int.casesOn n (fun m => r (a m)) fun m => l (a' m), rfl, ?_⟩
  rintro (m | m)
  · refine ⟨hr (a m), ?_⟩
    change Nonempty (Bicategory.Adjunction (r (a m)) (a (m + 1)))
    rw [ha]
    exact hr' _
  · refine ⟨?_, ?_⟩
    · change Nonempty (Bicategory.Adjunction (a' (m + 1)) (l (a' m)))
      rw [ha']
      exact hl' _
    · rcases m with _ | m
      · exact hl f
      · exact hl (a' (m + 1))

end Bicategory

section Semisimple

variable {k : Type v} [Field k] {C D : FinTensorCat.{v, v, u} k} {M N : FinBimodCat k C D}

/-- Proposition 3.4.1, left adjoints: a bimodule functor from a finite semisimple bimodule
category to a finite bimodule category has a left adjoint bimodule functor. -/
theorem exists_leftAdjoint_of_isSemisimple [IsSemisimple M.carrier] (f : M ⟶ N) :
    ∃ g : N ⟶ M, Nonempty (Bicategory.Adjunction g f) := by
  obtain ⟨L, ⟨adj⟩, hL⟩ :=
    IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple f.isRightExactLinear
  obtain ⟨g, -, h⟩ := exists_leftAdjoint_of_adjunction f adj hL
  exact ⟨g, h⟩

/-- Proposition 3.4.1 of Douglas, Schommer-Pries and Snyder: every bimodule functor between
finite semisimple bimodule categories is part of an infinite chain of adjunctions of
bimodule functors `⋯ ⊣ fᴸ ⊣ f ⊣ fᴿ ⊣ ⋯`. -/
theorem hasAdjointChain_of_isSemisimple [IsSemisimple M.carrier] [IsSemisimple N.carrier]
    (f : M ⟶ N) : HasAdjointChain f :=
  hasAdjointChain_of_forall_exists_adjunction exists_rightAdjoint_of_isSemisimple
    exists_rightAdjoint_of_isSemisimple exists_leftAdjoint_of_isSemisimple
    exists_leftAdjoint_of_isSemisimple f

end Semisimple

end FinBimodCat

end TensorCat
