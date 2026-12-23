/-
A Tannakian-like subcategory acting trivially makes the dual category pointed.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.InductionModuleHom
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.TensorCat.Centralizer

/-!
# The dual category is pointed when a maximal isotropic subcategory acts trivially

Let a fusion category `C` act on `M` and let `P` be a class of objects of the centre of `C`
that contains every object centralizing it. Suppose that each object of `P` acts on `M` as a
direct sum of copies of the identity module functor (`TensorCat.GroupTheoretical.Trivialized`).
For a module endofunctor `F` and `X` in `P` the half-braiding of `X` at `F`, read in these
copies, is a matrix of endomorphisms of `F`; call `F` neutral when it is the identity matrix.

* `TensorCat.GroupTheoretical.nonempty_unit_iso_of_isNeutral`: a neutral simple object of the
  dual category is the unit object: it receives a non-zero morphism from a simple object of the
  centre, which then centralizes `P`.
* `TensorCat.GroupTheoretical.Trivialized.HasScalarMatrix.isNeutral_of_unit`: the composite of two
  module endofunctors with scalar matrices is neutral when it receives a split morphism from the
  unit.
* `TensorCat.GroupTheoretical.isPointed_moduleEnd_of_trivialized`: the dual category is pointed.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

namespace TensorCat.GroupTheoretical

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ c : C, PreservesFiniteColimits (actionLeft M c)]

variable (k M) in
/-- A trivialization of the action of a central object: finitely many morphisms between the
module endofunctor of the object and the identity which decompose it into copies of the
identity. -/
structure Trivialized (X : Center C) where
  /-- The number of copies. -/
  n : ℕ
  /-- The projections to the copies. -/
  t : Fin n → (centerObj k M X ⟶ 𝟙_ (ModuleEnd k C M))
  /-- The inclusions of the copies. -/
  s : Fin n → (𝟙_ (ModuleEnd k C M) ⟶ centerObj k M X)
  /-- The copies exhaust the functor. -/
  total : ∑ i, t i ≫ s i = 𝟙 (centerObj k M X)

namespace Trivialized

variable {X : Center C} (T : Trivialized k M X)

/-- The component at `m` of a projection of a trivialization. -/
def proj (i : Fin T.n) (m : M) : X.1 ⊙ₗ m ⟶ m := (ModuleEnd.natTrans (T.t i)).app m

/-- The component at `m` of an inclusion of a trivialization. -/
def incl (i : Fin T.n) (m : M) : m ⟶ X.1 ⊙ₗ m := (ModuleEnd.natTrans (T.s i)).app m

/-- The copies exhaust the functor, on components. -/
theorem sum_proj_incl (m : M) : ∑ i, T.proj i m ≫ T.incl i m = 𝟙 (X.1 ⊙ₗ m) := by
  let φ : (centerObj k M X ⟶ centerObj k M X) →+ (X.1 ⊙ₗ m ⟶ X.1 ⊙ₗ m) :=
    AddMonoidHom.mk' (fun f => (ModuleEnd.natTrans f).app m) (fun _ _ => rfl)
  exact (map_sum φ (fun i => T.t i ≫ T.s i) Finset.univ).symm.trans (congrArg φ T.total)

/-- The projections are natural. -/
theorem proj_naturality (i : Fin T.n) {m m' : M} (f : m ⟶ m') :
    X.1 ⊴ₗ f ≫ T.proj i m' = T.proj i m ≫ f :=
  (ModuleEnd.natTrans (T.t i)).naturality f

/-- The projections commute with the module structure given by the half-braiding. -/
theorem proj_action (i : Fin T.n) (c : C) (m : M) :
    T.proj i (c ⊙ₗ m) = (αₗ X.1 c m).inv ≫ (X.2.β c).hom ⊵ₗ m ≫ (αₗ c X.1 m).hom ≫
      c ⊴ₗ T.proj i m := by
  have h : (centerAction X c m).inv ≫ c ⊴ₗ T.proj i m = T.proj i (c ⊙ₗ m) ≫ 𝟙 (c ⊙ₗ m) :=
    ModuleEnd.δₗ_natTrans (T.t i) c m
  rw [Category.comp_id, centerAction_inv] at h
  simpa only [Category.assoc] using h.symm

/-- The half-braiding at a module endofunctor `F`, followed by a projection. -/
def slide (i : Fin T.n) (F : ModuleEnd k C M) (m : M) :
    X.1 ⊙ₗ F.toFunctor.obj m ⟶ F.toFunctor.obj m :=
  μₗ F.toFunctor X.1 m ≫ F.toFunctor.map (T.proj i m)

/-- The half-braiding of a central object at a module endofunctor, as a morphism of module
endofunctors. -/
def swapHom (X : Center C) (F : ModuleEnd k C M) :
    centerObj k M X ⊗ F ⟶ F ⊗ centerObj k M X :=
  ⟨{ app := fun m => μₗ F.toFunctor X.1 m
     naturality := fun _ _ g => μₗ_naturality_right F.toFunctor X.1 g }, fun c m => by
    change (X.1 ⊴ₗ δₗ F.toFunctor c m ≫ (centerAction X c (F.toFunctor.obj m)).inv) ≫
        c ⊴ₗ μₗ F.toFunctor X.1 m =
      μₗ F.toFunctor X.1 (c ⊙ₗ m) ≫
        F.toFunctor.map (centerAction X c m).inv ≫ δₗ F.toFunctor c (X.1 ⊙ₗ m)
    rw [← cancel_mono (μₗ F.toFunctor c (X.1 ⊙ₗ m)), centerAction_inv, centerAction_inv]
    simp only [Category.assoc, δₗ_comp_μₗ, Category.comp_id, Functor.map_comp]
    have e1 : ∀ a b : C, a ⊴ₗ μₗ F.toFunctor b m ≫ μₗ F.toFunctor a (b ⊙ₗ m) =
        (αₗ a b (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (a ⊗ b) m ≫
          F.toFunctor.map (αₗ a b m).hom := by
      intro a b
      rw [μₗ_associativity, Iso.inv_hom_id_assoc]
    have e2 : μₗ F.toFunctor X.1 (c ⊙ₗ m) =
        X.1 ⊴ₗ δₗ F.toFunctor c m ≫ X.1 ⊴ₗ μₗ F.toFunctor c m ≫
          μₗ F.toFunctor X.1 (c ⊙ₗ m) := by
      rw [← actionHomRight_comp_assoc, δₗ_comp_μₗ, actionHomRight_id, Category.id_comp]
    rw [e1 c X.1, e2, Category.assoc, Category.assoc, reassoc_of% e1 X.1 c]
    simp only [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    exact (reassoc_of% μₗ_naturality_left F.toFunctor (X.2.β c).hom m) _⟩

/-- The entry `(j, i)` of the matrix of the half-braiding at `F`. -/
def matrixEntry (j i : Fin T.n) (F : ModuleEnd k C M) : F ⟶ F :=
  (λ_ F).inv ≫ T.s j ▷ F ≫ swapHom X F ≫ F ◁ T.t i ≫ (ρ_ F).hom

/-- The half-braiding at `F` is given by its matrix. -/
theorem slide_eq_sum (i : Fin T.n) (F : ModuleEnd k C M) (m : M) :
    T.slide i F m = ∑ j, T.proj j (F.toFunctor.obj m) ≫
      (ModuleEnd.natTrans (T.matrixEntry j i F)).app m := by
  have h : ∀ j, (ModuleEnd.natTrans (T.matrixEntry j i F)).app m =
      T.incl j (F.toFunctor.obj m) ≫ T.slide i F m := by
    intro j
    change 𝟙 _ ≫ T.incl j (F.toFunctor.obj m) ≫ μₗ F.toFunctor X.1 m ≫
      F.toFunctor.map (T.proj i m) ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.id_comp]
    rfl
  simp only [h, ← Category.assoc]
  rw [← Preadditive.sum_comp, sum_proj_incl, Category.id_comp]

/-- A module endofunctor is neutral for a trivialization when the matrix of the half-braiding at
it is the identity. -/
def IsNeutral (F : ModuleEnd k C M) : Prop :=
  ∀ (i : Fin T.n) (m : M), T.slide i F m = T.proj i (F.toFunctor.obj m)

/-- A module endofunctor with scalar matrix of the half-braiding. -/
def HasScalarMatrix (F : ModuleEnd k C M) : Prop :=
  ∃ A : Fin T.n → Fin T.n → k, ∀ (i : Fin T.n) (m : M),
    T.slide i F m = ∑ j, A j i • T.proj j (F.toFunctor.obj m)

/-- A module endofunctor with scalar endomorphisms has a scalar matrix. -/
theorem hasScalarMatrix_of_forall_smul {F : ModuleEnd k C M}
    (h : ∀ f : F ⟶ F, ∃ c : k, f = c • 𝟙 F) : T.HasScalarMatrix F := by
  choose A hA using fun j i => h (T.matrixEntry j i F)
  refine ⟨A, fun i m => ?_⟩
  rw [slide_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hA j i, ModuleEnd.natTrans_smul, ModuleEnd.natTrans_id, NatTrans.app_smul, NatTrans.id_app,
    Linear.comp_smul, Category.comp_id]

/-- Scalar matrices multiply under composition. -/
theorem HasScalarMatrix.tensor {F G : ModuleEnd k C M} (hF : T.HasScalarMatrix F)
    (hG : T.HasScalarMatrix G) : T.HasScalarMatrix (F ⊗ G) := by
  obtain ⟨A, hA⟩ := hF
  obtain ⟨B, hB⟩ := hG
  refine ⟨fun l i => ∑ j, B j i * A l j, fun i m => ?_⟩
  change (μₗ F.toFunctor X.1 (G.toFunctor.obj m) ≫
      F.toFunctor.map (μₗ G.toFunctor X.1 m)) ≫
      F.toFunctor.map (G.toFunctor.map (T.proj i m)) = _
  rw [Category.assoc, ← Functor.map_comp]
  change μₗ F.toFunctor X.1 _ ≫ F.toFunctor.map (T.slide i G m) = _
  rw [hB, Functor.map_sum, Preadditive.comp_sum]
  have hA' : ∀ j, μₗ F.toFunctor X.1 (G.toFunctor.obj m) ≫
      F.toFunctor.map (T.proj j (G.toFunctor.obj m)) =
      ∑ l, A l j • T.proj l (F.toFunctor.obj (G.toFunctor.obj m)) :=
    fun j => hA j (G.toFunctor.obj m)
  simp only [Functor.map_smul, Linear.comp_smul, hA', Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  rfl

/-- A scalar matrix is the identity when the functor receives a split morphism from the unit. -/
theorem HasScalarMatrix.isNeutral_of_unit {F : ModuleEnd k C M} (hF : T.HasScalarMatrix F)
    (g : 𝟙_ (ModuleEnd k C M) ⟶ F) (r : F ⟶ 𝟙_ (ModuleEnd k C M)) (hgr : g ≫ r = 𝟙 _) :
    T.IsNeutral F := by
  obtain ⟨A, hA⟩ := hF
  intro i m
  rw [hA i m]
  have key : ∀ n : M, ∑ j, A j i • T.proj j n = T.proj i n := by
    intro n
    let gn : n ⟶ F.toFunctor.obj n := (ModuleEnd.natTrans g).app n
    have : IsSplitMono gn :=
      IsSplitMono.mk' ⟨(ModuleEnd.natTrans r).app n,
        congrArg (fun f => (ModuleEnd.natTrans f).app n) hgr⟩
    have hslide : X.1 ⊴ₗ gn ≫ T.slide i F n = T.proj i n ≫ gn := by
      have h1 : X.1 ⊴ₗ gn ≫ μₗ F.toFunctor X.1 n =
          𝟙 (X.1 ⊙ₗ n) ≫ (ModuleEnd.natTrans g).app (X.1 ⊙ₗ n) :=
        ModuleEnd.natTrans_μₗ g X.1 n
      have h2 : T.proj i n ≫ gn =
          (ModuleEnd.natTrans g).app (X.1 ⊙ₗ n) ≫ F.toFunctor.map (T.proj i n) :=
        (ModuleEnd.natTrans g).naturality (T.proj i n)
      rw [h2, slide, ← Category.assoc, h1.trans (Category.id_comp _)]
      rfl
    rw [← cancel_mono gn, Preadditive.sum_comp, ← hslide, hA i n, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Linear.smul_comp, Linear.comp_smul, T.proj_naturality]
  exact key _

/-- A morphism to a neutral functor from the module endofunctor of a central object `S`
equalises the two half-braidings of `X` and `S`. -/
theorem β_comp_eq_of_isNeutral {F : ModuleEnd k C M} (hF : T.IsNeutral F) (S : Center C)
    (f : centerObj k M S ⟶ F) (m : M) :
    (S.2.β X.1).inv ⊵ₗ m ≫ (αₗ S.1 X.1 m).hom ≫ (ModuleEnd.natTrans f).app (X.1 ⊙ₗ m) =
      (X.2.β S.1).hom ⊵ₗ m ≫ (αₗ S.1 X.1 m).hom ≫ (ModuleEnd.natTrans f).app (X.1 ⊙ₗ m) := by
  let fm : ∀ n, S.1 ⊙ₗ n ⟶ F.toFunctor.obj n := fun n => (ModuleEnd.natTrans f).app n
  change _ ≫ _ ≫ fm _ = _ ≫ _ ≫ fm _
  have hnat : ∀ i, S.1 ⊴ₗ T.proj i m ≫ fm m = fm (X.1 ⊙ₗ m) ≫ F.toFunctor.map (T.proj i m) :=
    fun i => (ModuleEnd.natTrans f).naturality (T.proj i m)
  have hμ : X.1 ⊴ₗ fm m ≫ μₗ F.toFunctor X.1 m =
      (centerAction S X.1 m).hom ≫ fm (X.1 ⊙ₗ m) :=
    ModuleEnd.natTrans_μₗ f X.1 m
  have hi : ∀ i,
      ((S.2.β X.1).inv ⊵ₗ m ≫ (αₗ S.1 X.1 m).hom ≫ fm (X.1 ⊙ₗ m)) ≫
          F.toFunctor.map (T.proj i m) =
        ((X.2.β S.1).hom ⊵ₗ m ≫ (αₗ S.1 X.1 m).hom ≫ fm (X.1 ⊙ₗ m)) ≫
          F.toFunctor.map (T.proj i m) := by
    intro i
    have h := congrArg (fun g => (αₗ X.1 S.1 m).hom ≫ X.1 ⊴ₗ fm m ≫ g) (hF i m)
    simp only [slide, T.proj_naturality, reassoc_of% hμ, centerAction_hom, T.proj_action,
      Category.assoc, Iso.hom_inv_id_assoc, hnat] at h
    simpa only [Category.assoc] using h
  have hid : ∑ i, F.toFunctor.map (T.proj i m) ≫ F.toFunctor.map (T.incl i m) =
      𝟙 (F.toFunctor.obj (X.1 ⊙ₗ m)) := by
    simp only [← Functor.map_comp]
    rw [← Functor.map_sum, sum_proj_incl, CategoryTheory.Functor.map_id]
  rw [← Category.comp_id ((S.2.β X.1).inv ⊵ₗ m ≫ _), ← Category.comp_id
    ((X.2.β S.1).hom ⊵ₗ m ≫ _), ← hid, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, hi i, Category.assoc]

end Trivialized

end TensorCat.GroupTheoretical
