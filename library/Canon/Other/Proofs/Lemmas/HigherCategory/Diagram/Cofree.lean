import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Codiscrete.Functor
import Canon.Other.Proofs.Lemmas.HigherCategory.ConstantSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Cofree diagrams of contractible spaces

For an index `j₀` and a nonempty type `T` the functions on the arrows into `j₀`, made contractible,
form an injectively fibrant diagram, whose maps from a diagram `X` are the functions on the
vertices of `X j₀`. Over Segal's category it is a symmetric monoidal complete `n`-fold Segal
space: a trivial category with many objects.
-/

open CategoryTheory Limits Simplicial Opposite

namespace Canon.cofreeDiagram

variable {J : Type} [SmallCategory J] (T : Type) (j₀ : J) {X : J ⥤ SSet.{0}}

/-- The functions on the arrows into an index, as a diagram of sets. -/
abbrev functions : J ⥤ Type where
  obj j := (j ⟶ j₀) → T
  map a := ↾fun φ b ↦ φ (a ≫ b)
  map_id _ := ConcreteCategory.hom_ext _ _ fun φ ↦ funext fun b ↦ congrArg φ (Category.id_comp b)
  map_comp a a' := ConcreteCategory.hom_ext _ _ fun φ ↦ funext fun b ↦
    congrArg φ (Category.assoc _ _ b)

/-- The cofree diagram of contractible spaces. -/
abbrev obj : J ⥤ SSet.{0} :=
  functions T j₀ ⋙ codiscreteSpace.functor

variable {T j₀}

/-- The function on vertices at `j₀` of a map into the cofree diagram. -/
def value (u : X ⟶ obj T j₀) (x : (X.obj j₀) _⦋0⦌) : T :=
  codiscreteSpace.vertices (T := (j₀ ⟶ j₀) → T) (u.app j₀) x (𝟙 _)

/-- A map into the cofree diagram is determined by that function, at every index. -/
theorem vertices_app (u : X ⟶ obj T j₀) {j : J} (x : (X.obj j) _⦋0⦌) (b : j ⟶ j₀) :
    codiscreteSpace.vertices (T := (j ⟶ j₀) → T) (u.app j) x b =
      value u ((X.map b).app _ x) := by
  refine Eq.trans ?_
    (congrFun (congrArg (fun v ↦ codiscreteSpace.vertices v x) (u.naturality b)) (𝟙 _)).symm
  exact (congrArg (codiscreteSpace.vertices (T := (j ⟶ j₀) → T) (u.app j) x)
    (Category.comp_id b)).symm

/-- The map into the cofree diagram given by a function on the vertices at `j₀`. -/
def lift (c : (X.obj j₀) _⦋0⦌ → T) : X ⟶ obj T j₀ where
  app j := codiscreteSpace.lift fun x b ↦ c ((X.map b).app _ x)
  naturality i j a := by
    refine codiscreteSpace.hom_ext (funext fun x ↦ ?_)
    show codiscreteSpace.vertices (T := (j ⟶ j₀) → T)
        (X.map a ≫ codiscreteSpace.lift fun x b ↦ c ((X.map b).app _ x)) x =
      codiscreteSpace.vertices (T := (j ⟶ j₀) → T)
        (codiscreteSpace.lift (fun x b ↦ c ((X.map b).app _ x)) ≫
          codiscreteSpace.map ((functions T j₀).map a)) x
    rw [codiscreteSpace.vertices_comp, codiscreteSpace.vertices_lift,
      codiscreteSpace.vertices_comp, codiscreteSpace.map, codiscreteSpace.vertices_lift]
    funext b
    refine (congrArg c ?_).trans (congrArg (fun v ↦ v (a ≫ b))
      (congrFun (codiscreteSpace.vertices_lift fun x b ↦ c ((X.map b).app _ x)) x)).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp a b) (op ⦋0⦌)) x).symm

/-- The function of the map of a function is that function. -/
theorem value_lift (c : (X.obj j₀) _⦋0⦌ → T) : value (lift c) = c := funext fun x ↦ by
  show codiscreteSpace.vertices (codiscreteSpace.lift fun x b ↦ c ((X.map b).app _ x)) x (𝟙 _) = _
  rw [codiscreteSpace.vertices_lift]
  exact congrArg c (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id j₀) (op ⦋0⦌)) x)

/-- Maps into the cofree diagram with the same function are equal. -/
theorem hom_ext {u v : X ⟶ obj T j₀} (h : value u = value v) : u = v :=
  NatTrans.ext (funext fun _ ↦ codiscreteSpace.hom_ext (funext fun x ↦ funext fun b ↦
    (vertices_app u x b).trans ((congrFun h _).trans (vertices_app v x b).symm)))

variable (T j₀) [Nonempty T]

/-- The cofree diagram is injectively fibrant. -/
theorem isInjectivelyFibrant : IsInjectivelyFibrant (obj T j₀) := by
  intro A B i hi _ u
  have : Mono (i.app j₀) := (NatTrans.mono_iff_mono_app i).1 hi j₀
  have hinj : Function.Injective ((i.app j₀).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app (i.app j₀)).1 inferInstance _)
  refine ⟨lift (Function.extend ((i.app j₀).app (op ⦋0⦌)) (value u)
    fun _ ↦ Classical.arbitrary T), hom_ext (funext fun x ↦ ?_)⟩
  refine Eq.trans ?_ (hinj.extend_apply (value u) (fun _ ↦ Classical.arbitrary T) x)
  exact congrFun (value_lift _) _

variable {n : ℕ} (j : SegalGamma × (MultiSimplex n)ᵒᵖ)

/-- Each level of the cofree diagram is a complete `n`-fold Segal space, being contractible. -/
theorem isComplete_level (m : ℕ) :
    (GammaSpace.level (obj T j) m).IsCompleteNFoldSegalSpace := by
  let Z : SSet.{0} := nerve (Codiscrete PUnit.{1})
  have hZ : SSet.KanComplex Z := codiscreteSpace.kanComplex
  have hconst : MultiSimplicialSpace.IsCompleteNFoldSegalSpace
      ((Functor.const (MultiSimplex n)ᵒᵖ).obj Z) :=
    { isKan := fun _ ↦ hZ
      isSegal := fun _ _ ↦ (isCompleteSegalSpace_const Z hZ).toIsSegalSpace
      essentiallyConstant := fun _ _ _ ↦ IsWeakEquivalence.id _
      isComplete := fun _ _ _ ↦ isCompleteSegalSpace_const Z hZ }
  let F : GammaSpace.level (obj T j) m ⟶ (Functor.const (MultiSimplex n)ᵒᵖ).obj Z :=
    { app := fun k ↦ codiscreteSpace.map
        (S := ((SegalGamma.mk m, k) ⟶ j) → T) fun _ ↦ PUnit.unit
      naturality := fun k l a ↦ codiscreteSpace.hom_ext (funext fun _ ↦ rfl) }
  have hF : IsLevelwiseWeakEquivalence F := fun k ↦
    codiscreteSpace.isWeakEquivalence_map (S := ((SegalGamma.mk m, k) ⟶ j) → T) fun _ ↦ PUnit.unit
  have hX : ∀ k, SSet.KanComplex ((GammaSpace.level (obj T j) m).obj k) := fun k ↦
    codiscreteSpace.kanComplex (T := ((SegalGamma.mk m, k) ⟶ j) → T)
  exact MultiSimplicialSpace.IsCompleteNFoldSegalSpace.of_levelwise_target hconst hF hX

/-- The Segal maps of the cofree diagram are weak equivalences of contractible spaces. -/
theorem isWeakEquivalence_segalMap (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (GammaSpace.segalMap (obj T j) m k) := by
  let A : GammaSpace n := obj T j
  let r : (∏ᶜ fun _ : Fin m ↦ (A.level 1).obj k) ⟶ (A.level m).obj k :=
    codiscreteSpace.lift (T := ((SegalGamma.mk m, k) ⟶ j) → T) fun _ _ ↦ Classical.arbitrary T
  refine IsWeakEquivalence.of_homotopy_inverse _ r
    (codiscreteSpace.homotopy (T := ((SegalGamma.mk m, k) ⟶ j) → T) _ _) ?_
  let H := fun β : Fin m ↦ codiscreteSpace.homotopy (T := ((SegalGamma.mk 1, k) ⟶ j) → T)
    ((r ≫ A.segalMap m k) ≫ Limits.Pi.π _ β) (Limits.Pi.π _ β)
  exact
    { h := Limits.Pi.lift fun β ↦ (H β).h
      h₀ := Limits.Pi.hom_ext _ _ fun β ↦ (Category.assoc _ _ _).trans
        ((congrArg (SSet.ι₀ ≫ ·) (Limits.Pi.lift_π _ β)).trans ((H β).h₀.trans (by rfl)))
      h₁ := Limits.Pi.hom_ext _ _ fun β ↦ (Category.assoc _ _ _).trans
        ((congrArg (SSet.ι₁ ≫ ·) (Limits.Pi.lift_π _ β)).trans ((H β).h₁.trans (by rfl)))
      rel := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨_, h⟩, _⟩ ↦ h.elim }

/-- Over Segal's category the cofree diagram is a symmetric monoidal complete `n`-fold Segal
space, contractible at every index. -/
theorem isSymmetricMonoidalComplete :
    GammaSpace.IsSymmetricMonoidalCompleteNFoldSegalSpace (obj T j : GammaSpace n) :=
  ⟨⟨fun m ↦ (isComplete_level T j m).toIsNFoldSegalSpace, isWeakEquivalence_segalMap T j⟩,
    isComplete_level T j⟩

end Canon.cofreeDiagram
