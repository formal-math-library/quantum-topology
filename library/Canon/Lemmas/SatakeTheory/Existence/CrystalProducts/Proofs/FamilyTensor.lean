import Canon.Lemmas.DerivedGeometry.FamilyFunctorEdges
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.NerveTensor

/-!
# Tensor products in a family of modules

In a family of modules over a category `T` of tuples of objects on varying schemes, natural
coCartesian maps from a pair to its two entries and to a third object make the functor of the third
object to quasi-coherent sheaves the tensor product of the functors of the entries.

## Main results

* `SatakeTheory.isCoCartesianEdge_edgeTo`: the edges of sheaves are coCartesian.
* `SatakeTheory.nonempty_familyTensor_iso`, `SatakeTheory.nonempty_familyTensor_iso_of_powers`: the
  natural isomorphism.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral (sheafTensor)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {E T : Type (u + 1)} [Category.{u} E] [Category.{u} T]
  {pr : T ⥤ Eᵒᵖ × FinPtd.{u + 1}} {G : E ⥤ Prestack k}
  {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}

/-- The objects over `c`, with the maps over its identity. -/
@[reducible] def ObjectsAt (pr : T ⥤ Eᵒᵖ × FinPtd.{u + 1}) (c : E) : Type (u + 1) :=
  (pr ⋙ CategoryTheory.Prod.fst Eᵒᵖ FinPtd.{u + 1}).Fiber (op c)

/-- The chains of objects over `c`. -/
def objectsAtChains (pr : T ⥤ Eᵒᵖ × FinPtd.{u + 1}) (c : E) :
    nerve (ObjectsAt pr c) ⟶ (operatorFibre pr c : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap Functor.Fiber.fiberInclusion) (range_le_fibre _ _ _
    ((congrArg nerveMap Functor.Fiber.fiberInclusion_comp_eq_const).trans
      (nerveMap_const (op c))))

/-- A lift of an arrow lifts its image. -/
theorem isHomLift_map_comp {A B D : Type*} [Category* A] [Category* B] [Category* D] (p : A ⥤ B)
    (q : B ⥤ D) {R S : B} (f : R ⟶ S) {a b : A} (φ : a ⟶ b) [p.IsHomLift f φ] :
    (p ⋙ q).IsHomLift (q.map f) φ := by
  subst_hom_lift p f φ
  exact IsHomLift.map (p ⋙ q) φ

/-- A strongly coCartesian lift of an arrow is one of its own image. -/
theorem isStronglyCocartesian_map_of_lift {A B : Type*} [Category* A] [Category* B] {p : A ⥤ B}
    {R S : B} {f : R ⟶ S} {a b : A} {φ : a ⟶ b} (h : p.IsStronglyCocartesian f φ) :
    p.IsStronglyCocartesian (p.map φ) φ := by
  have := h.toIsHomLift
  subst_hom_lift p f φ
  exact h

variable {c : E} {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B]

section

variable (h : IsFamilyOver pr G Φ Λ) {S : B ⥤ ObjectsAt pr c}
  {l : nerve B ⟶ (underlying (sheafTensor (G.obj c)).proj : SSet.{u + 1})}
  (hl : l ≫ (underlying (sheafTensor (G.obj c)).proj).ι = nerveMap S ≫ objectsAtChains pr c ≫ Λ c)

include h in
/-- A coCartesian map over a map of pointed finite sets gives a coCartesian edge of sheaves over
it. -/
theorem isCoCartesianEdge_edgeTo {a : ObjectsAt pr c} {b : B} {n : ℕ}
    {ν : FinPtd.of.{u + 1} n ⟶ FinPtd.of 1} (f : a ⟶ S.obj b)
    (hf : pr.IsStronglyCocartesian
      ((𝟙 (op c), ν) : ((op c, FinPtd.of n) : _ × FinPtd.{u + 1}) ⟶ (op c, FinPtd.of 1)) f.1) :
    (sheafTensor (G.obj c)).proj.app _ (edgeTo (C := sheafTensor (G.obj c)) hl f).edge =
        ComposableArrows.mk₁ ν ∧
      IsCoCartesianEdge (sheafTensor (G.obj c)).proj
        (edgeTo (C := sheafTensor (G.obj c)) hl f).edge := by
  have := hf.toIsHomLift
  refine ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app (h.proj c) (op ⦋1⦌))
    ((objectsAtChains pr c).app (op ⦋1⦌) (ComposableArrows.mk₁ f))).trans ?_,
    h.isCoCartesianEdge_app c ((objectsAtChains pr c).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (isStronglyCocartesian_map_of_lift hf)⟩
  let F := pr ⋙ CategoryTheory.Prod.snd Eᵒᵖ FinPtd.{u + 1}
  have : F.IsHomLift ν f.1 := isHomLift_map_comp pr (CategoryTheory.Prod.snd _ _)
    ((𝟙 (op c), ν) : ((op c, FinPtd.of n) : _ × FinPtd.{u + 1}) ⟶ (op c, FinPtd.of 1)) f.1
  refine Eq.trans (b := ComposableArrows.mk₁ (F.map f.1)) (ComposableArrows.ext₁
    (F := ComposableArrows.mk₁ f ⋙ Functor.Fiber.fiberInclusion ⋙ F) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm) ?_
  exact congrArg ComposableArrows.arrowEquiv.symm
    (arrowMk_eq_of_isHomLift F ν f.1)

end

/-- **Tensor products in a family**: natural coCartesian maps over the two projections and the fold
map of two points make the functor to sheaves on the product the tensor product of those on the
factors. -/
theorem nonempty_familyTensor_iso (h : IsFamilyOver pr G Φ Λ) {S : B ⥤ T} {S₂ : A ⥤ T}
    {R₀ R₁ R : A ⥤ B} (r₀ : S₂ ⟶ R₀ ⋙ S) (r₁ : S₂ ⟶ R₁ ⋙ S) (t : S₂ ⟶ R ⋙ S)
    (hS : S ⋙ pr ⋙ CategoryTheory.Prod.fst Eᵒᵖ FinPtd.{u + 1} = (Functor.const _).obj (op c))
    (hS₂ : S₂ ⋙ pr ⋙ CategoryTheory.Prod.fst Eᵒᵖ FinPtd.{u + 1} = (Functor.const _).obj (op c))
    (h₀ : ∀ a, pr.IsStronglyCocartesian ((𝟙 (op c), FinPtd.rho.{u + 1} 2 0) :
      ((op c, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op c, FinPtd.of 1)) (r₀.app a))
    (h₁ : ∀ a, pr.IsStronglyCocartesian ((𝟙 (op c), FinPtd.rho.{u + 1} 2 1) :
      ((op c, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op c, FinPtd.of 1)) (r₁.app a))
    (ht : ∀ a, pr.IsStronglyCocartesian ((𝟙 (op c), FinPtd.fold.{u + 1} 2) :
      ((op c, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op c, FinPtd.of 1)) (t.app a))
    {s : nerve B ⟶ operatorFibre pr c} (hs : s ≫ (operatorFibre pr c).ι = nerveMap S)
    {l : nerve B ⟶ (underlying (sheafTensor (G.obj c)).proj : SSet.{u + 1})}
    (hl : l ≫ (underlying (sheafTensor (G.obj c)).proj).ι = s ≫ Λ c) :
    Nonempty (R ⋙ nerveToColours (sheafTensor (G.obj c)) l ≅
      (R₀ ⋙ nerveToColours (sheafTensor (G.obj c)) l).prod'
        (R₁ ⋙ nerveToColours (sheafTensor (G.obj c)) l) ⋙ tensor _) := by
  let p := pr ⋙ CategoryTheory.Prod.fst Eᵒᵖ FinPtd.{u + 1}
  let S' : B ⥤ ObjectsAt pr c := Functor.Fiber.inducedFunctor hS
  let S₂' : A ⥤ ObjectsAt pr c := Functor.Fiber.inducedFunctor hS₂
  have lift : ∀ {x y : ObjectsAt pr c} (f : x.1 ⟶ y.1) {ν : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1},
      pr.IsStronglyCocartesian ((𝟙 (op c), ν) :
        ((op c, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op c, FinPtd.of 1)) f →
      p.IsHomLift (𝟙 (op c)) f := fun f ν hf =>
    have := hf.toIsHomLift
    isHomLift_map_comp pr (CategoryTheory.Prod.fst _ _) ((𝟙 (op c), ν) :
      ((op c, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op c, FinPtd.of 1)) f
  let r₀' : S₂' ⟶ R₀ ⋙ S' :=
    { app := fun a => ⟨r₀.app a, lift (x := S₂'.obj a) (y := S'.obj (R₀.obj a)) _ (h₀ a)⟩
      naturality := fun a b φ => Subtype.ext (r₀.naturality φ) }
  let r₁' : S₂' ⟶ R₁ ⋙ S' :=
    { app := fun a => ⟨r₁.app a, lift (x := S₂'.obj a) (y := S'.obj (R₁.obj a)) _ (h₁ a)⟩
      naturality := fun a b φ => Subtype.ext (r₁.naturality φ) }
  let t' : S₂' ⟶ R ⋙ S' :=
    { app := fun a => ⟨t.app a, lift (x := S₂'.obj a) (y := S'.obj (R.obj a)) _ (ht a)⟩
      naturality := fun a b φ => Subtype.ext (t.naturality φ) }
  have hs' : s = nerveMap S' ≫ objectsAtChains pr c := (cancel_mono (operatorFibre pr c).ι).1 hs
  have hl' : l ≫ (underlying (sheafTensor (G.obj c)).proj).ι =
      nerveMap S' ≫ objectsAtChains pr c ≫ Λ c := by rw [hl, hs', Category.assoc]
  exact nonempty_nerveToColours_tensor_iso (C := sheafTensor (G.obj c)) hl' r₀' r₁' t' fun a =>
    ⟨isCoCartesianEdge_edgeTo h hl' (r₀'.app a) (h₀ a),
      isCoCartesianEdge_edgeTo h hl' (r₁'.app a) (h₁ a),
      isCoCartesianEdge_edgeTo h hl' (t'.app a) (ht a)⟩

/-- The tensor product in a family, for powers given by their objects and maps. -/
theorem nonempty_familyTensor_iso_of_powers (h : IsFamilyOver pr G Φ Λ)
    (o : ∀ n : ℕ, (Fin n → A) → T)
    (m : ∀ (n : ℕ) {K L : Fin n → A}, (K ⟶ L) → (o n K ⟶ o n L))
    (hid : ∀ n K, m n (𝟙 K) = 𝟙 (o n K))
    (hcomp : ∀ n {K L M : Fin n → A} (f : ∀ i, K i ⟶ L i) (g : ∀ i, L i ⟶ M i),
      m n (fun i => f i ≫ g i) = m n f ≫ m n g)
    (hobj : ∀ n K, pr.obj (o n K) = (op c, FinPtd.of n))
    (hmap : ∀ n {K L : Fin n → A} (f : K ⟶ L),
      HEq (pr.map (m n f)) (𝟙 ((op c, FinPtd.of n) : Eᵒᵖ × FinPtd.{u + 1})))
    (σ : ∀ (K : Fin 2 → A) (a : Fin 2), o 2 K ⟶ o 1 fun _ => K a)
    (hσn : ∀ ⦃K L : Fin 2 → A⦄ (f : K ⟶ L) (a : Fin 2),
      m 2 (fun i => f i) ≫ σ L a = σ K a ≫ m 1 (fun _ => f a))
    (hσ : ∀ K a, pr.IsStronglyCocartesian
      (Prod.mkHom (𝟙 (op c)) (FinPtd.rho.{u + 1} 2 a)) (σ K a))
    {R : (Fin 2 → A) ⥤ A} (μ : ∀ K : Fin 2 → A, o 2 K ⟶ o 1 fun _ => R.obj K)
    (hμn : ∀ ⦃K L : Fin 2 → A⦄ (f : K ⟶ L), m 2 f ≫ μ L = μ K ≫ m 1 (fun _ => R.map f))
    (hμ : ∀ K, pr.IsStronglyCocartesian
      (Prod.mkHom (𝟙 (op c)) (FinPtd.fold.{u + 1} 2)) (μ K))
    {S : A ⥤ T} (hSobj : ∀ K, S.obj K = o 1 fun _ => K)
    (hSmap : ∀ ⦃K L : A⦄ (f : K ⟶ L),
      HEq (S.map f) (m 1 (K := fun _ => K) (L := fun _ => L) fun _ => f))
    {s : nerve A ⟶ (operatorFibre pr c : SSet.{u + 1})}
    (hs : s ≫ (operatorFibre pr c).ι = nerveMap S)
    {l : nerve A ⟶ (underlying (sheafTensor (G.obj c)).proj : SSet.{u + 1})}
    (hl : l ≫ (underlying (sheafTensor (G.obj c)).proj).ι = s ≫ Λ c) :
    Nonempty (R ⋙ nerveToColours (sheafTensor (G.obj c)) l ≅
      (Pi.eval _ 0 ⋙ nerveToColours (sheafTensor (G.obj c)) l).prod'
        (Pi.eval _ 1 ⋙ nerveToColours (sheafTensor (G.obj c)) l) ⋙ tensor _) := by
  let S₂ : (Fin 2 → A) ⥤ T := { obj := o 2, map := m 2, map_id := hid 2, map_comp := hcomp 2 }
  let S₁ : A ⥤ T :=
    { obj := fun K => o 1 fun _ => K
      map := fun f => m 1 fun _ => f
      map_id := fun K => hid 1 _
      map_comp := fun f g => hcomp 1 (fun _ => f) (fun _ => g) }
  have hS : S = S₁ := CategoryTheory.Functor.hext hSobj fun _ _ f => hSmap f
  subst hS
  have h₁ : S₁ ⋙ pr = (Functor.const A).obj (op c, FinPtd.of 1) :=
    CategoryTheory.Functor.hext (fun _ => hobj 1 _) fun _ _ f => hmap 1 fun _ => f
  have h₂ : S₂ ⋙ pr = (Functor.const (Fin 2 → A)).obj (op c, FinPtd.of 2) :=
    CategoryTheory.Functor.hext (hobj 2) fun _ _ f => hmap 2 f
  exact nonempty_familyTensor_iso h (S := S₁) (S₂ := S₂) (R₀ := Pi.eval _ 0) (R₁ := Pi.eval _ 1)
    (R := R) { app := fun K => σ K 0, naturality := fun _ _ f => hσn f 0 }
    { app := fun K => σ K 1, naturality := fun _ _ f => hσn f 1 }
    { app := fun K => μ K, naturality := fun _ _ f => hμn f }
    (congrArg (· ⋙ CategoryTheory.Prod.fst _ _) h₁) (congrArg (· ⋙ CategoryTheory.Prod.fst _ _) h₂)
    (fun K => hσ K 0) (fun K => hσ K 1) hμ hs hl

end SatakeTheory

end
