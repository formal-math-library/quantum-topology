import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.SatakeTheory.Existence.ReverseOrders
import Canon.SatakeTheory.OperatorChange

/-!
# Families that do not see the orders of operations

Let spaces over the operations of the factorisation operad have an involution over the one that
turns the orders of all operations round.  Then so has the family on correspondences.  It fixes the
simplices over chains of operators that are fixed, if the involution of the spaces fixes the
simplices over fixed chains of operations, and it keeps coCartesian edges.

## Main definitions and results

* `SatakeTheory.reverseOperation`: the operation with its orders turned round.
* `SatakeTheory.reverseFamily p g hω hβ`: the map of families.
* `SatakeTheory.reverseFamily_app_eq`: the simplices over fixed chains are fixed.
* `SatakeTheory.isCoCartesianEdge_reverseFamily`: coCartesian edges stay so.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

/-- The operation with its orders turned round. -/
def reverseOperation : FactorisationOperation.{w} ⥤ FactorisationOperation.{w} :=
  operationImage reverseOrders toFinPtd

theorem reverseOperation_comp_self : reverseOperation.{w} ⋙ reverseOperation = 𝟭 _ :=
  rfl

variable {n : ℕ} {B E W : SSet.{w}} {ω : W ⟶ nerve FactorisationOperation.{w}} {β : W ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (g : W ⟶ W) (hω : g ≫ ω = ω ≫ nerveMap reverseOperation)
  (hβ : g ≫ β = β)

/-- The points over the parts of a chain, as points over those of the chain turned round. -/
def reversePoints (σ : ComposableArrows FactorisationOperad.{w} n) :
    partPoints (π := toFinPtd) ω (σ ⋙ reverseOrders) ⟶ partPoints (π := toFinPtd) ω σ :=
  partPointsImage (G := reverseOrders) (π := toFinPtd) (ω' := ω) g hω (σ ⋙ reverseOrders)

/-- The map between points over parts commutes with restriction to faces. -/
private theorem commSq_partPointsImage {O K : Type w} [Category.{0} O] [Category.{0} K] {G : K ⥤ O}
    {π : O ⥤ FinPtd.{w}} {n l : ℕ} {W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)}
    {ω' : W' ⟶ nerve (Operation (G ⋙ π))} (g : W' ⟶ W)
    (hω : g ≫ ω = ω' ≫ nerveMap (operationImage G π)) (σ : ComposableArrows K n)
    (τ : Fin (l + 1) →o Fin (n + 1)) :
    CommSq (partPointsImage g hω (σ.whiskerLeft τ.monotone.functor)) (partPoints.restrict ω' σ τ)
      (partPoints.restrict ω (σ ⋙ G) τ) (partPointsImage g hω σ) :=
  ⟨partPointsImage_restrict g hω σ τ⟩

/-- Turning points round commutes with restriction to faces. -/
private theorem commSq_reversePoints {l : ℕ} (σ : ComposableArrows FactorisationOperad.{w} n)
    (τ : Fin (l + 1) →o Fin (n + 1)) :
    CommSq (reversePoints g hω (σ.whiskerLeft τ.monotone.functor))
      (partPoints.restrict ω (σ ⋙ reverseOrders) τ) (partPoints.restrict ω σ τ)
      (reversePoints g hω σ) :=
  commSq_partPointsImage (G := reverseOrders) (π := toFinPtd) (ω' := ω) g hω (σ ⋙ reverseOrders) τ

private theorem comp_comp_of_commSq {C : Type*} [Category* C] {P Q R S T : C} {a : P ⟶ Q}
    {b : P ⟶ R} {c : Q ⟶ S} {d : R ⟶ S} (h : CommSq a b c d) (s : S ⟶ T) :
    a ≫ c ≫ s = 𝟙 P ≫ b ≫ d ≫ s := by
  rw [Category.id_comp, ← Category.assoc, h.w, Category.assoc]

/-- A simplex turned round restricts to its faces turned round. -/
private theorem reverse_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : CorrespondenceSimplex ω β p d) (x' : CorrespondenceSimplex ω β p d')
    (hx : x' = (correspondenceFamily ω β p).map θ x)
    (h : IsCorrespondenceSection ω β p (x.1 ⋙ reverseOrders) (reversePoints g hω x.1 ≫ x.2.1))
    (h' : IsCorrespondenceSection ω β p (x'.1 ⋙ reverseOrders)
      (reversePoints g hω x'.1 ≫ x'.2.1)) :
    (⟨x'.1 ⋙ reverseOrders, reversePoints g hω x'.1 ≫ x'.2.1, h'⟩ :
        CorrespondenceSimplex ω β p d') =
      (correspondenceFamily ω β p).map θ
        ⟨x.1 ⋙ reverseOrders, reversePoints g hω x.1 ≫ x.2.1, h⟩ := by
  subst hx
  obtain ⟨σ, s, hs⟩ := x
  exact CorrespondenceSimplex.ext ω β p rfl
    (comp_comp_of_commSq (commSq_reversePoints g hω σ θ.unop.toOrderHom) s)

/-- The map of families on correspondences that an involution of the spaces gives over the one that
turns the orders of operations round. -/
def reverseFamily : correspondenceFamily ω β p ⟶ correspondenceFamily ω β p where
  app _ := ↾fun x => ⟨x.1 ⋙ reverseOrders, reversePoints g hω x.1 ≫ x.2.1,
    isCorrespondenceSection_image (G := reverseOrders) (π := toFinPtd) (ω' := ω)
      (σ := x.1 ⋙ reverseOrders) p g hω hβ x.2.2⟩
  naturality {_ _} θ := ConcreteCategory.hom_ext _ _ fun x =>
    reverse_map p g hω θ x _ rfl _ _

/-- The map lies over the one that turns the orders of operations round. -/
theorem reverseFamily_proj : reverseFamily p g hω hβ ≫ correspondenceFamily.proj ω β p =
    correspondenceFamily.proj ω β p ≫ nerveMap reverseOrders :=
  rfl

variable {g}

/-- The map between points over parts commutes with the two projections. -/
private theorem commSq_partPointsImage_proj {O K : Type w} [Category.{0} O] [Category.{0} K]
    {G : K ⥤ O} {π : O ⥤ FinPtd.{w}} {W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)}
    {ω' : W' ⟶ nerve (Operation (G ⋙ π))} (g : W' ⟶ W)
    (hω : g ≫ ω = ω' ≫ nerveMap (operationImage G π)) (σ : ComposableArrows K n) :
    CommSq (partPointsImage g hω σ) (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω')
        (pullback.fst (nerveMap (SubOperation.toOperation (σ ⋙ G))) ω) (nerveMap (partImage σ)) ∧
      CommSq (partPointsImage g hω σ) (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω')
        (pullback.snd (nerveMap (SubOperation.toOperation (σ ⋙ G))) ω) g :=
  ⟨⟨partPointsImage_fst g hω σ⟩, ⟨partPointsImage_snd g hω σ⟩⟩

/-- Two maps between fibre products are inverse if they are so on the factors. -/
private theorem commSq_self_of_pullback {A A' Z : SSet.{w}} {f : A ⟶ Z} {f' : A' ⟶ Z} {ω : W ⟶ Z}
    {a : pullback f ω ⟶ pullback f' ω} {b : pullback f' ω ⟶ pullback f ω} {u : A ⟶ A'} {v : A' ⟶ A}
    (ha : CommSq a (pullback.fst f ω) (pullback.fst f' ω) u ∧
      CommSq a (pullback.snd f ω) (pullback.snd f' ω) g)
    (hb : CommSq b (pullback.fst f' ω) (pullback.fst f ω) v ∧
      CommSq b (pullback.snd f' ω) (pullback.snd f ω) g)
    (huv : u ≫ v = 𝟙 A) (hg : g ≫ g = 𝟙 W) : CommSq a (𝟙 _) b (𝟙 _) :=
  ⟨pullback.hom_ext
    (by rw [Category.assoc, hb.1.w, ← Category.assoc, ha.1.w, Category.assoc, huv, Category.comp_id,
      Category.id_comp, Category.id_comp])
    (by rw [Category.assoc, hb.2.w, ← Category.assoc, ha.2.w, Category.assoc, hg, Category.comp_id,
      Category.id_comp, Category.id_comp])⟩

private theorem nerveMap_comp_eq_id {A A' : Type w} [Category.{0} A] [Category.{0} A'] {F : A ⥤ A'}
    {F' : A' ⥤ A} (h : F ⋙ F' = 𝟭 A) : nerveMap F ≫ nerveMap F' = 𝟙 (nerve A) :=
  (congrArg (fun F : A ⥤ A => nerveMap F) h :)

/-- Turning a chain round twice gives back the points over its parts. -/
private theorem commSq_reversePoints_self (hg : g ≫ g = 𝟙 W)
    (σ : ComposableArrows FactorisationOperad.{w} n) :
    CommSq (reversePoints g hω (σ ⋙ reverseOrders)) (𝟙 (partPoints (π := toFinPtd) ω σ))
      (reversePoints g hω σ) (𝟙 (partPoints (π := toFinPtd) ω σ)) :=
  commSq_self_of_pullback
    (commSq_partPointsImage_proj (G := reverseOrders) (π := toFinPtd) (ω' := ω) g hω
      ((σ ⋙ reverseOrders) ⋙ reverseOrders))
    (commSq_partPointsImage_proj (G := reverseOrders) (π := toFinPtd) (ω' := ω) g hω
      (σ ⋙ reverseOrders)) (nerveMap_comp_eq_id rfl) hg

private theorem comp_comp_of_commSq_id {C : Type*} [Category* C] {P Q T : C} {a : P ⟶ Q}
    {c : Q ⟶ P} (h : CommSq a (𝟙 P) c (𝟙 P)) (s : P ⟶ T) : a ≫ c ≫ s = 𝟙 P ≫ s := by
  rw [← Category.assoc, h.w, Category.id_comp]

/-- A simplex turned round twice is itself. -/
private theorem reverse_reverse (hg : g ≫ g = 𝟙 W) {d : SimplexCategoryᵒᵖ}
    (x : CorrespondenceSimplex ω β p d)
    (h : IsCorrespondenceSection ω β p ((x.1 ⋙ reverseOrders) ⋙ reverseOrders)
      (reversePoints g hω (x.1 ⋙ reverseOrders) ≫ reversePoints g hω x.1 ≫ x.2.1)) :
    (⟨(x.1 ⋙ reverseOrders) ⋙ reverseOrders,
      reversePoints g hω (x.1 ⋙ reverseOrders) ≫ reversePoints g hω x.1 ≫ x.2.1, h⟩ :
        CorrespondenceSimplex ω β p d) = x := by
  obtain ⟨σ, s, hs⟩ := x
  exact CorrespondenceSimplex.ext ω β p rfl
    (comp_comp_of_commSq_id (commSq_reversePoints_self hω hg σ) s)

/-- The map is an involution if that of the spaces is. -/
theorem reverseFamily_comp_self (hg : g ≫ g = 𝟙 W) :
    reverseFamily p g hω hβ ≫ reverseFamily p g hω hβ = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => reverse_reverse p hω hg x _)

/-- The map keeps coCartesian edges. -/
theorem isCoCartesianEdge_reverseFamily (hg : g ≫ g = 𝟙 W) {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : IsCoCartesianEdge (correspondenceFamily.proj ω β p) e) :
    IsCoCartesianEdge (correspondenceFamily.proj ω β p) ((reverseFamily p g hω hβ).app _ e) := by
  have h := reverseFamily_comp_self p hω hβ hg
  have : IsIso (reverseFamily p g hω hβ) := ⟨_, h, h⟩
  have : IsIso (nerveMap reverseOrders.{w}) := ⟨nerveMap reverseOrders, rfl, rfl⟩
  have he' : (reverseFamily p g hω hβ).app _ ((reverseFamily p g hω hβ).app _ e) = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e
  exact IsCoCartesianEdge.of_isPullback
    (IsPullback.of_horiz_isIso ⟨reverseFamily_proj p g hω hβ⟩) (he'.symm ▸ he)

/-- The parts of equal chains. -/
def partsOfEq {σ τ : ComposableArrows FactorisationOperad.{w} n} (h : σ = τ) :
    SubOperation toFinPtd σ ⥤ SubOperation toFinPtd τ where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last,
    Fin.cast (congrArg (fun σ => (toFinPtd.obj (σ.obj x.last)).card) h) x.root⟩
  map f := ⟨f.first_le, f.level_le, f.last_le, by
    subst h
    exact f.map_root⟩

theorem partsOfEq_toOperation {σ τ : ComposableArrows FactorisationOperad.{w} n} (h : σ = τ) :
    partsOfEq h ⋙ SubOperation.toOperation τ = SubOperation.toOperation σ := by
  subst h
  rfl

/-- Points over the parts of equal chains. -/
theorem eqToHom_partPoints {σ τ : ComposableArrows FactorisationOperad.{w} n} (h : σ = τ) :
    eqToHom (congrArg (partPoints (π := toFinPtd) ω) h) ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ nerveMap (partsOfEq h) ∧
      eqToHom (congrArg (partPoints (π := toFinPtd) ω) h) ≫ pullback.snd _ _ =
        pullback.snd _ _ := by
  subst h
  exact ⟨(Category.id_comp _).trans (Category.comp_id _).symm, Category.id_comp _⟩

/-- The parts of a fixed chain, turned round, are themselves. -/
theorem partImage_eq_partsOfEq {σ : ComposableArrows FactorisationOperad.{w} n}
    (h : σ ⋙ reverseOrders = σ) :
    partImage (G := reverseOrders) (π := toFinPtd) (σ ⋙ reverseOrders) = partsOfEq h :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- The operations under a fixed chain are fixed. -/
theorem toOperation_comp_reverseOperation {σ : ComposableArrows FactorisationOperad.{w} n}
    (h : σ ⋙ reverseOrders = σ) :
    SubOperation.toOperation (π := toFinPtd) (σ ⋙ reverseOrders) ⋙ reverseOperation =
      SubOperation.toOperation (σ ⋙ reverseOrders) :=
  (congrArg (· ⋙ SubOperation.toOperation σ) (partImage_eq_partsOfEq h)).trans
    (partsOfEq_toOperation h)

/-- **Simplices over chains of operators that compare no inputs are fixed.** -/
theorem reverseFamily_app_eq {d : SimplexCategoryᵒᵖ} (x : CorrespondenceSimplex ω β p d)
    (h : x.1 ⋙ reverseOrders = x.1) (hfix : ∀ {m : SimplexCategoryᵒᵖ} (w : W.obj m),
      (nerveMap reverseOperation).app m (ω.app m w) = ω.app m w → g.app m w = w) :
    (reverseFamily p g hω hβ).app d x = x := by
  refine CorrespondenceSimplex.ext ω β p h (congrArg (· ≫ x.2.1) ?_)
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation x.1)) (g := ω) ?_ ?_
  · refine (partPointsImage_fst _ hω _).trans (Eq.trans ?_ (eqToHom_partPoints h).1.symm)
    exact congrArg (fun F => pullback.fst _ _ ≫ nerveMap F) (partImage_eq_partsOfEq h)
  · refine (partPointsImage_snd _ hω _).trans (Eq.trans ?_ (eqToHom_partPoints h).2.symm)
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => hfix _ ?_)
    have hz := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation (π := toFinPtd) (x.1 ⋙ reverseOrders)))
      (g := ω)) m) z
    refine (congrArg ((nerveMap reverseOperation).app m) hz.symm).trans (Eq.trans ?_ hz)
    exact congrArg (fun F => (nerveMap F).app m ((pullback.fst (nerveMap
      (SubOperation.toOperation (π := toFinPtd) (x.1 ⋙ reverseOrders))) ω).app m z))
      (toOperation_comp_reverseOperation h)

end SatakeTheory

end
