import Canon.Lemmas.ComplementaryLemmas.InftyCat.RetractSegal
import Canon.Lemmas.HigherCat.FlagPart
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.WideFamilies
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# The corners of the arrows of a Morita category

The arrows of the fold Segal space of algebras with two multiplications are algebras of the shape
`([1], [1])` whose two ends in the first direction are equivalent to identities.

## Main results

* `Supplements.exists_edge_degenerate`: cells of the underlying fold Segal space.
* `Supplements.PointedMorita.exists_edge_strict`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat
open AdditionalLemmas.SegalCompletion (classifyingFunctor)

noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Supplements

variable {n : ℕ} {𝒜 : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- The first members of chains. -/
def chainMember (a : (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ) :
    (Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).obj a ⟶ 𝒜.obj a.1 :=
  (core _).ι ≫ SSet.evalAt _ (SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const ⦋0⦌ a.2.unop 0))

/-- The first member of a chain. -/
theorem chainMember_app (a : (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ)
    (z : ((Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).obj a) _⦋0⦌) :
    (chainMember a).app _ z = firstValue a z := rfl

/-- Restriction of chains with one member. -/
theorem firstValue_map {a a' : (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ} (t : a ⟶ a')
    (ha : a.2 = op ⦋0⦌) (z : ((Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).obj a) _⦋0⦌) :
    firstValue a' (((Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).map t).app _ z) =
      (𝒜.map t.1).app _ (firstValue a z) := by
  obtain ⟨I, l⟩ := a
  obtain rfl : l = op ⦋0⦌ := ha
  exact congrArg (fun v => (𝒜.map t.1).app (op ⦋0⦌) (AdditionalLemmas.InfinityTwo.homValue
    (K := SSet.stdSimplex.obj ⦋0⦌) (X := 𝒜.obj I) z.1 (𝟙 (op ⦋0⦌)) v))
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

variable {A : NUpleSimplicialSpace.{u} (n + 1)} (b : A ≅ (familyChains n).obj 𝒜)

/-- The member that a cell of an uple simplicial space of chains begins with. -/
def cellStart (K : Fin (n + 1) → SimplexCategory) :
    A.obj (op K) ⟶ 𝒜.obj (op ((initFunctor n).obj K)) :=
  b.hom.app (op K) ≫ chainMember (op ((initFunctor n).obj K), op (K (Fin.last n)))

/-- Restriction of cells. -/
theorem cellStart_map {K K' : Fin (n + 1) → SimplexCategory} (f : K' ⟶ K)
    (hK : K (Fin.last n) = ⦋0⦌) (x : (A.obj (op K)) _⦋0⦌) :
    (cellStart b K').app _ ((A.map f.op).app _ x) =
      (𝒜.map ((initFunctor n).map f).op).app _ ((cellStart b K).app _ x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (b.hom.naturality f.op) (op ⦋0⦌)) x
  exact (congrArg (firstValue (𝒜 := 𝒜) (op ((initFunctor n).obj K'), op (K' (Fin.last n)))) h).trans
    (firstValue_map (a := (op ((initFunctor n).obj K), op (K (Fin.last n))))
      (a' := (op ((initFunctor n).obj K'), op (K' (Fin.last n))))
      (((initFunctor n).map f).op, (f (Fin.last n)).op) (congrArg op hK) _)

/-- **The cells of the underlying fold Segal space** have degenerate ends, up to an equivalence. -/
theorem exists_edge_degenerate (hA : ∀ K, SSet.KanComplex (A.obj K))
    {K M M₀ : Fin (n + 1) → SimplexCategory} (f : M ⟶ K) (g : M ⟶ M₀)
    (hg : flagDegeneracy n g.op) (hK : K (Fin.last n) = ⦋0⦌) (hM₀ : M₀ (Fin.last n) = ⦋0⦌)
    (x : (((underlyingSegal (n + 1)).obj A).obj (op K)) _⦋0⦌) :
    ∃ (y : (𝒜.obj (op ((initFunctor n).obj M₀))) _⦋0⦌) (e : SSet.Edge
      ((𝒜.map ((initFunctor n).map f).op).app _ ((cellStart b K).app _
        ((((underlyingSegalCounit (n + 1)).app A).app (op K)).app _ x)))
      ((𝒜.map ((initFunctor n).map g).op).app _ y)), IsInvertibleEdge e := by
  obtain ⟨⟨x', hx'⟩, hx⟩ := range_underlyingSegalCounit_subset hA n (op K) (op ⦋0⦌) ⟨x, rfl⟩
  obtain rfl : x' = (((underlyingSegalCounit (n + 1)).app A).app (op K)).app _ x := hx
  obtain ⟨c, hc⟩ := mem_componentsSubcomplex_zero.1 hx' f.op g.op hg
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hc
  have := hA (op M)
  obtain ⟨e⟩ := SSet.exists_edge_of_π₀_eq hc.symm
  have he := (isInvertibleEdge_of_kanComplex e).map (cellStart b M)
  exact ⟨(cellStart b M₀).app _ y, SSet.Edge.mk (e.map (cellStart b M)).edge
    ((e.map (cellStart b M)).src_eq.trans (cellStart_map b f hK _))
    ((e.map (cellStart b M)).tgt_eq.trans (cellStart_map b g hM₀ _)),
      isInvertibleEdge_of_edge_eq (f := e.map (cellStart b M)) rfl he⟩

/-- The arrows of an uple simplicial space of chains, as members. -/
theorem pointsOfChainsIso_cellsChainsIso_app {k : ℕ} (x : lastFamily A _⦋k⦌ _⦋0⦌) :
    ((pointsOfChainsIso (cellsChainsIso b)).hom.app (op ⦋k⦌)).app (op ⦋0⦌) x =
      (𝒜.map (eqToHom (op_initFunctor_cellIndex ⦋k⦌))).app _
        ((cellStart b ((cellIndexFunctor n (n + 1)).obj (⦋k⦌, ⦋0⦌))).app _ x) := by
  let K := (cellIndexFunctor n (n + 1)).obj (⦋k⦌, ⦋0⦌)
  let z : (((familyChains n).obj 𝒜).obj (op K)) _⦋0⦌ := (b.hom.app (op K)).app _ x
  have h : ((op ((initFunctor n).obj K), op (K (Fin.last n))) :
      (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ) = (op ((lastShape n).obj ⦋k⦌), op ⦋0⦌) :=
    Prod.ext (op_initFunctor_cellIndex ⦋k⦌)
      (congrArg (fun F => op (F.obj (⦋k⦌, ⦋0⦌))) (cellIndexFunctor_comp_eval_last n))
  have e : (cellShapesIso n).hom.app (op ⦋k⦌, op ⦋0⦌) = eqToHom h := by
    rw [cellShapesIso, eqToIso.hom, eqToHom_app]
    rfl
  have e₁ : ((pointsOfChainsIso (cellsChainsIso b)).hom.app (op ⦋k⦌)).app (op ⦋0⦌) x =
      firstValue (𝒜 := 𝒜) (op ((lastShape n).obj ⦋k⦌), op ⦋0⦌) (((Functor.uncurry.obj (𝒜 ⋙
        classifyingFunctor)).map ((cellShapesIso n).hom.app (op ⦋k⦌, op ⦋0⦌))).app _ z) :=
    congrArg₂ (AdditionalLemmas.InfinityTwo.homValue (K := SSet.stdSimplex.obj ⦋0⦌)
        (X := 𝒜.obj (op ((lastShape n).obj ⦋k⦌)))
        (((Functor.uncurry.obj (𝒜 ⋙ classifyingFunctor)).map
          ((cellShapesIso n).hom.app (op ⦋k⦌, op ⦋0⦌))).app (op ⦋0⦌) z).1)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      (congrArg SSet.stdSimplex.objEquiv.symm (Subsingleton.elim _ _))
  exact e₁.trans ((congrArg (fun t :
      ((op ((initFunctor n).obj K), op (K (Fin.last n))) :
        (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ) ⟶ (op ((lastShape n).obj ⦋k⦌), op ⦋0⦌) =>
    firstValue (𝒜 := 𝒜) (op ((lastShape n).obj ⦋k⦌), op ⦋0⦌) (((Functor.uncurry.obj (𝒜 ⋙
      classifyingFunctor)).map t).app (op ⦋0⦌) z)) e).trans (firstValue_eqToHom (𝒜 := 𝒜) h z))

/-- Composites of restrictions. -/
theorem map_map_apply_eq {J : Type*} [Category* J] {F : J ⥤ SSet.{u}} {a b c : J} (f : a ⟶ b)
    (g : b ⟶ c) {d : SimplexCategoryᵒᵖ} (x : (F.obj a).obj d) :
    (F.map g).app d ((F.map f).app d x) = (F.map (f ≫ g)).app d x := by
  rw [F.map_comp]
  rfl

/-- Equal shapes have the same algebras. -/
theorem shapeIso_hom_app {𝒟 ℬ 𝒞 : Type*} [Category* 𝒟] [Category* ℬ] [Category* 𝒞] {A : 𝒟 ⥤ ℬ}
    {B : ℬ ⥤ 𝒞} {S : 𝒟 ⥤ 𝒞} (hS : S = A ⋙ B) (R : 𝒞ᵒᵖ ⥤ SSet.{u}) (k : 𝒟ᵒᵖ) :
    (shapeIso hS R).hom.app k =
      R.map (eqToHom (congrArg (fun S : 𝒟 ⥤ 𝒞 => op (S.obj k.unop)) hS)) := by
  subst hS
  exact (R.map_id _).symm

/-- The components of equalities of multi-indices. -/
theorem eqToHom_op_unop_apply {m : ℕ} {I J : Fin m → SimplexCategory} (h : op I = op J)
    (i : Fin m) :
    (eqToHom h).unop i = eqToHom (congrFun (op_injective h) i).symm := by
  obtain rfl := op_injective h
  rfl

section Corners

/-- The shape of a corner of an arrow. -/
def cornerIndex : Fin 3 → SimplexCategory := fun i => match i with
  | 0 => ⦋0⦌
  | 1 => ⦋1⦌
  | 2 => ⦋0⦌

/-- The corners of an arrow. -/
def cornerFace (v : Fin 2) : cornerIndex ⟶ (cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌) := fun i =>
  match i with
  | 0 => SimplexCategory.const ⦋0⦌ ⦋1⦌ v
  | 1 => 𝟙 ⦋1⦌
  | 2 => 𝟙 ⦋0⦌

/-- Identities as corners. -/
def cornerDegeneracy : cornerIndex ⟶ fun _ => ⦋0⦌ := fun i => match i with
  | 0 => 𝟙 ⦋0⦌
  | 1 => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  | 2 => 𝟙 ⦋0⦌

/-- Identities are among the degenerate cells of the fold Segal space. -/
theorem flagDegeneracy_cornerDegeneracy : flagDegeneracy 2 cornerDegeneracy.op := by
  refine ⟨0, by decide, rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, hi => exact absurd hi (by decide)
  | 1, hi => exact absurd hi (by decide)
  | 2, _ => exact inferInstanceAs (IsIso (𝟙 (⦋0⦌ : SimplexCategory)))

/-- The shapes of corners, as shapes of algebras. -/
def cornerShape : (pointShape 1).obj ((lastShape 1).obj ⦋1⦌) ⟶ (initFunctor 2).obj cornerIndex :=
  fun i => match i with
  | 0 => 𝟙 ⦋0⦌
  | 1 => 𝟙 ⦋1⦌

/-- The shapes of objects, as shapes of algebras. -/
def vertexShape :
    (pointShape 1).obj ((lastShape 1).obj ⦋0⦌) ⟶ (initFunctor 2).obj fun _ => ⦋0⦌ :=
  fun i => match i with
  | 0 => 𝟙 ⦋0⦌
  | 1 => 𝟙 ⦋0⦌

/-- Identities as corners, on the shapes of algebras. -/
theorem cornerDegeneracy_cornerShape : ((initFunctor 2).map cornerDegeneracy).op ≫ cornerShape.op =
    vertexShape.op ≫ ((pointShape 1).map ((lastShape 1).map (SimplexCategory.σ 0))).op :=
  Quiver.Hom.unop_inj (funext fun _ =>
    Subsingleton.elim (α := (_ ⟶ (⦋0⦌ : SimplexCategory))) _ _)

/-- The corners of an arrow, on the shapes of algebras. -/
theorem cornerFace_cornerShape (v : Fin 2) {I : (Fin 2 → SimplexCategory)ᵒᵖ}
    (h : op ((initFunctor 2).obj ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌))) = I)
    (h' : I = op ((wideShape 1).obj ((lastShape 1).obj ⦋1⦌))) :
    ((initFunctor 2).map (cornerFace v)).op ≫ cornerShape.op =
      (eqToHom h ≫ eqToHom h') ≫ ((endShape 1 v).app ((lastShape 1).obj ⦋1⦌)).op := by
  rw [eqToHom_trans]
  refine Quiver.Hom.unop_inj (funext fun i => Eq.trans ?_
    (congrArg ((endShape 1 v).app ((lastShape 1).obj ⦋1⦌) i ≫ ·)
      (eqToHom_op_unop_apply (h.trans h') i)).symm)
  match i with
  | 0 => rfl
  | 1 => rfl

/-- Arrows of the fold Segal space of chains have corners that are equivalent to identities. -/
theorem exists_edge_corner {𝒜 : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {A : NUpleSimplicialSpace.{u} (2 + 1)} (hA : ∀ K, SSet.KanComplex (A.obj K))
    {c : A ≅ (familyChains 2).obj 𝒜} {θ : lastFamily A ≅ (lastShape 2).op ⋙ 𝒜}
    (hθ : θ = pointsOfChainsIso (cellsChainsIso c))
    (x : (((underlyingSegal (2 + 1)).obj A).obj
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌)
    (v : Fin 2) :
    ∃ (a : (𝒜.obj (op ((pointShape 1).obj ((lastShape 1).obj ⦋0⦌)))) _⦋0⦌)
      (e : SSet.Edge ((𝒜.map ((endShape 1 v).app ((lastShape 1).obj ⦋1⦌)).op).app (op ⦋0⦌)
        (((θ ≪≫ shapeIso lastShape_two 𝒜).hom.app (op ⦋1⦌)).app (op ⦋0⦌)
          ((((underlyingSegalCounit (2 + 1)).app A).app
            (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x)))
        ((𝒜.map ((pointShape 1).map ((lastShape 1).map (SimplexCategory.σ 0))).op).app _ a)),
      IsInvertibleEdge e := by
  obtain ⟨y, e, he⟩ := exists_edge_degenerate c hA (cornerFace v) cornerDegeneracy
    flagDegeneracy_cornerDegeneracy rfl rfl x
  let N : lastFamily A _⦋1⦌ _⦋0⦌ := (((underlyingSegalCounit (2 + 1)).app A).app
    (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x
  have h₁ : (θ.hom.app (op ⦋1⦌)).app (op ⦋0⦌) N = _ :=
    (congrArg (fun θ => (θ.hom.app (op ⦋1⦌)).app (op ⦋0⦌) N) hθ).trans
      (pointsOfChainsIso_cellsChainsIso_app c N)
  have h₂ : ((θ ≪≫ shapeIso lastShape_two 𝒜).hom.app (op ⦋1⦌)).app (op ⦋0⦌) N = _ :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) ((θ.hom.app (op ⦋1⦌)).app _ N))
      (shapeIso_hom_app lastShape_two 𝒜 (op ⦋1⦌))).trans
        ((congrArg ((𝒜.map _).app (op ⦋0⦌)) h₁).trans (map_map_apply_eq _ _ _))
  have h₃ : (𝒜.map cornerShape.op).app _ ((𝒜.map ((initFunctor 2).map (cornerFace v)).op).app _
      ((cellStart c _).app _ N)) = (𝒜.map ((endShape 1 v).app ((lastShape 1).obj ⦋1⦌)).op).app _
        (((θ ≪≫ shapeIso lastShape_two 𝒜).hom.app (op ⦋1⦌)).app (op ⦋0⦌) N) := by
    rw [h₂, map_map_apply_eq, map_map_apply_eq, cornerFace_cornerShape]
  have h₄ : (𝒜.map cornerShape.op).app _ ((𝒜.map ((initFunctor 2).map cornerDegeneracy).op).app _
      y) = (𝒜.map ((pointShape 1).map ((lastShape 1).map (SimplexCategory.σ 0))).op).app _
        ((𝒜.map vertexShape.op).app _ y) := by
    rw [map_map_apply_eq, map_map_apply_eq, cornerDegeneracy_cornerShape]
  exact ⟨(𝒜.map vertexShape.op).app _ y, SSet.Edge.mk (e.map (𝒜.map cornerShape.op)).edge
    ((e.map (𝒜.map cornerShape.op)).src_eq.trans h₃)
    ((e.map (𝒜.map cornerShape.op)).tgt_eq.trans h₄),
    isInvertibleEdge_of_edge_eq (f := e.map (𝒜.map cornerShape.op)) rfl (he.map _)⟩

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 2} (hP : PredStable p (DeltaAlg.IsComposite p))

/-- The two ends of the interval are parts of the shapes. -/
theorem mono_endShape (v : Fin 2) (J : Fin 1 → SimplexCategory) (i : Fin 2) :
    Mono ((endShape 1 v).app J i) :=
  match i with
  | 0 => SimplexCategory.mono_iff_injective.2 fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  | 1 => inferInstanceAs (Mono (𝟙 (J 0)))

/-- **An algebra whose ends are equivalent to identities** is equivalent to one whose ends are
identities. -/
theorem exists_edge_strict (hp : SSet.InnerFibration p) (N : (wideFamily hP _⦋1⦌) _⦋0⦌)
    (hN : ∀ v : Fin 2, ∃ (a : (endFamily hP _⦋0⦌) _⦋0⦌)
      (e : SSet.Edge (((restrictToEnd hP v).app (op ⦋1⦌)).app (op ⦋0⦌) N)
      (((endFamily hP).σ 0).app _ a)),
        IsInvertibleEdge e) :
    ∃ (N' : (wideFamily hP _⦋1⦌) _⦋0⦌) (e : SSet.Edge N N'), IsInvertibleEdge e ∧
      ∀ v : Fin 2, ∃ a : (endFamily hP _⦋0⦌) _⦋0⦌,
        ((restrictToEnd hP v).app (op ⦋1⦌)).app (op ⦋0⦌) N' = ((endFamily hP).σ 0).app _ a := by
  choose a e he using hN
  obtain ⟨-, hD, -, hi⟩ := isIsofibration_lift_restrAlg hP
    (fun _ _ hM => (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ _
      hM.areNaturallyEquivalent).1) (mono_endShape 0 ((lastShape 1).obj ⦋1⦌))
    (mono_endShape 1 ((lastShape 1).obj ⦋1⦌)) (i := 0)
    (fun _ _ h => absurd (show (0 : Fin 2) = 1 from h) (by decide))
  obtain ⟨N', ε, ⟨I⟩, hε⟩ := hi N _ _ (@IsInvertibleEdge.nonempty_invStruct _ hD _ _ _
    (isInvertibleEdge_tensor (he 0) (he 1)))
  have h₀ : ((restrictToEnd hP 0).app (op ⦋1⦌)).app (op ⦋1⦌) ε.edge = (e 0).edge := congrArg
    Prod.fst hε
  have h₁ : ((restrictToEnd hP 1).app (op ⦋1⦌)).app (op ⦋1⦌) ε.edge = (e 1).edge := congrArg
    Prod.snd hε
  exact ⟨N', ε, ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩, Fin.forall_fin_two.2
    ⟨⟨a 0, (ε.map ((restrictToEnd hP 0).app (op ⦋1⦌))).tgt_eq.symm.trans
      ((congrArg ((endFamily hP _⦋1⦌).δ 0) h₀).trans (e 0).tgt_eq)⟩,
    ⟨a 1, (ε.map ((restrictToEnd hP 1).app (op ⦋1⦌))).tgt_eq.symm.trans
      ((congrArg ((endFamily hP _⦋1⦌).δ 0) h₁).trans (e 1).tgt_eq)⟩⟩⟩

/-- **The arrows of the fold Segal space of algebras** are equivalent to algebras whose ends are
identities. -/
theorem exists_edge_strict_of_fold (hp : SSet.InnerFibration p)
    {A : NUpleSimplicialSpace.{u} (2 + 1)}
    (hA : ∀ K, SSet.KanComplex (A.obj K)) {c : A ≅ (familyChains 2).obj (restrAlgFunctor hP)}
    {θ : lastFamily A ≅ (lastShape 2).op ⋙ restrAlgFunctor hP}
    (hθ : θ = pointsOfChainsIso (cellsChainsIso c))
    (x : (((underlyingSegal (2 + 1)).obj A).obj
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌)
    {θ' : lastFamily A ≅ wideFamily hP} (hθ' : θ' = θ ≪≫ shapeIso lastShape_two _) :
    ∃ (N : (wideFamily hP _⦋1⦌) _⦋0⦌) (e : SSet.Edge ((θ'.hom.app (op ⦋1⦌)).app (op ⦋0⦌)
      ((((underlyingSegalCounit (2 + 1)).app A).app
        (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x)) N),
      IsInvertibleEdge e ∧ ∀ v : Fin 2, ∃ a : (endFamily hP _⦋0⦌) _⦋0⦌,
        ((restrictToEnd hP v).app (op ⦋1⦌)).app (op ⦋0⦌) N = ((endFamily hP).σ 0).app _ a := by
  subst hθ'
  exact exists_edge_strict hP hp _ fun v => exists_edge_corner hA hθ x v

end Corners

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointedMorita q w 2)
  (h : IsPointing q w) (hn : 1 ≤ 2)

/-- The comparison with algebras comes from one of uple simplicial spaces. -/
theorem exists_familyIso_eq : ∃ b : P.plain.obj (1 : ℕ) ≅
    (h.isMonoidalFibration.algebras hn).obj (1 : ℕ),
      P.familyIso h hn = pointsOfChainsIso (cellsChainsIso (b ≪≫ predUpleIso _)) :=
  (P.exists_family_iso_diagrams h hn).choose_spec.choose_spec.2.2.2

/-- The comparison with algebras comes from one with spaces of chains. -/
theorem exists_familyIso_eq_chains : ∃ c : P.plain.obj (1 : ℕ) ≅ (familyChains 2).obj
    (restrAlgFunctor ((exists_predStable_deltaPower h.isSymmetricMonoidal hn
      h.hasGoodRelativeTensorProducts).1 (1 : ℕ))),
      P.familyIso h hn = pointsOfChainsIso (cellsChainsIso c) :=
  (P.exists_familyIso_eq h hn).elim fun b hb => ⟨b ≪≫ predUpleIso _, hb⟩

include h hn in
/-- The spaces of algebras are Kan complexes. -/
theorem kanComplex_plain (K : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((P.plain.obj (1 : ℕ)).obj K) :=
  (P.exists_familyIso_eq h hn).elim fun b _ =>
    have := h.isMonoidalFibration.kanComplex_algebras hn (1 : ℕ) K
    ComplementaryLemmas.InftyCat.kanComplex_of_retract (b.app K).retract this

/-- **The arrows of the fold Segal space** of a Morita category are equivalent to algebras whose
ends are identities. -/
theorem exists_edge_strict (x : (((underlyingSegal (2 + 1)).obj (P.plain.obj (1 : ℕ))).obj
    (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌) :
    ∃ (N : (wideFamily ((exists_predStable_deltaPower h.isSymmetricMonoidal hn
        h.hasGoodRelativeTensorProducts).1 (1 : ℕ)) _⦋1⦌) _⦋0⦌)
      (e : SSet.Edge (((P.wideIso h hn).hom.app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((underlyingSegalCounit (2 + 1)).app (P.plain.obj (1 : ℕ))).app
          (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x)) N),
      IsInvertibleEdge e ∧ ∀ v : Fin 2, ∃ a : (endFamily _ _⦋0⦌) _⦋0⦌,
        ((restrictToEnd _ v).app (op ⦋1⦌)).app (op ⦋0⦌) N = ((endFamily _).σ 0).app _ a := by
  have hp := innerFibration_deltaPower_proj (n := 2) h.isSymmetricMonoidal (1 : ℕ)
  exact (P.exists_familyIso_eq_chains h hn).elim fun c hc =>
    exists_edge_strict_of_fold _ hp (P.kanComplex_plain h hn) hc x rfl

end PointedMorita

end Supplements

end
