import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SectionClasses
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves

/-!
# Values of edges of sections over a tuple

The sheaves on correspondences over the identity of a tuple are in part sections over the tuple and
their edges.  At a test point of a position the value of such an edge is the one of the family of
sections, which is also that of the edge of the sheaf at the position.

## Main results

* `SatakeTheory.arrowValue_toFamily`: the value of the arrow of an edge of sections.
* `SatakeTheory.valueEdgeAt_positionSheaf`: the value of the edge of the sheaf at a position.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair DerivedGeometry DerivedGeometry.Koszul LanglandsSpectral
  LanglandsTheory
open LanglandsTheory.Sections (positionPoints toParts toParts_bijective)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a))

/-- The modules of the sheaf at a position are those of the section. -/
theorem positionSheaf_family {σ₀ : ComposableArrows O 0} (r : Fin (π.obj (σ₀.obj 0)).card) :
    toPositionPrestack hW r ▷ _ ≫ _ ◁ positionSheaf hW σ₀ r ≫ Prestack.qcohFamily _ =
      toParts _ σ₀ r ▷ _ ≫ vertexFamily (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀ := by
  have h := positionSections_family (σ₀ := σ₀) (r := r) (moduleFamilyProj k)
    (toPositionPrestack hW r) (toPositionPrestack_base hW r)
  rw [← valueAt_family, ← positionSheaf_ofPositionSheaf hW, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← whisker_exchange_assoc]
  exact congrArg (_ ≫ ·) h.symm

variable {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π}
  {V : SSet.{u + 1}} {ν : V ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ V}
  (hG : G ≫ ν = smallNerveMap (Comma.snd _ _))
  {R : O} {b : Fin (π.obj R).card} {z : T} (g : o.obj z ⟶ operationAt (𝟙 R) b)

/-- The test point of a position of a tuple. -/
@[reducible] def tupleTest : PartTest o (ComposableArrows.mk₀ R) :=
  ⟨z, levelPart (ComposableArrows.mk₀ R) 0 b, g⟩

/-- A map between equal test points over the identity is the identity. -/
theorem mk₁_partTest_eq {σ : ComposableArrows O 0} {c d : PartTest o σ} (f : c ⟶ d) (h : d = c)
    (hf : f.left ≍ 𝟙 c.left) : ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 c) := by
  subst h
  exact congrArg _ (CommaMorphism.ext (eq_of_heq hf)
    (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))

/-- The points over a tuple under a map to a smaller part at one test point. -/
theorem collapse_testPath {c c' : PartTest o (constantChain (ComposableArrows.mk₀ R) 1)}
    {f : c ⟶ c'} {d : PartTest o (ComposableArrows.mk₀ R)}
    (hc : (PartTest.restrict o _ (OrderHom.const (Fin 2) (0 : Fin 1))).obj c = d)
    (hc' : (PartTest.restrict o _ (OrderHom.const (Fin 2) (0 : Fin 1))).obj c' = d)
    (hf : f.left ≍ 𝟙 c.left) :
    (collapse ν (ComposableArrows.mk₀ R) 1).app _ (testPath hG f).edge =
      (partPoints ν (ComposableArrows.mk₀ R)).σ 0 (testPart hG d).point := by
  subst hc
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (testPoints_restrict hG
    (ComposableArrows.mk₀ R) (OrderHom.const (Fin 2) (0 : Fin 1))) (op ⦋1⦌)) _).trans ?_
  refine Eq.trans ?_ (SSet.σ_naturality_apply (testPoints hG _) 0 (nerveEquiv.symm _))
  refine congrArg ((testPoints hG (ComposableArrows.mk₀ R)).app _)
    (Eq.trans ?_ (nerve.σ₀_mk₀_eq _).symm)
  refine Eq.trans ?_ (mk₁_partTest_eq ((PartTest.restrict o (ComposableArrows.mk₀ R)
    (OrderHom.const (Fin 2) (0 : Fin 1))).map f) hc' hf)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The point at a position of a test point. -/
theorem exists_positionPoint : ∃ P : (positionPoints ν (ComposableArrows.mk₀ R) b) _⦋0⦌,
    (toParts ν (ComposableArrows.mk₀ R) b).app _ P = (testPart hG (tupleTest g)).point := by
  obtain ⟨⟨⟨r⟩, P⟩, hP⟩ := (toParts_bijective ν (ComposableArrows.mk₀ R) (op ⦋0⦌)).2
    (testPart hG (tupleTest g)).point
  replace hP : (toParts ν (ComposableArrows.mk₀ R) r).app _ P = _ := hP
  have h₁ := congrArg ((pullback.fst (nerveMap (SubOperation.toOperation _)) ν).app (op ⦋0⦌)) hP
  have h₂ : toParts ν (ComposableArrows.mk₀ R) r ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  have h₃ := (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) P).symm.trans
    (h₁.trans (testPart hG (tupleTest g)).fst_point)
  obtain rfl : r = b := eq_of_heq (congr_arg_heq
    (fun c : ComposableArrows (SubOperation π (ComposableArrows.mk₀ R)) 0 => (c.obj 0).root) h₃)
  exact ⟨P, hP⟩

/-- The operation of the identity of a tuple at a test point. -/
@[reducible] def identityTest : PartTest o (constantChain (ComposableArrows.mk₀ R) 1) :=
  ⟨z, intervalPart (constantChain (ComposableArrows.mk₀ R) 1) (Fin.zero_le 1) b, g⟩

/-- The map to a level of the identity of a tuple. -/
def toLevelTest (i : Fin 2) : identityTest g ⟶
    ⟨z, levelPart (constantChain (ComposableArrows.mk₀ R) 1) i b, g⟩ where
  left := 𝟙 z
  right := ⟨Fin.zero_le _, Fin.zero_le _, Fin.le_last _, congrFun (positionMap_id π R) b⟩
  w := (o.map_id_comp g).trans (Category.comp_id g).symm

section Edges

variable {B E : SSet.{u + 1}} {β : V ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}}
  {v v' : (vertexSections ν β p (ComposableArrows.mk₀ R)) _⦋0⦌} (γ : SSet.Edge v v')

/-- The section over an edge of sections over a tuple. -/
@[reducible] def edgeSection : partPoints ν (constantChain (ComposableArrows.mk₀ R) 1) ⟶ E :=
  toLevel ν (ComposableArrows.mk₀ R) 1 ≫ _ ◁ SSet.yonedaEquiv.symm γ.edge ≫ vertexFamily ν β p _

/-- The value of an edge of sections at a test point. -/
theorem edgeSection_toLevelTest_one :
    (edgeSection γ).app _ (testPath hG (toLevelTest g 1)).edge =
      (vertexFamily ν β p (ComposableArrows.mk₀ R)).app _ ((partPoints ν
        (ComposableArrows.mk₀ R)).σ 0 (testPart hG (tupleTest g)).point, γ.edge) := by
  refine congrArg ((vertexFamily ν β p (ComposableArrows.mk₀ R)).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact collapse_testPath hG rfl rfl HEq.rfl
  · refine Eq.trans (congrArg ((SSet.yonedaEquiv.symm γ.edge).app (op ⦋1⦌)) ?_)
      (SSet.yonedaEquiv.apply_symm_apply γ.edge)
    refine (congrArg ((SubOperation.levelMap _).app (op ⦋1⦌)) (fst_testPath hG _)).trans ?_
    exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl

/-- An edge of sections is constant on the first level. -/
theorem edgeSection_toLevelTest_zero :
    (edgeSection γ).app _ (testPath hG (toLevelTest g 0)).edge =
      E.σ 0 ((vertexFamily ν β p (ComposableArrows.mk₀ R)).app _
        ((testPart hG (tupleTest g)).point, v)) := by
  refine Eq.trans ?_ (SSet.σ_naturality_apply (vertexFamily ν β p (ComposableArrows.mk₀ R)) 0
    (_, v))
  refine congrArg ((vertexFamily ν β p (ComposableArrows.mk₀ R)).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact collapse_testPath hG rfl rfl HEq.rfl
  · refine (congrArg ((SSet.yonedaEquiv.symm γ.edge).app (op ⦋1⦌)) ((congrArg
      ((SubOperation.levelMap _).app (op ⦋1⦌)) (fst_testPath hG _)).trans
        (c := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0 ≫ SimplexCategory.δ 1) :
          (Δ[1] : SSet.{u + 1}) _⦋1⦌)) ?_)).trans ?_
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    · refine (Functor.map_comp_apply (vertexSections ν β p (ComposableArrows.mk₀ R))
        (SimplexCategory.δ 1).op (SimplexCategory.σ 0).op γ.edge).trans ?_
      exact congrArg _ γ.src_eq

end Edges

section Values

variable {β : V ⟶ DGAlgebra k}
  {v v' : (vertexSections ν β (moduleFamilyProj k) (ComposableArrows.mk₀ R)) _⦋0⦌}
  (γ : SSet.Edge v v') {A A' : (moduleFamily k) _⦋0⦌} (e : SSet.Edge A A')
  (he : e.edge = (vertexFamily ν β (moduleFamilyProj k) (ComposableArrows.mk₀ R)).app _
    ((partPoints ν (ComposableArrows.mk₀ R)).σ 0 (testPart hG (tupleTest g)).point, γ.edge))
  {ξ η : ClassTuple k}

omit [CharZero k] in
include he in
/-- **The value of an edge of sections over a tuple** on classes at a test point. -/
theorem isValue_edgeSection (h : Takes e ξ η) :
    IsValue hG (edgeSection γ) (i := 0) (j := 1) (Fin.zero_le 1) b g (fun _ => ξ) η := by
  have hid (f : operationAt (𝟙 R) b ⟶ operationAt (𝟙 R) b) (h : f.pre = 𝟙 R) (h' : f.post = 𝟙 R) :
      g ≫ f = g :=
    (congrArg (g ≫ ·) (Operation.Hom.ext h h' : f = 𝟙 _)).trans (Category.comp_id g)
  refine ⟨ξ, fun a ha => ?_, ?_⟩
  · obtain rfl : a = b := Option.some_injective _
      ((congrFun (positionMap_id π R) a).symm.trans ha)
    refine (takes_shrink_congr hG (h' := (toLevelTest g 0).right) rfl (hid _ rfl rfl)).2 ?_
    refine (takes_congr (f := testEdge hG (edgeSection γ) (toLevelTest g 0)) (f' := SSet.Edge.id _)
      (edgeSection_toLevelTest_zero hG g γ)).2 (takes_id (h.source.trans ?_))
    refine e.src_eq.symm.trans ((congrArg _ he).trans
      ((SSet.δ_naturality_apply _ 1 _).symm.trans ?_))
    exact congrArg ((vertexFamily ν β (moduleFamilyProj k) (ComposableArrows.mk₀ R)).app _)
      (Prod.ext (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _) γ.src_eq)
  · refine (takes_shrink_congr hG (h' := (toLevelTest g 1).right) rfl (hid _ rfl rfl)).2 ?_
    exact (takes_congr (f := testEdge hG (edgeSection γ) (toLevelTest g 1)) (f' := e)
      ((edgeSection_toLevelTest_one hG g γ).trans he.symm)).2 h

omit [CharZero k] in
include he in
/-- **The value of the arrow of an edge of sections over a tuple.** -/
theorem arrowValue_toFamily {C C' : SheafHo ν β} {φ : C ⟶ C'}
    (hφ : IsRepresentedBy φ
      ((toFamily ν β (moduleFamilyProj k) (ComposableArrows.mk₀ R)).app _ γ.edge))
    (h : Takes e ξ η) : ArrowValue hG (𝟙 R) φ b g (fun _ => ξ) η := by
  obtain ⟨⟨σ, s, hs⟩, hs'⟩ : ∃ τ, τ = (toFamily ν β (moduleFamilyProj k)
    (ComposableArrows.mk₀ R)).app _ γ.edge := ⟨_, rfl⟩
  obtain rfl : σ = ComposableArrows.mk₁ (𝟙 R) := (congrArg Sigma.fst hs').trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.id_comp _)).symm)
  exact ⟨s, hs, hs' ▸ hφ, (isValue_congr hG hs' HEq.rfl HEq.rfl HEq.rfl).2
    (isValue_edgeSection hG g γ e he h)⟩

end Values

/-- Two families of values that agree on maps of spaces agree at the edges over a point. -/
theorem app_edge_eq {K K' L M N Y : SSet.{u}} {f : K ⟶ L} {h : M ⟶ N} {F : L ⊗ N ⟶ Y} {f' : K ⟶ K'}
    {F' : K' ⊗ M ⟶ Y} (e : f ▷ M ≫ L ◁ h ≫ F = f' ▷ M ≫ F') (x : K _⦋0⦌) (m : M _⦋1⦌) :
    F.app _ (L.σ 0 (f.app _ x), h.app _ m) = F'.app _ (K'.σ 0 (f'.app _ x), m) := by
  rw [← SSet.σ_naturality_apply, ← SSet.σ_naturality_apply]
  let z : (K ⊗ M) _⦋1⦌ := (K.σ 0 x, m)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌)) z

section Functor

variable {v v' : (sheavesOver ω a (ComposableArrows.mk₀ R)) _⦋0⦌} (γ : SSet.Edge v v')

/-- The value of the sheaf at a position is that of the section. -/
theorem valueEdgeAt_positionSheaf
    {P : (positionPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ R) b) _⦋0⦌}
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hB : (Prestack.dgPoints.algebra _).app _ ((toPositionPrestack (σ₀ := ComposableArrows.mk₀ R)
      hW b).app _ P) = algebraVertex B) :
    (valueEdgeAt hB (γ.map (positionSheaf hW (ComposableArrows.mk₀ R) b))).edge =
      (vertexFamily _ _ (moduleFamilyProj k) (ComposableArrows.mk₀ R)).app _
        ((partPoints _ (ComposableArrows.mk₀ R)).σ 0
          ((toParts _ (ComposableArrows.mk₀ R) b).app _ P), γ.edge) :=
  (valueEdgeAt_edge hB _).trans (app_edge_eq (positionSheaf_family hW
    (σ₀ := ComposableArrows.mk₀ R) b) P γ.edge)

end Functor

end SatakeTheory
