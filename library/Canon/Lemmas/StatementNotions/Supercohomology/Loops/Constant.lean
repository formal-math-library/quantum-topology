import Canon.Lemmas.ComplementaryLemmas.StableLifts.NerveFamilies
import Canon.Lemmas.HigherCat.LoopClasses
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.StatementNotions.Supercohomology.ReducedPairs
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Loops in the classifying space of a group

Let `A` be a group, and let `Bℤ/2` act trivially on the classifying space `K(A, 1)`.  The loops at
the trivial map from a superspace `X` to `K(A, 1)` are the functions from the components of `X` to
`A`.

## Main definitions

* `StatementNotions.groupSpace A`: the superspace `K(A, 1)`.
* `StatementNotions.groupPoint A`: its point, fixed by `Bℤ/2`.
* `StatementNotions.loopHom X`: the loop of a function.

## Main results

* `StatementNotions.bijective_loopHom`: every loop is the loop of one function.
* `StatementNotions.mapAut_loopHom`: the loop of a function is natural in `X`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace StatementNotions

variable (A : Type u) [Group A]

/-- The classifying space `K(A, 1)` of a group `A`, with the trivial action of `Bℤ/2`. -/
noncomputable abbrev groupSpace : Superspace.{u} := Mod.trivialAction BZTwo (nerve (SingleObj A))

instance : SSet.KanComplex (groupSpace A).X := kanComplex_nerve_of_groupoid (SingleObj A)

variable {A}

/-- Strings of elements of a group with the same products are equal. -/
theorem singleObj_ext {n : ℕ} {F G : ComposableArrows (SingleObj A) n}
    (h : ∀ {i j} (f : i ⟶ j), (F.map f : A) = G.map f) : F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (h f).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Components of simplices -/

/-- The component of a simplex. -/
def simplexComponent {K : SSet.{u}} {c : SimplexCategoryᵒᵖ} (p : K.obj c) : SSet.π₀ K :=
  SSet.π₀.mk (vertex (n := c.unop) p 0)

theorem simplexComponent_map {K : SSet.{u}} {c d : SimplexCategoryᵒᵖ} (φ : c ⟶ d) (p : K.obj c) :
    simplexComponent (K.map φ p) = simplexComponent p :=
  (congrArg SSet.π₀.mk (vertex_map (n := c.unop) φ.unop p 0)).trans (π₀_mk_vertex_eq _ _ _)

theorem simplexComponent_vertex {K : SSet.{u}} (x : K _⦋0⦌) :
    simplexComponent x = SSet.π₀.mk x :=
  congrArg SSet.π₀.mk ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => K.map θ.op x)
    (SimplexCategory.Hom.ext_zero_left (⦋0⦌.const ⦋0⦌ 0) (𝟙 _) rfl)).trans
      (Functor.map_id_apply K _ x))

variable {X : Superspace.{u}}

theorem simplexComponent_smul {c : SimplexCategoryᵒᵖ} (z : BZTwo.X.obj c) (p : X.X.obj c) :
    simplexComponent (smulApp BZTwo.X X.X z p) = simplexComponent p := by
  refine congrArg SSet.π₀.mk ((map_smulApp _ _ _ z p).trans ?_)
  refine (congrArg (smulApp BZTwo.X X.X · _) ?_).trans (oneApp_smulApp BZTwo.X X.X _)
  exact ComposableArrows.ext₀ rfl

/-! ### Functions as loops -/

/-- The functions from the components of `X` to `A` give loops in the space of maps to `K(A, 1)`. -/
noncomputable def functionLoops (X : Superspace.{u}) :
    nerve (SingleObj (SSet.π₀ X.X → A)) ⟶ Superspace.mapSpace X (groupSpace A) where
  app n := ↾fun s => ⟨
    { app := fun c b => ↾fun p => (nerve (SingleObj (SSet.π₀ X.X → A))).map b s ⋙
        SingleObj.mapHom _ _ (Pi.evalMonoidHom (fun _ => A) (simplexComponent p.2))
      naturality := fun {c d} φ b => by
        ext p
        exact singleObj_ext fun f => congrArg (@id (SSet.π₀ X.X → A)
          (((nerve (SingleObj (SSet.π₀ X.X → A))).map (b ≫ φ) s).map f))
            (simplexComponent_map φ p.2) },
    fun c b z p => singleObj_ext fun f => congrArg (@id (SSet.π₀ X.X → A)
      (((nerve (SingleObj (SSet.π₀ X.X → A))).map b s).map f)) (simplexComponent_smul z p.2)⟩

/-- The constant map. -/
noncomputable abbrev constantVertex (X : Superspace.{u}) :
    (Superspace.mapSpace X (groupSpace A)) _⦋0⦌ :=
  (functionLoops X).app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star _))

/-- The edge of a function. -/
noncomputable abbrev functionEdge (f : SSet.π₀ X.X → A) :
    SSet.Edge (constantVertex (A := A) X) (constantVertex X) :=
  (nerve.edgeMk (C := SingleObj (SSet.π₀ X.X → A)) (x := SingleObj.star _)
    (y := SingleObj.star _) f).map (functionLoops X)

/-- The product of `X` with the universal space: maps of superspaces from `X` are equivariant maps
from this product. -/
noncomputable abbrev freeProduct (X : Superspace.{u}) : SSet.{u} :=
  homotopyFixedPoints.universalSpace BZTwo.X ⊗ X.X

/-- The value of a homotopy of maps to `K(A, 1)` on an edge of the cylinder. -/
def edgeValue (a : (Superspace.mapSpace X (groupSpace A)) _⦋1⦌) (b : ⦋1⦌ ⟶ ⦋1⦌)
    (q : (freeProduct X) _⦋1⦌) : A :=
  (a.1.app (op ⦋1⦌) b.op q : ComposableArrows (SingleObj A) 1).map (homOfLE (Fin.zero_le 1))

/-- A homotopy of maps to `K(A, 1)` is determined by its values on edges. -/
theorem eq_of_edgeValue {a a' : (Superspace.mapSpace X (groupSpace A)) _⦋1⦌}
    (h : ∀ b q, edgeValue a b q = edgeValue a' b q) : a = a' := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  refine singleObj_ext (n := c.unop.len) fun {i j} f => ?_
  let θ : ⦋1⦌ ⟶ c.unop := SimplexCategory.mkOfLe i j (leOfHom f)
  have key (a : (Superspace.mapSpace X (groupSpace A)) _⦋1⦌) :
      (a.1.app c b p : ComposableArrows (SingleObj A) c.unop.len).map f =
        edgeValue a (θ ≫ b.unop) ((freeProduct X).map θ.op p) :=
    show ((nerve (SingleObj A)).map θ.op (a.1.app c b p) : ComposableArrows (SingleObj A) 1).map
      (homOfLE (Fin.zero_le 1)) = _ from
      congrArg (fun s : ComposableArrows (SingleObj A) 1 => s.map (homOfLE (Fin.zero_le 1)))
        (ihom_app_map a.1 b θ.op p).symm
  exact (key a).trans ((h _ _).trans (key a').symm)

/-- The values on the sides of a triangle. -/
theorem edgeValue_comp (a : (Superspace.mapSpace X (groupSpace A)) _⦋1⦌) (b : ⦋2⦌ ⟶ ⦋1⦌)
    (r : (freeProduct X) _⦋2⦌) :
    edgeValue a (SimplexCategory.δ 1 ≫ b) ((freeProduct X).δ 1 r) =
      edgeValue a (SimplexCategory.δ 0 ≫ b) ((freeProduct X).δ 0 r) *
        edgeValue a (SimplexCategory.δ 2 ≫ b) ((freeProduct X).δ 2 r) := by
  let s : ComposableArrows (SingleObj A) 2 := a.1.app (op ⦋2⦌) b.op r
  have key (i : Fin 3) : edgeValue a (SimplexCategory.δ i ≫ b) ((freeProduct X).δ i r) =
      ((nerve (SingleObj A)).map (SimplexCategory.δ i).op s : ComposableArrows (SingleObj A) 1).map
        (homOfLE (Fin.zero_le 1)) :=
    congrArg (fun s : ComposableArrows (SingleObj A) 1 => s.map (homOfLE (Fin.zero_le 1)))
      (ihom_app_map a.1 b.op (SimplexCategory.δ i).op r)
  rw [key, key, key]
  exact s.map_comp (X := 0) (Y := 1) (Z := 2) (homOfLE (by decide)) (homOfLE (by decide))

/-- At the ends of a loop the values are trivial. -/
theorem edgeValue_end {a : (Superspace.mapSpace X (groupSpace A)) _⦋1⦌} {j : Fin 2}
    (h : (Superspace.mapSpace X (groupSpace A)).δ j a = constantVertex X) (q) :
    edgeValue a (SimplexCategory.σ 0 ≫ SimplexCategory.δ j) q = 1 :=
  congrArg (fun o : (Superspace.mapSpace X (groupSpace A)) _⦋0⦌ =>
    ((o.1.app (op ⦋1⦌) (SimplexCategory.σ 0).op q : ComposableArrows (SingleObj A) 1).map
      (homOfLE (Fin.zero_le 1)) : A)) h

/-- The degenerate edge at a vertex. -/
noncomputable def degenerateAt (x : X.X _⦋0⦌) : (freeProduct X) _⦋1⦌ :=
  (freeProduct X).σ 0 (fun _ => oneApp BZTwo.X _, x)

theorem σ_eq_degenerateAt (p : (freeProduct X) _⦋0⦌) : (freeProduct X).σ 0 p = degenerateAt p.2 :=
  congrArg _ (Prod.ext (funext fun _ => ComposableArrows.ext₀ rfl) rfl)

/-- The value of a loop on an edge is that at its start. -/
theorem edgeValue_eq_start {a : (Superspace.mapSpace X (groupSpace A)) _⦋1⦌}
    (h : (Superspace.mapSpace X (groupSpace A)).δ 0 a = constantVertex X) (q) :
    edgeValue a (𝟙 _) q = edgeValue a (𝟙 _) (degenerateAt (X.X.δ 1 q.2)) := by
  have h1 := edgeValue_comp a (SimplexCategory.σ 1) ((freeProduct X).σ 0 q)
  have e0 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
    SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by ext i; fin_cases i <;> rfl
  have e1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have e2 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  rw [e0, e1, e2, edgeValue_end h, one_mul] at h1
  refine Eq.trans (congrArg _ ?_) (h1.trans (congrArg _ ?_))
  · exact (SSet.δ_comp_σ_succ_apply (0 : Fin 2) q).symm
  · exact (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) q).trans
      (σ_eq_degenerateAt _)

/-- The value of a loop on an edge is that at its end. -/
theorem edgeValue_eq_end {a : (Superspace.mapSpace X (groupSpace A)) _⦋1⦌}
    (h : (Superspace.mapSpace X (groupSpace A)).δ 1 a = constantVertex X) (q) :
    edgeValue a (𝟙 _) q = edgeValue a (𝟙 _) (degenerateAt (X.X.δ 0 q.2)) := by
  have h1 := edgeValue_comp a (SimplexCategory.σ 0) ((freeProduct X).σ 1 q)
  have e0 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have e1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by
    ext i; fin_cases i <;> rfl
  have e2 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
    SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 := by ext i; fin_cases i <;> rfl
  rw [e0, e1, e2, edgeValue_end h, mul_one] at h1
  refine Eq.trans (congrArg _ ?_) (h1.trans (congrArg _ ?_))
  · exact (SSet.δ_comp_σ_self_apply (1 : Fin 2) q).symm
  · exact (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide) q).trans
      (σ_eq_degenerateAt _)

/-- A map of the interval to itself is the identity or constant. -/
theorem eq_id_or_eq_const (b : ⦋1⦌ ⟶ ⦋1⦌) :
    b = 𝟙 _ ∨ ∃ j : Fin 2, b = SimplexCategory.σ 0 ≫ SimplexCategory.δ j := by
  have key (b' : ⦋1⦌ ⟶ ⦋1⦌) (h0 : b.toOrderHom 0 = b'.toOrderHom 0)
      (h1 : b.toOrderHom 1 = b'.toOrderHom 1) : b = b' := by
    ext i : 3
    fin_cases i
    exacts [h0, h1]
  have h01 := b.toOrderHom.monotone (Fin.zero_le 1)
  obtain h0 | h0 := Fin.exists_fin_two.1 ⟨b.toOrderHom 0, rfl⟩ <;>
    obtain h1 | h1 := Fin.exists_fin_two.1 ⟨b.toOrderHom 1, rfl⟩
  · exact .inr ⟨1, key _ h0 h1⟩
  · exact .inl (key _ h0 h1)
  · rw [h0, h1] at h01
    exact absurd h01 (by decide)
  · exact .inr ⟨0, key _ h0 h1⟩

/-- Every loop at the constant map is the edge of a function. -/
theorem exists_functionEdge_eq (e : SSet.Edge (constantVertex (A := A) X) (constantVertex X)) :
    ∃ f : SSet.π₀ X.X → A, functionEdge f = e := by
  have he : ∀ e : SSet.Edge (constantVertex (A := A) X) (constantVertex X), ∀ j,
      (Superspace.mapSpace X (groupSpace A)).δ j e.edge = constantVertex X := fun e j => by
    fin_cases j
    exacts [e.tgt_eq, e.src_eq]
  let f : SSet.π₀ X.X → A := SSet.π₀.lift (fun x => edgeValue e.edge (𝟙 _) (degenerateAt x))
    fun x y d => by
      have h := (edgeValue_eq_start (he e 0) (fun _ => oneApp BZTwo.X _, d.edge)).symm.trans
        (edgeValue_eq_end (he e 1) (fun _ => oneApp BZTwo.X _, d.edge))
      rwa [d.src_eq, d.tgt_eq] at h
  refine ⟨f, SSet.Edge.ext (eq_of_edgeValue fun b q => ?_)⟩
  obtain rfl | ⟨j, rfl⟩ := eq_id_or_eq_const b
  · exact (congrArg f ((simplexComponent_map (SimplexCategory.δ 1).op q.2).symm.trans
      (simplexComponent_vertex _))).trans (edgeValue_eq_start (he e 0) q).symm
  · exact (edgeValue_end (he (functionEdge f) j) q).trans (edgeValue_end (he e j) q).symm

/-! ### The group of loops -/

open InfinityCat in
/-- The loops of functions form a homomorphism. -/
noncomputable def loopHom (X : Superspace.{u}) :
    (SSet.π₀ X.X → A) →* Aut (hoVertex (constantVertex (A := A) X)) :=
  ((nerveToHo ⋙ hoMap (functionLoops X)).mapAut (SingleObj.star _)).comp
    (toUnits.trans (Units.toAut (SSet.π₀ X.X → A))).toMonoidHom

open ComplementaryLemmas.StableLift in
/-- **The loops at the constant map to `K(A, 1)` are the functions from the components to `A`.** -/
theorem bijective_loopHom : Function.Bijective (loopHom (A := A) X) := by
  refine ⟨fun f g h => funext fun c => ?_, fun m => ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    let v : Superspace.mapSpace X (groupSpace A) ⟶ nerve (SingleObj A) :=
      Subfunctor.ι _ ≫ ihomEvalAt (freeProduct X) _ (fun _ => oneApp BZTwo.X _, x)
    have h1 := congrArg (fun m => (hoNerve (SingleObj A)).map ((hoMap v).map m))
      (congrArg Iso.hom h)
    have h2 := (hoNerve_map ((functionEdge f).map v)).symm.trans
      (h1.trans (hoNerve_map ((functionEdge g).map v)))
    have h3 := congrArg (fun s : ComposableArrows (SingleObj A) 1 =>
      (s.map (homOfLE (Fin.zero_le 1)) : A)) (congrArg SSet.Edge.edge (nerve.homEquiv.injective h2))
    rw [← simplexComponent_vertex, ← simplexComponent_map (⦋1⦌.const ⦋0⦌ 0).op x]
    exact h3
  · have := FurtherProofs.kanComplex_mapSpace X (Y := groupSpace A)
    obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq m.hom
    obtain ⟨f, rfl⟩ := exists_functionEdge_eq e
    exact ⟨f, Iso.ext he⟩

/-! ### The trivial map -/

/-- The point of `K(A, 1)`, fixed by `Bℤ/2`. -/
noncomputable def groupPoint (A : Type 1) [Group A] :
    Superspace.lift.obj (classifyingSuperspace .point) ⟶ groupSpace A where
  hom :=
    { app := fun n => ↾fun _ =>
        ((Functor.const _).obj (SingleObj.star A) : ComposableArrows (SingleObj A) n.unop.len)
      naturality := fun _ _ _ => rfl }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl

/-- The edge of a function is natural in the superspace. -/
theorem functionEdge_map_pre {X Y : Superspace.{u}} (g : X ⟶ Y) (f : SSet.π₀ Y.X → A) :
    (functionEdge f).map (Superspace.mapSpacePre g (groupSpace A)) =
      functionEdge (f ∘ SSet.mapπ₀ g.hom) := by
  refine SSet.Edge.ext (eq_of_edgeValue fun b q => ?_)
  obtain rfl | ⟨j, rfl⟩ := eq_id_or_eq_const b
  · exact congrArg (fun x => f (SSet.π₀.mk x)) (NatTrans.naturality_apply g.hom _ q.2).symm
  · fin_cases j <;> rfl

/-- The loop of a function is natural in the superspace. -/
theorem mapAut_loopHom {X Y : Superspace.{1}} {A : Type 1} [Group A] (g : X ⟶ Y)
    (f : SSet.π₀ Y.X → A) :
    (mapCatPre g (groupSpace A)).mapAut (constMap (groupPoint A) Y) (loopHom Y f) =
      loopHom X (f ∘ SSet.mapπ₀ g.hom) :=
  Iso.ext (congrArg edgeHom (functionEdge_map_pre g f))

end StatementNotions
