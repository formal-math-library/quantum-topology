/-
Vertices, edges and 2-simplices of the simplicial set of locally presentable linear
categories.
-/
import Canon.PrTensor.OperadCells
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.CoherentOver
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Cells of the ∞-operad of locally presentable linear categories: first properties

* The vertices of `PrTensor.PrOp k` are the finite families of categories, and its edges are the
  morphisms of families: `PrOp.vertex` and `PrOp.edge` are bijections, with inverses
  `PrOp.family` and `PrOp.hom`.
* The structure map `PrOp.proj k` sends a family with `n` members to `⟨n⟩` and the edge of a
  morphism to its index map.
* Two morphisms of families are homotopic edges of `PrOp k` if and only if they have the same
  index map and naturally isomorphic functors.
* `PrOp k` is a quasicategory and `PrOp.proj k` is an inner fibration.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp.Fam

/-! ### Morphisms of families and functors -/

/-- Two morphisms of families with the same index map and the same functor are equal. -/
theorem Hom.ext' {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (h₁ : Hom.index f = Hom.index g)
    (h₂ : Hom.functor f = Hom.functor g) : f = g := by
  refine Subtype.ext (Prod.ext (funext fun o => ?_) h₂)
  cases o with
  | none => exact f.2.1.trans g.2.1.symm
  | some i => exact congrFun h₁ i

/-- The index map of the identity of a family is the inclusion of the indices. -/
theorem Hom.index_id (X : PrOp.Fam.{w} k) (i : Fin X.1) : Hom.index (𝟙 X) i = some i :=
  rfl

/-- The functor of the identity of a family is the identity functor. -/
theorem Hom.functor_id (X : PrOp.Fam.{w} k) : Hom.functor (𝟙 X) = 𝟭 X.total :=
  rfl

/-- The functor of a composite of morphisms of families is the composite of the functors. -/
theorem Hom.functor_comp {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.functor (f ≫ g) = Hom.functor f ⋙ Hom.functor g :=
  rfl

/-- The index map of a composite of morphisms of families is the composite of the index maps,
as maps of pointed sets. -/
theorem Hom.index_comp {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.1) :
    Hom.index (f ≫ g) i = (Hom.index f i).bind (Hom.index g) :=
  congrFun ((indexFunctor k).map_comp f g) i

/-- The functor of several variables of the morphism defined by `G` is `G`. -/
theorem Hom.multi_ofMulti {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k} (G : X.total ⥤ D.carrier)
    (hG : IsCocontinuousMultilinear k G) : Hom.multi (Hom.ofMulti G hG) = G :=
  rfl

/-- The index map of the morphism defined by a functor of all the variables sends every index
to the index of the target. -/
theorem Hom.index_ofMulti {X : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k} (G : X.total ⥤ D.carrier)
    (hG : IsCocontinuousMultilinear k G) (i : Fin X.1) :
    Hom.index (Hom.ofMulti G hG) i = some 0 :=
  rfl

/-- The functor of several variables of a composite with a morphism to a one-member family. -/
theorem Hom.multi_comp {X Y : PrOp.Fam.{w} k} {D : Pr.{w, w, w+1} k} (f : X ⟶ Y)
    (g : Y ⟶ single D) : Hom.multi (f ≫ g) = Hom.functor f ⋙ Hom.multi g :=
  rfl

/-- The object of the morphism defined by an object `d` is `d`. -/
theorem Hom.toObj_ofObj {D : Pr.{w, w, w+1} k} (d : D.carrier) : Hom.toObj (Hom.ofObj d) = d :=
  rfl

/-- The functor of the morphism of one-member families defined by a functor `F` is `F`. -/
theorem Hom.toFunctor_ofFunctor {C D : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F) :
    Hom.toFunctor (Hom.ofFunctor F hF) = F :=
  rfl

/-- The morphism of one-member families defined by the identity functor is the identity. -/
theorem Hom.ofFunctor_id (C : Pr.{w, w, w+1} k) :
    Hom.ofFunctor (𝟭 C.carrier) ⟨inferInstance, inferInstance, inferInstance⟩ =
      𝟙 (single C) := by
  refine Hom.ext' (funext fun i => ?_) (Functor.pi_ext _ _ fun i => ?_)
  · exact congrArg some (Subsingleton.elim _ _)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- The morphism of one-member families defined by a composite of functors is the composite
of the morphisms that the functors define. -/
theorem Hom.ofFunctor_comp {C D E : Pr.{w, w, w+1} k} (F : C.carrier ⥤ D.carrier)
    (G : D.carrier ⥤ E.carrier)
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G)
    (hFG : (F ⋙ G).Additive ∧ (F ⋙ G).Linear k ∧ PreservesColimitsOfSize.{w, w} (F ⋙ G)) :
    Hom.ofFunctor F hF ≫ Hom.ofFunctor G hG = Hom.ofFunctor (F ⋙ G) hFG :=
  Hom.ext' rfl rfl

/-- The functor of two variables of the morphism defined by a functor of two variables `T` is
isomorphic to `T`, with identities as components. -/
def Hom.toBifunctorOfBifunctorIso {A B D : Pr.{w, w, w+1} k}
    (T : A.carrier ⥤ B.carrier ⥤ D.carrier)
    (h₁ : ∀ b, (T.flip.obj b).Additive ∧ (T.flip.obj b).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.flip.obj b))
    (h₂ : ∀ a, (T.obj a).Additive ∧ (T.obj a).Linear k ∧
      PreservesColimitsOfSize.{w, w} (T.obj a)) :
    Hom.toBifunctor (Hom.ofBifunctor T h₁ h₂) ≅ T :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun _ => Iso.refl _) fun g =>
      (Category.comp_id _).trans ((bifunctor_map_snd' T a g).trans (Category.id_comp _).symm))
    fun f => NatTrans.ext (funext fun b =>
      (Category.comp_id _).trans ((bifunctor_map_fst' T f b).trans (Category.id_comp _).symm))

/-- The functor of all the variables of the projection of a family to its `i`-th member is
the evaluation at `i`. -/
theorem Hom.multi_proj (X : PrOp.Fam.{w} k) (i : Fin X.1) :
    Hom.multi (Hom.proj X i) = Pi.eval (fun j => X.cat j) i :=
  rfl

/-- The index map of the projection to the `i`-th member sends `i` to the index of the
target. -/
theorem Hom.index_proj_self (X : PrOp.Fam.{w} k) (i : Fin X.1) :
    Hom.index (Hom.proj X i) i = some 0 :=
  Function.partialInv_left (fun _ _ _ => Subsingleton.elim _ _) (0 : Fin 1)

/-- The index map of the projection to the `i`-th member sends every other index to the base
point. -/
theorem Hom.index_proj_of_ne (X : PrOp.Fam.{w} k) {i j : Fin X.1} (h : j ≠ i) :
    Hom.index (Hom.proj X i) j = none :=
  dif_neg fun ⟨_, h'⟩ => h h'.symm

/-- The index map of the morphism that selects the members `ι 0, …, ι (n - 1)` sends `ι j` to
`j`. -/
theorem Hom.index_reindex (X : PrOp.Fam.{w} k) {n : ℕ} (ι : Fin n → Fin X.1)
    (hι : Function.Injective ι) (j : Fin n) : Hom.index (Hom.reindex X ι hι) (ι j) = some j :=
  Function.partialInv_left hι j

/-- The index map of the morphism that selects the members `ι 0, …, ι (n - 1)` sends the
indices outside the range of `ι` to the base point. -/
theorem Hom.index_reindex_of_forall_ne (X : PrOp.Fam.{w} k) {n : ℕ} (ι : Fin n → Fin X.1)
    (hι : Function.Injective ι) (i : Fin X.1) (h : ∀ j, ι j ≠ i) :
    Hom.index (Hom.reindex X ι hι) i = none :=
  dif_neg fun ⟨j, h'⟩ => h j h'

/-- The functor of the morphism that selects the members `ι 0, …, ι (n - 1)` restricts a
family of objects along `ι`. -/
theorem Hom.functor_reindex (X : PrOp.Fam.{w} k) {n : ℕ} (ι : Fin n → Fin X.1)
    (hι : Function.Injective ι) :
    Hom.functor (Hom.reindex X ι hι) = Pi.comap (fun i => X.cat i) ι :=
  rfl

end PrOp.Fam

namespace PrOp

/-! ### Vertices -/

/-- The vertex of a family stands for this family. -/
theorem family_vertex (X : PrOp.Fam.{w} k) : family (vertex X) = X :=
  rfl

/-- Every vertex of `PrOp k` is the vertex of the family that it stands for. -/
theorem vertex_family (v : (PrOp.{w} k) _⦋0⦌) : vertex (family v) = v :=
  CoherentNerve.vertex_ext rfl

/-- Distinct families give distinct vertices. -/
theorem vertex_injective : Function.Injective (vertex : PrOp.Fam.{w} k → (PrOp.{w} k) _⦋0⦌) :=
  fun _ _ h => congrArg family h

/-- Distinct categories give distinct one-member families. -/
theorem Fam.single_injective :
    Function.Injective (Fam.single : Pr.{w, w, w+1} k → PrOp.Fam.{w} k) := by
  intro C D h
  exact congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1)

/-- The structure map sends a vertex, a family with `n` members, to the pointed set `⟨n⟩`. -/
theorem proj_app_vertex (v : (PrOp.{w} k) _⦋0⦌) :
    (proj k).app _ v = InfinityCat.NFin.pt (family v).1 := by
  apply nerveEquiv.injective
  rfl

/-- A vertex of `PrOp k` over the pointed set `⟨1⟩` is the vertex of a one-member family. -/
theorem exists_eq_vertex_single_of_proj_app_eq (v : (PrOp.{w} k) _⦋0⦌)
    (h : (proj k).app _ v = InfinityCat.NFin.pt 1) :
    ∃ C : Pr.{w, w, w+1} k, v = vertex (Fam.single C) := by
  rw [proj_app_vertex] at h
  have h1 : (family v).1 = 1 := congrArg InfinityCat.FinPtd.card (nerveEquiv.symm.injective h)
  have key : ∀ X : PrOp.Fam.{w} k, X.1 = 1 → ∃ C : Pr.{w, w, w+1} k, X = Fam.single C := by
    rintro ⟨n, C⟩ (rfl : n = 1)
    exact ⟨C 0, congrArg (Sigma.mk 1) (funext fun i => congrArg C (Subsingleton.elim i 0))⟩
  obtain ⟨C, hC⟩ := key (family v) h1
  exact ⟨C, (vertex_family v).symm.trans (congrArg vertex hC)⟩

/-! ### Edges -/

/-- The origin of the edge of a morphism of families is the vertex of its source. -/
theorem δ_one_edge {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    (PrOp.{w} k).δ 1 (edge f) = vertex X :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PrOp.Fam.{w} k)) (1 : Fin 2)
    (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The end of the edge of a morphism of families is the vertex of its target. -/
theorem δ_zero_edge {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    (PrOp.{w} k).δ 0 (edge f) = vertex Y :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PrOp.Fam.{w} k)) (0 : Fin 2)
    (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The edge of a morphism of families stands for this morphism. -/
theorem hom_edge {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) : hom (edge f) = f :=
  CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _

/-- Every edge of `PrOp k` is the edge of the morphism of families that it stands for. -/
theorem edge_hom (E : (PrOp.{w} k) _⦋1⦌) : edge (hom E) = E :=
  (CoherentNerve.eq_ofOrderFunctor_mk₁ E).symm

/-- Distinct morphisms of families give distinct edges. -/
theorem edge_injective {X Y : PrOp.Fam.{w} k} :
    Function.Injective (edge : (X ⟶ Y) → (PrOp.{w} k) _⦋1⦌) := by
  intro f g h
  have h' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g :=
    CoherentNerve.ofNerve_app_injective (PrOp.Fam.{w} k) (op ⦋1⦌) h
  exact CoherentNerve.hom_eq_of_sigma_mk_eq (congrArg
    (fun F : ComposableArrows (PrOp.Fam.{w} k) 1 =>
      (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
        Σ A B : PrOp.Fam.{w} k, A ⟶ B)) h')

/-- The structure map sends the simplex of a chain of composable morphisms of families to the
chain of their index maps, a simplex of the nerve of pointed finite sets. -/
theorem proj_app_ofNerve_app {d : ℕ} (x : ComposableArrows (PrOp.Fam.{w} k) d) :
    (proj k).app (op ⦋d⦌) ((CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋d⦌) x) =
      x ⋙ PrOp.Fam.indexFunctor k :=
  CoherentNerve.toNerveApp_ofOrderFunctor (PrOp.Fam.isConstantOnEdges_indexFunctor k) d x

/-- The structure map sends the edge of a morphism `(α, Φ)` of families to the edge `α` of the
nerve of pointed finite sets. -/
theorem proj_app_edge {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    (proj k).app (op ⦋1⦌) (edge f) =
      ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of X.1) (X₁ := InfinityCat.FinPtd.of Y.1)
        (PrOp.Fam.Hom.index f) :=
  (proj_app_ofNerve_app (ComposableArrows.mk₁ f)).trans
    (CoherentNerve.mk₁_comp f (PrOp.Fam.indexFunctor k))

/-! ### Homotopies -/

/-- Two morphisms of families are isomorphic in the groupoid of morphisms exactly when they
have the same index map and naturally isomorphic functors. -/
theorem Fam.nonempty_hom_iff {X Y : PrOp.Fam.{w} k} (f g : X ⟶ Y) :
    Nonempty (f ⟶ g) ↔ Fam.Hom.index f = Fam.Hom.index g ∧
      Nonempty (Fam.Hom.functor f ≅ Fam.Hom.functor g) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨funext fun i => congrFun a.2 (some i), ⟨a.1⟩⟩
  · rintro ⟨h, ⟨e⟩⟩
    refine ⟨⟨e, funext fun o => ?_⟩⟩
    cases o with
    | none => exact f.2.1.trans g.2.1.symm
    | some i => exact congrFun h i

/-- Two morphisms of families are the ends of an edge of the simplicial set of morphisms if and
only if they are isomorphic in the groupoid of morphisms. -/
theorem Fam.exists_edge_iff_nonempty_hom {X Y : PrOp.Fam.{w} k} (f g : X ⟶ Y) :
    (∃ e : (SimplicialCategory.sHom X Y) _⦋1⦌,
        (SimplicialCategory.sHom X Y).δ 1 e = SimplicialCategory.homEquiv' X Y f ∧
        (SimplicialCategory.sHom X Y).δ 0 e = SimplicialCategory.homEquiv' X Y g) ↔
      Nonempty (f ⟶ g) := by
  rw [Fam.homEquiv'_eq, Fam.homEquiv'_eq]
  constructor
  · rintro ⟨e, h1, h0⟩
    have e1 : (e : ComposableArrows (X ⟶ Y) 1).obj 0 = f :=
      congrArg (fun s : ComposableArrows (X ⟶ Y) 0 => s.obj 0) h1
    have e0 : (e : ComposableArrows (X ⟶ Y) 1).obj 1 = g :=
      congrArg (fun s : ComposableArrows (X ⟶ Y) 0 => s.obj 0) h0
    exact ⟨eqToHom e1.symm ≫ (e : ComposableArrows (X ⟶ Y) 1).map' 0 1 ≫ eqToHom e0⟩
  · rintro ⟨a⟩
    exact ⟨ComposableArrows.mk₁ a, ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩

/-- Two morphisms of families `f g : X ⟶ Y` are homotopic edges of `PrOp k` exactly when they
are isomorphic: there is a 2-simplex of `PrOp k` whose faces opposite to the vertices `0`, `1`,
`2` are the edges of the identity of `Y`, of `f` and of `g` if and only if `f` and `g` have
the same index map and naturally isomorphic functors. -/
theorem exists_two_simplex_iff {X Y : PrOp.Fam.{w} k} (f g : X ⟶ Y) :
    (∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 0 σ = edge (𝟙 Y) ∧ (PrOp.{w} k).δ 1 σ = edge f ∧
        (PrOp.{w} k).δ 2 σ = edge g) ↔
      Fam.Hom.index f = Fam.Hom.index g ∧ Nonempty (Fam.Hom.functor f ≅ Fam.Hom.functor g) :=
  (CoherentNerve.exists_two_simplex_iff f g).trans
    ((Fam.exists_edge_iff_nonempty_hom f g).trans (Fam.nonempty_hom_iff f g))

/-! ### Fibrancy -/

/-- The simplicial set of morphisms between two families is a Kan complex: it is the nerve of
a groupoid. -/
instance Fam.kanComplex_sHom (X Y : PrOp.Fam.{w} k) :
    SSet.KanComplex (SimplicialCategory.sHom X Y) :=
  HigherCat.kanComplex_nerve_of_groupoid (X ⟶ Y)

/-- The simplicial set of finite families of locally presentable `k`-linear categories is a
quasicategory. -/
instance quasicategory : SSet.Quasicategory (PrOp.{w} k) :=
  CoherentNerve.quasicategory_simplicialNerve

/-- The structure map of `PrOp k` is an inner fibration. -/
theorem innerFibration_proj : SSet.InnerFibration (proj.{w} k) :=
  InfinityCat.innerFibration_of_quasicategory_nerve (D := InfinityCat.FinPtd.{w + 2}) (proj k)

end PrOp

end PrTensor
