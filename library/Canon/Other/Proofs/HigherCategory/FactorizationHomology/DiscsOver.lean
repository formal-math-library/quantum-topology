import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedEmbedding

/-!
# Discs in a framed manifold

The `(∞, 1)`-category of finite families of discs framed embedded in a framed manifold `M` is
built by the Grothendieck construction from the functor sending a family of discs to its space of
framed embeddings into `M`: it consists of the simplices of the coherent nerve of the cone
category, with `M` adjoined as a terminal new object, whose last vertex is `M`.
-/

open CategoryTheory MonoidalCategory Opposite

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An `l`-simplex of a space of maps in the category of little discs with `M` adjoined, `none`
standing for `M`: active families of rectilinear embeddings between families of discs, families
of framed embeddings into `M`, and the identity of `M`.


-/
inductive DiscConeHom (M : FramedSubmanifold n E) :
    Option SegalGamma → Option SegalGamma → ℕ → Type
  | discs {X Y : SegalGamma} {l : ℕ} (f : RectilinearFamily n X Y l) (hf : f.IsActive) :
      DiscConeHom M (some X) (some Y) l
  | embedding {X : SegalGamma} {l : ℕ} (j : FramedEmbeddingFamily M X.card l) :
      DiscConeHom M (some X) none l
  | apex {l : ℕ} : DiscConeHom M none none l

namespace DiscConeHom

variable {M : FramedSubmanifold n E} {X Y Z W : Option SegalGamma} {l l' : ℕ}

/-- The identity of an object. -/
def id (M : FramedSubmanifold n E) (X : Option SegalGamma) (l : ℕ) : DiscConeHom M X X l :=
  match X with
  | some X => .discs (RectilinearFamily.id n X l) (RectilinearFamily.isActive_id X)
  | none => .apex

/-- Composition: of rectilinear embeddings, and of these with framed embeddings. -/
noncomputable def comp :
    ∀ {X Y Z : Option SegalGamma}, DiscConeHom M X Y l → DiscConeHom M Y Z l → DiscConeHom M X Z l
  | _, _, _, .discs f hf, .discs g hg => .discs (f.comp g) (hf.comp hg)
  | _, _, _, .discs f hf, .embedding j => .embedding (j.precomp f hf)
  | _, _, _, .embedding j, .apex => .embedding j
  | _, _, _, .apex, .apex => .apex

/-- The pullback along a continuous map of simplices. -/
noncomputable def comap (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    ∀ {X Y : Option SegalGamma}, DiscConeHom M X Y l → DiscConeHom M X Y l'
  | _, _, .discs f hf => .discs (f.comap u) (hf.comap u)
  | _, _, .embedding j => .embedding (j.comap u)
  | _, _, .apex => .apex

theorem comap_comp (u : C(TopologicalSimplex l', TopologicalSimplex l)) (f : DiscConeHom M X Y l)
    (g : DiscConeHom M Y Z l) : (f.comp g).comap u = (f.comap u).comp (g.comap u) := by
  cases f <;> cases g <;>
    simp [comp, comap, RectilinearFamily.comap_comp, FramedEmbeddingFamily.comap_precomp]

theorem comap_comap {l'' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (v : C(TopologicalSimplex l'', TopologicalSimplex l')) (f : DiscConeHom M X Y l) :
    (f.comap u).comap v = f.comap (u.comp v) := by
  cases f <;> rfl

theorem id_comp (f : DiscConeHom M X Y l) : (id M X l).comp f = f := by
  cases f <;> simp [comp, id, RectilinearFamily.id_comp, FramedEmbeddingFamily.precomp_id]

theorem comp_id (f : DiscConeHom M X Y l) : f.comp (id M Y l) = f := by
  cases f <;> simp [comp, id, RectilinearFamily.comp_id]

theorem comp_assoc (f : DiscConeHom M X Y l) (g : DiscConeHom M Y Z l) (h : DiscConeHom M Z W l) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  cases f <;> cases g <;> cases h <;>
    simp [comp, RectilinearFamily.comp_assoc, FramedEmbeddingFamily.precomp_precomp]

end DiscConeHom

/-- The objects of the category of little discs with the framed manifold `M` adjoined: families
of discs, and `none` for `M`. -/
def DiscCone (_M : FramedSubmanifold n E) : Type := Option SegalGamma

/-- A family of discs, or `none` for `M`, as an object of the cone category. -/
def DiscCone.of {M : FramedSubmanifold n E} (X : Option SegalGamma) : DiscCone M := X

/-- The family of discs underlying an object of the cone category, or `none` for `M`. -/
def DiscCone.obj {M : FramedSubmanifold n E} (X : DiscCone M) : Option SegalGamma := X

namespace DiscCone

variable {M : FramedSubmanifold n E}

/-- The simplicial set of maps in the category of little discs with `M` adjoined. -/
noncomputable def homSpace (M : FramedSubmanifold n E) (X Y : Option SegalGamma) : SSet.{0} where
  obj L := DiscConeHom M X Y L.unop.len
  map u := ↾DiscConeHom.comap (TopologicalSimplex.map u.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change DiscConeHom.comap _ f = f
    rw [unop_id, TopologicalSimplex.map_id]
    cases f <;> rfl
  map_comp u v := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change DiscConeHom.comap _ f = DiscConeHom.comap _ (DiscConeHom.comap _ f)
    rw [unop_comp, TopologicalSimplex.map_comp, DiscConeHom.comap_comap]

theorem comap_id (X : Option SegalGamma) {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (DiscConeHom.id M X l).comap u = DiscConeHom.id M X l' := by
  cases X <;> rfl

noncomputable instance : EnrichedCategory SSet.{0} (DiscCone M) where
  Hom X Y := homSpace M X.obj Y.obj
  id X :=
    { app := fun L ↦ ↾fun _ ↦ DiscConeHom.id M X.obj L.unop.len
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
        (comap_id X.obj (TopologicalSimplex.map u.unop)).symm }
  comp _ _ _ :=
    { app := fun _ ↦ ↾fun p ↦ DiscConeHom.comp p.1 p.2
      naturality := fun _ _ u ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        (DiscConeHom.comap_comp (TopologicalSimplex.map u.unop) p.1 p.2).symm }
  id_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    DiscConeHom.id_comp f)
  comp_id _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
    DiscConeHom.comp_id f)
  assoc _ _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    DiscConeHom.comp_assoc p.1 p.2.1 p.2.2)

/-- The coherent nerve of the category of little discs with `M` adjoined. -/
noncomputable def nerve (M : FramedSubmanifold n E) : SSet.{0} :=
  SimplicialNerve (ForgetEnrichment SSet.{0} (DiscCone M))

/-- The object at the vertex `i` of a simplex. -/
noncomputable def vertexObj {m : ℕ} (σ : (nerve M).obj (op (SimplexCategory.mk m))) (i : Fin (m + 1)) :
    Option SegalGamma :=
  (ForgetEnrichment.to SSet.{0} (σ.obj ⟨⟨i⟩⟩)).obj

/-- The extension of a monotone map of vertices by one further last vertex. -/
def extendLast {a b : SimplexCategory} (u : a ⟶ b) :
    SimplexCategory.mk (a.len + 1) ⟶ SimplexCategory.mk (b.len + 1) :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last (b.len + 1)) fun i ↦ (u.toOrderHom i).castSucc
      monotone' := fun i j hij ↦ by
        induction j using Fin.lastCases with
        | last => simpa using Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
          | cast i => simpa using u.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 hij) }

@[simp] theorem extendLast_last {a b : SimplexCategory} (u : a ⟶ b) :
    (extendLast u).toOrderHom (Fin.last (a.len + 1)) = Fin.last (b.len + 1) := by
  change Fin.lastCases (motive := fun _ ↦ Fin (b.len + 2)) (Fin.last (b.len + 1))
    (fun j ↦ (u.toOrderHom j).castSucc) (Fin.last (a.len + 1)) = _
  exact Fin.lastCases_last

@[simp] theorem extendLast_castSucc {a b : SimplexCategory} (u : a ⟶ b) (i : Fin (a.len + 1)) :
    (extendLast u).toOrderHom i.castSucc = (u.toOrderHom i).castSucc := by
  change Fin.lastCases (motive := fun _ ↦ Fin (b.len + 2)) (Fin.last (b.len + 1))
    (fun j ↦ (u.toOrderHom j).castSucc) i.castSucc = _
  exact Fin.lastCases_castSucc i

theorem extendLast_id (a : SimplexCategory) : extendLast (𝟙 a) = 𝟙 _ := by
  ext i : 3
  induction i using Fin.lastCases <;> simp

theorem extendLast_comp {a b c : SimplexCategory} (u : a ⟶ b) (v : b ⟶ c) :
    extendLast (u ≫ v) = extendLast u ≫ extendLast v := by
  ext i : 3
  induction i using Fin.lastCases <;> simp

/-- A simplex of the coherent nerve whose last vertex is `M` and whose other vertices are
families of discs. -/
def IsOverApex {m : ℕ} (σ : (nerve M).obj (op (SimplexCategory.mk (m + 1)))) : Prop :=
  vertexObj σ (Fin.last _) = none ∧ ∀ i : Fin (m + 1), (vertexObj σ i.castSucc).isSome

theorem IsOverApex.map {a b : SimplexCategory} (u : a ⟶ b)
    {σ : (nerve M).obj (op (SimplexCategory.mk (b.len + 1)))} (h : IsOverApex σ) :
    IsOverApex ((nerve M).map (extendLast u).op σ) := by
  have hv : ∀ i, vertexObj ((nerve M).map (extendLast u).op σ) i =
      vertexObj σ ((extendLast u).toOrderHom i) := fun _ ↦ rfl
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hv]
    simpa using h.1
  · rw [hv]
    simpa using h.2 (u.toOrderHom i)

end DiscCone

/-- The `(∞, 1)`-category `A_M` of finite families of discs with a framed embedding into `M`:
the Grothendieck construction of the functor sending a family of discs to its space of framed
embeddings into `M`.


-/
noncomputable def discsOver (M : FramedSubmanifold n E) : SSet.{0} where
  obj L := {σ : (DiscCone.nerve M).obj (op (SimplexCategory.mk (L.unop.len + 1))) //
    DiscCone.IsOverApex σ}
  map u := ↾fun σ ↦ ⟨(DiscCone.nerve M).map (DiscCone.extendLast u.unop).op σ.1, σ.2.map u.unop⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    show (DiscCone.nerve M).map _ σ.1 = σ.1
    rw [unop_id, DiscCone.extendLast_id, op_id]
    exact (DiscCone.nerve M).map_id_apply _ _)
  map_comp u v := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    show (DiscCone.nerve M).map _ σ.1 = (DiscCone.nerve M).map _ ((DiscCone.nerve M).map _ σ.1)
    rw [unop_comp, DiscCone.extendLast_comp, op_comp]
    exact (DiscCone.nerve M).map_comp_apply _ _ _)

namespace DiscCone

variable {M : FramedSubmanifold n E}

/-- Active families of rectilinear embeddings as maps of little discs. -/
noncomputable def discsPart (X Y : Option SegalGamma) (hX : X.isSome) (hY : Y.isSome) :
    homSpace M X Y ⟶ LittleDiscs.homSpace n (X.get hX) (Y.get hY) where
  app L := ↾fun f ↦
    match X, Y, hX, hY, f with
    | _, _, _, _, .discs f _ => f
    | _, _, _, hY, .embedding _ => absurd hY (Bool.false_ne_true)
    | _, _, hX, _, .apex => absurd hX (Bool.false_ne_true)
  naturality L L' u := ConcreteCategory.hom_ext _ _ fun f ↦ by
    cases f with
    | discs f hf => rfl
    | embedding j => exact absurd hY Bool.false_ne_true
    | apex => exact absurd hX Bool.false_ne_true

theorem discsPart_active (X Y : Option SegalGamma) (hX : X.isSome) (hY : Y.isSome)
    (L : SimplexCategoryᵒᵖ) (f : (homSpace M X Y).obj L) :
    RectilinearFamily.IsActive ((discsPart X Y hX hY).app L f) := by
  cases f with
  | discs f hf => exact hf
  | embedding j => exact absurd hY Bool.false_ne_true
  | apex => exact absurd hX Bool.false_ne_true

theorem discsPart_id (X : DiscCone M) (hX : X.obj.isSome) :
    eId SSet.{0} X ≫ discsPart X.obj X.obj hX hX =
      eId SSet.{0} (LittleDiscs.of (X.obj.get hX) : LittleDiscs n) := by
  rcases X with - | X
  · exact absurd hX Bool.false_ne_true
  · rfl

theorem discsPart_comp (X Y Z : DiscCone M) (hX : X.obj.isSome) (hY : Y.obj.isSome)
    (hZ : Z.obj.isSome) :
    eComp SSet.{0} X Y Z ≫ discsPart X.obj Z.obj hX hZ =
      (discsPart X.obj Y.obj hX hY ⊗ₘ discsPart Y.obj Z.obj hY hZ) ≫
        eComp SSet.{0} (LittleDiscs.of (X.obj.get hX) : LittleDiscs n) (LittleDiscs.of (Y.obj.get hY)) (LittleDiscs.of (Z.obj.get hZ)) := by
  rcases X with - | X
  · exact absurd hX Bool.false_ne_true
  rcases Y with - | Y
  · exact absurd hY Bool.false_ne_true
  rcases Z with - | Z
  · exact absurd hZ Bool.false_ne_true
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  obtain ⟨f, g⟩ := p
  cases f
  cases g
  rfl

/-- A simplex of the coherent nerve whose vertices are all families of discs, as a simplex of
little discs. -/
noncomputable def toLittleDiscs {m : SimplexCategoryᵒᵖ} (τ : (nerve M).obj m)
    (h : ∀ i, (vertexObj (m := m.unop.len) τ i).isSome) : (LittleDiscs.nerve n).obj m where
  obj x := ForgetEnrichment.of SSet.{0}
    (LittleDiscs.of ((ForgetEnrichment.to SSet.{0} (τ.obj x)).obj.get (h x.as.down)) : LittleDiscs n)
  map x y := τ.map x y ≫ discsPart _ _ (h x.as.down) (h y.as.down)
  map_id x := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (τ.map_id x)).trans (discsPart_id _ (h x.as.down)))
  map_comp x y z := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (τ.map_comp x y z)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (discsPart_comp _ _ _ (h x.as.down) (h y.as.down) (h z.as.down))).trans ?_)
    exact MonoidalCategory.tensorHom_comp_tensorHom_assoc _ _ _ _ _

/-- The inclusion of the vertices other than the last one. -/
def lastFace (a : SimplexCategory) : a ⟶ SimplexCategory.mk (a.len + 1) :=
  SimplexCategory.Hom.mk ⟨Fin.castSucc, fun _ _ h ↦ h⟩

theorem lastFace_extendLast {a b : SimplexCategory} (u : a ⟶ b) :
    lastFace a ≫ extendLast u = u ≫ lastFace b := by
  ext i : 3
  exact extendLast_castSucc u i

theorem isSome_vertexObj_lastFace {a : SimplexCategory}
    {σ : (nerve M).obj (op (SimplexCategory.mk (a.len + 1)))} (h : IsOverApex σ)
    (i : Fin (a.len + 1)) :
    (vertexObj (m := a.len) ((nerve M).map (lastFace a).op σ) i).isSome :=
  h.2 i

theorem toLittleDiscs_congr {m : SimplexCategoryᵒᵖ} {τ τ' : (nerve M).obj m} (e : τ = τ')
    (h : ∀ i, (vertexObj (m := m.unop.len) τ i).isSome)
    (h' : ∀ i, (vertexObj (m := m.unop.len) τ' i).isSome) :
    toLittleDiscs τ h = toLittleDiscs τ' h' := by
  subst e
  rfl

end DiscCone

/-- The `(∞, 1)`-category `A` of finite families of discs and rectilinear embeddings between them,
inside little discs: the simplices all of whose maps send no disc to the base point.

-/
noncomputable def LittleDiscs.activePart (n : ℕ) : (LittleDiscs.nerve n).Subcomplex where
  obj m := {σ | ∀ x y L p, RectilinearFamily.IsActive ((σ.map x y).app L p)}
  map u _ hσ _ _ _ _ := hσ _ _ _ _

/-- The forgetful functor `A_M → A`, forgetting the embedding into `M`.

-/
noncomputable def discsOverForget (M : FramedSubmanifold n E) :
    discsOver M ⟶ LittleDiscs.activePart n where
  app L := ↾fun σ ↦ ⟨DiscCone.toLittleDiscs
    ((DiscCone.nerve M).map (DiscCone.lastFace L.unop).op σ.1)
    (DiscCone.isSome_vertexObj_lastFace σ.2), fun _ _ _ _ ↦ DiscCone.discsPart_active _ _ _ _ _ _⟩
  naturality L L' u := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext <| by
    refine (DiscCone.toLittleDiscs_congr
      (τ' := (DiscCone.nerve M).map u ((DiscCone.nerve M).map (DiscCone.lastFace L.unop).op σ.1))
      ?_ (DiscCone.isSome_vertexObj_lastFace (σ.2.map u.unop))
      (fun i ↦ DiscCone.isSome_vertexObj_lastFace σ.2 (u.unop.toOrderHom i))).trans ?_
    · show (DiscCone.nerve M).map _ ((DiscCone.nerve M).map _ σ.1) = _
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
        DiscCone.lastFace_extendLast, op_comp, Quiver.Hom.op_unop]
    · rfl

end Canon
