import Canon.Other.Proofs.HigherCategory.Tangle.Family
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index

/-!
# The multi-simplicial space of tangles with a structure

A kind of structure on families of tangles that restricts along open pullbacks gives a
`(k + n)`-uple simplicial space of `n`-dimensional tangles in `ℝ^(k + n)` with that structure.
-/

open CategoryTheory Opposite Set

namespace Canon.HigherTangle

open Bordism

variable {d n : ℕ} {lev lev' lev'' : Fin d → ℕ} {a b c : SimplexCategory}

/-- A subset of `ℝ^d` over a simplex, regarded as a family over that simplex. -/
def Family (d : ℕ) : Type := Σ a : SimplexCategory, Set (Point d a.len)

/-- Open pullbacks as the maps of families. -/
instance : Category (Family d) where
  Hom T' T := {f : T'.1 ⟶ T.1 // IsOpenPullback f T'.2 T.2}
  id T := ⟨𝟙 T.1, IsOpenPullback.refl T.2⟩
  comp u v := ⟨u.1 ≫ v.1, v.2.comp u.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Presheaves of sets on families with open pullbacks as maps. Kinds of structure on families
of tangles, such as framings, restrict in this way. -/
abbrev StructurePresheaf (d : ℕ) : Type 1 := (Family d)ᵒᵖ ⥤ Type

/-- The family given by a subset. -/
abbrev Family.of (a : SimplexCategory) (T : Set (Point d a.len)) : Family d := ⟨a, T⟩

/-- An open pullback as a map of families. -/
abbrev IsOpenPullback.hom {f : a ⟶ b} {T' : Set (Point d a.len)} {T : Set (Point d b.len)}
    (h : IsOpenPullback f T' T) : Family.of a T' ⟶ Family.of b T := ⟨f, h⟩

namespace StructurePresheaf

/-- The sections on a family over a simplex. -/
abbrev Str (S : StructurePresheaf d) (a : SimplexCategory) (T : Set (Point d a.len)) : Type :=
  S.obj (op (Family.of a T))

/-- Restriction of a section along an open pullback. -/
def pull (S : StructurePresheaf d) {f : a ⟶ b} {T' : Set (Point d a.len)} {T : Set (Point d b.len)}
    (h : IsOpenPullback f T' T) (x : S.Str b T) : S.Str a T' :=
  S.map h.hom.op x

theorem pull_refl (S : StructurePresheaf d) {T : Set (Point d a.len)} (x : S.Str a T) :
    S.pull (IsOpenPullback.refl T) x = x :=
  S.map_id_apply (op (Family.of a T)) x

theorem pull_comp (S : StructurePresheaf d) {f : a ⟶ b} {g : c ⟶ a} {T : Set (Point d b.len)}
    {T' : Set (Point d a.len)} {T'' : Set (Point d c.len)} (h : IsOpenPullback f T' T)
    (h' : IsOpenPullback g T'' T') (x : S.Str b T) :
    S.pull h' (S.pull h x) = S.pull (h.comp h') x :=
  (S.map_comp_apply h.hom.op h'.hom.op x).symm

/-- The presheaf with given sections and restrictions. -/
def ofPull (Str : ∀ a : SimplexCategory, Set (Point d a.len) → Type)
    (pull : ∀ {a b : SimplexCategory} {f : a ⟶ b} {T' : Set (Point d a.len)}
      {T : Set (Point d b.len)}, IsOpenPullback f T' T → Str b T → Str a T')
    (pull_refl : ∀ {a : SimplexCategory} {T : Set (Point d a.len)} (x : Str a T),
      pull (IsOpenPullback.refl T) x = x)
    (pull_comp : ∀ {a b c : SimplexCategory} {f : a ⟶ b} {g : c ⟶ a} {T : Set (Point d b.len)}
      {T' : Set (Point d a.len)} {T'' : Set (Point d c.len)} (h : IsOpenPullback f T' T)
      (h' : IsOpenPullback g T'' T') (x : Str b T), pull h' (pull h x) = pull (h.comp h') x) :
    StructurePresheaf d where
  obj T := Str T.unop.1 T.unop.2
  map u := ↾fun x ↦ pull u.unop.2 x
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ pull_refl x
  map_comp u v := ConcreteCategory.hom_ext _ _ fun x ↦ (pull_comp u.unop.2 v.unop.2 x).symm

end StructurePresheaf

/-- A family of tangles with a structure. -/
abbrev StructuredFamily (n : ℕ) (S : StructurePresheaf d) (lev : Fin d → ℕ)
    (a : SimplexCategory) :=
  Σ σ : TangleFamily d n lev a.len, S.Str a σ.carrier

namespace StructuredFamily

variable {S : StructurePresheaf d}

/-- Reindexing of families with a structure. -/
noncomputable def reindex (σ : StructuredFamily n S lev b)
    (g : ∀ i, Fin (lev' i + 1) →o Fin (lev i + 1)) (f : a ⟶ b) : StructuredFamily n S lev' a :=
  ⟨σ.1.reindex g f, S.pull (σ.1.isOpenPullback_reindex g f) σ.2⟩

theorem mk_pull_eq {σ σ' : TangleFamily d n lev a.len} {f : a ⟶ b} {T : Set (Point d b.len)}
    (e : σ = σ') (h : IsOpenPullback f σ.carrier T) (h' : IsOpenPullback f σ'.carrier T)
    (x : S.Str b T) :
    (⟨σ, S.pull h x⟩ : StructuredFamily n S lev a) = ⟨σ', S.pull h' x⟩ := by
  subst e; rfl

theorem reindex_id (σ : StructuredFamily n S lev a) :
    σ.reindex (fun _ ↦ OrderHom.id) (𝟙 a) = σ :=
  (mk_pull_eq σ.1.reindex_id _ (IsOpenPullback.refl _) σ.2).trans (by rw [S.pull_refl])

theorem reindex_reindex (σ : StructuredFamily n S lev b)
    (g : ∀ i, Fin (lev' i + 1) →o Fin (lev i + 1)) (f : a ⟶ b)
    (g' : ∀ i, Fin (lev'' i + 1) →o Fin (lev' i + 1)) (f' : c ⟶ a) :
    (σ.reindex g f).reindex g' f' = σ.reindex (fun i ↦ (g i).comp (g' i)) (f' ≫ f) := by
  have h := σ.1.isOpenPullback_reindex g f
  have h' := (σ.1.reindex g f).isOpenPullback_reindex g' f'
  refine Eq.trans ?_ (mk_pull_eq (σ.1.reindex_reindex g f g' f') (h.comp h') _ σ.2)
  exact congrArg (Sigma.mk _) (S.pull_comp h h' σ.2)

end StructuredFamily

end Canon.HigherTangle

namespace Canon

open HigherTangle

/-- The `(k + n)`-uple simplicial space of `n`-dimensional tangles in `ℝ^(k + n)` with a
structure: an `l`-simplex at a level is a grid, a family of tangles cut by it and a structure on
that family, and the structure maps reindex the family and restrict the structure. Framed tangles
`PTangFr` are the case in which the structure is a splitting. -/
noncomputable def PTang.withStructure {n k : ℕ} (S : StructurePresheaf (k + n)) :
    MultiSimplicialSpace (k + n) where
  obj A :=
    { obj := fun L ↦ StructuredFamily n S (fun i ↦ (A.unop i).len) L.unop
      map := fun f ↦ ↾fun σ ↦ σ.reindex (fun _ ↦ OrderHom.id) f.unop
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ σ.reindex_id
      map_comp := fun f f' ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (σ.reindex_reindex (fun _ ↦ OrderHom.id) f.unop (fun _ ↦ OrderHom.id) f'.unop).symm }
  map {A B} u :=
    { app := fun L ↦ ↾fun σ ↦ σ.reindex (fun i ↦ (u.unop i).toOrderHom) (𝟙 _)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        refine ((σ.reindex_reindex (fun _ ↦ OrderHom.id) f.unop
          (fun i ↦ (u.unop i).toOrderHom) (𝟙 _)).trans ?_).trans
          (σ.reindex_reindex (fun i ↦ (u.unop i).toOrderHom) (𝟙 _) (fun _ ↦ OrderHom.id)
            f.unop).symm
        rw [Category.id_comp, Category.comp_id]
        rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ σ.reindex_id)
  map_comp u v := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine Eq.trans ?_ (σ.reindex_reindex (fun i ↦ (u.unop i).toOrderHom) (𝟙 _)
      (fun i ↦ (v.unop i).toOrderHom) (𝟙 _)).symm
    rw [Category.id_comp]
    rfl)

end Canon
