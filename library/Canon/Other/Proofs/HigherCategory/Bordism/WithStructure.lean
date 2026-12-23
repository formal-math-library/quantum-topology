import Canon.Other.Proofs.HigherCategory.Bordism.PBord

/-!
# Bordism Gamma-spaces with a geometric structure

A kind of structure on families of manifolds that restricts along open pullbacks gives a
Gamma-space of bordisms with that structure, forgetting to the bordism Gamma-space.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b c : SimplexCategory}

/-- Near each of its points the family `T'` is the pullback of `T` along the map of
simplices given by `f`. -/
def IsOpenPullback (f : a ⟶ b) (T' : Set (Point n a.len)) (T : Set (Point n b.len)) : Prop :=
  ∀ p ∈ T', (p.1, TopologicalSimplex.map f p.2) ∈ T ∧
    ∀ᶠ q in nhds p, q ∈ T' ↔ (q.1, TopologicalSimplex.map f q.2) ∈ T

theorem IsOpenPullback.refl (T : Set (Point n a.len)) : IsOpenPullback (𝟙 a) T T := fun p hp ↦
  ⟨by simpa using hp, Filter.Eventually.of_forall fun q ↦ by simp⟩

theorem IsOpenPullback.comp {f : a ⟶ b} {g : c ⟶ a} {T : Set (Point n b.len)}
    {T' : Set (Point n a.len)} {T'' : Set (Point n c.len)} (h : IsOpenPullback f T' T)
    (h' : IsOpenPullback g T'' T') : IsOpenPullback (g ≫ f) T'' T := fun p hp ↦ by
  obtain ⟨hp', hev'⟩ := h' p hp
  obtain ⟨hp'', hev⟩ := h _ hp'
  refine ⟨by simpa using hp'', ?_⟩
  filter_upwards [hev', (continuous_pull g).continuousAt.eventually hev] with q hq hq'
  simpa using hq.trans hq'

theorem IsOpenPullback.verticalTangent_eq {f : a ⟶ b} {T : Set (Point n b.len)}
    {T' : Set (Point n a.len)} (h : IsOpenPullback f T' T) {p : Point n a.len} (hp : p ∈ T') :
    verticalTangent T' p = verticalTangent T (p.1, TopologicalSimplex.map f p.2) := by
  have h' := (Continuous.prodMk_left (X := Ambient n) p.2).continuousAt.eventually (h p hp).2
  unfold verticalTangent
  congr 1
  refine tangentConeAt_congr ?_
  exact nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 (h'.mono fun e he ↦ he))

theorem BordismFamily.isOpenPullback_reindex (σ : BordismFamily n m k b.len)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsOpenPullback f (σ.reindex φ g f).total σ.total := by
  intro p hp
  obtain ⟨β', hbox, β, hφ, hβ⟩ := mem_iUnion.1 hp
  refine ⟨mem_iUnion.2 ⟨β, hβ⟩, ?_⟩
  filter_upwards [IsBordismFamily.eventually_eq_or_notMem σ.isBordismFamily σ.disjoint f hβ
      ((σ.isBordismFamily β).mem_box _ hβ),
    ((σ.intervals.reindex g f).isOpen_box.preimage continuous_timeParam).mem_nhds hbox]
    with q hall hq
  constructor
  · intro h
    obtain ⟨-, -, γ, -, hγ⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨γ, hγ⟩
  · intro h
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
    obtain rfl : γ = β := (hall γ).resolve_right (not_not_intro hγ)
    exact mem_iUnion.2 ⟨β', hq, γ, hφ, hγ⟩

/-- A subset of the ambient space over a simplex, regarded as a family over that simplex. -/
def Family (n : ℕ) : Type := Σ a : SimplexCategory, Set (Point n a.len)

/-- Open pullbacks as the maps of families. -/
instance : Category (Family n) where
  Hom T' T := {f : T'.1 ⟶ T.1 // IsOpenPullback f T'.2 T.2}
  id T := ⟨𝟙 T.1, IsOpenPullback.refl T.2⟩
  comp u v := ⟨u.1 ≫ v.1, v.2.comp u.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The family given by a subset. -/
abbrev Family.of (a : SimplexCategory) (T : Set (Point n a.len)) : Family n := ⟨a, T⟩

/-- An open pullback as a map of families. -/
abbrev IsOpenPullback.hom {f : a ⟶ b} {T' : Set (Point n a.len)} {T : Set (Point n b.len)}
    (h : IsOpenPullback f T' T) : Family.of a T' ⟶ Family.of b T := ⟨f, h⟩

/-- Presheaves of sets on families with open pullbacks as maps. Kinds of structure on families,
such as framings, restrict in this way. -/
abbrev FamilyPresheaf (n : ℕ) : Type 1 := (Family n)ᵒᵖ ⥤ Type

namespace FamilyPresheaf

/-- The sections on a family over a simplex. -/
abbrev Str (S : FamilyPresheaf n) (a : SimplexCategory) (T : Set (Point n a.len)) : Type :=
  S.obj (op (Family.of a T))

/-- Restriction of a section along an open pullback. -/
def pull (S : FamilyPresheaf n) {f : a ⟶ b} {T' : Set (Point n a.len)} {T : Set (Point n b.len)}
    (h : IsOpenPullback f T' T) (x : S.Str b T) : S.Str a T' :=
  S.map h.hom.op x

theorem pull_refl (S : FamilyPresheaf n) {T : Set (Point n a.len)} (x : S.Str a T) :
    S.pull (IsOpenPullback.refl T) x = x :=
  S.map_id_apply (op (Family.of a T)) x

theorem pull_comp (S : FamilyPresheaf n) {f : a ⟶ b} {g : c ⟶ a} {T : Set (Point n b.len)}
    {T' : Set (Point n a.len)} {T'' : Set (Point n c.len)} (h : IsOpenPullback f T' T)
    (h' : IsOpenPullback g T'' T') (x : S.Str b T) :
    S.pull h' (S.pull h x) = S.pull (h.comp h') x :=
  (S.map_comp_apply h.hom.op h'.hom.op x).symm

/-- The presheaf with given sections and restrictions. -/
def ofPull (Str : ∀ a : SimplexCategory, Set (Point n a.len) → Type)
    (pull : ∀ {a b : SimplexCategory} {f : a ⟶ b} {T' : Set (Point n a.len)}
      {T : Set (Point n b.len)}, IsOpenPullback f T' T → Str b T → Str a T')
    (pull_refl : ∀ {a : SimplexCategory} {T : Set (Point n a.len)} (x : Str a T),
      pull (IsOpenPullback.refl T) x = x)
    (pull_comp : ∀ {a b c : SimplexCategory} {f : a ⟶ b} {g : c ⟶ a} {T : Set (Point n b.len)}
      {T' : Set (Point n a.len)} {T'' : Set (Point n c.len)} (h : IsOpenPullback f T' T)
      (h' : IsOpenPullback g T'' T') (x : Str b T), pull h' (pull h x) = pull (h.comp h') x) :
    FamilyPresheaf n where
  obj T := Str T.unop.1 T.unop.2
  map u := ↾fun x ↦ pull u.unop.2 x
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ pull_refl x
  map_comp u v := ConcreteCategory.hom_ext _ _ fun x ↦ (pull_comp u.unop.2 v.unop.2 x).symm

end FamilyPresheaf

/-- A simplex of the bordism Gamma-space with a structure on the union of its parts. -/
abbrev StructuredFamily (S : FamilyPresheaf n) (m : ℕ) (k : Fin n → ℕ) (a : SimplexCategory) :=
  Σ σ : BordismFamily n m k a.len, S.Str a σ.total

namespace StructuredFamily

variable {S : FamilyPresheaf n}

/-- The underlying family of bordisms. -/
abbrev family (σ : StructuredFamily S m k a) : BordismFamily n m k a.len := σ.1

/-- The structure on the union of its parts. -/
abbrev str (σ : StructuredFamily S m k a) := σ.2

/-- Reindexing of families with a structure. -/
noncomputable def reindex (σ : StructuredFamily S m k b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) : StructuredFamily S m' k' a :=
  ⟨σ.family.reindex φ g f, S.pull (σ.family.isOpenPullback_reindex φ g f) σ.str⟩

theorem mk_pull_eq {σ σ' : BordismFamily n m k a.len} {f : a ⟶ b} {T : Set (Point n b.len)}
    (e : σ = σ') (h : IsOpenPullback f σ.total T) (h' : IsOpenPullback f σ'.total T)
    (x : S.Str b T) :
    (⟨σ, S.pull h x⟩ : StructuredFamily S m k a) = ⟨σ', S.pull h' x⟩ := by
  subst e; rfl

theorem reindex_id (σ : StructuredFamily S m k a) :
    σ.reindex some (fun _ ↦ OrderHom.id) (𝟙 a) = σ :=
  (mk_pull_eq σ.family.reindex_id _ (IsOpenPullback.refl _) σ.str).trans
    (by rw [S.pull_refl])

theorem reindex_reindex {m'' : ℕ} {k'' : Fin n → ℕ} (σ : StructuredFamily S m k b)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (φ' : Fin m' → Option (Fin m'')) (g' : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1))
    (f' : c ⟶ a) :
    (σ.reindex φ g f).reindex φ' g' f' =
      σ.reindex (fun β ↦ (φ β).bind φ') (fun i ↦ (g i).comp (g' i)) (f' ≫ f) := by
  have h := σ.family.isOpenPullback_reindex φ g f
  have h' := (σ.family.reindex φ g f).isOpenPullback_reindex φ' g' f'
  refine Eq.trans ?_ (mk_pull_eq (σ.family.reindex_reindex φ g f φ' g' f') (h.comp h') _ σ.str)
  exact congrArg (Sigma.mk _) (S.pull_comp h h' σ.str)

end StructuredFamily

/-- The Gamma-space of bordisms with a kind of structure `S`: an `l`-simplex at the level
`(⟨m⟩, [k₁], …, [kₙ])` is a family of bordisms in `m` disjoint labelled parts together with an
element of `S` on their union, and the structure maps reindex the family and restrict that
element. Framed bordisms and bordisms with a tangential structure are of this form. -/
noncomputable def StructuredFamily.gammaSpace {n : ℕ} (S : FamilyPresheaf n) : GammaSpace n where
  obj A :=
    { obj := fun L ↦ StructuredFamily S A.1.card (fun i ↦ (A.2.unop i).len) L.unop
      map := fun f ↦ ↾fun σ ↦ σ.reindex some (fun _ ↦ OrderHom.id) f.unop
      map_id := fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ σ.reindex_id
      map_comp := fun f f' ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (σ.reindex_reindex some (fun _ ↦ OrderHom.id) f.unop some
          (fun _ ↦ OrderHom.id) f'.unop).symm }
  map {A B} u :=
    { app := fun L ↦ ↾fun σ ↦ σ.reindex u.1.toFun (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        refine ((σ.reindex_reindex some (fun _ ↦ OrderHom.id) f.unop u.1.toFun
          (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)).trans ?_).trans
          (σ.reindex_reindex u.1.toFun (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _) some
            (fun _ ↦ OrderHom.id) f.unop).symm
        rw [Category.id_comp, Category.comp_id]
        congr 1
        funext β
        show u.1.toFun β = (u.1.toFun β).bind some
        cases u.1.toFun β <;> rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ σ.reindex_id)
  map_comp u v := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine Eq.trans ?_ (σ.reindex_reindex u.1.toFun (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)
      v.1.toFun (fun i ↦ (v.2.unop i).toOrderHom) (𝟙 _)).symm
    rw [Category.id_comp]
    rfl)

/-- The map to the bordism Gamma-space forgetting the structure. -/
noncomputable def StructuredFamily.forget {n : ℕ} (S : FamilyPresheaf n) :
    StructuredFamily.gammaSpace S ⟶ PBord n where
  app A := { app := fun _ ↦ ↾fun σ ↦ σ.family }

end Canon.Bordism
