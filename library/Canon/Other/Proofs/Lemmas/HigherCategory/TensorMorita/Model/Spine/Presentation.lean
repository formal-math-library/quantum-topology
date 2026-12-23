import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.UniversalExtension

/-!
# Functors between relative tensor products presented on pairs

A functor between two relative tensor products is presented by functors on the two factors and a
comparison on the products of objects which respects the balancings. A transformation of presented
functors is presented by transformations of the factors; it is then unique, exists whenever these
respect the balancings, and composes and whiskers as they do. Coherence conditions for functors out
of relative tensor products are thereby read off on the factors.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  {C' : Type u₄} [Category.{v₄} C'] [MonoidalCategory C']
  {M' : Type u₅} [Category.{v₅} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction C' M']
  {N' : Type u₆} [Category.{v₆} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction C' N']
  {P' : Type u} [Category.{v} P'] [Abelian P'] [Linear k P']
  {C'' : Type u₇} [Category.{v₇} C''] [MonoidalCategory C'']
  {M'' : Type u₈} [Category.{v₈} M''] [Preadditive M''] [Linear k M'']
  [MonoidalRightAction C'' M'']
  {N'' : Type u₉} [Category.{v₉} N''] [Preadditive N''] [Linear k N'']
  [MonoidalLeftAction C'' N'']
  {P'' : Type u} [Category.{v} P''] [Abelian P''] [Linear k P'']

/-- A right exact linear functor between the targets of two balanced functors presented by
functors of the factors. -/
structure PairPresentation (Φ : BalancedFunctor k C M N P)
    (Φ' : BalancedFunctor k C' M' N' P') where
  /-- The functor. -/
  functor : P ⥤ P'
  /-- It is right exact linear. -/
  rightExactLinear : IsRightExactLinear k functor
  /-- The functor on the first factors. -/
  fst : M ⥤ M'
  /-- The functor on the second factors. -/
  snd : N ⥤ N'
  /-- The map on the objects balanced over. -/
  scalar : C → C'
  /-- The first functor commutes with the actions. -/
  fstIso : ∀ (m : M) (c : C), fst.obj (m ⊙ᵣ c) ≅ fst.obj m ⊙ᵣ scalar c
  /-- The second functor commutes with the actions. -/
  sndIso : ∀ (c : C) (n : N), scalar c ⊙ₗ snd.obj n ≅ snd.obj (c ⊙ₗ n)
  /-- The value on a product of objects. -/
  iso : ∀ (m : M) (n : N), functor.obj ((Φ.toFunctor.obj m).obj n) ≅
    (Φ'.toFunctor.obj (fst.obj m)).obj (snd.obj n)
  /-- The value is natural in the first object. -/
  iso_naturality_left : ∀ {m m' : M} (f : m ⟶ m') (n : N),
    functor.map ((Φ.toFunctor.map f).app n) ≫ (iso m' n).hom =
      (iso m n).hom ≫ (Φ'.toFunctor.map (fst.map f)).app (snd.obj n)
  /-- The value is natural in the second object. -/
  iso_naturality_right : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
    functor.map ((Φ.toFunctor.obj m).map g) ≫ (iso m n').hom =
      (iso m n).hom ≫ (Φ'.toFunctor.obj (fst.obj m)).map (snd.map g)
  /-- The value respects the balancings. -/
  iso_balance : ∀ (m : M) (c : C) (n : N),
    functor.map (Φ.balance m c n).hom ≫ (iso m (c ⊙ₗ n)).hom =
      (iso (m ⊙ᵣ c) n).hom ≫ (Φ'.toFunctor.map (fstIso m c).hom).app (snd.obj n) ≫
        (Φ'.balance (fst.obj m) (scalar c) (snd.obj n)).hom ≫
          (Φ'.toFunctor.obj (fst.obj m)).map (sndIso c n).hom

namespace PairPresentation

variable {Φ : BalancedFunctor k C M N P} {Φ' : BalancedFunctor k C' M' N' P'}
  {Φ'' : BalancedFunctor k C'' M'' N'' P''}

/-- The identity is presented by identities. -/
def id (Φ : BalancedFunctor k C M N P) : PairPresentation Φ Φ where
  functor := 𝟭 P
  rightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  fst := 𝟭 M
  snd := 𝟭 N
  scalar c := c
  fstIso _ _ := Iso.refl _
  sndIso _ _ := Iso.refl _
  iso _ _ := Iso.refl _
  iso_naturality_left _ _ := by simp
  iso_naturality_right _ _ _ _ := by simp
  iso_balance _ _ _ := by simp

/-- Presented functors compose, the first applied first. -/
def comp (S : PairPresentation Φ Φ') (T : PairPresentation Φ' Φ'') : PairPresentation Φ Φ'' where
  functor := S.functor ⋙ T.functor
  rightExactLinear := by
    obtain ⟨_, _, _⟩ := S.rightExactLinear
    obtain ⟨_, _, _⟩ := T.rightExactLinear
    exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits _ _⟩
  fst := S.fst ⋙ T.fst
  snd := S.snd ⋙ T.snd
  scalar c := T.scalar (S.scalar c)
  fstIso m c := T.fst.mapIso (S.fstIso m c) ≪≫ T.fstIso (S.fst.obj m) (S.scalar c)
  sndIso c n := T.sndIso (S.scalar c) (S.snd.obj n) ≪≫ T.snd.mapIso (S.sndIso c n)
  iso m n := T.functor.mapIso (S.iso m n) ≪≫ T.iso (S.fst.obj m) (S.snd.obj n)
  iso_naturality_left f n := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← T.functor.map_comp_assoc, S.iso_naturality_left, T.functor.map_comp_assoc,
      T.iso_naturality_left]
  iso_naturality_right m _ _ g := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [← T.functor.map_comp_assoc, S.iso_naturality_right, T.functor.map_comp_assoc,
      T.iso_naturality_right]
  iso_balance m c n := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← T.functor.map_comp_assoc, S.iso_balance]
    simp only [Functor.map_comp, Category.assoc]
    rw [T.iso_naturality_right, reassoc_of% (T.iso_balance (S.fst.obj m) (S.scalar c) _),
      reassoc_of% (T.iso_naturality_left (S.fstIso m c).hom _)]

variable {S T U : PairPresentation Φ Φ'}

/-- A transformation of presented functors is presented by families on the two factors if it is
given by them on every product of objects. -/
def IsPresented (S T : PairPresentation Φ Φ') (η : S.functor ⟶ T.functor)
    (a : ∀ m, S.fst.obj m ⟶ T.fst.obj m) (b : ∀ n, S.snd.obj n ⟶ T.snd.obj n) : Prop :=
  ∀ m n, η.app ((Φ.toFunctor.obj m).obj n) ≫ (T.iso m n).hom =
    (S.iso m n).hom ≫ (Φ'.toFunctor.map (a m)).app (S.snd.obj n) ≫
      (Φ'.toFunctor.obj (T.fst.obj m)).map (b n)

/-- Composites of presented transformations are presented by the composites. -/
theorem IsPresented.comp {η : S.functor ⟶ T.functor} {θ : T.functor ⟶ U.functor}
    {a : ∀ m, S.fst.obj m ⟶ T.fst.obj m} {b : ∀ n, S.snd.obj n ⟶ T.snd.obj n}
    {a' : ∀ m, T.fst.obj m ⟶ U.fst.obj m} {b' : ∀ n, T.snd.obj n ⟶ U.snd.obj n}
    (h : IsPresented S T η a b) (h' : IsPresented T U θ a' b') :
    IsPresented S U (η ≫ θ) (fun m ↦ a m ≫ a' m) fun n ↦ b n ≫ b' n := fun m n ↦ by
  simp only [NatTrans.comp_app, Category.assoc, h' m n, reassoc_of% (h m n), Functor.map_comp]
  rw [← Category.assoc ((Φ'.toFunctor.obj (T.fst.obj m)).map (b n)),
    (Φ'.toFunctor.map (a' m)).naturality (b n)]
  simp

/-- A presented transformation followed by a presented functor. -/
theorem IsPresented.whiskerRight {η : S.functor ⟶ T.functor}
    {a : ∀ m, S.fst.obj m ⟶ T.fst.obj m} {b : ∀ n, S.snd.obj n ⟶ T.snd.obj n}
    (h : IsPresented S T η a b) (R : PairPresentation Φ' Φ'') :
    IsPresented (S.comp R) (T.comp R) (Functor.whiskerRight η R.functor)
      (fun m ↦ R.fst.map (a m)) fun n ↦ R.snd.map (b n) := fun m n ↦ by
  change R.functor.map (η.app _) ≫ R.functor.map (T.iso m n).hom ≫ (R.iso _ _).hom =
    (R.functor.map (S.iso m n).hom ≫ (R.iso _ _).hom) ≫ _
  rw [← R.functor.map_comp_assoc, h m n]
  simp only [Functor.map_comp, Category.assoc]
  rw [R.iso_naturality_right, reassoc_of% (R.iso_naturality_left (a m) _)]
  exact (Category.assoc _ _ _).symm

/-- A presented functor followed by a presented transformation. -/
theorem IsPresented.whiskerLeft {S T : PairPresentation Φ' Φ''} {η : S.functor ⟶ T.functor}
    {a : ∀ m, S.fst.obj m ⟶ T.fst.obj m} {b : ∀ n, S.snd.obj n ⟶ T.snd.obj n}
    (h : IsPresented S T η a b) (R : PairPresentation Φ Φ') :
    IsPresented (R.comp S) (R.comp T) (Functor.whiskerLeft R.functor η)
      (fun m ↦ a (R.fst.obj m)) fun n ↦ b (R.snd.obj n) := fun m n ↦ by
  change η.app _ ≫ T.functor.map (R.iso m n).hom ≫ (T.iso _ _).hom =
    (S.functor.map (R.iso m n).hom ≫ (S.iso _ _).hom) ≫ _
  rw [← η.naturality_assoc, h (R.fst.obj m) (R.snd.obj n)]
  exact (Category.assoc _ _ _).symm

section Associativity

variable {C₃ : Type u₇} [Category.{v₇} C₃] [MonoidalCategory C₃]
  {M₃ : Type u₈} [Category.{v₈} M₃] [Preadditive M₃] [Linear k M₃] [MonoidalRightAction C₃ M₃]
  {N₃ : Type u₉} [Category.{v₉} N₃] [Preadditive N₃] [Linear k N₃] [MonoidalLeftAction C₃ N₃]
  {P₃ : Type u} [Category.{v} P₃] [Abelian P₃] [Linear k P₃]
  {Φ₃ : BalancedFunctor k C₃ M₃ N₃ P₃}
  (S : PairPresentation Φ Φ') (R : PairPresentation Φ' Φ'') (Q : PairPresentation Φ'' Φ₃)

/-- Composition of presented functors is associative, presented by identities. -/
theorem isPresented_associator :
    IsPresented ((S.comp R).comp Q) (S.comp (R.comp Q))
      (Functor.associator S.functor R.functor Q.functor).hom (fun _ ↦ 𝟙 _) fun _ ↦ 𝟙 _ :=
  fun m n ↦ by
    simp [comp]

/-- The inverse of the associativity of composition is presented by identities. -/
theorem isPresented_associator_inv :
    IsPresented (S.comp (R.comp Q)) ((S.comp R).comp Q)
      (Functor.associator S.functor R.functor Q.functor).inv (fun _ ↦ 𝟙 _) fun _ ↦ 𝟙 _ :=
  fun m n ↦ by
    simp [comp]

/-- The identity is a unit on the left, presented by identities. -/
theorem isPresented_leftUnitor :
    IsPresented ((id Φ).comp S) S (Functor.leftUnitor S.functor).hom (fun _ ↦ 𝟙 _) fun _ ↦ 𝟙 _ :=
  fun m n ↦ by
    simp [comp, id]

/-- The identity is a unit on the right, presented by identities. -/
theorem isPresented_rightUnitor :
    IsPresented (S.comp (id Φ')) S (Functor.rightUnitor S.functor).hom (fun _ ↦ 𝟙 _) fun _ ↦ 𝟙 _ :=
  fun m n ↦ by
    simp [comp, id]

end Associativity

variable (hΦ : Φ.IsRelativeTensor)

include hΦ

/-- A presented transformation is known by its presentation. -/
theorem IsPresented.unique {η θ : S.functor ⟶ T.functor}
    {a a' : ∀ m, S.fst.obj m ⟶ T.fst.obj m} {b b' : ∀ n, S.snd.obj n ⟶ T.snd.obj n}
    (h : IsPresented S T η a b) (h' : IsPresented S T θ a' b') (ha : ∀ m, a m = a' m)
    (hb : ∀ n, b n = b' n) : η = θ :=
  hΦ.natTrans_ext S.rightExactLinear T.rightExactLinear fun m n ↦ by
    rw [← cancel_mono (T.iso m n).hom, h m n, h' m n, ha, hb]

/-- Families on the factors which are natural and respect the balancings present a
transformation. -/
theorem exists_isPresented (a : ∀ m, S.fst.obj m ⟶ T.fst.obj m)
    (b : ∀ n, S.snd.obj n ⟶ T.snd.obj n) (z : ∀ c, S.scalar c ⟶ T.scalar c)
    (ha : ∀ {m m' : M} (f : m ⟶ m'), S.fst.map f ≫ a m' = a m ≫ T.fst.map f)
    (hb : ∀ {n n' : N} (g : n ⟶ n'), S.snd.map g ≫ b n' = b n ≫ T.snd.map g)
    (ha' : ∀ m c, a (m ⊙ᵣ c) ≫ (T.fstIso m c).hom =
      (S.fstIso m c).hom ≫ a m ⊵ᵣ S.scalar c ≫ T.fst.obj m ⊴ᵣ z c)
    (hb' : ∀ c n, (S.sndIso c n).hom ≫ b (c ⊙ₗ n) =
      z c ⊵ₗ S.snd.obj n ≫ T.scalar c ⊴ₗ b n ≫ (T.sndIso c n).hom) :
    ∃ η : S.functor ⟶ T.functor, IsPresented S T η a b := by
  let φ m n : S.functor.obj ((Φ.toFunctor.obj m).obj n) ⟶
      T.functor.obj ((Φ.toFunctor.obj m).obj n) :=
    (S.iso m n).hom ≫ (Φ'.toFunctor.map (a m)).app (S.snd.obj n) ≫
      (Φ'.toFunctor.obj (T.fst.obj m)).map (b n) ≫ (T.iso m n).inv
  have hφ : ∀ m n, φ m n ≫ (T.iso m n).hom = (S.iso m n).hom ≫
      (Φ'.toFunctor.map (a m)).app (S.snd.obj n) ≫
        (Φ'.toFunctor.obj (T.fst.obj m)).map (b n) := fun m n ↦ by simp [φ]
  obtain ⟨η, hη⟩ := hΦ.exists_natTrans S.rightExactLinear T.rightExactLinear φ
    (fun {m m'} f n ↦ by
      rw [← cancel_mono (T.iso m' n).hom, Category.assoc, hφ, Category.assoc,
        T.iso_naturality_left, reassoc_of% (hφ m n), reassoc_of% (S.iso_naturality_left f n),
        ← NatTrans.comp_app_assoc, ← Functor.map_comp, ha f, Functor.map_comp,
        NatTrans.comp_app_assoc]
      exact congrArg (fun t ↦ _ ≫ _ ≫ t) ((Φ'.toFunctor.map (T.fst.map f)).naturality (b n)).symm)
    (fun m {n n'} g ↦ by
      rw [← cancel_mono (T.iso m n').hom, Category.assoc, hφ, Category.assoc,
        T.iso_naturality_right, reassoc_of% (hφ m n), reassoc_of% (S.iso_naturality_right m g),
        (Φ'.toFunctor.map (a m)).naturality_assoc, ← Functor.map_comp, hb g, Functor.map_comp])
    (fun m c n ↦ by
      rw [← cancel_mono (T.iso m (c ⊙ₗ n)).hom, Category.assoc, hφ, Category.assoc,
        T.iso_balance, reassoc_of% (hφ (m ⊙ᵣ c) n), reassoc_of% (S.iso_balance m c n),
        (Φ'.toFunctor.map (a m)).naturality_assoc, ← Functor.map_comp, hb' c n,
        Functor.map_comp, Functor.map_comp,
        ← reassoc_of% (Φ'.balance_naturality_left (a m) (S.scalar c) (S.snd.obj n)),
        ← reassoc_of% (Φ'.balance_naturality_middle (T.fst.obj m) (z c) (S.snd.obj n)),
        ← reassoc_of% (Φ'.balance_naturality_right (T.fst.obj m) (T.scalar c) (b n)),
        ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp, Category.assoc, ← ha', Functor.map_comp, NatTrans.comp_app_assoc,
        (Φ'.toFunctor.map (T.fstIso m c).hom).naturality_assoc])
  exact ⟨η, fun m n ↦ by rw [hη, hφ]⟩

/-- Isomorphisms of the factors present an isomorphism. -/
theorem exists_isPresented_iso (a : ∀ m, S.fst.obj m ≅ T.fst.obj m)
    (b : ∀ n, S.snd.obj n ≅ T.snd.obj n) (z : ∀ c, S.scalar c ⟶ T.scalar c)
    (ha : ∀ {m m' : M} (f : m ⟶ m'), S.fst.map f ≫ (a m').hom = (a m).hom ≫ T.fst.map f)
    (hb : ∀ {n n' : N} (g : n ⟶ n'), S.snd.map g ≫ (b n').hom = (b n).hom ≫ T.snd.map g)
    (ha' : ∀ m c, (a (m ⊙ᵣ c)).hom ≫ (T.fstIso m c).hom =
      (S.fstIso m c).hom ≫ (a m).hom ⊵ᵣ S.scalar c ≫ T.fst.obj m ⊴ᵣ z c)
    (hb' : ∀ c n, (S.sndIso c n).hom ≫ (b (c ⊙ₗ n)).hom =
      z c ⊵ₗ S.snd.obj n ≫ T.scalar c ⊴ₗ (b n).hom ≫ (T.sndIso c n).hom) :
    ∃ e : S.functor ≅ T.functor,
      IsPresented S T e.hom (fun m ↦ (a m).hom) fun n ↦ (b n).hom := by
  obtain ⟨η, hη⟩ := exists_isPresented hΦ (fun m ↦ (a m).hom) (fun n ↦ (b n).hom) z ha hb ha' hb'
  obtain ⟨e, he⟩ := hΦ.exists_natIso S.rightExactLinear T.rightExactLinear
    (fun m n ↦ η.app ((Φ.toFunctor.obj m).obj n))
    (fun f n ↦ η.naturality _) (fun m _ _ g ↦ η.naturality _) (fun m c n ↦ η.naturality _)
    fun m n ↦ by
      have : IsIso (η.app ((Φ.toFunctor.obj m).obj n) ≫ (T.iso m n).hom) := by
        rw [hη m n]; infer_instance
      exact IsIso.of_isIso_comp_right _ (T.iso m n).hom
  exact ⟨e, fun m n ↦ by rw [he m n, hη m n]⟩

end PairPresentation

end Canon
