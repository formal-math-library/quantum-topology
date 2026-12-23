import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Bifunctor
import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Functor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Modules

/-!
# Existence of relative Deligne products

For a finite rigid category `C` with finite right and left module categories `M` and `N`, the
finitely generated modules over the endomorphisms of a pair of projective generators, in the
category of balanced pairs, are a relative tensor product of `M` and `N` over `C`.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.2.17.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped ModuleCat

namespace Canon

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- A projective object reached jointly epimorphically by finitely many morphisms out of one
object is a retract of a sum of copies of it. -/
theorem exists_sum_comp_eq_id {E : Type u₂} [Category.{v₂} E] [Abelian E] {u z : E} [Projective z]
    {n : ℕ} (s : Fin n → (u ⟶ z))
    (hs : ∀ {Z : E} (f g : z ⟶ Z), (∀ i, s i ≫ f = s i ≫ g) → f = g) :
    ∃ p : Fin n → (z ⟶ u), ∑ i, p i ≫ s i = 𝟙 z := by
  have := Abelian.hasFiniteBiproducts (C := E)
  let e : (⨁ fun _ : Fin n ↦ u) ⟶ z := biproduct.desc s
  have : Epi e := ⟨fun f g h ↦ hs f g fun i ↦ by
    simpa [e] using congrArg (biproduct.ι (fun _ : Fin n ↦ u) i ≫ ·) h⟩
  refine ⟨fun i ↦ Projective.factorThru (𝟙 z) e ≫ biproduct.π _ i, ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  rw [← biproduct.desc_eq]
  exact Projective.factorThru_comp _ _

namespace BalancedFunctor

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L]
  {F G : BalancedFunctor k C M N L}

/-- An isomorphism of the underlying bifunctors that commutes with the balancings is an
isomorphism of balanced functors. -/
def isoOfComm (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ m c n, (F.balance m c n).hom ≫ (e.hom.app m).app (c ⊙ₗ n) =
      (e.hom.app (m ⊙ᵣ c)).app n ≫ (G.balance m c n).hom) : F ≅ G where
  hom := { toNatTrans := e.hom, comm := h }
  inv :=
    { toNatTrans := e.inv
      comm := fun m c n ↦ by
        rw [← cancel_mono ((e.hom.app m).app (c ⊙ₗ n)), Category.assoc, Category.assoc, h,
          ← NatTrans.comp_app, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app,
          NatTrans.id_app, Category.comp_id, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app,
          Iso.inv_hom_id, NatTrans.id_app, NatTrans.id_app, Category.id_comp] }
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

end BalancedFunctor

namespace BalancedPair

section Natural

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
  {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L]
  (S T : BalancedPair k C M N ⥤ L) [S.Additive] [T.Additive] [S.Linear k] [T.Linear k]
  (t : ∀ y, S.obj y ⟶ T.obj y)

/-- A family that commutes with pairs and with balancings is natural on all balanced pairs. -/
theorem natural_of_balance
    (hpair : ∀ {y z : BalancedPair k C M N} (f : y.fst ⟶ z.fst) (g : y.snd ⟶ z.snd),
      S.map (pair f g) ≫ t z = t y ≫ T.map (pair f g))
    (hbal : ∀ m c n, S.map (balanceHom k m c n) ≫ t _ = t _ ≫ T.map (balanceHom k m c n))
    {y z : BalancedPair k C M N} (a : y ⟶ z) : S.map a ≫ t z = t y ≫ T.map a := by
  induction a using induction with
  | zero => simp
  | add a b ha hb =>
    simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  | mk c f g r =>
    simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
    congr 1
    rw [homMk_eq_comp, S.map_comp, S.map_comp, T.map_comp, T.map_comp, Category.assoc,
      Category.assoc, hpair, reassoc_of% hbal, reassoc_of% hpair]

variable (x : BalancedPair k C M N)

omit [Linear k L] [S.Linear k] [T.Linear k] in
/-- A family that commutes with pairs, and with the morphisms from `y` into one pair, commutes with
all morphisms from `y` into a retract of a sum of copies of that pair. -/
theorem natural_of_retract
    (hpair : ∀ {y z : BalancedPair k C M N} (f : y.fst ⟶ z.fst) (g : y.snd ⟶ z.snd),
      S.map (pair f g) ≫ t z = t y ≫ T.map (pair f g))
    {y z : BalancedPair k C M N}
    (hz : ∃ (n : ℕ) (p : Fin n → (z ⟶ x)) (f : Fin n → (x.fst ⟶ z.fst))
      (g : Fin n → (x.snd ⟶ z.snd)), ∑ i, p i ≫ pair (f i) (g i) = 𝟙 z)
    (hyp : ∀ p : y ⟶ x, S.map p ≫ t x = t y ≫ T.map p) (a : y ⟶ z) :
    S.map a ≫ t z = t y ≫ T.map a := by
  obtain ⟨n, p, f, g, hsum⟩ := hz
  calc S.map a ≫ t z = S.map (∑ i, (a ≫ p i) ≫ pair (f i) (g i)) ≫ t z := by
        simp only [Category.assoc, ← Preadditive.comp_sum, hsum, Category.comp_id]
    _ = t y ≫ T.map (∑ i, (a ≫ p i) ≫ pair (f i) (g i)) := by
        simp only [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [S.map_comp, T.map_comp, Category.assoc, hpair, reassoc_of% hyp (a ≫ p i)]
    _ = t y ≫ T.map a := by
        simp only [Category.assoc, ← Preadditive.comp_sum, hsum, Category.comp_id]

end Natural

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [IsFiniteCategory k C] [RigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
  [IsLocallyFinite k M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

omit [IsLocallyFinite k M] [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]
  [IsFiniteCategory k C] in
/-- A linear functor on balanced pairs that is right exact in each half gives a balanced functor. -/
noncomputable def toBalanced {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L]
    (F : BalancedPair k C M N ⥤ L)
    (h₁ : ∀ m, IsRightExactLinear k ((pairing k C M N).obj m ⋙ F))
    (h₂ : ∀ n, IsRightExactLinear k ((pairing k C M N).flip.obj n ⋙ F)) :
    BalancedFunctor k C M N L where
  toFunctor := pairing k C M N ⋙ (Functor.whiskeringRight N _ _).obj F
  rightExactLinear_left := h₁
  rightExactLinear_right := h₂
  balance m c n := F.mapIso (balanceIso k m c n)
  balance_naturality_left f c n := by
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    exact congrArg _ (balanceHom_naturality_left f c n)
  balance_naturality_middle m _ _ g n := by
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    exact congrArg _ (balanceHom_naturality_middle m g n)
  balance_naturality_right m c _ _ h := by
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    exact congrArg _ (balanceHom_naturality_right m c h)
  pentagon m c c' n := by
    refine (F.map_comp _ _).symm.trans ?_
    refine (congrArg _ (balanceHom_pentagon m c c' n)).trans ?_
    exact (F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _))
  triangle m n := by
    refine (F.map_comp _ _).symm.trans ?_
    exact congrArg _ (balanceHom_triangle m n)

variable (x : BalancedPair k C M N) [Projective x.fst] [Projective x.snd]

/-- The universal balanced functor into modules over the endomorphisms of a pair. -/
noncomputable def toModulesBalanced :
    BalancedFunctor k C M N (FGModuleCat.{w} (EndAlgebra x)) :=
  toBalanced (toModules x)
    (fun m ↦ by
      let G := (pairing k C M N).obj m ⋙ toModules x
      have : G.Additive := inferInstanceAs ((pairing k C M N).obj m ⋙ toModules x).Additive
      refine ⟨this, inferInstanceAs (((pairing k C M N).obj m ⋙ toModules x).Linear k), ?_⟩
      refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi G).2 fun S hS ↦ ?_
      have := hS.epi_g
      exact ⟨toModules_exact x (sndMap m S.f) (sndMap m S.g) (S.map G).zero
          fun e he ↦ sndMap_exact m S hS.exact e he,
        toModules_epi x (sndMap m S.g) fun a ↦ sndMap_surjective m S.g a⟩)
    fun n ↦ by
      let G := (pairing k C M N).flip.obj n ⋙ toModules x
      have : G.Additive := inferInstanceAs ((pairing k C M N).flip.obj n ⋙ toModules x).Additive
      refine ⟨this, inferInstanceAs (((pairing k C M N).flip.obj n ⋙ toModules x).Linear k), ?_⟩
      refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi G).2 fun S hS ↦ ?_
      have := hS.epi_g
      exact ⟨toModules_exact x (fstMap S.f n) (fstMap S.g n) (S.map G).zero
          fun e he ↦ fstMap_exact S hS.exact n e he,
        toModules_epi x (fstMap S.g n) fun a ↦ fstMap_surjective S.g n a⟩

omit [RigidCategory C] [Projective x.snd] in
/-- An endomorphism of the generator comes from an endomorphism of the pair. -/
theorem toModules_map_toHom (r : generator x ⟶ generator x) :
    (toModules x).map (HomModule.toHom (r.hom.hom (generatorOne x))) = r :=
  generator_hom_ext x (HomModule.toHom.injective ((HomModule.toHom_map _ (generatorOne x)).trans
    ((congrArg (· ≫ _) (LinearEquiv.apply_symm_apply HomModule.toHom (𝟙 x))).trans
      (Category.id_comp _))))

omit [RigidCategory C] [Projective x.snd] in
/-- The value at the identity of the map given by an endomorphism is that endomorphism. -/
theorem toHom_toModules_map (a : x ⟶ x) :
    HomModule.toHom (((toModules x).map a).hom.hom (generatorOne x)) = a :=
  (HomModule.toHom_map a (generatorOne x)).trans
    ((congrArg (· ≫ a) (LinearEquiv.apply_symm_apply HomModule.toHom (𝟙 x))).trans
      (Category.id_comp a))

variable
  (hU : ∀ m : M, ∃ (n : ℕ) (s : Fin n → (x.fst ⟶ m)), ∀ {Z : M} (f g : m ⟶ Z),
    (∀ i, s i ≫ f = s i ≫ g) → f = g)
  (hV : ∀ y : N, ∃ (n : ℕ) (s : Fin n → (x.snd ⟶ y)), ∀ {Z : N} (f g : y ⟶ Z),
    (∀ i, s i ≫ f = s i ≫ g) → f = g)

omit [Abelian C] [Linear k C] [IsFiniteCategory k C] [RigidCategory C] [IsLocallyFinite k M]
    [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]
  [Projective x.fst] [Projective x.snd] in
include hU hV in
/-- A pair with projective halves is a retract of a sum of copies of a pair of generators. -/
theorem exists_retract (y : BalancedPair k C M N) [Projective y.fst] [Projective y.snd] :
    ∃ (n : ℕ) (p : Fin n → (y ⟶ x)) (f : Fin n → (x.fst ⟶ y.fst))
      (g : Fin n → (x.snd ⟶ y.snd)), ∑ i, p i ≫ pair (f i) (g i) = 𝟙 y := by
  obtain ⟨a, s, hs⟩ := hU y.fst
  obtain ⟨b, t, ht⟩ := hV y.snd
  obtain ⟨p, hp⟩ := exists_sum_comp_eq_id s hs
  obtain ⟨q, hq⟩ := exists_sum_comp_eq_id t ht
  let e := (finProdFinEquiv (m := a) (n := b)).symm
  refine ⟨a * b, fun i ↦ pair (p (e i).1) (q (e i).2), fun i ↦ s (e i).1, fun i ↦ t (e i).2, ?_⟩
  simp only [pair_comp_pair]
  rw [id_def, ← hp, ← hq]
  let Φ : (y.fst ⟶ y.fst) →ₗ[k] (y.snd ⟶ y.snd) →ₗ[k] (y ⟶ y) :=
    LinearMap.mk₂ k (fun f g ↦ pair f g) pair_add_left pair_smul_left pair_add_right
      fun r f g ↦ pair_smul_right r f g
  change _ = Φ (∑ i, p i ≫ s i) (∑ j, q j ≫ t j)
  rw [LinearMap.map_sum₂]
  simp only [map_sum]
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ Φ (p i ≫ s i) (q j ≫ t j))]
  exact Fintype.sum_equiv e _ _ fun i ↦ rfl

include hU hV in
/-- Modules over the endomorphisms of a pair of projective generators are the relative tensor
product. -/
theorem isRelativeTensor_toModulesBalanced :
    (toModulesBalanced x).IsRelativeTensor := by
  intro L _ _ _
  let Φ := toModules x
  let B := toModulesBalanced x
  have hgen := generator_jointly_epi x
  have : (B.postcomp L).Faithful :=
    { map_injective := fun {G H} η θ h ↦ by
        obtain ⟨_, _, _⟩ := G.property
        exact ObjectProperty.hom_ext _ (natTrans_ext_of_generator hgen
          (congr_app (congr_app (congrArg BalancedTransformation.toNatTrans h) x.fst) x.snd)) }
  have : (B.postcomp L).Full :=
    { map_surjective := fun {G H} θ ↦ by
        obtain ⟨_, _, _⟩ := G.property
        obtain ⟨_, _, _⟩ := H.property
        let t : ∀ y, (Φ ⋙ G.obj).obj y ⟶ (Φ ⋙ H.obj).obj y :=
          fun y ↦ (θ.toNatTrans.app y.fst).app y.snd
        have hp : ∀ {y z : BalancedPair k C M N} (f : y.fst ⟶ z.fst) (g : y.snd ⟶ z.snd),
            (Φ ⋙ G.obj).map (pair f g) ≫ t z = t y ≫ (Φ ⋙ H.obj).map (pair f g) := by
          intro y z f g
          have e : (pair f g : y ⟶ z) = (pair f (𝟙 y.snd) : y ⟶ ⟨z.fst, y.snd⟩) ≫
              (pair (𝟙 z.fst) g : (⟨z.fst, y.snd⟩ : BalancedPair k C M N) ⟶ z) := by
            rw [pair_comp_pair, Category.comp_id, Category.id_comp]
          rw [e, (Φ ⋙ G.obj).map_comp, (Φ ⋙ H.obj).map_comp, Category.assoc]
          exact (congrArg (_ ≫ ·) ((θ.toNatTrans.app z.fst).naturality g)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
              (congr_app (θ.toNatTrans.naturality f) y.snd)).trans (Category.assoc _ _ _)))
        obtain ⟨η, hη⟩ := exists_natTrans_of_projective_generator (S := G.obj) (T := H.obj) hgen
          (t x) fun r ↦ by
            rw [← toModules_map_toHom x r]
            exact natural_of_balance (Φ ⋙ G.obj) (Φ ⋙ H.obj) t hp
              (fun m c n ↦ θ.comm m c n) _
        refine ⟨ObjectProperty.homMk η, BalancedFunctor.hom_ext ?_⟩
        exact bifunctor_natTrans_ext (B.postcompObj G).rightExactLinear_left
          (B.postcompObj G).rightExactLinear_right hU hV hη }
  have : (B.postcomp L).EssSurj :=
    { mem_essImage := fun F ↦ by
        let E := extend F
        have hsmul : ∀ (c : k) (h : HomModule x x),
            HomModule.toHom (algebraMap k (EndAlgebra x) c • h) = c • HomModule.toHom h :=
          fun c h ↦ by rw [algebraMap_smul, map_smul]
        let φ : (generator x ⟶ generator x) →ₗ[k] (E.obj x ⟶ E.obj x) :=
          { toFun := fun r ↦ E.map (HomModule.toHom (r.hom.hom (generatorOne x)))
            map_add' := fun r r' ↦
              (congrArg E.map (map_add (HomModule.toHom (x := x) (y := x))
                (r.hom.hom (generatorOne x)) (r'.hom.hom (generatorOne x)))).trans E.map_add
            map_smul' := fun c r ↦
              (congrArg E.map (hsmul c (r.hom.hom (generatorOne x)))).trans (E.map_smul _ _) }
        have hφ : ∀ a : x ⟶ x, φ ((toModules x).map a) = E.map a :=
          fun a ↦ congrArg E.map (toHom_toModules_map x a)
        have hmul : ∀ r r', φ (r ≫ r') = φ r ≫ φ r' := fun r r' ↦ by
          rw [← toModules_map_toHom x r, ← toModules_map_toHom x r', ← Functor.map_comp,
            hφ, hφ, hφ, E.map_comp]
        have hone : φ (𝟙 (generator x)) = 𝟙 _ := by
          rw [← (toModules x).map_id, hφ, E.map_id]
        obtain ⟨G, i, hG, hi⟩ := exists_functor_of_projective_generator hgen φ hmul hone
        let B' := B.postcompObj (⟨G, hG⟩ : RightExactLinearFunctor k _ L)
        obtain ⟨_, _, _⟩ := hG
        have hx : ∀ a : x ⟶ x, G.map (Φ.map a) ≫ i.hom = i.hom ≫ E.map a := fun a ↦ by
          rw [hi, hφ]
        obtain ⟨e, he⟩ := exists_bifunctor_natIso (T := F.toFunctor) B'.rightExactLinear_left
          B'.rightExactLinear_right hU hV F.rightExactLinear_left F.rightExactLinear_right i
          (fun f ↦ (hx (pair f (𝟙 x.snd))).trans (congrArg (i.hom ≫ ·)
            ((extendMap_pair F f (𝟙 x.snd)).trans
              (by rw [CategoryTheory.Functor.map_id, Category.comp_id]))))
          (fun g ↦ (hx (pair (𝟙 x.fst) g)).trans (congrArg (i.hom ≫ ·)
            ((extendMap_pair F (𝟙 x.fst) g).trans
              (by rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]))))
        let t : ∀ y, (Φ ⋙ G).obj y ⟶ E.obj y := fun y ↦ (e.hom.app y.fst).app y.snd
        have hp : ∀ {y z : BalancedPair k C M N} (f : y.fst ⟶ z.fst) (g : y.snd ⟶ z.snd),
            (Φ ⋙ G).map (pair f g) ≫ t z = t y ≫ E.map (pair f g) := by
          intro y z f g
          have e' : (pair f g : y ⟶ z) = (pair f (𝟙 y.snd) : y ⟶ ⟨z.fst, y.snd⟩) ≫
              (pair (𝟙 z.fst) g : (⟨z.fst, y.snd⟩ : BalancedPair k C M N) ⟶ z) := by
            rw [pair_comp_pair, Category.comp_id, Category.id_comp]
          have hE : E.map (pair f g) =
              (F.toFunctor.map f).app y.snd ≫ (F.toFunctor.obj z.fst).map g :=
            extendMap_pair F f g
          rw [hE, e', (Φ ⋙ G).map_comp, Category.assoc]
          exact (congrArg (_ ≫ ·) ((e.hom.app z.fst).naturality g)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
              (congr_app (e.hom.naturality f) y.snd)).trans (Category.assoc _ _ _)))
        have hself : ∀ a : x ⟶ x, (Φ ⋙ G).map a ≫ t x = t x ≫ E.map a := fun a ↦ by
          change G.map (Φ.map a) ≫ (e.hom.app x.fst).app x.snd = _
          exact (congrArg (G.map (Φ.map a) ≫ ·) he).trans
            ((hx a).trans (congrArg (· ≫ E.map a) he.symm))
        have key : ∀ {y z : BalancedPair k C M N}, Projective y.fst → Projective y.snd →
            Projective z.fst → Projective z.snd →
              ∀ a : y ⟶ z, (Φ ⋙ G).map a ≫ t z = t y ≫ E.map a := by
          intro y z hy₁ hy₂ hz₁ hz₂ a
          refine natural_of_retract (Φ ⋙ G) E t x hp (exists_retract x hU hV z) (fun p ↦ ?_) a
          obtain ⟨n, q, f, g, hsum⟩ := exists_retract x hU hV y
          calc (Φ ⋙ G).map p ≫ t x
              = (Φ ⋙ G).map (∑ j, q j ≫ (pair (f j) (g j) ≫ p)) ≫ t x := by
                simp only [← Category.assoc, ← Preadditive.sum_comp, hsum, Category.id_comp]
            _ = ∑ j, (Φ ⋙ G).map (q j) ≫ (Φ ⋙ G).map (pair (f j) (g j) ≫ p) ≫ t x := by
                simp only [Functor.map_sum, Preadditive.sum_comp, Functor.map_comp,
                  Category.assoc]
            _ = ∑ j, (Φ ⋙ G).map (q j) ≫ t x ≫ E.map (pair (f j) (g j) ≫ p) := by
                simp only [hself]
            _ = (Φ ⋙ G).map (∑ j, q j ≫ pair (f j) (g j)) ≫ t y ≫ E.map p := by
                simp only [Functor.map_sum, Preadditive.sum_comp, Functor.map_comp,
                  Category.assoc]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ E.map p) (hp (y := x) (z := y) (f j) (g j)).symm).trans
                    (Category.assoc _ _ _)))
            _ = t y ≫ E.map p := by
                rw [hsum, CategoryTheory.Functor.map_id, Category.id_comp]
        refine ⟨⟨G, ⟨inferInstance, inferInstance, inferInstance⟩⟩,
          ⟨BalancedFunctor.isoOfComm e fun m c n ↦ ?_⟩⟩
        let b (m : M) (n : N) := (B'.balance m c n).hom ≫ (e.hom.app m).app (c ⊙ₗ n)
        let b' (m : M) (n : N) := (e.hom.app (m ⊙ᵣ c)).app n ≫ (F.balance m c n).hom
        have hn : ∀ (m : M) {n n' : N} (g : n ⟶ n'), (B'.toFunctor.obj (m ⊙ᵣ c)).map g ≫ b m n' =
            b m n ≫ (F.toFunctor.obj m).map (c ⊴ₗ g) := fun m n n' g ↦ by
          simp only [b, reassoc_of% B'.balance_naturality_right, NatTrans.naturality,
            Category.assoc]
        have hn' : ∀ (m : M) {n n' : N} (g : n ⟶ n'), (B'.toFunctor.obj (m ⊙ᵣ c)).map g ≫ b' m n' =
            b' m n ≫ (F.toFunctor.obj m).map (c ⊴ₗ g) := fun m n n' g ↦ by
          simp only [b', NatTrans.naturality_assoc, F.balance_naturality_right, Category.assoc]
        have hm : ∀ {m m' : M} (f : m ⟶ m') (n : N),
            (B'.toFunctor.map (f ⊵ᵣ c)).app n ≫ b m' n =
              b m n ≫ (F.toFunctor.map f).app (c ⊙ₗ n) := fun {m m'} f n ↦ by
          simp only [b, reassoc_of% B'.balance_naturality_left, Category.assoc]
          rw [← NatTrans.comp_app, e.hom.naturality, NatTrans.comp_app]
        have hm' : ∀ {m m' : M} (f : m ⟶ m') (n : N),
            (B'.toFunctor.map (f ⊵ᵣ c)).app n ≫ b' m' n =
              b' m n ≫ (F.toFunctor.map f).app (c ⊙ₗ n) := fun {m m'} f n ↦ by
          simp only [b']
          rw [← NatTrans.comp_app_assoc, e.hom.naturality, NatTrans.comp_app, Category.assoc,
            F.balance_naturality_left, Category.assoc]
        let η : MonoidalRightAction.actionRight M c ⋙ B'.toFunctor ⟶
            F.toFunctor ⋙ (Functor.whiskeringLeft N N L).obj (MonoidalLeftAction.actionLeft N c) :=
          { app := fun m ↦ { app := b m, naturality := fun _ _ g ↦ hn m g }
            naturality := fun _ _ f ↦ NatTrans.ext (funext (hm f)) }
        let η' : MonoidalRightAction.actionRight M c ⋙ B'.toFunctor ⟶
            F.toFunctor ⋙ (Functor.whiskeringLeft N N L).obj (MonoidalLeftAction.actionLeft N c) :=
          { app := fun m ↦ { app := b' m, naturality := fun _ _ g ↦ hn' m g }
            naturality := fun _ _ f ↦ NatTrans.ext (funext (hm' f)) }
        have h₁ : ∀ m, IsRightExactLinear k
            ((MonoidalRightAction.actionRight M c ⋙ B'.toFunctor).obj m) :=
          fun m ↦ B'.rightExactLinear_left (m ⊙ᵣ c)
        have h₂ : ∀ n, IsRightExactLinear k
            ((MonoidalRightAction.actionRight M c ⋙ B'.toFunctor).flip.obj n) := fun n ↦ by
          obtain ⟨_, _, _⟩ := B'.rightExactLinear_right n
          have := preservesFiniteColimits_actionRight (M := M) c
          exact ⟨inferInstanceAs
              (MonoidalRightAction.actionRight M c ⋙ B'.toFunctor.flip.obj n).Additive,
            inferInstanceAs
              ((MonoidalRightAction.actionRight M c ⋙ B'.toFunctor.flip.obj n).Linear k),
            comp_preservesFiniteColimits (MonoidalRightAction.actionRight M c)
              (B'.toFunctor.flip.obj n)⟩
        have hb : E.map (balanceHom k x.fst c x.snd) = (F.balance x.fst c x.snd).hom :=
          (extendMap_homMk F c _ _).trans (by simp)
        have h : η = η' := bifunctor_natTrans_ext h₁ h₂ hU hV ((key
          (projective_actionRight x.fst c) inferInstance inferInstance
          (projective_actionLeft x.snd c) (balanceHom k x.fst c x.snd)).trans
            (congrArg (t _ ≫ ·) hb))
        exact congr_app (congr_app h m) n }
  exact { }

end BalancedPair

/-- A finite module category on either side of a finite rigid category has a relative tensor
product with one on the other side, and it is again a finite linear category. -/
theorem exists_isRelativeTensor (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [IsFiniteCategory k C]
    (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalRightAction C M]
    [IsFiniteCategory k M]
    (N : Type u₃) [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [IsFiniteCategory k N]
    [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
    [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]
    [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
    [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
    [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
    [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k] :
    ∃ (P : Type (w + 1)) (_ : Category.{w} P) (_ : Abelian P) (_ : Linear k P),
      IsFiniteCategory k P ∧ ∃ B : BalancedFunctor k C M N P, B.IsRelativeTensor := by
  obtain ⟨U, hU, hU'⟩ := exists_projective_generator k M
  obtain ⟨V, hV, hV'⟩ := exists_projective_generator k N
  let x : BalancedPair k C M N := ⟨U, V⟩
  have : Projective x.fst := hU
  have : Projective x.snd := hV
  exact ⟨_, _, _, _, FiniteAlgebraModules.isFiniteCategory k (BalancedPair.EndAlgebra x),
    BalancedPair.toModulesBalanced x,
    BalancedPair.isRelativeTensor_toModulesBalanced x hU' hV'⟩

end Canon
