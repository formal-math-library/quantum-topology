/-
The model of the relative Deligne tensor product: free algebras, extension of natural
transformations, and extension of balanced functors.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeModel
import Canon.Lemmas.TensorCat.Dual.MonadPresentation
import Canon.TensorCat.BalancedCategory

/-!
# Extending transformations and balanced functors to the model of the relative product

Let `B` act on `M` from the right and on `N` from the left, let `ih` be a choice of internal
Homs out of an object `q` of `N`, and let `(m, n) ↦ m ⊙ᵣ Hom(q, n)` be the model functor of
`Canon.Lemmas.TensorCat.Dual.CompositeModel`, with values in the algebras of the monad
`m ↦ m ⊙ᵣ Hom(q, q)`.

* `TensorCat.CompositeModel.freeIso`: the value of the model functor at `(m, q)` is the free
  algebra on `m`; `TensorCat.CompositeModel.exists_epi`: every algebra is a quotient of a
  value of the model functor.
* `TensorCat.CompositeModel.natTrans_ext`, `TensorCat.CompositeModel.exists_natTrans`: natural
  transformations between right exact functors on the algebras are determined by, and can be
  prescribed by, their components at the values of the model functor, provided these are
  natural in both variables and compatible with the balancing.
* `TensorCat.CompositeModel.extension ih F`: the extension of a balanced functor `F` to the
  algebras, `y ↦ coker (F (y ⊙ᵣ Hom(q, q), q) ⟶ F (y, q))`.
* `TensorCat.CompositeModel.exists_extensionIso`: when `q` is a projective separator, its value
  at `m ⊙ᵣ Hom(q, n)` is `F (m, n)`, through the morphism
  `TensorCat.CompositeModel.quotientMap`, which is natural in both variables and compatible
  with the balancings.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v' u'

namespace BalancedFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  (F : BalancedFunctor k C M N L)

/-- The balancing of a balanced functor is natural in the first variable. -/
@[reassoc]
theorem balancing_naturality_left {m m' : M} (f : m ⟶ m') (c : C) (n : N) :
    (F.functor.map (f ⊵ᵣ c)).app n ≫ (F.balancing m' c n).hom =
      (F.balancing m c n).hom ≫ (F.functor.map f).app (c ⊙ₗ n) := by
  have h := F.balancing_naturality f (𝟙 c) (𝟙 n)
  simpa using h

/-- The balancing of a balanced functor is natural in the object moved across. -/
@[reassoc]
theorem balancing_naturality_middle (m : M) {c c' : C} (g : c ⟶ c') (n : N) :
    (F.functor.map (m ⊴ᵣ g)).app n ≫ (F.balancing m c' n).hom =
      (F.balancing m c n).hom ≫ (F.functor.obj m).map (g ⊵ₗ n) := by
  have h := F.balancing_naturality (𝟙 m) g (𝟙 n)
  simpa using h

/-- The balancing of a balanced functor is natural in the second variable. -/
theorem balancing_naturality_right (m : M) (c : C) {n n' : N} (h : n ⟶ n') :
    (F.functor.obj (m ⊙ᵣ c)).map h ≫ (F.balancing m c n').hom =
      (F.balancing m c n).hom ≫ (F.functor.obj m).map (c ⊴ₗ h) := by
  have h' := F.balancing_naturality (𝟙 m) (𝟙 c) h
  simpa using h'

/-- Moving two objects across one after the other is moving their tensor product across, up
to the associators of the actions. -/
@[reassoc]
theorem balancing_comp_balancing (m : M) (c c' : C) (n : N) :
    (F.balancing (m ⊙ᵣ c) c' n).hom ≫ (F.balancing m c (c' ⊙ₗ n)).hom =
      (F.functor.map (αᵣ m c c').inv).app n ≫ (F.balancing m (c ⊗ c') n).hom ≫
        (F.functor.obj m).map (αₗ c c' n).hom := by
  rw [← F.pentagon, ← NatTrans.comp_app_assoc, ← F.functor.map_comp, Iso.inv_hom_id,
    F.functor.map_id, NatTrans.id_app, Category.id_comp]

end BalancedFunctor

namespace CompositeModel

section Free

variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [RigidCategory B]
  {M : Type (max u v)} [Category.{v} M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [MonoidalLeftAction B N] {q : N}
  (ih : ∀ n : N, InternalHom B q n)

attribute [local instance] monObj

omit [RigidCategory B] in
/-- The value of the model functor at `(m, q)` is the free algebra on `m`. -/
def freeIso (m : M) : ((functor ih).obj m).obj q ≅ (monad M ih).free.obj m :=
  Monad.Algebra.isoMk (Iso.refl _) (by
    change 𝟙 (m ⊙ᵣ (ih q).obj) ⊵ᵣ (ih q).obj ≫ (αᵣ m (ih q).obj (ih q).obj).inv ≫
        m ⊴ᵣ ract ih q =
      ((αᵣ m (ih q).obj (ih q).obj).inv ≫ m ⊴ᵣ ract ih q) ≫ 𝟙 _
    rw [MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.comp_id])

omit [RigidCategory B] in
/-- The comparison with the free algebra is natural. -/
@[reassoc]
theorem freeIso_hom_naturality {m m' : M} (f : m ⟶ m') :
    ((functor ih).map f).app q ≫ (freeIso ih m').hom =
      (freeIso ih m).hom ≫ (monad M ih).free.map f :=
  Monad.Algebra.Hom.ext (by
    change f ⊵ᵣ (ih q).obj ≫ 𝟙 _ = 𝟙 _ ≫ f ⊵ᵣ (ih q).obj
    rw [Category.comp_id, Category.id_comp])

/-- The canonical morphism of algebras `(m ⊙ᵣ Hom(q, n)) ⊙ᵣ Hom(q, q) ⟶ m ⊙ᵣ Hom(q, n)`: the
balancing at `Hom(q, n)` followed by the image of the evaluation of `Hom(q, n)`. -/
noncomputable def counit (m : M) (n : N) :
    ((functor ih).obj (m ⊙ᵣ (ih n).obj)).obj q ⟶ ((functor ih).obj m).obj n :=
  (balancingIso ih m (ih n).obj q).hom ≫ ((functor ih).obj m).map (ih n).ev

/-- The underlying morphism of the canonical morphism of algebras is the structure map of
the algebra `m ⊙ᵣ Hom(q, n)`. -/
theorem counit_f (m : M) (n : N) :
    (counit ih m n).f = (αᵣ m (ih n).obj (ih q).obj).inv ≫ m ⊴ᵣ ract ih n := by
  change ((αᵣ m (ih n).obj (ih q).obj).inv ≫ m ⊴ᵣ tau ih (ih n).obj q) ≫
    m ⊴ᵣ ihomMap ih (ih n).ev = _
  rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, tau_ihomMap_ev]

/-- The canonical morphism of algebras onto `m ⊙ᵣ Hom(q, n)` is an epimorphism. -/
theorem epi_counit (m : M) (n : N) : Epi (counit ih m n) := by
  have h : (counit ih m n).f = (((functor ih).obj m).obj n).a := counit_f ih m n
  have hs : IsSplitEpi (counit ih m n).f := by
    rw [h]
    exact IsSplitEpi.mk' ⟨_, (((functor ih).obj m).obj n).unit⟩
  have he : Epi ((monad M ih).forget.map (counit ih m n)) := by
    change Epi (counit ih m n).f
    infer_instance
  exact (monad M ih).forget.epi_of_epi_map he

omit [RigidCategory B] in
/-- The multiplication of the free algebras `(m ⊙ᵣ Hom(q, q)) ⊙ᵣ Hom(q, q) ⟶ m ⊙ᵣ Hom(q, q)`. -/
def freeMul (m : M) : (monad M ih).free.obj (m ⊙ᵣ (ih q).obj) ⟶ (monad M ih).free.obj m :=
  MonadAlgebra.freeMul (monad M ih) m

/-- At `n = q`, the canonical morphism of algebras is the multiplication of free
algebras. -/
@[reassoc]
theorem freeIso_hom_freeMul (m : M) :
    (freeIso ih (m ⊙ᵣ (ih q).obj)).hom ≫ freeMul ih m = counit ih m q ≫ (freeIso ih m).hom :=
  Monad.Algebra.Hom.ext (by
    change 𝟙 _ ≫ (αᵣ m (ih q).obj (ih q).obj).inv ≫ m ⊴ᵣ ract ih q = (counit ih m q).f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, counit_f])

omit [RigidCategory B] in
/-- Every algebra is a quotient of a value of the model functor. -/
theorem exists_epi (y : (monad M ih).Algebra) :
    ∃ (m : M) (n : N) (π : ((functor ih).obj m).obj n ⟶ y), Epi π := by
  have := MonadAlgebra.epi_freeCoequalizer_π (monad M ih) y
  exact ⟨y.A, q, (freeIso ih y.A).hom ≫ Monad.FreeCoequalizer.π y, epi_comp _ _⟩

variable {L : Type u'} [Category.{v'} L]

omit [RigidCategory B] in
/-- Two natural transformations between functors on the algebras, the first of which preserves
epimorphisms, are equal when they agree on the values of the model functor. -/
theorem natTrans_ext {G G' : (monad M ih).Algebra ⥤ L} [G.PreservesEpimorphisms]
    {θ θ' : G ⟶ G'}
    (h : ∀ (m : M) (n : N), θ.app (((functor ih).obj m).obj n) =
      θ'.app (((functor ih).obj m).obj n)) : θ = θ' := by
  ext y
  obtain ⟨m, n, π, hπ⟩ := exists_epi ih y
  rw [← cancel_epi (G.map π), θ.naturality, θ'.naturality, h]

/-- A family of morphisms `G (m ⊙ᵣ Hom(q, n)) ⟶ G' (m ⊙ᵣ Hom(q, n))`, for two functors on the
algebras the first of which preserves finite colimits, that is natural in `m` and in `n` and
compatible with the balancing, is the restriction of a natural transformation `G ⟶ G'`. -/
theorem exists_natTrans (G G' : (monad M ih).Algebra ⥤ L) [PreservesFiniteColimits G]
    (Θ : ∀ (m : M) (n : N),
      G.obj (((functor ih).obj m).obj n) ⟶ G'.obj (((functor ih).obj m).obj n))
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      G.map (((functor ih).map f).app n) ≫ Θ m' n = Θ m n ≫ G'.map (((functor ih).map f).app n))
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      G.map (((functor ih).obj m).map g) ≫ Θ m n' = Θ m n ≫ G'.map (((functor ih).obj m).map g))
    (h₃ : ∀ (m : M) (c : B) (n : N),
      G.map (balancingIso ih m c n).hom ≫ Θ m (c ⊙ₗ n) =
        Θ (m ⊙ᵣ c) n ≫ G'.map (balancingIso ih m c n).hom) :
    ∃ θ : G ⟶ G', ∀ (m : M) (n : N), θ.app (((functor ih).obj m).obj n) = Θ m n := by
  have h₄ : ∀ (m : M) (n : N), G.map (counit ih m n) ≫ Θ m n =
      Θ (m ⊙ᵣ (ih n).obj) q ≫ G'.map (counit ih m n) := by
    intro m n
    rw [counit, G.map_comp, G'.map_comp, Category.assoc, h₂, reassoc_of% (h₃ m (ih n).obj q)]
  let φ : (monad M ih).free ⋙ G ⟶ (monad M ih).free ⋙ G' :=
    { app := fun m => G.map (freeIso ih m).inv ≫ Θ m q ≫ G'.map (freeIso ih m).hom
      naturality := fun m m' f => by
        have e : (monad M ih).free.map f ≫ (freeIso ih m').inv =
            (freeIso ih m).inv ≫ ((functor ih).map f).app q := by
          rw [Iso.eq_inv_comp, ← freeIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
        change G.map ((monad M ih).free.map f) ≫ G.map (freeIso ih m').inv ≫ Θ m' q ≫
            G'.map (freeIso ih m').hom =
          (G.map (freeIso ih m).inv ≫ Θ m q ≫ G'.map (freeIso ih m).hom) ≫
            G'.map ((monad M ih).free.map f)
        rw [← G.map_comp_assoc, e, G.map_comp_assoc, reassoc_of% (h₁ f q), ← G'.map_comp,
          freeIso_hom_naturality, G'.map_comp, Category.assoc, Category.assoc] }
  have hφ : ∀ m : M, G.map (MonadAlgebra.freeMul (monad M ih) m) ≫ φ.app m =
      φ.app ((monad M ih).obj m) ≫ G'.map (MonadAlgebra.freeMul (monad M ih) m) := by
    intro m
    have e : freeMul ih m ≫ (freeIso ih m).inv =
        (freeIso ih (m ⊙ᵣ (ih q).obj)).inv ≫ counit ih m q := by
      rw [Iso.eq_inv_comp, freeIso_hom_freeMul_assoc, Iso.hom_inv_id, Category.comp_id]
    change G.map (freeMul ih m) ≫ G.map (freeIso ih m).inv ≫ Θ m q ≫
        G'.map (freeIso ih m).hom =
      (G.map (freeIso ih (m ⊙ᵣ (ih q).obj)).inv ≫ Θ (m ⊙ᵣ (ih q).obj) q ≫
        G'.map (freeIso ih (m ⊙ᵣ (ih q).obj)).hom) ≫ G'.map (freeMul ih m)
    rw [← G.map_comp_assoc, e, G.map_comp_assoc, reassoc_of% (h₄ m q), ← G'.map_comp,
      ← freeIso_hom_freeMul, G'.map_comp, Category.assoc, Category.assoc]
  obtain ⟨θ, hθ⟩ := MonadAlgebra.exists_natTrans_of_free (monad M ih) G G' φ hφ
  have hq : ∀ m : M, θ.app (((functor ih).obj m).obj q) = Θ m q := by
    intro m
    have h := θ.naturality (freeIso ih m).hom
    rw [hθ] at h
    have h' : θ.app (((functor ih).obj m).obj q) ≫ G'.map (freeIso ih m).hom =
        Θ m q ≫ G'.map (freeIso ih m).hom := by
      rw [← h]
      change G.map (freeIso ih m).hom ≫ G.map (freeIso ih m).inv ≫ Θ m q ≫
        G'.map (freeIso ih m).hom = _
      rw [← G.map_comp_assoc, Iso.hom_inv_id, G.map_id, Category.id_comp]
    exact (cancel_mono (G'.map (freeIso ih m).hom)).1 h'
  refine ⟨θ, fun m n => ?_⟩
  have := epi_counit ih m n
  rw [← cancel_epi (G.map (counit ih m n)), θ.naturality, hq, h₄]

end Free

section Extension

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {q : N} (ih : ∀ n : N, InternalHom B q n)
  {L : Type (max u v)} [Category.{v} L] [Abelian L] [Linear k L] (F : BalancedFunctor k B M N L)

attribute [local instance] monObj

omit [Preadditive M] [Preadditive N] in
/-- The structure map of an algebra, as an action of `Hom(q, q)` on its underlying object. -/
def act (y : (monad M ih).Algebra) : y.A ⊙ᵣ (ih q).obj ⟶ y.A :=
  y.a

omit [Preadditive M] [Preadditive N] in
/-- A morphism of algebras commutes with the actions. -/
theorem act_naturality {y y' : (monad M ih).Algebra} (f : y ⟶ y') :
    f.f ⊵ᵣ (ih q).obj ≫ act ih y' = act ih y ≫ f.f :=
  f.h

/-- The difference of the two morphisms `F (y ⊙ᵣ Hom(q, q), q) ⟶ F (y, q)` attached to an
algebra `y` and a balanced functor `F`: the image of the structure map of `y`, and the
balancing followed by the image of the evaluation of `Hom(q, q)`. -/
def diffTrans : (monad M ih).forget ⋙ (monad M ih : M ⥤ M) ⋙ F.functor.flip.obj q ⟶
    (monad M ih).forget ⋙ F.functor.flip.obj q where
  app y := (F.functor.map (act ih y)).app q -
    (F.balancing y.A (ih q).obj q).hom ≫ (F.functor.obj y.A).map (ih q).ev
  naturality y y' f := by
    change (F.functor.map (f.f ⊵ᵣ (ih q).obj)).app q ≫
        ((F.functor.map (act ih y')).app q -
          (F.balancing y'.A (ih q).obj q).hom ≫ (F.functor.obj y'.A).map (ih q).ev) =
      ((F.functor.map (act ih y)).app q -
        (F.balancing y.A (ih q).obj q).hom ≫ (F.functor.obj y.A).map (ih q).ev) ≫
          (F.functor.map f.f).app q
    rw [Preadditive.comp_sub, Preadditive.sub_comp, ← NatTrans.comp_app, ← F.functor.map_comp,
      act_naturality, F.functor.map_comp, NatTrans.comp_app, F.balancing_naturality_left_assoc,
      Category.assoc, NatTrans.naturality]

/-- The extension of a balanced functor `F` to the algebras: the cokernel of the difference
transformation, `y ↦ coker (F (y ⊙ᵣ Hom(q, q), q) ⟶ F (y, q))`. -/
noncomputable def extension : (monad M ih).Algebra ⥤ L :=
  cokernel (diffTrans ih F)

/-- The projection `F (y, q) ⟶ (extension ih F) y`. -/
noncomputable def extensionπ : (monad M ih).forget ⋙ F.functor.flip.obj q ⟶ extension ih F :=
  cokernel.π (diffTrans ih F)

/-- The morphism `F (m ⊙ᵣ Hom(q, n), q) ⟶ F (m, n)`: the balancing at `Hom(q, n)` followed by
the image of the evaluation of `Hom(q, n)`. -/
def quotientMap (m : M) (n : N) :
    (F.functor.obj (m ⊙ᵣ (ih n).obj)).obj q ⟶ (F.functor.obj m).obj n :=
  (F.balancing m (ih n).obj q).hom ≫ (F.functor.obj m).map (ih n).ev

/-- The component of the difference transformation at the algebra `m ⊙ᵣ Hom(q, n)`. -/
def diffMap (m : M) (n : N) :
    (F.functor.obj ((m ⊙ᵣ (ih n).obj) ⊙ᵣ (ih q).obj)).obj q ⟶
      (F.functor.obj (m ⊙ᵣ (ih n).obj)).obj q :=
  (F.functor.map ((αᵣ m (ih n).obj (ih q).obj).inv ≫ m ⊴ᵣ ract ih n)).app q -
    (F.balancing (m ⊙ᵣ (ih n).obj) (ih q).obj q).hom ≫
      (F.functor.obj (m ⊙ᵣ (ih n).obj)).map (ih q).ev

/-- The component of the projection onto the extension at the algebra `m ⊙ᵣ Hom(q, n)`. -/
noncomputable def extensionProj (m : M) (n : N) :
    (F.functor.obj (m ⊙ᵣ (ih n).obj)).obj q ⟶
      (extension ih F).obj (((functor ih).obj m).obj n) :=
  (extensionπ ih F).app (((functor ih).obj m).obj n)

/-- The projection onto the extension at `m ⊙ᵣ Hom(q, n)` is a cokernel of the component of
the difference transformation. -/
theorem isColimit_extensionProj (m : M) (n : N) :
    ∃ w : diffMap ih F m n ≫ extensionProj ih F m n = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (extensionProj ih F m n) w)) :=
  nonempty_isColimit_cokernel_π_app (diffTrans ih F) (((functor ih).obj m).obj n)

/-- The projection onto the extension at `m ⊙ᵣ Hom(q, n)` is an epimorphism. -/
theorem epi_extensionProj (m : M) (n : N) : Epi (extensionProj ih F m n) := by
  obtain ⟨w, ⟨hc⟩⟩ := isColimit_extensionProj ih F m n
  exact epi_of_isColimit_cofork hc

/-- The projections onto the extension are natural in `m`. -/
@[reassoc]
theorem extensionProj_naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    extensionProj ih F m n ≫ (extension ih F).map (((functor ih).map f).app n) =
      (F.functor.map (f ⊵ᵣ (ih n).obj)).app q ≫ extensionProj ih F m' n :=
  ((extensionπ ih F).naturality (((functor ih).map f).app n)).symm

/-- The projections onto the extension are natural in `n`. -/
@[reassoc]
theorem extensionProj_naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    extensionProj ih F m n ≫ (extension ih F).map (((functor ih).obj m).map g) =
      (F.functor.map (m ⊴ᵣ ihomMap ih g)).app q ≫ extensionProj ih F m n' :=
  ((extensionπ ih F).naturality (((functor ih).obj m).map g)).symm

/-- The component of the difference transformation at the algebra `m ⊙ᵣ Hom(q, n)` is carried
by the balancings to the image under `F (m, -)` of the canonical presentation of `n`. -/
theorem diffMap_balancing (m : M) (n : N) :
    diffMap ih F m n ≫ (F.balancing m (ih n).obj q).hom =
      ((F.functor.map (αᵣ m (ih n).obj (ih q).obj).inv).app q ≫
        (F.balancing m ((ih n).obj ⊗ (ih q).obj) q).hom) ≫
          (F.functor.obj m).map (presentationMap ih n) := by
  have hadd := (F.isRightExactBilinear.1 m).1
  rw [diffMap, presentationMap, Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp,
    F.functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc, Category.assoc,
    F.balancing_naturality_middle, F.balancing_naturality_right,
    F.balancing_comp_balancing_assoc, Functor.map_comp, Category.assoc]

/-- The morphism `F (m ⊙ᵣ Hom(q, n), q) ⟶ F (m, n)` vanishes on the difference of the two
morphisms attached to the algebra `m ⊙ᵣ Hom(q, n)`. -/
theorem diffMap_quotientMap (m : M) (n : N) :
    diffMap ih F m n ≫ quotientMap ih F m n = 0 := by
  have hadd := (F.isRightExactBilinear.1 m).1
  rw [quotientMap, ← Category.assoc, diffMap_balancing, Category.assoc,
    ← Functor.map_comp, presentationMap_ev, Functor.map_zero, comp_zero]

/-- The morphisms `F (m ⊙ᵣ Hom(q, n), q) ⟶ F (m, n)` are natural in `m`. -/
theorem quotientMap_naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    (F.functor.map (f ⊵ᵣ (ih n).obj)).app q ≫ quotientMap ih F m' n =
      quotientMap ih F m n ≫ (F.functor.map f).app n := by
  rw [quotientMap, quotientMap, F.balancing_naturality_left_assoc, Category.assoc,
    NatTrans.naturality]

/-- The morphisms `F (m ⊙ᵣ Hom(q, n), q) ⟶ F (m, n)` are natural in `n`. -/
theorem quotientMap_naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    (F.functor.map (m ⊴ᵣ ihomMap ih g)).app q ≫ quotientMap ih F m n' =
      quotientMap ih F m n ≫ (F.functor.obj m).map g := by
  rw [quotientMap, quotientMap, F.balancing_naturality_middle_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ihomMap_ev]

/-- The morphisms `F (m ⊙ᵣ Hom(q, n), q) ⟶ F (m, n)` carry the balancing of the model functor
to the balancing of `F`. -/
theorem quotientMap_balancing (m : M) (b : B) (n : N) :
    (F.functor.map ((αᵣ m b (ih n).obj).inv ≫ m ⊴ᵣ tau ih b n)).app q ≫
        quotientMap ih F m (b ⊙ₗ n) =
      quotientMap ih F (m ⊙ᵣ b) n ≫ (F.balancing m b n).hom := by
  rw [quotientMap, quotientMap, F.functor.map_comp, NatTrans.comp_app, Category.assoc,
    F.balancing_naturality_middle_assoc, ← Functor.map_comp, tau_ev, Functor.map_comp,
    Category.assoc, F.balancing_naturality_right, F.balancing_comp_balancing_assoc]

end Extension

section Presentation

variable {k : Type w} [Field k]
variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Abelian B] [RigidCategory B]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction B N]
  {q : N} (ih : ∀ n : N, InternalHom B q n)
  {L : Type (max u v)} [Category.{v} L] [Abelian L] [Linear k L] (F : BalancedFunctor k B M N L)

attribute [local instance] monObj

/-- The morphism `F (m ⊙ᵣ Hom(q, n), q) ⟶ F (m, n)` is a cokernel of the difference of the two
morphisms attached to the algebra `m ⊙ᵣ Hom(q, n)`, when `q` is a projective separator:
`F (m, -)` is right exact and the balancings carry that difference to the image of the
canonical presentation of `n`. -/
theorem isColimit_quotientMap [Projective q] [(ihom ih).Additive] (hq : IsSeparator q) (m : M)
    (n : N) :
    Nonempty (IsColimit (CokernelCofork.ofπ (quotientMap ih F m n)
      (diffMap_quotientMap ih F m n))) := by
  obtain ⟨hc⟩ := isColimit_presentation ih hq n
  have hadd := (F.isRightExactBilinear.1 m).1
  have hpres := (F.isRightExactBilinear.1 m).2.2
  have c₀ := isColimitCoforkMapOfIsColimit' (F.functor.obj m) (presentationMap_ev ih n) hc
  let eX : (F.functor.obj ((m ⊙ᵣ (ih n).obj) ⊙ᵣ (ih q).obj)).obj q ≅
      (F.functor.obj m).obj (((ih n).obj ⊗ (ih q).obj) ⊙ₗ q) :=
    (F.functor.mapIso (αᵣ m (ih n).obj (ih q).obj).symm).app q ≪≫
      F.balancing m ((ih n).obj ⊗ (ih q).obj) q
  have H : eX.symm.hom ≫ diffMap ih F m n =
      (F.functor.obj m).map (presentationMap ih n) ≫ (F.balancing m (ih n).obj q).symm.hom := by
    have h := diffMap_balancing ih F m n
    change eX.inv ≫ _ = _ ≫ (F.balancing m (ih n).obj q).inv
    rw [Iso.eq_comp_inv, Category.assoc, h, Iso.inv_comp_eq]
    rfl
  exact ⟨IsCokernel.ofIso _ c₀ (CokernelCofork.ofπ (quotientMap ih F m n)
    (diffMap_quotientMap ih F m n)) eX.symm (F.balancing m (ih n).obj q).symm (Iso.refl _) H
    (by
      change (F.balancing m (ih n).obj q).inv ≫ (F.balancing m (ih n).obj q).hom ≫
        (F.functor.obj m).map (ih n).ev = (F.functor.obj m).map (ih n).ev ≫ 𝟙 _
      rw [Iso.inv_hom_id_assoc, Category.comp_id])⟩

/-- The comparison of the extension with the balanced functor: an isomorphism
`(extension ih F) (m ⊙ᵣ Hom(q, n)) ≅ F (m, n)` under `F (m ⊙ᵣ Hom(q, n), q)`. -/
theorem exists_extensionIso [Projective q] [(ihom ih).Additive] (hq : IsSeparator q) (m : M)
    (n : N) :
    ∃ ξ : (extension ih F).obj (((functor ih).obj m).obj n) ≅ (F.functor.obj m).obj n,
      extensionProj ih F m n ≫ ξ.hom = quotientMap ih F m n := by
  obtain ⟨w, ⟨hc⟩⟩ := isColimit_extensionProj ih F m n
  obtain ⟨hc'⟩ := isColimit_quotientMap ih F hq m n
  exact ⟨hc.coconePointUniqueUpToIso hc',
    hc.comp_coconePointUniqueUpToIso_hom hc' WalkingParallelPair.one⟩

omit [Abelian B] in
/-- The projections onto the extension carry the balancing of the model functor to the
image of its underlying morphism. -/
@[reassoc]
theorem extensionProj_balancing (m : M) (b : B) (n : N) :
    extensionProj ih F (m ⊙ᵣ b) n ≫ (extension ih F).map (balancingIso ih m b n).hom =
      (F.functor.map ((αᵣ m b (ih n).obj).inv ≫ m ⊴ᵣ tau ih b n)).app q ≫
        extensionProj ih F m (b ⊙ₗ n) :=
  ((extensionπ ih F).naturality (balancingIso ih m b n).hom).symm

end Presentation

end CompositeModel

end TensorCat
