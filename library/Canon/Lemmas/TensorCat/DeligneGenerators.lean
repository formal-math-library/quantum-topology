/-
Natural transformations out of a Deligne tensor product, or out of a relative Deligne tensor
product, are detected on the objects `m ⊠ n`.
-/
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.BimoduleFunctorCategory
import Canon.TensorCat.DeligneTensor
import Canon.TensorCat.RelativeDeligne

/-!
# Detection on the objects `m ⊠ n`

A right exact linear functor out of a (relative) Deligne tensor product `P` of `M` and `N` is
determined by its composite with the universal functor `M × N → P`, and so are the natural
transformations between two such functors. This file draws the consequences used to
recognise isomorphisms and equalities of transformations.

* `TensorCat.IsRelativeDeligneProduct.isIso_of_isIso_app`,
  `TensorCat.IsDeligneTensorProduct.isIso_of_isIso_app`: a natural transformation between
  right exact linear functors is an isomorphism when its components at the objects `m ⊠ n`
  are.
* `TensorCat.IsRelativeDeligneProduct.natTrans_ext`: two natural transformations between
  right exact linear functors are equal when their components at the objects `m ⊠ n` are.
* `TensorCat.IsRelativeDeligneProduct.exists_iso`: two right exact linear functors out of a
  relative Deligne tensor product are isomorphic when their values at the objects `m ⊠ n`
  are, naturally in `m` and `n` and compatibly with the balancing; the isomorphism can be
  chosen with the given components at the objects `m ⊠ n`.
* `TensorCat.IsDeligneTensorProduct.nonempty_iso`: two right exact linear functors are
  isomorphic when their values at the objects `m ⊠ n` are, naturally in `m` and `n`.
* `TensorCat.BimoduleFunctor.isIso_of_isIso_val`, `TensorCat.BimoduleFunctor.isIso_val_app`:
  a bimodule transformation is an isomorphism of bimodule functors exactly when its
  underlying natural transformation is one.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u

open MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A natural transformation between right exact linear functors out of a relative Deligne
tensor product is an isomorphism as soon as its components at the objects `m ⊠ n` are. -/
theorem IsRelativeDeligneProduct.isIso_of_isIso_app {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {b : BalancedFunctor k C M N P} (hb : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H') (γ : H ⟶ H')
    (h : ∀ (m : M) (n : N), IsIso (γ.app ((b.functor.obj m).obj n))) : IsIso γ := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hb.isEquivalence L
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let γ' : X ⟶ X' := ObjectProperty.homMk γ
  have h1 : IsIso ((b.postcompFunctor L).map γ').natTrans := by
    have : ∀ m : M, IsIso (((b.postcompFunctor L).map γ').natTrans.app m) := fun m => by
      have : ∀ n : N, IsIso ((((b.postcompFunctor L).map γ').natTrans.app m).app n) :=
        fun n => h m n
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsIso ((b.postcompFunctor L).map γ') := by
    have he : (BalancedFunctor.isoMk (asIso ((b.postcompFunctor L).map γ').natTrans)
        ((b.postcompFunctor L).map γ').comm).hom = (b.postcompFunctor L).map γ' :=
      BalancedFunctor.Hom.ext rfl
    rw [← he]
    infer_instance
  have h3 : IsIso γ' := isIso_of_fully_faithful (b.postcompFunctor L) γ'
  exact (ObjectProperty.ι _).map_isIso γ'

/-- Two natural transformations between right exact linear functors out of a relative
Deligne tensor product are equal as soon as their components at the objects `m ⊠ n` are. -/
theorem IsRelativeDeligneProduct.natTrans_ext {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {b : BalancedFunctor k C M N P} (hb : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H') {γ γ' : H ⟶ H'}
    (h : ∀ (m : M) (n : N),
      γ.app ((b.functor.obj m).obj n) = γ'.app ((b.functor.obj m).obj n)) : γ = γ' := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hb.isEquivalence L
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let δ : X ⟶ X' := ObjectProperty.homMk γ
  let δ' : X ⟶ X' := ObjectProperty.homMk γ'
  have h1 : (b.postcompFunctor L).map δ = (b.postcompFunctor L).map δ' :=
    BalancedFunctor.Hom.ext (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => h m n)))
  have h2 : δ = δ' := (b.postcompFunctor L).map_injective h1
  exact congrArg (fun t : X ⟶ X' => t.hom) h2

/-- Two right exact linear functors `H`, `H'` out of a relative Deligne tensor product are
isomorphic as soon as their values at the objects `m ⊠ n` are isomorphic, naturally in `m`
and `n` and compatibly with the balancing; there is an isomorphism `H ≅ H'` with the given
components at the objects `m ⊠ n`. -/
theorem IsRelativeDeligneProduct.exists_iso {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {b : BalancedFunctor k C M N P} (hb : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((b.functor.obj m).obj n) ≅ H'.obj ((b.functor.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫ (θ m' n').hom =
        (θ m n).hom ≫ H'.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g))
    (hbal : ∀ (m : M) (c : C) (n : N),
      H.map (b.balancing m c n).hom ≫ (θ m (c ⊙ₗ n)).hom =
        (θ (m ⊙ᵣ c) n).hom ≫ H'.map (b.balancing m c n).hom) :
    ∃ φ : H ≅ H', ∀ (m : M) (n : N), φ.hom.app ((b.functor.obj m).obj n) = (θ m n).hom := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hb.isEquivalence L
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((b.functor.obj m).map g) ≫ (θ m n').hom =
        (θ m n).hom ≫ H'.map ((b.functor.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((b.functor.map f).app n) ≫ (θ m' n).hom =
        (θ m n).hom ≫ H'.map ((b.functor.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let iso : (b.postcompFunctor L).obj X ≅ (b.postcompFunctor L).obj X' :=
    BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => θ m n) (fun {n n'} g => hθ₁ m g))
        (fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n)))
      (fun m c n => hbal m c n)
  refine ⟨(ObjectProperty.ι _).mapIso ((b.postcompFunctor L).preimageIso iso), fun m n => ?_⟩
  have h1 : (b.postcompFunctor L).map ((b.postcompFunctor L).preimageIso iso).hom = iso.hom :=
    (b.postcompFunctor L).map_preimage iso.hom
  exact congrArg (fun t : (b.postcompFunctor L).obj X ⟶ (b.postcompFunctor L).obj X' =>
    (t.natTrans.app m).app n) h1

/-- A natural transformation between right exact linear functors out of a Deligne tensor
product is an isomorphism as soon as its components at the objects `m ⊠ n` are. -/
theorem IsDeligneTensorProduct.isIso_of_isIso_app {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H') (γ : H ⟶ H')
    (h : ∀ (m : M) (n : N), IsIso (γ.app ((T.obj m).obj n))) : IsIso γ := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hT.isEquivalence L
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let γ' : X ⟶ X' := ObjectProperty.homMk γ
  have h1 : IsIso ((ObjectProperty.ι _).map
      ((postcompBilinear k L T hT.isRightExactBilinear).map γ')) := by
    have : ∀ m : M, IsIso (((ObjectProperty.ι _).map
        ((postcompBilinear k L T hT.isRightExactBilinear).map γ')).app m) := fun m => by
      have : ∀ n : N, IsIso ((((ObjectProperty.ι _).map
          ((postcompBilinear k L T hT.isRightExactBilinear).map γ')).app m).app n) :=
        fun n => h m n
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsIso ((postcompBilinear k L T hT.isRightExactBilinear).map γ') :=
    isIso_of_fully_faithful (ObjectProperty.ι _) _
  have h3 : IsIso γ' :=
    isIso_of_fully_faithful (postcompBilinear k L T hT.isRightExactBilinear) γ'
  exact (ObjectProperty.ι _).map_isIso γ'

/-- Two right exact linear functors out of a Deligne tensor product are isomorphic as soon
as their values at the objects `m ⊠ n` are isomorphic, naturally in `m` and `n`. -/
theorem IsDeligneTensorProduct.nonempty_iso {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((T.obj m).obj n) ≅ H'.obj ((T.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((T.map f).app n ≫ (T.obj m').map g) ≫ (θ m' n').hom =
        (θ m n).hom ≫ H'.map ((T.map f).app n ≫ (T.obj m').map g)) :
    Nonempty (H ≅ H') := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hT.isEquivalence L
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((T.obj m).map g) ≫ (θ m n').hom = (θ m n).hom ≫ H'.map ((T.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((T.map f).app n) ≫ (θ m' n).hom = (θ m n).hom ≫ H'.map ((T.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  have iso : (postcompBilinear k L T hT.isRightExactBilinear).obj X ≅
      (postcompBilinear k L T hT.isRightExactBilinear).obj X' :=
    ObjectProperty.isoMk _
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => θ m n) (fun {n n'} g => hθ₁ m g))
        (fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n)))
  exact ⟨(ObjectProperty.ι _).mapIso
    ((postcompBilinear k L T hT.isRightExactBilinear).preimageIso iso)⟩

/-- A bimodule transformation whose underlying natural transformation is an isomorphism
is an isomorphism of bimodule functors: the inverse is a bimodule transformation. -/
theorem BimoduleFunctor.isIso_of_isIso_val {C D : Type u} [Category.{v} C]
    [MonoidalCategory C] [Category.{v} D] [MonoidalCategory D] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory C D M] [MonoidalLeftAction C N]
    [MonoidalRightAction D N] [BimoduleCategory C D N] {F G : BimoduleFunctor k C D M N}
    (η : F ⟶ G) (h : IsIso η.1) : IsIso η := by
  refine ⟨⟨inv η.1, ?_, ?_⟩, ?_, ?_⟩
  · intro c m
    have h1 := η.2.1 c m
    rw [← cancel_epi (η.1.app (c ⊙ₗ m)), ← cancel_mono (c ⊴ₗ η.1.app m)]
    simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp]
    rw [← NatTrans.comp_app, ← NatTrans.comp_app_assoc, IsIso.inv_hom_id, IsIso.hom_inv_id]
    simpa using h1.symm
  · intro m d
    have h1 := η.2.2 m d
    rw [← cancel_epi (η.1.app (m ⊙ᵣ d)), ← cancel_mono (η.1.app m ⊵ᵣ d)]
    simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft]
    rw [← NatTrans.comp_app, ← NatTrans.comp_app_assoc, IsIso.inv_hom_id, IsIso.hom_inv_id]
    simpa using h1.symm
  · exact BimoduleFunctor.hom_ext (IsIso.hom_inv_id η.1)
  · exact BimoduleFunctor.hom_ext (IsIso.inv_hom_id η.1)

/-- The components of an isomorphism of bimodule functors are isomorphisms. -/
theorem BimoduleFunctor.isIso_val_app {C D : Type u} [Category.{v} C]
    [MonoidalCategory C] [Category.{v} D] [MonoidalCategory D] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory C D M] [MonoidalLeftAction C N]
    [MonoidalRightAction D N] [BimoduleCategory C D N] {F G : BimoduleFunctor k C D M N}
    (η : F ⟶ G) (h : IsIso η) (m : M) : IsIso (η.1.app m) :=
  ⟨⟨(inv η).1.app m,
    congrArg (fun t : F ⟶ F => t.1.app m) (IsIso.hom_inv_id η),
    congrArg (fun t : G ⟶ G => t.1.app m) (IsIso.inv_hom_id η)⟩⟩

end TensorCat
