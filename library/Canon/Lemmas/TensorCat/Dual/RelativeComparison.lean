/-
Comparison of relative Deligne tensor products: the universal property in components, and
generation by the objects `T (m, n)`.
-/
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence
import Canon.Lemmas.TensorCat.DeligneGenerators

/-!
# Relative Deligne tensor products: the universal property in components

* `TensorCat.IsRelativeDeligneProduct.exists_functor`: a balanced functor into an abelian
  category factors through the universal one by a right exact linear functor, with
  isomorphisms on the objects `T (m, n)` that are natural in each variable and respect the
  balancings.
* `TensorCat.IsRelativeDeligneProduct.exists_functor_parameter`: the same for a family of
  balanced functors that is functorial in a parameter: the factorizations are functorial in
  the parameter.
* `TensorCat.IsRelativeDeligneProduct.eq_of_naturality`: natural families of morphisms
  between right exact linear functors out of the product are determined by their values at
  the objects `T (m, n)`.
* `TensorCat.IsRelativeDeligneProduct.exists_epi`: in every relative Deligne tensor product of
  finite module categories over a finite rigid monoidal category, each object is a quotient
  of an object `T (m, n)`. This holds in the model of
  `TensorCat.exists_isRelativeDeligneProduct` and is carried to any other product along the
  comparison functors.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v' u'

section Functor

variable {k : Type w} [Field k]
variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The universal property of a relative Deligne tensor product on objects, in components:
a balanced functor `F : M × N → L` into an abelian category factors through `T` by a right
exact linear functor `G : P ⥤ L`, with isomorphisms `G (T (m, n)) ≅ F (m, n)` that are
natural in `m` and in `n` and take the balancing of `T` to that of `F`. -/
theorem IsRelativeDeligneProduct.exists_functor {T : BalancedFunctor k B M N P}
    (hT : IsRelativeDeligneProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (F : BalancedFunctor k B M N L) :
    ∃ (G : P ⥤ L) (_ : IsRightExactLinear k G)
      (e : ∀ (m : M) (n : N), G.obj ((T.functor.obj m).obj n) ≅ (F.functor.obj m).obj n),
      (∀ {m m' : M} (f : m ⟶ m') (n : N),
        G.map ((T.functor.map f).app n) ≫ (e m' n).hom =
          (e m n).hom ≫ (F.functor.map f).app n) ∧
      (∀ (m : M) {n n' : N} (g : n ⟶ n'),
        G.map ((T.functor.obj m).map g) ≫ (e m n').hom =
          (e m n).hom ≫ (F.functor.obj m).map g) ∧
      ∀ (m : M) (c : B) (n : N),
        G.map (T.balancing m c n).hom ≫ (e m (c ⊙ₗ n)).hom =
          (e (m ⊙ᵣ c) n).hom ≫ (F.balancing m c n).hom := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have := hT.isEquivalence L
  let G := (T.postcompFunctor L).objPreimage F
  let φ : (T.postcompFunctor L).obj G ≅ F := (T.postcompFunctor L).objObjPreimageIso F
  exact ⟨G.obj, G.property, fun m n => ((BalancedFunctor.functorIso φ).app m).app n,
    fun f n => congrArg (fun t => t.app n) ((BalancedFunctor.functorIso φ).hom.naturality f),
    fun m _ _ g => ((BalancedFunctor.functorIso φ).hom.app m).naturality g,
    fun m c n => φ.hom.comm m c n⟩

/-- The universal property of a relative Deligne tensor product with a parameter: a family
of balanced functors `F j : M × N → L` into an abelian category, functorial in an object `j`
of a category `J`, factors through `T` by right exact linear functors `G j : P ⥤ L` that are
functorial in `j`, with isomorphisms `G j (T (m, n)) ≅ F j (m, n)` that are natural in `j`,
in `m` and in `n` and take the balancing of `T` to that of `F j`. -/
theorem IsRelativeDeligneProduct.exists_functor_parameter {T : BalancedFunctor k B M N P}
    (hT : IsRelativeDeligneProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {J : Type u'} [Category.{v'} J]
    (F : J ⥤ BalancedFunctor k B M N L) :
    ∃ (G : J ⥤ P ⥤ L) (_ : ∀ j : J, IsRightExactLinear k (G.obj j))
      (φ : ∀ (j : J) (m : M) (n : N),
        (G.obj j).obj ((T.functor.obj m).obj n) ≅ ((F.obj j).functor.obj m).obj n),
      (∀ {j j' : J} (f : j ⟶ j') (m : M) (n : N),
        (G.map f).app ((T.functor.obj m).obj n) ≫ (φ j' m n).hom =
          (φ j m n).hom ≫ ((F.map f).natTrans.app m).app n) ∧
      (∀ (j : J) {m m' : M} (f : m ⟶ m') (n : N),
        (G.obj j).map ((T.functor.map f).app n) ≫ (φ j m' n).hom =
          (φ j m n).hom ≫ ((F.obj j).functor.map f).app n) ∧
      (∀ (j : J) (m : M) {n n' : N} (g : n ⟶ n'),
        (G.obj j).map ((T.functor.obj m).map g) ≫ (φ j m n').hom =
          (φ j m n).hom ≫ ((F.obj j).functor.obj m).map g) ∧
      ∀ (j : J) (m : M) (c : B) (n : N),
        (G.obj j).map (T.balancing m c n).hom ≫ (φ j m (c ⊙ₗ n)).hom =
          (φ j (m ⊙ᵣ c) n).hom ≫ ((F.obj j).balancing m c n).hom := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hT.isEquivalence L
  let E := T.postcompFunctor L
  let 𝕃 : J ⥤ (rightExactLinear k P L).FullSubcategory := F ⋙ E.inv
  let ψ : 𝕃 ⋙ E ≅ F := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F E.asEquivalence.counitIso ≪≫ Functor.rightUnitor _
  exact ⟨𝕃 ⋙ (rightExactLinear k P L).ι, fun j => (𝕃.obj j).property,
    fun j m n => ((BalancedFunctor.functorIso (ψ.app j)).app m).app n,
    fun {j j'} f m n =>
      congrArg (fun t : (𝕃 ⋙ E).obj j ⟶ F.obj j' => (t.natTrans.app m).app n)
        (ψ.hom.naturality f),
    fun j {m m'} f n => congrArg (fun t => t.app n) ((ψ.hom.app j).natTrans.naturality f),
    fun j m {n n'} g => ((ψ.hom.app j).natTrans.app m).naturality g,
    fun j m c n => (ψ.hom.app j).comm m c n⟩

/-- Two families of morphisms `H p ⟶ H' p`, natural in the object `p` of a relative Deligne
tensor product, between right exact linear functors `H` and `H'` into an abelian category
are equal as soon as they agree at the objects `T (m, n)`. -/
theorem IsRelativeDeligneProduct.eq_of_naturality {T : BalancedFunctor k B M N P}
    (hT : IsRelativeDeligneProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    {a b : ∀ p : P, H.obj p ⟶ H'.obj p}
    (ha : ∀ {p p' : P} (f : p ⟶ p'), H.map f ≫ a p' = a p ≫ H'.map f)
    (hb : ∀ {p p' : P} (f : p ⟶ p'), H.map f ≫ b p' = b p ≫ H'.map f)
    (h : ∀ (m : M) (n : N), a ((T.functor.obj m).obj n) = b ((T.functor.obj m).obj n))
    (p : P) : a p = b p := by
  have key : (⟨a, fun _ _ f => ha f⟩ : H ⟶ H') = ⟨b, fun _ _ f => hb f⟩ :=
    hT.natTrans_ext hL hH hH' h
  exact congrArg (fun t => t.app p) key

end Functor

section Generation

variable {k : Type w} [Field k]
variable {B : Type (v + 1)} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- In every relative Deligne tensor product of finite module categories over a finite rigid
monoidal category, each object is a quotient of an object `T (m, n)`: this holds in the model
of `exists_isRelativeDeligneProduct`, and any two relative Deligne tensor products are
equivalent, compatibly with the universal functors. -/
theorem IsRelativeDeligneProduct.exists_epi [IsFiniteAbelian k B] [IsFiniteAbelian k M]
    [IsFiniteAbelian k N] (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T) (p : P) :
    ∃ (m : M) (n : N) (π : (T.functor.obj m).obj n ⟶ p), Epi π := by
  obtain ⟨P₀, iC, iP, iL, T₀, -, hT₀, hgen₀⟩ := exists_isRelativeDeligneProduct.{w, v, v + 1} hB hM hN
  -- the comparison functors between the two products
  obtain ⟨Φ, hΦ, φ, φ₁, φ₂, φ₃⟩ := hT₀.exists_functor hT.abelian T
  obtain ⟨Φ', hΦ', φ', φ'₁, φ'₂, φ'₃⟩ := hT.exists_functor hT₀.abelian T₀
  -- their composite on `P` is isomorphic to the identity
  obtain ⟨ι, -⟩ := hT.exists_iso hT.abelian (H := Φ' ⋙ Φ) (H' := 𝟭 P) (hΦ'.comp hΦ)
    isRightExactLinear_id (fun m n => Φ.mapIso (φ' m n) ≪≫ φ m n)
    (fun {m m' n n'} f g => by
      change Φ.map (Φ'.map ((T.functor.map f).app n ≫ (T.functor.obj m').map g)) ≫
          Φ.map (φ' m' n').hom ≫ (φ m' n').hom =
        (Φ.map (φ' m n).hom ≫ (φ m n).hom) ≫
          ((T.functor.map f).app n ≫ (T.functor.obj m').map g)
      rw [← Φ.map_comp_assoc, Φ'.map_comp, Category.assoc, φ'₂, reassoc_of% (φ'₁ f n),
        Φ.map_comp_assoc, Φ.map_comp_assoc, φ₂, reassoc_of% (φ₁ f n), Category.assoc])
    (fun m c n => by
      change Φ.map (Φ'.map (T.balancing m c n).hom) ≫ Φ.map (φ' m (c ⊙ₗ n)).hom ≫
          (φ m (c ⊙ₗ n)).hom =
        (Φ.map (φ' (m ⊙ᵣ c) n).hom ≫ (φ (m ⊙ᵣ c) n).hom) ≫ (T.balancing m c n).hom
      rw [← Φ.map_comp_assoc, φ'₃, Φ.map_comp_assoc, φ₃, Category.assoc])
  obtain ⟨m, n, π, hπ⟩ := hgen₀ (Φ'.obj p)
  have := hΦ.2.2
  exact ⟨m, n, (φ m n).inv ≫ Φ.map π ≫ ι.hom.app p, epi_comp _ _⟩

end Generation

end TensorCat
