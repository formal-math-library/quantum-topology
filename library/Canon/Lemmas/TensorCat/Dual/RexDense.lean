/-
Extension of natural transformations of several variables from generators of the variables.
-/
import Canon.Lemmas.TensorCat.DeligneNatTrans
import Canon.Lemmas.TensorCat.Dual.Generation

/-!
# Natural transformations of several variables on generators

A functor `U : X ⥤ P` to a linear category is dense for right exact functors
(`IsRexDense k U`) when every object of `P` is a quotient of an object `U x` and every
natural transformation between the composites with `U` of two right exact linear functors
out of `P` comes from a natural transformation of the two functors. The identity functor is
dense, and so is the functor `M × N ⥤ P` of a Deligne tensor product of finite linear
abelian categories (`IsDeligneTensorProduct.isRexDense`).

For dense functors `U₁`, `U₂`, `U₃`:

* `IsRexDense.natTrans_ext`, `IsRexDense.natTrans_ext₂`, `IsRexDense.natTrans_ext₃`: a natural
  transformation of one, two or three variables out of a functor that is right exact in
  each variable is determined by its components at the objects in the images of the `Uᵢ`;
* `IsRexDense.exists_natTrans`, `IsRexDense.exists_natTrans₂`, `IsRexDense.exists_natTrans₃`:
  morphisms between the values at the objects in the images of the `Uᵢ` of two functors that
  are right exact linear in each variable, natural in each variable, are the components of a
  natural transformation;
* `IsRexDense.exists_natIso₂`, `IsRexDense.exists_natIso₃`: the same for isomorphisms.

These give the associativity and unit constraints of tensor products and actions on
Deligne tensor products from their values on the objects `m ⊠ n`, and the uniqueness that
proves their coherence.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

section Definition

variable (k : Type w) [Field k]
variable {X : Type u₁} [Category.{v₁} X]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A functor `U : X ⥤ P` to a `k`-linear category is dense for right exact functors when
every object of `P` is a quotient of an object `U x` and, for right exact linear functors
`F` and `G` from `P` to a linear abelian category, every natural transformation
`F ∘ U ⟶ G ∘ U` is the restriction of a natural transformation `F ⟶ G`. -/
def IsRexDense (U : X ⥤ P) : Prop :=
  (∀ p : P, ∃ (x : X) (π : U.obj x ⟶ p), Epi π) ∧
    ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] (F G : P ⥤ L),
      IsRightExactLinear k F → IsRightExactLinear k G → ∀ τ : U ⋙ F ⟶ U ⋙ G,
        ∃ γ : F ⟶ G, ∀ x, γ.app (U.obj x) = τ.app x

/-- The identity functor of a linear category is dense for right exact functors. -/
theorem isRexDense_id : IsRexDense k (𝟭 P) :=
  ⟨fun p => ⟨p, 𝟙 p, (inferInstance : Epi (𝟙 p))⟩, fun _ _ _ _ _ _ _ _ τ => ⟨τ, fun _ => rfl⟩⟩

end Definition

section Deligne

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- The functor `M × N ⥤ P` of a Deligne tensor product of finite linear abelian categories
is dense for right exact functors. -/
theorem IsDeligneTensorProduct.isRexDense {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) :
    IsRexDense k (Functor.uncurry.obj T) := by
  refine ⟨fun p => ?_, fun L _ _ _ F G hF hG τ => ?_⟩
  · obtain ⟨m, n, π, hπ⟩ := hT.exists_epi p
    exact ⟨(m, n), π, hπ⟩
  · obtain ⟨γ, hγ⟩ := hT.exists_natTrans_app ⟨inferInstance, rfl⟩ hF hG
      (fun m n => τ.app (m, n)) (fun {m m' n n'} f g => τ.naturality (Prod.mkHom f g))
    exact ⟨γ, fun x => hγ x.1 x.2⟩

end Deligne

section Extension

variable {k : Type w} [Field k]
variable {X₁ : Type u₁} [Category.{v₁} X₁] {X₂ : Type u₂} [Category.{v₂} X₂]
variable {X₃ : Type u₃} [Category.{v₃} X₃]
variable {P₁ : Type u} [Category.{v} P₁] [Preadditive P₁] [Linear k P₁]
variable {P₂ : Type u} [Category.{v} P₂] [Preadditive P₂] [Linear k P₂]
variable {P₃ : Type u} [Category.{v} P₃] [Preadditive P₃] [Linear k P₃]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
variable {U₁ : X₁ ⥤ P₁} {U₂ : X₂ ⥤ P₂} {U₃ : X₃ ⥤ P₃}

/-- A right exact linear functor preserves epimorphisms. -/
theorem IsRightExactLinear.preservesEpimorphisms {F : P₁ ⥤ L} (hF : IsRightExactLinear k F) :
    F.PreservesEpimorphisms := by
  have := hF.2.2
  infer_instance

/-- A natural transformation out of a functor that preserves epimorphisms is determined by
its components at the objects in the image of a dense functor. The target category is
arbitrary. -/
theorem IsRexDense.natTrans_ext (hU : IsRexDense k U₁) {E : Type*} [Category E]
    {F G : P₁ ⥤ E} [F.PreservesEpimorphisms] {γ γ' : F ⟶ G}
    (h : ∀ x, γ.app (U₁.obj x) = γ'.app (U₁.obj x)) : γ = γ' := by
  ext p
  obtain ⟨x, π, hπ⟩ := hU.1 p
  rw [← cancel_epi (F.map π), γ.naturality, γ'.naturality, h]

/-- Morphisms between the values of two right exact linear functors at the objects in the
image of a dense functor, natural in these objects, are the components of a natural
transformation of the two functors. -/
theorem IsRexDense.exists_natTrans (hU : IsRexDense k U₁)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {F G : P₁ ⥤ L}
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G)
    (θ : ∀ x, F.obj (U₁.obj x) ⟶ G.obj (U₁.obj x))
    (hθ : ∀ {x y : X₁} (f : x ⟶ y), F.map (U₁.map f) ≫ θ y = θ x ≫ G.map (U₁.map f)) :
    ∃ γ : F ⟶ G, ∀ x, γ.app (U₁.obj x) = θ x := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  exact hU.2 L F G hF hG { app := θ, naturality := fun _ _ f => hθ f }

/-- A natural transformation of two variables out of a functor that is right exact linear
in each variable is determined by its components at the pairs of objects in the images of
two dense functors. -/
theorem IsRexDense.natTrans_ext₂ (hU₁ : IsRexDense k U₁) (hU₂ : IsRexDense k U₂)
    {F G : P₁ ⥤ P₂ ⥤ L} (hF : IsRightExactBilinear k F) {γ γ' : F ⟶ G}
    (h : ∀ x₁ x₂, (γ.app (U₁.obj x₁)).app (U₂.obj x₂) = (γ'.app (U₁.obj x₁)).app (U₂.obj x₂)) :
    γ = γ' := by
  ext p₁ p₂
  have : (((flipFunctor P₁ P₂ L).obj F).obj p₂).PreservesEpimorphisms :=
    (hF.2 p₂).preservesEpimorphisms
  have h1 : ((flipFunctor P₁ P₂ L).map γ).app p₂ = ((flipFunctor P₁ P₂ L).map γ').app p₂ :=
    hU₁.natTrans_ext fun x₁ => by
      have := (hF.1 (U₁.obj x₁)).preservesEpimorphisms
      exact congrArg (fun t => t.app p₂) (hU₂.natTrans_ext (h x₁))
  exact congrArg (fun t => t.app p₁) h1

/-- Morphisms between the values of two functors of two variables, right exact linear in
each variable, at the pairs of objects in the images of two dense functors, natural in each
of the two objects, are the components of a natural transformation of the two functors. -/
theorem IsRexDense.exists_natTrans₂ (hU₁ : IsRexDense k U₁) (hU₂ : IsRexDense k U₂)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {F G : P₁ ⥤ P₂ ⥤ L}
    (hF : IsRightExactBilinear k F) (hG : IsRightExactBilinear k G)
    (θ : ∀ x₁ x₂, (F.obj (U₁.obj x₁)).obj (U₂.obj x₂) ⟶ (G.obj (U₁.obj x₁)).obj (U₂.obj x₂))
    (hθ₁ : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁) (x₂ : X₂),
      (F.map (U₁.map f)).app (U₂.obj x₂) ≫ θ y₁ x₂ =
        θ x₁ x₂ ≫ (G.map (U₁.map f)).app (U₂.obj x₂))
    (hθ₂ : ∀ (x₁ : X₁) {x₂ y₂ : X₂} (g : x₂ ⟶ y₂),
      (F.obj (U₁.obj x₁)).map (U₂.map g) ≫ θ x₁ y₂ =
        θ x₁ x₂ ≫ (G.obj (U₁.obj x₁)).map (U₂.map g)) :
    ∃ γ : F ⟶ G, ∀ x₁ x₂, (γ.app (U₁.obj x₁)).app (U₂.obj x₂) = θ x₁ x₂ := by
  have h₁ : ∀ x₁, ∃ γ₁ : F.obj (U₁.obj x₁) ⟶ G.obj (U₁.obj x₁),
      ∀ x₂, γ₁.app (U₂.obj x₂) = θ x₁ x₂ := fun x₁ =>
    hU₂.exists_natTrans hL (hF.1 _) (hG.1 _) (θ x₁) (hθ₂ x₁)
  choose γ₁ hγ₁ using h₁
  have hγ₁nat : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁),
      F.map (U₁.map f) ≫ γ₁ y₁ = γ₁ x₁ ≫ G.map (U₁.map f) := by
    intro x₁ y₁ f
    have := (hF.1 (U₁.obj x₁)).preservesEpimorphisms
    refine hU₂.natTrans_ext fun x₂ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hγ₁, hγ₁]
    exact hθ₁ f x₂
  have h₂ : ∀ p₂, ∃ γ₂ : F.flip.obj p₂ ⟶ G.flip.obj p₂,
      ∀ x₁, γ₂.app (U₁.obj x₁) = (γ₁ x₁).app p₂ := fun p₂ =>
    hU₁.exists_natTrans hL (hF.2 p₂) (hG.2 p₂) (fun x₁ => (γ₁ x₁).app p₂)
      (fun f => congrArg (fun t => t.app p₂) (hγ₁nat f))
  choose γ₂ hγ₂ using h₂
  have hγ₂nat : ∀ {p₂ q₂ : P₂} (g : p₂ ⟶ q₂),
      F.flip.map g ≫ γ₂ q₂ = γ₂ p₂ ≫ G.flip.map g := by
    intro p₂ q₂ g
    have := (hF.2 p₂).preservesEpimorphisms
    refine hU₁.natTrans_ext fun x₁ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hγ₂, hγ₂]
    exact (γ₁ x₁).naturality g
  refine ⟨{ app := fun p₁ =>
              { app := fun p₂ => (γ₂ p₂).app p₁
                naturality := fun p₂ q₂ g => congrArg (fun t => t.app p₁) (hγ₂nat g) }
            naturality := fun p₁ q₁ f => by
              ext p₂
              exact (γ₂ p₂).naturality f }, fun x₁ x₂ => ?_⟩
  change (γ₂ (U₂.obj x₂)).app (U₁.obj x₁) = θ x₁ x₂
  rw [hγ₂, hγ₁]

/-- Isomorphisms between the values of two functors of two variables, right exact linear in
each variable, at the pairs of objects in the images of two dense functors, natural in each
of the two objects, are the components of a natural isomorphism of the two functors. -/
theorem IsRexDense.exists_natIso₂ (hU₁ : IsRexDense k U₁) (hU₂ : IsRexDense k U₂)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {F G : P₁ ⥤ P₂ ⥤ L}
    (hF : IsRightExactBilinear k F) (hG : IsRightExactBilinear k G)
    (θ : ∀ x₁ x₂, (F.obj (U₁.obj x₁)).obj (U₂.obj x₂) ≅ (G.obj (U₁.obj x₁)).obj (U₂.obj x₂))
    (hθ₁ : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁) (x₂ : X₂),
      (F.map (U₁.map f)).app (U₂.obj x₂) ≫ (θ y₁ x₂).hom =
        (θ x₁ x₂).hom ≫ (G.map (U₁.map f)).app (U₂.obj x₂))
    (hθ₂ : ∀ (x₁ : X₁) {x₂ y₂ : X₂} (g : x₂ ⟶ y₂),
      (F.obj (U₁.obj x₁)).map (U₂.map g) ≫ (θ x₁ y₂).hom =
        (θ x₁ x₂).hom ≫ (G.obj (U₁.obj x₁)).map (U₂.map g)) :
    ∃ γ : F ≅ G, ∀ x₁ x₂, (γ.hom.app (U₁.obj x₁)).app (U₂.obj x₂) = (θ x₁ x₂).hom := by
  obtain ⟨γ, hγ⟩ := hU₁.exists_natTrans₂ hU₂ hL hF hG (fun x₁ x₂ => (θ x₁ x₂).hom) hθ₁ hθ₂
  obtain ⟨δ, hδ⟩ := hU₁.exists_natTrans₂ hU₂ hL hG hF (fun x₁ x₂ => (θ x₁ x₂).inv)
    (fun f x₂ => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₁])
    (fun x₁ _ _ g => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₂])
  refine ⟨⟨γ, δ, ?_, ?_⟩, hγ⟩
  · refine hU₁.natTrans_ext₂ hU₂ hF fun x₁ x₂ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hγ, hδ, Iso.hom_inv_id]
    rfl
  · refine hU₁.natTrans_ext₂ hU₂ hG fun x₁ x₂ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hγ, hδ, Iso.inv_hom_id]
    rfl

variable (k) in
/-- A functor of three variables, given in curried form, is right exact trilinear when it
is right exact linear in each variable, the other two being fixed. -/
def IsRightExactTrilinear (F : P₁ ⥤ P₂ ⥤ P₃ ⥤ L) : Prop :=
  (∀ p₁, IsRightExactBilinear k (F.obj p₁)) ∧
    ∀ p₂ p₃, IsRightExactLinear k ((F.flip.obj p₂).flip.obj p₃)

/-- A natural transformation of three variables out of a functor that is right exact linear
in each variable is determined by its components at the triples of objects in the images of
three dense functors. -/
theorem IsRexDense.natTrans_ext₃ (hU₁ : IsRexDense k U₁) (hU₂ : IsRexDense k U₂)
    (hU₃ : IsRexDense k U₃) {F G : P₁ ⥤ P₂ ⥤ P₃ ⥤ L} (hF : IsRightExactTrilinear k F)
    {γ γ' : F ⟶ G}
    (h : ∀ x₁ x₂ x₃, ((γ.app (U₁.obj x₁)).app (U₂.obj x₂)).app (U₃.obj x₃) =
      ((γ'.app (U₁.obj x₁)).app (U₂.obj x₂)).app (U₃.obj x₃)) : γ = γ' := by
  ext p₁ p₂ p₃
  have : ((F.flip.obj p₂).flip.obj p₃).PreservesEpimorphisms :=
    (hF.2 p₂ p₃).preservesEpimorphisms
  let τ : (F ⟶ G) → ((F.flip.obj p₂).flip.obj p₃ ⟶ (G.flip.obj p₂).flip.obj p₃) := fun δ =>
    { app := fun q₁ => ((δ.app q₁).app p₂).app p₃
      naturality := fun q₁ r₁ f => congrArg (fun t => (t.app p₂).app p₃) (δ.naturality f) }
  have h1 : τ γ = τ γ' := hU₁.natTrans_ext fun x₁ => by
    have h2 : γ.app (U₁.obj x₁) = γ'.app (U₁.obj x₁) :=
      hU₂.natTrans_ext₂ hU₃ (hF.1 _) (h x₁)
    exact congrArg (fun t => (t.app p₂).app p₃) h2
  exact congrArg (fun t => t.app p₁) h1

/-- Morphisms between the values of two functors of three variables, right exact linear in
each variable, at the triples of objects in the images of three dense functors, natural in
each of the three objects, are the components of a natural transformation of the two
functors. -/
theorem IsRexDense.exists_natTrans₃ (hU₁ : IsRexDense k U₁) (hU₂ : IsRexDense k U₂)
    (hU₃ : IsRexDense k U₃) (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    {F G : P₁ ⥤ P₂ ⥤ P₃ ⥤ L} (hF : IsRightExactTrilinear k F)
    (hG : IsRightExactTrilinear k G)
    (θ : ∀ x₁ x₂ x₃, ((F.obj (U₁.obj x₁)).obj (U₂.obj x₂)).obj (U₃.obj x₃) ⟶
      ((G.obj (U₁.obj x₁)).obj (U₂.obj x₂)).obj (U₃.obj x₃))
    (hθ₁ : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁) (x₂ : X₂) (x₃ : X₃),
      ((F.map (U₁.map f)).app (U₂.obj x₂)).app (U₃.obj x₃) ≫ θ y₁ x₂ x₃ =
        θ x₁ x₂ x₃ ≫ ((G.map (U₁.map f)).app (U₂.obj x₂)).app (U₃.obj x₃))
    (hθ₂ : ∀ (x₁ : X₁) {x₂ y₂ : X₂} (g : x₂ ⟶ y₂) (x₃ : X₃),
      ((F.obj (U₁.obj x₁)).map (U₂.map g)).app (U₃.obj x₃) ≫ θ x₁ y₂ x₃ =
        θ x₁ x₂ x₃ ≫ ((G.obj (U₁.obj x₁)).map (U₂.map g)).app (U₃.obj x₃))
    (hθ₃ : ∀ (x₁ : X₁) (x₂ : X₂) {x₃ y₃ : X₃} (h : x₃ ⟶ y₃),
      ((F.obj (U₁.obj x₁)).obj (U₂.obj x₂)).map (U₃.map h) ≫ θ x₁ x₂ y₃ =
        θ x₁ x₂ x₃ ≫ ((G.obj (U₁.obj x₁)).obj (U₂.obj x₂)).map (U₃.map h)) :
    ∃ γ : F ⟶ G, ∀ x₁ x₂ x₃,
      ((γ.app (U₁.obj x₁)).app (U₂.obj x₂)).app (U₃.obj x₃) = θ x₁ x₂ x₃ := by
  have h₁ : ∀ x₁, ∃ γ₁ : F.obj (U₁.obj x₁) ⟶ G.obj (U₁.obj x₁),
      ∀ x₂ x₃, (γ₁.app (U₂.obj x₂)).app (U₃.obj x₃) = θ x₁ x₂ x₃ := fun x₁ =>
    hU₂.exists_natTrans₂ hU₃ hL (hF.1 _) (hG.1 _) (θ x₁) (hθ₂ x₁) (hθ₃ x₁)
  choose γ₁ hγ₁ using h₁
  have hγ₁nat : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁),
      F.map (U₁.map f) ≫ γ₁ y₁ = γ₁ x₁ ≫ G.map (U₁.map f) := by
    intro x₁ y₁ f
    refine hU₂.natTrans_ext₂ hU₃ (hF.1 _) fun x₂ x₃ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, hγ₁, hγ₁]
    exact hθ₁ f x₂ x₃
  have h₂ : ∀ p₂ p₃, ∃ γ₂ : (F.flip.obj p₂).flip.obj p₃ ⟶ (G.flip.obj p₂).flip.obj p₃,
      ∀ x₁, γ₂.app (U₁.obj x₁) = ((γ₁ x₁).app p₂).app p₃ := fun p₂ p₃ =>
    hU₁.exists_natTrans hL (hF.2 p₂ p₃) (hG.2 p₂ p₃) (fun x₁ => ((γ₁ x₁).app p₂).app p₃)
      (fun f => congrArg (fun t => (t.app p₂).app p₃) (hγ₁nat f))
  choose γ₂ hγ₂ using h₂
  have hnat₂ : ∀ (p₁ : P₁) {p₂ q₂ : P₂} (g : p₂ ⟶ q₂) (p₃ : P₃),
      ((F.obj p₁).map g).app p₃ ≫ (γ₂ q₂ p₃).app p₁ =
        (γ₂ p₂ p₃).app p₁ ≫ ((G.obj p₁).map g).app p₃ := by
    intro p₁ p₂ q₂ g p₃
    have := (hF.2 p₂ p₃).preservesEpimorphisms
    let a : (F.flip.obj p₂).flip.obj p₃ ⟶ (F.flip.obj q₂).flip.obj p₃ :=
      ((flipFunctor _ _ _).map (F.flip.map g)).app p₃
    let b : (G.flip.obj p₂).flip.obj p₃ ⟶ (G.flip.obj q₂).flip.obj p₃ :=
      ((flipFunctor _ _ _).map (G.flip.map g)).app p₃
    have e : a ≫ γ₂ q₂ p₃ = γ₂ p₂ p₃ ≫ b := hU₁.natTrans_ext fun x₁ => by
      rw [NatTrans.comp_app, NatTrans.comp_app, hγ₂, hγ₂]
      exact congrArg (fun t => t.app p₃) ((γ₁ x₁).naturality g)
    exact congrArg (fun t => t.app p₁) e
  have hnat₃ : ∀ (p₁ : P₁) (p₂ : P₂) {p₃ q₃ : P₃} (h : p₃ ⟶ q₃),
      ((F.obj p₁).obj p₂).map h ≫ (γ₂ p₂ q₃).app p₁ =
        (γ₂ p₂ p₃).app p₁ ≫ ((G.obj p₁).obj p₂).map h := by
    intro p₁ p₂ p₃ q₃ h
    have := (hF.2 p₂ p₃).preservesEpimorphisms
    have e : (F.flip.obj p₂).flip.map h ≫ γ₂ p₂ q₃ = γ₂ p₂ p₃ ≫ (G.flip.obj p₂).flip.map h :=
      hU₁.natTrans_ext fun x₁ => by
        rw [NatTrans.comp_app, NatTrans.comp_app, hγ₂, hγ₂]
        exact ((γ₁ x₁).app p₂).naturality h
    exact congrArg (fun t => t.app p₁) e
  refine ⟨{ app := fun p₁ =>
              { app := fun p₂ =>
                  { app := fun p₃ => (γ₂ p₂ p₃).app p₁
                    naturality := fun p₃ q₃ h => hnat₃ p₁ p₂ h }
                naturality := fun p₂ q₂ g => by
                  ext p₃
                  exact hnat₂ p₁ g p₃ }
            naturality := fun p₁ q₁ f => by
              ext p₂ p₃
              exact (γ₂ p₂ p₃).naturality f }, fun x₁ x₂ x₃ => ?_⟩
  change (γ₂ (U₂.obj x₂) (U₃.obj x₃)).app (U₁.obj x₁) = θ x₁ x₂ x₃
  rw [hγ₂, hγ₁]

/-- Isomorphisms between the values of two functors of three variables, right exact linear
in each variable, at the triples of objects in the images of three dense functors, natural
in each of the three objects, are the components of a natural isomorphism of the two
functors. -/
theorem IsRexDense.exists_natIso₃ (hU₁ : IsRexDense k U₁) (hU₂ : IsRexDense k U₂)
    (hU₃ : IsRexDense k U₃) (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    {F G : P₁ ⥤ P₂ ⥤ P₃ ⥤ L} (hF : IsRightExactTrilinear k F)
    (hG : IsRightExactTrilinear k G)
    (θ : ∀ x₁ x₂ x₃, ((F.obj (U₁.obj x₁)).obj (U₂.obj x₂)).obj (U₃.obj x₃) ≅
      ((G.obj (U₁.obj x₁)).obj (U₂.obj x₂)).obj (U₃.obj x₃))
    (hθ₁ : ∀ {x₁ y₁ : X₁} (f : x₁ ⟶ y₁) (x₂ : X₂) (x₃ : X₃),
      ((F.map (U₁.map f)).app (U₂.obj x₂)).app (U₃.obj x₃) ≫ (θ y₁ x₂ x₃).hom =
        (θ x₁ x₂ x₃).hom ≫ ((G.map (U₁.map f)).app (U₂.obj x₂)).app (U₃.obj x₃))
    (hθ₂ : ∀ (x₁ : X₁) {x₂ y₂ : X₂} (g : x₂ ⟶ y₂) (x₃ : X₃),
      ((F.obj (U₁.obj x₁)).map (U₂.map g)).app (U₃.obj x₃) ≫ (θ x₁ y₂ x₃).hom =
        (θ x₁ x₂ x₃).hom ≫ ((G.obj (U₁.obj x₁)).map (U₂.map g)).app (U₃.obj x₃))
    (hθ₃ : ∀ (x₁ : X₁) (x₂ : X₂) {x₃ y₃ : X₃} (h : x₃ ⟶ y₃),
      ((F.obj (U₁.obj x₁)).obj (U₂.obj x₂)).map (U₃.map h) ≫ (θ x₁ x₂ y₃).hom =
        (θ x₁ x₂ x₃).hom ≫ ((G.obj (U₁.obj x₁)).obj (U₂.obj x₂)).map (U₃.map h)) :
    ∃ γ : F ≅ G, ∀ x₁ x₂ x₃,
      ((γ.hom.app (U₁.obj x₁)).app (U₂.obj x₂)).app (U₃.obj x₃) = (θ x₁ x₂ x₃).hom := by
  obtain ⟨γ, hγ⟩ := hU₁.exists_natTrans₃ hU₂ hU₃ hL hF hG (fun x₁ x₂ x₃ => (θ x₁ x₂ x₃).hom)
    hθ₁ hθ₂ hθ₃
  obtain ⟨δ, hδ⟩ := hU₁.exists_natTrans₃ hU₂ hU₃ hL hG hF (fun x₁ x₂ x₃ => (θ x₁ x₂ x₃).inv)
    (fun f x₂ x₃ => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₁])
    (fun x₁ _ _ g x₃ => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₂])
    (fun x₁ x₂ _ _ h => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₃])
  refine ⟨⟨γ, δ, ?_, ?_⟩, hγ⟩
  · refine hU₁.natTrans_ext₃ hU₂ hU₃ hF fun x₁ x₂ x₃ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, hγ, hδ, Iso.hom_inv_id]
    rfl
  · refine hU₁.natTrans_ext₃ hU₂ hU₃ hG fun x₁ x₂ x₃ => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, hγ, hδ, Iso.inv_hom_id]
    rfl

/-- Isomorphisms between the values of two right exact linear functors at the objects in the
image of a dense functor, natural in these objects, are the components of a natural
isomorphism of the two functors. -/
theorem IsRexDense.exists_natIso (hU : IsRexDense k U₁)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {F G : P₁ ⥤ L}
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G)
    (θ : ∀ x, F.obj (U₁.obj x) ≅ G.obj (U₁.obj x))
    (hθ : ∀ {x y : X₁} (f : x ⟶ y),
      F.map (U₁.map f) ≫ (θ y).hom = (θ x).hom ≫ G.map (U₁.map f)) :
    ∃ γ : F ≅ G, ∀ x, γ.hom.app (U₁.obj x) = (θ x).hom := by
  obtain ⟨γ, hγ⟩ := hU.exists_natTrans hL hF hG (fun x => (θ x).hom) hθ
  obtain ⟨δ, hδ⟩ := hU.exists_natTrans hL hG hF (fun x => (θ x).inv)
    (fun f => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ])
  have := hF.preservesEpimorphisms
  have := hG.preservesEpimorphisms
  refine ⟨⟨γ, δ, ?_, ?_⟩, hγ⟩
  · refine hU.natTrans_ext fun x => ?_
    rw [NatTrans.comp_app, hγ, hδ, Iso.hom_inv_id]
    rfl
  · refine hU.natTrans_ext fun x => ?_
    rw [NatTrans.comp_app, hγ, hδ, Iso.inv_hom_id]
    rfl

section Trilinear

variable {P₁₂ : Type u} [Category.{v} P₁₂] [Preadditive P₁₂] [Linear k P₁₂]
variable {P₂₃ : Type u} [Category.{v} P₂₃] [Preadditive P₂₃] [Linear k P₂₃]

/-- The functor of three variables `(p₁, p₂, p₃) ↦ G (F (p₁, p₂), p₃)` is right exact linear
in each variable when `F` and `G` are right exact linear in each variable. -/
theorem IsRightExactBilinear.bifunctorComp₁₂ {F : P₁ ⥤ P₂ ⥤ P₁₂} {G : P₁₂ ⥤ P₃ ⥤ L}
    (hF : IsRightExactBilinear k F) (hG : IsRightExactBilinear k G) :
    IsRightExactTrilinear k (bifunctorComp₁₂ F G) := by
  refine ⟨fun p₁ => ⟨fun p₂ => ?_, fun p₃ => ?_⟩, fun p₂ p₃ => ?_⟩
  · exact IsRightExactLinear.of_iso (F := G.obj ((F.obj p₁).obj p₂))
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)) (hG.1 _)
  · exact IsRightExactLinear.of_iso (F := F.obj p₁ ⋙ G.flip.obj p₃)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
      ((hF.1 p₁).comp (hG.2 p₃))
  · exact IsRightExactLinear.of_iso (F := F.flip.obj p₂ ⋙ G.flip.obj p₃)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
      ((hF.2 p₂).comp (hG.2 p₃))

/-- The functor of three variables `(p₁, p₂, p₃) ↦ F (p₁, G (p₂, p₃))` is right exact linear
in each variable when `F` and `G` are right exact linear in each variable. -/
theorem IsRightExactBilinear.bifunctorComp₂₃ {F : P₁ ⥤ P₂₃ ⥤ L} {G : P₂ ⥤ P₃ ⥤ P₂₃}
    (hF : IsRightExactBilinear k F) (hG : IsRightExactBilinear k G) :
    IsRightExactTrilinear k (bifunctorComp₂₃ F G) := by
  refine ⟨fun p₁ => ⟨fun p₂ => ?_, fun p₃ => ?_⟩, fun p₂ p₃ => ?_⟩
  · exact IsRightExactLinear.of_iso (F := G.obj p₂ ⋙ F.obj p₁)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
      ((hG.1 p₂).comp (hF.1 p₁))
  · exact IsRightExactLinear.of_iso (F := G.flip.obj p₃ ⋙ F.obj p₁)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
      ((hG.2 p₃).comp (hF.1 p₁))
  · exact IsRightExactLinear.of_iso (F := F.flip.obj ((G.obj p₂).obj p₃))
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)) (hF.2 _)

end Trilinear

end Extension

end TensorCat
