/-
The universal property of a bilinear functor on finitely generated modules whose value at
the pair of rings is the ring of the target.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Bifunctor
import Canon.Lemmas.TensorCat.FiniteModules.EilenbergWatts
import Canon.Lemmas.TensorCat.RightExactLinear
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Bilinear functors on finitely generated modules factor through `A ⊗ B`-modules

Let `A`, `B` and `R` be finite-dimensional algebras over a field `k` and let
`T : FGModuleCat A ⥤ FGModuleCat B ⥤ FGModuleCat R` be right exact and `k`-linear in each
variable. Suppose given an isomorphism `i : T (A, B) ≅ R` of `R`-modules and a homomorphism
of algebras `φ : A ⊗[k] B → R` such that `i` carries the right multiplications by `a` and by
`b` in the two variables to the right multiplications by `φ (a ⊗ 1)` and `φ (1 ⊗ b)`. For
every `k`-linear target category `L` with finite colimits whose morphisms live in the
universe of the algebras, composition with `T` takes right exact linear functors on
`FGModuleCat R` to right exact bilinear functors on `FGModuleCat A × FGModuleCat B`, and:

* `natTrans_ext_of_whiskerLeft`: a natural transformation `G ⟶ G'` is determined by its
  composite with `T`;
* `exists_natTrans_of_whiskerLeft`: when `φ` is surjective, every natural transformation
  between the composites comes from one between `G` and `G'`;
* `exists_functor_of_bilinear_of_action`: a right exact bilinear functor `F` is a composite
  of `T` and a right exact linear functor as soon as the two right actions of `A` and of `B`
  on the object `F (A, B)` come from a right action of `R` along `φ`;
* `exists_functor_of_bilinear`: when `φ` is an isomorphism, every right exact bilinear
  functor is such a composite.

The last two statements apply the Eilenberg–Watts construction to the object `F (A, B)`
with the right action that the two variables of `F` give (`functorAction`).

With `φ` an isomorphism the hypotheses hold for the tensor product of modules over two
algebras, with `R = A ⊗ B`, and for the tensor product of vector spaces, with `A = B = R = k`
(`curriedTensorUnitIso`). With `φ` the quotient map `A ⊗[k] B → A ⊗[S] B`, for algebras `A`
and `B` over a commutative `k`-algebra `S`, they hold for the tensor product of modules over
`S` (`Canon.Lemmas.TensorCat.CommModules.Relative`).
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

universe v w u₂

namespace TensorCat.FiniteModules

section FunctorAction

variable (k : Type w) [Field k] {R : Type v} [Ring R] [Algebra k R]

/-- Right multiplication by `1` is the identity. -/
theorem mulRight_one : mulRight (1 : R) = 𝟙 (FGModuleCat.of R R) :=
  hom_ring_ext (one_smul R (1 : R))

/-- Right multiplication by a product is the composite of the right multiplications. -/
theorem mulRight_mul (r s : R) : mulRight (r * s) = mulRight r ≫ mulRight s :=
  hom_ring_ext (by
    change (1 : R) • (r * s) = ((1 : R) • r) • s
    rw [one_smul, one_smul, smul_eq_mul])

/-- Right multiplication by `0` is the zero morphism. -/
theorem mulRight_zero : mulRight (0 : R) = 0 :=
  hom_ring_ext (smul_zero (1 : R))

/-- Right multiplication by a sum is the sum of the right multiplications. -/
theorem mulRight_add (r s : R) : mulRight (r + s) = mulRight r + mulRight s :=
  hom_ring_ext (smul_add (1 : R) r s)

open ModuleCat in
/-- Right multiplication by a scalar of the ground field is the scalar multiple of the
identity. -/
theorem mulRight_algebraMap (c : k) :
    mulRight (algebraMap k R c) = c • 𝟙 (FGModuleCat.of R R) :=
  hom_ring_ext (by
    change (1 : R) • algebraMap k R c = algebraMap k R c • (1 : R)
    rw [smul_eq_mul, smul_eq_mul, one_mul, mul_one])

variable {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]

open ModuleCat in
/-- A `k`-linear additive functor `H` on finitely generated `R`-modules makes `R` act on the
object `H R` from the right, `r` acting as the image of right multiplication by `r`. -/
noncomputable def functorAction (H : FGModuleCat.{v} R ⥤ L) [H.Additive] [H.Linear k] :
    R →ₐ[k] (End (H.obj (FGModuleCat.of R R)))ᵐᵒᵖ where
  toFun r := MulOpposite.op (H.map (mulRight r))
  map_one' := by
    rw [mulRight_one, H.map_id]
    rfl
  map_mul' r s := by
    rw [mulRight_mul, H.map_comp]
    rfl
  map_zero' := by
    rw [mulRight_zero, H.map_zero]
    rfl
  map_add' r s := by
    rw [mulRight_add, H.map_add]
    rfl
  commutes' c := by
    rw [mulRight_algebraMap, H.map_smul, H.map_id]
    rfl

/-- The action of `r` on `H R` is the image under `H` of right multiplication by `r`. -/
theorem functorAction_apply (H : FGModuleCat.{v} R ⥤ L) [H.Additive] [H.Linear k] (r : R) :
    (functorAction k H r).unop = H.map (mulRight r) := rfl

end FunctorAction

section Universal

variable (k : Type w) [Field k] {A B R : Type v} [Ring A] [Ring B] [Ring R]
variable [Algebra k A] [Algebra k B] [Algebra k R]
variable {L : Type (v + 1)} [Category.{v} L] [Preadditive L]
variable {T : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ FGModuleCat.{v} R}
variable (i : (T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅ FGModuleCat.of R R)
variable (φ : A ⊗[k] B →ₐ[k] R)

include i φ in
/-- Let `T` be a functor of two variables with `T (A, B) ≅ R`, such that the right
multiplications by `a` and by `b` on the two variables correspond to the right
multiplications by the images of `a ⊗ 1` and `1 ⊗ b` under a surjective homomorphism of
algebras `A ⊗ B → R`. Then a map between the values of two additive functors at `T (A, B)`
that commutes with the images of the right multiplications in both variables commutes with
the images of all endomorphisms of `T (A, B)`. -/
theorem commute_map_of_commute_mulRight (hφ : Function.Surjective φ)
    {G G' : FGModuleCat.{v} R ⥤ L} [G.Additive] [G'.Additive]
    (hA : ∀ a : A, (T.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (φ (a ⊗ₜ[k] (1 : B))))
    (hB : ∀ b : B, (T.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (φ ((1 : A) ⊗ₜ[k] b)))
    {f : G.obj ((T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)) ⟶
      G'.obj ((T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B))}
    (hfA : ∀ a : A, G.map ((T.map (mulRight a)).app (FGModuleCat.of B B)) ≫ f =
      f ≫ G'.map ((T.map (mulRight a)).app (FGModuleCat.of B B)))
    (hfB : ∀ b : B, G.map ((T.obj (FGModuleCat.of A A)).map (mulRight b)) ≫ f =
      f ≫ G'.map ((T.obj (FGModuleCat.of A A)).map (mulRight b)))
    (e : (T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ⟶
      (T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)) :
    G.map e ≫ f = f ≫ G'.map e := by
  have key : ∀ t : A ⊗[k] B, G.map (i.hom ≫ mulRight (φ t) ≫ i.inv) ≫ f =
      f ≫ G'.map (i.hom ≫ mulRight (φ t) ≫ i.inv) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, mulRight_zero, zero_comp, comp_zero, G.map_zero, G'.map_zero, zero_comp,
        comp_zero]
    | tmul a b =>
      have h1 : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h2 : i.hom ≫ mulRight (φ (a ⊗ₜ[k] b)) ≫ i.inv =
          (T.map (mulRight a)).app (FGModuleCat.of B B) ≫
            (T.obj (FGModuleCat.of A A)).map (mulRight b) := by
        rw [h1, map_mul, mulRight_mul, Category.assoc, ← Category.assoc i.hom, ← hA a,
          Category.assoc, ← Category.assoc i.hom, ← hB b, Category.assoc, i.hom_inv_id,
          Category.comp_id]
      rw [h2, G.map_comp, G'.map_comp, Category.assoc, hfB, ← Category.assoc, hfA,
        Category.assoc]
    | add t t' ht ht' =>
      rw [map_add, mulRight_add, Preadditive.add_comp, Preadditive.comp_add, G.map_add,
        G'.map_add, Preadditive.add_comp, Preadditive.comp_add, ht, ht']
  obtain ⟨t, ht⟩ := hφ ((i.inv ≫ e ≫ i.hom).hom.hom (1 : R))
  have he : e = i.hom ≫ mulRight (φ t) ≫ i.inv := by
    rw [ht, ← eq_mulRight]
    simp
  rw [he]
  exact key t

include i in
/-- Let `T` be a functor of two variables with `T (A, B) ≅ R`. A natural transformation
between functors on finitely generated `R`-modules, the first of which is additive and right
exact, is determined by its composite with `T`. -/
theorem natTrans_ext_of_whiskerLeft [IsNoetherianRing R] {G G' : FGModuleCat.{v} R ⥤ L}
    [G.Additive] [PreservesFiniteColimits G] {θ θ' : G ⟶ G'}
    (h : Functor.whiskerLeft T ((Functor.whiskeringRight _ _ L).map θ) =
      Functor.whiskerLeft T ((Functor.whiskeringRight _ _ L).map θ')) : θ = θ' :=
  natTrans_ext_of_app_iso i
    (congrArg (fun t => (t.app (FGModuleCat.of A A)).app (FGModuleCat.of B B)) h)

variable [Module.Finite k A] [Module.Finite k B] [Module.Finite k R] [Linear k L]

include i φ in
/-- Let `T` be a right exact bilinear functor of two variables with `T (A, B) ≅ R`,
compatibly with the right multiplications through a surjective homomorphism of algebras
`A ⊗ B → R`. Every natural transformation between the composites of `T` with two right exact
linear functors `G` and `G'` comes from a natural transformation `G ⟶ G'`. -/
theorem exists_natTrans_of_whiskerLeft (hφ : Function.Surjective φ)
    (hT : IsRightExactBilinear k T)
    (hA : ∀ a : A, (T.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (φ (a ⊗ₜ[k] (1 : B))))
    (hB : ∀ b : B, (T.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (φ ((1 : A) ⊗ₜ[k] b)))
    {G G' : FGModuleCat.{v} R ⥤ L} (hG : IsRightExactLinear k G) (hG' : G'.Additive)
    (η : T ⋙ (Functor.whiskeringRight _ _ L).obj G ⟶
      T ⋙ (Functor.whiskeringRight _ _ L).obj G') :
    ∃ θ : G ⟶ G', Functor.whiskerLeft T ((Functor.whiskeringRight _ _ L).map θ) = η := by
  have hA' : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hB' : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hR : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  obtain ⟨hadd, hlin, hcolim⟩ := hG
  have hfA : ∀ a : A, G.map ((T.map (mulRight a)).app (FGModuleCat.of B B)) ≫
      (η.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) =
      (η.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) ≫
        G'.map ((T.map (mulRight a)).app (FGModuleCat.of B B)) := fun a =>
    congrArg (fun t => t.app (FGModuleCat.of B B)) (η.naturality (mulRight a))
  have hfB : ∀ b : B, G.map ((T.obj (FGModuleCat.of A A)).map (mulRight b)) ≫
      (η.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) =
      (η.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) ≫
        G'.map ((T.obj (FGModuleCat.of A A)).map (mulRight b)) := fun b =>
    (η.app (FGModuleCat.of A A)).naturality (mulRight b)
  obtain ⟨θ, hθ⟩ := exists_natTrans_of_commute_iso (G := G) (G' := G') i
    (commute_map_of_commute_mulRight k i φ hφ hA hB hfA hfB)
  refine ⟨θ, ?_⟩
  have h1 : ∀ X, IsRightExactLinear k ((T ⋙ (Functor.whiskeringRight _ _ L).obj G).obj X) :=
    fun X => (hT.1 X).comp ⟨hadd, hlin, hcolim⟩
  have h2 : ∀ Y,
      IsRightExactLinear k ((T ⋙ (Functor.whiskeringRight _ _ L).obj G).flip.obj Y) :=
    fun Y => (hT.2 Y).comp ⟨hadd, hlin, hcolim⟩
  exact natTrans_ext_of_app_ring₂ (h1 _).1 (h1 _).2.2 (fun Y => (h2 Y).1)
    (fun Y => (h2 Y).2.2) hθ

include i φ in
/-- Let `T` be a right exact bilinear functor of two variables with `T (A, B) ≅ R`,
compatibly with the right multiplications through a homomorphism of algebras `A ⊗ B → R`,
and let `L` be a `k`-linear category with finite colimits. Let `F` be a right exact bilinear
functor from finitely generated `A`-modules and `B`-modules to `L`, and let the algebra `R`
act on the object `F (A, B)` from the right so that the images of `a ⊗ 1` and of `1 ⊗ b` act
as the images under `F` of the right multiplications by `a` and by `b`. Then `F` is
isomorphic to the composite of `T` with a right exact linear functor on finitely generated
`R`-modules. -/
theorem exists_functor_of_bilinear_of_action [HasFiniteColimits L]
    (hT : IsRightExactBilinear k T)
    (hA : ∀ a : A, (T.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (φ (a ⊗ₜ[k] (1 : B))))
    (hB : ∀ b : B, (T.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (φ ((1 : A) ⊗ₜ[k] b)))
    {F : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ L} (hF : IsRightExactBilinear k F)
    (act : R →ₐ[k] (End ((F.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)))ᵐᵒᵖ)
    (hactA : ∀ a : A, (act (φ (a ⊗ₜ[k] (1 : B)))).unop =
      (F.map (mulRight a)).app (FGModuleCat.of B B))
    (hactB : ∀ b : B, (act (φ ((1 : A) ⊗ₜ[k] b))).unop =
      (F.obj (FGModuleCat.of A A)).map (mulRight b)) :
    ∃ G : FGModuleCat.{v} R ⥤ L, IsRightExactLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight _ _ L).obj G ≅ F) := by
  have hA' : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hB' : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hR : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  obtain ⟨h1, h2⟩ := hF
  let Z : L := (F.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)
  obtain ⟨G, e, hGadd, hGlin, hGcolim, hGe⟩ := exists_functor_of_action k Z act
  have hG : IsRightExactLinear k G := ⟨hGadd, hGlin, hGcolim⟩
  have g1 : ∀ X, IsRightExactLinear k ((T ⋙ (Functor.whiskeringRight _ _ L).obj G).obj X) :=
    fun X => (hT.1 X).comp hG
  have g2 : ∀ Y,
      IsRightExactLinear k ((T ⋙ (Functor.whiskeringRight _ _ L).obj G).flip.obj Y) :=
    fun Y => (hT.2 Y).comp hG
  let φ₀ : G.obj ((T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)) ⟶ Z :=
    G.map i.hom ≫ e.hom
  let ψ₀ : Z ⟶ G.obj ((T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)) :=
    e.inv ≫ G.map i.inv
  have hφψ : φ₀ ≫ ψ₀ = 𝟙 _ := by
    change (G.map i.hom ≫ e.hom) ≫ e.inv ≫ G.map i.inv = 𝟙 _
    rw [Category.assoc, e.hom_inv_id_assoc, ← G.map_comp, i.hom_inv_id, G.map_id]
  have hψφ : ψ₀ ≫ φ₀ = 𝟙 _ := by
    change (e.inv ≫ G.map i.inv) ≫ G.map i.hom ≫ e.hom = 𝟙 _
    rw [Category.assoc, ← G.map_comp_assoc, i.inv_hom_id, G.map_id, Category.id_comp,
      e.inv_hom_id]
  have cA : ∀ eA : FGModuleCat.of A A ⟶ FGModuleCat.of A A,
      G.map ((T.map eA).app (FGModuleCat.of B B)) ≫ φ₀ =
        φ₀ ≫ (F.map eA).app (FGModuleCat.of B B) := by
    intro eA
    rw [eq_mulRight eA]
    calc G.map ((T.map (mulRight (eA.hom.hom (1 : A)))).app (FGModuleCat.of B B)) ≫
          G.map i.hom ≫ e.hom
        = G.map i.hom ≫ G.map (mulRight (φ (eA.hom.hom (1 : A) ⊗ₜ[k] (1 : B)))) ≫ e.hom := by
          rw [← G.map_comp_assoc, hA, G.map_comp_assoc]
      _ = (G.map i.hom ≫ e.hom) ≫
            (F.map (mulRight (eA.hom.hom (1 : A)))).app (FGModuleCat.of B B) := by
          rw [hGe, hactA, Category.assoc]
  have cB : ∀ eB : FGModuleCat.of B B ⟶ FGModuleCat.of B B,
      G.map ((T.obj (FGModuleCat.of A A)).map eB) ≫ φ₀ =
        φ₀ ≫ (F.obj (FGModuleCat.of A A)).map eB := by
    intro eB
    rw [eq_mulRight eB]
    calc G.map ((T.obj (FGModuleCat.of A A)).map (mulRight (eB.hom.hom (1 : B)))) ≫
          G.map i.hom ≫ e.hom
        = G.map i.hom ≫ G.map (mulRight (φ ((1 : A) ⊗ₜ[k] eB.hom.hom (1 : B)))) ≫ e.hom := by
          rw [← G.map_comp_assoc, hB, G.map_comp_assoc]
      _ = (G.map i.hom ≫ e.hom) ≫
            (F.obj (FGModuleCat.of A A)).map (mulRight (eB.hom.hom (1 : B))) := by
          rw [hGe, hactB, Category.assoc]
  have cA' : ∀ eA : FGModuleCat.of A A ⟶ FGModuleCat.of A A,
      (F.map eA).app (FGModuleCat.of B B) ≫ ψ₀ =
        ψ₀ ≫ G.map ((T.map eA).app (FGModuleCat.of B B)) := by
    intro eA
    have h := congrArg (fun t => ψ₀ ≫ t ≫ ψ₀) (cA eA)
    simp only [Category.assoc] at h
    rw [hφψ, Category.comp_id, ← Category.assoc ψ₀ φ₀, hψφ, Category.id_comp] at h
    exact h.symm
  have cB' : ∀ eB : FGModuleCat.of B B ⟶ FGModuleCat.of B B,
      (F.obj (FGModuleCat.of A A)).map eB ≫ ψ₀ =
        ψ₀ ≫ G.map ((T.obj (FGModuleCat.of A A)).map eB) := by
    intro eB
    have h := congrArg (fun t => ψ₀ ≫ t ≫ ψ₀) (cB eB)
    simp only [Category.assoc] at h
    rw [hφψ, Category.comp_id, ← Category.assoc ψ₀ φ₀, hψφ, Category.id_comp] at h
    exact h.symm
  obtain ⟨α, hα⟩ := exists_natTrans_of_commute₂
    (F := T ⋙ (Functor.whiskeringRight _ _ L).obj G) (F' := F)
    (g1 _).1 (g1 _).2.2 (fun Y => (g2 Y).1) (fun Y => (g2 Y).2.2) (h1 _).1
    (fun Y => (h2 Y).1) (φ := φ₀) cA cB
  obtain ⟨β, hβ⟩ := exists_natTrans_of_commute₂ (F := F)
    (F' := T ⋙ (Functor.whiskeringRight _ _ L).obj G)
    (h1 _).1 (h1 _).2.2 (fun Y => (h2 Y).1) (fun Y => (h2 Y).2.2) (g1 _).1
    (fun Y => (g2 Y).1) (φ := ψ₀) cA' cB'
  refine ⟨G, hG, ⟨⟨α, β, ?_, ?_⟩⟩⟩
  · refine natTrans_ext_of_app_ring₂ (g1 _).1 (g1 _).2.2 (fun Y => (g2 Y).1)
      (fun Y => (g2 Y).2.2) ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, hφψ]
    rfl
  · refine natTrans_ext_of_app_ring₂ (h1 _).1 (h1 _).2.2 (fun Y => (h2 Y).1)
      (fun Y => (h2 Y).2.2) ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hβ, hα, hψφ]
    rfl

include i in
/-- Let `T` be a right exact bilinear functor of two variables with `T (A, B) ≅ R`,
compatibly with the right multiplications through an isomorphism `A ⊗ B ≃ R`, and let `L`
be a `k`-linear category with finite colimits. Every right exact bilinear functor `F` from
finitely generated `A`-modules and `B`-modules to `L` is isomorphic to the composite of `T`
with a right exact linear functor on finitely generated `R`-modules. -/
theorem exists_functor_of_bilinear [HasFiniteColimits L] (φ : A ⊗[k] B ≃ₐ[k] R)
    (hT : IsRightExactBilinear k T)
    (hA : ∀ a : A, (T.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (φ (a ⊗ₜ[k] (1 : B))))
    (hB : ∀ b : B, (T.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (φ ((1 : A) ⊗ₜ[k] b)))
    {F : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ L} (hF : IsRightExactBilinear k F) :
    ∃ G : FGModuleCat.{v} R ⥤ L, IsRightExactLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight _ _ L).obj G ≅ F) := by
  have hH1 : (F.flip.obj (FGModuleCat.of B B)).Additive := (hF.2 _).1
  have hH1' : (F.flip.obj (FGModuleCat.of B B)).Linear k := (hF.2 _).2.1
  have hH2 : (F.obj (FGModuleCat.of A A)).Additive := (hF.1 _).1
  have hH2' : (F.obj (FGModuleCat.of A A)).Linear k := (hF.1 _).2.1
  let Z : L := (F.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)
  let fA : A →ₐ[k] (End Z)ᵐᵒᵖ := functorAction k (F.flip.obj (FGModuleCat.of B B))
  let fB : B →ₐ[k] (End Z)ᵐᵒᵖ := functorAction k (F.obj (FGModuleCat.of A A))
  have hcomm : ∀ (a : A) (b : B), Commute (fA a) (fB b) := fun a b =>
    congrArg MulOpposite.op ((F.map (mulRight a)).naturality (mulRight b)).symm
  let act : R →ₐ[k] (End Z)ᵐᵒᵖ :=
    (Algebra.TensorProduct.lift fA fB hcomm).comp φ.symm.toAlgHom
  refine exists_functor_of_bilinear_of_action k i φ.toAlgHom hT hA hB hF act (fun a => ?_)
    fun b => ?_
  · have h : act (φ (a ⊗ₜ[k] (1 : B))) = fA a := by
      change Algebra.TensorProduct.lift fA fB hcomm (φ.symm (φ (a ⊗ₜ[k] (1 : B)))) = fA a
      have h1 : fB 1 = 1 := map_one fB
      rw [φ.symm_apply_apply, Algebra.TensorProduct.lift_tmul, h1, mul_one]
    exact congrArg MulOpposite.unop h
  · have h : act (φ ((1 : A) ⊗ₜ[k] b)) = fB b := by
      change Algebra.TensorProduct.lift fA fB hcomm (φ.symm (φ ((1 : A) ⊗ₜ[k] b))) = fB b
      have h1 : fA 1 = 1 := map_one fA
      rw [φ.symm_apply_apply, Algebra.TensorProduct.lift_tmul, h1, one_mul]
    exact congrArg MulOpposite.unop h

end Universal

section Vect

variable (k : Type w) [Field k]

/-- The tensor square of the one-dimensional vector space `k` is `k`, by multiplication. -/
noncomputable def curriedTensorUnitIso :
    ((curriedTensor (FGModuleCat.{w} k)).obj (FGModuleCat.of k k)).obj (FGModuleCat.of k k) ≅
      FGModuleCat.of k k :=
  LinearEquiv.toFGModuleCatIso (TensorProduct.lid k k)

/-- Multiplication by `a` on the first factor of `k ⊗ k` corresponds to multiplication by
the image of `a ⊗ 1` on `k`. -/
theorem curriedTensor_map_mulRight_comp_unitIso (a : k) :
    ((curriedTensor (FGModuleCat.{w} k)).map (mulRight a)).app (FGModuleCat.of k k) ≫
        (curriedTensorUnitIso k).hom =
      (curriedTensorUnitIso k).hom ≫
        mulRight (Algebra.TensorProduct.lid k k (a ⊗ₜ[k] (1 : k))) := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change (x • a) • y = (x • y) • (a • (1 : k))
  simp only [smul_eq_mul]
  ring

/-- Multiplication by `b` on the second factor of `k ⊗ k` corresponds to multiplication by
the image of `1 ⊗ b` on `k`. -/
theorem curriedTensor_obj_map_mulRight_comp_unitIso (b : k) :
    ((curriedTensor (FGModuleCat.{w} k)).obj (FGModuleCat.of k k)).map (mulRight b) ≫
        (curriedTensorUnitIso k).hom =
      (curriedTensorUnitIso k).hom ≫
        mulRight (Algebra.TensorProduct.lid k k ((1 : k) ⊗ₜ[k] b)) := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change x • (y • b) = (x • y) • ((1 : k) • b)
  simp only [smul_eq_mul]
  ring

end Vect

end TensorCat.FiniteModules
