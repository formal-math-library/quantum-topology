/-
Over vector spaces, every natural transformation between balanced functors is balanced, and
every right exact bilinear functor has exactly one balancing.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.Balanced
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Balanced functors over vector spaces

Let the monoidal category `FGModuleCat k` of finite-dimensional vector spaces act on `M`
from the right and on `N` from the left. A balancing of a right exact bilinear functor
`M × N → L` over `FGModuleCat k` carries no information beyond the functor:
`balancing_comm_of_natTrans` shows that every natural transformation between two balanced
functors commutes with their balancings. So, over vector spaces, the balanced
transformations are all natural transformations, and the relative Deligne tensor product
over `FGModuleCat k` has the universal property of the Deligne tensor product. This first
part holds, with the same proof, over the finitely generated modules over any commutative
Noetherian `k`-algebra `S` in place of `k`, and is stated so.

Conversely every right exact bilinear functor `T : M × N → L` has a balancing, when the two
actions are right exact and linear in each variable (`vectBalancedFunctor`): the isomorphism
`T (m ⊙ᵣ V, n) ≅ T (m, V ⊙ₗ n)` is the unique natural transformation in the vector space `V`
that is the comparison by the unit isomorphisms of the two actions at the one-dimensional
space, and naturality in `m` and `n`, the pentagon and the triangle are checked there. By
`eq_of_functor_eq_vect` this balancing is the only one.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace TensorCat.FiniteModules

section VectBalanced

variable {k : Type w} [Field k] {S : Type w} [CommRing S] [Algebra k S] [IsNoetherianRing S]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
variable [MonoidalRightAction (FGModuleCat.{w} S) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
variable [MonoidalLeftAction (FGModuleCat.{w} S) N]
variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- Over the monoidal category of finitely generated modules over a commutative Noetherian
`k`-algebra `S`, in particular over finite-dimensional vector spaces, every natural
transformation between balanced functors is balanced, provided the right action on the
first module category is right exact and linear in each variable. Both composites are
natural in the acting module, on which the source is right exact and additive, so it is
enough to compare them at the module `S`, where the triangle laws of the two balancings
decide. -/
theorem balancing_comm_of_natTrans
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} S) M))
    (F G : BalancedFunctor k (FGModuleCat.{w} S) M N L) (η : F.functor ⟶ G.functor) (m : M)
    (c : FGModuleCat.{w} S) (n : N) :
    (F.balancing m c n).hom ≫ (η.app m).app (c ⊙ₗ n) =
      (η.app (m ⊙ᵣ c)).app n ≫ (G.balancing m c n).hom := by
  let Φ : FGModuleCat.{w} S ⥤ L :=
    (MonoidalRightAction.curriedAction (FGModuleCat.{w} S) M).flip.obj m ⋙ F.functor.flip.obj n
  let Ψ : FGModuleCat.{w} S ⥤ L :=
    (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N).flip.obj n ⋙ G.functor.obj m
  have hΦ : IsRightExactLinear k Φ := (hM.2 m).comp (F.isRightExactBilinear.2 n)
  have hbalF : ∀ {V V' : FGModuleCat.{w} S} (g : V ⟶ V'),
      (F.functor.map (m ⊴ᵣ g)).app n ≫ (F.balancing m V' n).hom =
        (F.balancing m V n).hom ≫ (F.functor.obj m).map (g ⊵ₗ n) := by
    intro V V' g
    have h := F.balancing_naturality (𝟙 m) g (𝟙 n)
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.id_comp] at h
    exact h
  have hbalG : ∀ {V V' : FGModuleCat.{w} S} (g : V ⟶ V'),
      (G.functor.map (m ⊴ᵣ g)).app n ≫ (G.balancing m V' n).hom =
        (G.balancing m V n).hom ≫ (G.functor.obj m).map (g ⊵ₗ n) := by
    intro V V' g
    have h := G.balancing_naturality (𝟙 m) g (𝟙 n)
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.id_comp] at h
    exact h
  let α : Φ ⟶ Ψ :=
    { app := fun V => (F.balancing m V n).hom ≫ (η.app m).app (V ⊙ₗ n)
      naturality := fun V V' g => by
        change (F.functor.map (m ⊴ᵣ g)).app n ≫ (F.balancing m V' n).hom ≫
            (η.app m).app (V' ⊙ₗ n) =
          ((F.balancing m V n).hom ≫ (η.app m).app (V ⊙ₗ n)) ≫ (G.functor.obj m).map (g ⊵ₗ n)
        rw [← Category.assoc, hbalF g, Category.assoc, Category.assoc, (η.app m).naturality] }
  let β : Φ ⟶ Ψ :=
    { app := fun V => (η.app (m ⊙ᵣ V)).app n ≫ (G.balancing m V n).hom
      naturality := fun V V' g => by
        change (F.functor.map (m ⊴ᵣ g)).app n ≫ (η.app (m ⊙ᵣ V')).app n ≫
            (G.balancing m V' n).hom =
          ((η.app (m ⊙ᵣ V)).app n ≫ (G.balancing m V n).hom) ≫ (G.functor.obj m).map (g ⊵ₗ n)
        have hη : (F.functor.map (m ⊴ᵣ g)).app n ≫ (η.app (m ⊙ᵣ V')).app n =
            (η.app (m ⊙ᵣ V)).app n ≫ (G.functor.map (m ⊴ᵣ g)).app n :=
          congrArg (fun t => t.app n) (η.naturality (m ⊴ᵣ g))
        rw [← Category.assoc, hη, Category.assoc, hbalG g, Category.assoc] }
  have hαβ : α = β := by
    obtain ⟨hadd, -, hcolim⟩ := hΦ
    apply natTrans_ext_of_app_ring
    change (F.balancing m (𝟙_ (FGModuleCat.{w} S)) n).hom ≫
        (η.app m).app (𝟙_ (FGModuleCat.{w} S) ⊙ₗ n) =
      (η.app (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} S))).app n ≫
        (G.balancing m (𝟙_ (FGModuleCat.{w} S)) n).hom
    rw [← cancel_mono ((G.functor.obj m).map (λₗ[FGModuleCat.{w} S] n).hom), Category.assoc,
      Category.assoc, G.triangle, ← (η.app m).naturality, ← Category.assoc, F.triangle]
    exact congrArg (fun t => t.app n) (η.naturality (ρᵣ[FGModuleCat.{w} S] m).hom)
  exact congrArg (fun t => t.app c) hαβ

/-- Over the finitely generated modules over a commutative Noetherian `k`-algebra, in
particular over vector spaces, a balanced functor is determined by its underlying functor
of two variables, when the right action on the first category is right exact and linear in
each variable. -/
theorem eq_of_functor_eq_vect
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} S) M))
    (F G : BalancedFunctor k (FGModuleCat.{w} S) M N L) (h : F.functor = G.functor) : F = G := by
  obtain ⟨F, hF, β, h1, h2, h3⟩ := F
  obtain ⟨G, hG, β', h1', h2', h3'⟩ := G
  obtain rfl : F = G := h
  have key : β = β' := by
    funext m c n
    apply Iso.ext
    have h := balancing_comm_of_natTrans hM
      (⟨F, hF, β, h1, h2, h3⟩ : BalancedFunctor k (FGModuleCat.{w} S) M N L)
      ⟨F, hG, β', h1', h2', h3'⟩ (𝟙 F) m c n
    have h' : (β m c n).hom ≫ 𝟙 _ = 𝟙 _ ≫ (β' m c n).hom := h
    rwa [Category.comp_id, Category.id_comp] at h'
  subst key
  rfl

end VectBalanced

section VectBalancing

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
variable [MonoidalRightAction (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
variable [MonoidalLeftAction (FGModuleCat.{w} k) N]
variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- Two families of morphisms that are natural in the vector space, out of a right exact
linear functor on finite-dimensional vector spaces, agree as soon as they agree at the
one-dimensional space. -/
theorem eq_of_naturality_of_unit {G G' : FGModuleCat.{w} k ⥤ L} (hG : IsRightExactLinear k G)
    {a b : ∀ V : FGModuleCat.{w} k, G.obj V ⟶ G'.obj V}
    (ha : ∀ {V V' : FGModuleCat.{w} k} (g : V ⟶ V'), G.map g ≫ a V' = a V ≫ G'.map g)
    (hb : ∀ {V V' : FGModuleCat.{w} k} (g : V ⟶ V'), G.map g ≫ b V' = b V ≫ G'.map g)
    (h : a (𝟙_ (FGModuleCat.{w} k)) = b (𝟙_ (FGModuleCat.{w} k))) (V : FGModuleCat.{w} k) :
    a V = b V := by
  obtain ⟨hadd, -, hcolim⟩ := hG
  have key : (⟨a, fun _ _ g => ha g⟩ : G ⟶ G') = ⟨b, fun _ _ g => hb g⟩ :=
    natTrans_ext_of_app_ring h
  exact congrArg (fun t => t.app V) key

/-- Every endomorphism of the one-dimensional space is a scalar multiple of the identity. -/
theorem exists_eq_smul_id_unit (e : FGModuleCat.of k k ⟶ FGModuleCat.of k k) :
    ∃ a : k, e = a • 𝟙 (FGModuleCat.of k k) := by
  refine ⟨e.hom.hom (1 : k), ?_⟩
  apply hom_ring_ext (R := k)
  change e.hom.hom (1 : k) = e.hom.hom (1 : k) • (1 : k)
  rw [smul_eq_mul, mul_one]

/-- A morphism between the values at the one-dimensional space of two linear functors on
finite-dimensional vector spaces, the first of them right exact, is the component of a
natural transformation. -/
theorem exists_natTrans_app_unit {G G' : FGModuleCat.{w} k ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G')
    (φ : G.obj (𝟙_ (FGModuleCat.{w} k)) ⟶ G'.obj (𝟙_ (FGModuleCat.{w} k))) :
    ∃ θ : G ⟶ G', θ.app (𝟙_ (FGModuleCat.{w} k)) = φ := by
  obtain ⟨hadd, hlin, hcolim⟩ := hG
  obtain ⟨hadd', hlin', -⟩ := hG'
  refine exists_natTrans_of_commute (R := k) (G := G) (G' := G') (φ := φ) fun e => ?_
  obtain ⟨a, rfl⟩ := exists_eq_smul_id_unit e
  rw [G.map_smul, G'.map_smul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

variable (k) (T : M ⥤ N ⥤ L)

/-- The functor `V ↦ T (m ⊙ᵣ V, n)` on finite-dimensional vector spaces. -/
abbrev actFst (m : M) (n : N) : FGModuleCat.{w} k ⥤ L :=
  (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙ T.flip.obj n

/-- The functor `V ↦ T (m, V ⊙ₗ n)` on finite-dimensional vector spaces. -/
abbrev actSnd (m : M) (n : N) : FGModuleCat.{w} k ⥤ L :=
  (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N).flip.obj n ⋙ T.obj m

/-- The comparison `T (m ⊙ᵣ 𝟙, n) ≅ T (m, 𝟙 ⊙ₗ n)` given by the unit isomorphisms of the two
actions. -/
def unitComparison (m : M) (n : N) :
    (actFst k T m n).obj (𝟙_ (FGModuleCat.{w} k)) ≅ (actSnd k T m n).obj (𝟙_ (FGModuleCat.{w} k)) :=
  (T.mapIso (ρᵣ[FGModuleCat.{w} k] m)).app n ≪≫ (T.obj m).mapIso (λₗ[FGModuleCat.{w} k] n).symm

variable {k} {T}
variable (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
variable (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
variable (hT : IsRightExactBilinear k T)

omit [MonoidalLeftAction (FGModuleCat.{w} k) N] in
include hM hT in
/-- The functor `V ↦ T (m ⊙ᵣ V, n)` is right exact and linear. -/
theorem isRightExactLinear_actFst (m : M) (n : N) : IsRightExactLinear k (actFst k T m n) :=
  (hM.2 m).comp (hT.2 n)

omit [MonoidalRightAction (FGModuleCat.{w} k) M] in
include hN hT in
/-- The functor `V ↦ T (m, V ⊙ₗ n)` is right exact and linear. -/
theorem isRightExactLinear_actSnd (m : M) (n : N) : IsRightExactLinear k (actSnd k T m n) :=
  (hN.2 n).comp (hT.1 m)

include hM hN hT in
/-- There is a natural isomorphism `T (m ⊙ᵣ V, n) ≅ T (m, V ⊙ₗ n)` in the vector space `V` that
is the comparison by unit isomorphisms at the one-dimensional space. -/
theorem exists_iso_actFst_actSnd (m : M) (n : N) :
    ∃ β : actFst k T m n ≅ actSnd k T m n,
      β.hom.app (𝟙_ (FGModuleCat.{w} k)) = (unitComparison k T m n).hom := by
  have h1 := isRightExactLinear_actFst hM hT m n
  have h2 := isRightExactLinear_actSnd hN hT m n
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_unit h1 h2 (unitComparison k T m n).hom
  obtain ⟨θ', hθ'⟩ := exists_natTrans_app_unit h2 h1 (unitComparison k T m n).inv
  refine ⟨⟨θ, θ', ?_, ?_⟩, hθ⟩
  · obtain ⟨hadd, -, hcolim⟩ := h1
    apply natTrans_ext_of_app_ring (R := k)
    change θ.app (𝟙_ (FGModuleCat.{w} k)) ≫ θ'.app (𝟙_ (FGModuleCat.{w} k)) = 𝟙 _
    rw [hθ, hθ', Iso.hom_inv_id]
  · obtain ⟨hadd, -, hcolim⟩ := h2
    apply natTrans_ext_of_app_ring (R := k)
    change θ'.app (𝟙_ (FGModuleCat.{w} k)) ≫ θ.app (𝟙_ (FGModuleCat.{w} k)) = 𝟙 _
    rw [hθ, hθ', Iso.inv_hom_id]

/-- A chosen natural isomorphism `T (m ⊙ᵣ V, n) ≅ T (m, V ⊙ₗ n)` extending the comparison by
unit isomorphisms; it is the only one, by `eq_of_naturality_of_unit`. -/
noncomputable def vectBalancing (m : M) (n : N) : actFst k T m n ≅ actSnd k T m n :=
  (exists_iso_actFst_actSnd hM hN hT m n).choose

/-- At the one-dimensional space the chosen natural isomorphism is the comparison by the unit
isomorphisms of the two actions. -/
theorem vectBalancing_hom_app_unit (m : M) (n : N) :
    (vectBalancing hM hN hT m n).hom.app (𝟙_ (FGModuleCat.{w} k)) =
      (T.map (ρᵣ[FGModuleCat.{w} k] m).hom).app n ≫
        (T.obj m).map (λₗ[FGModuleCat.{w} k] n).inv :=
  (exists_iso_actFst_actSnd hM hN hT m n).choose_spec

/-- The components of the chosen isomorphism, with their types spelled out. -/
noncomputable def vectBalancingApp (m : M) (V : FGModuleCat.{w} k) (n : N) :
    (T.obj (m ⊙ᵣ V)).obj n ≅ (T.obj m).obj (V ⊙ₗ n) :=
  (vectBalancing hM hN hT m n).app V

/-- At the one-dimensional space the chosen isomorphism is the comparison by the unit
isomorphisms of the two actions. -/
theorem vectBalancingApp_unit (m : M) (n : N) :
    (vectBalancingApp hM hN hT m (𝟙_ (FGModuleCat.{w} k)) n).hom =
      (T.map (ρᵣ[FGModuleCat.{w} k] m).hom).app n ≫
        (T.obj m).map (λₗ[FGModuleCat.{w} k] n).inv :=
  vectBalancing_hom_app_unit hM hN hT m n

/-- Naturality of the chosen isomorphism in the vector space. -/
@[reassoc]
theorem vectBalancingApp_naturality_mid (m : M) (n : N) {V V' : FGModuleCat.{w} k}
    (g : V ⟶ V') :
    (T.map (m ⊴ᵣ g)).app n ≫ (vectBalancingApp hM hN hT m V' n).hom =
      (vectBalancingApp hM hN hT m V n).hom ≫ (T.obj m).map (g ⊵ₗ n) :=
  (vectBalancing hM hN hT m n).hom.naturality g

/-- Naturality of the chosen isomorphism in the two module variables. -/
@[reassoc]
theorem vectBalancingApp_naturality_outer {m m' : M} {n n' : N} (f : m ⟶ m') (h : n ⟶ n')
    (V : FGModuleCat.{w} k) :
    (T.map (f ⊵ᵣ V)).app n ≫ (T.obj (m' ⊙ᵣ V)).map h ≫
        (vectBalancingApp hM hN hT m' V n').hom =
      (vectBalancingApp hM hN hT m V n).hom ≫ (T.map f).app (V ⊙ₗ n) ≫
        (T.obj m').map (V ⊴ₗ h) := by
  refine eq_of_naturality_of_unit (G := actFst k T m n) (G' := actSnd k T m' n')
    (isRightExactLinear_actFst hM hT m n)
    (a := fun V => (T.map (f ⊵ᵣ V)).app n ≫ (T.obj (m' ⊙ᵣ V)).map h ≫
        (vectBalancingApp hM hN hT m' V n').hom)
    (b := fun V => (vectBalancingApp hM hN hT m V n).hom ≫ (T.map f).app (V ⊙ₗ n) ≫
        (T.obj m').map (V ⊴ₗ h)) ?_ ?_ ?_ V
  · intro V V' g
    change (T.map (m ⊴ᵣ g)).app n ≫ (T.map (f ⊵ᵣ V')).app n ≫ (T.obj (m' ⊙ᵣ V')).map h ≫
        (vectBalancingApp hM hN hT m' V' n').hom =
      ((T.map (f ⊵ᵣ V)).app n ≫ (T.obj (m' ⊙ᵣ V)).map h ≫
        (vectBalancingApp hM hN hT m' V n').hom) ≫ (T.obj m').map (g ⊵ₗ n')
    have e1 : (T.map (m ⊴ᵣ g)).app n ≫ (T.map (f ⊵ᵣ V')).app n =
        (T.map (f ⊵ᵣ V)).app n ≫ (T.map (m' ⊴ᵣ g)).app n := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp,
        MonoidalRightAction.action_exchange]
    have e2 : (T.map (m' ⊴ᵣ g)).app n ≫ (T.obj (m' ⊙ᵣ V')).map h =
        (T.obj (m' ⊙ᵣ V)).map h ≫ (T.map (m' ⊴ᵣ g)).app n' :=
      ((T.map (m' ⊴ᵣ g)).naturality h).symm
    rw [reassoc_of% e1, reassoc_of% e2, vectBalancingApp_naturality_mid]
    simp only [Category.assoc]
  · intro V V' g
    change (T.map (m ⊴ᵣ g)).app n ≫ (vectBalancingApp hM hN hT m V' n).hom ≫
        (T.map f).app (V' ⊙ₗ n) ≫ (T.obj m').map (V' ⊴ₗ h) =
      ((vectBalancingApp hM hN hT m V n).hom ≫ (T.map f).app (V ⊙ₗ n) ≫
        (T.obj m').map (V ⊴ₗ h)) ≫ (T.obj m').map (g ⊵ₗ n')
    have e1 : (T.obj m).map (g ⊵ₗ n) ≫ (T.map f).app (V' ⊙ₗ n) =
        (T.map f).app (V ⊙ₗ n) ≫ (T.obj m').map (g ⊵ₗ n) :=
      (T.map f).naturality (g ⊵ₗ n)
    have e2 : (T.obj m').map (g ⊵ₗ n) ≫ (T.obj m').map (V' ⊴ₗ h) =
        (T.obj m').map (V ⊴ₗ h) ≫ (T.obj m').map (g ⊵ₗ n') := by
      rw [← Functor.map_comp, ← Functor.map_comp, MonoidalLeftAction.action_exchange]
    rw [vectBalancingApp_naturality_mid_assoc, reassoc_of% e1, e2]
    simp only [Category.assoc]
  · change (T.map (f ⊵ᵣ 𝟙_ (FGModuleCat.{w} k))).app n ≫
        (T.obj (m' ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))).map h ≫
          (vectBalancingApp hM hN hT m' (𝟙_ (FGModuleCat.{w} k)) n').hom =
      (vectBalancingApp hM hN hT m (𝟙_ (FGModuleCat.{w} k)) n).hom ≫
        (T.map f).app (𝟙_ (FGModuleCat.{w} k) ⊙ₗ n) ≫
          (T.obj m').map (𝟙_ (FGModuleCat.{w} k) ⊴ₗ h)
    rw [vectBalancingApp_unit, vectBalancingApp_unit]
    have e1 : (T.obj (m' ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))).map h ≫
        (T.map (ρᵣ[FGModuleCat.{w} k] m').hom).app n' =
        (T.map (ρᵣ[FGModuleCat.{w} k] m').hom).app n ≫ (T.obj m').map h :=
      (T.map (ρᵣ[FGModuleCat.{w} k] m').hom).naturality h
    have e2 : (T.map (f ⊵ᵣ 𝟙_ (FGModuleCat.{w} k))).app n ≫
        (T.map (ρᵣ[FGModuleCat.{w} k] m').hom).app n =
        (T.map (ρᵣ[FGModuleCat.{w} k] m).hom).app n ≫ (T.map f).app n := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp,
        MonoidalRightAction.actionUnitIso_hom_naturality]
    have e3 : (T.obj m).map (λₗ[FGModuleCat.{w} k] n).inv ≫
        (T.map f).app (𝟙_ (FGModuleCat.{w} k) ⊙ₗ n) =
        (T.map f).app n ≫ (T.obj m').map (λₗ[FGModuleCat.{w} k] n).inv :=
      (T.map f).naturality (λₗ[FGModuleCat.{w} k] n).inv
    have e4 : (T.obj m').map (λₗ[FGModuleCat.{w} k] n).inv ≫
        (T.obj m').map (𝟙_ (FGModuleCat.{w} k) ⊴ₗ h) =
        (T.obj m').map h ≫ (T.obj m').map (λₗ[FGModuleCat.{w} k] n').inv := by
      rw [← Functor.map_comp, ← Functor.map_comp,
        MonoidalLeftAction.actionUnitIso_inv_naturality]
    rw [reassoc_of% e1, reassoc_of% e2]
    simp only [Category.assoc]
    rw [reassoc_of% e3, e4]

/-- Naturality of the chosen isomorphism in the three variables. -/
theorem vectBalancingApp_naturality {m m' : M} {V V' : FGModuleCat.{w} k} {n n' : N}
    (f : m ⟶ m') (g : V ⟶ V') (h : n ⟶ n') :
    (T.map (f ⊙ᵣₘ g)).app n ≫ (T.obj (m' ⊙ᵣ V')).map h ≫
        (vectBalancingApp hM hN hT m' V' n').hom =
      (vectBalancingApp hM hN hT m V n).hom ≫ (T.map f).app (V ⊙ₗ n) ≫
        (T.obj m').map (g ⊙ₗₘ h) := by
  have e1 : (T.map (f ⊙ᵣₘ g)).app n =
      (T.map (f ⊵ᵣ V)).app n ≫ (T.map (m' ⊴ᵣ g)).app n := by
    rw [MonoidalRightAction.actionHom_def, T.map_comp, NatTrans.comp_app]
  have e2 : (T.map (m' ⊴ᵣ g)).app n ≫ (T.obj (m' ⊙ᵣ V')).map h =
      (T.obj (m' ⊙ᵣ V)).map h ≫ (T.map (m' ⊴ᵣ g)).app n' :=
    ((T.map (m' ⊴ᵣ g)).naturality h).symm
  have e3 : (T.obj m').map (g ⊙ₗₘ h) =
      (T.obj m').map (V ⊴ₗ h) ≫ (T.obj m').map (g ⊵ₗ n') := by
    rw [MonoidalLeftAction.actionHom_def', Functor.map_comp]
  rw [e1, e3, Category.assoc, reassoc_of% e2, vectBalancingApp_naturality_mid,
    vectBalancingApp_naturality_outer_assoc]

/-- The chosen isomorphism is compatible with the associators of the two actions. -/
theorem vectBalancingApp_pentagon (m : M) (V W : FGModuleCat.{w} k) (n : N) :
    (T.map (αᵣ m V W).hom).app n ≫
        (vectBalancingApp hM hN hT (m ⊙ᵣ V) W n).hom ≫
          (vectBalancingApp hM hN hT m V (W ⊙ₗ n)).hom =
      (vectBalancingApp hM hN hT m (V ⊗ W) n).hom ≫
        (T.obj m).map (αₗ V W n).hom := by
  have hG : IsRightExactLinear k
      ((curriedTensor (FGModuleCat.{w} k)).obj V ⋙ actFst k T m n) :=
    ((isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
      fgModuleCat_nonempty_rigidCategory).1 V).comp (isRightExactLinear_actFst hM hT m n)
  refine eq_of_naturality_of_unit
    (G := (curriedTensor (FGModuleCat.{w} k)).obj V ⋙ actFst k T m n)
    (G' := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N).flip.obj n ⋙
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N).obj V ⋙ T.obj m) hG
    (a := fun W => (T.map (αᵣ m V W).hom).app n ≫
        (vectBalancingApp hM hN hT (m ⊙ᵣ V) W n).hom ≫
          (vectBalancingApp hM hN hT m V (W ⊙ₗ n)).hom)
    (b := fun W => (vectBalancingApp hM hN hT m (V ⊗ W) n).hom ≫
        (T.obj m).map (αₗ V W n).hom) ?_ ?_ ?_ W
  · intro W W' g
    change (T.map (m ⊴ᵣ (V ◁ g))).app n ≫ (T.map (αᵣ m V W').hom).app n ≫
        (vectBalancingApp hM hN hT (m ⊙ᵣ V) W' n).hom ≫
          (vectBalancingApp hM hN hT m V (W' ⊙ₗ n)).hom =
      ((T.map (αᵣ m V W).hom).app n ≫
        (vectBalancingApp hM hN hT (m ⊙ᵣ V) W n).hom ≫
          (vectBalancingApp hM hN hT m V (W ⊙ₗ n)).hom) ≫ (T.obj m).map (V ⊴ₗ (g ⊵ₗ n))
    have e1 : (T.map (m ⊴ᵣ (V ◁ g))).app n ≫ (T.map (αᵣ m V W').hom).app n =
        (T.map (αᵣ m V W).hom).app n ≫ (T.map ((m ⊙ᵣ V) ⊴ᵣ g)).app n := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← T.map_comp, ← T.map_comp,
        MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have e2 := vectBalancingApp_naturality_outer hM hN hT (𝟙 m) (g ⊵ₗ n) V
    rw [MonoidalRightAction.id_actionHomLeft, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e2
    rw [reassoc_of% e1, vectBalancingApp_naturality_mid_assoc, e2]
    simp only [Category.assoc]
  · intro W W' g
    change (T.map (m ⊴ᵣ (V ◁ g))).app n ≫ (vectBalancingApp hM hN hT m (V ⊗ W') n).hom ≫
        (T.obj m).map (αₗ V W' n).hom =
      ((vectBalancingApp hM hN hT m (V ⊗ W) n).hom ≫
        (T.obj m).map (αₗ V W n).hom) ≫ (T.obj m).map (V ⊴ₗ (g ⊵ₗ n))
    have e1 : (T.obj m).map ((V ◁ g) ⊵ₗ n) ≫ (T.obj m).map (αₗ V W' n).hom =
        (T.obj m).map (αₗ V W n).hom ≫ (T.obj m).map (V ⊴ₗ (g ⊵ₗ n)) := by
      rw [← Functor.map_comp, ← Functor.map_comp,
        MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [vectBalancingApp_naturality_mid_assoc, e1]
    simp only [Category.assoc]
  · change (T.map (αᵣ m V (𝟙_ (FGModuleCat.{w} k))).hom).app n ≫
        (vectBalancingApp hM hN hT (m ⊙ᵣ V) (𝟙_ (FGModuleCat.{w} k)) n).hom ≫
          (vectBalancingApp hM hN hT m V (𝟙_ (FGModuleCat.{w} k) ⊙ₗ n)).hom =
      (vectBalancingApp hM hN hT m (V ⊗ 𝟙_ (FGModuleCat.{w} k)) n).hom ≫
        (T.obj m).map (αₗ V (𝟙_ (FGModuleCat.{w} k)) n).hom
    rw [vectBalancingApp_unit]
    have e1 : (T.map (αᵣ m V (𝟙_ (FGModuleCat.{w} k))).hom).app n ≫
        (T.map (ρᵣ[FGModuleCat.{w} k] (m ⊙ᵣ V)).hom).app n =
        (T.map (m ⊴ᵣ (ρ_ V).hom)).app n := by
      rw [← NatTrans.comp_app, ← T.map_comp, MonoidalRightAction.actionHom_rightUnitor]
    have e2 := vectBalancingApp_naturality_outer hM hN hT (𝟙 m)
      (λₗ[FGModuleCat.{w} k] n).inv V
    rw [MonoidalRightAction.id_actionHomLeft, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e2
    have e3 : (T.obj m).map ((ρ_ V).hom ⊵ₗ n) ≫
        (T.obj m).map (V ⊴ₗ (λₗ[FGModuleCat.{w} k] n).inv) =
        (T.obj m).map (αₗ V (𝟙_ (FGModuleCat.{w} k)) n).hom := by
      rw [← Functor.map_comp, MonoidalLeftAction.rightUnitor_actionHom, Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    simp only [Category.assoc]
    rw [reassoc_of% e1, e2, vectBalancingApp_naturality_mid_assoc, e3]

/-- The chosen isomorphism is compatible with the unit isomorphisms of the two actions. -/
theorem vectBalancingApp_triangle (m : M) (n : N) :
    (vectBalancingApp hM hN hT m (𝟙_ (FGModuleCat.{w} k)) n).hom ≫
        (T.obj m).map (λₗ[FGModuleCat.{w} k] n).hom =
      (T.map (ρᵣ[FGModuleCat.{w} k] m).hom).app n := by
  rw [vectBalancingApp_unit, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Over finite-dimensional vector spaces, a functor of two variables that is right exact and
linear in each variable is balanced: it carries the unique natural isomorphisms
`T (m ⊙ᵣ V, n) ≅ T (m, V ⊙ₗ n)` extending the comparison by the unit isomorphisms at the
one-dimensional space. -/
noncomputable def vectBalancedFunctor : BalancedFunctor k (FGModuleCat.{w} k) M N L where
  functor := T
  isRightExactBilinear := hT
  balancing m V n := vectBalancingApp hM hN hT m V n
  balancing_naturality f g h := vectBalancingApp_naturality hM hN hT f g h
  pentagon m V W n := vectBalancingApp_pentagon hM hN hT m V W n
  triangle m n := vectBalancingApp_triangle hM hN hT m n

end VectBalancing

end TensorCat.FiniteModules
