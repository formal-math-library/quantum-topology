import Canon.FactorizationHomology.Models.CubeMonoidColimit
import Canon.Models.FurtherTheory.SetHomology.Values

/-!
# Factorization homology of commutative monoids in sets

The factorization homology of a commutative monoid `B`, in sets with the cartesian product, has at a
framed manifold `M` the value `π₀ M →₀ B`.

## Main definitions and results

* `FurtherTheory.SetHomology.monoidFamily`: the functor `M ↦ (π₀ M →₀ B)`.
* `FurtherTheory.SetHomology.bijective_monoidFamily`: the values.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat FactorizationHomology ChainFactorization ChainFactorization.TruthValueTheories

noncomputable section

namespace FurtherTheory.SetHomology

variable {n : ℕ} (B : Type) [AddCommMonoid B]

/-- The functor `M ↦ (π₀ M →₀ B)` of framed manifolds. -/
def monoidFamily (n : ℕ) : Family (FrOp.proj.{1} n) :=
  Family.ofMap (monoidMap B n)

theorem isStrong_monoidFamily : (monoidFamily B n).IsStrong :=
  (Family.isStrong_iff (Family.presentsOfMap (monoidMap B n)) rfl).2 (isSymMonFunctor_monoidMap B n)

theorem along_monoidMap {P Q : Piece n} (e : Emb1 P Q) :
    along (monoidMap B n) (pieceEdge (FrFam.singleHom e)) = TypeProd.single.map
      (↾(Finsupp.mapDomain (M := B) e.componentsMap) : (_root_.ConnectedComponents P.pts →₀ B) ⟶
        (_root_.ConnectedComponents Q.pts →₀ B)) :=
  mk₁_injective ((mk₁_homEquiv _).trans
    ((monoidMap_app_singleHom B e).trans (nerveMap_app_mk₁ TypeProd.single _)))

/-- Embeddings push elements forward along the map of components. -/
theorem monoidFamily_act {P Q : Piece n} (e : Emb1 P Q)
    (z : ∀ i, (monoidFamily B n).mem (FrOp.vertex (FrFam.single P)) i) :
    (monoidFamily B n).act (pieceEdge (FrFam.singleHom e)) (0 : Fin 1) (fun i _ => z i) =
      Finsupp.mapDomain e.componentsMap (z (0 : Fin 1)) :=
  TypeProd.map_eq_of_eq (along_monoidMap B e) (0 : Fin 1) _

variable {L : Family (FrOp.proj.{1} n)}
  {η : ((monoidFamily B n).restrict (cubeFamilies.{1} n).ι).Hom (L.restrict (cubeFamilies.{1} n).ι)}

/-- **The factorization homology of a commutative monoid** at a framed manifold `M` is the set of
finitely supported functions on `π₀ M` with values in the monoid. -/
theorem bijective_monoidFamily (hη : IsUniversal η) (hL : L.IsStrong) {ψ : L.Hom (monoidFamily B n)}
    (hψ : ∀ x i z, ψ.app ((cubeFamilies.{1} n).ι.app _ x) i (η.app x i z) = z)
    (M : FramedManifold n) :
    Function.Bijective (ψ.app (FrOp.vertex (FrFam.single (Sum.inr M))) (0 : Fin 1)) := by
  have hA : ((monoidFamily B n).restrict (cubeFamilies.{1} n).ι).IsStrong := fun u hu =>
    isStrong_monoidFamily B (u.map (cubeFamilies n).ι) (isSymMonFunctor_ι.2 _ hu)
  let γ : ∀ k : ℕ, Emb1 (Sum.inl k : Piece n) (Sum.inr M) →
      (_root_.ConnectedComponents (Piece.pts (Sum.inl k : Piece n)) →₀ B) → L.at (Sum.inr M) :=
    fun k g c => onCubes η g fun _ => c
  obtain ⟨f, hf, -⟩ := existsUnique_finsupp_desc (M := M) (γ := γ) fun k l φ g c => by
    obtain ⟨ρ, hρ, hj⟩ := φ.exists_isRect_joined
    refine (onCubes_eq_of_joined ρ hρ (hj.map (f := fun e => g.comp e)
      ((Emb1.continuous_comp _ _ _).comp (Continuous.prodMk_right g))) _).trans ?_
    refine congrArg (onCubes η g) (funext fun (j : Fin 1) => ?_)
    obtain rfl := Subsingleton.elim 0 j
    exact (monoidFamily_act B ρ fun _ => c).trans
      (congrArg (Finsupp.mapDomain · c) (Emb1.componentsMap_eq_of_joined hj).symm)
  have hψγ : ∀ k g c, ψ.app (FrOp.vertex (FrFam.single (Sum.inr M))) (0 : Fin 1) (γ k g c) =
      Finsupp.mapDomain g.componentsMap c := fun k g c => by
    refine (ψ.naturality (pieceEdge (FrFam.singleHom g)) (0 : Fin 1) _).trans ?_
    refine Eq.trans ?_ (monoidFamily_act B g fun _ => c)
    exact congrArg ((monoidFamily B n).act (pieceEdge (FrFam.singleHom g)) (0 : Fin 1))
      (funext₂ fun i _ => hψ (cubesVertex fun _ : Fin 1 => k) i c)
  have hc : ∀ (k l : ℕ) (φ : Emb1 (Sum.inl k : Piece n) (Sum.inl l))
      (g : Emb1 (Sum.inl l : Piece n) (Sum.inr M)) (c : _ →₀ B),
      Finsupp.mapDomain (g.comp φ).componentsMap c =
        Finsupp.mapDomain g.componentsMap (Finsupp.mapDomain φ.componentsMap c) :=
    fun k l φ g c => by rw [Emb1.componentsMap_comp, Finsupp.mapDomain_comp]
  refine ⟨Function.LeftInverse.injective (g := f) fun v => ?_,
    Function.RightInverse.surjective (g := f) (congrFun ((existsUnique_finsupp_desc hc).unique
      (y₁ := fun x => ψ.app (FrOp.vertex (FrFam.single (Sum.inr M))) (0 : Fin 1) (f x))
      (y₂ := id) (fun k g c => ?_) fun _ _ _ => rfl))⟩
  · obtain ⟨k, g, c, rfl⟩ := exists_eq_onCubes hη hA hL v
    obtain ⟨c, rfl⟩ : ∃ c', c = fun _ => c' := ⟨c (0 : Fin 1), funext fun (i : Fin 1) => by
      obtain rfl := Subsingleton.elim 0 i
      rfl⟩
    exact (congrArg f (hψγ k g c)).trans (hf k g c)
  · exact (congrArg (ψ.app _ _) (hf k g c)).trans (hψγ k g c)

theorem nonempty_iso_single {L : Family (FrOp.proj.{1} n)} {P : Piece n} {S : Type}
    (e : L.at P ≃ S) :
    Nonempty (L.obj (FrOp.vertex (FrFam.single P)) ≅ TypeProd.single.obj S) := by
  have h : L.obj (FrOp.vertex (FrFam.single P)) = TypeProd.single.obj (L.at P) :=
    congrArg (TypeProd.mk 1) (funext fun (i : Fin 1) => by
      obtain rfl := Subsingleton.elim 0 i
      rfl)
  exact ⟨eqToIso h ≪≫ TypeProd.single.mapIso e.toIso⟩

/-- Every factorization homology with coefficients in sets has at a commutative monoid `B` and a
framed manifold `M` the value `π₀ M →₀ B`. -/
theorem nonempty_iso_finsupp
    {G : (FunTensor (cubeFamilies.proj.{1} n) TypeProd.proj : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) TypeProd.proj : SSet.{1})}
    (hG : IsFactorizationHomology TypeProd.proj G)
    {a : (FunTensor (cubeFamilies.proj.{1} n) TypeProd.proj : SSet.{1}) _⦋0⦌}
    (ha : toMap a = monoidAlgebra B n) (M : FramedManifold n) :
    Nonempty (value (toMap (G.app _ a)) (FrOp.vertex (FrFam.single (Sum.inr M))) ≅
      TypeProd.single.obj (_root_.ConnectedComponents (Piece.pts (Sum.inr M : Piece n)) →₀ B)) := by
  have P := (Family.presentsOfMap (monoidMap B n)).restrict (cubeFamilies.{1} n).ι
  rw [show (cubeFamilies.{1} n).ι ≫ monoidMap B n = toMap a from ha.symm] at P
  obtain ⟨L, hL, ⟨Q⟩, η, hη⟩ := exists_isUniversal hG P
  obtain ⟨ψ, hψ, -⟩ := hη (monoidFamily B n) (isStrong_monoidFamily B)
    ⟨fun _ _ z => z, fun _ _ _ => rfl⟩
  obtain ⟨e⟩ := nonempty_iso_single (Equiv.ofBijective _ (bijective_monoidFamily B hη hL hψ M))
  exact ⟨(Q.iso _).symm ≪≫ e⟩

end FurtherTheory.SetHomology
