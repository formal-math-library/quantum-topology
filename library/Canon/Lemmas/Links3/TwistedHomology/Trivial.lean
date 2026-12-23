/-
Chains with trivial coefficients and the chains of the orbit simplicial set.
-/
import Canon.Lemmas.Links3.TwistedHomology.Chain
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Chains with trivial coefficients

Let a group `G` act on a simplicial set `L`, let `p : L → K` be a map of simplicial sets that is
constant on the orbits of `G`, and let `A` be a representation on which `G` acts trivially.
`Published3.TwistedHomology.trivialTwistedChainsHom` is the map from the twisted chains of `L` to
the chains of `K` with coefficients in `A` that sends the class of `x ⊗ a` to `a` times the simplex
`p x`.  If `p` is surjective and its fibres are the orbits of `G`, it is an isomorphism
(`isIso_trivialTwistedChainsHom`). -/

universe u

open CategoryTheory Opposite Simplicial Limits

noncomputable section

namespace Published3.TwistedHomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) [A.ρ.IsTrivial]
  {L : SimplicialObject (Action (Type u) G)} {K : SSet.{u}}
  (p : L ⋙ Action.forget (Type u) G ⟶ K)

/-- The map from the chains of `L` with coefficients twisted by a trivial representation `A` to the
chains of `K` with coefficients in `A` that is induced by a map `p : L → K` constant on orbits: the
class of `x ⊗ a` goes to `a` times the simplex `p x`. -/
def trivialTwistedChainsHom
    (hp : ∀ (n : SimplexCategoryᵒᵖ) (g : G) (x : (L.obj n).V),
      p.app n ((L.obj n).ρ g x) = p.app n x) :
    twistedChains A L ⟶ K.chainComplex (ModuleCat.of k A.V) :=
  twistedChainsDesc
    (fun n x => (K.ιChainComplex (R := ModuleCat.of k A.V) (p.app (op ⦋n⦌) x)).hom)
    (fun n g x a => by
      rw [hp, Representation.isTrivial_apply])
    fun n x a => by
      have h := congrArg ModuleCat.Hom.hom
        (K.ιChainComplex_d (R := ModuleCat.of k A.V) (p.app (op ⦋n + 1⦌) x))
      rw [ModuleCat.hom_sum] at h
      refine (LinearMap.congr_fun h a).trans ((LinearMap.sum_apply _ _ _).trans
        (Finset.sum_congr rfl fun i _ => ?_))
      have hδ : K.δ i (p.app (op ⦋n + 1⦌) x) = p.app (op ⦋n⦌) ((L.δ i).hom x) :=
        (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) x).symm
      rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul k, hδ]
      simp

variable {p}

/-- The map `trivialTwistedChainsHom` sends the class of `x ⊗ a` to `a` times the simplex `p x`. -/
theorem trivialTwistedChainsHom_f_twistedChain
    (hp : ∀ (n : SimplexCategoryᵒᵖ) (g : G) (x : (L.obj n).V),
      p.app n ((L.obj n).ρ g x) = p.app n x) (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    (trivialTwistedChainsHom A p hp).f n (twistedChain A L n x a) =
      (K.ιChainComplex (R := ModuleCat.of k A.V) (p.app (op ⦋n⦌) x)).hom a :=
  twistedChainsDesc_f_twistedChain _ _ _ n x a

/-- If `p : L → K` is surjective and its fibres are the orbits of `G`, then the map
`trivialTwistedChainsHom` is an isomorphism. -/
theorem isIso_trivialTwistedChainsHom
    (hp : ∀ (n : SimplexCategoryᵒᵖ) (g : G) (x : (L.obj n).V),
      p.app n ((L.obj n).ρ g x) = p.app n x)
    (hs : ∀ n, Function.Surjective (p.app n))
    (ho : ∀ (n : SimplexCategoryᵒᵖ) (x y : (L.obj n).V), p.app n x = p.app n y →
      ∃ g : G, (L.obj n).ρ g x = y) :
    IsIso (trivialTwistedChainsHom A p hp) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  let inv : (K.chainComplex (ModuleCat.of k A.V)).X n ⟶ (twistedChains A L).X n :=
    Cofan.IsColimit.desc (K.isColimitChainComplexXCofan (ModuleCat.of k A.V) n)
      fun y => ModuleCat.ofHom (twistedChain A L n (Function.surjInv (hs (op ⦋n⦌)) y))
  have hinv : ∀ y, K.ιChainComplex y ≫ inv =
      ModuleCat.ofHom (twistedChain A L n (Function.surjInv (hs (op ⦋n⦌)) y)) := fun y =>
    Cofan.IsColimit.fac (K.isColimitChainComplexXCofan (ModuleCat.of k A.V) n) _ y
  refine ⟨inv, twistedChains_hom_ext fun x a => ?_, SSet.chainComplex_hom_ext fun y => ?_⟩
  · obtain ⟨g, hg⟩ := ho (op ⦋n⦌) x (Function.surjInv (hs (op ⦋n⦌)) (p.app (op ⦋n⦌) x))
      (Function.surjInv_eq (hs (op ⦋n⦌)) (p.app (op ⦋n⦌) x)).symm
    refine (congrArg inv (trivialTwistedChainsHom_f_twistedChain A hp n x a)).trans ?_
    refine (ConcreteCategory.congr_hom (hinv (p.app (op ⦋n⦌) x)) a).trans ?_
    refine Eq.trans ?_ (twistedChain_smul g x a)
    rw [hg, Representation.isTrivial_apply]
    rfl
  · rw [← Category.assoc, hinv]
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact (trivialTwistedChainsHom_f_twistedChain A hp n _ a).trans
      (congrArg (fun z => (K.ιChainComplex (R := ModuleCat.of k A.V) z).hom a)
        (Function.surjInv_eq (hs (op ⦋n⦌)) y))

end Published3.TwistedHomology

end
