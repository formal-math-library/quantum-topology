/-
The maps of the Wang sequence of twisted chains.
-/
import Canon.Lemmas.Links3.TwistedHomology.Chain
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.Linear
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# The maps of the Wang sequence

Let a group `G` act on a simplicial set `L`.

* `Published3.TwistedHomology.translation L z`: the map `x ↦ z x` of `L`, for an element `z` of `G`.
* `Published3.TwistedHomology.chainsToTwistedChains L A a`: the map from the chains of `L` to the
  chains with coefficients twisted by a representation `A` that sends a simplex `x` to the class of
  `x ⊗ a`.
* If `z` acts on `a` as multiplication by a scalar `c`, then this map sends `c z x - x` to zero
  (`smul_translation_sub_comp`).
-/

universe u

open CategoryTheory Opposite Simplicial Limits

noncomputable section

namespace Published3.TwistedHomology

variable {k G : Type u} [CommRing k] [Group G] (L : SimplicialObject (Action (Type u) G))

/-- The map `x ↦ z x` of a simplicial set with an action of a group, for an element `z` of the
group. -/
def translation (z : G) : L ⋙ Action.forget (Type u) G ⟶ L ⋙ Action.forget (Type u) G where
  app n := (L.obj n).ρ z
  naturality _ _ f := ((L.map f).comm z).symm

variable (A : Rep.{u} k G) (a : A.V)

/-- The map from the `n`-chains of `L` to the `n`-chains with coefficients twisted by `A` that sends
a simplex `x` to the class of `x ⊗ a`. -/
private def chainsToTwistedChainsX (n : ℕ) :
    (SSet.chainComplex (L ⋙ Action.forget (Type u) G) (ModuleCat.of k k)).X n ⟶
      (twistedChains A L).X n :=
  Cofan.IsColimit.desc
    (SSet.isColimitChainComplexXCofan (L ⋙ Action.forget (Type u) G) (ModuleCat.of k k) n)
    fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (twistedChain A L n x a))

private theorem ι_chainsToTwistedChainsX (n : ℕ) (x : (L ⋙ Action.forget (Type u) G : SSet) _⦋n⦌) :
    SSet.ιChainComplex (L ⋙ Action.forget (Type u) G) (R := ModuleCat.of k k) x ≫
        chainsToTwistedChainsX L A a n =
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (twistedChain A L n x a)) :=
  Cofan.IsColimit.fac
    (SSet.isColimitChainComplexXCofan (L ⋙ Action.forget (Type u) G) (ModuleCat.of k k) n) _ x

/-- The map from the chains of `L` to the chains with coefficients twisted by `A` that sends a
simplex `x` to the class of `x ⊗ a`. -/
def chainsToTwistedChains :
    SSet.chainComplex (L ⋙ Action.forget (Type u) G) (ModuleCat.of k k) ⟶ twistedChains A L where
  f := chainsToTwistedChainsX L A a
  comm' := by
    rintro _ n rfl
    refine SSet.chainComplex_hom_ext fun x => ?_
    rw [← Category.assoc, ← Category.assoc, ι_chainsToTwistedChainsX, SSet.ιChainComplex_d,
      Preadditive.sum_comp]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine (congrArg ((twistedChains A L).d (n + 1) n) (one_smul k _)).trans
      ((d_twistedChain n x a).trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [Preadditive.zsmul_comp, ι_chainsToTwistedChainsX, ModuleCat.hom_zsmul, LinearMap.smul_apply,
      ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact congrArg _ (one_smul k _).symm

variable {L A} in
/-- The map `chainsToTwistedChains` sends `r` times a simplex `x` to `r` times the class of `x ⊗ a`.
-/
theorem chainsToTwistedChains_f (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (r : k) :
    (chainsToTwistedChains L A a).f n ((SSet.ιChainComplex (L ⋙ Action.forget (Type u) G)
      (R := ModuleCat.of k k) (n := n) x).hom r) = r • twistedChain A L n x a :=
  ConcreteCategory.congr_hom (ι_chainsToTwistedChainsX L A a n x) r

variable {L} in
/-- The map `c z - 1` sends `r` times a simplex `x` to `c r` times `z x` minus `r` times `x`. -/
theorem smul_translation_sub_f (c : k) (z : G) (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (r : k) :
    (c • SSet.chainComplexMap (translation L z) (ModuleCat.of k k) - 𝟙 _).f n
        ((SSet.ιChainComplex (L ⋙ Action.forget (Type u) G) (R := ModuleCat.of k k)
          (n := n) x).hom r) =
      c • (SSet.ιChainComplex (L ⋙ Action.forget (Type u) G) (R := ModuleCat.of k k)
          (n := n) ((L.obj (op ⦋n⦌)).ρ z x)).hom r -
        (SSet.ιChainComplex (L ⋙ Action.forget (Type u) G) (R := ModuleCat.of k k)
          (n := n) x).hom r :=
  congrArg (fun y => c • y - _) (ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _
    (translation L z) (ModuleCat.of k k) (n := n) x) r)

variable {L A a} in
/-- If `z` acts on `a` as multiplication by `c`, then the chain `c z x - x` goes to zero for every
simplex `x`. -/
theorem smul_translation_sub_comp {z : G} {c : k} (h : A.ρ z a = c • a) :
    (c • SSet.chainComplexMap (translation L z) (ModuleCat.of k k) - 𝟙 _) ≫
      chainsToTwistedChains L A a = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n => SSet.chainComplex_hom_ext fun x =>
    ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  refine (congrArg ((chainsToTwistedChains L A a).f n)
    (smul_translation_sub_f c z n x (1 : k))).trans ((map_sub _ _ _).trans (sub_eq_zero.2 ?_))
  refine ((map_smul _ c _).trans (congrArg (c • ·) (chainsToTwistedChains_f a n _ 1))).trans
    (Eq.trans ?_ (chainsToTwistedChains_f a n x 1).symm)
  rw [one_smul, one_smul, ← map_smul, ← h]
  exact twistedChain_smul z x a

end Published3.TwistedHomology

end
