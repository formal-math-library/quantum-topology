/-
Relative Deligne products of nonzero categories over an indecomposable multifusion category are
not zero.
-/
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.KongZheng.Composites.Semisimple
import Canon.Lemmas.TensorCat.KongZheng.Faithful

/-!
# Relative Deligne products over indecomposable multifusion categories are not zero

* `TensorCat.IsRelativeDeligneProduct.exists_not_isZero`: a relative Deligne tensor product of
  nonzero categories over an indecomposable multifusion category is not zero.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Ostrik

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- A relative Deligne tensor product, over an indecomposable multifusion category, of nonzero
module categories, the left one semisimple, has a nonzero object. -/
theorem IsRelativeDeligneProduct.exists_not_isZero {k : Type w} [Field k] [IsAlgClosed k]
    {B M N P : Type (max u v)} [Category.{v} B] [MonoidalCategory B] [Preadditive B]
    [Linear k B] [IsMultifusion k B] [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction B M] [IsLocallyFinite k M] [Category.{v} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction B N] [IsFiniteAbelian k N] [IsSemisimple N]
    [Category.{v} P] [Preadditive P] [Linear k P]
    (hB : MonoidalCategory.IsIndecomposable B)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T)
    (hM₀ : ∃ m : M, ¬ IsZero m) (hN₀ : ∃ n : N, ¬ IsZero n) : ∃ q : P, ¬ IsZero q := by
  have : MonoidalPreadditive B := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k B := IsMultitensor.monoidalLinear
  have : ActionLinear k B N := actionLinear_of_isRightExactBilinear hN
  let _ : RigidCategory B := IsMultitensor.rigidCategory k B
  obtain ⟨m, hm⟩ := hM₀
  obtain ⟨n, hn⟩ := hN₀
  have ih : ∀ l : N, InternalHom B n l := fun l => (nonempty_internalHom k n l).some
  obtain ⟨G, hG, e, -, -, -⟩ := hT.exists_functor_internalHom hM ih
  -- some component of the unit maps nontrivially, hence split monically, to `Hom(n, n)`
  obtain ⟨t, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := B)
  obtain ⟨a, ha⟩ : ∃ a, (c a).ι ≫ (ih n).unit ≠ 0 := by
    by_contra! h
    have hu : (ih n).unit = 0 := by
      rw [← Category.id_comp (ih n).unit, ← hsum, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun a _ => by
        rw [← (c a).π_comp_ι, Category.assoc, h a, comp_zero]
    have h1 : (λₗ[B] n).hom = 0 := by
      rw [← InternalHom.unit_ev (ih n), hu, ActionLinear.zero_actionHomLeft k, zero_comp]
    refine hn ((IsZero.iff_id_eq_zero n).2 ?_)
    rw [← (λₗ[B] n).inv_hom_id, h1, comp_zero]
  let _ := IsLocallyFinite.toAbelian k B
  have : Simple (c a).obj := (c a).simple_obj k
  have : Mono ((c a).ι ≫ (ih n).unit) := mono_of_nonzero_from_simple ha
  have := IsSemisimple.isSplitMono_of_mono ((c a).ι ≫ (ih n).unit)
  obtain ⟨X, hX⟩ := exists_actionHomRight_unitEnd_ne_zero k hB hM (c a) hm
  refine ⟨(T.functor.obj (m ⊙ᵣ X)).obj n, fun h0 => hX ?_⟩
  have := hG.1
  have hY : IsZero ((m ⊙ᵣ X) ⊙ᵣ (ih n).obj) := (G.map_isZero h0).of_iso (e (m ⊙ᵣ X) n).symm
  have hfac : (c a).idem = ((c a).π ≫ (c a).ι ≫ (ih n).unit) ≫
      retraction ((c a).ι ≫ (ih n).unit) ≫ (c a).ι := by
    simp only [Category.assoc]
    rw [← Category.assoc (c a).ι, IsSplitMono.id_assoc, (c a).π_comp_ι]
  rw [hfac, MonoidalRightAction.actionHomRight_comp, hY.eq_of_tgt (_ ⊴ᵣ _) 0, zero_comp]

end TensorCat
