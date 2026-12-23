import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.BalancedUnique
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Semisimple
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Duals
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence

/-!
# Morphisms into the unit of a composite of central algebras

Let `C` and `D` be multifusion central algebras over a braided fusion category `B`, composed
over `B`. If every compact object of `D` is a summand of the image of an object of `B`, the unit
of `D` presents the composite as modules in `C` over its internal endomorphism algebra, so that
the morphisms from the image of a pair `(c, 1)` to that of the pair of units are the morphisms
from `c` to the image of that algebra.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u₁ u₂

namespace InternalEnd

variable {k : Type w} [Field k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v} N] [Abelian N] [Linear k N] [IsIndFiniteSemisimple k N]
  [MonoidalLeftAction A N] {g : N} {U : N ⥤ A}
  (adj : MonoidalLeftAction.actionRight A g ⊣ U)

include k in
/-- If each compact object is a summand of some `a ⊙ₗ g`, all evaluations split. -/
lemma exists_section_ev (h : ∀ n : N, IsFinitelyPresentable.{v} n →
      ∃ a : A, Nonempty (Retract n (a ⊙ₗ g))) (n : N) :
    ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) n
  have hsec : ∀ i, ∃ s : S i ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = c.inj i ≫ a.hom := fun i ↦ by
    obtain ⟨b, ⟨r⟩⟩ := h (S i) (IsIndFiniteSemisimple.isFinitelyPresentable_simple
        (k := k) _ (hS i))
    exact ⟨r.i ≫ transpose adj (r.r ≫ c.inj i ≫ a.hom) ⊵ₗ g, by simp [r.retract_assoc]⟩
  choose s hs using hsec
  refine ⟨a.inv ≫ Cofan.IsColimit.desc hc s, ?_⟩
  rw [← cancel_epi a.hom]
  refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_
  simp [hs i]

end InternalEnd

section Free

variable {k : Type w} [CommRing k] {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M]
  (T : Monad M) [(T : M ⥤ M).Additive] [(T : M ⥤ M).Linear k]

attribute [local instance] InternalEnd.algebraLinear

/-- Morphisms out of a free algebra, as a linear space. -/
noncomputable def freeHomLinearEquiv (X : M) (Y : T.Algebra) :
    (T.free.obj X ⟶ Y) ≃ₗ[k] (X ⟶ Y.A) :=
  { T.adj.homEquiv X Y with
    map_add' := fun f f' ↦ by
      change T.adj.homEquiv X Y (f + f') = T.adj.homEquiv X Y f + T.adj.homEquiv X Y f'
      simp only [Adjunction.homEquiv_unit]
      exact Preadditive.comp_add _ _ _ _ _ _
    map_smul' := fun c f ↦ by
      change T.adj.homEquiv X Y (c • f) = c • T.adj.homEquiv X Y f
      simp only [Adjunction.homEquiv_unit]
      exact Linear.comp_smul _ _ _ _ _ _ }

end Free

namespace CentralAlgebraComposition

variable {k : Type w} [Field k] {A B E : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}

attribute [local instance] InternalEnd.algebraLinear

/-- If each compact object of `D` is a summand of the image of an object of `B`, there is a
compact object `K` of `B` corepresenting the morphisms into the unit of `D`, and in a composite
of `C` and `D` the morphisms from the image of a pair `(c, 1)` to that of the pair of units are
the morphisms from `c` into the image of `K`. -/
theorem exists_linearEquiv_hom_proj_unit (γ : CentralAlgebraComposition C D T)
    (hB : B.IsBraidedFusion) (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    (hsurj : ∀ d, IsFinitelyPresentable.{w} d →
      ∃ b, Nonempty (Retract d (D.leftFunctor.obj b))) :
    ∃ (K : B.carrier) (eps : D.leftFunctor.obj K ⟶ 𝟙_ D.carrier),
      IsFinitelyPresentable.{w} K ∧
      (∀ b, Function.Bijective fun g : b ⟶ K ↦ D.leftFunctor.map g ≫ eps) ∧
      ∀ c, Nonempty ((γ.proj.obj (c, 𝟙_ D.carrier) ⟶
          γ.proj.obj (𝟙_ C.carrier, 𝟙_ D.carrier)) ≃ₗ[k] (c ⟶ C.rightFunctor.obj K)) := by
  obtain ⟨iB, hB⟩ := hB
  obtain ⟨iC, hC⟩ := hC
  obtain ⟨iD, hD⟩ := hD
  let _ := iB.abelian
  let _ := iC.abelian
  let _ := iD.abelian
  let _ := restrictRightAction C.rightFunctor C.carrier
  let _ := restrictLeftAction D.leftFunctor D.carrier
  have hR : IsCocontinuousLinear k C.rightFunctor :=
    ⟨C.central.right_additive, C.central.right_linear, C.central.right_preservesColimits⟩
  have hL : IsCocontinuousLinear k D.leftFunctor :=
    ⟨D.central.left_additive, D.central.left_linear, D.central.left_preservesColimits⟩
  have hDr := fun d ↦ hL.comp (D.isCocontinuousLinear_tensorRight d)
  have hDl := fun b ↦ D.isCocontinuousLinear_tensorLeft (D.leftFunctor.obj b)
  have hCr := fun b ↦ C.isCocontinuousLinear_tensorRight (C.rightFunctor.obj b)
  have hCl := fun c ↦ hR.comp (C.isCocontinuousLinear_tensorLeft c)
  have h1 : IsFinitelyPresentable.{w} (𝟙_ D.carrier) :=
    IsIndFiniteSemisimple.isFinitelyPresentable_unit k
      (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
      fun X hX ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2
  obtain ⟨U, adj, hUc, hU, htau⟩ := exists_internalHom hDr hDl (𝟙_ D.carrier)
  have hsplit := InternalEnd.exists_section_ev (k := k) adj fun d hd ↦ by
    obtain ⟨b, ⟨r⟩⟩ := hsurj d hd
    exact ⟨b, ⟨r.trans (Retract.ofIso (ρ_ _).symm)⟩⟩
  refine ⟨U.obj (𝟙_ D.carrier), (ρ_ _).inv ≫ InternalEnd.ev adj (𝟙_ D.carrier), hUc _ h1,
    fun b ↦ ?_, fun c ↦ ?_⟩
  · let e := (adj.homEquiv b (𝟙_ D.carrier)).symm.trans ((ρ_ (D.leftFunctor.obj b)).homFromEquiv)
    convert e.bijective using 1
    funext g
    change _ = (ρ_ _).inv ≫ (adj.homEquiv _ _).symm g
    rw [adj.homEquiv_counit]
    exact (rightUnitor_inv_naturality_assoc (D.leftFunctor.map g) _)
  have := IsIndFiniteSemisimple.isLocallyPresentable k (M := C.carrier)
  have := IsIndFiniteSemisimple.hasColimits k (M := C.carrier)
  have := (InternalEnd.monad_isCocontinuousLinear adj C.carrier hCr).additive
  have := (InternalEnd.monad_isCocontinuousLinear adj C.carrier hCr).linear
  have h₀ := InternalEnd.isBalancedDeligneKellyProduct adj hCr hCl hU hsplit
  obtain ⟨e, he, ⟨i⟩⟩ := h₀.exists_equivalence γ.universal
  have := he.additive
  have := he.linear
  let M := InternalEnd.monad adj C.carrier
  let φ (c : C.carrier) : e.functor.obj (M.free.obj c) ≅ γ.proj.obj (c, 𝟙_ D.carrier) :=
    { hom := (i.hom.toNatTrans.app c).app (𝟙_ D.carrier)
      inv := (i.inv.toNatTrans.app c).app (𝟙_ D.carrier)
      hom_inv_id := congrArg (fun t ↦ (t.toNatTrans.app c).app (𝟙_ D.carrier)) i.hom_inv_id
      inv_hom_id := congrArg (fun t ↦ (t.toNatTrans.app c).app (𝟙_ D.carrier)) i.inv_hom_id }
  exact ⟨(Linear.homCongr k (φ c) (φ _)).symm ≪≫ₗ
    (LinearEquiv.ofBijective (e.functor.mapLinearMap k)
      ⟨e.functor.map_injective, e.functor.map_surjective⟩).symm ≪≫ₗ freeHomLinearEquiv M _ _ ≪≫ₗ
      Linear.homCongr k (Iso.refl _) (λ_ (C.rightFunctor.obj (U.obj (𝟙_ D.carrier))))⟩

end CentralAlgebraComposition

end Canon
