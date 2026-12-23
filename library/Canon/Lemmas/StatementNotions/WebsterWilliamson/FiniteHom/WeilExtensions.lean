import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.WeilModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.IsoAlgebraExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Small
import Canon.Lemmas.WeightDuality.SiteComparison

/-!
# Extensions of Weil sheaves

The inverse image of sheaves under the Frobenius automorphism is an equivalence. So the extensions
of Weil sheaves form finite groups, if those of the underlying sheaves do.

## Main definitions

* `WebsterWilliamson.frobeniusPower S F R n`: the inverse image of sheaves under a power of the
  inverse of the Frobenius automorphism.

## Main results

* `WebsterWilliamson.WeilModule.finite_ext`
-/

universe w w'

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open QuotientStack

section Conjugates

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

theorem QuotientStack.LisseEtale.comp_eqToHom_eq {p p' q q' : LisseEtale S F} (hp : p' = p)
    (hq : q' = q) {f : p ⟶ q} {f' : p' ⟶ q'} (h : f'.algHom ≍ f.algHom) (h' : f'.translation ≍ f.translation) :
    f' ≫ eqToHom hq = eqToHom hp ≫ f := by
  subst hp hq
  exact (Category.comp_id _).trans ((LisseEtale.Hom.ext (eq_of_heq h) (eq_of_heq h')).trans
    (Category.id_comp _).symm)

/-- Two functors to the lisse-étale site are isomorphic, if they have the same values. -/
def QuotientStack.LisseEtale.isoOfEq {C : Type*} [Category* C] {G H : C ⥤ LisseEtale S F}
    (e : ∀ p, G.obj p = H.obj p) (h : ∀ {p q} (f : p ⟶ q), (G.map f).algHom ≍ (H.map f).algHom)
    (h' : ∀ {p q} (f : p ⟶ q), (G.map f).translation ≍ (H.map f).translation) : G ≅ H :=
  NatIso.ofComponents (fun p ↦ eqToIso (e p)) fun {p q} f ↦
    comp_eqToHom_eq (e p) (e q) (h f) (h' f)

theorem algHom_conj_map_heq (σ : F ≃ₐ[k] F) {p q : LisseEtale S F} (f : p ⟶ q) :
    ((LisseEtale.conj σ).map f).algHom ≍ f.algHom :=
  heq_of_eq (LisseEtale.algHom_conj_map σ f)

theorem translation_conj_map_heq (σ : F ≃ₐ[k] F) {p q : LisseEtale S F} (f : p ⟶ q) :
    ((LisseEtale.conj σ).map f).translation ≍ f.translation :=
  heq_of_eq (LisseEtale.translation_conj_map σ f)

/-- The conjugates under two automorphisms give the conjugate under their product. -/
def conjComp {σ τ ρ : F ≃ₐ[k] F} (h : σ * τ = ρ) :
    LisseEtale.conj (S := S) σ ⋙ LisseEtale.conj τ ≅ LisseEtale.conj ρ :=
  LisseEtale.isoOfEq (fun _ ↦ by subst h; rfl)
    (fun f ↦ ((algHom_conj_map_heq τ _).trans (algHom_conj_map_heq σ f)).trans
      (algHom_conj_map_heq ρ f).symm)
    (fun f ↦ ((translation_conj_map_heq τ _).trans (translation_conj_map_heq σ f)).trans
      (translation_conj_map_heq ρ f).symm)

variable (S F) in
/-- The conjugate under the identity. -/
def conjOne : LisseEtale.conj (S := S) (1 : F ≃ₐ[k] F) ≅ 𝟭 _ :=
  LisseEtale.isoOfEq (fun _ ↦ rfl) (algHom_conj_map_heq _) (translation_conj_map_heq _)

end Conjugates

section Powers

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The inverse image of sheaves under a power of the inverse of the Frobenius automorphism. -/
abbrev frobeniusPower (n : ℤ) : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  (LisseEtale.conj
    (FiniteField.frobeniusAlgEquivOfAlgebraic k F ^ n)).sheafPushforwardContinuous _ _ _

/-- The inverse image under the identity. -/
def frobeniusPowerZero : frobeniusPower S F R 0 ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (conjOne S F) _ _

/-- The inverse image under the Frobenius automorphism, after that under a power. -/
def frobeniusPowerCompPullback {m n : ℤ} (h : m + 1 = n) :
    frobeniusPower S F R n ⋙ frobeniusSheafPullback S F R ≅ frobeniusPower S F R m :=
  Functor.sheafPushforwardContinuousComp' (conjComp (by
    subst h
    change (FiniteField.frobeniusAlgEquivOfAlgebraic k F)⁻¹ * _ = _
    rw [add_comm, zpow_add, zpow_one, inv_mul_cancel_left])) _ _ _ _

/-- The inverse image under the Frobenius automorphism, before that under a power. -/
def pullbackCompFrobeniusPower {m n : ℤ} (h : m + 1 = n) :
    frobeniusSheafPullback S F R ⋙ frobeniusPower S F R n ≅ frobeniusPower S F R m :=
  Functor.sheafPushforwardContinuousComp' (conjComp (by
    subst h
    change _ * (FiniteField.frobeniusAlgEquivOfAlgebraic k F)⁻¹ = _
    rw [zpow_add, zpow_one, mul_inv_cancel_right])) _ _ _ _

instance : (frobeniusSheafPullback S F R).IsEquivalence :=
  .mk' (frobeniusPower S F R 1)
    (pullbackCompFrobeniusPower S F R (zero_add 1) ≪≫ frobeniusPowerZero S F R).symm
    (frobeniusPowerCompPullback S F R (zero_add 1) ≪≫ frobeniusPowerZero S F R)

end Powers

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
  [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))] [HasExt.{w'} (WeilModule S F R)]

/-- If the extensions of the underlying sheaves form finite groups, then so do the extensions of
Weil sheaves. -/
theorem WeilModule.finite_ext {V W : WeilModule S F R}
    (h : ∀ n, Finite (Abelian.Ext ((forget S F R).obj V) ((forget S F R).obj W) n)) (n : ℕ) :
    Finite (Abelian.Ext V W n) := by
  let : Abelian (IsoAlgebra (frobeniusSheafPullback S F R)) :=
    inferInstanceAs (Abelian (WeilModule S F R))
  have : HasExt.{w'} (IsoAlgebra (frobeniusSheafPullback S F R)) :=
    inferInstanceAs (HasExt.{w'} (WeilModule S F R))
  have : (IsoAlgebra.forget (frobeniusSheafPullback S F R)).Additive :=
    inferInstanceAs (forget S F R).Additive
  have : PreservesFiniteLimits (IsoAlgebra.forget (frobeniusSheafPullback S F R)) :=
    inferInstanceAs (PreservesFiniteLimits (forget S F R))
  have : PreservesFiniteColimits (IsoAlgebra.forget (frobeniusSheafPullback S F R)) :=
    inferInstanceAs (PreservesFiniteColimits (forget S F R))
  have (n : ℤ) : (frobeniusPower S F R n).PreservesMonomorphisms :=
    have : (frobeniusPower S F R n).IsRightAdjoint := WeightDuality.isRightAdjoint_siteRestriction _
    inferInstance
  exact finite_ext_isoAlgebra (P := frobeniusSheafPullback S F R) inferInstance
    (T := frobeniusPower S F R) (frobeniusPowerZero S F R) (frobeniusPowerCompPullback S F R)
    (K := V) (L := W) h n

end WebsterWilliamson
