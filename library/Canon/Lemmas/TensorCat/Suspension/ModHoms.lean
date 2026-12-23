import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.Lemmas.Bimod.TensorPseudofunctorEquivalence
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.TensorCat.Suspension.ModLinear

/-!
# The categories of module functors between finite semisimple module categories are semisimple

Over an algebraically closed field of characteristic zero every finite semisimple right module
category over a multifusion category is the category of left modules of a separable algebra, and
the module functors between two of these are the bimodules, which form a semisimple finite
abelian category (Douglas–Reutter, Proposition 1.3.13; Etingof–Nikshych–Ostrik, Theorem 2.18).

* `TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian`: semisimple finite abelian categories
  are finite semisimple categories.
* `CategoryTheory.SemisimpleModuleCat.isFiniteAbelian_and_isSemisimple_hom`,
  `CategoryTheory.SemisimpleModuleCat.linearIsFiniteSemisimple_hom`: the module functors.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory Bicategory

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

/-- A semisimple finite abelian linear category is a finite semisimple category. -/
theorem TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian (k : Type*) [Field k] (C : Type*)
    [Category C] [Preadditive C] [Linear k C] [TensorCat.IsFiniteAbelian k C]
    [TensorCat.IsSemisimple C] : Linear.IsFiniteSemisimple k C := by
  classical
  obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨n, S, -, hall⟩ := TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := C)
  refine ⟨?_, TensorCat.IsLocallyFinite.finite_hom, Finset.univ.image S, fun T hT => ?_⟩
  · exact
      { isSemisimpleObject := fun X => by
          obtain ⟨m, T, b, hT, hb, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject X
          exact ⟨m, T, b, hT, hb, ⟨e.symm⟩⟩
        comp_ne_zero := fun {X Y Z} _ _ _ {f g} hf hg h => hg (by
          have := isIso_of_hom_simple hf
          rwa [← cancel_epi f, comp_zero])
        out := fun n => (HasFiniteBiproducts.of_hasFiniteProducts (C := C)).out n
        idempotents_split := IsIdempotentComplete.idempotents_split }
  · obtain ⟨i, hi⟩ := hall T hT
    exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩

namespace CategoryTheory.Bicategory.SeparableMonad

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A] [IsIdempotentComplete A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {P Q : SeparableMonad (MonoidalDelooping A)}

/-- The transformation of tensor functors depends linearly on the map of bimodules. -/
theorem leftModMap₂_add_smul {M N : P ⟶ Q} (φ ψ χ : M ⟶ N) (r : k)
    (h : (bimodHom χ).hom = (bimodHom φ).hom + r • (bimodHom ψ).hom) :
    leftModMap₂ k χ = leftModMap₂ k φ + r • leftModMap₂ k ψ := by
  refine leftModMap_hom_ext k fun X => ?_
  change (tensorData M).π X ≫ _ = (tensorData M).π X ≫
    (((leftModMap₂ k φ).1.app X).hom + r • ((leftModMap₂ k ψ).1.app X).hom)
  rw [Preadditive.comp_add, Linear.comp_smul, π_leftModMap₂, π_leftModMap₂, π_leftModMap₂, h,
    MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

variable (P Q) in
/-- Bimodules as module functors between categories of left modules. -/
noncomputable def bimodToHom :
    Bimod Q.algebra P.algebra ⥤ (leftModObj k P ⟶ leftModObj k Q) :=
  haveI := bimodFunctor_isEquivalence (P := P) (Q := Q)
  (bimodFunctor P Q).inv ⋙ (leftModPseudofunctor k A).mapFunctor P Q

/-- Bimodules are the module functors between categories of left modules. -/
theorem bimodToHom_isEquivalence : (bimodToHom k P Q).IsEquivalence := by
  have := bimodFunctor_isEquivalence (P := P) (Q := Q)
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (bimodFunctor P Q).inv
    ((leftModPseudofunctor k A).mapFunctor P Q) _
    (leftModPseudofunctor_mapFunctor_isEquivalence k P Q)

omit [Preadditive A] [MonoidalPreadditive A] [HasCoequalizers A] [IsIdempotentComplete A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The underlying map of a preimage under the equivalence with bimodules. -/
theorem bimodHom_inv_map_hom {M N : Bimod Q.algebra P.algebra} (f : M ⟶ N) :
    haveI := bimodFunctor_isEquivalence (P := P) (Q := Q)
    (bimodHom ((bimodFunctor P Q).inv.map f)).hom =
      ((bimodFunctor P Q).asEquivalence.counitIso.hom.app M).hom ≫ f.hom ≫
        ((bimodFunctor P Q).asEquivalence.counitIso.inv.app N).hom := by
  have := bimodFunctor_isEquivalence (P := P) (Q := Q)
  exact congrArg Bimod.Hom.hom ((bimodFunctor P Q).asEquivalence.fun_inv_map M N f)

/-- The passage from bimodules to module functors is additive. -/
theorem bimodToHom_additive : (bimodToHom k P Q).Additive where
  map_add {M N f g} :=
    haveI := bimodFunctor_isEquivalence (P := P) (Q := Q)
    (leftModMap₂_add_smul k ((bimodFunctor P Q).inv.map f) ((bimodFunctor P Q).inv.map g)
      ((bimodFunctor P Q).inv.map (f + g)) 1 (by
      simp only [bimodHom_inv_map_hom]
      change _ ≫ (f.hom + g.hom) ≫ _ = _
      simp only [Preadditive.add_comp, Preadditive.comp_add]
      exact congrArg (_ + ·) (one_smul k _).symm)).trans (by rw [one_smul]; rfl)

/-- The passage from bimodules to module functors is linear. -/
theorem bimodToHom_linear : (bimodToHom k P Q).Linear k where
  map_smul {M N} f r := by
    have := bimodFunctor_isEquivalence (P := P) (Q := Q)
    have := bimodToHom_additive k (P := P) (Q := Q)
    have h := leftModMap₂_add_smul k ((bimodFunctor P Q).inv.map (0 : M ⟶ N))
      ((bimodFunctor P Q).inv.map f) ((bimodFunctor P Q).inv.map (r • f)) r (by
        simp only [bimodHom_inv_map_hom]
        change _ ≫ (r • f.hom) ≫ _ = _ ≫ (0 : M.X ⟶ N.X) ≫ _ + _
        simp only [Linear.smul_comp, Linear.comp_smul]
        erw [zero_comp, comp_zero, zero_add]
        rfl)
    refine h.trans ?_
    change (bimodToHom k P Q).map 0 + _ = _
    rw [Functor.map_zero]
    exact zero_add _

end CategoryTheory.Bicategory.SeparableMonad

namespace CategoryTheory.SemisimpleModuleCat

open Bicategory.SeparableMonad

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A]

/-- The module functors between two finite semisimple module categories over a multifusion
category form a finite abelian category which is semisimple. -/
theorem isFiniteAbelian_and_isSemisimple_hom (M N : SemisimpleModuleCat.{v, max u v} k A) :
    TensorCat.IsFiniteAbelian k (M ⟶ N) ∧ TensorCat.IsSemisimple (M ⟶ N) := by
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k A
  have := TensorCat.IsMultitensor.hasCoequalizers k A
  have := TensorCat.IsMultitensor.preservesColimits_tensorLeft k (C := A)
  have := TensorCat.IsMultitensor.preservesColimits_tensorRight k (C := A)
  obtain ⟨P, ⟨eP⟩⟩ := exists_leftModObj_equivalence k M
  obtain ⟨Q, ⟨eQ⟩⟩ := exists_leftModObj_equivalence k N
  have := TensorCat.Bimod.isFiniteAbelian_of_isSeparableAlgebra k (A := Q.algebra)
    (B := P.algebra) (isSeparableAlgebra_algebra Q) (isSeparableAlgebra_algebra P)
  have := TensorCat.Bimod.isSemisimple_of_isSeparableAlgebra k (A := Q.algebra)
    (B := P.algebra) (isSeparableAlgebra_algebra Q) (isSeparableAlgebra_algebra P)
  have := locallyLinear (k := k) (A := A)
  have := bimodToHom_isEquivalence k (P := P) (Q := Q)
  have := bimodToHom_additive k (P := P) (Q := Q)
  have := bimodToHom_linear k (P := P) (Q := Q)
  let G : Bimod Q.algebra P.algebra ⥤ (M ⟶ N) :=
    bimodToHom k P Q ⋙ precomp _ eP.inv ⋙ postcomp _ eQ.hom
  have : (precomp (leftModObj k Q) eP.inv).IsEquivalence :=
    (eP.precompEquivalence (leftModObj k Q)).isEquivalence_inverse
  have : (postcomp M eQ.hom).IsEquivalence := (eQ.postcompEquivalence M).isEquivalence_functor
  have : G.IsEquivalence := inferInstanceAs (_ ⋙ _ ⋙ _).IsEquivalence
  have : G.Additive :=
    haveI : (precomp (leftModObj k Q) eP.inv).Additive :=
      ⟨fun {_ _ f g} => LocallyLinear.whiskerLeft_add (k := k) eP.inv f g⟩
    haveI : (postcomp M eQ.hom).Additive :=
      ⟨fun {_ _ f g} => LocallyLinear.add_whiskerRight (k := k) f g eQ.hom⟩
    inferInstanceAs (_ ⋙ _ ⋙ _).Additive
  have : G.Linear k :=
    haveI : (precomp (leftModObj k Q) eP.inv).Linear k :=
      ⟨fun f r => LocallyLinear.whiskerLeft_smul (k := k) eP.inv r f⟩
    haveI : (postcomp M eQ.hom).Linear k :=
      ⟨fun f r => LocallyLinear.smul_whiskerRight (k := k) r f eQ.hom⟩
    inferInstanceAs ((_ ⋙ _ ⋙ _).Linear k)
  have h₁ : G.asEquivalence.functor.Additive := ‹G.Additive›
  have h₂ : G.asEquivalence.functor.Linear k := ‹G.Linear k›
  exact ⟨TensorCat.IsFiniteAbelian.of_equivalence k G.asEquivalence,
    TensorCat.IsSemisimple.of_isEquivalence G⟩

/-- The categories of 1-morphisms of the bicategory of finite semisimple module categories over
a multifusion category are finite semisimple. -/
theorem linearIsFiniteSemisimple_hom (M N : SemisimpleModuleCat.{v, max u v} k A) :
    Linear.IsFiniteSemisimple k (M ⟶ N) := by
  obtain ⟨_, _⟩ := isFiniteAbelian_and_isSemisimple_hom M N
  exact TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian k (M ⟶ N)

end CategoryTheory.SemisimpleModuleCat
