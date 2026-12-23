/-
Restriction to the small quantum group as a ribbon functor.
-/
import Canon.ChainFactorization.CharacterVariety.BraidingData
import Canon.Lemmas.StatementNotions.SmallHopf.BaseChange
import Canon.Lemmas.StatementNotions.SmallHopf.RepBraided
import Canon.Lemmas.StatementNotions.SmallHopf.RibbonElement

/-!
# Restriction to the small quantum group as a ribbon functor

The representations of the small quantum group `u_q` at a root of unity are the relative tensor
product of vector spaces and `Rep_q(G)` over the representations of the group. The canonical functor
from `Rep_q(G)` to it is the restriction to `u_q`. It takes the braiding and the twist of `Rep_q(G)`
to those of the R-matrix and the ribbon element of `u_q`, and no other braiding and twist of the
representations of `u_q` have this property.

* `StatementNotions.SmallHopf.IsRibbonProduct`: the relative tensor product as a ribbon category.
* `StatementNotions.SmallHopf.exists_isRibbonProduct_iff`: its braiding and its twist.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open Functor.LaxMonoidal PrTensor TensorCat FurtherNotions.ModuliAlgebra StatementNotions.VectorProduct

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The representations of the small quantum group with the braiding `b` and the twist `θ` are **the
relative tensor product of vector spaces and `Rep_q(G)`** over the representations of the group **as
a ribbon category**: the balanced functor `(V, X) ↦ V ⊗ X` is universal, and its restriction to
`Rep_q(G)` takes the braiding and the twist of `Rep_q(G)` to `b` and `θ`. -/
structure IsRibbonProduct (hq : G.IsFrobeniusOrder q) (D : RibbonDatum G ℂ q)
    (b : BraidedCategory (BialgebraRep ℂ (SmallHopf G q)))
    (θ : 𝟭 (BialgebraRep ℂ (SmallHopf G q)) ≅ 𝟭 (BialgebraRep ℂ (SmallHopf G q))) : Prop where
  /-- The balanced functor is universal. -/
  isRelativeDeligneKellyProduct :
    letI := rightActionThrough (ClassicalRep.forget (G := G) (k := ℂ))
    letI := leftActionThrough (ReductiveDatum.frobeniusPullback hq)
    IsRelativeDeligneKellyProduct ℂ (balancedProduct hq)
  /-- The braiding of `Rep_q(G)` goes to `b`. -/
  map_braiding (X Y : LocallyFiniteLusztigRep G ℂ q) :
    letI := braided D
    μ (restriction G q) X Y ≫ (restriction G q).map (β_ X Y).hom =
      (β_ ((restriction G q).obj X) ((restriction G q).obj Y)).hom ≫ μ (restriction G q) Y X
  /-- The twist of `Rep_q(G)` goes to `θ`. -/
  map_twist (X : LocallyFiniteLusztigRep G ℂ q) :
    (restriction G q).map ((balancing D).hom.app X) = θ.hom.app ((restriction G q).obj X)

/-- The morphisms from an object of finite rank commute with the small quantum group. -/
theorem isRepHom_localRep {A : FreeLusztigRep G ℂ q} {X : LocallyFiniteLusztigRep G ℂ q}
    (f : A.obj ⟶ X.obj) : Hopf.IsRepHom (rep A) (localRep X) f.1 := fun h => by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
  exact f.2.1 a

/-- Every vector of a representation of the small quantum group comes from an object of
`Rep_q(G)`. -/
theorem exists_restriction_hom [hq : Fact (G.IsFrobeniusOrder q)]
    (M : BialgebraRep ℂ (SmallHopf G q)) (m : M) :
    ∃ (X : LocallyFiniteLusztigRep G ℂ q) (f : (restriction G q).obj X ⟶ M) (x : X.obj.V),
      f.toLinearMap x = m := by
  have key (N : ModuleCat.{0} (SmallHopf G q)) (n : N) :
      ∃ g : ModuleCat.of (SmallHopf G q) (SmallHopf G q) ⟶ N, g.hom 1 = n :=
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton _ N n), one_smul _ n⟩
  let E := BialgebraRep.equivModuleCat ℂ (SmallHopf G q)
  obtain ⟨X, -, s, r, h⟩ := exists_retract (G := G) (q := q)
  obtain ⟨g, hg⟩ := key (E.functor.obj M) m
  refine ⟨X, E.functor.preimage (r ≫ g), s.hom 1, ?_⟩
  have h1 : (E.functor.map (E.functor.preimage (r ≫ g))).hom (s.hom 1) = g.hom ((s ≫ r).hom 1) := by
    rw [E.functor.map_preimage]
    rfl
  rw [h] at h1
  exact h1.trans hg

variable {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
  (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
include hR

/-- The braiding of `Rep_q(G)` is that of the R-matrix of the small quantum group. -/
theorem braiding_eq_braidMap (X Y : LocallyFiniteLusztigRep G ℂ q) :
    letI := braided D
    (β_ X Y).hom.hom.1 = Hopf.braidMap R (localRep X) (localRep Y) := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨A, B, f, g, s, rfl⟩ := exists_free_tensor X Y t
  refine (braiding_map D f g s).trans ?_
  rw [← hR A B]
  exact (LinearMap.congr_fun (Hopf.braidMap_natural R (isRepHom_localRep f) (isRepHom_localRep g))
    s).symm

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- The twist of `Rep_q(G)` is the action of the inverse of the ribbon element. -/
theorem balancing_eq_localRep (X : LocallyFiniteLusztigRep G ℂ q) :
    ((balancing D).hom.app X).hom.1 = localRep X (Ring.inverse (ribbonElement R)) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨A, f, -, hf⟩ := exists_free_hom X {v}
  obtain ⟨a, rfl⟩ := hf v (Finset.mem_singleton_self v)
  refine (congrArg (fun g => g.1 a) (comp_balancing D f)).trans ?_
  refine Eq.trans ?_ (LinearMap.congr_fun (isRepHom_localRep f _) a)
  rw [rep_inverse_ribbonElement hR]
  rfl

/-- The braiding and the twist of the relative tensor product are those of the R-matrix and of the
ribbon element. -/
theorem isRibbonProduct_iff {b : BraidedCategory (BialgebraRep ℂ (SmallHopf G q))}
    {θ : 𝟭 (BialgebraRep ℂ (SmallHopf G q)) ≅ 𝟭 (BialgebraRep ℂ (SmallHopf G q))} :
    IsRibbonProduct hq.1 D b θ ↔
      b = repBraided (R := R) (isUniversalRMatrix hR) ∧
        θ = repTwist (R := R) (isRibbonElement hR) := by
  constructor
  · rintro ⟨-, hb, hθ⟩
    let b' := repBraided (R := R) (isUniversalRMatrix hR)
    have key (M N : BialgebraRep ℂ (SmallHopf G q)) :
        (b.braiding M N).hom = (b'.braiding M N).hom := by
      refine BialgebraRep.Hom.ext (TensorProduct.ext' fun m n => ?_)
      obtain ⟨X, f, x, rfl⟩ := exists_restriction_hom M m
      obtain ⟨Y, g, y, rfl⟩ := exists_restriction_hom N n
      have h1 := congrArg (fun h => h.toLinearMap (x ⊗ₜ[ℂ] y)) (b.braiding_naturality f g)
      have h2 := congrArg (fun h => h.toLinearMap (x ⊗ₜ[ℂ] y)) (b'.braiding_naturality f g)
      have h3 := congrArg (fun h => h.toLinearMap (x ⊗ₜ[ℂ] y)) (hb X Y)
      have h4 := LinearMap.congr_fun (braiding_eq_braidMap hR X Y) (x ⊗ₜ[ℂ] y)
      refine h1.trans (Eq.trans ?_ h2.symm)
      exact congrArg (TensorProduct.map g.toLinearMap f.toLinearMap) (h3.symm.trans h4)
    constructor
    · have h : b.braiding = b'.braiding := funext₂ fun M N => Iso.ext (key M N)
      cases b
      cases h
      rfl
    · refine Iso.ext (NatTrans.ext (funext fun M => BialgebraRep.Hom.ext
        (LinearMap.ext fun m => ?_)))
      obtain ⟨X, f, x, rfl⟩ := exists_restriction_hom M m
      have h1 := congrArg (fun h => h.toLinearMap x) (θ.hom.naturality f)
      have h2 := congrArg (fun h => h.toLinearMap x) (hθ X)
      have h3 := LinearMap.congr_fun (balancing_eq_localRep hR X) x
      refine h1.trans ((congrArg f.toLinearMap (h2.symm.trans h3)).trans ?_)
      exact LinearMap.congr_fun (f.comm _) x
  · rintro ⟨rfl, rfl⟩
    exact ⟨isRelativeDeligneKellyProduct hq.1,
      fun X Y => BialgebraRep.Hom.ext (braiding_eq_braidMap hR X Y),
      fun X => BialgebraRep.Hom.ext (balancing_eq_localRep hR X)⟩

omit hR hq in
/-- **The representations of the small quantum group** of a factorisable braiding are the relative
tensor product of vector spaces and `Rep_q(G)` over the representations of the group as a ribbon
category, with the braiding of a factorizable R-matrix and the twist of a ribbon element. -/
theorem exists_isRibbonProduct_iff (hq : G.IsFrobeniusOrder q)
    (hD : ShortProofs.IsFactorisableBraiding D) :
    ∃ (R : SmallHopf G q ⊗[ℂ] SmallHopf G q) (v : SmallHopf G q)
      (hv : Hopf.IsRibbonElement ℂ R v), Hopf.IsFactorizable ℂ R ∧
        ∀ b θ, IsRibbonProduct hq D b θ ↔
          b = repBraided hv.toIsUniversalRMatrix ∧ θ = repTwist hv := by
  have := Fact.mk hq
  obtain ⟨R, hR, hf⟩ := hD
  exact ⟨R, _, isRibbonElement hR, hf, fun b θ => isRibbonProduct_iff hR⟩

end StatementNotions.SmallHopf

end
