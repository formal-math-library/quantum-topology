import Canon.Models.FoundationalLemmas.RegularBimoduleMonoid

/-!
# The underlying object of a monoid as a bimodule over itself

In sets with the cartesian product the underlying object of every bimodule of a monoid over
itself is one set, in bijection with the monoid.
-/

namespace FoundationalLemmas

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

attribute [local instance] TypeProd.isSymmetricMonoidal_proj isDeltaMonoidal_prodTypes

variable {M : Type} [Monoid M]

/-- **The underlying object is the monoid itself**: a family with one member, in bijection with
`M`. -/
theorem exists_underlying_equiv {B}
    (h : IsRegularBimodule TypeProd.proj (monoidDeltaAlg M) B) :
    ∃ X : TypeProd, (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app _
        (leftModuleUnderlying prodTypes B.1) = nerveEquiv.symm X ∧
      X.card = 1 ∧ ∀ j, Nonempty (M ≃ X.mem j) := by
  obtain ⟨S, η, hS, hI, hi, hb⟩ := exists_pairingTransformation M h
  let z : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  have hz : (DeltaN.addMarked.op ⋙ DeltaN.cut.{1} 1).obj z = TypeProd.index.obj (S.obj z) :=
    (CategoryTheory.Functor.congr_obj hI z).symm
  have hcard : (S.obj z).card = 1 :=
    (congrArg (fun p : FinPtd.{1} => p.card) hz).symm.trans
      (Fin.prod_univ_one fun k => ((DeltaN.addMarked.obj z.unop).shape k).len)
  refine ⟨S.obj z, ?_, hcard, fun j => ?_⟩
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌)) hS).symm.trans
      (nerveMap_app_mk₀ S z)
  · obtain ⟨i, hi'⟩ := exists_eq_some_of_heq hz.symm (hi z) (0 : Fin 1)
      (by exact fun h => Option.some_ne_none _ h)
    have hsub : Subsingleton (Fin (S.obj z).card) := by rw [hcard]; infer_instance
    obtain rfl : i = j := @Subsingleton.elim (Fin (S.obj z).card) hsub i j
    have hb₀ : Function.Bijective fun a : M => (η.app z).map i fun _ _ => a := by
      refine ⟨fun a b hab => congrFun (congrFun ((hb z i).1 hab) (0 : Fin 1)) hi', fun m => ?_⟩
      obtain ⟨w, hw⟩ := (hb z i).2 m
      refine ⟨w (0 : Fin 1) hi', (congrArg _ (funext fun c => funext fun hc => ?_)).trans hw⟩
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    exact ⟨Equiv.ofBijective _ hb₀⟩

end FoundationalLemmas
