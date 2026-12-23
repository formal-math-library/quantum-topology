import Canon.Lemmas.OblomkovRozansky.PushInvariants
import Canon.OblomkovRozansky.ClosureInvariants

/-!
# The fixed part of the derived invariants

The complex of the derived invariants of `B` in a factorization consists of cochains on a product
with `B`, on which `B` acts by translation.  The cochains that `B` fixes are those of the unipotent
radical with values in the factorization itself.

## Main results

* `OblomkovRozansky.exists_fixed_descendedComplex_equiv`,
  `OblomkovRozansky.exists_fixed_invariantComplex_equiv`.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ} {S : BorelSpace Unit unitFunctions n 1}

/-- The pullback of cochains along the projection that forgets `b`. -/
private theorem comap_productSnd {W : Type*} [AddCommGroup W] [Module ℂ W]
    (g : Finset (Root n 1) → S.Point → W) (T : Finset (Root n 1)) (z : (productSpace S).Point) :
    (productSnd S).comap g T z = g T z.2 := by
  have hT : T.map (Root.mapCopy (productSnd S).copies) = T := by
    rw [show Root.mapCopy (productSnd S).copies = Function.Embedding.refl _ from
      Function.Embedding.ext fun _ => rfl, Finset.map_refl]
  have h := congrFun (Forms.comap_apply_map (e := Root.mapCopy (productSnd S).copies)
    (productSnd S).toFun g T) z
  rwa [hT] at h

/-- **The fixed part of the derived invariants**: restricted to `b = 1`, the elements of the complex
that `B` fixes are the cochains of the unipotent radical with values in the factorization that the
torus leaves invariant, with the total differential. -/
theorem exists_fixed_descendedComplex_equiv (π : TripleMap S)
    (P : MixedFactorization S fun _ => 0) :
    ∃ e : {m : invariantCochains (productPullback P) //
        ∀ c : borelSubgroup n, (descendedComplex π P).rep ((), fun _ => c, 1) m = m} ≃
          invariantCochains P,
      (∀ m T z, (e m).1 T z = m.1.1 T ((1 : borelSubgroup n), z)) ∧
      ∀ m m', m'.1 = (descendedComplex π P).differential m.1 → (e m').1 = P.total (e m).1 := by
  have hrep : ∀ (c : borelSubgroup n) (m : invariantCochains (productPullback P)) T z,
      ((descendedComplex π P).rep ((), fun _ => c, 1) m : invariantCochains (productPullback P)).1
        T z = m.1 T (c⁻¹ * z.1, z.2) := fun c m T z =>
    congrFun (congrFun (BorelSpace.formRep_one (translateCochain c m.1)) T) z
  have hfix : ∀ m : {m : invariantCochains (productPullback P) // ∀ c : borelSubgroup n,
      (descendedComplex π P).rep ((), fun _ => c, 1) m = m}, ∀ T z,
      m.1.1 T z = m.1.1 T ((1 : borelSubgroup n), z.2) := fun m T z => by
    have h := hrep z.1 m.1 T z
    rw [m.2, inv_mul_cancel] at h
    exact h
  have hres : ∀ m : invariantCochains (productPullback P),
      (fun T (y : S.Point) => m.1 T ((1 : borelSubgroup n), y)) ∈ S.cochains P.carrier := fun m T =>
    comp_mem_regularMaps (fun y : S.Point => ((1 : borelSubgroup n), y)) (fun _ =>
      comp_productRing_mem (f := fun y : S.Point => ((1 : borelSubgroup n), y))
        (fun i j => Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i j))
        (fun i => Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i i)⁻¹) fun _ h => h)
      (m.2.1 T)
  have hback : ∀ m : {m : invariantCochains (productPullback P) // ∀ c : borelSubgroup n,
      (descendedComplex π P).rep ((), fun _ => c, 1) m = m},
      (productSnd S).comap (fun T (y : S.Point) => m.1.1 T ((1 : borelSubgroup n), y)) = m.1.1 :=
    fun m => funext fun T => funext fun z => (comap_productSnd _ T z).trans (hfix m T z).symm
  have hinj : ∀ {g g' : Finset (Root n 1) → S.Point → P.carrier},
      (productSnd S).comap g = (productSnd S).comap g' → g = g' := fun {g g'} h =>
    funext fun T => funext fun y => (comap_productSnd g T ((1 : borelSubgroup n), y)).symm.trans
      ((congrFun (congrFun h T) _).trans (comap_productSnd g' T ((1 : borelSubgroup n), y)))
  let e : {m : invariantCochains (productPullback P) //
      ∀ c : borelSubgroup n, (descendedComplex π P).rep ((), fun _ => c, 1) m = m} ≃
        invariantCochains P :=
    { toFun := fun m => ⟨fun T y => m.1.1 T ((1 : borelSubgroup n), y), hres m.1, fun t =>
        hinj (((productSnd S).comap_formRep P.rep ((), t, 1) _).symm.trans ((congrArg
          ((productSpace S).formRep (productPullback P).rep ((), t, 1)) (hback m)).trans
            ((m.1.2.2 t).trans (hback m).symm)))⟩
      invFun := fun g => ⟨⟨(productSnd S).comap g.1, (productSnd S).comap_mem_cochains g.2.1,
        fun t => ((productSnd S).comap_formRep P.rep ((), t, 1) g.1).trans
          (congrArg (productSnd S).comap (g.2.2 t))⟩, fun c => Subtype.ext <| funext fun T =>
            funext fun z => (hrep c _ T z).trans
              ((comap_productSnd g.1 T _).trans (comap_productSnd g.1 T z).symm)⟩
      left_inv := fun m => Subtype.ext (Subtype.ext (hback m))
      right_inv := fun g => Subtype.ext <| funext fun T => funext fun z =>
        comap_productSnd g.1 T ((1 : borelSubgroup n), z) }
  refine ⟨e, fun _ _ _ => rfl, fun m m' h => hinj ((hback m').trans ?_)⟩
  rw [h]
  refine Eq.trans ?_ ((productSnd S).comap_totalOp P.rational P.sign P.diff (e m).2.1)
  exact congrArg (productPullback P).total (hback m).symm

/-- **The fixed part of the complex of a closure**: restricted to `b = 1`, the elements of
`invariantComplex P` that `B` fixes are the cochains of the unipotent radical with values in `P`
that the torus leaves invariant, with the total differential. -/
theorem exists_fixed_invariantComplex_equiv
    (P : MixedFactorization (restrictedSpace n) fun _ => 0) :
    ∃ e : {m : invariantSections P //
        ∀ c : borelSubgroup n, (invariantComplex P).rep ((), fun _ => c, 1) m = m} ≃
          invariantCochains P,
      (∀ m T z, (e m).1 T z = m.1.1 T ((1 : borelSubgroup n), z)) ∧
      ∀ m m', m'.1 = (invariantComplex P).differential m.1 → (e m').1 = P.total (e m).1 :=
  exists_fixed_descendedComplex_equiv (restrictedTripleMap n) P

end OblomkovRozansky
