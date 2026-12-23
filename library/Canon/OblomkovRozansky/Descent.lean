import Canon.OblomkovRozansky.ClosureInvariants

/-!
# Descent to the free flag Hilbert scheme

A factorization of zero on the triples `(X, Y, v)` is equivariant for the Borel subgroup `B` up to
its corrections.  It descends to a complex on the quotient by `B`: the invariants of the torus in
the Chevalley–Eilenberg cochains of the unipotent radical.

## Main definitions

* `FurtherTheory.descent n`: the descent, a functor to the periodic complexes.

## Main results

* `FurtherTheory.map_descent_of_homotopic`: homotopic maps become equal in the derived category.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions)

namespace FurtherNotions.Descent

variable {n : ℕ} {S : BorelSpace Unit unitFunctions n 1}
  {P Q R : MixedFactorization S fun _ => 0}

/-! ### Operators on the cochains -/

section Operators

/-- A field of operators on `S` acts on the cochains on the points `(b, z)` by its values at `z`. -/
abbrev operatorAct (k : S.Field P.carrier Q.carrier)
    (m : Finset (Root n 1) → (productSpace S).Point → (productPullback P).carrier) :
    Finset (Root n 1) → (productSpace S).Point → (productPullback Q).carrier :=
  (productSpace S).act (productPullback P).sign (productPullback Q).sign ((productSnd S).comap k) m

variable (π : TripleMap S) {p : ℤ} {k : S.Field P.carrier Q.carrier}
  (hk : S.IsHomogeneous P.rep P.sign Q.rep Q.sign p k)

include hk in
theorem operatorAct_mem
    {m : Finset (Root n 1) → (productSpace S).Point → (productPullback P).carrier}
    (hm : m ∈ invariantCochains (productPullback P)) :
    operatorAct k m ∈ invariantCochains (productPullback Q) :=
  have hk' := (productSnd S).isHomogeneous_comap hk
  ⟨act_mem_cochains hk'.regular hm.1, fun t => (((congrArg (operatorAct k) (hm.2 t)).symm.trans
    (act_formRep ((), t, 1) (productPullback P).sign_sign hk' m)).trans
      ((congrArg (· • _) (one_zpow p)).trans (one_smul ℂ _))).symm⟩

/-- The action of a homogeneous field of operators on the values of the descent. -/
def operatorMap :
    (descendedComplex π P).carrier →ₗ[functions n] (descendedComplex π Q).carrier where
  toFun m := ⟨operatorAct k m.1, operatorAct_mem hk m.2⟩
  map_add' _ _ := Subtype.ext (act_add _ _ _)
  map_smul' f m := Subtype.ext (funext fun T => funext fun z => by
    show ∑ _ ∈ _, _ • _ = f.1 (movedTriple π z) • ∑ _ ∈ _, _ • _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun U _ => (congrArg _ (map_smul _ _ _)).trans (smul_comm _ _ _))

theorem operatorMap_rep (h : EquivGroup Unit n 1) (m : (descendedComplex π P).carrier) :
    operatorMap π hk ((descendedComplex π P).rep h m) =
      (h.2.2.2 : ℂ) ^ p • (descendedComplex π Q).rep h (operatorMap π hk m) :=
  Subtype.ext ((act_formRep (scalingStrong n h) (productPullback P).sign_sign
    ((productSnd S).isHomogeneous_comap hk) _).trans (congrArg (fun x => (h.2.2.2 : ℂ) ^ p •
      (productSpace S).formRep (productPullback Q).rep (scalingStrong n h) x)
        (act_translateCochain P.sign Q.sign k (h.2.1 0) m.1)))

theorem operatorMap_sign (m : (descendedComplex π P).carrier) :
    (descendedComplex π Q).sign (operatorMap π hk m) =
      (-1 : ℂ) ^ p • operatorMap π hk ((descendedComplex π P).sign m) :=
  Subtype.ext (totalSign_act (productPullback P).sign_sign
    ((productSnd S).isHomogeneous_comap hk).parity _)

end Operators

/-! ### The descent -/

section Maps

variable (π : TripleMap S)

/-- The map of complexes given by a map of factorizations. -/
def descendedMap (f : P ⟶ Q) : descendedComplex π P ⟶ descendedComplex π Q where
  linear := operatorMap π f.homogeneous
  map_rep h m := (operatorMap_rep π f.homogeneous h m).trans (by rw [zpow_zero, one_smul])
  map_sign m := ((operatorMap_sign π f.homogeneous m).trans (by rw [zpow_zero, one_smul])).symm
  map_differential m := Subtype.ext (((productSnd S).pullbackMap f).comm m.1 m.2.1)

theorem descendedMap_id : descendedMap π (𝟙 P) = 𝟙 (descendedComplex π P) :=
  PeriodicComplex.Hom.ext (LinearMap.ext fun m => Subtype.ext ((congrArg
    (fun f : productPullback P ⟶ productPullback P => (productSpace S).act (productPullback P).sign
      (productPullback P).sign f.field m.1) ((productSnd S).pullback.map_id P)).trans
        (act_idField (productPullback P).sign_sign m.1)))

theorem descendedMap_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    descendedMap π (f ≫ g) = descendedMap π f ≫ descendedMap π g :=
  PeriodicComplex.Hom.ext (LinearMap.ext fun m => Subtype.ext ((congrArg
    (fun f : productPullback P ⟶ productPullback R => (productSpace S).act (productPullback P).sign
      (productPullback R).sign f.field m.1) ((productSnd S).pullback.map_comp f g)).trans
        (act_compField (productPullback Q).sign_sign _ _ m.1)))

theorem map_descendedMap_of_homotopic {f g : P ⟶ Q}
    (hfg : EquivariantFactorization.homotopic f g) :
    (stableQuasiIsos n).Q.map (descendedMap π f) =
      (stableQuasiIsos n).Q.map (descendedMap π g) := by
  obtain ⟨k, hk, e⟩ := hfg
  refine PeriodicComplex.Q_map_eq_of_homotopy _ _ (operatorMap π hk) (fun h m => ?_) (fun m => ?_)
    fun m => Subtype.ext ((sub_act _ _ _).symm.trans ((productSnd S).act_sub_pullback hk e m.2.1))
  · rw [operatorMap_rep, zpow_neg_one]
    exact smul_inv_smul₀ h.2.2.2.ne_zero _
  · rw [operatorMap_sign, zpow_neg_one, inv_neg_one, neg_one_smul]

end Maps

end FurtherNotions.Descent

namespace FurtherTheory

open FurtherNotions.Descent

variable {n : ℕ}

/-- The descent of complexes, the factorizations of zero, to the quotient of the triples `(X, Y, v)`
by the Borel subgroup `B`: the part invariant under the torus of the Chevalley–Eilenberg complex of
the unipotent radical, its differential that of the factorization with its corrections plus `d_ce`.

See more: oblomkov-rozansky-knot-homology-sheaves p.21, the descent to the quotient by `B`
See more: oblomkov-rozansky-knot-homology-sheaves p.38, the Chevalley–Eilenberg complex
See more: oblomkov-rozansky-knot-homology-sheaves p.47, the derived quotient by one copy of `B`
Convention: a complex on the quotient is a `B`-equivariant complex on all triples `𝒵`; the stable locus is cut out in `DerivedCategory`. To get it, `𝒵` is `(B × 𝒵)/B` by `c (b, z) = (b c⁻¹, c z)`: cochains on `B × 𝒵` over functions of `b z`; `B` acts by left translation of `b` alone, so no corrections remain. -/
def descent (n : ℕ) : MixedFactorization (freeTripleSpace n) (fun _ => 0) ⥤
    PeriodicComplex n where
  obj P := descendedComplex (identityMap n) P
  map f := descendedMap (identityMap n) f
  map_id _ := descendedMap_id _
  map_comp f g := descendedMap_comp _ f g

/-- Homotopic maps are equal in the derived category. -/
theorem map_descent_of_homotopic {P Q : MixedFactorization (freeTripleSpace n) fun _ => 0}
    {f g : P ⟶ Q} (hfg : EquivariantFactorization.homotopic f g) :
    (stableQuasiIsos n).Q.map ((descent n).map f) = (stableQuasiIsos n).Q.map ((descent n).map g) :=
  map_descendedMap_of_homotopic _ hfg

end FurtherTheory
