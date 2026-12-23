import Canon.Lemmas.EtaleDuality.Affine.FiniteExt
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FiniteMembers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.ConstructibleExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.WeilExtensions

/-!
# Finite groups of maps between constructible Weil sheaves

Let `O` be the ring of integers of a finite extension of the field of `ℓ`-adic numbers. The
constructible sheaves of modules over `O / ℓ ^ m` on an algebraic quotient stack have only finitely
many extensions. So there are only finitely many maps between the shifts of constructible Weil
sheaves in the derived category.

## Main results

* `WebsterWilliamson.Adic.finite_ext_of_constructibleSheaf`
* `WebsterWilliamson.Adic.finite_hom_of_constructibleSheaf`
-/

open CategoryTheory AlgebraicGeometry DerivedCategory

noncomputable section

universe w

namespace WebsterWilliamson.Adic

open QuotientStack Supplements Supplements.WebsterWilliamson

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {m : ℕ}

instance : Finite (ReducedRing E m) := by
  let I := Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)}
  have : Finite (ℤ_[ℓ] ⧸ I.under ℤ_[ℓ]) :=
    .of_surjective (fun i : Fin (ℓ ^ m) ↦ Ideal.Quotient.mk _ (i : ℤ_[ℓ])) fun r ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      refine ⟨⟨r.appr m, r.appr_lt m⟩, (Ideal.Quotient.eq.2 ?_).symm⟩
      obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.1 (r.appr_spec m)
      refine Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 ⟨algebraMap _ _ x, ?_⟩)
      rw [hx, map_mul, map_pow, map_natCast, Nat.cast_pow]
  have : Module.Finite (ℤ_[ℓ] ⧸ I.under ℤ_[ℓ]) (ReducedRing E m) :=
    .of_restrictScalars_finite ℤ_[ℓ] _ _
  exact Module.finite_of_finite (ℤ_[ℓ] ⧸ I.under ℤ_[ℓ])

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] [NeZero (ℓ : k)]

/-- The constructible sheaves of modules over `O / ℓ ^ m` have only finitely many extensions. -/
theorem finite_ext_of_constructibleSheaf
    [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ReducedRing E m)))]
    {V W : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ReducedRing E m))}
    (hV : constructibleSheaf S F _ V) (hW : constructibleSheaf S F _ W) (n : ℕ) :
    Finite (Abelian.Ext V W n) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hℓ : (ℓ : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]
    exact (map_ne_zero _).2 (NeZero.ne _)
  have hm : (ℓ : ReducedRing E m) ^ m = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  refine finite_ext_of_noetherian (fun p A B _ _ n ↦ ?_) hV hW n
  let s : p.spectrum ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom p.structureMap.toRingHom)
  have : LocallyOfFiniteType s :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 p.finiteType
  exact EtaleDuality.finite_ext_of_pow_eq_zero hℓ s hm A B n

/-- There are only finitely many maps between the shifts of constructible Weil sheaves of modules
over `O / ℓ ^ m`. -/
theorem finite_hom_of_constructibleSheaf {V W : WeilModule S F (ReducedRing E m)}
    (hV : constructibleSheaf S F _ V.obj.a) (hW : constructibleSheaf S F _ W.obj.a) (i : ℤ) :
    Finite ((singleFunctor _ 0).obj V ⟶ ((singleFunctor _ 0).obj W)⟦i⟧) := by
  obtain hi | hi := lt_or_ge i 0
  · exact @Finite.of_subsingleton _ (subsingleton_of_forall_eq 0 fun f ↦
      TStructure.t.zero_of_isLE_of_isGE f 0 (-i) (by lia) inferInstance
        (TStructure.t.isGE_shift _ 0 _ _ (add_neg_cancel i)))
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have := hasExt_of_hasDerivedCategory (WeilModule S F (ReducedRing E m))
    have := HasExt.standard (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ReducedRing E m)))
    have := WeilModule.finite_ext (V := V) (W := W) (finite_ext_of_constructibleSheaf hV hW) n
    exact .of_equiv _ Abelian.Ext.homEquiv

end WebsterWilliamson.Adic
