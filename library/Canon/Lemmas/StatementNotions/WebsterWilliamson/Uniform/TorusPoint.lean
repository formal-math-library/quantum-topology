import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.StratumSheaf

/-!
# The constant sheaf at a point of a torus

The space of the closure of one strand without crossings is a torus of dimension one. It is one
stratum, so the constant sheaf at a point is not constructible along the strata.

## Main definitions and results

* `WebsterWilliamson.strand k`: the stack of the closure of one strand without crossings.
* `WebsterWilliamson.Weil.pointComplex k F E`: the constant sheaf at the point `1` of the torus.
* `WebsterWilliamson.Weil.not_isZero_pointComplex`: it is not zero.
-/

open CategoryTheory DerivedCategory Limits

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack braidStack StatementNotions.WebsterWilliamson

/-- The stack of the closure of one strand without crossings. -/
abbrev strand (k : Type) [Field k] : QuotientStack k :=
  braidStack ([] : List (Fin (1 - 1) × Bool)) k

/-- The function `t - 1` on the torus. -/
def strand.function (k : Type) [Field k] : SemiInvariant (strand k) :=
  ⟨fun A _ _ x ↦ ((x : LevelMatrices [] A) 0).1.1 0 0 - 1,
    fun A B _ _ _ _ f x ↦ (map_sub f _ _).trans (by rw [map_one]; rfl),
    fun A _ _ g x ↦ .of_eq (congrArg (· - 1) ((blockSubgroup.diagonal_mul_mul_apply _ _ _
      ((x : LevelMatrices [] A) 0) 0 0).trans (by
        rw [Subsingleton.elim (0 + 1 : Fin 1) 0, mul_right_comm, Units.mul_inv, one_mul])))⟩

/-- The torus has other points than `1`. -/
theorem strand.exists_mem {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F] :
    ∃ x, x ∈ (function k).openPart.1 F := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  refine ⟨(fun _ ↦ blockSubgroup.diagonal _ fun _ ↦ .mk0 t ht.1 : LevelMatrices [] F), ?_⟩
  exact (sub_ne_zero.2 ht.2).isUnit

variable (k : Type) [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

namespace Weil

/-- The constant sheaf at the point `1` of the torus: the restriction of the constant sheaf to the
zeros of the function `t - 1`. -/
def pointComplex : Plus (WeilSystem (strand k) F (IntegerRing E)) :=
  (closedPart F _ (strand.function k).openPart false ⋙ (closedImage F _ _).mapDerivedPlus).obj
    ((Plus.singleFunctor _ 0).obj
      (constantSystem (strand k) F (Iso.refl (adicQuotients ℓ (IntegerRing E)))))

/-- The sheaf of the locally constant functions on the zeros of the function `t - 1`. -/
abbrev skyscraper : WeilSystem (strand k) F (IntegerRing E) :=
  (toSystem _ F _).obj (locallyConstantSheaf F (adicQuotients ℓ _) (Iso.refl _) {strand.function k})

variable {k F E}

theorem nonempty_pointComplex_iso :
    Nonempty (pointComplex k F E ≅ (Plus.singleFunctor _ 0).obj (skyscraper k F E)) := by
  let T := toSystem (strand k) F (IntegerRing E)
  let c := strand.function k
  let M := adicQuotients ℓ (IntegerRing E)
  obtain ⟨e⟩ := QuotientStack.nonempty_closedPart_iso (F := F) M (Iso.refl _) ∅ c
  obtain ⟨e'⟩ := nonempty_closedPart_toSystem_iso F (IntegerRing E) c.openPart false
  rw [insert_empty_eq] at e
  exact ⟨(closedPart F _ c.openPart false ⋙ (closedImage F _ _).mapDerivedPlus).mapIso
      ((singlePlusIso T).app (locallyConstantSheaf F M (Iso.refl _) ∅) ≪≫
        (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso (Iso.refl M))).symm ≪≫
    (e'.app _).symm ≪≫ T.mapDerivedPlus.mapIso e ≪≫ (singlePlusIso T).app _⟩

theorem isZero_restriction_pointComplex : IsZero
    ((restriction F (strand.function k).openPart _).mapDerivedPlus.obj (pointComplex k F E)) := by
  let T := restriction F (strand.function k).openPart (IntegerRing E)
  obtain ⟨i⟩ := nonempty_pointComplex_iso (k := k) (F := F) (E := E)
  have h : IsZero (T.obj (skyscraper k F E)) :=
    (Functor.map_isZero (openSheaves F _ _ ⋙ toSystem _ F _)
      (QuotientStack.isZero_restriction _ _ _ (Set.mem_singleton _))).of_iso
        ((restrictionIso F _ (strand.function k).openPart).symm.app _)
  exact ((Plus.singleFunctor _ 0).map_isZero h).of_iso
    (T.mapDerivedPlus.mapIso i ≪≫ (singlePlusIso T).app _)

variable [FiniteDimensional ℚ_[ℓ] E]

theorem latticeComplex_pointComplex :
    latticeComplex (strand k) F E (pointComplex k F E) := by
  have : (latticeComplex (strand k) F E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.triangEnvelope _).IsClosedUnderIsomorphisms
  obtain ⟨e⟩ := nonempty_pointComplex_iso (k := k) (F := F) (E := E)
  exact ObjectProperty.prop_of_iso _ (((singlePlusIso (toSystem _ F _)).app _).trans e.symm)
    ((inverseImage_latticeComplex _ F E).ge _
      (isConstructible_quotients ℓ _ _).constructibleComplex)

/-- No power of `ℓ` kills the constant sheaf at a point of the torus. -/
theorem pow_smul_id_skyscraper_ne_zero (N : ℕ) : ℓ ^ N • 𝟙 (skyscraper k F E) ≠ 0 := fun h ↦ by
  obtain ⟨e, he, -⟩ := existsUnique_mapPoint (w := ([] : List (Fin (1 - 1) × Bool))) (k := k)
    (fun _ ↦ 1 : LevelMatrices ([] : List (Fin (1 - 1) × Bool)) F)
  let P := atlasPoint F (isAtlas_universalPoint ([] : List (Fin (1 - 1) × Bool)) k).1 e
  have hP : P.semiValue (strand.function k) = 0 := by
    refine (semiValue_atlasPoint F _ e _).trans ?_
    rw [SemiInvariant.map_value, he]
    exact sub_self 1
  let O := IntegerRing E
  let s : LocallyConstant ((P.scheme.toChart (N + 1)).locus {strand.function k})
      ((adicQuotients ℓ O).obj (.op (N + 1))) :=
    .const _ (Submodule.Quotient.mk 1 : O ⧸ Ideal.span {(ℓ : O)} ^ (N + 1))
  have h₁ : ℓ ^ N • s = 0 := congr((($h).hom.f.app (.op (N + 1))).hom.app (.op P.scheme) s)
  have h₂ : (Submodule.Quotient.mk (ℓ ^ N • 1) : O ⧸ Ideal.span {(ℓ : O)} ^ (N + 1)) = 0 :=
    LocallyConstant.congr_fun h₁ ⟨P.prime, fun c hc ↦ Set.mem_singleton_iff.1 hc ▸ hP⟩
  rw [Submodule.Quotient.mk_eq_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    nsmul_one, Nat.cast_pow, pow_dvd_pow_iff (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
      (not_isUnit_natCast ℓ O)] at h₂
  exact Nat.not_succ_le_self N h₂

theorem not_isZero_pointComplex : ¬ IsZero (pointComplex k F E) := fun h ↦ by
  obtain ⟨i⟩ := nonempty_pointComplex_iso (k := k) (F := F) (E := E)
  have h₀ := (((Plus.homologyFunctor _ 0).map_isZero h).of_iso
    ((Plus.homologyFunctor _ 0).mapIso i ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app _).symm)
  exact pow_smul_id_skyscraper_ne_zero 0 (h₀.eq_of_src _ _)

end Weil

end WebsterWilliamson
