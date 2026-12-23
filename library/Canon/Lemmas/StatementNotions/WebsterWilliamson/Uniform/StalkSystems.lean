import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointwiseWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StalkGerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Eigenvalues
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf

/-!
# The stalks of equivariant complexes

The stalks of the cohomology sheaves of an equivariant complex are nearly adic systems. So a map
from such a sheaf to a Weil sheaf with other weights is torsion on the stalks.

## Main results

* `WebsterWilliamson.isNearlyAdic_homology`: the stalks of the cohomology sheaves.
* `WebsterWilliamson.exists_smul_memberStalk_eq_zero`: maps to a Weil sheaf with other weights.
-/

open CategoryTheory Limits Opposite DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section

variable [Fintype k] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O]
  (P : (lisseEtaleTopology S F).Point)

/-- The projective systems of the stalks of Weil systems at a point. -/
def stalkSystem : WeilSystem S F O ⥤ ℕᵒᵖ ⥤ ModuleCat.{0} O :=
  forgetSystem S F O ⋙ (Functor.whiskeringRight _ _ _).obj P.sheafFiber

instance : PreservesFiniteLimits (stalkSystem (O := O) P) where
  preservesFiniteLimits J _ _ := preservesLimitsOfShape_of_evaluation _ _ fun m ↦
    inferInstanceAs (PreservesLimitsOfShape J (memberStalk P m))

instance : PreservesFiniteColimits (stalkSystem (O := O) P) where
  preservesFiniteColimits J _ _ := preservesColimitsOfShape_of_evaluation _ _ fun m ↦
    inferInstanceAs (PreservesColimitsOfShape J (memberStalk P m))

end

variable [IsAlgClosure k F]

open Weil

section

variable [Fintype k] {O : Type} [CommRing O] [IsNoetherianRing O] {a : O} {P : GeometricPoint S F}
  (U : OpenPart S) {K : Plus (WeilSystem S F O)} {j : ℤ}

/-- The extension by zero from an open substack preserves nearly adic stalks. -/
theorem isNearlyAdic_extension
    (h : IsNearlyAdic a ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj K))) :
    IsNearlyAdic a ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj
      (((restriction F U O).mapDerivedPlus ⋙ extension F O _ false).obj K))) := by
  by_cases hP : P.point ∈ U.1 F
  · obtain ⟨e⟩ := nonempty_systemStalk_extension_iso K j (n := 0) (.refl P.toPoint) hP
    exact ObjectProperty.prop_of_iso (IsNearlyAdic a)
      ((Endofunctor.Algebra.forget _).mapIso e).symm h
  · exact isNearlyAdic_of_isZero (Functor.isZero _ fun m ↦ isZero_memberStalk_extension (.inl hP))

/-- The restriction to a closed substack preserves nearly adic stalks. -/
theorem isNearlyAdic_closedPart
    (h : IsNearlyAdic a ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj K))) :
    IsNearlyAdic a ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj
      ((closedPart F O U false ⋙ (closedImage F O _).mapDerivedPlus).obj K))) := by
  by_cases hP : P.point ∈ U.1 F
  · exact isNearlyAdic_of_isZero (Functor.isZero _ fun m ↦ isZero_memberStalk_closedPart (.inl hP))
  · obtain ⟨e⟩ := nonempty_systemStalk_closedPart_iso K j (n := 0) (.refl P.toPoint) hP
    exact ObjectProperty.prop_of_iso (IsNearlyAdic a)
      ((Endofunctor.Algebra.forget _).mapIso e).symm h

/-- The restriction to a stratum preserves nearly adic stalks. -/
theorem isNearlyAdic_stratumPart {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {P : GeometricPoint (braidStack w k) F} {K : Plus (WeilSystem (braidStack w k) F O)}
    (J : Finset (Fin w.length))
    (h : IsNearlyAdic a ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj K))) :
    IsNearlyAdic a ((stalkSystem P.toPoint).obj
      ((Plus.homologyFunctor _ j).obj (stratumPart J false K))) := by
  unfold stratumPart
  generalize (List.finRange w.length).filter (· ∉ J) = l₁
  generalize (List.finRange w.length).filter (· ∈ J) = l₂
  induction l₁ with
  | cons _ _ h => exact isNearlyAdic_extension (braidStack.letter w k _).openPart h
  | nil =>
    induction l₂ with
    | cons _ _ h => exact isNearlyAdic_closedPart (braidStack.letter w k _).openPart h
    | nil => exact h

end

/-- The stalks of a constructible sheaf are finite. -/
theorem finite_sheafFiber_obj [Algebra.IsSeparable k F] {R : Type} [CommRing R] {ℓ : ℕ}
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hK : IsConstructible ℓ K)
    (P : GeometricPoint S F) (m : ℕ) :
    Finite (P.toPoint.sheafFiber.obj (K.obj (op m)) : ModuleCat R) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨U, hU, ⟨Q, hQ, hQU⟩, h⟩ := (hK m).1 P.scheme (closure {P.prime}) isClosed_closure
    isIrreducible_singleton.closure
  have hP : P.prime ∈ closure {P.prime} ∩ U :=
    ⟨subset_closure rfl, (specializes_iff_mem_closure.2 hQ).mem_open hU hQU⟩
  obtain ⟨q, f, hf, ⟨T, hT⟩, V, hV, h⟩ := h _ hP
  obtain ⟨P', a, b, e, -⟩ := P.exists_lift (𝟙 _) hf T hT.symm
  have e : b ≫ f = a.1 := e.symm.trans (Category.comp_id _)
  refine .of_surjective (fun v : V ↦ germ _ a ((K.obj (op m)).obj.map b.op v)) fun x ↦ ?_
  obtain ⟨Q, g, s, rfl⟩ := exists_germ_eq x
  obtain ⟨W, i, j, -⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk g) (Over.mk a)
  have hj : (j.left.1 ≫ b) ≫ f = W.hom.1 := by
    rw [Category.assoc, e]
    exact congrArg Subtype.val (Over.w j)
  obtain ⟨v, hv, -⟩ := h W.left.scheme (j.left.1 ≫ b) (.of_comp hf (hj ▸ W.hom.2.1))
    ((K.obj (op m)).obj.map i.left.1.op s) W.left.prime (by
      rw [hj, GeometricPoint.comap_prime W.hom]
      exact hP)
  refine ⟨v, ?_⟩
  have h₁ := (germ_eq_zero_iff _ W.hom _).2 hv
  rw [map_sub, sub_eq_zero] at h₁
  have hi : i.left ≫ g = W.hom := Over.w i
  have hj' : j.left ≫ a = W.hom := Over.w j
  have h₂ := germ_map (K.obj (op m)) i.left g s
  have h₃ := germ_map (K.obj (op m)) j.left a ((K.obj (op m)).obj.map b.op v)
  rw [hi] at h₂
  rw [hj'] at h₃
  exact h₃.symm.trans ((congrArg (germ _ W.hom)
    (congr($((K.obj (op m)).obj.map_comp b.op j.left.1.op) v))).symm.trans (h₁.symm.trans h₂))

/-- The stalks of a constructible `ℓ`-adic sheaf are nearly adic. -/
theorem isNearlyAdic_of_isConstructible [Algebra.IsSeparable k F] {O : Type} [CommRing O]
    [IsNoetherianRing O] {ℓ : ℕ} [IsAdicComplete (Ideal.span {(ℓ : O)}) O]
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} O)} (hK : IsConstructible ℓ K)
    (P : GeometricPoint S F) : IsNearlyAdic (ℓ : O) (K ⋙ P.toPoint.sheafFiber) := by
  let Φ : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} O) ⥤ _ := P.toPoint.sheafFiber
  have : Φ.Additive := Functor.additive_of_preserves_binary_products _
  have (m : ℕᵒᵖ) : Finite ((K ⋙ P.toPoint.sheafFiber).obj m) :=
    finite_sheafFiber_obj hK P m.unop
  have key (m : ℕ) : Function.Surjective (Φ.map (K.map (homOfLE m.le_succ).op)) ∧
      Function.Exact (Φ.map (ℓ ^ m • 𝟙 (K.obj (op (m + 1)))))
        (Φ.map (K.map (homOfLE m.le_succ).op)) := by
    obtain ⟨w, ⟨hw⟩⟩ := (hK m).2.2
    let T := ShortComplex.mk _ _ w
    have : Epi T.g := epi_of_isColimit_cofork hw
    exact ⟨(ModuleCat.epi_iff_surjective (Φ.map T.g)).1 inferInstance,
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
        ((ShortComplex.exact_of_g_is_cokernel T hw).map Φ)⟩
  refine isNearlyAdic_of_surjective (fun m ↦ (key m).1) fun m x ↦ ((key m).2 x).trans ?_
  have h (y : Φ.obj (K.obj (op (m + 1)))) :
      Φ.map (ℓ ^ m • 𝟙 (K.obj (op (m + 1)))) y = (ℓ : O) ^ m • y := by
    rw [Φ.map_nsmul, CategoryTheory.Functor.map_id, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rfl
  exact exists_congr fun y ↦ by rw [h]

variable [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The stalks of the cohomology sheaves of an equivariant complex are nearly adic. -/
theorem isNearlyAdic_homology [S.IsAlgebraic] {L : Plus (WeilSystem S F (IntegerRing E))}
    (hL : latticeComplex S F E L) (j : ℤ) (P : GeometricPoint S F) :
    IsNearlyAdic (ℓ : IntegerRing E)
      ((stalkSystem P.toPoint).obj ((Plus.homologyFunctor _ j).obj L)) := by
  have := isAdicComplete_integerRing E (IntegerRing E)
  let A : ObjectProperty (ℕᵒᵖ ⥤ ModuleCat (IntegerRing E)) := IsNearlyAdic (ℓ : IntegerRing E)
  exact prop_homologyFunctor_obj (P := A.inverseImage (stalkSystem P.toPoint))
    (fun V hV ↦ isNearlyAdic_of_isConstructible hV P) hL j

variable (E) in
/-- Every element of the ring of integers divides a power of `ℓ`. -/
theorem exists_dvd_pow {r : IntegerRing E} (hr : r ≠ 0) : ∃ n, r ∣ (ℓ : IntegerRing E) ^ n := by
  obtain ⟨s, hs, h⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) r).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hr)
  have hs' := congrArg (algebraMap ℤ_[ℓ] (IntegerRing E)) (PadicInt.unitCoeff_spec hs)
  rw [map_mul, map_pow, map_natCast] at hs'
  exact ⟨s.valuation, h.trans (hs'.dvd.trans
    (((PadicInt.unitCoeff hs).isUnit.map _).mul_left_dvd.2 dvd_rfl))⟩

/-- If two Weil sheaves have no common weights, then a map between them is torsion on the stalks at
every point where the first one is nearly adic. -/
theorem exists_smul_memberStalk_eq_zero {V W : WeilSystem S F (IntegerRing E)} (g : V ⟶ W)
    {U U' : Set ℤ} (hU : Disjoint U U') (hV : HasStalkWeights V U)
    (hW : HasStalkWeights W U') {P : GeometricPoint S F}
    (hP : IsNearlyAdic (ℓ : IntegerRing E) ((stalkSystem P.toPoint).obj V)) {n : ℕ} (hn : n ≠ 0)
    (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) :
    ∃ N : ℕ, ∀ m, ℓ ^ N • (memberStalk P.toPoint m).map g = 0 := by
  have : Module.Flat (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) :=
    .trans _ (FractionRing (IntegerRing E)) _
  obtain ⟨N, hN⟩ := IsNearlyAdic.exists_pow_smul_eq_zero_of_withEigenvalue
    (K := AlgebraicClosure (FractionRing (IntegerRing E))) (a := (ℓ : IntegerRing E))
    (fun _ ↦ exists_dvd_pow E) (A := (systemStalk f).obj V) hP ((systemStalk f).map g)
    fun α h h' ↦ by
      obtain ⟨u, hu, h⟩ := hV P n f hn α h
      obtain ⟨u', hu', h'⟩ := hW P n f hn α h'
      exact hU.ne_of_mem hu hu' (eq_of_isWeilNumber (one_lt_pow₀ Finite.one_lt_card hn) h h')
  refine ⟨N, fun m ↦ ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (IntegerRing E), Nat.cast_pow]
  exact congr(($hN).app m)

end WebsterWilliamson
