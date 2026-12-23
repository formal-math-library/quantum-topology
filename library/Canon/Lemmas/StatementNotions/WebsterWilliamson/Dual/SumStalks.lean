import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# Frobenius on the stalks of the dual of a sum of constant sheaves on the strata

The dual of a constant sheaf of rank one on the closure of a stratum is, up to torsion, a part of a
constant sheaf on this closure, in the degree given by the codimension. So the stalks of the dual of
a sum of shifts of such sheaves are killed by a polynomial in Frobenius. It has roots only in the
degrees that belong to the closures through the point.

## Main results

* `WebsterWilliamson.isKilledBy_dualStalk_sum`
* `WebsterWilliamson.isKilledBy_dualHomology_sum`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson Polynomial

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section

variable {K : Type} [Field K] {A : Set K} {X : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)}

/-- A representation that is killed by a polynomial without roots is zero. -/
theorem IsKilledBy.isZero [IsAlgClosed K] (h : IsKilledBy ∅ X) : IsZero X := by
  obtain ⟨p, hp, hp', h⟩ := h
  have hd : p.degree = 0 := by
    by_contra hd
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p hd
    exact hp' α hα
  obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_degree_eq_zero hd⟩
  rw [IsZero.iff_id_eq_zero]
  ext v
  have h := congr($h v)
  rw [aeval_C] at h
  exact (smul_eq_zero.1 h).resolve_left (C_ne_zero.1 hp)

/-- The eigenvalues on a direct sum, in terms of the maps to and from the summands. -/
theorem IsKilledBy.of_total {ι : Type} [Fintype ι]
    {Y : ι → Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} (p : ∀ i, X ⟶ Y i) (q : ∀ i, Y i ⟶ X)
    (h : ∑ i, p i ≫ q i = 𝟙 X) (hY : ∀ i, IsKilledBy A (Y i)) : IsKilledBy A X := by
  choose P hP hP' h' using hY
  refine ⟨∏ i, P i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hP i, fun α hα ↦ ?_,
    LinearMap.ext fun v ↦ ?_⟩
  · obtain ⟨i, -, hi⟩ := (isRoot_prod _ _ _).1 hα
    exact hP' i α hi
  · have hv : ∑ i, (q i).hom ((p i).hom v) = v := by
      have h := congr(Rep.Hom.hom $h v)
      rwa [Rep.sum_hom, Representation.IntertwiningMap.sum_apply] at h
    rw [← hv, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem P (Finset.mem_univ i)
    refine (congr($(comp_aeval_eq ((q i).hom.isIntertwining' (.ofAdd 1, 1)) _) _)).symm.trans ?_
    rw [hQ, map_mul, h', zero_mul]
    exact map_zero (q i).hom

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {V W : WeilSystem S F (IntegerRing E)} {P : (lisseEtaleTopology S F).Point} {r : ℕ}
  (φ : frobeniusPoint^[r] P ≅ P) {A : Set (AlgebraicClosure ℚ_[ℓ])}

/-- The eigenvalues on the stalks of the source of a map whose kernel is torsion. -/
theorem IsKilledBy.of_embedsUpTo {c : ℕ} (hc : c ≠ 0) (hV : EmbedsUpTo (c : IntegerRing E) V W)
    (h : IsKilledBy A (((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).obj W)) :
    IsKilledBy A (((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).obj V) := by
  obtain ⟨f, hf⟩ := hV
  have := flat_algebraicClosure (E := E)
  let T : ShortComplex (WeilSystem S F (IntegerRing E)) := .mk _ _ (kernel.condition f)
  let G : WeilSystem S F (IntegerRing E) ⥤ _ :=
    (systemStalk φ ⋙ productRep _) ⋙ extendRep _ (AlgebraicClosure ℚ_[ℓ]) _
  have hT := exact_map_extendRep (R := IntegerRing E) (K := AlgebraicClosure ℚ_[ℓ]) _
    (exact_map_productRep φ T (ShortComplex.exact_kernel f))
  have h₀ : (c : IntegerRing E) • 𝟙 (kernel f) = 0 := (cancel_mono (kernel.ι f)).1 (by
    rw [Limits.zero_comp, Linear.smul_comp, Category.id_comp, hf _ (kernel.condition f)])
  have h₁ : IsZero (G.obj (kernel f)) := by
    have h₂ := extendRep_map_smul (K := AlgebraicClosure ℚ_[ℓ]) (systemStalk φ ⋙ productRep _)
      (c : IntegerRing E) (𝟙 (kernel f))
    rw [h₀, Functor.map_zero, map_natCast, CategoryTheory.Functor.map_id] at h₂
    exact (IsZero.iff_id_eq_zero _).2 ((smul_eq_zero.1 h₂.symm).resolve_left (by exact_mod_cast hc))
  have h₂ := IsKilledBy.of_exact hT (.of_isZero h₁) h
  exact h₂

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {P : GeometricPoint (braidStack w k) F} {r : ℕ} (φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint)

section

omit [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] in
/-- A constant sheaf on the closure of a stratum has stalks in one degree, at the points of the
closure. -/
theorem eq_neg_of_withEigenvalue_constant {S : Finset (Fin w.length)} {u : (IntegerRing E)ˣ}
    {d j : ℤ} {α : AlgebraicClosure ℚ_[ℓ]} (hα : withEigenvalue α ((frobeniusStalk φ).obj
      ((Plus.homologyFunctor _ j).obj ((toSystem _ F _).mapDerivedPlus.obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
          (scalarAut _ u) (braidStack.letter w k '' S)))⟦d⟧))))) :
    j = -d ∧ ∀ a ∈ S, P.point ∉ (braidStack.openCell w k a).1 F := by
  let T := toSystem (braidStack w k) F (IntegerRing E)
  refine ⟨by_contra fun hj ↦ ?_, fun a ha hP ↦ ?_⟩
  · have e := (T.mapDerivedPlus.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso
      ((singlePlusIso T).app (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ u) (braidStack.letter w k '' S)))
    exact not_withEigenvalue_frobeniusStalk φ (fun m ↦ (memberStalk P.toPoint m).map_isZero
      (isZero_homology ⟨e⟩ hj)) hα
  · obtain ⟨e⟩ := nonempty_closedPart_false_iso (F := F) (adicQuotients ℓ (IntegerRing E))
      (scalarAut _ u) (braidStack.letter w k '' S) (braidStack.letter w k a) d
    obtain ⟨e'⟩ := nonempty_closedPart_toSystem_iso F (IntegerRing E)
      (braidStack.letter w k a).openPart false
    rw [Set.insert_eq_of_mem (Set.mem_image_of_mem _ ha)] at e
    exact not_withEigenvalue_frobeniusStalk φ (fun m ↦
      (isZero_memberStalk_closedPart (.inl hP)).of_iso ((memberStalk P.toPoint m).mapIso
        ((Plus.homologyFunctor _ j).mapIso (T.mapDerivedPlus.mapIso e.symm ≪≫ e'.app _)))) hα

/-- Frobenius on the stalks of the dual of a constant sheaf on the closure of a stratum. -/
theorem isKilledBy_dualStalk_constant (S : Finset (Fin w.length)) {u : (IntegerRing E)ˣ} {v : ℤ}
    (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (j : ℤ) :
    IsKilledBy {α | (r ≠ 0 → IsWeilNumber (Nat.card k ^ r) (j - v) α) ∧ j = 2 * S.card ∧
      ∀ a ∈ S, P.point ∉ (braidStack.openCell w k a).1 F} ((dualStalk φ j).obj
        (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
            (braidStack.letter w k '' S)))))) := by
  have hq : (Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit :
    IntegerRing E) = Nat.card k := by simp
  have h := hasStalkWeights_constant (F := F) (S.finite_toSet.image (braidStack.letter w k))
    (isWeilNumber_inv_mul_pow Nat.card_pos hq hu S.card) (j - 2 * S.card) 0
  refine IsKilledBy.of_embedsUpTo φ (NeZero.ne ℓ) (embedsUpTo_dualHomology_constant F hq S u j)
    (isKilledBy_productRep (a := (ℓ : IntegerRing E)) ?_ (isNearlyAdic_homology
      (latticeComplex_toSystem _ F E ⟨_, ?_⟩) 0 P) fun α hα ↦ ?_)
  · rw [map_natCast]
    exact Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  · exact ObjectProperty.le_shift _ _ _ (isConstructible_quotients ℓ _ _).constructibleComplex
  · obtain ⟨h₁, h₂⟩ := eq_neg_of_withEigenvalue_constant φ hα
    refine ⟨fun hr ↦ ?_, by lia, h₂⟩
    obtain ⟨_, rfl, h₃⟩ := h.exists_isWeilNumber φ hr hα
    convert h₃ using 1
    ring

end

variable {m : ℕ} {S : Fin m → Finset (Fin w.length)} {u : Fin m → (IntegerRing E)ˣ} {d : Fin m → ℤ}
  {v : ℤ} {K : Plus (WeilSheaf (braidStack w k) F (IntegerRing E))}
  (hu : ∀ i, IsWeilNumber (Nat.card k) (v - d i)
    (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i)))
  (e : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
    (adicQuotients ℓ _) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦d i⟧)) (j : ℤ)

include hu e

/-- Frobenius on the stalks of the dual of a sum of shifts of constant sheaves on the closures of
strata, and the degrees where it has eigenvalues. -/
theorem isKilledBy_dualStalk_sum :
    IsKilledBy {α | (r ≠ 0 → IsWeilNumber (Nat.card k ^ r) (-v + j) α) ∧
      ∃ i, j = d i + 2 * (S i).card ∧ ∀ a ∈ S i, P.point ∉ (braidStack.openCell w k a).1 F}
        ((dualStalk φ j).obj (op ((toSystem _ F _).mapDerivedPlus.obj K))) := by
  obtain ⟨e⟩ := e
  let X (i : Fin m) := ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ (IntegerRing E)) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦d i⟧
  let G := (toSystem (braidStack w k) F (IntegerRing E)).mapDerivedPlus.op ⋙ dualStalk φ j
  refine IsKilledBy.of_total (fun i ↦ G.map (biproduct.ι X i ≫ e.inv).op)
    (fun i ↦ G.map (e.hom ≫ biproduct.π X i).op) (sum_map_op_comp_map_op G e) fun i ↦ ?_
  obtain ⟨t⟩ := Weil.nonempty_shift_dualHomology_iso (S := braidStack w k) (F := F)
    (R := IntegerRing E) (ℓ := ℓ) (sub_add_cancel j (d i))
  let t' : G.obj (op (X i)) ≅ (dualStalk φ (j - d i)).obj
      (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ (u i))
          (braidStack.letter w k '' S i))))) :=
    ((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).mapIso
      ((Weil.dualHomology (braidStack w k) F (IntegerRing E) ℓ j).mapIso
        (((toSystem _ F _).mapDerivedPlus.commShiftIso (d i)).symm.app _).op ≪≫ t.app _)
  obtain ⟨p, hp, h₁, h₂⟩ := (IsKilledBy _).prop_of_iso t'.symm
    (isKilledBy_dualStalk_constant φ (S i) (hu i) (j - d i))
  refine ⟨p, hp, fun α hα ↦ ?_, h₂⟩
  obtain ⟨h₃, h₄, h₅⟩ := h₁ α hα
  refine ⟨fun hr ↦ ?_, i, by lia, h₅⟩
  convert h₃ hr using 1
  ring

/-- The weights of the stalks of the dual of a sum that is pure of weight `v`. -/
theorem isKilledBy_dualHomology_sum (hr : r ≠ 0) :
    IsKilledBy {α | IsWeilNumber (Nat.card k ^ r) (-v + j) α}
      ((dualStalk φ j).obj (op ((toSystem _ F _).mapDerivedPlus.obj K))) := by
  obtain ⟨p, hp, h, h'⟩ := isKilledBy_dualStalk_sum φ hu e j
  exact ⟨p, hp, fun α hα ↦ (h α hα).1 hr, h'⟩

end WebsterWilliamson
