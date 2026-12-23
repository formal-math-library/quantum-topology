import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.CrossingOrder
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedMember
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenStratum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PureSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PureSum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.PurePieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumParts

/-!
# The sheaf of a closed braid is perverse

On a stratum, the pieces of the weight filtration of the sheaf of a closed braid live in different
degrees, or the sheaf vanishes there. So the cohomology sheaves of its restrictions to the strata
are those of the pieces.

## Main results

* `WebsterWilliamson.isPerverse_braidSheaf`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson Pretriangulated

noncomputable section

namespace WebsterWilliamson

open Charts

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {c : SemiInvariant S} {b : Bool}

/-- If the restriction of a complex to the zeros of a function vanishes, then so does that of its
restriction to the zeros of another function. -/
theorem isZero_closedPart_closedPart (c' : SemiInvariant S) {X : Plus (WeilSheaf S F R)}
    (h : IsZero ((closedPart F R c.openPart b).obj X)) :
    IsZero ((closedPart F R c.openPart b).obj ((closedPart F R c'.openPart b).obj X)) := by
  let adj (a : SemiInvariant S) := extensionByZeroAdjunction F R a.openPart
  let adj' (a : SemiInvariant S) := restrictionAdjunction F R a.openPart
  cases b
  · obtain ⟨_, _⟩ := exact_cokernel_counit (adj c) (adj' c)
    exact (isZero_rightDerived_iff _ _).2 fun n ↦ isZero_homology_closed (adj c') (adj' c')
      ((isZero_rightDerived_iff _ _).1 h n)
  · obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (adj c) (adj' c)).1 X
    obtain ⟨δ', hδ'⟩ := (isLocalisation_directImage (adj c') (adj' c')).1 X
    obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R c.openPart true
    obtain ⟨e⟩ := nonempty_extension_true_comm_iso F R c' c
    have := (Triangle.isZero₁_iff_isIso₂ _ hδ).1 h
    exact Triangle.isZero₁_of_isZero₂₃ _
      ((closedPart F R c.openPart true).map_distinguished _ hδ') h
      ((isZero_closedPart_extension c.openPart true _).of_iso
        ((closedPart F R c.openPart true).mapIso
        ((extension F R c'.openPart true).mapIso (@asIso _ _ _ _ _ this) ≪≫ e.app X)))

end QuotientStack

open QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] {O : Type} [CommRing O] {J : Finset (Fin w.length)} {b : Bool}

/-- A complex whose restriction to the zeros of a letter vanishes has no restriction to the strata
in them. -/
theorem isZero_stratumPart_of_mem [Algebra.IsAlgebraic k F] {a : Fin w.length} (ha : a ∈ J)
    {K : Plus (WeilSheaf (braidStack w k) F O)}
    (h : IsZero ((closedPart F O (braidStack.letter w k a).openPart b).obj K)) :
    IsZero (stratumPart J b K) := by
  have h₁ (l : List (Fin w.length)) :
    IsZero ((closedPart F O (braidStack.letter w k a).openPart b).obj
      (l.foldr (fun a ↦ (closedPart F O (braidStack.letter w k a).openPart b).obj) K)) := by
    induction l with
    | nil => exact h
    | cons a' l ih => exact isZero_closedPart_closedPart _ ih
  have h₂ (l : List (Fin w.length)) (ha : a ∈ l) :
      IsZero (l.foldr (fun a ↦ (closedPart F O (braidStack.letter w k a).openPart b).obj) K) := by
    induction l with
    | nil => exact absurd ha List.not_mem_nil
    | cons a' l ih =>
      obtain rfl | ha := List.mem_cons.1 ha
      · exact h₁ l
      · exact (closedPart F O _ b).map_isZero (ih ha)
  unfold stratumPart
  induction (List.finRange w.length).filter (· ∉ J) with
  | nil => exact h₂ _ (List.mem_filter.2 ⟨List.mem_finRange a, by simpa using ha⟩)
  | cons a' l ih => exact (extension F O _ false).map_isZero ih

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] [IsAlgClosed F] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- The sheaf of a closed braid has no inverse image on the zeros of an inverse generator, and no
sections with support in those of a generator. -/
theorem isZero_closedPart_integralBraidSheaf [Algebra.IsAlgebraic k F] (u : Oˣ)
    (a : Fin w.length) : IsZero ((closedPart F O (braidStack.letter w k a).openPart (w.get a).2).obj
      ((twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus.obj (integralBraidSheaf w F ℓ))) := by
  have h := List.filter_append_perm (fun a ↦ (w.get a).2) (List.finRange w.length)
  obtain ⟨e⟩ := nonempty_foldr_extension_iso_of_perm (k := k) (F := F) (ℓ := ℓ) u
    (h.trans (List.perm_cons_erase (List.mem_finRange a))) (h.nodup_iff.2 (List.nodup_finRange _))
  obtain ⟨_, _⟩ :=
    exists_isTriangulated_closedPart F O (braidStack.letter w k a).openPart (w.get a).2
  exact ((shiftFunctor _ _).map_isZero (isZero_closedPart_extension _ _ _)).of_iso
    ((closedPart F O _ _).mapIso
      (((twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus.commShiftIso (w.length : ℤ)).app _ ≪≫
        (shiftFunctor _ _).mapIso e) ≪≫ ((closedPart F O _ _).commShiftIso _).app _)

/-- The sheaf of a closed braid has no inverse image on the strata in the zeros of an inverse
generator, and no sections with support on those in the zeros of a generator. -/
theorem isZero_stratumPart_integralBraidSheaf [Algebra.IsAlgebraic k F] (u : Oˣ) {a : Fin w.length}
    (ha : a ∈ J) : IsZero (stratumPart J (w.get a).2
      ((twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus.obj (integralBraidSheaf (k := k) w F ℓ))) :=
  isZero_stratumPart_of_mem ha (isZero_closedPart_integralBraidSheaf u a)

/-- The extension of scalars of the sheaf of a closed braid lies in the triangulated category that
the constant sheaves on closed strata generate. -/
theorem prop_extension_integralBraidSheaf [Algebra.IsAlgebraic k F] (u : Oˣ)
    {P : ObjectProperty (Plus (WeilSheaf (braidStack w k) F O))} [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (hP : ∀ θ (S : Finset (Fin w.length)), P ((Plus.singleFunctor _
      0).obj (locallyConstantSheaf F (adicQuotients ℓ O) θ (braidStack.letter w k '' S)))) :
    P ((twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus.obj (integralBraidSheaf w F ℓ)) := by
  obtain ⟨K, hK, h⟩ := exists_isGradedComplex_wordComplex w F ℓ (k := k)
  have h := h.shift w.length
  rw [← hK] at h
  let Q := P.inverseImage (twistedExtension _ F ℤ_[ℓ] u).mapDerivedPlus
  exact h.prop (P := Q) fun p ↦ Q.le_shift (-p) _ (prop_extension_wordComplex u hP p)

theorem card_filter_eq (hJ : ∀ a ∈ J, (w.get a).2 ≠ b) {S : Finset (Fin w.length)} (h : S ⊆ J) :
    (S.filter fun a ↦ (w.get a).2).card = if b then 0 else S.card := by
  cases b
  · exact congrArg _ (Finset.filter_true_of_mem fun a ha ↦ by simpa using hJ a (h ha))
  · exact Finset.card_eq_zero.2 (Finset.filter_false_of_mem fun a ha ↦ hJ a (h ha))

/-- On a stratum whose letters have the other sign, the pieces of the weight filtration live in one
degree each. -/
theorem isLE_isGE_stratumPart [Algebra.IsAlgebraic k F] {m : ℕ} {S : Fin m → Finset (Fin w.length)}
    {p : ℤ} (hS : ∀ i, ((S i).card : ℤ) = 2 * ((S i).filter fun a ↦ (w.get a).2).card + p)
    {u : Fin m → Oˣ} (hJ : ∀ a ∈ J, (w.get a).2 ≠ b) {K : Plus (WeilSheaf (braidStack w k) F O)}
    (e : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ O) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦(w.length -
        (S i).card : ℤ)⟧)) :
    (stratumPart J b K).IsLE ((if b then 2 * J.card else 0 : ℤ) - w.length - p) ∧
      (stratumPart J b K).IsGE ((if b then 2 * J.card else 0 : ℤ) - w.length - p) := by
  have hq : ((Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit : Oˣ) : O) =
    Nat.card k := by simp
  have key i : ∃ (v : Oˣ) (d : ℤ),
      (S i ⊆ J → (if b then 2 * J.card else 0 : ℤ) - w.length - p = -d) ∧
      Nonempty (stratumPart J b (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ O) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦(w.length -
          (S i).card : ℤ)⟧) ≅ ((Plus.singleFunctor _ 0).obj (openCells J
            (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v)
              (braidStack.letter w k '' (S i ∪ J : Finset _)))))⟦d⟧) := by
    cases b
    · refine ⟨_, _, fun h ↦ ?_, nonempty_stratumPart_false_iso J _ _ _ _⟩
      have := hS i
      rw [card_filter_eq hJ h, if_neg Bool.false_ne_true] at this
      rw [if_neg Bool.false_ne_true]
      lia
    · refine ⟨_, _, fun h ↦ ?_, nonempty_stratumPart_true_iso J _ _ _ hq⟩
      have h₁ := hS i
      have := Finset.card_sdiff_add_card_eq_card h
      rw [card_filter_eq hJ h, if_pos rfl] at h₁
      rw [if_pos rfl]
      lia
  constructor
  · refine isLE_stratumPart_of_biproduct e fun i ↦ ?_
    obtain ⟨v, d, h, e'⟩ := key i
    exact isLE_stratumPart_of_iso (fun hi ↦ (h hi).ge) e'
  · refine isGE_stratumPart_of_biproduct e fun i ↦ ?_
    obtain ⟨v, d, h, e'⟩ := key i
    exact isGE_stratumPart_of_iso (fun hi ↦ (h hi).le) e'

/-- The cohomology sheaves of the restrictions of the sheaf of a closed braid to the strata vanish
or are those of the pieces of the weight filtration. -/
theorem exists_homology_stratumPart_iso [Algebra.IsAlgebraic k F] {r : Oˣ}
    (hr : (r ^ 2 : O) = Nat.card k) (J : Finset (Fin w.length)) (b : Bool) (j : ℤ) :
    let H (K : WeilComplex (braidStack w k) F ℓ) := (Plus.homologyFunctor _ j).obj (stratumPart J b
      ((twistedExtension _ F ℤ_[ℓ] (r ^ (-w.length : ℤ))).mapDerivedPlus.obj K))
    IsZero (H (integralBraidSheaf w F ℓ)) ∨ ∃ p : ℤ, Nonempty (H (integralBraidSheaf w F ℓ) ≅
      H ((((wordComplex w F ℓ).X p)⟦(w.length : ℤ)⟧)⟦-p⟧)) := by
  let T := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r ^ (-w.length : ℤ))).mapDerivedPlus
  obtain ⟨G, _, _, hG⟩ := exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) J b
  by_cases hJ : ∃ a ∈ J, (w.get a).2 = b
  · obtain ⟨a, ha, rfl⟩ := hJ
    exact .inl ((Plus.homologyFunctor _ j).map_isZero (isZero_stratumPart_integralBraidSheaf _ ha))
  · push Not at hJ
    obtain ⟨E, hE, h⟩ := exists_isGradedComplex_wordComplex w F ℓ (k := k)
    let H := T ⋙ G ⋙ Plus.homologyFunctor _ 0
    let c : ℤ := (if b then 2 * J.card else 0 : ℤ) - w.length
    have h₀ (p i : ℤ) (hi : i ≠ c - p) : IsZero ((H.shift i).obj
        (((((shiftFunctor _ (w.length : ℤ)).mapHomologicalComplex _).obj
          (wordComplex w F ℓ)).X p)⟦-p⟧)) := by
      obtain ⟨m, S, hS, e⟩ := exists_wordComplex_iso (hasPurity w k F ℓ) p
      obtain ⟨u, -, e'⟩ := exists_twistedExtension_iso e hr (-w.length)
      obtain ⟨h₁, h₂⟩ := isLE_isGE_stratumPart hS hJ e'
      change IsZero ((Plus.homologyFunctor _ i).obj (G.obj _))
      rw [hG]
      obtain hi | hi := hi.lt_or_gt
      · exact @Plus.isZero_homology_of_isGE _ _ _ _ _ _ h₂ i hi
      · exact @Plus.isZero_homology_of_isLE _ _ _ _ _ _ h₁ i hi
    obtain ⟨e'⟩ := (h.shift w.length).nonempty_shift_iso H h₀ (j := j) (p := c - j) (by ring)
    rw [← hE] at e'
    simp_rw [← hG]
    exact .inr ⟨c - j, ⟨e'⟩⟩

/-- The sheaf of a closed braid is shifted perverse. -/
theorem isPerverse_braidSheaf {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k]
    [Fintype k] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
    [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    [FiniteDimensional ℚ_[ℓ] E] (r : SquareRoot E k) :
    IsPerverse ((braidSheaf w F r)⟦(w.length * (n + 1) + n : ℤ)⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨h, ⟨e⟩⟩ := exists_braidSheaf_iso (F := F) (w := w) r
  have key (J : Finset (Fin w.length)) (b : Bool) (j : ℤ) :=
    exists_homology_stratumPart_iso (F := F) (ℓ := ℓ) r.2 J b j
  have (m : ℕᵒᵖ) : Finite ((adicQuotients ℓ (IntegerRing E)).obj m) :=
    finite_quotient_span_pow ℓ (IntegerRing E) m.unop
  have h₀ : strataComplex w k F (IntegerRing E) _ := prop_extension_integralBraidSheaf (ℓ := ℓ)
    (r.1 ^ (-w.length : ℤ)) fun _ _ ↦ strataComplex_constant _ _
  refine IsPerverse.prop_of_iso ((shiftFunctor _ _).mapIso e.symm) (isPerverse_shift_of_strata h h₀
    fun J ↦ ⟨(Plus.isLE_ι_obj_iff _ _).1 ((isLE_iff _ _).2 fun j hj ↦ ?_),
      (Plus.isGE_ι_obj_iff _ _).1 ((isGE_iff _ _).2 fun j hj ↦ ?_)⟩)
  · refine (key J false j).elim id fun ⟨p, ⟨e⟩⟩ ↦ ?_
    obtain ⟨m, S, u, -, e'⟩ := (isPureSum_wordComplex (hasPurity w k F ℓ) p).exists_iso r.2
    have := isLE_stratumPart_of_sum J e'
    exact (Plus.isZero_homology_of_isLE _ _ j hj).of_iso e
  · refine (key J true j).elim id fun ⟨p, ⟨e⟩⟩ ↦ ?_
    obtain ⟨m, S, u, -, e'⟩ := (isPureSum_wordComplex (hasPurity w k F ℓ) p).exists_iso r.2
    have := isGE_stratumPart_of_sum J e'
    exact (Plus.isZero_homology_of_isGE _ _ j hj).of_iso e

end WebsterWilliamson
