import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.VertexFamily
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PureSum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidFiltration
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci

/-!
# The graded pieces of the Weil complex of a braid word are pure

## Main definitions and results

* `WebsterWilliamson.restrictionConstantIso`: the restriction of a constant sheaf to a divisor.
* `WebsterWilliamson.exists_wordComplex_iso`: the terms of the complex of graded pieces are finite
  sums of constant sheaves on the closed strata, with the twists by the numbers of generators.
* `WebsterWilliamson.isPureSum_wordComplex`: the terms are pure.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack StatementNotions.WebsterWilliamson.Edge

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The restriction of a constant sheaf to the zeros of a semi-invariant function. -/
def restrictionConstantIso (Z : Set (SemiInvariant S)) (c : SemiInvariant S) (b : ℤ) :
    (cokernel (extensionByZeroAdjunction F ℤ_[ℓ] c.openPart).counit).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z b)) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ (insert c Z) b) :=
  have h := exact_cokernel_counit (extensionByZeroAdjunction F ℤ_[ℓ] c.openPart)
    (restrictionAdjunction F ℤ_[ℓ] c.openPart)
  have := h.1
  have := h.2
  have h₁ := isIso_cokernel_map (F := F) _ _ Z c
  have h₂ := isIso_cokernel_π_app (F := F) _ _ c (Set.mem_insert c Z)
  (rightDerivedSingleIso _).app _ ≪≫ (DerivedCategory.Plus.singleFunctor _ 0).mapIso
    (@asIso _ _ _ _ _ h₁ ≪≫ (@asIso _ _ _ _ _ h₂).symm)

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

variable (w) in
theorem nodup_letterOrder : (letterOrder w).Nodup :=
  List.nodup_reverse.2 (((List.nodup_finRange _).filter _).append ((List.nodup_finRange _).filter _)
    fun a h h' ↦ by simp_all)

variable (w k F ℓ) in
/-- The constant sheaf on the closed substack where the matrices of the letters in `S` are upper
triangular, twisted by `-b`. -/
abbrev constantComplexOn (S : Finset (Fin w.length)) (b : ℤ) : WeilComplex (braidStack w k) F ℓ :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj (constantSheaf F ℓ (braidStack.letter w k '' S) (-b))

variable (hp : HasPurity w k F ℓ)

include hp

/-- The vertices of the cube of a braid word on the constant sheaf. -/
theorem exists_vertex_iso_constantComplexOn (T : Finset (Fin (wordEdges (k := k) w F ℓ).length)) :
    ∃ S, (S.card : ℤ) - 2 * (S.filter fun a ↦ (w.get a).2).card + w.countP (·.2) = T.card ∧
      Nonempty (((vertex (wordEdges w F ℓ)).obj T).obj (constantComplex w F ℓ) ≅
        (constantComplexOn w k F ℓ S (S.filter fun a ↦ (w.get a).2).card)⟦
          -2 * ((S.filter fun a ↦ (w.get a).2).card : ℤ)⟧) := by
  let _ (G : Sheaf (etaleTopology (braidStack w k) F) (ModuleCat.{0} ℤ_[ℓ]) ⥤
    Sheaf (etaleTopology (braidStack w k) F) (ModuleCat.{0} ℤ_[ℓ])) [G.Additive] :=
      G.rightDerivedPlusCommShift
  let l (a : Fin w.length) : Letter (WeilComplex (braidStack w k) F ℓ) :=
    extensionLetter F ℤ_[ℓ] (braidStack.letter w k a) (w.get a).2
  have hl : wordEdges w F ℓ = (letterOrder w).map l := by
    rw [wordEdges, wordLetters, List.map_map]
    rfl
  have h₀ (a) : 1 + (l a).shift = if (w.get a).2 then 1 else 0 := by
    unfold l
    cases (w.get a).2 <;> rfl
  have h₁ (a S) (ha : a ∉ S) (b : ℤ) : Nonempty ((bif (w.get a).2 then (l a).source
      else (l a).target).obj ((constantComplexOn w k F ℓ S b)⟦-2 * b⟧) ≅
        (constantComplexOn w k F ℓ (insert a S) (b + if (w.get a).2 then 1 else 0))⟦
          -2 * (b + if (w.get a).2 then 1 else 0)⟧) := by
    obtain ⟨e⟩ := hp a S (-b) ha
    rw [← neg_add'] at e
    unfold l
    cases (w.get a).2 with
    | false =>
      simp only [Bool.false_eq_true, if_false, add_zero]
      let U := cokernel (extensionByZeroAdjunction F ℤ_[ℓ]
        (braidStack.letter w k a).openPart).counit
      exact ⟨(U.rightDerivedFunctorPlus.commShiftIso (-2 * b)).app _ ≪≫
        (shiftFunctor _ (-2 * b)).mapIso (restrictionConstantIso _ _ _ ≪≫
          eqToIso (by simp [constantComplexOn, Set.image_insert_eq]))⟩
    | true =>
      simp only [if_true]
      let U := kernel (restrictionAdjunction F ℤ_[ℓ] (braidStack.letter w k a).openPart).unit
      exact ⟨(U.rightDerivedFunctorPlus.commShiftIso (-2 * b)).app _ ≪≫
        (shiftFunctor _ (-2 * b)).mapIso e ≪≫
          (shiftFunctorAdd' _ (-2) (-2 * b) (-2 * (b + 1)) (by ring)).symm.app _⟩
  have h₂ (a S) (_ : a ∉ S) (b : ℤ) : Nonempty ((bif (w.get a).2 then (l a).target
      else (l a).source).obj ((constantComplexOn w k F ℓ S b)⟦-2 * b⟧) ≅
        (constantComplexOn w k F ℓ S b)⟦-2 * b⟧) := by
    unfold l
    cases (w.get a).2 <;> exact ⟨Iso.refl _⟩
  have h₃ (a) (S : Finset (Fin w.length)) (ha : a ∉ S) :
      (((insert a S).filter fun a ↦ (w.get a).2).card : ℤ) =
        (S.filter fun a ↦ (w.get a).2).card + if (w.get a).2 then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs <;> simp [ha]
  rw [← length_add_sum_shift w F ℓ (k := k)]
  revert T
  rw [hl]
  intro T
  obtain ⟨S, h, ⟨e⟩⟩ := exists_vertex_obj_iso (E := fun S ↦ (constantComplexOn w k F ℓ S
    (S.filter fun a ↦ (w.get a).2).card)⟦-2 * ((S.filter fun a ↦ (w.get a).2).card : ℤ)⟧) h₀
    (fun a S ha ↦ h₃ a S ha ▸ h₁ a S ha _) (fun a S ha ↦ h₂ a S ha _) (letterOrder w)
    (nodup_letterOrder w) ∅ (by simp) T
  refine ⟨S, by simpa using h, ⟨((vertex _).obj T).mapIso (eqToIso ?_ ≪≫
    (shiftFunctorZero' _ _ (by simp)).symm.app _) ≪≫ e⟩⟩
  simp [constantComplexOn, constantComplex]

/-- The terms of the complex of graded pieces: the sheaf on the closed stratum of `S` has the twist
of the number of the generators in `S`. -/
theorem exists_wordComplex_iso (p : ℤ) : ∃ (r : ℕ) (S : Fin r → Finset (Fin w.length)),
    (∀ i, ((S i).card : ℤ) = 2 * ((S i).filter fun a ↦ (w.get a).2).card + p) ∧
      Nonempty ((((wordComplex w F ℓ (k := k)).X p)⟦(w.length : ℤ)⟧)⟦-p⟧ ≅
        ⨁ fun i ↦ constantOn F ℓ (S i) ((S i).filter fun a ↦ (w.get a).2).card) := by
  obtain ⟨e⟩ := nonempty_iteratedCone_iso (wordEdges w F ℓ (k := k))
  rw [length_add_sum_shift] at e
  let G := (vertex (wordEdges w F ℓ)).flip.obj (constantComplex w F ℓ (k := k))
  let e' : (wordComplex w F ℓ).X p ≅ ⨁ fun T : Layer _ (p + w.countP (·.2)) ↦ G.obj T.1 :=
    (HomologicalComplex.eval _ _ p).mapIso (e.app (constantComplex w F ℓ))
  let U := shiftFunctor (WeilComplex (braidStack w k) F ℓ) (w.length : ℤ) ⋙ shiftFunctor _ (-p)
  choose S h u using exists_vertex_iso_constantComplexOn hp
  have hS (T : Layer _ (p + w.countP (·.2))) : ((S T.1).card : ℤ) =
      2 * ((S T.1).filter fun a ↦ (w.get a).2).card + p := by
    linear_combination h T.1 + T.2
  have v (T : Layer _ (p + w.countP (·.2))) : U.obj (G.obj T.1) ≅
      constantOn F ℓ (S T.1) ((S T.1).filter fun a ↦ (w.get a).2).card :=
    U.mapIso (u T.1).some ≪≫
      (shiftFunctorAdd' _ (w.length : ℤ) (-p) (w.length - p) rfl).symm.app _ ≪≫
      (shiftFunctorAdd' _ (-2 * _) (w.length - p) (w.length - (S T.1).card)
        (by rw [hS]; ring)).symm.app _
  let t := Fintype.equivFin (Layer (wordEdges (k := k) w F ℓ).length (p + w.countP (·.2)))
  exact ⟨_, fun i ↦ S (t.symm i).1, fun i ↦ hS _, ⟨U.mapIso e' ≪≫ U.mapBiproduct _ ≪≫
    biproduct.whiskerEquiv t fun T ↦ eqToIso (by simp) ≪≫ (v T).symm⟩⟩

/-- The terms of the complex of graded pieces are pure. -/
theorem isPureSum_wordComplex (p : ℤ) :
    IsPureSum (-p) ((((wordComplex w F ℓ (k := k)).X p)⟦(w.length : ℤ)⟧)⟦-p⟧) := by
  obtain ⟨r, S, h, e⟩ := exists_wordComplex_iso hp p
  exact ⟨r, S, _, fun i ↦ by rw [h]; ring, e⟩

end WebsterWilliamson
