import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.FiltrationUnique

/-!
# The graded pieces of the sheaf of a crossing

The sheaf of a closed braid with one crossing has two graded pieces for the weight filtration. They
are the constant sheaf and the constant sheaf on the closed stratum.

## Main results

* `WebsterWilliamson.Weil.isZero_graded_of_forall_ne`,
  `WebsterWilliamson.Weil.nonempty_graded_iso_of_unique`: the graded pieces that come from no vertex
  and from one vertex of the cube of a braid word.
* `WebsterWilliamson.Weil.nonempty_graded_one_crossing_iso`: the graded pieces for one crossing.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson Edge

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section General

variable {C D : Type*} [Category* C] [HasShift C ℤ] [Category* D] [HasShift D ℤ]

theorem nonempty_iso_of_shift_zero {X Y : C} (e : Nonempty (X ≅ Y⟦(0 : ℤ)⟧)) : Nonempty (X ≅ Y) :=
  ⟨e.some ≪≫ (shiftFunctorZero _ ℤ).app _⟩

theorem nonempty_iso_shift_of_obj (G : C ⥤ D) [G.CommShift ℤ] {X : D} {Y Z : C} {Z' : D} {m : ℤ}
    (e₁ : Nonempty (X ≅ G.obj Y)) (e₂ : Nonempty (Y ≅ Z⟦m⟧)) (e₃ : Nonempty (G.obj Z ≅ Z')) :
    Nonempty (X ≅ Z'⟦m⟧) :=
  ⟨e₁.some ≪≫ G.mapIso e₂.some ≪≫ (G.commShiftIso m).app Z ≪≫ (shiftFunctor _ _).mapIso e₃.some⟩

/-- The graded pieces of the image of a filtration under a triangulated functor. -/
theorem SpectralObject.nonempty_graded_iso_obj [HasZeroObject C] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroObject D] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {G : C ⥤ D} [G.CommShift ℤ]
    [G.IsTriangulated] {W : Triangulated.SpectralObject D EInt}
    {W₀ : Triangulated.SpectralObject C EInt} (e : Nonempty (W ≅ W₀.mapTriangulatedFunctor G))
    {j : ℤ} {X : C} (e' : Nonempty (W₀.graded j ≅ X)) : Nonempty (W.graded j ≅ G.obj X) :=
  (nonempty_graded_iso e.some j).map (· ≪≫ G.mapIso e'.some)

end General

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] {ℓ : ℕ} [Fact ℓ.Prime]

theorem nonempty_unique_layer [Algebra.IsAlgebraic k F] {i : Fin (n - 1)} {s : Bool} {c : ℤ}
    (hc : c = 0 ∨ c = 1) :
    Nonempty (Unique (Layer (wordEdges (k := k) [(i, s)] F ℓ).length c)) := by
  have h : (wordEdges (k := k) [(i, s)] F ℓ).length = 1 := by
    cases s <;> rfl
  rw [h]
  obtain rfl | rfl := hc
  · exact ⟨⟨⟨⟨∅, rfl⟩⟩, fun T ↦ Subtype.ext (Finset.card_eq_zero.1 (Int.ofNat_inj.1 T.2))⟩⟩
  · exact ⟨⟨⟨⟨Finset.univ, rfl⟩⟩, fun T ↦ Subtype.ext
      ((Finset.card_eq_iff_eq_univ _).1 (Int.ofNat_inj.1 T.2))⟩⟩

variable [NeZero (ℓ : k)]

/-- A term of the complex of graded pieces that comes from one vertex of the cube. -/
theorem nonempty_wordComplex_iso_of_unique [Algebra.IsAlgebraic k F] (hp : HasPurity w k F ℓ)
    {p : ℤ} (hT : Nonempty (Unique (Layer (wordEdges (k := k) w F ℓ).length (p + w.countP (·.2)))))
    {S : Finset (Fin w.length)} (hS : ∀ S' : Finset (Fin w.length),
      (S'.card : ℤ) = 2 * (S'.filter fun a ↦ (w.get a).2).card + p → S' = S) :
    Nonempty ((((wordComplex w F ℓ (k := k)).X p)⟦(w.length : ℤ)⟧)⟦-p⟧ ≅
      constantOn F ℓ S (S.filter fun a ↦ (w.get a).2).card) := by
  obtain ⟨e⟩ := nonempty_iteratedCone_iso (wordEdges w F ℓ (k := k))
  rw [length_add_sum_shift] at e
  obtain ⟨_⟩ := hT
  let G := (vertex (wordEdges w F ℓ)).flip.obj (constantComplex w F ℓ (k := k))
  let T : Layer (wordEdges (k := k) w F ℓ).length (p + w.countP (·.2)) := default
  let e' : (wordComplex w F ℓ).X p ≅ G.obj T.1 := (HomologicalComplex.eval _ _ p).mapIso
    (e.app (constantComplex w F ℓ)) ≪≫ biproductUniqueIso _
  obtain ⟨S', h, ⟨u⟩⟩ := exists_vertex_iso_constantComplexOn hp T.1
  have h' : (S'.card : ℤ) = 2 * (S'.filter fun a ↦ (w.get a).2).card + p := by
    linear_combination h + T.2
  obtain rfl := hS S' h'
  exact ⟨(shiftFunctor _ (-p)).mapIso ((shiftFunctor _ (w.length : ℤ)).mapIso (e' ≪≫ u)) ≪≫
    (shiftFunctorAdd' _ (w.length : ℤ) (-p) (w.length - p) rfl).symm.app _ ≪≫
    (shiftFunctorAdd' _ (-2 * _) (w.length - p) (w.length - S'.card) (by rw [h']; ring)).symm.app _⟩

variable [IsAlgClosure k F] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

section Pieces

variable (r : SquareRoot E k)

/-- A term of the complex of graded pieces with half twists that comes from one vertex of the
cube. -/
theorem nonempty_weightPieces_iso_of_unique {p j : ℤ} (hj : -p = j)
    (hT : Nonempty (Unique (Layer (wordEdges (k := k) w F ℓ).length (p + w.countP (·.2)))))
    {S : Finset (Fin w.length)} (hS : ∀ S' : Finset (Fin w.length),
      (S'.card : ℤ) = 2 * (S'.filter fun a ↦ (w.get a).2).card + p → S' = S) :
    Nonempty (((weightPieces w F r).X p)⟦j⟧ ≅
      (stratumSheaf k F S (r.1 ^ (2 * (S.filter fun a ↦ (w.get a).2).card - w.length : ℤ)))⟦
        (w.length - S.card : ℤ)⟧) := by
  subst hj
  have := IsAlgClosure.isAlgClosed k (K := F)
  let T := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus
  let X := ((wordComplex w F ℓ (k := k)).X p)⟦(w.length : ℤ)⟧
  let A := constructibleComplex (braidStack w k) F (IntegerRing E) ℓ
  let c : ℤ := (S.filter fun a ↦ (w.get a).2).card
  obtain ⟨e⟩ := nonempty_wordComplex_iso_of_unique (hasPurity w k F ℓ) hT hS
  obtain ⟨u, hu, ⟨e₂⟩⟩ := exists_twistedExtension_iso (S := fun _ : Fin 1 ↦ S) (b := fun _ ↦ c)
    ⟨e ≪≫ (biproductUniqueIso fun _ : Fin 1 ↦ constantOn F ℓ S c).symm⟩ r.2 (-w.length)
  have hu : u 0 = r.1 ^ (2 * c - w.length) := hu 0
  have h : A (T.obj X) := constructibleComplex_integralPieces w F r p
  let e₁ := (T.commShiftIso (-p)).app X
  have h' : A (T.obj (X⟦-p⟧)) := A.prop_of_iso e₁.symm (A.le_shift (-p) _ h)
  let e₃ : (ofLattice _ F E).obj ⟨_, h'⟩ ≅ ((ofLattice _ F E).obj ⟨_, h⟩)⟦-p⟧ :=
    ofLatticeShiftIso e₁
  rw [← hu]
  exact ⟨e₃.symm ≪≫ ofLatticeShiftIso (e₂ ≪≫ biproductUniqueIso _)⟩

theorem isZero_weightPieces {p : ℤ} (hS : ∀ S : Finset (Fin w.length),
    (S.card : ℤ) ≠ 2 * (S.filter fun a ↦ (w.get a).2).card + p) :
    IsZero ((weightPieces w F r).X p) := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  let T := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus
  let X := ((wordComplex w F ℓ (k := k)).X p)⟦(w.length : ℤ)⟧
  obtain ⟨m, S, h, ⟨e⟩⟩ := exists_wordComplex_iso (hasPurity w k F ℓ) p
  have : IsEmpty (Fin m) := ⟨fun i ↦ hS _ (h i)⟩
  have h₁ : IsZero (X⟦-p⟧) :=
    ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ isEmptyElim i)).of_iso e
  have h₂ : IsZero X := ((shiftFunctor _ p).map_isZero h₁).of_iso
    ((shiftFunctorCompIsoId _ (-p) p (by ring)).symm.app X)
  exact (ofLattice _ F E).map_isZero ((IsZero.iff_id_eq_zero
    ⟨T.obj X, constructibleComplex_integralPieces w F r p⟩).2
      (ObjectProperty.hom_ext _ ((T.map_isZero h₂).eq_of_src _ _)))

variable {r}

/-- The graded pieces of the weight filtration of the sheaf of a closed braid. -/
theorem nonempty_graded_iso_weightPieces
    {Ψ : RationalComplex (braidStack w k) F E ⥤ Weil.RationalComplex (braidStack w k) F E}
    [Ψ.CommShift ℤ] [Ψ.IsTriangulated] [Ψ.IsEquivalence]
    (i : Nonempty (ofLattice _ F E ⋙ Ψ ≅ toSystemComplex _ F E ⋙ Weil.ofLattice _ F E))
    {W : Triangulated.SpectralObject (Weil.RationalComplex (braidStack w k) F E) EInt}
    (hW : SpectralObject.IsFiltration Weil.IsPerverse Weil.IsPure (Weil.braidSheaf w F r) W)
    (j : ℤ) : Nonempty (W.graded j ≅ Ψ.obj (((weightPieces w F r).X (-j))⟦j⟧)) := by
  obtain ⟨W₀, e, hW₀, hg, -⟩ := exists_spectralObject_weightPieces w F r
  have h := isPerverse_isConstantPure_graded hg (isPerverse_isPure_weightPieces w F r)
  have h₀ : SpectralObject.IsFiltration IsPerverse IsConstantPure (braidSheaf w F r) W₀ :=
    ⟨e, hW₀, ⟨_, isPerverse_braidSheaf w F r, h.1⟩, h.2⟩
  exact SpectralObject.nonempty_graded_iso_obj (Weil.nonempty_iso_of_isFiltration hW
    (h₀.map Ψ (fun X ↦ (isPerverse_obj_iff i X).2)
      (fun v X hX ↦ (isPure_obj_iff i v X).2 hX.isDualPure)
        (nonempty_braidSheaf_iso w F r i.some).some)) (hg j)

end Pieces

namespace Weil

section General

variable {r : SquareRoot E k}
  {W : Triangulated.SpectralObject (RationalComplex (braidStack w k) F E) EInt}
  (hW : SpectralObject.IsFiltration IsPerverse IsPure (braidSheaf w F r) W)

include hW

/-- A graded piece of the weight filtration that comes from one vertex of the cube. -/
theorem nonempty_graded_iso_of_unique {j a m : ℤ}
    (hT : Nonempty (Unique (Layer (wordEdges (k := k) w F ℓ).length (-j + w.countP (·.2)))))
    {S : Finset (Fin w.length)} (hS : ∀ S' : Finset (Fin w.length),
      (S'.card : ℤ) = 2 * (S'.filter fun a ↦ (w.get a).2).card + -j → S' = S)
    (ha : 2 * (S.filter fun a ↦ (w.get a).2).card - w.length = a) (hm : w.length - S.card = m) :
    Nonempty (W.graded j ≅ (stratumSheaf k F S (r.1 ^ a))⟦m⟧) := by
  subst ha hm
  obtain ⟨Ψ, _, _, _, -, i⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  exact nonempty_iso_shift_of_obj Ψ (nonempty_graded_iso_weightPieces i hW j)
    (nonempty_weightPieces_iso_of_unique r (neg_neg j) hT hS) (nonempty_stratumSheaf_iso i.some)

/-- A graded piece of the weight filtration that comes from no vertex of the cube. -/
theorem isZero_graded_of_forall_ne {j : ℤ} (hS : ∀ S : Finset (Fin w.length),
    (S.card : ℤ) ≠ 2 * (S.filter fun a ↦ (w.get a).2).card + -j) : IsZero (W.graded j) := by
  obtain ⟨Ψ, _, _, _, -, i⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  exact (Ψ.map_isZero ((shiftFunctor _ j).map_isZero (isZero_weightPieces r hS))).of_iso
    (nonempty_graded_iso_weightPieces i hW j).some

end General

/-- The graded pieces of the sheaf of a closed braid with one crossing. -/
theorem nonempty_graded_one_crossing_iso {i : Fin (n - 1)} {s : Bool} {r : SquareRoot E k}
    {W : Triangulated.SpectralObject (RationalComplex (braidStack [(i, s)] k) F E) EInt}
    (hW : SpectralObject.IsFiltration IsPerverse IsPure (braidSheaf [(i, s)] F r) W) {v : ℤ}
    (hv : v = if s then 1 else -1) :
    Nonempty (W.graded 0 ≅ (stratumSheaf k F ∅ (r.1 ^ (-1 : ℤ)))⟦(1 : ℤ)⟧) ∧
      Nonempty (W.graded v ≅ stratumSheaf k F Finset.univ (r.1 ^ v)) ∧
        ∀ j, j ≠ 0 → j ≠ v → IsZero (W.graded j) := by
  have h₁ : ([(i, s)].countP (·.2) : ℤ) = if s then 1 else 0 := by
    cases s <;> rfl
  have h₂ : ((Finset.univ.filter fun a : Fin [(i, s)].length ↦ ([(i, s)].get a).2).card : ℤ) =
      if s then 1 else 0 := by
    cases s <;> rfl
  have h₃ : ∀ S : Finset (Fin [(i, s)].length), S = ∅ ∨ S = Finset.univ :=
    (by decide : ∀ S : Finset (Fin 1), S = ∅ ∨ S = Finset.univ)
  have h₄ (S : Finset (Fin [(i, s)].length)) {j : ℤ}
      (h : (S.card : ℤ) = 2 * (S.filter fun a ↦ ([(i, s)].get a).2).card + -j) :
      S = ∅ ∧ j = 0 ∨ S = Finset.univ ∧ j = v := by
    obtain rfl | rfl := h₃ S
    · exact .inl ⟨rfl, by simpa using h⟩
    · rw [h₂] at h
      refine .inr ⟨rfl, ?_⟩
      simp at h
      grind
  have hv' : v ≠ 0 := by grind
  refine ⟨?_, ?_, fun j hj hj' ↦ isZero_graded_of_forall_ne hW fun S h ↦
    (h₄ S h).elim (fun h ↦ hj h.2) fun h ↦ hj' h.2⟩
  · refine nonempty_graded_iso_of_unique hW (nonempty_unique_layer ?_)
      (fun S h ↦ (h₄ S h).elim And.left fun h' ↦ absurd h'.2.symm hv') (by simp) (by simp)
    rw [h₁]
    grind
  · refine nonempty_iso_of_shift_zero (nonempty_graded_iso_of_unique hW (nonempty_unique_layer ?_)
      (fun S h ↦ (h₄ S h).elim (fun h' ↦ absurd h'.2 hv') And.left) ?_ (by simp))
    · rw [h₁]
      grind
    · rw [h₂]
      simp
      grind

end Weil

end WebsterWilliamson
