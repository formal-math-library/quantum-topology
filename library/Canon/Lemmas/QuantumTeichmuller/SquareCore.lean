/-
The triangulations of the square and representations of their Chekhov–Fock algebras.
-/
import Canon.QuantumTeichmuller.ClusterSeed
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.FlipUnique
import Canon.Lemmas.QuantumTeichmuller.SquareHalfTurn
import Canon.Lemmas.QuantumTeichmuller.InnerEdges
import Canon.Lemmas.QuantumTeichmuller.FlipEquiv
import Canon.Lemmas.QuantumTeichmuller.ClusterSeed
import Canon.Lemmas.QuantumTeichmuller.InnerCoordinateChange
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict
import Canon.Lemmas.Skein.QuantumTorus

/-!
# The coordinate changes of the square

A triangulation of the square has one inner edge, a diagonal.  The coordinate change between two
triangulations carries the generator to the generator when the diagonals agree and to its inverse
when they differ, so that every invertible element of an algebra gives a compatible family of
representations of the Chekhov–Fock algebras of all triangulations of the square.

## Main definitions and results

* `FareySet.Polygon.SquareTriangulation`: the triangulations of the square with five indices.
* `FareySet.Polygon.coordinateChange_square_apply`: the coordinate change.
* `FareySet.Polygon.squareHom`: the family given by an invertible element.
* `FareySet.Polygon.squareHom_compatible`: its compatibility.
-/

namespace FareySet.Polygon

open IdealTriangulation Skein Skein.QuantumTorus

attribute [local instance] btwDecidable sbtwDecidable

/-- The ideal triangulations of the square with edges indexed by five indices. -/
abbrev SquareTriangulation : Type _ :=
  ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)

variable {T T' : SquareTriangulation}

/-- One of the diagonals is an edge. -/
theorem isEdge_diagonal (T : SquareTriangulation) : T.IsEdge s(0, 2) ∨ T.IsEdge s(1, 3) := by
  have := T.isFareyAction
  by_contra h
  rw [not_or] at h
  obtain ⟨u, v, huv, h1, h2⟩ := T.exists_isEdge_crosses (x := 0) (y := 2) (by decide) h.1
  rw [Fin.sbtw_iff] at h1 h2
  have hu : u = 1 :=
    (by decide : ∀ u : Fin 4, 0 < u ∧ u < 2 ∨ u < 2 ∧ 2 < 0 ∨ 2 < 0 ∧ 0 < u → u = 1) u h1
  have hv : v = 3 :=
    (by decide : ∀ v : Fin 4, 2 < v ∧ v < 0 ∨ v < 0 ∧ 0 < 2 ∨ 0 < 2 ∧ 2 < v → v = 3) v h2
  subst hu hv
  exact h.2 huv

/-- The two diagonals are not both edges. -/
theorem isEdge_diagonal_iff (T : SquareTriangulation) : T.IsEdge s(1, 3) ↔ ¬ T.IsEdge s(0, 2) := by
  refine ⟨fun h h' => T.not_crosses _ _ h' h ?_, fun h => (isEdge_diagonal T).resolve_left h⟩
  rw [crosses_iff]
  simp [Fin.sbtw_iff]

/-- A pair of vertices is a pair of equal vertices, a side, or a diagonal. -/
theorem pair_cases (a b : Fin 4) :
    a = b ∨ (∃ k, s(a, b) = s(k, k + 1)) ∨ s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 3) := by
  revert a b
  decide

/-- Triangulations with the same diagonal have the same edges. -/
theorem isEdge_iff_of_diagonal (h : T.IsEdge s(0, 2) ↔ T'.IsEdge s(0, 2)) (s : Sym2 (Fin 4)) :
    T.IsEdge s ↔ T'.IsEdge s := by
  induction s using Sym2.ind with
  | _ a b =>
    rcases pair_cases a b with rfl | ⟨k, hk⟩ | h' | h'
    · exact ⟨fun e => (IsEdge.ne e rfl).elim, fun e => (IsEdge.ne e rfl).elim⟩
    · rw [hk]
      exact ⟨fun _ => isEdge_side T' k, fun _ => isEdge_side T k⟩
    · rw [h']
      exact h
    · rw [h', isEdge_diagonal_iff, isEdge_diagonal_iff, h]

/-- Two lifts of one edge are the same pair. -/
theorem eq_of_label_eq {s t : Sym2 (Fin 4)} {i : Fin 5} (hs : T.label s = some i)
    (ht : T.label t = some i) : s = t := by
  obtain ⟨g, hg⟩ := T.exists_smul_eq s t i hs ht
  rw [Subsingleton.elim g 1] at hg
  induction s using Sym2.ind with
  | _ a b => simpa using hg

/-- The inner edge is the diagonal. -/
theorem isInnerEdge_iff (T : SquareTriangulation) (i : Fin 5) :
    T.IsInnerEdge i ↔ T.label s(0, 2) = some i ∨ T.label s(1, 3) = some i := by
  constructor
  · intro hi
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b =>
      rcases pair_cases a b with rfl | ⟨k, hk⟩ | h' | h'
      · exact (IsEdge.ne (T.isEdge_of_label_eq_some hs) rfl).elim
      · rw [hk] at hs
        obtain ⟨c, hc⟩ := hi k (k + 1) hs
        exact absurd hc ((by decide : ∀ k c : Fin 4, ¬ sbtw k c (k + 1)) k c)
      · exact Or.inl (h' ▸ hs)
      · exact Or.inr (h' ▸ hs)
  · intro h a b hab
    rcases h with h | h
    · exact (by decide : ∀ a b : Fin 4, s(a, b) = s(0, 2) → ∃ c, sbtw a c b) a b
        (eq_of_label_eq hab h)
    · exact (by decide : ∀ a b : Fin 4, s(a, b) = s(1, 3) → ∃ c, sbtw a c b) a b
        (eq_of_label_eq hab h)

/-- There is an inner edge. -/
theorem exists_isInnerEdge (T : SquareTriangulation) : ∃ i, T.IsInnerEdge i := by
  rcases isEdge_diagonal T with h | h <;>
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
  · exact ⟨i, (isInnerEdge_iff T i).2 (Or.inl hi)⟩
  · exact ⟨i, (isInnerEdge_iff T i).2 (Or.inr hi)⟩

/-- There is only one inner edge. -/
theorem eq_of_isInnerEdge {i j : Fin 5} (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j) : i = j := by
  rw [isInnerEdge_iff] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Option.some.inj (hi.symm.trans hj)
  · exact ((isEdge_diagonal_iff T).1 (T.isEdge_of_label_eq_some hj)
      (T.isEdge_of_label_eq_some hi)).elim
  · exact ((isEdge_diagonal_iff T).1 (T.isEdge_of_label_eq_some hi)
      (T.isEdge_of_label_eq_some hj)).elim
  · exact Option.some.inj (hi.symm.trans hj)

/-- The edge form on the one inner edge is zero. -/
theorem edgeFormInner_eq_zero (a b : {i : Fin 5 // T.IsInnerEdge i} → ℤ) :
    T.edgeFormInner a b = 0 := by
  classical
  obtain ⟨j, hj⟩ := exists_isInnerEdge T
  have key : ∀ c : {i : Fin 5 // T.IsInnerEdge i} → ℤ,
      c = c ⟨j, hj⟩ • (Pi.single ⟨j, hj⟩ 1 : {i : Fin 5 // T.IsInnerEdge i} → ℤ) := fun c => by
    funext ⟨i, hi⟩
    obtain rfl := eq_of_isInnerEdge hi hj
    simp
  rw [key a, key b]
  simp only [map_zsmul, AddMonoidHom.smul_apply, edgeFormInner_apply, T.edgeForm_self, smul_zero]

/-! ### The coordinate change -/

variable {R : Type*} [CommRing R] [IsDomain R] {κ : Rˣ}
  {Θ : ∀ T T' : SquareTriangulation,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- The coordinate change between two triangulations of the square. -/
theorem coordinateChange_square_apply (hΘ : IsCoordinateChange κ Θ) (T T' : SquareTriangulation)
    {i j : Fin 5} (hi : T'.IsInnerEdge i) (hj : T.IsInnerEdge j) :
    ((T.IsEdge s(0, 2) ↔ T'.IsEdge s(0, 2)) →
        Θ T T' (T'.innerFractionGen κ i hi) = T.innerFractionGen κ j hj) ∧
      (¬ (T.IsEdge s(0, 2) ↔ T'.IsEdge s(0, 2)) →
        Θ T T' (T'.innerFractionGen κ i hi) = (T.innerFractionGen κ j hj)⁻¹) := by
  have := T.isFareyAction
  constructor
  · intro h
    obtain ⟨α, rfl⟩ := exists_reindex_of_isEdge_iff fun s => (isEdge_iff_of_diagonal h s).symm
    have hi' := (isInnerEdge_reindex_iff T α i).1 hi
    obtain rfl := eq_of_isInnerEdge hi' hj
    exact hΘ.2.2.1 T α i hj hi
  · intro h
    obtain ⟨v₁, v₂, v₃, v₄, hq, hl⟩ : ∃ v₁ v₂ v₃ v₄ : Fin 4,
        T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧ T.label s(v₂, v₄) = some j := by
      rcases (isInnerEdge_iff T j).1 hj with hl | hl
      · exact ⟨3, 0, 1, 2, ⟨by decide, by decide, isEdge_side T 3, isEdge_side T 0, isEdge_side T 1,
          isEdge_side T 2, T.isEdge_of_label_eq_some hl⟩, hl⟩
      · exact ⟨0, 1, 2, 3, ⟨by decide, by decide, isEdge_side T 0, isEdge_side T 1, isEdge_side T 2,
          isEdge_side T 3, T.isEdge_of_label_eq_some hl⟩, hl⟩
    have hne : ∀ s : Sym2 (Fin 4), s ≠ s(v₂, v₄) → T.label s ≠ some j :=
      fun s hs e => hs (eq_of_label_eq e hl)
    have hd : s(v₁, v₂) ≠ s(v₂, v₄) ∧ s(v₂, v₃) ≠ s(v₂, v₄) ∧ s(v₃, v₄) ≠ s(v₂, v₄) ∧
        s(v₄, v₁) ≠ s(v₂, v₄) :=
      (by simp only [Fin.sbtw_iff]; decide : ∀ a b c d : Fin 4, sbtw a b c → sbtw c d a →
        s(a, b) ≠ s(b, d) ∧ s(b, c) ≠ s(b, d) ∧ s(c, d) ≠ s(b, d) ∧ s(d, a) ≠ s(b, d))
        v₁ v₂ v₃ v₄ hq.1 hq.2.1
    obtain ⟨U, hf, hU⟩ := hq.exists_isFlip hl (hne _ hd.1) (hne _ hd.2.1) (hne _ hd.2.2.1)
      (hne _ hd.2.2.2)
    have hdiag : ¬ (T.IsEdge s(0, 2) ↔ U.IsEdge s(0, 2)) := by
      intro e
      have h13 := (isEdge_iff_of_diagonal e s(v₁, v₃)).2 (U.isEdge_of_label_eq_some hU)
      refine T.not_crosses _ _ h13 hq.2.2.2.2.2.2 ?_
      rw [crosses_iff]
      exact (by decide : ∀ a b c d : Fin 4, sbtw a b c → sbtw c d a →
        (sbtw a b c ∧ sbtw c d a) ∨ (sbtw a d c ∧ sbtw c b a)) v₁ v₂ v₃ v₄ hq.1 hq.2.1
    have hUi : U.IsInnerEdge j := (isInnerEdge_iff U j).2 <| by
      rcases (by decide : ∀ a b c d : Fin 4, sbtw a b c → sbtw c d a →
        s(a, c) = s(0, 2) ∨ s(a, c) = s(1, 3)) v₁ v₂ v₃ v₄ hq.1 hq.2.1 with e | e
      · exact Or.inl (e ▸ hU)
      · exact Or.inr (e ▸ hU)
    have hUT : ∀ s, T'.IsEdge s ↔ U.IsEdge s := isEdge_iff_of_diagonal (by tauto)
    obtain ⟨α, rfl⟩ := exists_reindex_of_isEdge_iff hUT
    have hi' := (isInnerEdge_reindex_iff U α i).1 hi
    obtain rfl := eq_of_isInnerEdge hi' hUi
    rw [hΘ.2.1 T U, hΘ.2.2.1 U α i hUi hi]
    exact (hΘ.2.2.2 T U _ hj hUi hf).1

/-- A family of coordinate changes of the square exists. -/
theorem exists_coordinateChange_square (R : Type*) [CommRing R] [IsDomain R] (κ : Rˣ) :
    ∃ Θ : ∀ T T' : SquareTriangulation,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ, IsCoordinateChange κ Θ := by
  have := (square true).isFareyAction
  obtain ⟨Θ, ⟨h1, h2, h3⟩, -⟩ := existsUnique_innerCoordinateChange
    (G := (⊥ : Subgroup (Equiv.Perm (Fin 4)))) (ι := Fin 5)
    (p := modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
    (cusp := modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (R := R) κ
  exact ⟨Θ, isCoordinateChange_of_innerFlipHom κ Θ h1 h2 h3⟩

/-! ### The family of representations given by an invertible element -/

section Hom

variable {B : Type*} [Ring B] [Algebra R B] (κ)

open Classical in
/-- The index of the inner edge. -/
noncomputable def innerIndex (T : SquareTriangulation) : {i : Fin 5 // T.IsInnerEdge i} :=
  ⟨(exists_isInnerEdge T).choose, (exists_isInnerEdge T).choose_spec⟩

open Classical in
/-- The image of the generator at `T`: the element itself for the diagonal from `0` to `2`, its
inverse for the other diagonal. -/
noncomputable def diagonalValue (A : Bˣ) (T : SquareTriangulation) : Bˣ :=
  if T.IsEdge s(0, 2) then A else A⁻¹

/-- The representation of the Chekhov–Fock algebra of `T` given by the invertible element `A`. -/
noncomputable def squareHom (A : Bˣ) (T : SquareTriangulation) :
    T.InnerChekhovFock R κ →ₐ[R] B :=
  lift (fun a => ((diagonalValue A T ^ a (innerIndex T) : Bˣ) : B))
    (fun a b => by
      rw [edgeFormInner_eq_zero, zpow_zero, Units.val_one, one_smul, ← Units.val_mul, ← zpow_add,
        Pi.add_apply])
    (by simp)

omit [IsDomain R] in
/-- The image of the generator. -/
theorem squareHom_gen (A : Bˣ) (T : SquareTriangulation) (i : Fin 5) (hi : T.IsInnerEdge i) :
    squareHom κ A T (InnerChekhovFock.gen κ T i hi) = (diagonalValue A T : B) := by
  have h : (⟨i, hi⟩ : {i : Fin 5 // T.IsInnerEdge i}) = innerIndex T :=
    Subtype.ext (eq_of_isInnerEdge hi (innerIndex T).2)
  rw [InnerChekhovFock.gen, squareHom, lift_e, h, Pi.single_eq_same, zpow_one]

variable {κ}

/-- The family is compatible with every family of coordinate changes. -/
theorem squareHom_compatible (hΘ : IsCoordinateChange κ Θ) (A : Bˣ)
    (T T' : SquareTriangulation) (i : Fin 5) (hi : T'.IsInnerEdge i) :
    ∃ P Q : T.InnerChekhovFock R κ, Q ≠ 0 ∧ IsUnit (squareHom κ A T Q) ∧
      Θ T T' (T'.innerFractionGen κ i hi) =
        toFractionField κ T.edgeFormInner P * (toFractionField κ T.edgeFormInner Q)⁻¹ ∧
      squareHom κ A T' (InnerChekhovFock.gen κ T' i hi) =
        squareHom κ A T P * Ring.inverse (squareHom κ A T Q) := by
  obtain ⟨j, hj⟩ := exists_isInnerEdge T
  obtain ⟨h1, h2⟩ := coordinateChange_square_apply hΘ T T' hi hj
  by_cases h : T.IsEdge s(0, 2) ↔ T'.IsEdge s(0, 2)
  · refine ⟨InnerChekhovFock.gen κ T j hj, 1, one_ne_zero, by simp, ?_, ?_⟩
    · rw [h1 h, map_one, inv_one, mul_one]
      rfl
    · rw [squareHom_gen, squareHom_gen, map_one, Ring.inverse_one, mul_one]
      congr 1
      unfold diagonalValue
      split_ifs <;> simp_all
  · have hv : diagonalValue A T' = (diagonalValue A T)⁻¹ := by
      unfold diagonalValue
      split_ifs <;> simp_all
    refine ⟨1, InnerChekhovFock.gen κ T j hj, e_ne_zero _, ?_, ?_, ?_⟩
    · rw [squareHom_gen]
      exact Units.isUnit _
    · rw [h2 h, map_one, one_mul]
      rfl
    · rw [squareHom_gen, squareHom_gen, map_one, one_mul, hv, Ring.inverse_unit]

end Hom

end FareySet.Polygon
