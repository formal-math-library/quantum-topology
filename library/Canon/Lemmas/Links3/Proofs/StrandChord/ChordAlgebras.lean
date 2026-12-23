import Canon.Lemmas.Links3.Proofs.StrandChord.FourTermWords
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Other.Proofs.FiniteType.ChordAlgebra

/-!
# The two algebras of chord diagrams on strands

Chord diagrams on strands modulo the four-term relations form a graded algebra, with stacking as
the product.  The official algebra and the direct sum of the spaces of framed chord diagrams are
isomorphic, diagram by diagram.

## Main results

* `Published3.Links.StrandWord.algebraEquiv`: the isomorphism.
* `Published3.Links.StrandWord.map_chordGrading_algebraEquiv`: it carries the part of order `n` onto
  the part of degree `n`.
-/

noncomputable section

namespace Published3.Links.StrandWord

open Finset StrandChord StrandChord.Diagram Canon.FiniteType Canon.FiniteType.FramedChordSpace

variable (R : Type*) [CommRing R] {α : Type*} [DecidableEq α] [Fintype α] {m n : ℕ}

/-- The element of the direct sum given by an official diagram. -/
def diagramSum (D : Diagram (Fin m)) : ChordSum R m :=
  DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) D.degree
    (ofDiagram R ((diagramEquiv m D.degree).symm ⟨D, rfl⟩))

/-- The element given by the official diagram of a chord diagram. -/
theorem diagramSum_toDiagram (D : ChordDiagram (Skeleton.strands m) n) :
    diagramSum R (toDiagram D) =
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n (ofDiagram R D) := by
  have key (k : ℕ) (h : (toDiagram D).degree = k) : diagramSum R (toDiagram D) =
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) k
        (ofDiagram R ((diagramEquiv m k).symm ⟨toDiagram D, h⟩)) := by
    subst h
    rfl
  rw [key n (degree_toDiagram D)]
  exact congrArg _ (congrArg _ ((diagramEquiv m n).symm_apply_apply D))

/-- Every official diagram is the diagram of a chord diagram. -/
theorem exists_toDiagram_eq (D : Diagram (Fin m)) :
    ∃ E : ChordDiagram (Skeleton.strands m) D.degree, toDiagram E = D :=
  ⟨_, toDiagram_diagramEquiv_symm ⟨D, rfl⟩⟩

/-- The official diagram without chords. -/
theorem toDiagram_empty : toDiagram (ChordDiagram.empty (Skeleton.strands m)) = 1 :=
  eq_one_of_degree_eq_zero (degree_toDiagram _)

/-- The elements given by official diagrams multiply as the diagrams. -/
def diagramSumHom (m : ℕ) : Diagram (Fin m) →* ChordSum R m where
  toFun := diagramSum R
  map_one' := by
    rw [← toDiagram_empty, diagramSum_toDiagram]
    rfl
  map_mul' D E := by
    obtain ⟨A, hA⟩ := exists_toDiagram_eq D
    obtain ⟨B, hB⟩ := exists_toDiagram_eq E
    rw [← hA, ← hB, ← toDiagram_stack, diagramSum_toDiagram, diagramSum_toDiagram,
      diagramSum_toDiagram, ← stack_ofDiagram]
    exact (DirectSum.of_mul_of _ _).symm

variable {R}

/-- The class of a family of words in which every name occurs twice. -/
theorem lof_classOf {v : Fin m → List α} (h : ∀ a, ∑ i, (v i).count a = 2)
    (hn : Fintype.card α = n) :
    DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n
        (ChordWord.classOf R n (Sum.elim (fun i => i.elim0) v)) =
      diagramSum R (ofRaw (chords v)) := by
  let w : ChordWord (Skeleton.strands m) α :=
    ⟨Sum.elim (fun i => i.elim0) v, fun a => by
      rw [Fintype.sum_sum_type, Fintype.sum_eq_zero _ fun i => i.elim0, zero_add]
      exact h a⟩
  refine (congrArg _ (ChordWord.classOf_word w hn)).trans ?_
  rw [← diagramSum_toDiagram, toDiagram_diagram]
  rfl

/-- The elements given by official diagrams satisfy the official four-term relations. -/
theorem diagramSum_fourTerm (D : Diagram (Fin m)) (x y z : Fin m × ℕ) (hxy : s(x, y) ∈ D.chords) :
    diagramSum R (D.fourTerm x y z 0) + diagramSum R (D.fourTerm x y z 2) =
      diagramSum R (D.fourTerm x y z 1) + diagramSum R (D.fourTerm x y z 3) := by
  obtain ⟨u₀, hu₀, hc⟩ := exists_chords_eq D (D.chords.equivFinOfCardEq (n := D.degree) rfl)
  let u : Fin m → List (Fin (D.degree + 1)) := fun i => (u₀ i).map Fin.castSucc
  have hcu : chords u = D.chords := (chords_map (Fin.castSucc_injective _) u₀).trans hc
  have hD : ofRaw (chords u) = D := by rw [hcu, ofRaw_chords]
  have ha (v : Fin m × ℕ) : letter u v ≠ some (Fin.last _) := by
    simp [letter, u, Fin.castSucc_ne_last]
  have hcount (b : Fin (D.degree + 1)) :
      ∑ i, (u i).count b = if b = Fin.last _ then 0 else 2 := by
    induction b using Fin.lastCases with
    | last => simp [u, List.count_eq_zero, Fin.castSucc_ne_last]
    | cast b =>
      rw [if_neg (Fin.castSucc_ne_last b), ← hu₀ b]
      exact sum_congr rfl fun i _ => List.count_map_of_injective _ _ (Fin.castSucc_injective _) _
  have hu (v : Fin m × ℕ) (b : Fin (D.degree + 1)) (h : letter u v = some b) :
      ∑ i, (u i).count b = 2 := (hcount b).trans (if_neg (by rintro rfl; exact ha v h))
  obtain ⟨hne, b, hx, hy⟩ := mk_mem_chords.1 (hcu ▸ hxy)
  have hb (v : Fin m × ℕ) : letter u v = some b ↔ v = x ∨ v = y := by
    obtain ⟨x', y', -, h⟩ := exists_pair (hu x b hx)
    have := (h x).1 hx
    have := (h y).1 hy
    rw [h]
    grind
  have hba : b ≠ Fin.last _ := by rintro rfl; exact ha x hx
  let z' : Fin m × ℕ := (z.1, min z.2 (D.count z.1))
  have hz : z'.2 ≤ (u z'.1).length := by
    rw [← count_ofRaw_chords hu, hD]
    exact min_le_right _ _
  let G (v : Fin m → List (Fin (D.degree + 1))) : FramedChordSpace R (Skeleton.strands m) _ :=
    ChordWord.classOf R (D.degree + 1) (Sum.elim (fun i => i.elim0) v)
  have key {v : Fin m × ℕ} (hv : letter u v = some b) {t : ℕ} (ht : t ≤ 1) :
      diagramSum R (D.addChord (z.1, 4 * z.2) (v.1, 4 * v.2 + (1 + 2 * t))) =
        DirectSum.lof R ℕ _ _
          (G (insertAt (insertAt u z' (Fin.last _)) ((shift z' v).1, (shift z' v).2 + t)
            (Fin.last _))) := by
    have hv := mem_ends.2 ⟨b, hv⟩
    have h : D.addChord (z.1, 4 * z.2) (v.1, 4 * v.2 + (1 + 2 * t)) =
        D.addChord (z'.1, 4 * z'.2) (v.1, 4 * v.2 + (1 + 2 * t)) := by
      rcases le_total z.2 (D.count z.1) with h | h
      · simp only [z', min_eq_left h]
      · have hv' : v.2 < D.count v.1 := by
          rwa [← mem_points_iff, ← hcu, points_chords hu]
        simp only [z', min_eq_right h]
        exact addChord_saturate D h (by simp; omega) (by simp; omega) fun e => by
          rw [← e]
          simp only
          omega
    refine Eq.trans ?_ (lof_classOf (fun c => ?_) (Fintype.card_fin _)).symm
    · rw [ofRaw_chords_insert hu ha hz hv ht, hD, h]
    · rw [sum_count_insertAt (shift_add_le_length hz hv ht _), sum_count_insertAt hz, hcount]
      grind
  have h0 := sum_travel_classOf_eq_zero (R := R) (n := D.degree + 1)
    (Sum.elim (fun i => i.elim0) (insertAt u z' (Fin.last _)) :
      (Skeleton.strands m).Component → List (Fin (D.degree + 1))) b (Fin.last _) hba
    (Fintype.card_fin _) fun c => by
      rw [Fintype.sum_sum_type, Fintype.sum_eq_zero _ fun i => i.elim0, zero_add]
      refine (sum_count_insertAt hz _ _).trans ?_
      rw [hcount]
      grind
  rw [Fintype.sum_sum_type, Fintype.sum_eq_zero _ fun i => i.elim0, zero_add] at h0
  have h1 := sum_travel_insertAt hz hba hne hb G
  have h2 := congrArg (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) _)
    (h1.symm.trans ((sum_congr rfl fun i _ => congrArg _ (funext fun l => ?_)).trans h0))
  · rw [map_add, map_sub, map_sub, map_zero, ← key hx le_rfl, ← key hx zero_le_one,
      ← key hy le_rfl, ← key hy zero_le_one, sub_add_sub_comm, sub_eq_zero] at h2
    simp only [Diagram.fourTerm, Matrix.cons_val]
    exact h2.symm
  · rw [Sum.update_elim_inr]

variable (R m)

/-- The official algebra of chord diagrams, mapped to the direct sum diagram by diagram. -/
def toChordSum : ChordAlgebra R (Fin m) →ₐ[R] ChordSum R m :=
  ChordAlgebra.lift R (Fin m) (diagramSumHom R m)
    (ChordAlgebra.lift_rel R (diagramSumHom R m) diagramSum_fourTerm)

/-- The official class of an element of the space of framed chord diagrams. -/
def officialClass (n : ℕ) :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] ChordAlgebra R (Fin m) :=
  lift (fun D => ChordAlgebra.of R (Fin m) (toDiagram D)) (satisfiesFourTerm_of R)

variable {m}

/-- The official class of a chord diagram. -/
@[simp]
theorem officialClass_ofDiagram (D : ChordDiagram (Skeleton.strands m) n) :
    officialClass R m n (ofDiagram R D) = ChordAlgebra.of R (Fin m) (toDiagram D) :=
  lift_ofDiagram _ _ D

/-- The official class of a product. -/
theorem officialClass_stack {k : ℕ} (x : FramedChordSpace R (Skeleton.strands m) n)
    (y : FramedChordSpace R (Skeleton.strands m) k) :
    officialClass R m (n + k) (stack x y) = officialClass R m n x * officialClass R m k y := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    induction y using FramedChordSpace.induction_on with
    | diagram D' => simp [toDiagram_stack]
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | smul r x hx => simp only [map_smul, hx, Algebra.mul_smul_comm]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, Algebra.smul_mul_assoc]

variable (m)

/-- The direct sum, mapped to the official algebra of chord diagrams. -/
def ofChordSum : ChordSum R m →ₐ[R] ChordAlgebra R (Fin m) :=
  DirectSum.toAlgebra R _ (officialClass R m)
    ((officialClass_ofDiagram R _).trans (by rw [toDiagram_empty, map_one]))
    (officialClass_stack R)

variable {m}

/-- The official class of a homogeneous element of the direct sum. -/
@[simp]
theorem ofChordSum_lof (x : FramedChordSpace R (Skeleton.strands m) n) :
    ofChordSum R m (DirectSum.lof R ℕ _ n x) = officialClass R m n x :=
  DirectSum.toAddMonoid_of (fun n => (officialClass R m n).toAddMonoidHom) n x

/-- The element of the direct sum given by the official class of a diagram. -/
@[simp]
theorem toChordSum_of (D : ChordDiagram (Skeleton.strands m) n) :
    toChordSum R m (ChordAlgebra.of R (Fin m) (toDiagram D)) =
      DirectSum.lof R ℕ _ n (ofDiagram R D) :=
  (ChordAlgebra.lift_of R _ _ _).trans (diagramSum_toDiagram R D)

variable (m)

/-- **The two algebras of chord diagrams on strands are isomorphic.** -/
def algebraEquiv : ChordSum R m ≃ₐ[R] ChordAlgebra R (Fin m) :=
  .ofAlgHom (ofChordSum R m) (toChordSum R m)
    (ChordAlgebra.algHom_ext R fun D => by
      obtain ⟨E, hE⟩ := exists_toDiagram_eq D
      rw [← hE, AlgHom.comp_apply, toChordSum_of, ofChordSum_lof, officialClass_ofDiagram,
        AlgHom.id_apply])
    (DirectSum.algHom_ext' _ _ fun n => FramedChordSpace.linearMap_ext fun D => by simp)

variable {m}

/-- The isomorphism sends a homogeneous element to its official class. -/
@[simp]
theorem algebraEquiv_lof (x : FramedChordSpace R (Skeleton.strands m) n) :
    algebraEquiv R m (DirectSum.lof R ℕ _ n x) = officialClass R m n x :=
  ofChordSum_lof R x

/-- **The isomorphism respects the gradings**: it carries the part of order `n` onto the official
part of degree `n`. -/
theorem map_chordGrading_algebraEquiv (n : ℕ) :
    (chordGrading R m n).map (algebraEquiv R m).toLinearMap =
      ChordAlgebra.degreePart R (Fin m) n := by
  rw [chordGrading, ← LinearMap.range_comp, ← Submodule.map_top, ← span_range_ofDiagram,
    Submodule.map_span, ← Set.range_comp, ChordAlgebra.degreePart]
  congr 1
  ext x
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨toDiagram D, degree_toDiagram D,
      ((algebraEquiv_lof R _).trans (officialClass_ofDiagram R D)).symm⟩
  · rintro ⟨D, rfl, rfl⟩
    obtain ⟨E, hE⟩ := exists_toDiagram_eq D
    exact ⟨E, (algebraEquiv_lof R _).trans ((officialClass_ofDiagram R E).trans (by rw [hE]))⟩

end Published3.Links.StrandWord
