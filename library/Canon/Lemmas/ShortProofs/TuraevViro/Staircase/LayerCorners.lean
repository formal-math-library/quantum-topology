/-
The weight of a tetrahedron of a layer in terms of its corners.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.VerticalPairs

/-!
# The corners of a triangle at the moved vertex

A triangle at `p` has its other corners `u` and `v` in the order negative after `p`; the
tetrahedron of the layer over it, read from the two copies of `p`, then weighs the conjugation
of the state below by the states of the vertical triangles against the state above.

## Main results

* `ShortProofs.TuraevViroExtended.tetrahedronWeight_eq_weightAt_pairs`: the weight in any order.
* `ShortProofs.TuraevViroExtended.exists_negativeCorners`: the other corners of a triangle at `p`.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum PreAbstractSimplicialComplex
open TuraevViro (DiscClosure label modelBasis)
open TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

section Weight

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [Fintype (SimpleClass C)] {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}

open Classical in
/-- The weight of a tetrahedron of a labelled state, read in any order of its corners. -/
theorem tetrahedronWeight_eq_weightAt_pairs (Q : Set (Fin 4 → Fin m)) (z : LabelledState k C L)
    (σ : L.OrdTetrahedron) (hσ : StrictMono σ.toFun) {w : Fin 4 → Fin m} (hw : Function.Injective w)
    (τ : Equiv.Perm (Fin 4)) (hτ : w ∘ τ = σ.toFun)
    (hQ : σ.toFun ∈ Q ↔ Equiv.Perm.sign τ = 1) :
    (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c) Qᶜ
        (fun e => label k (z.1 e)) z.2 σ =
      (modelEdges k (pairLabels k z)).weightAt (modelState k (pairLabels k z) (readStates k z))
        false w hw := by
  rw [tetrahedronWeight_eq_tetScalar, ← (isEquivariant_modelState k (pairLabels k z)
    (readStates k z)).weightAt_perm (O := modelEdges k (pairLabels k z))
      (scalarTraceForm_cyclic k) τ false w hw]
  simp only [hτ]
  rw [weightAt_labelledState (fun j : SimpleClass C => j.out) (fun j => (j.outᘁ : C))
    (fun _ => traceDualOfIso k (Iso.refl _)) _ (stateVec k) (stateCovec k) (isDualPair_stateVec k)
    _ σ.toFun hσ]
  have hsign : σ.toFun ∈ Qᶜ ↔ (false ^^ decide (Equiv.Perm.sign τ = -1)) = true := by
    rw [Set.mem_compl_iff, hQ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  unfold tetScalar
  by_cases hmem : σ.toFun ∈ Qᶜ
  case' pos => rw [if_pos hmem, if_pos (hsign.1 hmem)]
  case' neg => rw [if_neg hmem, if_neg (hsign.not.1 hmem)]
  all_goals
    congr 1
    all_goals first
      | exact (pairLabels_edge k z _ (Or.inl rfl)).symm
      | exact (readStates_triangle k z _).symm

end Weight

/-- The corners of a tetrahedron over a triangle given by its corners. -/
theorem stairTetrahedron_triple {n : ℕ} (c : Finset (Fin n)) (x y z : Fin n) :
    stairTetrahedron c ![x, y, z] 0 =
        ![bottomCopy c x, topCopy c x, topCopy c y, topCopy c z] ∧
      stairTetrahedron c ![x, y, z] 1 =
        ![bottomCopy c x, bottomCopy c y, topCopy c y, topCopy c z] ∧
      stairTetrahedron c ![x, y, z] 2 =
        ![bottomCopy c x, bottomCopy c y, bottomCopy c z, topCopy c z] := by
  simp [stairTetrahedron]

/-- Four values in the six orders that occur. -/
theorem vec_comp_swaps {α : Type*} (A B E F : α) :
    ![A, B, E, F] ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = ![B, A, F, E] ∧
      ![A, B, E, F] ∘ ⇑(Equiv.swap (0 : Fin 4) 1 : Equiv.Perm (Fin 4)) = ![B, A, E, F] ∧
      ![A, B, E, F] ∘ ⇑(Equiv.swap (0 : Fin 4) 2 : Equiv.Perm (Fin 4)) = ![E, B, A, F] ∧
      ![A, B, E, F] ∘ ⇑(Equiv.swap (0 : Fin 4) 3 * Equiv.swap 3 2 : Equiv.Perm (Fin 4)) = ![F, B, A, E] ∧
      ![A, B, E, F] ∘ ⇑(Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) = ![F, E, B, A] ∧
      ![A, B, E, F] ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 1 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) =
        ![E, F, B, A] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- Three distinct members of three are all of them. -/
theorem set_three_eq {α : Type*} {a b c x y z : α} (hx : x ∈ ({a, b, c} : Set α))
    (hy : y ∈ ({a, b, c} : Set α)) (hz : z ∈ ({a, b, c} : Set α)) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : ({a, b, c} : Set α) = {x, y, z} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first
    | exact absurd rfl hxy
    | exact absurd rfl hxz
    | exact absurd rfl hyz
    | (constructor <;> rintro (h | h | h) <;> simp [h])

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) {p : Fin n}

open Classical in
include S in
/-- **The other corners of a triangle at `p`**, negatively ordered after it. -/
theorem exists_negativeCorners (t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p}) :
    ∃ u x : Fin n, p ≠ u ∧ p ≠ x ∧ u ≠ x ∧
      ({t.1.1.1, t.1.1.2.1, t.1.1.2.2} : Set (Fin n)) = {p, u, x} ∧
      (∃ τ : Equiv.Perm (Fin 4), ![highCopy p p, lowCopy p p, lowCopy p u, lowCopy p x] ∘ τ =
          (layerTetrahedron t).toFun ∧
        ((layerTetrahedron t).toFun ∈ stairSigns (Finset.univ.erase p) K P ↔
          Equiv.Perm.sign τ = 1)) ∧
      ∃ d₀ d₁ d₂ : K.Dart, d₀.1 = (x, u) ∧ d₁.1 = (u, p) ∧ d₂.1 = (p, x) ∧
        (S.rot⁻¹ * Dart.flip K) d₀ = d₁ ∧ (S.rot⁻¹ * Dart.flip K) d₁ = d₂ ∧
        S.face d₀ = Sum.inl t.1 := by
  have hp := corners_placeAt t
  obtain ⟨⟨⟨a, b, c⟩, hab, hbc, hf⟩, ht⟩ := t
  dsimp only at hp hab hbc ⊢
  set t₀ : K.OrdTriangle := ⟨(a, b, c), hab, hbc, hf⟩
  have hside : ∀ j : Fin 3, S.face (t₀.side (decide (![a, b, c] ∈ P)) j) = Sum.inl t₀ := by
    intro j
    have h0 : S.face (t₀.side (decide (![a, b, c] ∈ P)) 0) = Sum.inl t₀ := S.face_side t₀
    have hs : ∀ j, S.face (t₀.side (decide (![a, b, c] ∈ P)) (j + 1)) =
        S.face (t₀.side (decide (![a, b, c] ∈ P)) j) := fun j => Eq.symm
      ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; exact S.next_side t₀ j⟩)
    fin_cases j
    exacts [h0, (hs 0).trans h0, ((hs 1).trans (hs 0)).trans h0]
  have hm : ![a, b, c] (placeAt p t₀) ∉ Finset.univ.erase p := by
    rw [hp]; exact Finset.notMem_erase p _
  have hsign := stairTetrahedron_mem_stairSigns_iff (K := K) (P := P) (strictMono_corners t₀)
    (image_corners_mem t₀) hm
  rw [toFun_layerTetrahedron]
  have hab' : a ≠ b := hab.ne
  have hbc' : b ≠ c := hbc.ne
  have hac' : a ≠ c := (hab.trans hbc).ne
  have hnext := S.next_side t₀
  have htop : ∀ x, x ≠ p → topCopy (Finset.univ.erase p) x = bottomCopy (Finset.univ.erase p) x :=
    fun x h => topCopy_of_mem (Finset.mem_erase.2 ⟨h, Finset.mem_univ x⟩)
  have hset := fun x y z => set_three_eq (a := a) (b := b) (c := c) (x := x) (y := y) (z := z)
  by_cases hP : ![a, b, c] ∈ P
  · rw [decide_eq_true hP] at hside
    rw [show decide (![t₀.1.1, t₀.1.2.1, t₀.1.2.2] ∈ P) = true from decide_eq_true hP] at hnext
    obtain hj | hj | hj : placeAt p t₀ = 0 ∨ placeAt p t₀ = 1 ∨ placeAt p t₀ = 2 := by omega
    all_goals rw [hj] at hp hsign ⊢
    · obtain rfl : a = p := hp
      refine ⟨c, b, hac', hab', hbc'.symm, hset _ _ _ (by simp) (by simp) (by simp) hac' hab' hbc'.symm,
        ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ?_, ?_⟩, t₀.side true 1, t₀.side true 2,
        t₀.side true 0, rfl, rfl, rfl, hnext 1, hnext 2, hside 1⟩
      · rw [(vec_comp_swaps _ _ _ _).1]
        show _ = stairTetrahedron _ ![a, b, c] 0
        rw [(stairTetrahedron_triple _ a b c).1, htop _ hab'.symm, htop _ hac'.symm]
      · exact hsign.trans (iff_of_true (iff_of_true hP (by decide)) (by decide))
    · obtain rfl : b = p := hp
      refine ⟨a, c, hab'.symm, hbc', hac', hset _ _ _ (by simp) (by simp) (by simp) hab'.symm hbc' hac',
        ⟨Equiv.swap 0 2, ?_, ?_⟩, t₀.side true 2, t₀.side true 0,
        t₀.side true 1, rfl, rfl, rfl, hnext 2, hnext 0, hside 2⟩
      · rw [(vec_comp_swaps _ _ _ _).2.2.1]
        show _ = stairTetrahedron _ ![a, b, c] 1
        rw [(stairTetrahedron_triple _ a b c).2.1, htop _ hbc'.symm]
      · exact hsign.trans (iff_of_false (fun h => h.1 hP rfl) (by decide))
    · obtain rfl : c = p := hp
      refine ⟨b, a, hbc'.symm, hac'.symm, hab'.symm, hset _ _ _ (by simp) (by simp) (by simp) hbc'.symm hac'.symm hab'.symm,
        ⟨Equiv.swap 0 3 * Equiv.swap 1 2, ?_, ?_⟩, t₀.side true 0, t₀.side true 1,
        t₀.side true 2, rfl, rfl, rfl, hnext 0, hnext 1, hside 0⟩
      · rw [(vec_comp_swaps _ _ _ _).2.2.2.2.1]
        show _ = stairTetrahedron _ ![a, b, c] 2
        rw [(stairTetrahedron_triple _ a b c).2.2]
      · exact hsign.trans (iff_of_true (iff_of_true hP (by decide)) (by decide))
  · rw [decide_eq_false hP] at hside
    rw [show decide (![t₀.1.1, t₀.1.2.1, t₀.1.2.2] ∈ P) = false from decide_eq_false hP] at hnext
    obtain hj | hj | hj : placeAt p t₀ = 0 ∨ placeAt p t₀ = 1 ∨ placeAt p t₀ = 2 := by omega
    all_goals rw [hj] at hp hsign ⊢
    · obtain rfl : a = p := hp
      refine ⟨b, c, hab', hac', hbc', rfl,
        ⟨Equiv.swap 0 1, ?_, ?_⟩, t₀.side false 0, t₀.side false 1,
        t₀.side false 2, rfl, rfl, rfl, hnext 0, hnext 1, hside 0⟩
      · rw [(vec_comp_swaps _ _ _ _).2.1]
        show _ = stairTetrahedron _ ![a, b, c] 0
        rw [(stairTetrahedron_triple _ a b c).1, htop _ hab'.symm, htop _ hac'.symm]
      · exact hsign.trans (iff_of_false (fun h => hP (h.2 (by decide))) (by decide))
    · obtain rfl : b = p := hp
      refine ⟨c, a, hbc', hab'.symm, hac'.symm, hset _ _ _ (by simp) (by simp) (by simp) hbc' hab'.symm hac'.symm,
        ⟨Equiv.swap 0 3 * Equiv.swap 3 2, ?_, ?_⟩, t₀.side false 2, t₀.side false 0,
        t₀.side false 1, rfl, rfl, rfl, hnext 2, hnext 0, hside 2⟩
      · rw [(vec_comp_swaps _ _ _ _).2.2.2.1]
        show _ = stairTetrahedron _ ![a, b, c] 1
        rw [(stairTetrahedron_triple _ a b c).2.1, htop _ hbc'.symm]
      · exact hsign.trans (iff_of_true (iff_of_false hP (by decide)) (by decide))
    · obtain rfl : c = p := hp
      refine ⟨a, b, hac'.symm, hbc'.symm, hab', hset _ _ _ (by simp) (by simp) (by simp) hac'.symm hbc'.symm hab',
        ⟨Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3, ?_, ?_⟩, t₀.side false 1,
        t₀.side false 2, t₀.side false 0, rfl, rfl, rfl, hnext 1, hnext 2, hside 1⟩
      · rw [(vec_comp_swaps _ _ _ _).2.2.2.2.2]
        show _ = stairTetrahedron _ ![a, b, c] 2
        rw [(stairTetrahedron_triple _ a b c).2.2]
      · exact hsign.trans (iff_of_false (fun h => hP (h.2 (by decide))) (by decide))

end ShortProofs.TuraevViroExtended
