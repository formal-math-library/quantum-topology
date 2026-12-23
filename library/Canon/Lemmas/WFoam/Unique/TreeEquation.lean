import Canon.Lemmas.WFoam.Structure.PlaceTrees
import Canon.Lemmas.WFoam.Structure.SemiDirect
import Canon.Lemmas.WFoam.Weight.Detect

/-!
# The Yang–Baxter equation linearised at the arrow kills the trees on the under strand

Let `t` be the tree on two strands of a homogeneous Lie polynomial `g` of degree at least two,
with the heads on the under strand, and `a` the arrow. If `t₀₁, t₀₂, t₁₂` satisfy, against
`a₀₁, a₀₂, a₁₂`, the part of the Yang–Baxter equation that is linear in `t`, then `g = 0`: on the
trees with heads on the last strand, with the letter of this strand sent to `0`, the equation
says that `g` commutes with its second letter.

* `WFoamB.StrandWords.eq_zero_of_linearised_yangBaxter`.
-/

open FreeAlgebra (gradedPart)

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {K : Type*} [Field K] {n m : ℕ}

/-- The arrow between two strands is a tree. -/
theorem placeHom_arrow_eq_treeMap {f : Fin 2 → Fin m} (hf : Function.Injective f) :
    ArrowAlgebra.placeHom K f hf (ArrowAlgebra.of K (StrandDiagram.arrow 0 1)) =
      treeMap K (f 1) (FreeAlgebra.ι K (f 0)) := by
  have h : FreeAlgebra.ι K (0 : Fin 2) =
      FreeAlgebra.basisFreeMonoid K (Fin 2) (FreeMonoid.ofList [0]) := by
    simp [FreeAlgebra.basisFreeMonoid_apply]
  have h' : renameLetters K f (FreeAlgebra.ι K (0 : Fin 2)) = FreeAlgebra.ι K (f 0) := by
    simp [renameLetters]
  rw [← h', ← placeHom_treeMap hf, h, treeMap_basis,
    show StrandDiagram.tree (1 : Fin 2) [0] = StrandDiagram.arrow 0 1 by decide]

/-- An algebra map that carries the tangential derivation of `b` to that of `b'` on the letters
does so everywhere. -/
theorem comp_polyTupleDer (φ : FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (Fin m))
    {b : Fin n → FreeAlgebra K (Fin n)} {b' : Fin m → FreeAlgebra K (Fin m)}
    (h : ∀ i, φ (KV.polyTupleDer b (FreeAlgebra.ι K i)) =
      KV.polyTupleDer b' (φ (FreeAlgebra.ι K i))) (p : FreeAlgebra K (Fin n)) :
    φ (KV.polyTupleDer b p) = KV.polyTupleDer b' (φ p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    simp [Algebra.algebraMap_eq_smul_one, KV.polyTupleDer_one]
  | grade1 x => exact h x
  | mul p q hp hq => simp [KV.polyTupleDer_mul, hp, hq]
  | add p q hp hq => simp [hp, hq]

/-- A renamed Lie polynomial is a Lie polynomial. -/
theorem renameLetters_mem_liePolynomials (f : Fin n → Fin m) {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ liePolynomials K n) : renameLetters K f p ∈ liePolynomials K m := by
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem p hp =>
    obtain ⟨i, rfl⟩ := hp
    rw [renameLetters, FreeAlgebra.lift_ι_apply]
    exact LieSubalgebra.subset_lieSpan (Set.mem_range_self _)
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul a p _ hp => rw [map_smul]; exact LieSubalgebra.smul_mem _ a hp
  | lie p q _ _ hp hq =>
    rw [Ring.lie_def, map_sub, map_mul, map_mul, ← Ring.lie_def]
    exact LieSubalgebra.lie_mem _ hp hq

/-- A homogeneous Lie polynomial of degree at least two vanishes when all its letters but one
are sent to `0`. -/
theorem lift_single_eq_zero {d : ℕ} (hd : 2 ≤ d) {p : FreeAlgebra K (Fin n)}
    (hl : p ∈ liePolynomials K n) (hp : p ∈ gradedPart K (Fin n) d) (i : Fin n)
    (a : FreeAlgebra K (Fin m)) : FreeAlgebra.lift K (Pi.single i a) p = 0 := by
  classical
  have key : ∀ w : FreeMonoid (Fin n), w.length = d → FreeAlgebra.lift K (Pi.single i a)
      (FreeAlgebra.basisFreeMonoid K (Fin n) w) =
      if w = FreeMonoid.ofList (List.replicate d i) then a ^ d else 0 := by
    intro w hw
    obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
    replace hw : v.length = d := hw
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList,
      map_list_prod, List.map_map]
    split_ifs with h
    · rw [FreeMonoid.ofList.injective h, List.map_replicate, List.prod_replicate]
      simp
    · obtain ⟨j, hj, hji⟩ : ∃ j ∈ v, j ≠ i := by
        by_contra hc
        push Not at hc
        exact h (congrArg _ (List.eq_replicate_iff.2 ⟨hw, hc⟩))
      refine List.prod_eq_zero (List.mem_map.2 ⟨j, hj, ?_⟩)
      simp [Pi.single_eq_of_ne hji]
  rw [← AlgHom.toLinearMap_apply, map_eq_sum_repr _ hp]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [AlgHom.toLinearMap_apply, key _ (by simp [FreeMonoid.length])]
  split_ifs with h
  · rw [FreeMonoid.ofList.injective h, KV.repr_replicate_of_mem_lieSpan hl i (by omega),
      zero_smul]
  · rw [smul_zero]

/-- A homogeneous Lie polynomial of degree at least two that commutes with a letter is zero. -/
theorem eq_zero_of_commute_ι {d : ℕ} (hd : 2 ≤ d) {p : FreeAlgebra K (Fin n)}
    (hl : p ∈ liePolynomials K n) (hp : p ∈ gradedPart K (Fin n) d) {i : Fin n}
    (h : FreeAlgebra.ι K i * p = p * FreeAlgebra.ι K i) : p = 0 := by
  classical
  set f : KV.Ass K (Fin n) := FreeAlgebra.lift K KV.Ass.gen p with hf
  have h1 : KV.Ass.gen i * f = f * KV.Ass.gen i := by
    simpa [hf] using congrArg (FreeAlgebra.lift K (KV.Ass.gen : Fin n → KV.Ass K (Fin n))) h
  have hfl : f ∈ KV.lie K (Fin n) := KV.lift_gen_mem_lie hl
  have e := (KV.gen_mul_eq_mul_gen_iff_of_mem_lie hfl i).1 h1
  have e' := congrArg (GradedCompletion.component (gradedPart K (Fin n)) d) e
  rw [map_smul] at e'
  rw [hf, KV.Ass.component_lift_gen_of_mem hp, if_pos rfl] at e'
  rw [e', ← FreeAlgebra.lift_ι_apply (R := K) (KV.Ass.gen : Fin n → KV.Ass K (Fin n)) i,
    KV.Ass.component_lift_gen_of_mem (FreeAlgebra.ι_mem_gradedPart_one i), if_neg (by omega),
    smul_zero]

/-- The linearised Yang–Baxter equation at the arrow has no nonzero solution among the trees of
degree at least two on the under strand. -/
theorem eq_zero_of_linearised_yangBaxter {d : ℕ} (hd : 2 ≤ d) {g : FreeAlgebra K (Fin 2)}
    (hl : g ∈ liePolynomials K 2) (hg : g ∈ gradedPart K (Fin 2) d)
    (h : let t := treeMap K (1 : Fin 2) g
      let a := ArrowAlgebra.of K (StrandDiagram.arrow (0 : Fin 2) 1)
      let P := fun (f : Fin 2 → Fin 3) (hf : Function.Injective f) =>
        ArrowAlgebra.placeHom K f hf
      ⁅P ![0, 1] (by decide) t, P ![0, 2] (by decide) a⁆ +
        ⁅P ![0, 1] (by decide) t, P ![1, 2] (by decide) a⁆ +
        ⁅P ![0, 1] (by decide) a, P ![0, 2] (by decide) t⁆ +
        ⁅P ![0, 2] (by decide) t, P ![1, 2] (by decide) a⁆ +
        ⁅P ![0, 1] (by decide) a, P ![1, 2] (by decide) t⁆ +
        ⁅P ![0, 2] (by decide) a, P ![1, 2] (by decide) t⁆ = 0) : g = 0 := by
  set g01 := renameLetters K ![(0 : Fin 3), 1] g with h01
  set g02 := renameLetters K ![(0 : Fin 3), 2] g with h02
  set g12 := renameLetters K ![(1 : Fin 3), 2] g with h12
  have hL : ∀ f : Fin 2 → Fin 3, renameLetters K f g ∈ lieColour K 3 d := fun f =>
    mem_lieColour (renameLetters_mem_liePolynomials f hl) (renameLetters_mem_gradedPart f hg)
  have hx : ∀ i : Fin 3, FreeAlgebra.ι K i ∈ lieColour K 3 1 := fun i =>
    mem_lieColour (LieSubalgebra.subset_lieSpan (Set.mem_range_self i))
      (FreeAlgebra.ι_mem_gradedPart_one i)
  have e := h
  dsimp only at e
  simp only [placeHom_treeMap, placeHom_arrow_eq_treeMap, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← h01, ← h02, ← h12] at e
  have l01 : g01 ∈ lieColour K 3 d := hL _
  have l02 : g02 ∈ lieColour K 3 d := hL _
  have l12 : g12 ∈ lieColour K 3 d := hL _
  rw [lie_treeMap_treeMap l01 (hx 0), lie_treeMap_treeMap l01 (hx 1),
    lie_treeMap_treeMap (hx 0) l02, lie_treeMap_treeMap l02 (hx 1),
    lie_treeMap_treeMap (hx 0) l12, lie_treeMap_treeMap (hx 0) l12] at e
  have hz : ∀ p : FreeAlgebra K (Fin 3), KV.polyTupleDer (Pi.single 2 p) g01 = 0 := fun p => by
    rw [h01, ← comp_polyTupleDer (renameLetters K ![(0 : Fin 3), 1]) (b := 0) (fun i => by
      fin_cases i <;> simp [KV.polyTupleDer_ι, renameLetters]), map_zero, LinearMap.zero_apply,
      map_zero]
  simp [KV.polyTupleDer_ι, hz, Ring.lie_def] at e
  simp only [← map_add, ← map_sub] at e
  set ε : FreeAlgebra K (Fin 3) →ₐ[K] FreeAlgebra K (Fin 2) :=
    FreeAlgebra.lift K ![FreeAlgebra.ι K 0, FreeAlgebra.ι K 1, 0] with hε
  have he01 : ε g01 = g := by
    have : ε.comp (renameLetters K ![(0 : Fin 3), 1]) = AlgHom.id K _ :=
      FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [hε, renameLetters])
    exact DFunLike.congr_fun this g
  have he02 : ε g02 = 0 := by
    have : ε.comp (renameLetters K ![(0 : Fin 3), 2]) =
        FreeAlgebra.lift K (Pi.single 0 (FreeAlgebra.ι K (0 : Fin 2))) :=
      FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [hε, renameLetters])
    exact (DFunLike.congr_fun this g).trans (lift_single_eq_zero hd hl hg 0 _)
  have he12 : ε g12 = 0 := by
    have : ε.comp (renameLetters K ![(1 : Fin 3), 2]) =
        FreeAlgebra.lift K (Pi.single 0 (FreeAlgebra.ι K (1 : Fin 2))) :=
      FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [hε, renameLetters])
    exact (DFunLike.congr_fun this g).trans (lift_single_eq_zero hd hl hg 0 _)
  have hD2 : ∀ (p : FreeAlgebra K (Fin 3)) (q : FreeAlgebra K (Fin 3)),
      ε (KV.polyTupleDer (Pi.single 2 p) q) = 0 := fun p q => by
    rw [comp_polyTupleDer ε (b' := 0) (fun i => by
      fin_cases i <;> simp [KV.polyTupleDer_ι, hε]), map_zero, LinearMap.zero_apply]
  have hD1 : ∀ q : FreeAlgebra K (Fin 3),
      ε (KV.polyTupleDer (Pi.single 1 (FreeAlgebra.ι K 0)) q) =
        KV.polyTupleDer (Pi.single 1 (FreeAlgebra.ι K 0)) (ε q) := fun q =>
    comp_polyTupleDer ε (fun i => by fin_cases i <;> simp [KV.polyTupleDer_ι, hε]) q
  obtain ⟨F, hF, hF0, hεF⟩ : ∃ F : FreeAlgebra K (Fin 3), treeMap K (2 : Fin 3) F = 0 ∧
      F ∈ gradedPart K (Fin 3) (d + 1) ∧
      ε F = FreeAlgebra.ι K 1 * g - g * FreeAlgebra.ι K 1 := by
    have hG : ∀ f : Fin 2 → Fin 3, renameLetters K f g ∈ gradedPart K (Fin 3) d :=
      fun f => renameLetters_mem_gradedPart f hg
    have hD : ∀ (i j : Fin 3) {q : FreeAlgebra K (Fin 3)}, q ∈ gradedPart K (Fin 3) d →
        KV.polyTupleDer (Pi.single j (FreeAlgebra.ι K i)) q ∈ gradedPart K (Fin 3) (d + 1) :=
      fun i j q hq => add_comm 1 d ▸ KV.polyTupleDer_mem_gradedPart (fun x => by
        rcases eq_or_ne x j with rfl | hx
        · rw [Pi.single_eq_same]; exact FreeAlgebra.ι_mem_gradedPart_one i
        · rw [Pi.single_eq_of_ne hx]; exact zero_mem _) hq
    have hl' : ∀ (i : Fin 3) {q : FreeAlgebra K (Fin 3)}, q ∈ gradedPart K (Fin 3) d →
        FreeAlgebra.ι K i * q ∈ gradedPart K (Fin 3) (d + 1) := fun i q hq =>
      add_comm 1 d ▸ SetLike.mul_mem_graded (FreeAlgebra.ι_mem_gradedPart_one i) hq
    have hr' : ∀ (i : Fin 3) {q : FreeAlgebra K (Fin 3)}, q ∈ gradedPart K (Fin 3) d →
        q * FreeAlgebra.ι K i ∈ gradedPart K (Fin 3) (d + 1) := fun i q hq =>
      SetLike.mul_mem_graded hq (FreeAlgebra.ι_mem_gradedPart_one i)
    refine ⟨_, e, ?_, ?_⟩
    · simp only [h01, h02, h12]
      repeat' first
        | exact hl' _ (hG _) | exact hr' _ (hG _) | exact hD _ _ (hG _)
        | apply sub_mem | apply add_mem
    · simp only [map_add, map_sub, map_mul, hD1, hD2, he01, he02, he12, map_zero,
        mul_zero, zero_mul, sub_zero, add_zero]
      simp [hε]
  have h0 : (FreeAlgebra.basisFreeMonoid K (Fin 3)).repr F 1 = 0 :=
    FreeAlgebra.repr_eq_zero_of_mem_gradedPart hF0 (by simp)
  have hF2 : F = 0 := by
    simpa using ArrowAlgebra.eq_zero_of_sum_treeMap_add_wheelMap_eq_zero
      (a := Pi.single 2 F) (fun j => by
        rcases eq_or_ne j 2 with rfl | hj
        · rwa [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hj])
      (f := 0) (by simp) (by simp [Fin.sum_univ_three, hF]) 2
  rw [hF2, map_zero, eq_comm, sub_eq_zero] at hεF
  exact eq_zero_of_commute_ι hd hl hg hεF

end StrandWords

end WFoamB
