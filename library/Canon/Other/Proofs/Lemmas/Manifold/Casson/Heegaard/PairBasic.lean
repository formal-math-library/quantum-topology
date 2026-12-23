import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionExample
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Basic properties of splitting pairs

The irreducible representations of both handlebodies of a splitting pair lie in those of the
surface and meet in a compact set; if they do not meet, the intersection number of the trivial
isotopy is zero. Stabilisation and regluing along the twist about `[a₀, b₀]` give splitting pairs.

## Main results

* `Canon.CassonHeegaard.IsSplittingPair.isCompact_inter`
* `Canon.CassonHeegaard.IsSplittingPair.hasIntersectionNumber_id_zero`
* `Canon.CassonHeegaard.IsSplittingPair.stabilise`, `Canon.CassonHeegaard.det_stabilise`
* `Canon.CassonHeegaard.IsSplittingPair.twistRight`
-/

noncomputable section

open Matrix Set
open scoped commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

namespace IsSplittingPair

variable (h : IsSplittingPair wU wV)
include h

/-- The words of the first handlebody generate its group. -/
theorem closure_range_left : Subgroup.closure (range wU) = ⊤ := by
  rw [← FreeGroup.range_lift_eq_closure, MonoidHom.range_eq_top]
  exact h.surjective_left

/-- The words of the second handlebody generate its group. -/
theorem closure_range_right : Subgroup.closure (range wV) = ⊤ := by
  rw [← FreeGroup.range_lift_eq_closure, MonoidHom.range_eq_top]
  exact h.surjective_right

/-- The representations of the first handlebody restrict to irreducible ones of the surface. -/
theorem handlebodyImage_left_subset : handlebodyImage wU ⊆ surfaceRepresentations g :=
  handlebodyImage_subset_surfaceRepresentations h.closure_range_left h.relator_left

/-- The representations of the second handlebody restrict to irreducible ones of the surface. -/
theorem handlebodyImage_right_subset : handlebodyImage wV ⊆ surfaceRepresentations g :=
  handlebodyImage_subset_surfaceRepresentations h.closure_range_right h.relator_right

/-- The images of the two handlebodies meet in a compact set. -/
theorem isCompact_inter : IsCompact (handlebodyImage wU ∩ handlebodyImage wV) :=
  isCompact_inter_handlebodyImage h.closure_range_left h.closure_range_right h.isUnit_det

/-- If the two images are disjoint, the trivial isotopy has intersection number zero. -/
theorem hasIntersectionNumber_id_zero (hd : Disjoint (handlebodyImage wU) (handlebodyImage wV)) :
    HasIntersectionNumber wU wV (fun _ => id) 0 :=
  ⟨h.isUnit_det.ne_zero, QuaternionExample.isEquivariantIsotopy_id g,
    ⟨h.handlebodyImage_left_subset, h.handlebodyImage_right_subset⟩, ∅, fun _ => 0, by simp,
    fun u v hu hv e => absurd (⟨v, hv, e.symm⟩ : restriction wU u ∈ handlebodyImage wV)
      (disjoint_left.1 hd ⟨u, hu, rfl⟩),
    by simp⟩

end IsSplittingPair

/-- A tuple of at most one member is reducible. -/
theorem not_isIrreducibleTuple_of_le_one (hg : g ≤ 1) (u : SUTwoTuple (Fin g)) :
    ¬ IsIrreducibleTuple u := by
  rw [isIrreducibleTuple_iff]
  rintro ⟨i, j, hij⟩
  exact hij (by rw [Fin.ext (show (i : ℕ) = j by omega)])

/-! ### Regluing by the twist -/

/-- The commutator of the reglued words of a handle is the old one. -/
theorem commutator_twistRight (k : ℤ) (w : Fin g × Fin 2 → FreeGroup (Fin g)) (i : Fin g) :
    ⁅twistRight k w (i, 0), twistRight k w (i, 1)⁆ = ⁅w (i, 0), w (i, 1)⁆ := by
  unfold twistRight
  split_ifs with hi
  · generalize hc : ⁅w (i, 0), w (i, 1)⁆ = c
    rw [commutatorElement_def] at hc ⊢
    calc _ = c ^ k * (w (i, 0) * w (i, 1) * (w (i, 0))⁻¹ * (w (i, 1))⁻¹) * c ^ (-k) := by group
      _ = c := by rw [hc]; group
  · rfl

/-- Regluing by the twist keeps the relator of the surface. -/
theorem lift_twistRight_orientableWord (k : ℤ) (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    FreeGroup.lift (twistRight k w) (SurfaceWord.orientableWord g) =
      FreeGroup.lift w (SurfaceWord.orientableWord g) := by
  simp [SurfaceWord.orientableWord, map_list_prod, Function.comp_def, map_commutatorElement,
    commutator_twistRight]

/-- Regluing by the twist keeps the words generating. -/
theorem surjective_lift_twistRight (k : ℤ) {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : Function.Surjective (FreeGroup.lift w)) :
    Function.Surjective (FreeGroup.lift (twistRight k w)) := by
  rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure] at hw ⊢
  rw [eq_top_iff, ← hw, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  set S := Subgroup.closure (range (twistRight k w))
  have hmem : ∀ x, twistRight k w x ∈ S := fun x => Subgroup.subset_closure (mem_range_self x)
  by_cases hj : (j.1 : ℕ) = 0
  · have hc : ⁅w (j.1, 0), w (j.1, 1)⁆ ∈ S := by
      rw [← commutator_twistRight k, commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem (hmem _) (hmem _)) (inv_mem (hmem _))) (inv_mem (hmem _))
    have := mul_mem (mul_mem (zpow_mem hc (-k)) (hmem j)) (zpow_mem hc k)
    simpa [twistRight, hj, mul_assoc] using this
  · simpa [twistRight, hj] using hmem j

/-- Regluing by the twist keeps the exponent sums. -/
theorem exponentSum_twistRight (k : ℤ) (w : Fin g × Fin 2 → FreeGroup (Fin g)) (l : Fin g)
    (j : Fin g × Fin 2) : exponentSum l (twistRight k w j) = exponentSum l (w j) := by
  unfold twistRight
  split_ifs with hj
  · rw [exponentSum_mul, exponentSum_mul, _root_.zpow_neg, exponentSum_inv]
    ring
  · rfl

/-- Regluing by the twist keeps the matrix of homology. -/
theorem homologyMatrix_twistRight (k : ℤ) (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    homologyMatrix wU (twistRight k wV) = homologyMatrix wU wV := by
  ext r c
  simp [homologyMatrix, exponentSum_twistRight]

/-- Regluing by the twist about `[a₀, b₀]` gives a splitting pair. -/
theorem IsSplittingPair.twistRight (h : IsSplittingPair wU wV) (k : ℤ) :
    IsSplittingPair wU (twistRight k wV) where
  relator_left := h.relator_left
  relator_right := (lift_twistRight_orientableWord k wV).trans h.relator_right
  surjective_left := h.surjective_left
  surjective_right := surjective_lift_twistRight k h.surjective_right
  isUnit_det := by rw [homologyMatrix_twistRight]; exact h.isUnit_det

/-! ### Stabilisation -/

@[simp]
theorem stabiliseLeft_castSucc (w : Fin g × Fin 2 → FreeGroup (Fin g)) (i : Fin g) (s : Fin 2) :
    stabiliseLeft w (i.castSucc, s) = FreeGroup.map Fin.castSucc (w (i, s)) := by
  simp [stabiliseLeft]

@[simp]
theorem stabiliseLeft_last (w : Fin g × Fin 2 → FreeGroup (Fin g)) (s : Fin 2) :
    stabiliseLeft w (Fin.last g, s) = ![FreeGroup.of (Fin.last g), 1] s := by
  simp [stabiliseLeft]

@[simp]
theorem stabiliseRight_castSucc (w : Fin g × Fin 2 → FreeGroup (Fin g)) (i : Fin g) (s : Fin 2) :
    stabiliseRight w (i.castSucc, s) = FreeGroup.map Fin.castSucc (w (i, s)) := by
  simp [stabiliseRight]

@[simp]
theorem stabiliseRight_last (w : Fin g × Fin 2 → FreeGroup (Fin g)) (s : Fin 2) :
    stabiliseRight w (Fin.last g, s) = ![1, FreeGroup.of (Fin.last g)] s := by
  simp [stabiliseRight]

/-- The relator in genus `g + 1` is that of genus `g` times the last commutator. -/
theorem orientableWord_succ_last (g : ℕ) :
    SurfaceWord.orientableWord (g + 1) =
      FreeGroup.map (fun j : Fin g × Fin 2 => (j.1.castSucc, j.2)) (SurfaceWord.orientableWord g) *
        ⁅FreeGroup.of (Fin.last g, (0 : Fin 2)), FreeGroup.of (Fin.last g, (1 : Fin 2))⁆ := by
  rw [SurfaceWord.orientableWord, List.ofFn_succ', List.prod_concat]
  simp [SurfaceWord.orientableWord, map_list_prod, Function.comp_def, map_commutatorElement]

/-- Words agreeing with `w` on the old generators evaluate old words as `w` does. -/
theorem lift_map_castSucc {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    {w' : Fin (g + 1) × Fin 2 → FreeGroup (Fin (g + 1))}
    (hw : ∀ i s, w' (i.castSucc, s) = FreeGroup.map Fin.castSucc (w (i, s)))
    (x : FreeGroup (Fin g × Fin 2)) :
    FreeGroup.lift w' (FreeGroup.map (fun j => (j.1.castSucc, j.2)) x) =
      FreeGroup.map Fin.castSucc (FreeGroup.lift w x) :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((FreeGroup.lift w').comp (FreeGroup.map fun j : Fin g × Fin 2 => (j.1.castSucc, j.2)))
    ((FreeGroup.map Fin.castSucc).comp (FreeGroup.lift w)) fun j => by simp [hw]) x

/-- Extending by one generator and one trivial word keeps the relator and generation. -/
theorem relator_and_surjective_of_extension {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    {w' : Fin (g + 1) × Fin 2 → FreeGroup (Fin (g + 1))}
    (hw : ∀ i s, w' (i.castSucc, s) = FreeGroup.map Fin.castSucc (w (i, s))) (s : Fin 2)
    (hs : w' (Fin.last g, s) = FreeGroup.of (Fin.last g)) (hs' : w' (Fin.last g, 1 - s) = 1)
    (hrel : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1)
    (hsurj : Function.Surjective (FreeGroup.lift w)) :
    FreeGroup.lift w' (SurfaceWord.orientableWord (g + 1)) = 1 ∧
      Function.Surjective (FreeGroup.lift w') := by
  constructor
  · rw [orientableWord_succ_last, map_mul, lift_map_castSucc hw, hrel, map_one, one_mul,
      map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    fin_cases s
    · simp_all
    · simp_all
  · rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact ⟨FreeGroup.of (Fin.last g, s), by simp [hs]⟩
    | cast i =>
      obtain ⟨x, hx⟩ := hsurj (FreeGroup.of i)
      exact ⟨FreeGroup.map (fun j => (j.1.castSucc, j.2)) x, by simp [lift_map_castSucc hw, hx]⟩

/-- The exponent sums of the old generators in a word on the old generators. -/
theorem exponentSum_map_castSucc (k : Fin g) (x : FreeGroup (Fin g)) :
    exponentSum k.castSucc (FreeGroup.map Fin.castSucc x) = exponentSum k x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [exponentSum]
  | of i => simp [exponentSum_of, Fin.castSucc_inj]
  | inv_of i _ => simp [exponentSum_inv, exponentSum_of, Fin.castSucc_inj]
  | mul a b ha hb => simp [exponentSum_mul, ha, hb]

/-- The new generator does not occur in a word on the old generators. -/
theorem exponentSum_last_map_castSucc (x : FreeGroup (Fin g)) :
    exponentSum (Fin.last g) (FreeGroup.map Fin.castSucc x) = 0 := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [exponentSum]
  | of i => simp [exponentSum_of, (Fin.castSucc_lt_last i).ne]
  | inv_of i _ => simp [exponentSum_inv, exponentSum_of, (Fin.castSucc_lt_last i).ne]
  | mul a b ha hb => simp [exponentSum_mul, ha, hb]

/-- Stabilisation multiplies the determinant of the matrix of homology by `(-1) ^ g`. -/
theorem det_stabilise (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    (homologyMatrix (stabiliseLeft wU) (stabiliseRight wV)).det =
      (-1) ^ g * (homologyMatrix wU wV).det := by
  set e : Fin g × Fin 2 ≃ Fin (g * 2) := finProdFinEquiv
  set e' : Fin (g + 1) × Fin 2 ≃ Fin (g * 2 + 1 + 1) :=
    finProdFinEquiv.trans (finCongr (by omega))
  set M := (homologyMatrix wU wV).submatrix e.symm e.symm with hM
  set N := (homologyMatrix (stabiliseLeft wU) (stabiliseRight wV)).submatrix e'.symm e'.symm
    with hN
  have hb : ∀ r : Fin (g * 2), 2 * ((e.symm r).1 : ℕ) + (e.symm r).2 = r := fun r => by
    simp [e, finProdFinEquiv]; omega
  have hb' : ∀ r, 2 * ((e'.symm r).1 : ℕ) + (e'.symm r).2 = r := fun r => by
    simp [e', finProdFinEquiv]; omega
  have hl : ∀ (r : Fin (g * 2 + 1 + 1)) (k : Fin (g + 1)), (r : ℕ) = k →
      ∀ c, N r c = exponentSum k (stabiliseLeft wU (e'.symm c)) := fun r k hr c => by
    have := hb' r
    simp only [hN, submatrix_apply, homologyMatrix, Matrix.of_apply]
    rw [dif_pos (by omega)]
    exact congrArg (fun q => exponentSum q _) (Fin.ext (by simp only; omega))
  have hr : ∀ (r : Fin (g * 2 + 1 + 1)) (k : Fin (g + 1)), (r : ℕ) = g + 1 + k →
      ∀ c, N r c = exponentSum k (stabiliseRight wV (e'.symm c)) := fun r k hr c => by
    have := hb' r
    simp only [hN, submatrix_apply, homologyMatrix, Matrix.of_apply]
    rw [dif_neg (by omega)]
    exact congrArg (fun q => exponentSum q _) (Fin.ext (by simp only; omega))
  have hold : ∀ c : Fin (g * 2), e'.symm c.castSucc.castSucc =
      ((e.symm c).1.castSucc, (e.symm c).2) := fun c => by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [e, e', finProdFinEquiv]
  have hnew : e'.symm (Fin.last (g * 2)).castSucc = (Fin.last g, 0) ∧
      e'.symm (Fin.last (g * 2 + 1)) = (Fin.last g, 1) := by
    refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
      simp [e', finProdFinEquiv] <;> omega
  have hbot : ∀ c, c ≠ Fin.last _ → N (Fin.last _) c = 0 := fun c hc => by
    rw [hr _ (Fin.last g) (by simp; omega)]
    induction c using Fin.lastCases with
    | last => exact absurd rfl hc
    | cast c =>
      induction c using Fin.lastCases with
      | last => simp [hnew.1, exponentSum]
      | cast c => simp [hold, exponentSum_last_map_castSucc]
  have hcorner : N (Fin.last _) (Fin.last _) = 1 := by
    rw [hr _ (Fin.last g) (by simp; omega)]
    simp [hnew.2, exponentSum_of]
  set A := N.submatrix Fin.castSucc Fin.castSucc with hA
  set p : Fin (g * 2 + 1) := ⟨g, by omega⟩
  have hmid : ∀ c, c ≠ Fin.last _ → A p c = 0 := fun c hc => by
    rw [hA, submatrix_apply, hl _ (Fin.last g) (by simp [p])]
    induction c using Fin.lastCases with
    | last => exact absurd rfl hc
    | cast c => simp [hold, exponentSum_last_map_castSucc]
  have hmid' : A p (Fin.last _) = 1 := by
    rw [hA, submatrix_apply, hl _ (Fin.last g) (by simp [p])]
    simp [hnew.1, exponentSum_of]
  have hminor : A.submatrix p.succAbove Fin.castSucc = M := by
    ext r c
    have := hb r
    rw [submatrix_apply, hA, submatrix_apply, hM, submatrix_apply]
    rcases lt_or_ge (r : ℕ) g with hlt | hge
    · rw [hl _ (⟨r, hlt⟩ : Fin g).castSucc (by simp [Fin.succAbove, p, Fin.lt_def, hlt]), hold,
        stabiliseLeft_castSucc, exponentSum_map_castSucc]
      simp only [homologyMatrix, Matrix.of_apply]
      rw [dif_pos (by omega)]
      exact congrArg (fun q => exponentSum q _) (Fin.ext (by simp only; omega))
    · rw [hr _ (⟨r - g, by omega⟩ : Fin g).castSucc
        (by simp [Fin.succAbove, p, Fin.lt_def, not_lt.2 hge]; omega), hold,
        stabiliseRight_castSucc, exponentSum_map_castSucc]
      simp only [homologyMatrix, Matrix.of_apply]
      rw [dif_neg (by omega)]
      exact congrArg (fun q => exponentSum q _) (Fin.ext (by simp only; omega))
  have hdetN : N.det = A.det := by
    rw [det_succ_row N (Fin.last _), Finset.sum_eq_single (Fin.last _)
      (fun c _ hc => by simp [hbot c hc]) (by simp), hcorner]
    simp [hA, Fin.succAbove_last]
  have hdetA : A.det = (-1) ^ g * M.det := by
    rw [det_succ_row A p, Finset.sum_eq_single (Fin.last _)
      (fun c _ hc => by simp [hmid c hc]) (by simp), hmid', Fin.succAbove_last, hminor]
    simp [p, pow_add, pow_mul']
  rw [hN, det_submatrix_equiv_self] at hdetN
  rw [hdetN, hdetA, hM, det_submatrix_equiv_self]

/-- A stabilisation of a splitting pair is a splitting pair. -/
theorem IsSplittingPair.stabilise (h : IsSplittingPair wU wV) :
    IsSplittingPair (stabiliseLeft wU) (stabiliseRight wV) := by
  have hU := relator_and_surjective_of_extension (w' := stabiliseLeft wU)
    (fun i s => stabiliseLeft_castSucc wU i s) 0 (by simp) (by simp) h.relator_left
    h.surjective_left
  have hV := relator_and_surjective_of_extension (w' := stabiliseRight wV)
    (fun i s => stabiliseRight_castSucc wV i s) 1 (by simp) (by simp) h.relator_right
    h.surjective_right
  refine ⟨hU.1, hV.1, hU.2, hV.2, ?_⟩
  rw [det_stabilise]
  exact ((isUnit_one.neg).pow g).mul h.isUnit_det

end Canon.CassonHeegaard

end
