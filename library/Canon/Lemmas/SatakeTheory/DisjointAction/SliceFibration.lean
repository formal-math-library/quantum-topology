import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Basic
import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.Lifting

/-!
# Simplices under an edge of an inner fibration

Let `p : C ⟶ D` be an inner fibration and `f : c₁ ⟶ c₂` an edge of `C`.  The map
`C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}`, which is a trivial fibration exactly when `f` is
coCartesian, is always a left fibration: the two missing faces are filled by inner horns.

See more: Lurie, *Higher topos theory*, Proposition 2.1.2.1.

## Main results

* `SatakeTheory.DisjointAction.exists_simplex_of_faces`: fillers of horns from their faces.
* `SatakeTheory.DisjointAction.leftFibrations_sliceMap`: the map is a left fibration.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet FoundationalLemmas.CoCartesianSlice

noncomputable section

namespace SatakeTheory.DisjointAction

variable {C D : SSet.{u}} {p : C ⟶ D}

/-- Compatible faces over a simplex are those of a simplex over it if horns with these faces have
fillers. -/
theorem exists_simplex_of_faces {m : ℕ} {i : Fin (m + 3)} (F : Fin (m + 3) → C _⦋m + 1⦌)
    (T : D _⦋m + 2⦌)
    (hF : ∀ j k (_ : j ≠ i) (_ : k ≠ i) (h : j < k), C.δ (k.pred (Fin.ne_zero_of_lt h)) (F j) =
      C.δ (j.castPred (Fin.ne_last_of_lt h)) (F k))
    (hT : ∀ j, j ≠ i → p.app _ (F j) = D.δ j T)
    (fill : ∀ σ₀ : (Λ[m + 2, i] : SSet.{u}) ⟶ C,
      σ₀ ≫ p = Λ[m + 2, i].ι ≫ SSet.yonedaEquiv.symm T →
      (∀ j (hj : j ≠ i), horn.ι i j hj ≫ σ₀ = SSet.yonedaEquiv.symm (F j)) →
      ∃ σ : Δ[m + 2] ⟶ C, Λ[m + 2, i].ι ≫ σ = σ₀ ∧ σ ≫ p = SSet.yonedaEquiv.symm T) :
    ∃ σ : C _⦋m + 2⦌, (∀ j, j ≠ i → C.δ j σ = F j) ∧ p.app _ σ = T := by
  have hc : horn.IsCompatible (i := i) fun j _ => SSet.yonedaEquiv.symm (F j) :=
    fun j k hj hk h => SSet.yonedaEquiv.injective (by
      simpa only [InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using hF j k hj hk h)
  obtain ⟨σ₀, h₀⟩ := hc.exists_desc
  obtain ⟨σ, hσ, hσp⟩ := fill σ₀ (horn.hom_ext' fun j hj => SSet.yonedaEquiv.injective (by
    rw [← Category.assoc, h₀, horn.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hT j hj])) h₀
  refine ⟨SSet.yonedaEquiv σ, fun j hj => ?_, ?_⟩
  · rw [← InfinityCat.yonedaEquiv_δ_comp, ← horn.ι_ι i j hj, Category.assoc, hσ, h₀ j hj,
      Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, hσp, Equiv.apply_symm_apply]

/-- Compatible faces of an inner horn over a simplex are those of a simplex over it. -/
theorem exists_simplex_of_inner_faces [InnerFibration p] {m : ℕ} {i : Fin (m + 3)} (h₀ : 0 < i)
    (h₁ : i < Fin.last _) (F : Fin (m + 3) → C _⦋m + 1⦌) (T : D _⦋m + 2⦌)
    (hF : ∀ j k (_ : j ≠ i) (_ : k ≠ i) (h : j < k), C.δ (k.pred (Fin.ne_zero_of_lt h)) (F j) =
      C.δ (j.castPred (Fin.ne_last_of_lt h)) (F k))
    (hT : ∀ j, j ≠ i → p.app _ (F j) = D.δ j T) :
    ∃ σ : C _⦋m + 2⦌, (∀ j, j ≠ i → C.δ j σ = F j) ∧ p.app _ σ = T :=
  exists_simplex_of_faces F T hF hT fun σ₀ hσ₀ _ => by
    have := mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions.{u} h₀ h₁)
    have sq : CommSq σ₀ Λ[m + 2, i].ι p (SSet.yonedaEquiv.symm T) := ⟨hσ₀⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

variable {f : C _⦋1⦌}

/-- The first edge of a face opposite to a later vertex is the first edge. -/
theorem firstEdge_δ {n : ℕ} (j : Fin (n + 2)) :
    firstEdge n ≫ SimplexCategory.δ (j.succ.succ : Fin (n + 4)) = firstEdge (n + 1) := by
  rw [← extend₁_δ]
  exact firstEdge_extend₁ (SimplexCategory.δ j)

/-- **The map of slices of an inner fibration is a left fibration.** -/
theorem leftFibrations_sliceMap [InnerFibration p] : leftFibrations (sliceMap p f) := by
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  constructor
  intro u v sq
  let a := (pullback.fst (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)
  let b := (pullback.snd (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)
  let A : C _⦋n + 2⦌ := leg₀ _ a
  let T : D _⦋n + 3⦌ := leg₁ _ b
  let η : ∀ j, j ≠ i → (SSet.sliceUnder (SSet.yonedaEquiv.symm f)).obj (op ⦋n⦌) :=
    fun j hj => SSet.yonedaEquiv (horn.ι i j hj ≫ u)
  have hη : ∀ j hj, (sliceMap p f).app _ (η j hj) =
      (pullback (vertexMap p f) (sourceMap p f)).δ j (SSet.yonedaEquiv v) := fun j hj => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, horn.ι_ι_assoc,
      InfinityCat.yonedaEquiv_δ_comp]
  let B : Fin (n + 2) → C _⦋n + 2⦌ := fun j => if hj : j = i then A else leg₁ _ (η j hj)
  have hB : ∀ j (hj : j ≠ i), B j = leg₁ _ (η j hj) := fun j hj => dif_neg hj
  have hBA : ∀ j, j ≠ i → C.δ j.succ A = C.δ 1 (B j) := fun j hj => by
    rw [hB j hj]
    refine Eq.trans ?_ (leg₀_fst_sliceMap (p := p) (η j hj))
    rw [hη]
    exact (leg₀_fst_δ j _).symm
  have hBT : ∀ j, j ≠ i → p.app _ (B j) = D.δ j.succ.succ T := fun j hj => by
    rw [hB j hj]
    refine (leg₁_snd_sliceMap (p := p) (η j hj)).symm.trans ?_
    rw [hη]
    exact leg₁_snd_δ j _
  have hBB : ∀ j k (_ : j ≠ i) (_ : k ≠ i) (h : j < k), C.δ k.succ (B j) =
      C.δ (j.succ.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.2
        (Fin.succ_lt_succ_iff.2 h)))) (B k) := by
    intro j k hj hk h
    obtain _ | n := n
    · exact absurd hk (by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
    obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
    have e : (SSet.sliceUnder (SSet.yonedaEquiv.symm f)).δ k (η j.castSucc hj) =
        (SSet.sliceUnder (SSet.yonedaEquiv.symm f)).δ j (η k.succ hk) := by
      have := horn.IsCompatible.of_hom u j.castSucc k.succ hj hk h
      rw [← InfinityCat.yonedaEquiv_δ_comp, ← InfinityCat.yonedaEquiv_δ_comp]
      exact congrArg SSet.yonedaEquiv this
    rw [hB _ hj, hB _ hk]
    have e' := congrArg (leg₁ (n := ⦋n⦌) (SSet.yonedaEquiv.symm f)) e
    rw [SimplicialObject.δ_def, SimplicialObject.δ_def, leg₁_map, leg₁_map, extend₁_δ,
      extend₁_δ] at e'
    exact e'
  have hAT : p.app _ A = D.δ 1 T := leg_condition (p := p) (f := f) (SSet.yonedaEquiv v)
  -- the face opposite to the first vertex
  obtain ⟨c, hc, hcT⟩ := exists_simplex_of_inner_faces (p := p) (i := i.succ)
    (Fin.succ_pos i) (Fin.succ_lt_succ_iff.2 hi)
    (Fin.cases (C.δ 0 A) fun j => C.δ 0 (B j)) (D.δ 0 T) (fun j k hj hk h => by
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
      have hk' : k ≠ i := fun e => hk (congrArg Fin.succ e)
      rw [Fin.pred_succ]
      induction j using Fin.cases with
      | zero =>
        change C.δ k (C.δ 0 A) = C.δ 0 (C.δ 0 (B k))
        refine (δ_comp_δ_apply (i := 0) (j := k) (Fin.zero_le _) A).symm.trans ?_
        rw [hBA k hk']
        exact (δ_comp_δ_self_apply (i := 0) (B k)).symm
      | succ j =>
        have hj' : j ≠ i := fun e => hj (congrArg Fin.succ e)
        change C.δ k (C.δ 0 (B j)) = C.δ _ (C.δ 0 (B k))
        refine (δ_comp_δ_apply (i := 0) (j := k) (Fin.zero_le _) (B j)).symm.trans ?_
        rw [hBB j k hj' hk' (Fin.succ_lt_succ_iff.1 h)]
        exact δ_comp_δ_apply (i := 0) (j := j.succ.castPred (Fin.ne_last_of_lt h))
          (Fin.zero_le _) (B k)) (fun j hj => by
      induction j using Fin.cases with
      | zero =>
        change p.app _ (C.δ 0 A) = D.δ 0 (D.δ 0 T)
        rw [δ_naturality_apply, hAT]
        exact (δ_comp_δ_self_apply (i := 0) T).symm
      | succ j =>
        change p.app _ (C.δ 0 (B j)) = D.δ j.succ (D.δ 0 T)
        rw [δ_naturality_apply, hBT j fun e => hj (congrArg Fin.succ e)]
        exact δ_comp_δ_apply (i := 0) (j := j.succ) (Fin.zero_le _) T)
  -- the simplex
  obtain ⟨σ, hσ, hσT⟩ := exists_simplex_of_inner_faces (p := p) (i := i.succ.succ)
    (Fin.succ_pos _) (Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 hi))
    (Fin.cases c (Fin.cases A B)) T (fun j k hj hk h => by
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
      rw [Fin.pred_succ]
      induction j using Fin.cases with
      | zero =>
        have := hc k fun e => hk (congrArg Fin.succ e)
        induction k using Fin.cases with
        | zero => exact this
        | succ k => exact this
      | succ j =>
        obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt (Fin.succ_lt_succ_iff.1 h))
        have hk' : k ≠ i := fun e => hk (congrArg (fun l => l.succ.succ) e)
        induction j using Fin.cases with
        | zero => exact hBA k hk'
        | succ j =>
          exact hBB j k (fun e => hj (congrArg (fun l => l.succ.succ) e)) hk'
            (Fin.succ_lt_succ_iff.1 (Fin.succ_lt_succ_iff.1 h))) (fun j hj => by
      induction j using Fin.cases with
      | zero => exact hcT
      | succ j =>
        induction j using Fin.cases with
        | zero => exact hAT
        | succ j => exact hBT j fun e => hj (congrArg (fun l => l.succ.succ) e))
  have hσB : ∀ j, j ≠ i → C.δ j.succ.succ σ = B j := fun j hj =>
    hσ _ fun e => hj (Fin.succ_injective _ (Fin.succ_injective _ e))
  have hσf : C.map (firstEdge (n + 1)).op σ = f := by
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← firstEdge_δ j, op_comp, Functor.map_comp_apply]
    refine (congrArg (C.map (firstEdge n).op) ((hσB j hj).trans (hB j hj))).trans ?_
    exact (map_firstEdge_leg₁ _ (η j hj)).trans (Equiv.apply_symm_apply _ _)
  let l := ofLeg₁ (n := ⦋n + 1⦌) _ σ (hσf.trans (Equiv.apply_symm_apply _ _).symm)
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm l, fac_left := horn.hom_ext' fun j hj =>
      SSet.yonedaEquiv.injective (leg₁_injective _ ?_),
             fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
  · rw [horn.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      SimplicialObject.δ_def, leg₁_map, leg₁_ofLeg₁, extend₁_δ]
    exact (hσB j hj).trans (hB j hj)
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine sliceMap_app_eq l _ ?_ (by rw [leg₁_ofLeg₁]; exact hσT)
    rw [leg₁_ofLeg₁]
    exact hσ (Fin.succ 0) fun e => Fin.succ_ne_zero i (Fin.succ_injective _ e).symm

end SatakeTheory.DisjointAction
