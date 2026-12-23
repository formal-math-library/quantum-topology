import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Relative latching parts of a bisimplicial set

For a monomorphism `i : A ⟶ B` of simplicial objects in simplicial sets which is levelwise a weak
equivalence, the union in `B_m` of `A_m` and the images of some of the degeneracies includes by a
weak equivalence: trivial cofibrations are Reedy trivial cofibrations.

## Main results

* `Canon.isWeakEquivalence_latchingPart`
-/

open CategoryTheory Simplicial Opposite

namespace Canon

/-- The degeneracy `σ j` out of `⦋m⦌`, `j < m`. -/
def degeneracyAt : ∀ {m : ℕ}, Fin m → ((⦋m⦌ : SimplexCategory) ⟶ ⦋m - 1⦌)
  | _ + 1, j => SimplexCategory.σ j

/-- The degeneracies `σ j` and `σ k` reindexed commute past each other. -/
theorem exists_σ_comp {m : ℕ} (j : Fin (m + 2)) (k : Fin (m + 1)) :
    ∃ θ : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋m⦌,
      SimplexCategory.σ j ≫ SimplexCategory.σ k = SimplexCategory.σ (j.succAbove k) ≫ θ := by
  refine SimplexCategory.eq_σ_comp_of_not_injective' _ _ ?_
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  ext
  simp [SimplexCategory.σ, Fin.predAbove, Fin.succAbove, Fin.lt_def, Fin.dite_val, Fin.ite_val,
    Fin.val_pred]
  split_ifs <;> simp at * <;> omega

/-- Some face right inverse to `σ j` carries `σ` at `j.succAbove k` to a map through `σ k`. -/
theorem exists_δ_comp_σ {m : ℕ} (j : Fin (m + 2)) (k : Fin (m + 1)) :
    ∃ q : Fin (m + 3), SimplexCategory.δ q ≫ SimplexCategory.σ j = 𝟙 ⦋m + 1⦌ ∧
      ∃ θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋m + 1⦌,
        SimplexCategory.δ q ≫ SimplexCategory.σ (j.succAbove k) = SimplexCategory.σ k ≫ θ := by
  refine ⟨if k.castSucc < j then j.succ else j.castSucc, ?_, ?_⟩
  · split_ifs
    exacts [SimplexCategory.δ_comp_σ_succ, SimplexCategory.δ_comp_σ_self]
  refine SimplexCategory.eq_σ_comp_of_not_injective' _ _ ?_
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
  ext
  simp [SimplexCategory.σ, SimplexCategory.δ, Fin.predAbove, Fin.succAbove, Fin.lt_def,
    Fin.dite_val, Fin.ite_val, Fin.val_pred]
  split_ifs <;> simp at * <;> omega

variable {A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (i : A ⟶ B)

/-- The union in `B_m` of `A_m` and the images of the degeneracies `σ j`, `j ∈ J`. -/
def latchingPart (m : ℕ) (J : Finset (Fin m)) : (B.obj (op ⦋m⦌)).Subcomplex :=
  SSet.Subcomplex.range (i.app (op ⦋m⦌)) ⊔
    J.sup fun j ↦ SSet.Subcomplex.range (B.map (degeneracyAt j).op)

/-- Membership in the union. -/
theorem mem_latchingPart_iff {m : ℕ} (J : Finset (Fin m)) {l : SimplexCategoryᵒᵖ}
    (z : (B.obj (op ⦋m⦌)).obj l) :
    z ∈ (latchingPart i m J).obj l ↔ (∃ x, (i.app (op ⦋m⦌)).app l x = z) ∨
      ∃ j ∈ J, ∃ c, (B.map (degeneracyAt j).op).app l c = z := by
  have h : ∀ s : Finset (Fin m),
      z ∈ (s.sup fun j ↦ SSet.Subcomplex.range (B.map (degeneracyAt j).op)).obj l ↔
        ∃ j ∈ s, ∃ c, (B.map (degeneracyAt j).op).app l c = z := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert]
      constructor
      · rintro (⟨c, hc⟩ | hz)
        · exact ⟨a, Finset.mem_insert_self a s, c, hc⟩
        · obtain ⟨j, hj, h⟩ := ih.1 hz
          exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
      · rintro ⟨j, hj, hc⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [Or.inl hc, Or.inr (ih.2 ⟨j, hj, hc⟩)]
  exact or_congr Iff.rfl (h J)

/-- A degeneracy pulls the union back to a union one level down. -/
theorem degeneracy_mem_latchingPart_iff {m : ℕ} (j : Fin (m + 1)) (J : Finset (Fin (m + 1)))
    (hj : j ∉ J) {l : SimplexCategoryᵒᵖ} (c : (B.obj (op ⦋m⦌)).obj l) :
    (B.map (SimplexCategory.σ j).op).app l c ∈ (latchingPart i (m + 1) J).obj l ↔
      c ∈ (latchingPart i m (Finset.univ.filter fun k ↦ j.succAbove k ∈ J)).obj l := by
  have hB : ∀ {a b d : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ d) (z : (B.obj (op d)).obj l),
      (B.map θ.op).app l ((B.map η.op).app l z) = (B.map (θ ≫ η).op).app l z := fun θ η z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp η.op θ.op) l) z).symm
  have hi : ∀ {a b : SimplexCategory} (θ : a ⟶ b) (x : (A.obj (op b)).obj l),
      (B.map θ.op).app l ((i.app (op b)).app l x) = (i.app (op a)).app l ((A.map θ.op).app l x) :=
    fun θ x ↦ (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality θ.op) l) x).symm
  have hid : ∀ {a : SimplexCategory} (z : (B.obj (op a)).obj l),
      (B.map (𝟙 a).op).app l z = z := fun {a} z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id (op a)) l) z
  rw [mem_latchingPart_iff, mem_latchingPart_iff]
  constructor
  · rintro (⟨x, hx⟩ | ⟨p, hp, c', hc'⟩)
    · refine Or.inl ⟨(A.map (SimplexCategory.δ j.castSucc).op).app l x, ?_⟩
      rw [← hi, hx, hB, SimplexCategory.δ_comp_σ_self, hid]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show p ≠ j from fun e ↦ hj (e ▸ hp))
      cases m with
      | zero => exact k.elim0
      | succ m =>
        obtain ⟨q, hq, θ, hθ⟩ := exists_δ_comp_σ j k
        refine Or.inr ⟨k, by simpa using hp, (B.map θ.op).app l c', ?_⟩
        change (B.map (SimplexCategory.σ k).op).app l _ = c
        rw [hB, ← hθ, ← hB]
        exact (congrArg ((B.map (SimplexCategory.δ q).op).app l) hc').trans
          (by rw [hB, hq, hid])
  · rintro (⟨x, rfl⟩ | ⟨k, hk, e, rfl⟩)
    · exact Or.inl ⟨_, (hi _ x).symm⟩
    · cases m with
      | zero => exact k.elim0
      | succ m =>
        obtain ⟨θ, hθ⟩ := exists_σ_comp j k
        refine Or.inr ⟨j.succAbove k, (Finset.mem_filter.1 hk).2, (B.map θ.op).app l e, ?_⟩
        change (B.map (SimplexCategory.σ _).op).app l _ = _
        rw [hB, ← hθ]
        exact (hB (SimplexCategory.σ j) (SimplexCategory.σ k) e).symm

/-- For a levelwise trivial cofibration the union includes by a weak equivalence. -/
theorem isWeakEquivalence_latchingPart [∀ a, Mono (i.app a)]
    (hi : ∀ a, IsWeakEquivalence (i.app a)) :
    ∀ (m : ℕ) (J : Finset (Fin m)), IsWeakEquivalence (latchingPart i m J).ι := by
  intro m
  induction m with
  | zero =>
    intro J
    rw [show latchingPart i 0 J = SSet.Subcomplex.range (i.app (op ⦋0⦌)) by
      rw [latchingPart, Subsingleton.elim J ∅, Finset.sup_empty, sup_bot_eq]]
    exact (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
      (SSet.Subcomplex.toRange (i.app _)))).1 ((SSet.Subcomplex.toRange_ι _).symm ▸ hi _)
  | succ m ih =>
    classical
    intro J
    induction J using Finset.induction_on with
    | empty =>
      rw [show latchingPart i (m + 1) ∅ = SSet.Subcomplex.range (i.app (op ⦋m + 1⦌)) by
        rw [latchingPart, Finset.sup_empty, sup_bot_eq]]
      exact (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
        (SSet.Subcomplex.toRange (i.app _)))).1 ((SSet.Subcomplex.toRange_ι _).symm ▸ hi _)
    | insert j J hj hJ =>
      let f := B.map (SimplexCategory.σ j).op
      have : Mono f := by
        refine (SplitMono.mk (B.map (SimplexCategory.δ j.castSucc).op) ?_).mono
        rw [← B.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, B.map_id]
      let S := latchingPart i (m + 1) J
      let T := SSet.Subcomplex.range f
      let J' := Finset.univ.filter fun k ↦ j.succAbove k ∈ J
      let q : (latchingPart i m J').toSSet ⟶ (S ⊓ T : (B.obj _).Subcomplex).toSSet :=
        SSet.Subcomplex.lift ((latchingPart i m J').ι ≫ f) (by
          rintro l _ ⟨⟨c, hc⟩, rfl⟩
          exact ⟨(degeneracy_mem_latchingPart_iff i j J hj c).2 hc, c, rfl⟩)
      have hq : q ≫ SSet.Subcomplex.homOfLE (inf_le_right : S ⊓ T ≤ T) =
          (latchingPart i m J').ι ≫ SSet.Subcomplex.toRange f := rfl
      have hinj : ∀ l, Function.Injective (f.app l) := fun l ↦
        (mono_iff_injective _).1 inferInstance
      have : IsIso q := by
        have : ∀ l, IsIso (q.app l) := fun l ↦ (isIso_iff_bijective _).2
          ⟨fun c c' h ↦ Subtype.ext (hinj l (congrArg Subtype.val h)), fun z ↦ by
            obtain ⟨hz, c, hc⟩ := z.2
            exact ⟨⟨c, (degeneracy_mem_latchingPart_iff i j J hj c).1
              (show f.app l c ∈ S.obj l from hc ▸ hz)⟩, Subtype.ext hc⟩⟩
        exact NatIso.isIso_of_isIso_app _
      have hT : IsWeakEquivalence (SSet.Subcomplex.homOfLE (inf_le_right : S ⊓ T ≤ T)) :=
        (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso q)).1
          (hq.symm ▸ (ih J').comp (IsWeakEquivalence.of_isIso _))
      have h₁ := IsWeakEquivalence.of_isPushout
        (show SSet.Subcomplex.BicartSq (S ⊓ T) S T (S ⊔ T) from ⟨rfl, rfl⟩).isPushout hT
      rw [show latchingPart i (m + 1) (insert j J) = S ⊔ T by
        simp only [S, latchingPart, Finset.sup_insert]
        rw [sup_assoc]
        exact congrArg _ (sup_comm _ _)]
      exact (IsWeakEquivalence.comp_iff_right h₁).1 hJ

end Canon
