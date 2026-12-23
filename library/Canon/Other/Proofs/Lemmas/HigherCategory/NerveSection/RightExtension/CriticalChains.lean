import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.CornerFunctor

/-!
# Critical chains of a cut nerve

The chains whose vertices after the last one outside both pieces are all reached from it by units
are the images of the shapes of cuts. Chains of that shape meeting all the given part keep being
nondegenerate and are told apart by their images.

## Main results

* `Canon.IsReflectiveCut.Units.exists_map_eq`, `Canon.IsReflectiveCut.Units.map_mem_nonDegenerate`,
  `Canon.IsReflectiveCut.Units.map_mem_of_front`, `Canon.IsReflectiveCut.Units.map_injective`
-/

open CategoryTheory Simplicial Opposite

namespace Canon.IsReflectiveCut

open NerveReflection (IsReflection)
open CornerVertex

variable {E : Type} [SmallCategory E] {PL PR : E → Prop} {p k : ℕ}

/-- The inclusion of the first `p + 1` vertices. -/
def frontHom (hk : p ≤ k) : ⦋p⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.castLE (Nat.succ_le_succ hk), fun _ _ h ↦ h⟩

namespace Units

variable {σ : ComposableArrows E p} (U : Units PL PR σ.right)

theorem map_last (c : E) (η : σ.right ⟶ c) :
    σ.map (homOfLE (le_refl (Fin.last p))) ≫ η = η := by
  rw [show homOfLE (le_refl (Fin.last p)) = 𝟙 _ from rfl, σ.map_id]
  exact Category.id_comp η

theorem pre_last_le {c : CornerVertex p} (hc : ∀ i, c ≠ .pre i) :
    CornerVertex.pre (Fin.last p) ≤ c :=
  ⟨Fin.le_def.2 (by cases c <;> first | exact absurd rfl (hc _) | simp [rank]),
    fun h ↦ by cases h.1⟩

/-- The unit to a vertex outside the given part reflects. -/
theorem exists_isReflection_map {c : CornerVertex p} (hc : ∀ i, c ≠ .pre i) :
    ∃ P, IsPart PL PR P ∧ IsReflection P (U.map (pre_last_le hc)) := by
  cases c with
  | pre i => exact absurd rfl (hc i)
  | left =>
    refine ⟨PL, Or.inl rfl, ?_⟩
    show IsReflection PL (σ.map (homOfLE (le_refl (Fin.last p))) ≫ U.ηL)
    rw [map_last]
    exact U.left
  | right =>
    refine ⟨PR, Or.inr (Or.inl rfl), ?_⟩
    show IsReflection PR (σ.map (homOfLE (le_refl (Fin.last p))) ≫ U.ηR)
    rw [map_last]
    exact U.right
  | mid =>
    refine ⟨cutMid PL PR, Or.inr (Or.inr rfl), ?_⟩
    show IsReflection (cutMid PL PR) (σ.map (homOfLE (le_refl (Fin.last p))) ≫ U.ηL ≫ U.gL)
    rw [map_last]
    exact U.mid

/-- A chain starting like `σ` whose later objects are reached from the end of `σ` by units comes
from the shape of the cut. -/
theorem exists_map_eq (h : IsReflectiveCut PL PR) {y : ComposableArrows E k} (hk : p ≤ k)
    (hσ : ((nerve E).map (frontHom hk).op y : (nerve E) _⦋p⦌) = σ)
    (hy : IsTailed PL PR (IsUnit PL PR) p y) :
    ∃ z : ComposableArrows (CornerVertex p) k,
      z ⋙ U.functor = y ∧ ∀ (a : Fin (k + 1)) (ha : (a : ℕ) ≤ p),
        z.obj a = .pre ⟨a, Nat.lt_succ_of_le ha⟩ := by
  classical
  subst hσ
  let j : Fin (k + 1) := ⟨p, Nat.lt_succ_of_le hk⟩
  let c : Fin (k + 1) → CornerVertex p := fun a ↦
    if ha : (a : ℕ) ≤ p then .pre ⟨a, Nat.lt_succ_of_le ha⟩
    else if PL (y.obj a) ∧ PR (y.obj a) then .mid else if PL (y.obj a) then .left else .right
  have hc : ∀ a : Fin (k + 1), p < (a : ℕ) → ∀ i, c a ≠ .pre i := fun a ha i ↦ by
    simp only [c, dif_neg (not_le.2 ha)]
    split_ifs <;> simp
  have harr : ∀ (a : Fin (k + 1)) (ha : p < (a : ℕ)),
      Arrow.mk (y.map (homOfLE (show j ≤ a from Fin.le_def.2 ha.le))) =
        Arrow.mk (U.map (pre_last_le (hc a ha))) := by
    intro a ha
    have := hy.2 j a (Fin.le_def.2 ha.le) rfl ha U.notLeft U.notRight
    suffices ∃ cc : CornerVertex p, c a = cc ∧ ∀ h' : CornerVertex.pre (Fin.last p) ≤ cc,
        Arrow.mk (y.map (homOfLE (show j ≤ a from Fin.le_def.2 ha.le))) = Arrow.mk (U.map h') by
      obtain ⟨cc, rfl, h'⟩ := this
      exact h' _
    have hca : c a = if PL (y.obj a) ∧ PR (y.obj a) then CornerVertex.mid
        else if PL (y.obj a) then CornerVertex.left else CornerVertex.right := dif_neg (not_le.2 ha)
    have hL := h.left_notMem_right U.notLeft U.notRight U.left
    have hR := h.right_notMem_left U.notLeft U.notRight U.right
    rcases this with ⟨-, hη⟩ | ⟨-, hη⟩ | ⟨-, hη⟩
    · have e := h.reflection_unique hη U.left
      have ea : y.obj a = U.L := congrArg (·.right) e
      refine ⟨.left, hca.trans ((if_neg fun hm ↦ hL (ea ▸ hm.2)).trans (if_pos hη.1)), fun h' ↦ ?_⟩
      exact e.trans (congrArg Arrow.mk (map_last U.L U.ηL).symm)
    · have e := h.reflection_unique hη U.right
      have ea : y.obj a = U.R := congrArg (·.right) e
      refine ⟨.right, hca.trans ((if_neg fun hm ↦ hR (ea ▸ hm.1)).trans
        (if_neg fun hm ↦ hR (ea ▸ hm))), fun h' ↦ ?_⟩
      exact e.trans (congrArg Arrow.mk (map_last U.R U.ηR).symm)
    · have e := h.reflection_unique hη U.mid
      refine ⟨.mid, hca.trans (if_pos hη.1), fun h' ↦ ?_⟩
      exact e.trans (congrArg Arrow.mk (map_last U.M (U.ηL ≫ U.gL)).symm)
  have hcobj : ∀ a, U.obj (c a) = y.obj a := fun a ↦ by
    by_cases ha : (a : ℕ) ≤ p
    · simp only [c, dif_pos ha]
      rfl
    · exact (congrArg (·.right) (harr a (not_le.1 ha))).symm
  have hL := h.left_notMem_right U.notLeft U.notRight U.left
  have hR := h.right_notMem_left U.notLeft U.notRight U.right
  have hmono : Monotone c := fun a b hab ↦ by
    have f := y.map (homOfLE hab)
    by_cases hb : (b : ℕ) ≤ p
    · have ha : (a : ℕ) ≤ p := (Fin.le_def.1 hab).trans hb
      simp only [c, dif_pos ha, dif_pos hb]
      exact ⟨Fin.le_def.2 (Fin.le_def.1 hab), fun h ↦ by cases h.1⟩
    by_cases ha : (a : ℕ) ≤ p
    · refine ⟨Fin.le_def.2 ?_, fun h ↦ ?_⟩
      · simp only [c, dif_pos ha, dif_neg hb]
        split_ifs <;> simp [rank] <;> omega
      · have := h.1
        simp [c, dif_pos ha] at this
    have hcl : c a = .left → c b ≠ .right := fun ea eb ↦ by
      have e₁ : U.L = y.obj a := (congrArg U.obj ea).symm.trans (hcobj a)
      have e₂ : U.R = y.obj b := (congrArg U.obj eb).symm.trans (hcobj b)
      exact hR (e₂ ▸ h.mem_left f (e₁ ▸ U.left.1))
    have hcr : c a = .right → c b ≠ .left := fun ea eb ↦ by
      have e₁ : U.R = y.obj a := (congrArg U.obj ea).symm.trans (hcobj a)
      have e₂ : U.L = y.obj b := (congrArg U.obj eb).symm.trans (hcobj b)
      exact hL (e₂ ▸ h.mem_right f (e₁ ▸ U.right.1))
    have hcm : c a = .mid → c b = .mid := fun ea ↦ by
      have e₁ : U.M = y.obj a := (congrArg U.obj ea).symm.trans (hcobj a)
      simp only [c, dif_neg hb]
      rw [if_pos (show PL (y.obj b) ∧ PR (y.obj b) from
        ⟨h.mem_left f (e₁ ▸ U.mid.1.1), h.mem_right f (e₁ ▸ U.mid.1.2)⟩)]
    have h₁ := hc a (not_le.1 ha)
    have h₂ := hc b (not_le.1 hb)
    revert hcl hcr hcm h₁ h₂
    generalize c a = ca
    generalize c b = cb
    intro hcl hcr hcm h₁ h₂
    refine ⟨Fin.le_def.2 ?_, fun hs ↦ hcl hs.1 hs.2⟩
    cases ca <;> cases cb <;> simp_all [rank]
  refine ⟨hmono.functor, ?_, fun a ha ↦ ?_⟩
  · refine NerveChain.ext_step hcobj fun i ↦ ?_
    have hci : c i.castSucc ≤ c i.succ := hmono (Fin.castSucc_le_succ i)
    show Arrow.mk (U.map hci) = _
    rcases lt_trichotomy ((i : ℕ) + 1) (p + 1) with hi | hi | hi
    · have e₁ : c i.castSucc = .pre ⟨i, by omega⟩ := dif_pos (by simp; omega)
      have e₂ : c i.succ = .pre ⟨i + 1, by omega⟩ := dif_pos (by simp; omega)
      revert hci
      rw [e₁, e₂]
      intro hci
      exact NerveChain.map_arrow y (Fin.ext rfl) (Fin.ext rfl) _ _
    · have e₁ : c i.castSucc = .pre (Fin.last p) :=
        (dif_pos (by simp; omega)).trans (congrArg CornerVertex.pre (Fin.ext (by simp; omega)))
      have hi' : p < (i.succ : ℕ) := by simp; omega
      refine Eq.trans ?_ ((harr i.succ hi').symm.trans
        (NerveChain.map_arrow y (Fin.ext (by simp [j]; omega)) rfl _ _))
      revert hci
      rw [e₁]
      intro hci
      rfl
    · have hi₁ : p < (i.castSucc : ℕ) := by simp; omega
      have hi₂ : p < (i.succ : ℕ) := by simp; omega
      obtain ⟨P, hP, hη⟩ := U.exists_isReflection_map (hc _ hi₁)
      refine NerveReflection.eq_of_comp_eq hη rfl (harr _ hi₁) ?_ (h.mem_of_hom hP
        (U.map hci) hη.1)
      refine Eq.trans ?_ ((congrArg Arrow.mk (y.map_comp _ _).symm).trans (harr _ hi₂)).symm
      exact congrArg Arrow.mk
        (U.functor.map_comp (homOfLE (pre_last_le (hc _ hi₁))) (homOfLE hci)).symm
  · show c a = _
    exact dif_pos ha

variable {z : ComposableArrows (CornerVertex p) k}

/-- A nondegenerate chain meeting all the given part starts with the chain. -/
theorem front_map (hk : p ≤ k)
    (hz : ∀ (a : Fin (k + 1)) (ha : (a : ℕ) ≤ p), z.obj a = .pre ⟨a, Nat.lt_succ_of_le ha⟩) :
    ((nerve E).map (frontHom hk).op (z ⋙ U.functor : ComposableArrows E k) : (nerve E) _⦋p⦌) =
      σ := by
  refine NerveChain.ext_step (fun a ↦ ?_) fun i ↦ ?_
  · exact congrArg U.obj (hz (Fin.castLE (Nat.succ_le_succ hk) a) (Nat.le_of_lt_succ a.2))
  · let g := Fin.castLE (Nat.succ_le_succ hk)
    have hg : g i.castSucc ≤ g i.succ := Fin.castSucc_le_succ i
    show Arrow.mk (U.map (leOfHom (z.map (homOfLE hg)))) = _
    generalize leOfHom (z.map (homOfLE hg)) = hle
    revert hle
    rw [hz (g i.castSucc) (Nat.le_of_lt_succ i.castSucc.2),
      hz (g i.succ) (Nat.le_of_lt_succ i.succ.2)]
    intro hle
    exact NerveChain.map_arrow σ (Fin.ext rfl) (Fin.ext rfl) _ _

/-- Nondegenerate chains of the shape meeting all the given part stay nondegenerate. -/
theorem map_mem_nonDegenerate (h : IsReflectiveCut PL PR)
    (hσ : (σ : (nerve E) _⦋p⦌) ∈ (nerve E).nonDegenerate p)
    (hz : (z : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k)
    (hcov : ∀ i, ∃ a, z.obj a = .pre i) :
    ((z ⋙ U.functor : ComposableArrows E k) : (nerve E) _⦋k⦌) ∈ (nerve E).nonDegenerate k := by
  obtain ⟨hk, hpre⟩ := obj_eq_pre hz hcov
  refine NerveChain.mem_nonDegenerate_iff.2 fun i e ↦ ?_
  by_cases hi : (i : ℕ) < p
  · refine NerveChain.mem_nonDegenerate_iff.1 hσ ⟨i, hi⟩ ?_
    have hf := U.front_map hk hpre
    rw [← hf]
    refine Eq.trans (NerveChain.map_arrow (z ⋙ U.functor : ComposableArrows E k)
      (a := (frontHom hk).toOrderHom (⟨i, hi⟩ : Fin p).castSucc)
      (b := (frontHom hk).toOrderHom (⟨i, hi⟩ : Fin p).succ) (a' := i.castSucc) (b' := i.succ)
      (Fin.ext rfl) (Fin.ext rfl)
      (homOfLE ((frontHom hk).toOrderHom.monotone (Fin.castSucc_le_succ _)))
      (homOfLE (Fin.castSucc_le_succ i))) (e.trans ?_)
    exact congrArg (fun a ↦ Arrow.mk (𝟙 ((z ⋙ U.functor : ComposableArrows E k).obj a)))
      (Fin.ext rfl)
  · have hs : ∀ b, z.obj i.succ ≠ .pre b := obj_ne_pre hz (by simp; omega)
    have hobj : U.obj (z.obj i.succ) = U.obj (z.obj i.castSucc) := congrArg (·.right) e
    by_cases hi' : (i : ℕ) = p
    · rw [hpre i.castSucc (by simp; omega)] at hobj
      refine (U.functor_obj_mem _ hs).elim (fun hm ↦ U.notLeft ?_) fun hm ↦ U.notRight ?_ <;>
      · have e' : σ.obj ⟨i.castSucc, by simp; omega⟩ = σ.right := congrArg σ.obj (Fin.ext hi')
        exact (hobj.trans e') ▸ hm
    · refine NerveChain.mem_nonDegenerate_iff.1 hz i ((Arrow.mk_eq_mk_iff _ _).2 ⟨rfl, ?_,
        Subsingleton.elim _ _⟩)
      exact U.eq_of_obj_eq h hs (obj_ne_pre hz (by simp; omega)) hobj

/-- A subcomplex blind to omitting reflections which has the chain has all the chains of the shape
starting with it. -/
theorem map_mem_of_front (h : IsReflectiveCut PL PR) {S : (nerve E).Subcomplex}
    (hS : IsDeletionInvariant PL PR S) (hσ : (σ : (nerve E) _⦋p⦌) ∈ (nerve E).nonDegenerate p)
    (hσS : (σ : (nerve E) _⦋p⦌) ∈ S.obj (op ⦋p⦌)) {k : ℕ} {z : ComposableArrows (CornerVertex p) k}
    (hz : (z : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k)
    (hcov : ∀ i, ∃ a, z.obj a = .pre i) :
    ((z ⋙ U.functor : ComposableArrows E k) : (nerve E) _⦋k⦌) ∈ S.obj (op ⦋k⦌) := by
  induction k with
  | zero =>
    obtain ⟨hk, hpre⟩ := obj_eq_pre hz hcov
    obtain rfl : p = 0 := Nat.le_zero.1 hk
    have e : frontHom hk = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    have := U.front_map hk hpre
    rw [e] at this
    exact (congrArg (· ∈ S.obj (op ⦋0⦌)) (((nerve E).map_id_apply (op ⦋0⦌)
      (z ⋙ U.functor : ComposableArrows E 0)).symm.trans this)).mpr hσS
  | succ k ih =>
    obtain ⟨hk, hpre⟩ := obj_eq_pre hz hcov
    rcases hk.eq_or_lt with hk' | hk'
    · subst hk'
      have e : frontHom hk = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
      have := U.front_map hk hpre
      rw [e] at this
      exact (congrArg (· ∈ S.obj (op ⦋k + 1⦌)) (((nerve E).map_id_apply (op ⦋k + 1⦌)
        (z ⋙ U.functor : ComposableArrows E (k + 1))).symm.trans this)).mpr hσS
    have hb : ∀ b, z.obj (Fin.last k).succ ≠ .pre b := obj_ne_pre hz (by simp; omega)
    have hne : z.obj (Fin.last k).castSucc ≠ z.obj (Fin.last k).succ := fun e ↦
      NerveChain.mem_nonDegenerate_iff.1 hz (Fin.last k)
        ((Arrow.mk_eq_mk_iff _ _).2 ⟨rfl, e.symm, Subsingleton.elim _ _⟩)
    have ha : ∀ b, z.obj (Fin.last k).castSucc = .pre b → b = Fin.last p := fun b e ↦ by
      have hle : ((Fin.last k).castSucc : ℕ) ≤ p := by
        by_contra hlt
        exact obj_ne_pre hz (not_le.1 hlt) b e
      rw [hpre _ hle] at e
      cases e
      exact Fin.ext (by simp at hle ⊢; omega)
    let δz : ComposableArrows (CornerVertex p) k := (nerve (CornerVertex p)).δ (Fin.last k).succ z
    have hδz : (δz : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k :=
      NerveChain.mem_nonDegenerate_iff.2 fun i e ↦ by
        rw [NerveChain.step_δ_lt z (by simp)] at e
        exact NerveChain.mem_nonDegenerate_iff.1 hz i.castSucc (e.trans (congrArg
          (fun a ↦ Arrow.mk (𝟙 (z.obj a))) (Fin.succAbove_of_castSucc_lt _ _
            (Fin.lt_def.2 (by simp)))))
    have hδcov : ∀ i, ∃ a, δz.obj a = .pre i := fun i ↦ by
      refine ⟨⟨i, by omega⟩, ?_⟩
      refine (congrArg z.obj (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 ?_))).trans
        ((hpre _ (Nat.le_of_lt_succ i.2)).trans (congrArg CornerVertex.pre (Fin.ext rfl)))
      simp
      omega
    have hu := U.isUnit_map h (leOfHom (z.map (homOfLE (Fin.castSucc_le_succ (Fin.last k)))))
      hne ha hb
    obtain ⟨P, hP, hP₁, hP₂⟩ : ∃ P, IsPart PL PR P ∧ ¬P (U.obj (z.obj (Fin.last k).castSucc)) ∧
        IsReflection P (U.map (leOfHom (z.map (homOfLE (Fin.castSucc_le_succ (Fin.last k)))))) := by
      rcases hu with hu | hu | hu
      exacts [⟨_, Or.inl rfl, hu⟩, ⟨_, Or.inr (Or.inl rfl), hu⟩, ⟨_, Or.inr (Or.inr rfl), hu⟩]
    exact hS k _ (Fin.last k) P (U.map_mem_nonDegenerate h hσ hz hcov) hP hP₁ hP₂
      (ih hδz hδcov)

end Units

/-- Nondegenerate chains of the shapes meeting all the given parts with the same image are equal,
and so are the chains they start with. -/
theorem Units.map_injective (h : IsReflectiveCut PL PR) {σ σ' : ComposableArrows E p}
    (U : Units PL PR σ.right) (U' : Units PL PR σ'.right) {k : ℕ}
    {z z' : ComposableArrows (CornerVertex p) k}
    (hz : (z : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k)
    (hz' : (z' : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k)
    (hcov : ∀ i, ∃ a, z.obj a = .pre i) (hcov' : ∀ i, ∃ a, z'.obj a = .pre i)
    (e : z ⋙ U.functor = z' ⋙ U'.functor) : σ = σ' ∧ z = z' := by
  obtain ⟨hk, hpre⟩ := CornerVertex.obj_eq_pre hz hcov
  obtain ⟨-, hpre'⟩ := CornerVertex.obj_eq_pre hz' hcov'
  have hσ : σ = σ' := (U.front_map hk hpre).symm.trans ((congrArg
    ((nerve E).map (frontHom hk).op) e).trans (U'.front_map hk hpre'))
  subst hσ
  refine ⟨rfl, CategoryTheory.Functor.ext (fun a ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _⟩
  by_cases ha : (a : ℕ) ≤ p
  · rw [hpre a ha, hpre' a ha]
  have h₁ : ∀ i, z.obj a ≠ .pre i := CornerVertex.obj_ne_pre hz (not_le.1 ha)
  have h₂ : ∀ i, z'.obj a ≠ .pre i := CornerVertex.obj_ne_pre hz' (not_le.1 ha)
  have he : U.obj (z.obj a) = U'.obj (z'.obj a) := Functor.congr_obj e a
  have hL := h.left_notMem_right U.notLeft U.notRight U.left
  have hR := h.right_notMem_left U.notLeft U.notRight U.right
  have hL' := h.left_notMem_right U'.notLeft U'.notRight U'.left
  have hR' := h.right_notMem_left U'.notLeft U'.notRight U'.right
  have := U.left.1
  have := U.right.1
  have := U.mid.1.1
  have := U.mid.1.2
  have := U'.left.1
  have := U'.right.1
  have := U'.mid.1.1
  have := U'.mid.1.2
  revert he h₁ h₂
  generalize z.obj a = c
  generalize z'.obj a = c'
  intro h₁ h₂ he
  cases c <;> cases c' <;> simp_all [Units.obj]

end Canon.IsReflectiveCut
