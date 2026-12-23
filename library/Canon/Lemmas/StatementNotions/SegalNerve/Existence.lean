/-
Coherent strings with given arrows.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Maps
import Canon.Lemmas.StatementNotions.SegalNerve.MiddleUnits
import Canon.Lemmas.StatementNotions.SegalNerve.UnitPentagons

/-!
# Coherent strings with given arrows

Composable arrows of a tricategory have a coherent string of all their composites. It is built by
adding the arrows in front. The arrows of the new string out of its first vertex are an identity and
the composites `x ⊗ f` of the new arrow `x` with the arrows `f` out of the old first vertex. The
cells of the tricategory determine the comparisons between them.

* `StatementNotions.SegalTricategory.ArrowString.units`: the string of identities.
* `StatementNotions.SegalTricategory.ArrowString.cons`: a string with a further arrow in front.
* `StatementNotions.SegalTricategory.ArrowString.exists_coherent`: the existence of coherent strings.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory StatementNotions.Trifunctor
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory.ArrowString

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}}

section Units

variable {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}
  {S : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor v} {j k l m : Fin (n + 1)}

/-- A string is coherent if and only if the pentagonator, the left unit cells and, at identities,
the middle unit cells lie over it. -/
theorem coherent_iff : S.Coherent ↔
    (∀ {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m),
      Pentagon (S.ω ij jk kl) (S.ω ij jk (kl.trans lm)) (S.ω ij (jk.trans kl) lm)
        (S.ω (ij.trans jk) kl lm) (S.ω jk kl lm)) ∧
    (∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k),
      LeftOver (S.ω le_rfl ij jk) (S.γ ij) (S.γ (ij.trans jk))) ∧
    ∀ {i j : Fin (n + 1)} (ij : i ≤ j),
      MiddleOver (S.ω ij le_rfl le_rfl) (S.γ (le_refl j)) (S.δ ij) := by
  refine ⟨fun h => ⟨fun ij jk kl lm _ _ _ _ => h.pentagonator ij jk kl lm,
    fun ij jk _ _ => h.leftUnit ij jk, fun ij _ _ => h.middleUnit ij le_rfl⟩,
    fun ⟨hπ, hℓ, hμ⟩ => ⟨fun ij jk kl lm => @(hπ ij jk kl lm), fun {i j k} ij jk => ?_,
      fun ij jk => @(hℓ ij jk)⟩⟩
  exact @((hμ ij).of_pentagon (hℓ le_rfl jk) (hπ ij le_rfl le_rfl jk) (S.isEquivalence_χ le_rfl jk))

variable (S) in
/-- The pentagonator lies over a string at an identity in the first place. -/
theorem pentagon_le_refl (hℓ : ∀ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k),
      LeftOver (S.ω le_rfl ij jk) (S.γ ij) (S.γ (ij.trans jk))) (jk : j ≤ k) (kl : k ≤ l)
    (lm : l ≤ m) : Pentagon (S.ω le_rfl jk kl) (S.ω le_rfl jk (kl.trans lm))
      (S.ω le_rfl (jk.trans kl) lm) (S.ω jk kl lm) (S.ω jk kl lm) :=
  pentagon_of_leftOver (S.isEquivalence_ι j) (S.isEquivalence_χ _ _) (S.isEquivalence_χ _ _)
    (S.isEquivalence_χ _ _) (S.isEquivalence_χ _ _) (hℓ jk kl) (hℓ jk (kl.trans lm))
    (hℓ (jk.trans kl) lm)

/-- The comparison of an identity with the left unitor. -/
def unitCell {a b : 𝒯.Obj} (f : 𝒯.Hom a b) : LeftCell (𝟙 (idObj 𝒯.id a)) (lApp 𝒯.leftUnitor f) :=
  whiskerRightIso (compIdIso 𝒯.comp _ _) _ ≪≫ λ_ _

/-- The string of identities. -/
def units (a : 𝒯.Obj) (n : ℕ) :
    ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor fun _ : Fin (n + 1) => a where
  arr _ _ _ := idObj 𝒯.id a
  χ _ _ := lApp 𝒯.leftUnitor _
  isEquivalence_χ _ _ := isEquivalence_lApp _
  ι _ := 𝟙 _
  isEquivalence_ι _ := .id _
  ω _ _ _ := (exists_leftOver _ (unitCell _) (unitCell _) (.id _)).choose
  γ _ := unitCell _
  δ _ := (exists_rightCell (exists_leftOver _ (unitCell _) (unitCell _) (.id _)).choose
    (unitCell _) (.id _) (isEquivalence_lApp _)).choose

theorem units_coherent (a : 𝒯.Obj) (n : ℕ) : (units a n).Coherent := by
  have hℓ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) : LeftOver ((units a n).ω le_rfl ij jk)
      ((units a n).γ ij) ((units a n).γ (ij.trans jk)) :=
    (exists_leftOver _ (unitCell _) (unitCell _) (.id _)).choose_spec
  exact coherent_iff.2 ⟨fun _ => (units a n).pentagon_le_refl hℓ, hℓ,
    fun _ => (exists_rightCell _ _ (.id _) (isEquivalence_lApp _)).choose_spec⟩

end Units

section Cons

variable {n : ℕ} {v : Fin (n + 2) → 𝒯.Obj}
  (S : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor fun i : Fin (n + 1) => v i.succ)
  (x : 𝒯.Hom (v 0) (v (Fin.succ 0)))

/-- The arrows of a string with a further arrow in front. -/
def consArr : ∀ i j : Fin (n + 2), i ≤ j → 𝒯.Hom (v i) (v j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => idObj 𝒯.id _
  | ⟨0, _⟩, ⟨j + 1, hj⟩, _ => compObj 𝒯.comp x (S.arr 0 ⟨j, by omega⟩ (Nat.zero_le j))
  | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, ij => S.arr ⟨i, by omega⟩ ⟨j, by omega⟩ (Nat.le_of_succ_le_succ ij)
  | ⟨_ + 1, _⟩, ⟨0, _⟩, ij => absurd ij (by simp)

/-- The comparisons of composites of a string with a further arrow in front. -/
def consχ : ∀ {i j k : Fin (n + 2)} (ij : i ≤ j) (jk : j ≤ k),
    compObj 𝒯.comp (S.consArr x i j ij) (S.consArr x j k jk) ⟶ S.consArr x i k (ij.trans jk)
  | ⟨0, _⟩, ⟨0, _⟩, _, _, _ => lApp 𝒯.leftUnitor _
  | ⟨0, _⟩, ⟨j + 1, _⟩, ⟨_ + 1, _⟩, _, jk => assocApp 𝒯.associator x _ _ ≫
    compHom 𝒯.comp (𝟙 x) (S.χ (Nat.zero_le j) (Nat.le_of_succ_le_succ jk))
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ij, jk =>
    S.χ (Nat.le_of_succ_le_succ ij) (Nat.le_of_succ_le_succ jk)
  | ⟨_ + 1, _⟩, ⟨0, _⟩, _, ij, _ => absurd ij (by simp)
  | _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, jk => absurd jk (by simp)

theorem isEquivalence_consχ : ∀ {i j k : Fin (n + 2)} (ij : i ≤ j) (jk : j ≤ k),
    Bicategory.IsEquivalence (S.consχ x ij jk)
  | ⟨0, _⟩, ⟨0, _⟩, _, _, _ => isEquivalence_lApp _
  | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _, _ => (isEquivalence_assocApp _ _ _).comp
    (isEquivalence_compHom _ (.id _) (S.isEquivalence_χ _ _))
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _, _ => S.isEquivalence_χ _ _
  | ⟨_ + 1, _⟩, ⟨0, _⟩, _, ij, _ => absurd ij (by simp)
  | _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, jk => absurd jk (by simp)

/-- The comparisons of identities of a string with a further arrow in front. -/
def consι : ∀ i : Fin (n + 2), idObj 𝒯.id (v i) ⟶ S.consArr x i i le_rfl
  | ⟨0, _⟩ => 𝟙 _
  | ⟨i + 1, hi⟩ => S.ι ⟨i, by omega⟩

theorem isEquivalence_consι : ∀ i : Fin (n + 2), Bicategory.IsEquivalence (S.consι x i)
  | ⟨0, _⟩ => .id _
  | ⟨_ + 1, _⟩ => S.isEquivalence_ι _

/-- The comparisons with the left unitor of a string with a further arrow in front. -/
def consγ : ∀ {i j : Fin (n + 2)} (ij : i ≤ j), LeftCell (S.consι x i) (S.consχ x le_rfl ij)
  | ⟨0, _⟩, _, _ => unitCell _
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ij => S.γ (Nat.le_of_succ_le_succ ij)
  | ⟨_ + 1, _⟩, ⟨0, _⟩, ij => absurd ij (by simp)

/-- The comparison of a composite with the associator at the new arrow. -/
def edge {a b c d : 𝒯.Obj} (x : 𝒯.Hom a b) {f : 𝒯.Hom b c} {g : 𝒯.Hom c d} {h : 𝒯.Hom b d}
    (χ : compObj 𝒯.comp f g ⟶ h) :
    AssocCell (𝟙 (compObj 𝒯.comp x f)) (assocApp 𝒯.associator x f g ≫ compHom 𝒯.comp (𝟙 x) χ) χ
      (𝟙 (compObj 𝒯.comp x h)) :=
  whiskerLeftIso _ (ρ_ _) ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (compIdIso 𝒯.comp _ _).symm _

/-- The comparisons with the associator of a string with a further arrow in front. -/
def consω : ∀ {i j k l : Fin (n + 2)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l),
    AssocCell (S.consχ x ij jk) (S.consχ x (ij.trans jk) kl) (S.consχ x jk kl)
      (S.consχ x ij (jk.trans kl))
  | ⟨0, _⟩, ⟨0, _⟩, _, _, _, jk, kl => (exists_leftOver (S.consχ x jk kl) (S.consγ x jk)
    (S.consγ x (jk.trans kl)) (S.isEquivalence_consι x _)).choose
  | ⟨0, _⟩, ⟨j + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _, jk, kl => (exists_pentagon (edge x _) (edge x _)
    (edge x _) (S.ω (Nat.zero_le j) (Nat.le_of_succ_le_succ jk) (Nat.le_of_succ_le_succ kl))
      (.id _)).choose
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ij, jk, kl =>
    S.ω (Nat.le_of_succ_le_succ ij) (Nat.le_of_succ_le_succ jk) (Nat.le_of_succ_le_succ kl)
  | ⟨_ + 1, _⟩, ⟨0, _⟩, _, _, ij, _, _ => absurd ij (by simp)
  | _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _, jk, _ => absurd jk (by simp)
  | _, _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _, kl => absurd kl (by simp)

/-- A string with a further arrow in front. -/
def cons : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor v where
  arr := S.consArr x
  χ := S.consχ x
  isEquivalence_χ := S.isEquivalence_consχ x
  ι := S.consι x
  isEquivalence_ι := S.isEquivalence_consι x
  ω := S.consω x
  γ := S.consγ x
  δ ij := (exists_rightCell (S.consω x ij le_rfl le_rfl) (S.consγ x le_rfl)
    (S.isEquivalence_consι x _) (S.isEquivalence_consχ x ij le_rfl)).choose

variable {S}

theorem pentagon_edge {j k l : Fin (n + 1)} (jk : j ≤ k) (kl : k ≤ l) :
    Pentagon (edge x (S.χ (Fin.zero_le j) jk)) (edge x (S.χ (Fin.zero_le j) (jk.trans kl)))
      (edge x (S.χ (Fin.zero_le k) kl)) (S.consω x (Fin.zero_le j.succ)
        (Fin.succ_le_succ_iff.2 jk) (Fin.succ_le_succ_iff.2 kl)) (S.ω (Fin.zero_le j) jk kl) :=
  (exists_pentagon (edge x _) (edge x _) (edge x _) (S.ω (Fin.zero_le j) jk kl) (.id _)).choose_spec

theorem cons_coherent (hS : S.Coherent) : (S.cons x).Coherent := by
  obtain ⟨hπ, hℓ, -⟩ := coherent_iff.1 hS
  have hℓ' {i j k : Fin (n + 2)} (ij : i ≤ j) (jk : j ≤ k) : LeftOver ((S.cons x).ω le_rfl ij jk)
      ((S.cons x).γ ij) ((S.cons x).γ (ij.trans jk)) := by
    induction i using Fin.cases with
    | zero =>
      exact (exists_leftOver (S.consχ x ij jk) (S.consγ x ij) (S.consγ x (ij.trans jk))
        (S.isEquivalence_consι x 0)).choose_spec
    | succ i =>
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (i.succ_pos.trans_le ij).ne'
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (j.succ_pos.trans_le jk).ne'
      exact hℓ (Fin.succ_le_succ_iff.1 ij) (Fin.succ_le_succ_iff.1 jk)
  refine coherent_iff.2 ⟨fun {i j k l m} ij jk kl lm => ?_, hℓ',
    fun ij => (exists_rightCell _ _ (S.isEquivalence_consι x _)
      (S.isEquivalence_consχ x ij le_rfl)).choose_spec⟩
  induction j using Fin.cases with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 ij
    exact (S.cons x).pentagon_le_refl hℓ' jk kl lm
  | succ j =>
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (j.succ_pos.trans_le jk).ne'
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (k.succ_pos.trans_le kl).ne'
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 (l.succ_pos.trans_le lm).ne'
    rw [Fin.succ_le_succ_iff] at jk kl lm
    induction i using Fin.cases with
    | zero =>
      exact Pentagon.of_faces (.id _) (hπ (Fin.zero_le _) jk kl lm) (pentagon_edge x kl lm)
        (pentagon_edge x (jk.trans kl) lm) (pentagon_edge x jk (kl.trans lm))
        (pentagon_edge x jk kl)
    | succ i => exact hπ (Fin.succ_le_succ_iff.1 ij) jk kl lm

end Cons

/-- Composable arrows are equivalent to the successive arrows of a coherent string. -/
theorem exists_coherent {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}
    (x : ∀ i : Fin n, 𝒯.Hom (v i.castSucc) (v i.succ)) :
    ∃ S : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor v, S.Coherent ∧
      ∀ i : Fin n, ∃ f : S.arr i.castSucc i.succ i.castSucc_le_succ ⟶ x i,
        Bicategory.IsEquivalence f := by
  induction n with
  | zero =>
    obtain ⟨a, rfl⟩ : ∃ a, v = fun _ => a :=
      ⟨v 0, funext fun i => congrArg v (Fin.fin_one_eq_zero i)⟩
    exact ⟨units a 0, units_coherent a 0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨S, hS, hx⟩ := ih (v := fun i => v i.succ) fun i => x i.succ
    obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := S.isEquivalence_ι 0
    exact ⟨S.cons (x 0), cons_coherent (x 0) hS, Fin.cases
      ⟨compHom 𝒯.comp (𝟙 (x 0)) r ≫ rApp 𝒯.rightUnitor (x 0), (isEquivalence_compHom _ (.id _)
        ⟨_, ⟨ε.symm⟩, ⟨η.symm⟩⟩).comp (isEquivalence_rApp _)⟩ hx⟩

end StatementNotions.SegalTricategory.ArrowString
