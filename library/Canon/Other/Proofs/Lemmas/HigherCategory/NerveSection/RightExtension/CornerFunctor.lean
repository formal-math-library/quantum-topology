import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.CornerProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.Stages

/-!
# Chains prolonged by their units

In a cut category a chain ending outside both pieces is prolonged by the units of its last object
to a functor on the shape of a cut, whose arrows into the pieces are units.

## Main definitions

* `Canon.IsReflectiveCut.Units`, `Canon.IsReflectiveCut.Units.functor`

## Main results

* `Canon.IsReflectiveCut.Units.isUnit_map`
-/

open CategoryTheory Simplicial Opposite

namespace Canon

/-- A strictly monotone map of finite ordinals is inflationary on positions. -/
theorem val_le_apply {n m : ℕ} {g : Fin n → Fin m} (hg : StrictMono g) (i : Fin n) :
    (i : ℕ) ≤ g i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
      (Fin.lt_def.1 (hg (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))))

namespace CornerVertex

variable {p k : ℕ} {z : ComposableArrows (CornerVertex p) k}

/-- The ranks of a nondegenerate chain increase strictly. -/
theorem strictMono_rank (hz : (z : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k) :
    StrictMono fun a ↦ rank (z.obj a) :=
  Fin.strictMono_iff_lt_succ.2 fun i ↦ lt_of_le_of_ne
    (leOfHom (z.map (homOfLE (Fin.castSucc_le_succ i)))).1 fun e ↦
      NerveChain.mem_nonDegenerate_iff.1 hz i ((Arrow.mk_eq_mk_iff _ _).2
        ⟨rfl, (rank_injective e).symm, Subsingleton.elim _ _⟩)

/-- Far enough in a nondegenerate chain the vertices are outside the given part. -/
theorem obj_ne_pre (hz : (z : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k)
    {a : Fin (k + 1)} (ha : p < (a : ℕ)) (i : Fin (p + 1)) : z.obj a ≠ pre i := fun e ↦ by
  have : (a : ℕ) ≤ rank (z.obj a) := val_le_apply (strictMono_rank hz) a
  rw [e] at this
  simp [rank] at this
  omega

/-- A nondegenerate chain missing a vertex of the given part is short in it. -/
theorem obj_ne_pre_of_missing (hz : (z : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k)
    {i₀ : Fin (p + 1)} (hi₀ : ∀ a, z.obj a ≠ pre i₀) {a : Fin (k + 1)} (ha : p ≤ (a : ℕ))
    (i : Fin (p + 1)) : z.obj a ≠ pre i := fun e ↦ by
  have hpre : ∀ b, b ≤ a → ∃ j, z.obj b = pre j := fun b hb ↦ by
    have h := Fin.le_def.1 (leOfHom (z.map (homOfLE hb))).1
    rw [e] at h
    cases hc : z.obj b with
    | pre j => exact ⟨j, rfl⟩
    | left => rw [hc] at h; simp [rank] at h; omega
    | right => rw [hc] at h; simp [rank] at h; omega
    | mid => rw [hc] at h; simp [rank] at h; omega
  choose f hf using fun b : Fin (a.val + 1) ↦
    hpre ⟨b, by omega⟩ (Fin.le_def.2 (Nat.le_of_lt_succ b.2))
  have hinj : Function.Injective f := fun b b' hbb ↦ by
    have := (strictMono_rank hz).injective
      (show rank (z.obj ⟨b, by omega⟩) = rank (z.obj ⟨b', by omega⟩) by rw [hf, hf, hbb])
    exact Fin.ext (Fin.mk.inj_iff.1 this)
  have hne : ∀ b, f b ≠ i₀ := fun b hb ↦ hi₀ _ ((hf b).trans (congrArg pre hb))
  have := Fintype.card_lt_of_injective_of_notMem f hinj (b := i₀) fun ⟨b, hb⟩ ↦ hne b hb
  simp at this
  omega

/-- A nondegenerate chain meeting all the given part starts with it. -/
theorem obj_eq_pre (hz : (z : (nerve (CornerVertex p)) _⦋k⦌) ∈ (nerve _).nonDegenerate k)
    (hcov : ∀ i, ∃ a, z.obj a = pre i) :
    p ≤ k ∧ ∀ (a : Fin (k + 1)) (h : (a : ℕ) ≤ p), z.obj a = pre ⟨a, Nat.lt_succ_of_le h⟩ := by
  choose g hg using hcov
  have hmono : StrictMono g := fun i j hij ↦ by
    refine (strictMono_rank hz).lt_iff_lt.1 ?_
    show rank (z.obj (g i)) < rank (z.obj (g j))
    rw [hg, hg]
    exact Fin.lt_def.2 (Fin.lt_def.1 hij)
  have hge : ∀ i : Fin (p + 1), (i : ℕ) ≤ g i := val_le_apply hmono
  have hlast : (g (Fin.last p) : ℕ) ≤ p := not_lt.1 fun h ↦ obj_ne_pre hz h _ (hg _)
  have heq : ∀ i, (g i : ℕ) = i := fun i ↦ by
    refine le_antisymm ?_ (hge i)
    by_contra hlt
    have key : ∀ d (j : Fin (p + 1)), (j : ℕ) = i + d → (i : ℕ) + d + 1 ≤ g j := fun d ↦ by
      induction d with
      | zero => intro j hj; obtain rfl : j = i := Fin.ext hj; omega
      | succ d ih =>
        intro j hj
        have h₁ := ih ⟨(i : ℕ) + d, by have := j.isLt; omega⟩ rfl
        have h₂ := Fin.lt_def.1 (hmono (show (⟨(i : ℕ) + d, by have := j.isLt; omega⟩ :
          Fin (p + 1)) < j from Fin.lt_def.2 (by simp; omega)))
        omega
    have := key (p - i) (Fin.last p) (by simp; omega)
    omega
  have hk : p ≤ k := by
    have := (g (Fin.last p)).isLt
    have := heq (Fin.last p)
    simp at this
    omega
  refine ⟨hk, fun a h ↦ ?_⟩
  exact (congrArg z.obj (Fin.ext (heq ⟨a, Nat.lt_succ_of_le h⟩).symm :
    a = g ⟨a, Nat.lt_succ_of_le h⟩)).trans (hg _)

end CornerVertex

namespace IsReflectiveCut

open NerveReflection (IsReflection)
open CornerVertex

variable {E : Type} [SmallCategory E] {PL PR : E → Prop}

/-- The units of an object outside both pieces. -/
structure Units (PL PR : E → Prop) (y : E) where
  /-- The reflection into the first piece. -/
  L : E
  /-- The reflection into the second piece. -/
  R : E
  /-- The reflection into their common part. -/
  M : E
  /-- The unit to the first piece. -/
  ηL : y ⟶ L
  /-- The unit to the second piece. -/
  ηR : y ⟶ R
  /-- The arrow from the first piece to the common part. -/
  gL : L ⟶ M
  /-- The arrow from the second piece to the common part. -/
  gR : R ⟶ M
  left : IsReflection PL ηL
  right : IsReflection PR ηR
  mid : IsReflection (cutMid PL PR) (ηL ≫ gL)
  comm : ηL ≫ gL = ηR ≫ gR
  notLeft : ¬PL y
  notRight : ¬PR y

variable {p : ℕ} {σ : ComposableArrows E p}

namespace Units

variable (U : Units PL PR σ.right)

/-- The objects of a chain prolonged by its units. -/
def obj : CornerVertex p → E
  | .pre i => σ.obj i
  | .left => U.L
  | .right => U.R
  | .mid => U.M

/-- The arrows of a chain prolonged by its units. -/
def map : ∀ {a b : CornerVertex p}, a ≤ b → (U.obj a ⟶ U.obj b)
  | .pre i, .pre j, h => σ.map (homOfLE (Fin.le_def.2 (Fin.le_def.1 h.1)))
  | .pre i, .left, _ => σ.map (homOfLE (Fin.le_last i)) ≫ U.ηL
  | .pre i, .right, _ => σ.map (homOfLE (Fin.le_last i)) ≫ U.ηR
  | .pre i, .mid, _ => σ.map (homOfLE (Fin.le_last i)) ≫ U.ηL ≫ U.gL
  | .left, .pre j, h => absurd (Fin.le_def.1 h.1) (by simp [rank]; omega)
  | .left, .left, _ => 𝟙 _
  | .left, .right, h => absurd ⟨rfl, rfl⟩ h.2
  | .left, .mid, _ => U.gL
  | .right, .pre j, h => absurd (Fin.le_def.1 h.1) (by simp [rank]; omega)
  | .right, .left, h => absurd (Fin.le_def.1 h.1) (by simp [rank])
  | .right, .right, _ => 𝟙 _
  | .right, .mid, _ => U.gR
  | .mid, .pre j, h => absurd (Fin.le_def.1 h.1) (by simp [rank]; omega)
  | .mid, .left, h => absurd (Fin.le_def.1 h.1) (by simp [rank])
  | .mid, .right, h => absurd (Fin.le_def.1 h.1) (by simp [rank])
  | .mid, .mid, _ => 𝟙 _

/-- A chain prolonged by its units. -/
def functor : CornerVertex p ⥤ E where
  obj := U.obj
  map f := U.map (leOfHom f)
  map_id a := by cases a <;> first | rfl | exact σ.map_id _
  map_comp {a b c} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    show U.map (hf.trans hg) = U.map hf ≫ U.map hg
    cases a <;> cases b <;> cases c <;>
      first
      | exact absurd ⟨rfl, rfl⟩ hf.2
      | exact absurd ⟨rfl, rfl⟩ hg.2
      | exact (Category.id_comp _).symm
      | exact (Category.comp_id _).symm
      | exact σ.map_comp _ _
      | exact (congrArg (· ≫ _) (σ.map_comp _ _)).trans (Category.assoc _ _ _)
      | exact (congrArg (_ ≫ ·) U.comm).trans (Category.assoc _ _ _).symm
      | exact (Category.assoc _ _ _).symm
      | (have := Fin.le_def.1 hf.1; have := Fin.le_def.1 hg.1; exfalso; simp [rank] at * <;> omega)

theorem functor_obj_mem (a : CornerVertex p) (ha : ∀ i, a ≠ .pre i) :
    PL (U.functor.obj a) ∨ PR (U.functor.obj a) := by
  cases a with
  | pre i => exact absurd rfl (ha i)
  | left => exact Or.inl U.left.1
  | right => exact Or.inr U.right.1
  | mid => exact Or.inl U.mid.1.1

/-- The arrows from the last given vertex on and between pieces are units. -/
theorem isUnit_map (h : IsReflectiveCut PL PR) {a b : CornerVertex p} (hab : a ≤ b) (hne : a ≠ b)
    (ha : ∀ i, a = .pre i → i = Fin.last p) (hb : ∀ i, b ≠ .pre i) :
    IsUnit PL PR (Arrow.mk (U.map hab)) := by
  have hη : ∀ {z : E} {P : E → Prop} (η : σ.right ⟶ z), IsPart PL PR P → IsReflection P η →
      IsUnit PL PR (Arrow.mk (σ.map (homOfLE (le_refl (Fin.last p))) ≫ η)) := fun η hP hη ↦ by
    rw [show homOfLE (le_refl (Fin.last p)) = 𝟙 _ from rfl, σ.map_id, Category.id_comp]
    refine isUnit_of_isReflection hP ?_ hη
    rcases hP with rfl | rfl | rfl
    exacts [U.notLeft, U.notRight, fun hm ↦ U.notLeft hm.1]
  cases a with
  | pre i =>
    obtain rfl := ha i rfl
    cases b with
    | pre j => exact absurd rfl (hb j)
    | left => exact hη _ (Or.inl rfl) U.left
    | right => exact hη _ (Or.inr (Or.inl rfl)) U.right
    | mid => exact hη _ (Or.inr (Or.inr rfl)) U.mid
  | left =>
    cases b with
    | pre j => exact absurd rfl (hb j)
    | left => exact absurd rfl hne
    | right => exact absurd ⟨rfl, rfl⟩ hab.2
    | mid =>
      exact isUnit_of_isReflection (Or.inr (Or.inr rfl))
        (fun hm ↦ h.left_notMem_right U.notLeft U.notRight U.left hm.2)
        (isReflection_mid_of_comp (fun _ hz ↦ hz.1) U.left U.mid)
  | right =>
    cases b with
    | pre j => exact absurd rfl (hb j)
    | left => exact absurd (Fin.le_def.1 hab.1) (by simp [rank])
    | right => exact absurd rfl hne
    | mid =>
      exact isUnit_of_isReflection (Or.inr (Or.inr rfl))
        (fun hm ↦ h.right_notMem_left U.notLeft U.notRight U.right hm.1)
        (isReflection_mid_of_comp (fun _ hz ↦ hz.2) U.right (U.comm ▸ U.mid))
  | mid =>
    cases b with
    | pre j => exact absurd rfl (hb j)
    | left => exact absurd (Fin.le_def.1 hab.1) (by simp [rank])
    | right => exact absurd (Fin.le_def.1 hab.1) (by simp [rank])
    | mid => exact absurd rfl hne

/-- Vertices outside the given part are told apart by the pieces. -/
theorem eq_of_obj_eq (h : IsReflectiveCut PL PR) {a b : CornerVertex p} (ha : ∀ i, a ≠ .pre i)
    (hb : ∀ i, b ≠ .pre i) (e : U.obj a = U.obj b) : a = b := by
  have hL := h.left_notMem_right U.notLeft U.notRight U.left
  have hR := h.right_notMem_left U.notLeft U.notRight U.right
  have hLR : U.L ≠ U.R := fun e ↦ hL (e ▸ U.right.1)
  have hLM : U.L ≠ U.M := fun e ↦ hL (e ▸ U.mid.1.2)
  have hRM : U.R ≠ U.M := fun e ↦ hR (e ▸ U.mid.1.1)
  cases a <;> cases b <;> simp only [obj] at e
  all_goals first
    | rfl
    | exact absurd rfl (ha _)
    | exact absurd rfl (hb _)
    | exact absurd e hLR
    | exact absurd e hLM
    | exact absurd e hRM
    | exact absurd e.symm hLR
    | exact absurd e.symm hLM
    | exact absurd e.symm hRM

end Units

end IsReflectiveCut

end Canon
