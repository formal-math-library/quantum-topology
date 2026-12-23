import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Block
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidExistence
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BrunnianInsertion
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.SideBySide
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.SphereClass
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPair
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitSlide
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotValue
import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# The surgery valuation of `Y_n`-classes

The `Y_n`-class of the homology sphere presented by a closed braid with numbers, zero when there is
none, is a surgery valuation. Braids side by side present a homology sphere exactly when both do,
as their linking matrix has two blocks.

## Main definitions

* `Canon.SphereYClass.classValue`: the class of a presented homology sphere, or zero.
* `Canon.SphereYClass.closureValuation`: the valuation.

## Main results

* `Canon.BraidGroup.exists_isClosureClass_sideBySide_iff`
* `Canon.SphereYClass.val_closureValuation`
* `Canon.SphereYClass.exists_val_closureValuation`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace BraidGroup

open BraidWord

variable {m n k : ℕ} {κ : Type*}

/-- A word on the first strands sees their labels only. -/
private theorem crossingCount_inclusion_of_le (h : m ≤ n) (β : BraidGroup m) (f : Fin n → κ)
    (z : Sym2 κ) : crossingCount (inclusion h β) f z = crossingCount β (f ∘ Fin.castLE h) z := by
  obtain ⟨w, rfl⟩ := ofWord_surjective β
  rw [← ofWord_map_inclusion h w (widenLetter h) fun _ => rfl, crossingCount_ofWord,
    crossingCount_ofWord]
  exact crossingLabelSum_map _ h w f

/-- A word on later strands sees their labels only. -/
private theorem crossingCount_shift (γ : BraidGroup k) (f : Fin (m + k) → κ) (z : Sym2 κ) :
    crossingCount (shift m le_rfl γ) f z = crossingCount γ (f ∘ Fin.natAdd m) z := by
  obtain ⟨w, rfl⟩ := ofWord_surjective γ
  rw [← SlicedTangle.ofWord_shiftWord, crossingCount_ofWord, crossingCount_ofWord]
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, o⟩ := a
    have hl : left (⟨m + i, by omega⟩ : Fin (m + k - 1)) = Fin.natAdd m (left i) :=
      Fin.ext (by simp [left])
    have hr : right (⟨m + i, by omega⟩ : Fin (m + k - 1)) = Fin.natAdd m (right i) :=
      Fin.ext (by simp [right]; omega)
    have hb : labelBelow (⟨⟨m + i, by omega⟩, o⟩ : Fin (m + k - 1) × Bool) f ∘ Fin.natAdd m =
        labelBelow (i, o) (f ∘ Fin.natAdd m) := funext fun p => by
      simp only [labelBelow, Function.comp_apply, hl, hr]
      exact congrArg f ((Fin.natAdd_injective _ m).swap_apply (left i) (right i) p)
    simp only [SlicedTangle.shiftWord, List.map_cons, crossingLabelSum, hl, hr,
      Function.comp_apply]
    rw [← hb]
    exact congrArg _ (ih _)

/-- The linking data of a braid with numbers constant on the components of its closure. -/
private theorem exists_linkingData (β : BraidGroup n) {φ : Fin n → ℤ}
    (hφ : ∀ p, φ (toPerm β p) = φ p) :
    ∃ (a : ℕ) (f : Fin n → Fin a) (A : Matrix (Fin a) (Fin a) ℤ),
      IsComponentLabelling β f ∧ Function.Surjective f ∧ (∀ p, A (f p) (f p) = φ p) ∧
        ∀ i j, i ≠ j → 2 * A i j = crossingCount β f s(i, j) := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨hg, hl⟩ := v.exists_isLabelledClosure_closedLink
  let r := Function.surjInv v.componentAt_surjective
  have hlab := hl.isComponentLabelling
  have hr : ∀ p, φ (r (v.componentAt p)) = φ p := fun p => by
    have hs := (v.componentAt_eq_iff _ _).1
      (Function.surjInv_eq v.componentAt_surjective (v.componentAt p))
    obtain ⟨i, -, hi⟩ := hs.exists_pow_eq'
    conv_rhs => rw [← hi]
    clear hi hs
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hφ, ih]
  refine ⟨_, v.componentAt, fun i j => if i = j then φ (r i)
    else (v.closedLink.blackboard hg.immersed).linkingMatrix i j, hlab, v.componentAt_surjective,
    fun p => by simp [hr p], fun i j hij => ?_⟩
  dsimp only
  rw [if_neg hij]
  exact (hl.crossingCount_eq hij).symm

/-- Braids side by side present a homology sphere exactly when both do. -/
theorem exists_isClosureClass_sideBySide_iff {β : BraidGroup m} {φ : Fin m → ℤ}
    {γ : BraidGroup k} {ψ : Fin k → ℤ} :
    (∃ e, IsClosureClass (inclusion (Nat.le_add_right m k) β * shift m le_rfl γ)
        (Fin.append φ ψ) e) ↔
      (∃ c, IsClosureClass β φ c) ∧ ∃ d, IsClosureClass γ ψ d := by
  refine ⟨fun h => ?_, fun ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ => ?_⟩
  swap
  · obtain ⟨M, N, P, -, -, -, hP⟩ := hc.exists_isOrientedConnectedSum hd
    exact ⟨_, hP⟩
  set U := inclusion (Nat.le_add_right m k) β * shift m le_rfl γ
  have hl : ∀ p, toPerm U (Fin.castAdd k p) = Fin.castAdd k (toPerm β p) := fun p => by
    rw [map_mul, Equiv.Perm.mul_apply, toPerm_shift,
      Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨y, hy⟩ => by
        have := congrArg Fin.val hy; simp at this; omega]
    exact (toPerm_inclusion_apply _ β).1 p
  have hr : ∀ q, toPerm U (Fin.natAdd m q) = Fin.natAdd m (toPerm γ q) := fun q => by
    rw [map_mul, Equiv.Perm.mul_apply, toPerm_shift,
      show Fin.natAdd m q = shiftPlace m le_rfl q from Fin.ext rfl, Equiv.Perm.viaEmbedding_apply]
    exact ((toPerm_inclusion_apply _ β).2 _ (by simp)).trans (Fin.ext rfl)
  obtain ⟨e, he⟩ := h
  obtain ⟨a, f, A, hf, hfs, hAd, hAo⟩ := exists_linkingData β (φ := φ) fun p => by
    simpa [hl] using he.apply_toPerm (Fin.castAdd k p)
  obtain ⟨b, g, B, hg, hgs, hBd, hBo⟩ := exists_linkingData γ (φ := ψ) fun q => by
    simpa [hr] using he.apply_toPerm (Fin.natAdd m q)
  let F : Fin (m + k) → Fin a ⊕ Fin b := Fin.append (Sum.inl ∘ f) (Sum.inr ∘ g)
  have hF : IsComponentLabelling U F := by
    refine ⟨fun p => ?_, fun S hS x y hxy => ?_⟩
    · induction p using Fin.addCases with
      | left p => simp [F, hl, hf.apply_toPerm]
      | right q => simp [F, hr, hg.apply_toPerm]
    · induction x using Fin.addCases with
      | left x =>
        induction y using Fin.addCases with
        | left y =>
          refine hf.mem_iff (fun p => S (Fin.castAdd k p)) (fun p => ?_) x y ?_
          · rw [← hl, hS]
          · simpa [F] using hxy
        | right y => simp [F] at hxy
      | right x =>
        induction y using Fin.addCases with
        | left y => simp [F] at hxy
        | right y =>
          refine hg.mem_iff (fun q => S (Fin.natAdd m q)) (fun q => ?_) x y ?_
          · rw [← hr, hS]
          · simpa [F] using hxy
  have hFp : ∀ p, F (toPerm (inclusion (Nat.le_add_right m k) β) p) = F p := fun p => by
    induction p using Fin.addCases with
    | left p =>
      rw [show Fin.castAdd k p = Fin.castLE (Nat.le_add_right m k) p from rfl,
        (toPerm_inclusion_apply _ β).1]
      simp [F, show ∀ x : Fin m, Fin.castLE (Nat.le_add_right m k) x = Fin.castAdd k x from
        fun _ => rfl, hf.apply_toPerm]
    | right q => rw [(toPerm_inclusion_apply _ β).2 _ (by simp)]
  have hcount : ∀ z, crossingCount U F z =
      crossingCount β (Sum.inl ∘ f) z + crossingCount γ (Sum.inr ∘ g) z := fun z => by
    rw [crossingCount_mul, crossingCount_inclusion_of_le, crossingCount_shift,
      show F ∘ toPerm (inclusion (Nat.le_add_right m k) β) = F from funext hFp]
    exact congrArg₂ _
      (congrArg (crossingCount β · z) (funext fun p => Fin.append_left _ _ p))
      (congrArg (crossingCount γ · z) (funext fun q => Fin.append_right _ _ q))
  have hdet : IsUnit (Matrix.fromBlocks A 0 0 B).det := by
    refine (exists_isClosureClass_iff hF ?_ ?_ ?_).1 ⟨e, he⟩
    · rintro (i | j)
      · obtain ⟨p, rfl⟩ := hfs i
        exact ⟨Fin.castAdd k p, by simp [F]⟩
      · obtain ⟨q, rfl⟩ := hgs j
        exact ⟨Fin.natAdd m q, by simp [F]⟩
    · intro p
      induction p using Fin.addCases with
      | left p => simp [F, hAd]
      | right q => simp [F, hBd]
    · intro i j hij
      rw [hcount]
      rcases i with i | i <;> rcases j with j | j
      · rw [show (s(Sum.inl i, Sum.inl j) : Sym2 (Fin a ⊕ Fin b)) = (s(i, j)).map Sum.inl from
            rfl, crossingCount_comp β f Sum.inl_injective, Sym2.map_mk,
          crossingCount_eq_zero_of_forall_ne γ (Sum.inr ∘ g) (Sym2.mem_mk_left _ _) (by simp),
          Matrix.fromBlocks_apply₁₁, hAo i j fun e => hij (e ▸ rfl), add_zero]
      · rw [crossingCount_eq_zero_of_forall_ne β (Sum.inl ∘ f) (Sym2.mem_mk_right _ _) (by simp),
          crossingCount_eq_zero_of_forall_ne γ (Sum.inr ∘ g) (Sym2.mem_mk_left _ _) (by simp)]
        simp
      · rw [crossingCount_eq_zero_of_forall_ne β (Sum.inl ∘ f) (Sym2.mem_mk_left _ _) (by simp),
          crossingCount_eq_zero_of_forall_ne γ (Sum.inr ∘ g) (Sym2.mem_mk_right _ _) (by simp)]
        simp
      · rw [show (s(Sum.inr i, Sum.inr j) : Sym2 (Fin a ⊕ Fin b)) = (s(i, j)).map Sum.inr from
            rfl, crossingCount_comp γ g Sum.inr_injective, Sym2.map_mk,
          crossingCount_eq_zero_of_forall_ne β (Sum.inl ∘ f) (Sym2.mem_mk_left _ _) (by simp),
          Matrix.fromBlocks_apply₂₂, hBo i j fun e => hij (e ▸ rfl), zero_add]
  rw [Matrix.det_fromBlocks_zero₁₂] at hdet
  exact ⟨(exists_isClosureClass_iff hf hfs hAd hAo).2 (isUnit_of_mul_isUnit_left hdet),
    (exists_isClosureClass_iff hg hgs hBd hBo).2 (isUnit_of_mul_isUnit_right hdet)⟩

end BraidGroup

open BraidGroup

namespace SphereYClass

variable {n : ℕ}

open Classical in
/-- The `Y_n`-class of a basis element of the classes of homology spheres, zero elsewhere. -/
def classValue (n : ℕ) (v : HomologySphereClass →₀ ℚ) : WithZero (SphereYClass n) :=
  if h : ∃ c, Finsupp.single c 1 = v then (ofClass n h.choose : WithZero (SphereYClass n)) else 0

theorem classValue_single (c : HomologySphereClass) :
    classValue n (Finsupp.single c 1) = (ofClass n c : WithZero (SphereYClass n)) := by
  rw [classValue, dif_pos ⟨c, rfl⟩]
  exact congrArg _ (congrArg _ (Finsupp.single_left_injective one_ne_zero
    (Exists.choose_spec (⟨c, rfl⟩ : ∃ d, Finsupp.single d (1 : ℚ) = Finsupp.single c 1))))

theorem classValue_zero : classValue n 0 = 0 :=
  dif_neg fun ⟨_, h⟩ => one_ne_zero (Finsupp.single_eq_zero.1 h)

theorem classValue_closureClass_ne_zero_iff {m : ℕ} {β : BraidGroup m} {φ : Fin m → ℤ} :
    classValue n (closureClass β φ) ≠ 0 ↔ ∃ c, IsClosureClass β φ c := by
  by_cases h : ∃ c, IsClosureClass β φ c
  · obtain ⟨c, hc⟩ := h
    simpa [hc.closureClass_eq, classValue_single] using ⟨c, hc⟩
  · simp [closureClass_of_not h, classValue_zero, h]

/-- For positive `n` the class presented by a closed braid with numbers is a surgery valuation. -/
def closureValuation [CommMonoid (SphereYClass n)] (hn : 1 ≤ n)
    (hone : (1 : SphereYClass n) = mk n OrientedHomologySphere.sphere)
    (hside : ∀ (m k : ℕ) (β : BraidGroup m) (φ : Fin m → ℤ) (γ : BraidGroup k) (ψ : Fin k → ℤ)
      (c d e : HomologySphereClass), IsClosureClass β φ c → IsClosureClass γ ψ d →
      IsClosureClass (inclusion (Nat.le_add_right m k) β * shift m le_rfl γ) (Fin.append φ ψ) e →
        ofClass n c * ofClass n d = ofClass n e) :
    SurgeryValuation n (WithZero (SphereYClass n)) where
  val β φ := classValue n (closureClass β φ)
  val_conj β g φ := congrArg _ (closureClass_conj β g φ)
  val_stabilization β φ o := congrArg _ (closureClass_stabilization β φ o)
  val_slide X u φ := congrArg _ (closureClass_pairSlide _ X u φ)
  val_pair {m} β φ v f := by
    have := closureClass_pair β φ v (e := 1) (.inl rfl) f
    rw [show (2 * 1 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at this
    exact congrArg _ this
  val_sideBySide {m k} β φ γ ψ := by
    by_cases h : (∃ c, IsClosureClass β φ c) ∧ ∃ d, IsClosureClass γ ψ d
    · obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h
      obtain ⟨M, N, P, -, -, -, hP⟩ := hc.exists_isOrientedConnectedSum hd
      simp only [hc.closureClass_eq, hd.closureClass_eq, hP.closureClass_eq, classValue_single,
        ← WithZero.coe_mul, hside m k β φ γ ψ c d P.toClass hc hd hP]
    · rw [closureClass_of_not (mt exists_isClosureClass_sideBySide_iff.1 h), classValue_zero]
      rcases not_and_or.1 h with h | h <;>
        simp [closureClass_of_not h, classValue_zero]
  val_empty := by
    rw [isClosureClass_sphere.closureClass_eq, classValue_single, ofClass_toClass, ← hone,
      WithZero.coe_one]
  val_one_strand := by
    have h : IsClosureClass (inclusion (0 : ℕ).le_succ (1 : BraidGroup 0))
        (Fin.snoc Fin.elim0 1) OrientedHomologySphere.sphere.toClass :=
      (isClosureClass_inclusion (.inl rfl)).2 isClosureClass_sphere
    rw [map_one, show (Fin.snoc Fin.elim0 1 : Fin 1 → ℤ) = fun _ => 1 from
      funext fun p => by rw [Fin.eq_zero p]; rfl] at h
    rw [h.closureClass_eq, classValue_single, ofClass_toClass, ← hone, WithZero.coe_one]
  val_ne_zero_iff {m β} hβ {φ A} hd ho :=
    classValue_closureClass_ne_zero_iff.trans (exists_isClosureClass_iff
      (isComponentLabelling_of_injective ⟨β, hβ⟩ Function.injective_id) Function.surjective_id
      hd ho)
  val_eq_zero {m β φ} h := by
    rw [closureClass_of_not fun ⟨c, hc⟩ => h (funext hc.apply_toPerm), classValue_zero]
  val_mul_deep β _ hx φ :=
    apply_closureClass_mul_of_respects_ofClass hn (classValue n)
      (fun c c' e => by rw [classValue_single, classValue_single, e]) β hx φ

/-- The valuation of a braid that presents a class is that class. -/
theorem val_closureValuation [CommMonoid (SphereYClass n)] {hn hone hside} {m : ℕ}
    {β : BraidGroup m} {φ : Fin m → ℤ} {c : HomologySphereClass} (h : IsClosureClass β φ c) :
    (closureValuation (n := n) hn hone hside).val β φ = (ofClass n c : WithZero _) := by
  show classValue n (closureClass β φ) = _
  rw [h.closureClass_eq, classValue_single]

/-- Every class is a value. -/
theorem exists_val_closureValuation [CommMonoid (SphereYClass n)] {hn hone hside}
    (a : SphereYClass n) : ∃ (m : ℕ) (β : BraidGroup m) (φ : Fin m → ℤ),
      (closureValuation (n := n) hn hone hside).val β φ = (a : WithZero _) := by
  obtain ⟨c, rfl⟩ := ofClass_surjective n a
  obtain ⟨m, β, φ, -, h⟩ := exists_isClosureClass c
  exact ⟨m, β, φ, val_closureValuation h⟩

end SphereYClass

end Canon
