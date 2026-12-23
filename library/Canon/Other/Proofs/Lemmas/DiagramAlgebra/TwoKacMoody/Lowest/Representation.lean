import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Inverse
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Comparison
import Canon.Other.Proofs.QuantumGroup.GeneralizedCartanMatrix
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The lowest representation of a 2-Kac–Moody algebra

Let `lam` be a weight on which the coroot of each colour `i` is minus the degree of `a i`. A family
of modules over the cyclotomic quotients has weight `x` when at each number of strands it lives on
one weight `μ` with `lam + μ = x`, is finite dimensional and is zero from some number of strands on.
On these families the action of induction and restriction is a representation.

## Main definitions

* `Canon.KLR.Cyclotomic.HasWeight`: the families of a given weight.

## Main statements

* `Canon.KLR.Cyclotomic.lowest_isRepresentation`: the action is a representation.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra InductionPart SignedIndex

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {a : I → Polynomial k} {X : Type*} [AddCommGroup X]
  (R : GeneralizedRootDatum D.toGeneralizedCartanMatrix X) (lam : X)

namespace Cyclotomic

open scoped Classical

/-- The weight of some strands above `lam`. -/
def shiftedWeight (μ : I →₀ ℕ) : X := lam + ∑ j, (μ j : ℤ) • R.root j

lemma shiftedWeight_add_single (μ : I →₀ ℕ) (i : I) :
    shiftedWeight R lam (μ + Finsupp.single i 1) = shiftedWeight R lam μ + R.root i := by
  have h : ∑ j, ((Finsupp.single i 1 : I →₀ ℕ) j : ℤ) • R.root j = R.root i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  simp only [shiftedWeight, Finsupp.add_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib, h,
    add_assoc]

lemma coroot_shiftedWeight (hlam : ∀ i, R.coroot i lam = -((a i).natDegree : ℤ)) (μ : I →₀ ℕ)
    (i : I) : R.coroot i (shiftedWeight R lam μ) = -loopDegree D a i μ := by
  simp [shiftedWeight, loopDegree, hlam, R.coroot_root, CartanDatum.toGeneralizedCartanMatrix,
    sub_eq_add_neg, add_comm]

/-- A family of modules of weight `x`: on one weight at each number of strands, finite dimensional
and zero from some number of strands on. -/
structure HasWeight (M : Modules P a) (x : X) : Prop where
  weight : ∀ n, Subsingleton (M n) ∨ ∃ μ : SizeWeight I n, shiftedWeight R lam μ.1 = x ∧
    ∀ m : M n, weightQuot (P := P) (a := a) μ • m = m
  finite : ∀ n, Module.Finite k (M n)
  bounded : ∃ N, ∀ n, N ≤ n → Subsingleton (M n)

variable {R lam}

lemma subsingleton_induce_succ (i : I) {M : Modules P a} {n : ℕ} (h : Subsingleton (M n)) :
    Subsingleton ((induce i).obj M (n + 1)) := by
  have h0 : ∀ r : induced (addStrandQuot P n a) (M n), r = 0 := fun r =>
    induced_induction (motive := (· = 0)) r rfl (fun u x => by rw [Subsingleton.elim x 0, map_zero])
      fun s t hs ht => by rw [hs, ht, add_zero]
  exact ⟨fun z w => Subtype.ext ((h0 z.1).trans (h0 w.1).symm)⟩

lemma subsingleton_restrict (i : I) {M : Modules P a} {n : ℕ} (h : Subsingleton (M (n + 1))) :
    Subsingleton ((restrict i).obj M n) :=
  ⟨fun z w => Subtype.ext (h.elim z.1 w.1)⟩

lemma weightQuot_smul_induce (i : I) {M : Modules P a} {n : ℕ} {μ : SizeWeight I n}
    (h : ∀ m : M n, weightQuot (P := P) (a := a) μ • m = m) (z : (induce i).obj M (n + 1)) :
    weightQuot (P := P) (a := a) (addWeight μ i) • z = z := by
  have hc : weightQuot (P := P) (a := a) (addWeight μ i) * lastColour n i =
      addStrandQuot P n a (weightQuot μ) * lastColour n i := by
    rw [addStrandQuot_mk, lastColour, ← map_mul, weightIdem_addWeight_mul_colour, map_mul]
  have key : ∀ r : induced (addStrandQuot P n a) (M n),
      weightQuot (P := P) (a := a) (addWeight μ i) •
          mulRight _ (lastColour n i) (commute_lastColour n i) r =
        mulRight _ (lastColour n i) (commute_lastColour n i) r := by
    intro r
    induction r using induced_induction with
    | zero => simp
    | pure u m =>
      rw [mulRight_tmul, smul_tmul, ← mul_assoc, (commute_cyclotomicMk_weightIdem _ u).eq,
        mul_assoc, hc, (commute_lastColour n i _).eq, ← mul_assoc, tmul_mul, h]
    | add s t hs ht => rw [map_add, smul_add, hs, ht]
  refine Subtype.ext ?_
  have h1 := key z.1
  rwa [(mem_inducedPart _).1 z.2] at h1

lemma weight_restrict (i : I) {M : Modules P a} {n : ℕ} {μ : SizeWeight I (n + 1)}
    (h : ∀ m : M (n + 1), weightQuot (P := P) (a := a) μ • m = m) :
    Subsingleton ((restrict i).obj M n) ∨ ∃ ν : SizeWeight I n, addWeight ν i = μ ∧
      ∀ m : (restrict i).obj M n, weightQuot (P := P) (a := a) ν • m = m := by
  by_cases hν : ∃ ν : SizeWeight I n, addWeight ν i = μ
  · obtain ⟨ν, rfl⟩ := hν
    refine Or.inr ⟨ν, rfl, fun m => Subtype.ext ?_⟩
    suffices key : ∀ y : M (n + 1), lastColour (P := P) (a := a) n i • y = y →
        addStrandQuot P n a (weightQuot ν) • y = y from key m.1 m.2
    intro y hy
    conv_lhs => rw [← hy, smul_smul, addStrandQuot_mk, lastColour, ← map_mul,
      ← weightIdem_addWeight_mul_colour, map_mul, mul_smul, ← lastColour, hy]
    exact h y
  · refine Or.inl ?_
    suffices key : ∀ y : M (n + 1), lastColour (P := P) (a := a) n i • y = y → y = 0 from
      ⟨fun z w => Subtype.ext ((key z.1 z.2).trans (key w.1 w.2).symm)⟩
    intro y hy
    have h0 : weightQuot (P := P) (a := a) μ * lastColour n i = 0 := by
      let := Fintype.ofFinite (SizeWeight I n)
      rw [← addStrandQuot_lowerIdem_mul, lowerIdem,
        Finset.sum_eq_zero fun ν _ => if_neg fun e => hν ⟨ν, e⟩, map_zero, zero_mul]
    rw [← h y, ← hy, smul_smul, h0, zero_smul]

lemma finite_restrict (i : I) {M : Modules P a} {n : ℕ} (h : Module.Finite k (M (n + 1))) :
    Module.Finite k ((restrict i).obj M n) := by
  let f : (restrict i).obj M n →ₗ[k] M (n + 1) :=
    { toFun := fun z => z.1
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => by
        show addStrandQuot P n a (algebraMap k _ r) • (show M (n + 1) from z.1) =
          algebraMap k (CyclotomicAlgebra P (n + 1) a) r • (show M (n + 1) from z.1)
        rw [AlgHom.commutes] }
  exact Module.Finite.of_injective f fun z w h => Subtype.ext h

lemma map_weight_restrict (i : I) {M : Modules P a} {x : X} (hM : HasWeight R lam M x) :
    HasWeight R lam ((restrict i).obj M) (x + -R.root i) where
  weight n := by
    rcases hM.weight (n + 1) with h | ⟨μ, hx, h⟩
    · exact .inl (subsingleton_restrict i h)
    · rcases weight_restrict i h with h' | ⟨ν, rfl, h'⟩
      · exact .inl h'
      · refine .inr ⟨ν, ?_, h'⟩
        rw [← hx, show (addWeight ν i).1 = ν.1 + Finsupp.single i 1 from rfl,
          shiftedWeight_add_single, add_neg_cancel_right]
  finite n := finite_restrict i (hM.finite (n + 1))
  bounded := by
    obtain ⟨N, hN⟩ := hM.bounded
    exact ⟨N, fun n hn => subsingleton_restrict i (hN (n + 1) (by omega))⟩

variable [∀ n, Module.Finite k (CyclotomicAlgebra P n a)]

lemma finite_induce (i : I) {M : Modules P a} {n : ℕ} [Module.Finite k (M n)] :
    Module.Finite k ((induce i).obj M (n + 1)) := by
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule k (M n)).FG)
  have hgen : Submodule.span (CyclotomicAlgebra P (n + 1) a) (gen₁ i M '' (S : Set (M n))) =
      (⊤ : Submodule _ ((induce i).obj M (n + 1))) := by
    let T := Submodule.span (CyclotomicAlgebra P (n + 1) a) (gen₁ i M '' (S : Set (M n)))
    have hall (x : M n) : gen₁ i M x ∈ T := by
      have hx : x ∈ Submodule.span k (S : Set (M n)) := hS ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
      | zero =>
        rw [show gen₁ i M (0 : M n) = 0 from
          map_zero (unitElem (M n) (commute_lastColour n i) (lastColour_mul_self n i))]
        exact T.zero_mem
      | add y z _ _ hy hz =>
        rw [show gen₁ i M (y + z) = gen₁ i M y + gen₁ i M z from
          map_add (unitElem (M n) (commute_lastColour n i) (lastColour_mul_self n i)) y z]
        exact T.add_mem hy hz
      | smul r y _ hy =>
        exact (gen₁_smul i M (algebraMap k _ r) y).symm ▸ T.smul_mem _ hy
    refine eq_top_iff.2 fun z _ => ?_
    have key : ∀ r : induced (addStrandQuot P n a) (M n),
        ∃ t ∈ T, t.1 = mulRight _ (lastColour n i) (commute_lastColour n i) r := by
      intro r
      induction r using induced_induction with
      | zero => exact ⟨0, T.zero_mem, (map_zero _).symm⟩
      | pure u m =>
        exact ⟨u • gen₁ i M m, T.smul_mem u (hall m),
          (tmul_mul_eq_smul_unitElem (commute_lastColour n i) (lastColour_mul_self n i) u
            m).symm.trans
            (mulRight_tmul _ _ _ _).symm⟩
      | add s t hs ht =>
        obtain ⟨p, hp, hp'⟩ := hs
        obtain ⟨q, hq, hq'⟩ := ht
        exact ⟨p + q, T.add_mem hp hq, by rw [map_add, ← hp', ← hq']; rfl⟩
    obtain ⟨t, ht, ht'⟩ := key z.1
    rw [(mem_inducedPart _).1 z.2] at ht'
    exact (Subtype.ext ht' : t = z) ▸ ht
  have : Module.Finite (CyclotomicAlgebra P (n + 1) a) ((induce i).obj M (n + 1)) :=
    ⟨hgen ▸ Submodule.fg_span (S.finite_toSet.image _)⟩
  exact Module.Finite.trans (CyclotomicAlgebra P (n + 1) a) _

lemma map_weight_induce (i : I) {M : Modules P a} {x : X} (hM : HasWeight R lam M x) :
    HasWeight R lam ((induce i).obj M) (x + R.root i) where
  weight n := by
    cases n with
    | zero => exact .inl (inferInstanceAs (Subsingleton (induceObj i M 0)))
    | succ n =>
      rcases hM.weight n with h | ⟨μ, hx, h⟩
      · exact .inl (subsingleton_induce_succ i h)
      · refine .inr ⟨addWeight μ i, ?_, weightQuot_smul_induce i h⟩
        rw [← hx, show (addWeight μ i).1 = μ.1 + Finsupp.single i 1 from rfl,
          shiftedWeight_add_single]
  finite n := by
    cases n with
    | zero =>
      have : Subsingleton ((induce i).obj M 0) := inferInstanceAs (Subsingleton (induceObj i M 0))
      exact inferInstance
    | succ n =>
      have := hM.finite n
      exact finite_induce i
  bounded := by
    obtain ⟨N, hN⟩ := hM.bounded
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact subsingleton_induce_succ i (hN n (by omega))

omit [∀ n, Module.Finite k (CyclotomicAlgebra P n a)]

variable (hlam : ∀ i, R.coroot i lam = -((a i).natDegree : ℤ)) (hmonic : ∀ i, (a i).Monic)
  {M : Modules P a} {x : X} (hM : HasWeight R lam M x)

include hlam hmonic hM

/-- The comparison at each number of strands is bijective on a family of weight `x`. -/
lemma bijective_comparison_level (i : I) (n : ℕ) :
    Function.Bijective
      fun p : ((lowestAction P a).G (pos i)).obj (((lowestAction P a).G (neg i)).obj M) n ×
          (Fin (-R.coroot i x).toNat → M n) =>
        (((lowestAction P a).sigma i i M n).hom p.1 +
          ∑ l : Fin (-R.coroot i x).toNat, ((lowestAction P a).dottedUnit i l M n).hom (p.2 l),
        fun l : Fin (R.coroot i x).toNat =>
          ((lowestAction P a).dottedCounit i l M n).hom p.1) := by
  rcases hM.weight n with h | ⟨μ, hx, hμ⟩
  · have : Subsingleton
        (((lowestAction P a).G (pos i)).obj (((lowestAction P a).G (neg i)).obj M) n) := by
      cases n with
      | zero => exact inferInstanceAs (Subsingleton (induceObj i ((restrict i).obj M) 0))
      | succ n => exact subsingleton_induce_succ i (subsingleton_restrict i h)
    have : Subsingleton
        (((lowestAction P a).G (neg i)).obj (((lowestAction P a).G (pos i)).obj M) n) :=
      subsingleton_restrict i (subsingleton_induce_succ i h)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨0, Subsingleton.elim _ z⟩⟩
  · cases n with
    | zero =>
      have h0 : μ.1 = 0 := by
        have := μ.2
        exact Finsupp.ext fun j => by
          rw [← Finsupp.count_toMultiset μ.1 j, Multiset.card_eq_zero.1 this, Multiset.count_zero,
            Finsupp.zero_apply]
      have hN : R.coroot i x = -((a i).natDegree : ℤ) := by
        rw [← hx, coroot_shiftedWeight R lam hlam, h0]
        simp [loopDegree]
      rw [hN]
      exact bijective_comparison_zero M (hmonic i)
    | succ n =>
      exact bijective_comparison_succ M (hmonic i) μ hμ
        (by rw [← hx, coroot_shiftedWeight R lam hlam])

/-- The comparison of one colour has an inverse. -/
lemma exists_isInverse (i : I) :
    ∃ e : (lowestAction P a).Entries i M,
      TwoKacMoody.Action.IsInverse (R.coroot i x) e := by
  refine (lowestAction P a).exists_isInverse_of_bijective_comp _ i M fun L => ?_
  let lin (n : ℕ) := LinearMap.prod
    (((lowestAction P a).sigma i i M n).hom ∘ₗ LinearMap.fst _ _
        (Fin (-R.coroot i x).toNat → M n) +
      ∑ l : Fin (-R.coroot i x).toNat, ((lowestAction P a).dottedUnit i l M n).hom ∘ₗ
        LinearMap.proj l ∘ₗ LinearMap.snd _ _ (Fin (-R.coroot i x).toNat → M n))
    (LinearMap.pi fun l : Fin (R.coroot i x).toNat =>
      ((lowestAction P a).dottedCounit i l M n).hom ∘ₗ LinearMap.fst _ _ _)
  have hlin (n : ℕ) : Function.Bijective (lin n) := by
    refine (congrArg Function.Bijective (funext fun p => ?_)).mp
      (bijective_comparison_level hlam hmonic hM i n)
    simp [lin]
    rfl
  let E (n : ℕ) := LinearEquiv.ofBijective (lin n) (hlin n)
  have hev (n : ℕ) (y : L n) (p) :
      lin n (evalAt y p.1, fun l => evalAt y (p.2 l)) =
        (evalAt y ((lowestAction P a).comparisonComp _ i M L p).1,
          fun l => evalAt y (((lowestAction P a).comparisonComp _ i M L p).2 l)) := by
    refine Prod.ext ?_ rfl
    refine Eq.trans ?_ ((map_add (evalAt y) _ _).trans
      (congrArg₂ (· + ·) rfl (map_sum (evalAt y) _ _))).symm
    simp [lin]
    rfl
  refine ⟨fun p q hpq => ?_, fun t => ?_⟩
  · have key (n : ℕ) (y : L n) := (hlin n).1 ((hev n y p).trans
      ((congrArg (fun r => (evalAt y r.1, fun l => evalAt y (r.2 l))) hpq).trans (hev n y q).symm))
    exact Prod.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun y =>
        congrArg Prod.fst (key n y)))
      (funext fun l => funext fun n => ModuleCat.hom_ext (LinearMap.ext fun y =>
        congrFun (congrArg Prod.snd (key n y)) l))
  · let pre (n : ℕ) := (E n).symm.toLinearMap ∘ₗ
      LinearMap.prod (t.1 n).hom (LinearMap.pi fun l => (t.2 l n).hom)
    let p : (L ⟶ _) × (Fin (-R.coroot i x).toNat → (L ⟶ M)) :=
      (fun n => ModuleCat.ofHom (LinearMap.fst _ _ _ ∘ₗ pre n),
        fun l n => ModuleCat.ofHom (LinearMap.proj l ∘ₗ LinearMap.snd _ _ _ ∘ₗ pre n))
    have hp (n : ℕ) (y : L n) :
        lin n (evalAt y p.1, fun l => evalAt y (p.2 l)) =
          ((t.1 n).hom y, fun l => (t.2 l n).hom y) :=
      (E n).apply_symm_apply _
    refine ⟨p, Prod.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_))
      (funext fun l => funext fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_))⟩
    · exact congrArg Prod.fst ((hev n y p).symm.trans (hp n y))
    · exact congrFun (congrArg Prod.snd ((hev n y p).symm.trans (hp n y))) l

omit hlam hmonic hM

/-- The comparison of two colours is an isomorphism. -/
lemma isIso_sigma {i j : I} (h : i ≠ j) : IsIso ((lowestAction P a).sigma i j M) := by
  rw [CategoryTheory.isIso_pi_iff]
  intro n
  rw [ConcreteCategory.isIso_iff_bijective]
  cases n with
  | zero => exact bijective_sigma_zero M h
  | succ n => exact bijective_sigma_succ M h

variable [∀ n, Module.Finite k (CyclotomicAlgebra P n a)]

variable (P a) in
include hlam hmonic in
/-- Induction and restriction of the cyclotomic quotients give a representation. -/
theorem lowest_isRepresentation :
    (lowestAction P a).IsRepresentation R P.Q (HasWeight R lam) where
  map_weight s {_ _} h := match s with
    | pos i => map_weight_induce i h
    | neg i => map_weight_restrict i h
  zigzag_pos i {M _} _ := lowest_zigzag_pos i M
  zigzag_neg i {M _} _ := lowest_zigzag_neg i M
  nilHecke_left i {M _} _ := lowest_nilHecke_left i M
  nilHecke_right i {M _} _ := lowest_nilHecke_right i M
  dotSlide_left _ _ h {M _} _ := lowest_dotSlide_left M h
  dotSlide_right _ _ h {M _} _ := lowest_dotSlide_right M h
  cross_square i j {M _} _ := lowest_cross_square i j M
  braid i j l h {M _} _ := lowest_braid i j l M h
  braid_difference _ _ h {M _} _ := lowest_braid_difference M h
  isIso_sigma _ _ h {_ _} _ := isIso_sigma h
  exists_inverse i {_ _} h := exists_isInverse hlam hmonic h i

end Cyclotomic

end Canon.KLR

end
