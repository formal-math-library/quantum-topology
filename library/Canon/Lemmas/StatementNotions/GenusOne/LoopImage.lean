/-
The image of the algebra of a loop in the quantum group.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeRelations
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho
import Canon.Lemmas.StatementNotions.GenusOne.LoopEntries
import Canon.Lemmas.StatementNotions.GenusOne.LowestVectors

/-!
# The image of the algebra of a loop in the quantum group

* `StatementNotions.GenusOne.HalfRMatrix.entriesOf_matrix_mem_evenPart`: the entries of `R₂₁ R` lie in
  the even part of `U`.
* `StatementNotions.GenusOne.HalfRMatrix.mem_evenPart`: they generate it up to the `K_(2 x)`.
-/

open TensorProduct
open QuantumGroup ChainFactorization ClassicalCharacterVariety
open FurtherTheory.CharacterVariety
open Uq.latticeSpecialization (K_mul_K K_zero K_mul_E K_mul_F)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A product of the `E_i` between two torus elements lies in the even part. -/
theorem K_mul_prod_E_mem_evenPart (w : List I) (x : Λ) :
    Uq.latticeSpecialization.K ℂ G.weightDatum q (-x) *
      ((w.map (Uq.latticeSpecialization.E ℂ G.weightDatum q)).prod *
        Uq.latticeSpecialization.K ℂ G.weightDatum q (-(x + Finsupp.linearCombination ℕ G.root
          (w.map fun i => Finsupp.single i 1).sum))) ∈ evenPart G q := by
  have hK : ∀ z : Λ, Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • z) ∈ evenPart G q :=
    fun z => Algebra.subset_adjoin (Set.mem_union_right _ ⟨z, rfl⟩)
  induction w generalizing x with
  | nil =>
    have h : -x + -(x + 0) = 2 • -x := by abel
    rw [List.map_nil, List.map_nil, List.prod_nil, List.sum_nil, map_zero, one_mul, K_mul_K, h]
    exact hK _
  | cons i w ih =>
    set s := (w.map fun i => Finsupp.single i 1).sum with hs
    set W := (w.map (Uq.latticeSpecialization.E ℂ G.weightDatum q)).prod with hW
    have h1 : Uq.latticeSpecialization.K ℂ G.weightDatum q (-x) =
        Uq.latticeSpecialization.K ℂ G.weightDatum q (-G.root i) *
          Uq.latticeSpecialization.K ℂ G.weightDatum q (-(x - G.root i)) := by
      rw [K_mul_K]
      congr 1
      abel
    have h2 : Uq.latticeSpecialization.K ℂ G.weightDatum q (-(x + Finsupp.linearCombination ℕ G.root
          (Finsupp.single i 1 + s))) =
        Uq.latticeSpecialization.K ℂ G.weightDatum q (-(x - G.root i +
          Finsupp.linearCombination ℕ G.root s)) *
          Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • -G.root i) := by
      rw [K_mul_K, map_add, Finsupp.linearCombination_single, one_smul]
      congr 1
      abel
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, h2, mul_assoc, ← mul_assoc,
      K_mul_E, smul_mul_assoc]
    refine Subalgebra.smul_mem _ ?_ _
    have h3 := mul_mem (mul_mem (show Uq.latticeSpecialization.E ℂ G.weightDatum q i *
        Uq.latticeSpecialization.K ℂ G.weightDatum q (-G.root i) ∈ evenPart G q from
      Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩)))
        (ih (x - G.root i))) (hK (-G.root i))
    rw [h1]
    simpa only [mul_assoc] using h3

namespace HalfRMatrix

variable (P : HalfRMatrix G q)

/-- The terms of the entries of `R₂₁ R` lie in the even part. -/
theorem f_mul_K_mul_mem_evenPart (m n : P.ι) (x : Λ) :
    P.f m * Uq.latticeSpecialization.K ℂ G.weightDatum q (-x) *
      (P.e n * Uq.latticeSpecialization.K ℂ G.weightDatum q
        (-(x + Finsupp.linearCombination ℕ G.root (P.deg n)))) ∈ evenPart G q := by
  rw [mul_assoc]
  refine mul_mem ?_ ?_
  · have h : P.f m ∈ Submodule.span ℂ (P.f '' {j | P.deg j = P.deg m}) :=
      Submodule.subset_span ⟨m, rfl, rfl⟩
    rw [P.span_f] at h
    refine (Submodule.span_le (p := Subalgebra.toSubmodule (evenPart G q))).2 ?_ h
    rintro _ ⟨w, -, rfl⟩
    refine Subalgebra.list_prod_mem _ fun u hu => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
  · have h : P.e n ∈ Submodule.span ℂ (P.e '' {j | P.deg j = P.deg n}) :=
      Submodule.subset_span ⟨n, rfl, rfl⟩
    rw [P.span_e] at h
    generalize P.e n = a at h
    induction h using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨w, hw, rfl⟩ := ha
      rw [← hw]
      exact K_mul_prod_E_mem_evenPart w x
    | zero => rw [zero_mul, mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul, mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc, mul_smul_comm]; exact Subalgebra.smul_mem _ ha c

variable {P}

/-- **The entries of `R₂₁ R` lie in the even part.** -/
theorem entriesOf_matrix_mem_evenPart (V : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (P.matrix V) ξ ∈ evenPart G q := by
  refine entriesOf_matrix_mem (S := Subalgebra.toSubmodule (evenPart G q)) fun m x n y h => ?_
  obtain rfl : y = x + Finsupp.linearCombination ℕ G.root (P.deg n) := by
    by_contra hy
    refine h (LinearMap.ext fun u => ?_)
    change V.obj.ρ _ (V.obj.proj x (V.obj.ρ _ (V.obj.proj y u))) = 0
    rw [V.obj.proj_of_mem_of_ne (P.lower_mem_weight V n (V.obj.proj_mem y u))
      fun hx => hy (by rw [← hx, sub_add_cancel]), map_zero]
  exact P.f_mul_K_mul_mem_evenPart m n x

end HalfRMatrix

omit [Fintype I] in
/-- The empty word is the only one of its degree. -/
theorem eq_nil_of_sum_single_eq {w : List I}
    (h : (w.map fun i => Finsupp.single i 1).sum =
      (([] : List I).map fun i => Finsupp.single i (1 : ℕ)).sum) : w = [] := by
  cases w with
  | nil => rfl
  | cons j w =>
    have := DFunLike.congr_fun h j
    simp at this

omit [Fintype I] in
/-- The word of one letter is the only one of its degree. -/
theorem eq_of_sum_single_eq {i : I} {w : List I}
    (h : (w.map fun i => Finsupp.single i 1).sum =
      ([i].map fun i => Finsupp.single i (1 : ℕ)).sum) :
    w = [i] := by
  rw [List.map_singleton, List.sum_singleton] at h
  cases w with
  | nil => exact absurd h.symm (by simp)
  | cons j w =>
    rw [List.map_cons, List.sum_cons] at h
    have h1 : j = i := by
      by_contra hji
      have := DFunLike.congr_fun h j
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at this
      omega
    subst h1
    rw [eq_nil_of_sum_single_eq (add_eq_left.1 h)]

namespace HalfRMatrix

variable {P : HalfRMatrix G q} (hq : G.IsFrobeniusOrder q)

/-- **The torus elements of dominant weights are entries** of `R₂₁ R`. -/
theorem exists_entriesOf_eq_K {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) (a : ℂ), a ≠ 0 ∧
      entriesOf (P.matrix V) ξ = a • Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • x) := by
  obtain ⟨V, v, c, hv, hcv, hc, hlow⟩ := exists_lowest G q hx
  have h1 : (([] : List I).map fun i =>
      RestrictedUq.F (RootDatum.rootLattice G.cartan) ℂ q i 1).prod ≠ 0 := by
    intro h0
    have h2 := LinearMap.congr_fun (congrArg V.obj.ρ (congrArg
      (RestrictedUq.ofRootLattice G.latticeDatum ℂ q) h0)) v
    rw [List.map_nil, List.prod_nil, map_one, map_one, map_zero, map_zero, Module.End.one_apply,
      LinearMap.zero_apply] at h2
    rw [h2, map_zero] at hcv
    exact zero_ne_one hcv
  obtain ⟨ξ, a, ha, h⟩ := exists_entriesOf_matrix_eq (P := P) (V := V) hv hc
    (w₁ := []) (w₂ := []) (fun _ => eq_nil_of_sum_single_eq) (fun _ => eq_nil_of_sum_single_eq)
    h1 h1 (fun μ ν hbot hs => by
      have hν := hlow ν hbot
      subst hν
      rw [map_zero, sub_zero, left_eq_add] at hs
      exact ⟨linearCombination_root_injective G (hs.trans (map_zero _).symm), rfl⟩)
    (by simp [hcv])
  refine ⟨V, ξ, a, ha, h.trans ?_⟩
  simp only [List.map_nil, List.prod_nil, List.sum_nil, map_zero, one_mul, sub_zero, K_mul_K,
    neg_neg, two_nsmul]

include hq in
/-- **The generators are entries** of `R₂₁ R`, up to torus elements of a weight that pairs to `2`
with the simple coroots. -/
theorem exists_entriesOf_eq_generator {x : Λ} (hx : ∀ i, G.coroot i x = 2) (i : I) :
    (∃ (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) (a : ℂ), a ≠ 0 ∧
      entriesOf (P.matrix V) ξ = a • (Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • x) *
        Uq.latticeSpecialization.F ℂ G.weightDatum q i)) ∧
    ∃ (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) (a : ℂ), a ≠ 0 ∧
      entriesOf (P.matrix V) ξ = a • (Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • x) *
        (Uq.latticeSpecialization.E ℂ G.weightDatum q i *
          Uq.latticeSpecialization.K ℂ G.weightDatum q (-G.root i))) := by
  obtain ⟨V, v, c, hv, hcv, hc, hlow⟩ := exists_lowest G q (x := x) fun i => by
    rw [hx]
    norm_num
  have hne := apply_F_apply_E_ne_zero hq hv hcv hlow (hx i)
  have h1 : (([] : List I).map fun i =>
      RestrictedUq.F (RootDatum.rootLattice G.cartan) ℂ q i 1).prod ≠ 0 := by
    intro h0
    have h2 := LinearMap.congr_fun (congrArg V.obj.ρ (congrArg
      (RestrictedUq.ofRootLattice G.latticeDatum ℂ q) h0)) v
    rw [List.map_nil, List.prod_nil, map_one, map_one, map_zero, map_zero, Module.End.one_apply,
      LinearMap.zero_apply] at h2
    rw [h2, map_zero] at hcv
    exact zero_ne_one hcv
  have h2 : (([i] : List I).map fun i =>
      RestrictedUq.F (RootDatum.rootLattice G.cartan) ℂ q i 1).prod ≠ 0 := by
    intro h0
    have h2 := congrArg V.obj.ρ (congrArg (RestrictedUq.ofRootLattice G.latticeDatum ℂ q) h0)
    rw [List.map_singleton, List.prod_singleton, RestrictedUq.ofRootLattice_F, map_zero,
      map_zero] at h2
    rw [h2, LinearMap.zero_apply, map_zero] at hne
    exact hne rfl
  constructor
  · obtain ⟨ξ, a, ha, h⟩ := exists_entriesOf_matrix_eq (P := P) (V := V) hv
      (c := c ∘ₗ V.obj.ρ (RestrictedUq.F _ ℂ q i 1)) (s := -x + G.root i)
      (fun z hz w hw => hc (z - 1 • G.root i) (fun h => hz (by
        rw [one_smul] at h
        rw [← h, sub_add_cancel])) _ (V.obj.F_mem i 1 _ _ hw))
      (w₁ := [i]) (w₂ := []) (fun _ => eq_of_sum_single_eq) (fun _ => eq_nil_of_sum_single_eq) h2 h1
      (fun μ ν hbot hs => by
        have hν := hlow ν hbot
        subst hν
        rw [map_zero, sub_zero, add_right_inj] at hs
        refine ⟨linearCombination_root_injective G (hs.symm.trans ?_), rfl⟩
        simp)
      (by simpa [RestrictedUq.ofRootLattice_E] using hne)
    refine ⟨V, ξ, a * ((q ^ (-G.weightDatum.pairing i (2 • x)) : ℂˣ)⁻¹ : ℂˣ),
      mul_ne_zero ha (Units.ne_zero _), h.trans ?_⟩
    rw [K_mul_F, smul_smul, mul_assoc a, Units.inv_mul, mul_one]
    simp only [List.map_nil, List.prod_nil, List.sum_nil, map_zero, one_mul, sub_zero, neg_neg,
      List.map_singleton, List.prod_singleton, mul_assoc, K_mul_K, two_nsmul]
  · have hu : V.obj.ρ (RestrictedUq.E _ ℂ q i 1) v ∈ V.obj.weight (-x + G.root i) := by
      simpa using V.obj.E_mem i 1 _ _ hv
    obtain ⟨ξ, a, ha, h⟩ := exists_entriesOf_matrix_eq (P := P) (V := V) hu hc
      (w₁ := []) (w₂ := [i]) (fun _ => eq_nil_of_sum_single_eq) (fun _ => eq_of_sum_single_eq) h1 h2
      (fun μ ν hbot hs => by
        have hμ := hlow μ (by rwa [sub_eq_of_eq_add hs])
        subst hμ
        rw [map_zero, add_zero, add_sub_assoc, left_eq_add, sub_eq_zero] at hs
        refine ⟨rfl, linearCombination_root_injective G (hs.symm.trans ?_)⟩
        simp)
      (by simpa [RestrictedUq.ofRootLattice_F] using hne)
    refine ⟨V, ξ, a * ((q ^ (G.weightDatum.pairing i x) : ℂˣ)⁻¹ : ℂˣ),
      mul_ne_zero ha (Units.ne_zero _), h.trans ?_⟩
    have h3 : Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • x) =
        Uq.latticeSpecialization.K ℂ G.weightDatum q x *
          Uq.latticeSpecialization.K ℂ G.weightDatum q x := by
      rw [K_mul_K, two_nsmul]
    rw [h3, mul_assoc (Uq.latticeSpecialization.K ℂ G.weightDatum q x), ← mul_assoc
      (Uq.latticeSpecialization.K ℂ G.weightDatum q x) (Uq.latticeSpecialization.E ℂ _ q i),
      K_mul_E, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc a, Units.inv_mul, mul_one,
      mul_assoc (Uq.latticeSpecialization.E ℂ _ q i), K_mul_K]
    have h4 : -(-x + G.root i) = x + -G.root i := by abel
    simp [h4]

include hq in
/-- **The image of the algebra of a loop** under the map to `U` that belongs to `R₂₁ R` lies in the
even part, contains the torus elements `K_(2 x)` for dominant `x`, and contains every element of the
even part up to such a factor. -/
theorem mem_evenPart {D : RibbonDatum G ℂ q} {g : ℕ} {l : SurfaceLoop g}
    {φ : loopSubalgebra D g l →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hφ : IsLoopMap P.matrix φ) :
    (∀ a, φ a ∈ evenPart G q) ∧
      (∀ x, (∀ i, 0 ≤ G.coroot i x) →
        Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • x) ∈ φ.range) ∧
      ∀ u ∈ evenPart G q, ∃ x, (∀ i, 0 ≤ G.coroot i x) ∧
        Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • x) * u ∈ φ.range := by
  have hrange : ∀ {V : FreeLusztigRep G ℂ q} {ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)} {a : ℂ}
      {u : Uq.latticeSpecialization ℂ G.weightDatum q}, a ≠ 0 →
      entriesOf (P.matrix V) ξ = a • u → u ∈ φ.range := by
    intro V ξ a u ha h
    have h1 : a⁻¹ • entriesOf (P.matrix V) ξ ∈ φ.range :=
      Subalgebra.smul_mem _ ((AlgHom.mem_range φ).2 ⟨_, hφ V ξ⟩) _
    rwa [h, smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
  have hK : ∀ x, (∀ i, 0 ≤ G.coroot i x) →
      Uq.latticeSpecialization.K ℂ G.weightDatum q (2 • x) ∈ φ.range := fun x hx => by
    obtain ⟨V, ξ, a, ha, h⟩ := exists_entriesOf_eq_K (P := P) hx
    exact hrange ha h
  refine ⟨fun a => ?_, hK, fun u hu => ?_⟩
  · obtain ⟨a, ha⟩ := a
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨V, ξ, rfl⟩ := ha
      rw [hφ]
      exact entriesOf_matrix_mem_evenPart V ξ
    | algebraMap c => exact (φ.commutes c).symm ▸ Subalgebra.algebraMap_mem _ c
    | add a b ha hb iha ihb => exact (map_add φ ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ add_mem iha ihb
    | mul a b ha hb iha ihb => exact (map_mul φ ⟨a, ha⟩ ⟨b, hb⟩).symm ▸ mul_mem iha ihb
  · let K := Uq.latticeSpecialization.K ℂ G.weightDatum q
    have hKK : ∀ x y, K x * K y = K (x + y) := K_mul_K
    let r : Λ := ∑ i, G.cartan.twoRho i • G.root i
    have hr : ∀ i, G.coroot i r = 2 := fun i => G.coroot_sum_twoRho_smul_root i
    -- the generators
    have hgen : ∀ a ∈ Set.range (Uq.latticeSpecialization.F ℂ G.weightDatum q) ∪
        Set.range (fun i => Uq.latticeSpecialization.E ℂ G.weightDatum q i * K (-G.root i)) ∪
        Set.range (fun x => K (2 • x)),
        (∃ y, (∀ i, 0 ≤ G.coroot i y) ∧ K (2 • y) * a ∈ φ.range) ∧
          ∀ x, ∃ c : ℂ, K (2 • x) * a = c • (a * K (2 • x)) := by
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨z, rfl⟩)
      · obtain ⟨⟨V, ξ, a, ha, h⟩, -⟩ := exists_entriesOf_eq_generator (P := P) hq hr i
        exact ⟨⟨r, fun i => by rw [hr]; norm_num, hrange ha h⟩, fun x => ⟨_, K_mul_F _ i⟩⟩
      · obtain ⟨-, V, ξ, a, ha, h⟩ := exists_entriesOf_eq_generator (P := P) hq hr i
        refine ⟨⟨r, fun i => by rw [hr]; norm_num, hrange ha h⟩, fun x =>
          ⟨((q ^ G.weightDatum.pairing i (2 • x) : ℂˣ) : ℂ), ?_⟩⟩
        change K (2 • x) * (_ * K (-G.root i)) = _ • (_ * K (-G.root i) * K (2 • x))
        rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, mul_assoc, hKK, hKK, add_comm]
      · refine ⟨⟨(∑ i, (G.coroot i z).natAbs) • r, fun i => ?_, ?_⟩, fun x => ⟨1, ?_⟩⟩
        · rw [map_nsmul, hr]
          positivity
        · change K _ * K _ ∈ _
          rw [hKK, ← smul_add]
          refine hK _ fun i => ?_
          have h1 : (G.coroot i z).natAbs ≤ ∑ i, (G.coroot i z).natAbs :=
            Finset.single_le_sum (f := fun i => (G.coroot i z).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [map_add, map_nsmul, hr, nsmul_eq_mul]
          omega
        · change K _ * K _ = _ • (K _ * K _)
          rw [one_smul, hKK, hKK, add_comm]
    have hadd : ∀ {x y : Λ}, (∀ i, 0 ≤ G.coroot i x) → (∀ i, 0 ≤ G.coroot i y) →
        ∀ i, 0 ≤ G.coroot i (x + y) := fun hx hy i => by
      rw [map_add]
      exact add_nonneg (hx i) (hy i)
    have hu' : u ∈ Subalgebra.toSubmodule (evenPart G q) := hu
    rw [evenPart, Algebra.adjoin_eq_span] at hu'
    clear hu
    induction hu' using Submodule.span_induction with
    | mem u hu =>
      induction hu using Submonoid.closure_induction_left with
      | one =>
        refine ⟨0, fun i => by rw [map_zero], ?_⟩
        rw [smul_zero, K_zero, one_mul]
        exact one_mem _
      | mul_left a ha u _ ih =>
        obtain ⟨x, hx, hxu⟩ := ih
        obtain ⟨⟨y, hy, hya⟩, hc⟩ := hgen a ha
        obtain ⟨c, hc⟩ := hc x
        refine ⟨y + x, hadd hy hx, ?_⟩
        have h1 : K (2 • (y + x)) * (a * u) = c • (K (2 • y) * a * (K (2 • x) * u)) := by
          rw [smul_add, ← hKK, mul_assoc, ← mul_assoc (K (2 • x)), hc, smul_mul_assoc,
            mul_smul_comm]
          simp only [mul_assoc]
        exact h1 ▸ Subalgebra.smul_mem _ (mul_mem hya hxu) c
    | zero => exact ⟨0, fun i => by rw [map_zero], by rw [mul_zero]; exact zero_mem _⟩
    | add u v _ _ ihu ihv =>
      obtain ⟨x, hx, hxu⟩ := ihu
      obtain ⟨y, hy, hyv⟩ := ihv
      refine ⟨x + y, hadd hx hy, ?_⟩
      have h1 : K (2 • (x + y)) * (u + v) =
          K (2 • y) * (K (2 • x) * u) + K (2 • x) * (K (2 • y) * v) := by
        rw [← mul_assoc, ← mul_assoc, hKK, hKK, ← smul_add, ← smul_add, add_comm y, mul_add]
      exact h1 ▸ add_mem (mul_mem (hK y hy) hxu) (mul_mem (hK x hx) hyv)
    | smul c u _ ih =>
      obtain ⟨x, hx, hxu⟩ := ih
      exact ⟨x, hx, by rw [mul_smul_comm]; exact Subalgebra.smul_mem _ hxu c⟩

end HalfRMatrix

end StatementNotions.GenusOne
