import Canon.Other.Proofs.DiagramAlgebra.KLR.Form
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.DividedPowerLocal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SmallWeights
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.FiniteDimensional
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.HomFinite
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Tail

/-!
# Indecomposable projective modules of tensor product algebras

Over a field every indecomposable graded projective module of `T^lam` has scalars as
endomorphisms modulo nilpotents, and its class is reached from the empty diagram by appending red
strands and divided powers of black ones. The proof is by induction on the numbers of red and
black strands and downwards on the length of an equally coloured tail: modulo longer tails a
module induced from `Q ⊠ θ_i^(n)` has the endomorphisms of `Q ⊠ θ_i^(n)`, and behind a red tail
there is a copy of `T^{init lam}`.

## Main statements

* `Canon.TensorProductAlgebra.isAbsolutelyLocal_of_isLocalRing`: indecomposables are absolutely
  local.
* `Canon.TensorProductAlgebra.free_K0`: the Grothendieck group is free.
* `Canon.TensorProductAlgebra.eq_top_of_appendRed_appendBlack`: the spanning.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

universe u v

open CategoryTheory GradedProjective Stendhal
open scoped TensorProduct Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ}

/-- A module with local endomorphism ring passes through a black tail or through a red one. -/
lemma exists_tail (Y : GradedProjective (degreePiece P lam ν)) [IsLocalRing (End Y)] :
    (∃ i, ∀ p q, Y.idem p q ∈ factorIdeal k (blackTail P lam i 1 ν)) ∨
      (∀ p q, Y.idem p q ∈ factorIdeal k
        (ofStendhal P lam ν (Stendhal.tailUnit P lam ν none 1))) ∨
      KLR.size ν + ℓ = 0 := by
  obtain ⟨w, hw⟩ := exists_idem_mem_factorIdeal (Y := Y) (e P lam)
    (e_mem_degreePiece P lam) (by
      rw [← map_one (ofStendhal P lam ν), ← StendhalAlgebra.sum_e P lam, map_sum]
      rfl)
  rcases Nat.eq_zero_or_pos (KLR.size ν + ℓ) with h | h
  · exact .inr (.inr h)
  have hlast : w.1.length - 1 < w.1.length := by rw [Triple.length_eq]; omega
  have ht : KLR.HasTail w.1 w.1[w.1.length - 1] 1 := by
    refine ⟨by omega, fun q h1 h2 => ?_⟩
    obtain rfl : q = w.1.length - 1 := by omega
    exact List.getElem?_eq_getElem hlast
  have hmem : e P lam w ∈ factorIdeal k
      (ofStendhal P lam ν (Stendhal.tailUnit P lam ν w.1[w.1.length - 1] 1)) := by
    have hew : ofStendhal P lam ν (Stendhal.tailUnit P lam ν w.1[w.1.length - 1] 1) *
        e P lam w = e P lam w := by
      simp only [e]
      rw [← map_mul, Stendhal.tailUnit_mul_e, if_pos ht]
    have := mul_mem_factorIdeal (k := k)
      (ofStendhal P lam ν (Stendhal.tailUnit P lam ν w.1[w.1.length - 1] 1)) 1 (e P lam w)
    rwa [one_mul, hew] at this
  rcases hp : w.1[w.1.length - 1] with _ | i <;> rw [hp] at hmem
  · exact .inr (.inl fun p q => factorIdeal_le_of_mem hmem (hw p q))
  · exact .inl ⟨i, fun p q => factorIdeal_le_of_mem hmem (hw p q)⟩

/-- A black tail is no longer than the number of strands of its colour. -/
lemma blackTail_eq_zero {i : I} {n : ℕ} (h : ν i < n) : blackTail P lam i n ν = 0 := by
  rw [blackTail, Stendhal.tailUnit, Finset.sum_eq_zero fun w hw => ?_, map_zero]
  refine absurd (Finset.mem_filter.1 hw).2 fun ht => ?_
  have hd := Stendhal.eq_take_append_replicate ht
  have hc := congrArg (Multiset.count (some i)) w.2
  rw [hd, ← Multiset.coe_add, Multiset.count_add, Multiset.coe_replicate,
    Multiset.count_replicate_self, Multiset.count_add,
    Multiset.count_map_eq_count' _ _ (Option.some_injective _), Finsupp.count_toMultiset,
    Multiset.count_replicate, if_neg (by simp)] at hc
  omega

/-- A divided power summand, appended at the right of a module. -/
def appendDivided (Q : GradedProjective (degreePiece P lam ν)) (i : I) (n : ℕ) :
    GradedProjective (degreePiece P lam (ν + Finsupp.single i n)) :=
  pairObj (appendBlack P lam ν (Finsupp.single i n))
    (appendBlack_mem_degreePiece P lam ν (Finsupp.single i n)) Q (KLR.dividedPowerSummand P i n)

/-- A red strand, appended at the right of a module. -/
def appendRedObj (lam : Fin (ℓ + 1) → I → ℕ) (Q : GradedProjective
    (degreePiece P (Fin.init lam) ν)) :
    GradedProjective (degreePiece P lam ν) :=
  mapObj (appendRed P ν lam) (fun _ _ hb => appendRed_mem_degreePiece P ν lam hb) Q

/-- A module that passes through a tail of `n` strands of colour `i` is a retract of a shift of a
module induced from `Q ⊠ θ_i^(n)`. -/
lemma exists_retract_appendDivided {μ : I →₀ ℕ} {i : I} {n : ℕ}
    {Y : GradedProjective (degreePiece P lam (μ + Finsupp.single i n))} [IsLocalRing (End Y)]
    (hY : ∀ p q, Y.idem p q ∈ factorIdeal k (blackTail P lam i n (μ + Finsupp.single i n))) :
    ∃ (Q : GradedProjective (degreePiece P lam μ)) (c : ℤ) (_ : IsLocalRing (End Q))
      (s : Y ⟶ (shift c).obj (appendDivided P lam Q i n))
      (r : (shift c).obj (appendDivided P lam Q i n) ⟶ Y), s ≫ r = 𝟙 Y := by
  set θ := KLR.dividedPowerIdempotent P i n
  set φ := appendBlack P lam μ (Finsupp.single i n)
  set e₀ := φ (1 ⊗ₜ θ)
  have he₀ : e₀ ∈ degreePiece P lam (μ + Finsupp.single i n) 0 := by
    simpa using appendBlack_mem_degreePiece P lam μ (Finsupp.single i n)
      (SetLike.GradedOne.one_mem (A := degreePiece P lam μ))
      (KLR.dividedPowerIdempotent_mem_degreePiece P i n)
  have hee₀ : e₀ * e₀ = e₀ := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      KLR.dividedPowerIdempotent_mul_self]
  have hmem : blackTail P lam i n (μ + Finsupp.single i n) ∈ factorIdeal k e₀ := by
    rw [← appendBlack_one P lam μ i n, Algebra.TensorProduct.one_def]
    have h1 := KLR.one_mem_factorIdeal_dividedPower P i n
    refine Submodule.span_induction (p := fun b _ => φ (1 ⊗ₜ b) ∈ factorIdeal k e₀)
      ?_ ?_ ?_ ?_ h1
    · rintro _ ⟨a, b, rfl⟩
      have hsplit : φ (1 ⊗ₜ (a * θ * b)) = φ (1 ⊗ₜ a) * e₀ * φ (1 ⊗ₜ b) := by
        simp only [e₀, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact hsplit ▸ mul_mem_factorIdeal _ _ _
    · simp [TensorProduct.tmul_zero]
    · intro a b _ _ ha hb
      rw [TensorProduct.tmul_add, map_add]
      exact add_mem ha hb
    · intro c a _ ha
      rw [TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem _ c ha
  obtain ⟨c, s, r, hsr⟩ := GradedProjective.exists_retract
    (Stendhal.isInternal_quotient_degreePiece P lam _).submodule_iSupIndep
    (iSup_degreePiece P lam _) he₀ hee₀ (X := Y) fun p q => factorIdeal_le_of_mem hmem (hY p q)
  let F : GradedProjective (degreePiece P lam μ) ⥤
      GradedProjective (degreePiece P lam (μ + Finsupp.single i n)) :=
    pairLeft φ (appendBlack_mem_degreePiece P lam μ (Finsupp.single i n))
      (KLR.dividedPowerSummand P i n)
  let ε : GradedProjective.ofIdempotent 0 e₀ he₀ hee₀ ≅ F.obj (free 0) :=
    isoOfEquiv (Y := F.obj (free 0)) (Equiv.prodUnique Unit Unit).symm
      (fun _ => show (0 : ℤ) + _ = 0 from (zero_add _).trans rfl)
      (Matrix.ext fun _ _ => rfl)
  obtain ⟨N, Q, σ, ρ, -, -, hsum, hloc, -⟩ := GradedProjective.exists_local_decomposition
    (degreePiece_fg P lam (ν := μ)) (free (𝒜 := degreePiece P lam μ) 0)
  have hsum' : ∑ t, (shift c).map (F.map (ρ t)) ≫ (shift c).map (F.map (σ t)) =
      𝟙 ((shift c).obj (F.obj (free 0))) := by
    simp only [← Functor.map_comp]
    rw [← Functor.map_sum, ← Functor.map_sum, hsum, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  obtain ⟨t, s', r', h'⟩ := exists_retract_of_sum
    (s := s ≫ (shift c).map ε.hom) (r := (shift c).map ε.inv ≫ r)
    (by
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc, ε.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, hsr])
    (fun t => (shift c).map (F.map (σ t))) (fun t => (shift c).map (F.map (ρ t))) hsum'
  exact ⟨Q t, c, hloc t, s', r', h'⟩

/-- A module that passes through a red tail is a retract of a shift of a module with a red strand
appended. -/
lemma exists_retract_appendRedObj (lam : Fin (ℓ + 1) → I → ℕ)
    {Y : GradedProjective (degreePiece P lam ν)} [IsLocalRing (End Y)]
    (hY : ∀ p q, Y.idem p q ∈ factorIdeal k (redTail P lam ν)) :
    ∃ (Q : GradedProjective (degreePiece P (Fin.init lam) ν)) (c : ℤ) (_ : IsLocalRing (End Q))
      (s : Y ⟶ (shift c).obj (appendRedObj P lam Q))
      (r : (shift c).obj (appendRedObj P lam Q) ⟶ Y), s ≫ r = 𝟙 Y := by
  obtain ⟨c, s, r, hsr⟩ := GradedProjective.exists_retract
    (Stendhal.isInternal_quotient_degreePiece P lam _).submodule_iSupIndep
    (iSup_degreePiece P lam _) (redTail_mem_degreePiece P lam ν) (redTail_mul_self P lam ν) hY
  let F : GradedProjective (degreePiece P (Fin.init lam) ν) ⥤
      GradedProjective (degreePiece P lam ν) :=
    mapFunctor (appendRed P ν lam) fun _ _ hb => appendRed_mem_degreePiece P ν lam hb
  let ε : GradedProjective.ofIdempotent 0 (redTail P lam ν) (redTail_mem_degreePiece P lam ν)
      (redTail_mul_self P lam ν) ≅ F.obj (free 0) :=
    isoOfEquiv (Y := F.obj (free 0)) (Equiv.refl Unit) (fun _ => rfl)
      (Matrix.ext fun _ _ => (appendRed_one P lam ν))
  obtain ⟨N, Q, σ, ρ, -, -, hsum, hloc, -⟩ := GradedProjective.exists_local_decomposition
    (degreePiece_fg P (Fin.init lam) (ν := ν)) (free (𝒜 := degreePiece P (Fin.init lam) ν) 0)
  have hsum' : ∑ t, (shift c).map (F.map (ρ t)) ≫ (shift c).map (F.map (σ t)) =
      𝟙 ((shift c).obj (F.obj (free 0))) := by
    simp only [← Functor.map_comp]
    rw [← Functor.map_sum, ← Functor.map_sum, hsum, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  obtain ⟨t, s', r', h'⟩ := exists_retract_of_sum
    (s := s ≫ (shift c).map ε.hom) (r := (shift c).map ε.inv ≫ r)
    (by
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc, ε.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, hsr])
    (fun t => (shift c).map (F.map (σ t))) (fun t => (shift c).map (F.map (ρ t))) hsum'
  exact ⟨Q t, c, hloc t, s', r', h'⟩

/-- The induction on black strands: what holds for modules with a red end holds for all. -/
lemma isAbsolutelyLocal_and_mem_of_red
    (S : ∀ ν, Submodule (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P lam ν)))
    (hred : ∀ ν (Y : GradedProjective (degreePiece P lam ν)), IsLocalRing (End Y) →
      ((∀ p q, Y.idem p q ∈ factorIdeal k
        (ofStendhal P lam ν (Stendhal.tailUnit P lam ν none 1))) ∨ KLR.size ν + ℓ = 0) →
      IsAbsolutelyLocal Y ∧ GradedProjective.K0.of Y ∈ S ν)
    (hblack : ∀ ν (Q : GradedProjective (degreePiece P lam ν)) i n,
      GradedProjective.K0.of Q ∈ S ν →
        GradedProjective.K0.of (appendDivided P lam Q i n) ∈ S (ν + Finsupp.single i n))
    (Y : GradedProjective (degreePiece P lam ν)) (hY : IsLocalRing (End Y)) :
    IsAbsolutelyLocal Y ∧ GradedProjective.K0.of Y ∈ S ν := by
  induction hs : KLR.size ν using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
  rcases exists_tail P lam Y with ⟨i, hi⟩ | h
  swap
  · exact hred ν Y hY h
  suffices key : ∀ (j : ℕ) {ν : I →₀ ℕ} (n : ℕ), KLR.size ν = N → 1 ≤ n → ν i - n = j →
      ∀ (Y : GradedProjective (degreePiece P lam ν)), IsLocalRing (End Y) →
        (∀ p q, Y.idem p q ∈ factorIdeal k (blackTail P lam i n ν)) →
          IsAbsolutelyLocal Y ∧ GradedProjective.K0.of Y ∈ S ν from key _ 1 hs le_rfl rfl Y hY hi
  clear hs hY hi Y ν
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro ν n hs hn hj Y hY hYn
  have hne : ∀ (Z : GradedProjective (degreePiece P lam ν)) [IsLocalRing (End Z)] (m : ℕ),
      (∀ p q, Z.idem p q ∈ factorIdeal k (blackTail P lam i m ν)) → m ≤ ν i := fun Z _ m hm => by
    by_contra hlt
    refine one_ne_zero (α := End Z) (hom_ext (Matrix.ext fun p q => ?_))
    have h := hm p q
    rw [blackTail_eq_zero P lam (by omega)] at h
    exact eq_zero_of_mem_factorIdeal_zero h
  by_cases hnext : ∀ p q, Y.idem p q ∈ factorIdeal k (blackTail P lam i (n + 1) ν)
  · have := hne Y _ hnext
    exact ihj _ (by omega) (n + 1) hs (by omega) rfl Y hY hnext
  obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i n :=
    ⟨ν - Finsupp.single i n,
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (hne Y n hYn))).symm⟩
  obtain ⟨Q, c, hQ, s, r, hsr⟩ := exists_retract_appendDivided P lam hYn
  have hQ' := ih (KLR.size μ) (by rw [KLR.size_add, KLR.size_single] at hs; omega) Q hQ rfl
  refine isAbsolutelyLocal_of_retract_map
    (map_mem_of_mem_tensorPiece (appendBlack P lam μ (Finsupp.single i n))
      (appendBlack_mem_degreePiece P lam μ (Finsupp.single i n)))
    (splitsModulo_appendBlack P lam μ i n) (degreePiece_fg P lam) (S _)
    (L := boxObj Q (KLR.dividedPowerSummand P i n))
    (isAbsolutelyLocal_boxObj (degreePiece_fg P lam (ν := μ)) (degreePiece_bddBelow P lam)
      (KLR.degreePiece_bddBelow P) hQ'.1 (KLR.isAbsolutelyLocal_dividedPowerSummand P i n))
    (hblack μ Q i n hQ'.2) (fun Z hZ hZn => ?_) hnext s r hsr
  have := hne Z (n + 1) hZn
  exact (ihj _ (by omega) (n + 1) hs (by omega) rfl Z hZ hZn).2

/-- Without strands the algebra is the field, so its indecomposables are absolutely local. -/
lemma isAbsolutelyLocal_and_mem_of_no_strands (h : KLR.size ν + ℓ = 0)
    (S : Submodule (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P lam ν)))
    (hfree : GradedProjective.K0.of (free (𝒜 := degreePiece P lam ν) 0) ∈ S)
    (Y : GradedProjective (degreePiece P lam ν)) [IsLocalRing (End Y)] :
    IsAbsolutelyLocal Y ∧ GradedProjective.K0.of Y ∈ S := by
  have hsurj : ∀ a : TensorProductAlgebra P lam ν, ∃ c : k, algebraMap k _ c = a := by
    intro a
    obtain ⟨a, rfl⟩ := ofStendhal_surjective P lam a
    induction a using StendhalAlgebra.induction with
    | algebraMap c => exact ⟨c, (AlgHom.commutes _ c).symm⟩
    | e w =>
      refine ⟨1, ?_⟩
      have hsub : ∀ z : Triple ν ℓ, z = w := fun z => Triple.ext (by
        rw [List.eq_nil_of_length_eq_zero (z.length_eq.trans h),
          List.eq_nil_of_length_eq_zero (w.length_eq.trans h)])
      rw [map_one, ← map_one (ofStendhal P lam ν), ← StendhalAlgebra.sum_e P lam,
        Finset.sum_eq_single_of_mem w (Finset.mem_univ _) fun z _ hz => absurd (hsub z) hz]
    | x a => exact ⟨0, by rw [map_zero, StendhalAlgebra.x_out P lam (by omega), map_zero]⟩
    | tau a => exact ⟨0, by rw [map_zero, StendhalAlgebra.tau_out P lam (by omega), map_zero]⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, map_add, hc, hd]⟩
    | mul a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c * d, by rw [map_mul, map_mul, hc, hd]⟩
  obtain ⟨c, s, r, hsr⟩ := GradedProjective.exists_retract (X := Y)
    (Stendhal.isInternal_quotient_degreePiece P lam _).submodule_iSupIndep
    (iSup_degreePiece P lam _) (SetLike.GradedOne.one_mem (A := degreePiece P lam ν)) (mul_one 1)
    (fun p q => by simpa using mul_mem_factorIdeal (k := k) 1 (Y.idem p q) 1)
  have h0 : 𝟙 Y ≠ 0 := fun e => one_ne_zero (α := End Y) e
  have hL : IsAbsolutelyLocal ((shift c).obj (free (𝒜 := degreePiece P lam ν) 0)) := by
    refine ⟨fun hz => h0 ?_, fun f => ?_⟩
    · rw [← hsr, ← Category.id_comp r]
      show s ≫ 𝟙 _ ≫ r = 0
      rw [show 𝟙 ((shift c).obj (GradedProjective.ofIdempotent 0 1
        (SetLike.GradedOne.one_mem (A := degreePiece P lam ν)) (mul_one 1))) = 0 from hz,
        Limits.zero_comp, Limits.comp_zero]
    · obtain ⟨a, ha⟩ := hsurj (matrix f () ())
      refine ⟨a, 1, ?_⟩
      rw [pow_one, sub_eq_zero, Algebra.algebraMap_eq_smul_one]
      refine GradedProjective.hom_ext (Matrix.ext fun _ _ => ?_)
      exact ha.symm.trans (Algebra.algebraMap_eq_smul_one a)
  refine ⟨IsAbsolutelyLocal.of_retract hL h0 s r hsr, ?_⟩
  have : IsLocalRing (End ((shift c).obj (GradedProjective.ofIdempotent 0 1
      (SetLike.GradedOne.one_mem (A := degreePiece P lam ν)) (mul_one 1)))) := hL.isLocalRing
  obtain ⟨ι⟩ := nonempty_iso_of_retract s r hsr h0
  rw [GradedProjective.K0.of_eq_of_iso ι, ← GradedProjective.K0.T_smul_of]
  exact S.smul_mem _ hfree

/-- A module with a red end is absolutely local if those of `T^{init lam}` are, and its class lies
in every submodule holding the classes with a red strand appended. -/
lemma isAbsolutelyLocal_and_mem_of_redTail (lam : Fin (ℓ + 1) → I → ℕ)
    (h : ∀ Q : GradedProjective (degreePiece P (Fin.init lam) ν), IsLocalRing (End Q) →
      IsAbsolutelyLocal Q)
    (S : Submodule (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P lam ν)))
    (hS : ∀ Q, GradedProjective.K0.of (appendRedObj P lam Q) ∈ S)
    (Y : GradedProjective (degreePiece P lam ν)) [IsLocalRing (End Y)]
    (hY : ∀ p q, Y.idem p q ∈ factorIdeal k (redTail P lam ν)) :
    IsAbsolutelyLocal Y ∧ GradedProjective.K0.of Y ∈ S := by
  obtain ⟨Q, c, hQ, s, r, hsr⟩ := exists_retract_appendRedObj P lam hY
  have h0 : ∀ (Z : GradedProjective (degreePiece P lam ν)), IsLocalRing (End Z) →
      ¬∀ p q, Z.idem p q ∈ factorIdeal k (0 : TensorProductAlgebra P lam ν) := fun Z _ hz =>
    one_ne_zero (α := End Z) (hom_ext (Matrix.ext fun p q =>
      eq_zero_of_mem_factorIdeal_zero (hz p q)))
  exact isAbsolutelyLocal_of_retract_map _ (splitsModulo_appendRed P lam ν)
    (degreePiece_fg P lam) S (h Q hQ) (hS Q) (fun Z hZ hz => absurd hz (h0 Z hZ))
    (h0 Y inferInstance) s r hsr

/-- Over a field every indecomposable graded projective module of `T^lam` is absolutely local. -/
theorem isAbsolutelyLocal_of_isLocalRing (Y : GradedProjective (degreePiece P lam ν))
    (hY : IsLocalRing (End Y)) : IsAbsolutelyLocal Y := by
  induction ℓ generalizing ν with
  | zero =>
    refine (isAbsolutelyLocal_and_mem_of_red P lam (fun _ => ⊤) (fun ν Z hZ h => ?_)
      (fun _ _ _ _ _ => Submodule.mem_top) Y hY).1
    rcases h with h | h
    · refine absurd (hom_ext (Matrix.ext fun p q => ?_)) (one_ne_zero (α := End Z))
      have h' := h p q
      rw [Stendhal.tailUnit, Finset.sum_eq_zero fun w hw => ?_, map_zero] at h'
      · exact eq_zero_of_mem_factorIdeal_zero h'
      · refine absurd (Finset.mem_filter.1 hw).2 fun ht => ?_
        have hm : (none : Option I) ∈ (w.1 : Multiset (Option I)) := by
          rw [Stendhal.eq_take_append_replicate ht]; simp
        rw [w.2] at hm
        simp at hm
    · exact isAbsolutelyLocal_and_mem_of_no_strands P lam h ⊤ Submodule.mem_top Z
  | succ ℓ ih =>
    refine (isAbsolutelyLocal_and_mem_of_red P lam (fun _ => ⊤) (fun ν Z hZ h => ?_)
      (fun _ _ _ _ _ => Submodule.mem_top) Y hY).1
    rcases h with h | h
    · exact isAbsolutelyLocal_and_mem_of_redTail P lam (fun Q hQ => ih (Fin.init lam) Q hQ) ⊤
        (fun _ => Submodule.mem_top) Z h
    · omega

/-- The Grothendieck group of each part of `T^lam` is free. -/
theorem free_K0 : Module.Free (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P lam ν)) :=
  GradedProjective.free_K0 (degreePiece_fg P lam) (degreePiece_bddBelow P lam)
    (isAbsolutelyLocal_of_isLocalRing P lam)

/-- With a red strand, the classes are spanned by those with a red strand appended to anything,
under appending divided powers. -/
theorem eq_top_of_appendRed_appendBlack (lam : Fin (ℓ + 1) → I → ℕ)
    (S : ∀ ν, Submodule (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P lam ν)))
    (hred : ∀ ν Q, GradedProjective.K0.of (appendRedObj P (ν := ν) lam Q) ∈ S ν)
    (hblack : ∀ ν (Q : GradedProjective (degreePiece P lam ν)) i n,
      GradedProjective.K0.of Q ∈ S ν →
        GradedProjective.K0.of (appendDivided P lam Q i n) ∈ S (ν + Finsupp.single i n)) :
    S ν = ⊤ :=
  span_local_eq_top (degreePiece_fg P lam) _ fun Y hY =>
    (isAbsolutelyLocal_and_mem_of_red P lam S (fun ν Z hZ h => by
      rcases h with h | h
      · exact isAbsolutelyLocal_and_mem_of_redTail P lam
          (fun Q hQ => isAbsolutelyLocal_of_isLocalRing P _ Q hQ) (S ν) (hred ν) Z h
      · omega) hblack Y hY).2

/-- Without red strands, the classes are spanned by that of the empty diagram under appending
divided powers. -/
theorem eq_top_of_appendBlack (lam : Fin 0 → I → ℕ)
    (S : ∀ ν, Submodule (LaurentPolynomial ℤ) (GradedProjective.K0 (degreePiece P lam ν)))
    (hfree : GradedProjective.K0.of (free (𝒜 := degreePiece P lam 0) 0) ∈ S 0)
    (hblack : ∀ ν (Q : GradedProjective (degreePiece P lam ν)) i n,
      GradedProjective.K0.of Q ∈ S ν →
        GradedProjective.K0.of (appendDivided P lam Q i n) ∈ S (ν + Finsupp.single i n)) :
    S ν = ⊤ :=
  span_local_eq_top (degreePiece_fg P lam) _ fun Y hY =>
    (isAbsolutelyLocal_and_mem_of_red P lam S (fun ν Z hZ h => by
      refine ⟨isAbsolutelyLocal_of_isLocalRing P lam Z hZ, ?_⟩
      rcases h with h | h
      · refine absurd (hom_ext (Matrix.ext fun p q => ?_)) (one_ne_zero (α := End Z))
        have h' := h p q
        rw [Stendhal.tailUnit, Finset.sum_eq_zero fun w hw => ?_, map_zero] at h'
        · exact eq_zero_of_mem_factorIdeal_zero h'
        · refine absurd (Finset.mem_filter.1 hw).2 fun ht => ?_
          have hm : (none : Option I) ∈ (w.1 : Multiset (Option I)) := by
            rw [Stendhal.eq_take_append_replicate ht]; simp
          rw [w.2] at hm
          simp at hm
      · obtain rfl : ν = 0 := by
          ext a
          simpa using congrArg (Multiset.count a)
            (Multiset.card_eq_zero.1 (Nat.eq_zero_of_add_eq_zero_right h))
        exact (isAbsolutelyLocal_and_mem_of_no_strands P lam h (S 0) hfree Z).2) hblack Y hY).2

end Canon.TensorProductAlgebra

end
