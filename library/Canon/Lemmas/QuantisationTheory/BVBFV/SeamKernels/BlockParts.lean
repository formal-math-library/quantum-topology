/-
The parts of a form on a power of Euclidean space that are homogeneous in every block.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelNull
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList

/-!
# Block parts of forms on a power of Euclidean space

A form of degree `D` on `(ℝ^n)^k` is the sum of its parts of given degrees in the blocks.  In a
product of top degree only parts with complementary degrees meet.  Hence a form is determined by
its products with products of coordinate forms, and linearly so.

## Main definitions

* `QuantisationTheory.BVBFV.blockPart`: the part of given degrees.

## Main results

* `QuantisationTheory.BVBFV.sum_blockPart`
* `QuantisationTheory.BVBFV.wedgeValue_front_blockPart`
* `QuantisationTheory.BVBFV.wedgeValue_pair_blockPart`
* `QuantisationTheory.BVBFV.exists_coordinateValue_leftInverse`

This file contains lemmas and auxiliary definitions only.
-/

open Module Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV (HomForm degreeSum wedgeValue PowerVector seamBasis blockBasis coordinateForm
  wedgeValue_add wedgeValue_smul)

variable {n k D : ℕ}

/-- The projection to one block, as an endomorphism. -/
def blockProjection (r : Fin k) : PowerVector n k →L[ℝ] PowerVector n k :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) r).comp
    (ContinuousLinearMap.proj r)

/-- The value of a block projection. -/
theorem blockProjection_apply (r : Fin k) (v : PowerVector n k) :
    blockProjection r v = Pi.single r (v r) :=
  rfl

/-- The choices of a block for each argument with given numbers of arguments in the blocks. -/
def blockChoices (D : ℕ) (deg : Fin k → ℕ) : Finset (Fin D → Fin k) :=
  Finset.univ.filter fun g => ∀ r, (Finset.univ.filter fun i => g i = r).card = deg r

/-- Membership in the choices of blocks. -/
theorem mem_blockChoices {deg : Fin k → ℕ} {g : Fin D → Fin k} :
    g ∈ blockChoices D deg ↔ ∀ r, (Finset.univ.filter fun i => g i = r).card = deg r := by
  simp [blockChoices]

/-- The number of arguments in a block does not see their order. -/
theorem comp_mem_blockChoices {deg : Fin k → ℕ} {g : Fin D → Fin k}
    (hg : g ∈ blockChoices D deg) (π : Equiv.Perm (Fin D)) : g ∘ π ∈ blockChoices D deg := by
  rw [mem_blockChoices] at hg ⊢
  intro r
  rw [← hg r]
  exact Finset.card_equiv π (by simp)

/-- The sum defining a part of a form, as a multilinear map. -/
def blockPartSum (deg : Fin k → ℕ) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin D => PowerVector n k) ℝ :=
  ∑ g ∈ blockChoices D deg,
    a.toContinuousMultilinearMap.compContinuousLinearMap fun i => blockProjection (g i)

/-- The part of a form of degree `deg r` in the `r`th block for every `r`. -/
def blockPart (deg : Fin k → ℕ) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    PowerVector n k [⋀^Fin D]→L[ℝ] ℝ where
  toContinuousMultilinearMap := blockPartSum deg a
  map_eq_zero_of_eq' v i j h hij := by
    classical
    set π := Equiv.swap i j
    set f : (Fin D → Fin k) → ℝ := fun g => a fun l => blockProjection (g l) (v l)
    have hf : ∀ g, f (g ∘ π) = -f g := fun g => by
      have h1 := a.toAlternatingMap.map_swap (fun l => blockProjection (g l) (v l)) hij
      refine Eq.trans (congrArg a (funext fun l => ?_)) h1
      show blockProjection (g (π l)) (v l) = blockProjection (g (π l)) (v (π l))
      rcases eq_or_ne l i with rfl | hli
      · simp [π, h]
      · rcases eq_or_ne l j with rfl | hlj
        · simp [π, h]
        · simp [π, Equiv.swap_apply_of_ne_of_ne hli hlj]
    have hsum : ∑ g ∈ blockChoices D deg, f g = ∑ g ∈ blockChoices D deg, f (g ∘ π) :=
      Finset.sum_nbij' (fun g => g ∘ π) (fun g => g ∘ π)
        (fun g hg => comp_mem_blockChoices hg π) (fun g hg => comp_mem_blockChoices hg π)
        (fun g _ => funext fun l => by simp [π]) (fun g _ => funext fun l => by simp [π])
        fun g _ => by
          show f g = f ((g ∘ π) ∘ π)
          exact congrArg f (funext fun l => by simp [π])
    simp only [hf, Finset.sum_neg_distrib] at hsum
    have h0 : ∑ g ∈ blockChoices D deg, f g = 0 := by linarith
    show blockPartSum deg a v = 0
    simpa [blockPartSum, f] using h0

/-- The value of a part. -/
theorem blockPart_apply (deg : Fin k → ℕ) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (v : Fin D → PowerVector n k) :
    blockPart deg a v = ∑ g ∈ blockChoices D deg, a fun i => blockProjection (g i) (v i) := by
  show blockPartSum deg a v = _
  simp [blockPartSum]

/-- A part is homogeneous in every block. -/
theorem blockPart_scale (deg : Fin k → ℕ) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (c : Fin k → ℝ) (v : Fin D → PowerVector n k) :
    blockPart deg a (fun i r => c r • v i r) = (∏ r, c r ^ deg r) * blockPart deg a v := by
  classical
  rw [blockPart_apply, blockPart_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hfun : (fun i => blockProjection (g i) (fun r => c r • v i r)) =
      fun i => c (g i) • blockProjection (g i) (v i) := funext fun i => by
    rw [blockProjection_apply, blockProjection_apply, ← Pi.single_smul]
  have hprod : ∏ i, c (g i) = ∏ r, c r ^ deg r := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := Finset.univ)
      (fun i _ => Finset.mem_univ _) fun i => c (g i)]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => c r) fun i hi => by rw [(Finset.mem_filter.1 hi).2],
      Finset.prod_const, mem_blockChoices.1 hg r]
  rw [hfun, ← hprod]
  exact a.toMultilinearMap.map_smul_univ (fun i => c (g i)) _

/-- The possible degrees in the blocks of a form of degree `D`. -/
def blockDegrees (k D : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (D + 1)

/-- **A form is the sum of its parts.** -/
theorem sum_blockPart (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    ∑ deg ∈ blockDegrees k D, blockPart deg a = a := by
  classical
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hexp : a v = ∑ g : Fin D → Fin k, a fun i => blockProjection (g i) (v i) := by
    have hv : v = fun i => ∑ r, blockProjection r (v i) := funext fun i => by
      simp only [blockProjection_apply]
      exact (Finset.univ_sum_single (v i)).symm
    conv_lhs => rw [hv]
    exact a.toMultilinearMap.map_sum fun i r => blockProjection r (v i)
  rw [hexp, ContinuousAlternatingMap.sum_apply]
  simp only [blockPart_apply]
  have hmaps : ∀ g ∈ (Finset.univ : Finset (Fin D → Fin k)),
      (fun r => (Finset.univ.filter fun i => g i = r).card) ∈ blockDegrees k D := fun g _ => by
    simp only [blockDegrees, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
    exact fun r => (Finset.card_le_univ _).trans (Fintype.card_fin D).le
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun deg _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext g
  simp [mem_blockChoices, funext_iff]

/-- Scaling of the blocks, as a linear map. -/
def blockScale (c : Fin k → ℝ) : PowerVector n k →L[ℝ] PowerVector n k :=
  ContinuousLinearMap.pi fun r => c r • ContinuousLinearMap.proj r

/-- A form is homogeneous of the degrees `deg` in the blocks. -/
def IsBlockForm (deg : Fin k → ℕ) (a : HomForm (PowerVector n k)) : Prop :=
  ∀ c : Fin k → ℝ, a.2.compContinuousLinearMap (blockScale c) = (∏ r, c r ^ deg r) • a.2

/-- Parts are homogeneous. -/
theorem isBlockForm_blockPart (deg : Fin k → ℕ) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) :
    IsBlockForm deg (⟨D, blockPart deg a⟩ : HomForm (PowerVector n k)) := fun c =>
  ContinuousAlternatingMap.ext fun v => blockPart_scale deg a c v

/-- A form in one block is homogeneous. -/
theorem isBlockForm_proj {q : ℕ} (r : Fin k) (β : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) :
    IsBlockForm (Pi.single r q)
      (⟨q, β.compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k)) :=
  fun c => ContinuousAlternatingMap.ext fun v => by
    have hprod : ∏ s, c s ^ (Pi.single r q : Fin k → ℕ) s = c r ^ q := by
      rw [Finset.prod_eq_single r (fun s _ hs => by simp [hs]) (by simp), Pi.single_eq_same]
    show β (fun i => c r • v i r) = (∏ s, c s ^ (Pi.single r q : Fin k → ℕ) s) * β fun i => v i r
    rw [hprod]
    exact (β.toMultilinearMap.map_smul_univ (fun _ => c r) _).trans (by simp)

/-- **A product of top degree vanishes** if doubling one block multiplies its forms by powers of
two that do not add up to the dimension of the block. -/
theorem wedgeValue_eq_zero_of_doubling {J : Type*} (L : List J) (a : J → HomForm (PowerVector n k))
    (d : J → ℕ) {r : Fin k} (h : ∀ j ∈ L, (a j).2.compContinuousLinearMap
      (blockScale (Function.update (fun _ => 1) r 2)) = (2 : ℝ) ^ d j • (a j).2)
    (hr : (L.map d).sum ≠ n) (w : Fin (0 * (n + 1) + k * n) → PowerVector n k) :
    wedgeValue (L.map a) w = 0 := by
  classical
  obtain ⟨Ω, hΩ⟩ :=
    _root_.BVBFV.exists_alternatingMap_eq_wedgeValue (L.map a) (0 * (n + 1) + k * n)
  suffices hb : Ω (seamBasis n k) = 0 by
    rw [← hΩ, AlternatingMap.eq_smul_basis_det (seamBasis n k) Ω, hb]
    simp
  set c : Fin k → ℝ := Function.update (fun _ => 1) r 2
  have hdet : LinearMap.det (blockScale (n := n) c).toLinearMap = 2 ^ n := by
    have : (blockScale (n := n) c).toLinearMap = LinearMap.pi fun s =>
        (c s • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)).comp (LinearMap.proj s) := rfl
    rw [this, LinearMap.det_pi, Finset.prod_eq_single r (fun s _ hs => by simp [c, hs]) (by simp)]
    simp [c, LinearMap.det_smul]
  have hscale : wedgeValue (L.map a) (blockScale c ∘ seamBasis n k) =
      2 ^ (L.map d).sum * wedgeValue (L.map a) (seamBasis n k) := by
    rw [← _root_.BVBFV.wedgeValue_map_comp, List.map_map]
    have hmap : L.map ((·.comp (blockScale c)) ∘ a) = L.map fun j =>
        (⟨(a j).1, (2 : ℝ) ^ d j • (a j).2⟩ : HomForm (PowerVector n k)) :=
      List.map_congr_left fun j hj => congrArg (Sigma.mk (a j).1) (h j hj)
    have hsmul := _root_.BVBFV.wedgeValue_map_smul L (d := fun j => (a j).1)
      (fun j => (2 : ℝ) ^ d j) (fun j => (a j).2) [] (⇑(seamBasis n k))
    simp only [List.append_nil] at hsmul
    rw [hmap, hsmul]
    congr 1
    clear hr hmap hsmul hΩ h
    induction L with
    | nil => simp
    | cons j L ih => simp [pow_add, ih]
  rw [← hΩ, ← hΩ] at hscale
  have hcomp := Manifold.alternatingMap_apply_comp_basis (seamBasis n k) Ω
    (blockScale (n := n) c).toLinearMap
  rw [hdet, smul_eq_mul] at hcomp
  have he := hscale.symm.trans hcomp
  rcases mul_eq_mul_right_iff.1 he with h3 | h3
  · exact absurd (Nat.pow_right_injective le_rfl (by exact_mod_cast h3)) hr
  · exact h3

/-- **A product of top degree of homogeneous forms vanishes** unless the degrees add up in every
block. -/
theorem wedgeValue_eq_zero_of_blockForms {J : Type*} (L : List J) (a : J → HomForm (PowerVector n k))
    (deg : J → Fin k → ℕ) (h : ∀ j ∈ L, IsBlockForm (deg j) (a j)) {r : Fin k}
    (hr : (L.map fun j => deg j r).sum ≠ n) (w : Fin (0 * (n + 1) + k * n) → PowerVector n k) :
    wedgeValue (L.map a) w = 0 :=
  wedgeValue_eq_zero_of_doubling (r := r) L a (fun j => deg j r)
    (fun j hj => (h j hj _).trans <| by
      rw [Finset.prod_eq_single r (fun s _ hs => by simp [hs]) (by simp), Function.update_self])
    hr w

/-- A part of more than `n` in some block vanishes. -/
theorem blockPart_eq_zero_of_lt {deg : Fin k → ℕ} {r : Fin k} (h : n < deg r)
    (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) : blockPart deg a = 0 := by
  classical
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((blockBasis n k).ext_alternating fun K hK => ?_)
  show blockPart deg a (blockBasis n k ∘ K) = 0
  rw [blockPart_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ (K i).1 := by
    by_contra hne
    push Not at hne
    have hcard := mem_blockChoices.1 hg r
    have hle : (Finset.univ.filter fun i => g i = r).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card_of_injOn (fun i => (K i).2) (fun i _ => Finset.mem_univ _)
        fun i hi i' hi' he => hK (Sigma.ext (((hne i).symm.trans (Finset.mem_filter.1 hi).2).trans
          ((Finset.mem_filter.1 hi').2.symm.trans (hne i'))) (heq_of_eq he))
    rw [hcard, Finset.card_fin] at hle
    omega
  refine a.map_coord_zero i ?_
  show blockProjection (g i) (blockBasis n k (K i)) = 0
  rw [blockProjection_apply, show K i = ⟨(K i).1, (K i).2⟩ from rfl, _root_.BVBFV.blockBasis_apply,
    Pi.single_eq_of_ne hi, Pi.single_zero]

/-- A product is additive in a factor that is a finite sum. -/
theorem wedgeValue_sum {ι : Type*} (pre post : List (HomForm (PowerVector n k))) (T : Finset ι)
    (f : ι → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) {N : ℕ} (w : Fin N → PowerVector n k) :
    wedgeValue (pre ++ ⟨D, ∑ i ∈ T, f i⟩ :: post) w =
      ∑ i ∈ T, wedgeValue (pre ++ ⟨D, f i⟩ :: post) w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa using _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D) (by simp) w
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, wedgeValue_add, ih]

/-- **Against fields of given degrees only the part of complementary degrees counts.** -/
theorem wedgeValue_front_blockPart {q : Fin k → ℕ} {deg : Fin k → ℕ} (hq : ∀ r, q r + deg r = n)
    (β : ∀ r, EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ)
    (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (w : Fin (0 * (n + 1) + k * n) → PowerVector n k) :
    wedgeValue (List.ofFn (fun r => (⟨q r, (β r).compContinuousLinearMap
        (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k))) ++ [⟨D, blockPart deg a⟩]) w =
      wedgeValue (List.ofFn (fun r => (⟨q r, (β r).compContinuousLinearMap
        (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k))) ++ [⟨D, a⟩]) w := by
  classical
  set F := List.ofFn (fun r => (⟨q r, (β r).compContinuousLinearMap
    (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k)))
  have hzero : ∀ deg', deg' ≠ deg → wedgeValue (F ++ [⟨D, blockPart deg' a⟩]) w = 0 := by
    intro deg' hne
    obtain ⟨r, hr⟩ : ∃ r, deg' r ≠ deg r := Function.ne_iff.1 hne
    have hF : F ++ [(⟨D, blockPart deg' a⟩ : HomForm (PowerVector n k))] =
        ((List.finRange k).map some ++ [none]).map (Option.elim · ⟨D, blockPart deg' a⟩
          fun s => ⟨q s, (β s).compContinuousLinearMap (ContinuousLinearMap.proj s)⟩) := by
      simp [F, List.ofFn_eq_map, Function.comp_def]
    rw [hF]
    refine wedgeValue_eq_zero_of_blockForms _ _ (Option.elim · deg' fun s => Pi.single s (q s))
      (fun j _ => ?_) (r := r) ?_ w
    · rcases j with _ | s
      · exact isBlockForm_blockPart deg' a
      · exact isBlockForm_proj s (β s)
    · have hsum : ((List.finRange k).map fun s => (Pi.single s (q s) : Fin k → ℕ) r).sum = q r := by
        rw [← List.ofFn_eq_map, List.sum_ofFn]
        simp [Pi.single_apply]
      simp only [List.map_append, List.map_map, List.map_singleton, List.sum_append,
        List.sum_singleton, Function.comp_def, Option.elim_some, Option.elim_none, hsum]
      have := hq r
      omega
  conv_rhs => rw [← sum_blockPart a, wedgeValue_sum]
  by_cases hmem : deg ∈ blockDegrees k D
  · rw [Finset.sum_eq_single_of_mem deg hmem fun d _ hd => hzero d hd]
  · rw [Finset.sum_eq_zero fun d hd => hzero d fun e => hmem (e ▸ hd)]
    have h0 : blockPart deg a = 0 := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [blockPart_apply, Finset.sum_eq_zero fun g hg => ?_]
      · rfl
      exfalso
      refine hmem ?_
      simp only [blockDegrees, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
      exact fun r => (mem_blockChoices.1 hg r) ▸
        ((Finset.card_le_univ _).trans (Fintype.card_fin D).le)
    exact _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D) (by simp [h0]) w

/-- A part outside the possible degrees vanishes. -/
theorem blockPart_eq_zero_of_notMem {deg : Fin k → ℕ} (h : deg ∉ blockDegrees k D)
    (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) : blockPart deg a = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [blockPart_apply, Finset.sum_eq_zero fun g hg => ?_]
  · rfl
  exfalso
  refine h ?_
  simp only [blockDegrees, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  exact fun r => (mem_blockChoices.1 hg r) ▸
    ((Finset.card_le_univ _).trans (Fintype.card_fin D).le)

/-- A part with degrees not adding up vanishes. -/
theorem blockPart_eq_zero_of_sum_ne {deg : Fin k → ℕ} (h : D ≠ ∑ r, deg r)
    (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) : blockPart deg a = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [blockPart_apply, Finset.sum_eq_zero fun g hg => ?_]
  · rfl
  refine absurd ?_ h
  rw [← Finset.sum_congr rfl fun r _ => mem_blockChoices.1 hg r,
    ← Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_univ (g i), Finset.card_fin]

/-- **A product of two forms is the sum over the degrees of the products of their parts** of
complementary degrees. -/
theorem wedgeValue_pair_blockPart {D' : ℕ} (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (b : PowerVector n k [⋀^Fin D']→L[ℝ] ℝ)
    (w : Fin (0 * (n + 1) + k * n) → PowerVector n k) :
    ∑ q : Fin k → Fin (n + 1), wedgeValue
        [(⟨D, blockPart (fun r => n - (q r : ℕ)) a⟩ : HomForm (PowerVector n k)),
          ⟨D', blockPart (fun r => (q r : ℕ)) b⟩] w =
      wedgeValue [(⟨D, a⟩ : HomForm (PowerVector n k)), ⟨D', b⟩] w := by
  classical
  set f : (Fin k → ℕ) × (Fin k → ℕ) → ℝ := fun d => wedgeValue
    [(⟨D, blockPart d.1 a⟩ : HomForm (PowerVector n k)), ⟨D', blockPart d.2 b⟩] w
  have hrhs : wedgeValue [(⟨D, a⟩ : HomForm (PowerVector n k)), ⟨D', b⟩] w =
      ∑ d ∈ blockDegrees k D ×ˢ blockDegrees k D', f d := by
    rw [Finset.sum_product]
    conv_lhs => rw [← sum_blockPart a, ← sum_blockPart b]
    refine (wedgeValue_sum [] _ _ _ w).trans (Finset.sum_congr rfl fun d _ => ?_)
    exact wedgeValue_sum [(⟨D, blockPart d a⟩ : HomForm (PowerVector n k))] [] _ _ w
  have hsupp : ∀ d, f d ≠ 0 → (∀ r, d.1 r + d.2 r = n) ∧
      d ∈ blockDegrees k D ×ˢ blockDegrees k D' := by
    intro d hd
    refine ⟨fun r => by_contra fun hr => hd ?_, ?_⟩
    · have h := wedgeValue_eq_zero_of_blockForms [true, false]
        (Bool.rec (⟨D', blockPart d.2 b⟩ : HomForm (PowerVector n k)) ⟨D, blockPart d.1 a⟩)
        (Bool.rec d.2 d.1) (fun j _ => by cases j <;> exact isBlockForm_blockPart _ _) (r := r)
        (by simpa using hr) w
      simpa [f] using h
    · refine Finset.mem_product.2 ⟨by_contra fun h => hd ?_, by_contra fun h => hd ?_⟩
      · exact _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D)
          (by simp [blockPart_eq_zero_of_notMem h]) w
      · exact _root_.BVBFV.wedgeValue_eq_zero_of_mem (q := D')
          (by simp [blockPart_eq_zero_of_notMem h]) w
  set φ : (Fin k → Fin (n + 1)) ↪ (Fin k → ℕ) × (Fin k → ℕ) :=
    ⟨fun q => (fun r => n - (q r : ℕ), fun r => (q r : ℕ)),
      fun q q' h => funext fun r => Fin.ext (congrFun (congrArg Prod.snd h) r)⟩
  rw [hrhs, show (∑ q : Fin k → Fin (n + 1), wedgeValue
      [(⟨D, blockPart (fun r => n - (q r : ℕ)) a⟩ : HomForm (PowerVector n k)),
        ⟨D', blockPart (fun r => (q r : ℕ)) b⟩] w) = ∑ d ∈ Finset.univ.map φ, f d from
    (Finset.sum_map _ φ f).symm]
  refine Finset.sum_congr_of_eq_on_inter (fun d _ hd => ?_) (fun d _ hd => ?_) fun d _ _ => rfl
  · exact by_contra fun h => hd (hsupp d h).2
  · refine by_contra fun h => hd (Finset.mem_map.2 ?_)
    have hs := (hsupp d h).1
    refine ⟨fun r => ⟨d.2 r, by have := hs r; omega⟩, Finset.mem_univ _, Prod.ext ?_ rfl⟩
    funext r
    show n - d.2 r = d.1 r
    have := hs r
    omega

variable (n k D) in
/-- The degrees and coordinates of the products of coordinate forms. -/
abbrev CoordinateChoice : Type :=
  Σ q : Fin k → Fin (n + 1), ∀ r, Fin (q r : ℕ) → Fin n

/-- The product of a form with a product of coordinate forms, on the coordinate vectors. -/
def coordinateValue (Z : CoordinateChoice n k) (a : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) : ℝ :=
  wedgeValue (List.ofFn (fun r => (⟨(Z.1 r : ℕ), (coordinateForm (Z.2 r)).compContinuousLinearMap
    (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k))) ++ [⟨D, a⟩]) (seamBasis n k)

/-- The forms of one degree on a power of Euclidean space form a finite dimensional space. -/
theorem finiteDimensional_blockForms :
    FiniteDimensional ℝ (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) := by
  let φ : (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →ₗ[ℝ]
      ((Fin D → Σ _ : Fin k, Fin n) → ℝ) :=
    { toFun := fun a K => a (blockBasis n k ∘ K)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective φ fun a b h =>
    ContinuousAlternatingMap.toAlternatingMap_injective
      ((blockBasis n k).ext_alternating fun K _ => congrFun h K)

/-- **Forms are recovered linearly** from their products with products of coordinate forms. -/
theorem exists_coordinateValue_leftInverse :
    ∃ L : (CoordinateChoice n k → ℝ) →L[ℝ] PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
      ∀ a, L (fun Z => coordinateValue Z a) = a := by
  classical
  let φ : (PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →ₗ[ℝ] CoordinateChoice n k → ℝ :=
    { toFun := fun a Z => coordinateValue Z a
      map_add' := fun a b => funext fun Z => wedgeValue_add _ [] a b _
      map_smul' := fun c a => funext fun Z => wedgeValue_smul _ [] c a _ }
  have hinj : LinearMap.ker φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun a ha => ?_
    rw [← sum_blockPart a]
    refine Finset.sum_eq_zero fun deg _ => ?_
    by_cases hdeg : ∀ r, deg r ≤ n
    · set q : Fin k → Fin (n + 1) := fun r => ⟨n - deg r, by omega⟩
      have hq : ∀ r, (q r : ℕ) + deg r = n := fun r => Nat.sub_add_cancel (hdeg r)
      refine _root_.BVBFV.eq_zero_of_forall_wedgeValue_coordinateForm hq
        (fun c w => blockPart_scale deg a c w) (seamBasis n k) fun J => ?_
      rw [wedgeValue_front_blockPart hq]
      exact congrFun ha ⟨q, J⟩
    · push Not at hdeg
      obtain ⟨r, hr⟩ := hdeg
      exact blockPart_eq_zero_of_lt hr a
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective hinj
  exact ⟨LinearMap.toContinuousLinearMap ψ, fun a => LinearMap.congr_fun hψ a⟩

end QuantisationTheory.BVBFV
