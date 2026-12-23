import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Weight decomposition of a representation with orbit maps in the span of characters

Let a monoid act on a vector space so that each orbit map is a combination of characters with
vector coefficients, as for a rational representation of a torus. By linear independence of
characters the coefficients are weight vectors, so the space is the direct sum of its weight
spaces, and the projections on them commute with every intertwiner. This gives the invariant
idempotents used for the weight parts of equivariant matrix factorizations.
-/

namespace MatrixFactorization

variable {K : Type*} [Field K] {S : Type*} [Monoid S] {W W' : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup W'] [Module K W']

/-- The vectors on which the monoid acts by a character. -/
def weightVectors (ρ : S →* Module.End K W) (χ : S →* K) : Submodule K W where
  carrier := {v | ∀ s, ρ s v = χ s • v}
  zero_mem' s := by simp
  add_mem' hx hy s := by rw [map_add, hx s, hy s, smul_add]
  smul_mem' c x hx s := by rw [map_smul, hx s, smul_comm]

variable {ρ : S →* Module.End K W} {ρ' : S →* Module.End K W'}

/-- The coefficients of a combination of distinct characters are determined by its values. -/
theorem eq_zero_of_sum_smul_eq_zero {t : Finset (S →* K)} {w : (S →* K) → W}
    (h : ∀ s, ∑ χ ∈ t, χ s • w χ = 0) {χ : S →* K} (hχ : χ ∈ t) : w χ = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun ξ => ?_
  have key : ∑ ψ ∈ t, ξ (w ψ) • (⇑ψ : S → K) = 0 := by
    funext s
    simpa [Finset.sum_apply, mul_comm] using congrArg ξ (h s)
  exact linearIndependent_iff'.1 (linearIndependent_monoidHom S K) t _ key χ hχ

/-- The weight spaces of distinct characters are independent. -/
theorem iSupIndep_weightVectors (ρ : S →* Module.End K W) : iSupIndep (weightVectors ρ) := by
  classical
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun t w hw hsum χ hχ => ?_
  refine eq_zero_of_sum_smul_eq_zero (w := w) (t := t) (fun s => ?_) hχ
  have := congrArg (ρ s) hsum
  rw [map_sum, map_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun ψ hψ => (hw ψ hψ s).symm

/-- An orbit map that is a combination of characters is a sum over weight vectors, in each stable
subspace containing the orbit. -/
theorem exists_sum_weightVectors {v : W}
    (h : (fun s => ρ s v) ∈
      Submodule.span K {f : S → W | ∃ (χ : S →* K) (w : W), f = fun s => χ s • w}) :
    ∃ (t : Finset (S →* K)) (w : (S →* K) → W), v = ∑ χ ∈ t, w χ ∧
      (∀ χ ∈ t, w χ ∈ weightVectors ρ χ) ∧
      ∀ U : Submodule K W, (∀ s, ρ s v ∈ U) → ∀ χ ∈ t, w χ ∈ U := by
  classical
  obtain ⟨t, w, hw⟩ : ∃ (t : Finset (S →* K)) (w : (S →* K) → W),
      ∀ s, ρ s v = ∑ χ ∈ t, χ s • w χ := by
    have : ∀ f ∈ Submodule.span K {f : S → W | ∃ (χ : S →* K) (w : W), f = fun s => χ s • w},
        ∃ (t : Finset (S →* K)) (w : (S →* K) → W), ∀ s, f s = ∑ χ ∈ t, χ s • w χ := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨χ, w, rfl⟩ := hf
        exact ⟨{χ}, fun _ => w, fun s => by simp⟩
      | zero => exact ⟨∅, fun _ => 0, fun s => by simp⟩
      | add f g _ _ hf hg =>
        obtain ⟨t, w, hw⟩ := hf
        obtain ⟨t', w', hw'⟩ := hg
        refine ⟨t ∪ t', fun χ => (if χ ∈ t then w χ else 0) + if χ ∈ t' then w' χ else 0,
          fun s => ?_⟩
        simp only [Pi.add_apply, hw, hw', smul_add, smul_ite, smul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
      | smul c f _ hf =>
        obtain ⟨t, w, hw⟩ := hf
        exact ⟨t, fun χ => c • w χ, fun s => by simp [hw, Finset.smul_sum, smul_comm c]⟩
    exact this _ h
  have hwt : ∀ χ ∈ t, w χ ∈ weightVectors ρ χ := by
    intro χ hχ s'
    refine sub_eq_zero.1 (eq_zero_of_sum_smul_eq_zero
      (w := fun ψ => ρ s' (w ψ) - ψ s' • w ψ) (t := t) (fun s => ?_) hχ)
    have h₁ : ρ (s' * s) v = ∑ ψ ∈ t, ψ s • ρ s' (w ψ) := by
      rw [map_mul, Module.End.mul_apply, hw, map_sum]
      exact Finset.sum_congr rfl fun ψ _ => map_smul _ _ _
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← h₁, hw, sub_eq_zero]
    exact Finset.sum_congr rfl fun ψ _ => by rw [map_mul, mul_comm]
  refine ⟨t, w, by simpa using hw 1, hwt, fun U hU χ hχ => (Submodule.Quotient.mk_eq_zero U).1
    (eq_zero_of_sum_smul_eq_zero (w := fun ψ => U.mkQ (w ψ)) (t := t) (fun s => ?_) hχ)⟩
  rw [← (Submodule.Quotient.mk_eq_zero U).2 (hU s), hw s, ← Submodule.mkQ_apply, map_sum]
  simp

/-- A vector whose orbit map is a combination of characters is a sum of weight vectors. -/
theorem mem_iSup_weightVectors {v : W}
    (h : (fun s => ρ s v) ∈
      Submodule.span K {f : S → W | ∃ (χ : S →* K) (w : W), f = fun s => χ s • w}) :
    v ∈ ⨆ χ, weightVectors ρ χ := by
  obtain ⟨t, w, rfl, hwt, -⟩ := exists_sum_weightVectors h
  exact Submodule.sum_mem _ fun χ hχ => Submodule.mem_iSup_of_mem χ (hwt χ hχ)

/-- The restriction of the action to a stable subspace. -/
def restrictAction (ρ : S →* Module.End K W) (U : Submodule K W) (hU : ∀ s, ∀ v ∈ U, ρ s v ∈ U) :
    S →* Module.End K U where
  toFun s := (ρ s).restrict (hU s)
  map_one' := by ext v; simp
  map_mul' s s' := by ext v; simp

/-- Orbit maps in the span of the characters make a stable subspace the sum of its weight
spaces. -/
theorem iSup_weightVectors_restrictAction (U : Submodule K W)
    (hU : ∀ s, ∀ v ∈ U, ρ s v ∈ U)
    (h : ∀ v ∈ U, (fun s => ρ s v) ∈
      Submodule.span K {f : S → W | ∃ (χ : S →* K) (w : W), f = fun s => χ s • w}) :
    ⨆ χ, weightVectors (restrictAction ρ U hU) χ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨t, w, hv, hwt, hwU⟩ := exists_sum_weightVectors (h v v.2)
  have : v = ∑ χ ∈ t.attach, (⟨w χ, hwU U (fun s => hU s v v.2) χ χ.2⟩ : U) := by
    ext
    rw [Submodule.coe_sum]
    exact hv.trans (Finset.sum_attach t w).symm
  rw [this]
  exact Submodule.sum_mem _ fun χ _ => Submodule.mem_iSup_of_mem χ.1 fun s =>
    Subtype.ext (hwt χ χ.2 s)

/-- An intertwiner maps weight vectors to weight vectors. -/
theorem map_mem_weightVectors (L : W →ₗ[K] W') (hL : ∀ s v, L (ρ s v) = ρ' s (L v)) {χ : S →* K}
    {v : W} (hv : v ∈ weightVectors ρ χ) : L v ∈ weightVectors ρ' χ := fun s => by
  rw [← hL, hv s, map_smul]

/-- A weight space and the sum of the others are complementary. -/
theorem isCompl_weightVectors (hρ : ⨆ χ, weightVectors ρ χ = ⊤) (χ : S →* K) :
    IsCompl (weightVectors ρ χ) (⨆ (ψ) (_ : ψ ≠ χ), weightVectors ρ ψ) := by
  refine ⟨iSupIndep_weightVectors ρ χ, codisjoint_iff_le_sup.2 (hρ ▸ iSup_le fun ψ => ?_)⟩
  rcases eq_or_ne ψ χ with rfl | hne
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup₂_of_le ψ hne le_rfl)

/-- The projection on a weight space along the others. -/
noncomputable def weightProjection (hρ : ⨆ χ, weightVectors ρ χ = ⊤) (χ : S →* K) :
    Module.End K W :=
  (weightVectors ρ χ).subtype ∘ₗ
    (weightVectors ρ χ).projectionOnto _ (isCompl_weightVectors hρ χ)

theorem weightProjection_mem (hρ : ⨆ χ, weightVectors ρ χ = ⊤) (χ : S →* K) (v : W) :
    weightProjection hρ χ v ∈ weightVectors ρ χ :=
  Subtype.mem _

theorem weightProjection_of_mem (hρ : ⨆ χ, weightVectors ρ χ = ⊤) {χ : S →* K} {v : W}
    (hv : v ∈ weightVectors ρ χ) : weightProjection hρ χ v = v :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left (isCompl_weightVectors hρ χ) ⟨v, hv⟩)

theorem weightProjection_of_mem_ne (hρ : ⨆ χ, weightVectors ρ χ = ⊤) {χ ψ : S →* K} (h : ψ ≠ χ)
    {v : W} (hv : v ∈ weightVectors ρ ψ) : weightProjection hρ χ v = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right (isCompl_weightVectors hρ χ)
    ⟨v, le_iSup₂_of_le (f := fun φ _ => weightVectors ρ φ) ψ h le_rfl hv⟩)

/-- The projections on the weight spaces commute with intertwiners. -/
theorem map_weightProjection (hρ : ⨆ χ, weightVectors ρ χ = ⊤)
    (hρ' : ⨆ χ, weightVectors ρ' χ = ⊤) (L : W →ₗ[K] W') (hL : ∀ s v, L (ρ s v) = ρ' s (L v))
    (χ : S →* K) (v : W) : L (weightProjection hρ χ v) = weightProjection hρ' χ (L v) := by
  have hv : v ∈ ⨆ ψ, weightVectors ρ ψ := hρ ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem ψ x hx =>
    rcases eq_or_ne ψ χ with rfl | hne
    · rw [weightProjection_of_mem hρ hx,
        weightProjection_of_mem hρ' (map_mem_weightVectors L hL hx)]
    · rw [weightProjection_of_mem_ne hρ hne hx,
        weightProjection_of_mem_ne hρ' hne (map_mem_weightVectors L hL hx), map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]

variable (K S) in
/-- The functions that are combinations of characters. -/
def characterRing : Subalgebra K (S → K) :=
  Algebra.adjoin K (Set.range fun χ : S →* K => (⇑χ : S → K))

theorem character_mem_characterRing (χ : S →* K) : (⇑χ : S → K) ∈ characterRing K S :=
  Algebra.subset_adjoin ⟨χ, rfl⟩

/-- The combinations of characters are the span of the characters. -/
theorem characterRing_toSubmodule :
    Subalgebra.toSubmodule (characterRing K S) =
      Submodule.span K (Set.range fun χ : S →* K => (⇑χ : S → K)) := by
  refine le_antisymm ?_ (Algebra.span_le_adjoin K _)
  rw [characterRing, Algebra.adjoin_eq_span]
  refine Submodule.span_mono fun f hf => ?_
  induction hf using Submonoid.closure_induction with
  | mem f hf => exact hf
  | one => exact ⟨1, rfl⟩
  | mul f g _ _ hf hg =>
    obtain ⟨χ, rfl⟩ := hf
    obtain ⟨ψ, rfl⟩ := hg
    exact ⟨χ * ψ, rfl⟩

/-- A scalar function in the span of the characters times a vector is in the span of the
characters times vectors. -/
theorem smul_mem_span_characters {a : S → K} (ha : a ∈ characterRing K S) (w : W) :
    (fun s => a s • w) ∈
      Submodule.span K {f : S → W | ∃ (χ : S →* K) (w : W), f = fun s => χ s • w} := by
  have ha' : a ∈ Submodule.span K (Set.range fun χ : S →* K => (⇑χ : S → K)) :=
    characterRing_toSubmodule (K := K) (S := S) ▸ ha
  clear ha
  induction ha' using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨χ, rfl⟩ := hf
    exact Submodule.subset_span ⟨χ, w, rfl⟩
  | zero =>
    simp only [Pi.zero_apply, zero_smul]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply, add_smul]
    exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    exact Submodule.smul_mem _ c hf

end MatrixFactorization
