/-
Operators which depend continuously on a parameter in all orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.ScaleMean
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm

/-!
# Terms which tend to a term

Let vectors `p i` tend to `p z` along a filter, in every order of a solvable operator.  Operators
with formal adjoints do so, if their extensions and those of their adjoints tend to the ones at `z`
in every order from the second.  Such operators form an algebra, which contains the terms of rank
one of vectors which tend to a vector, and the terms which depend smoothly on such vectors.  The
extensions to the completion converge in norm.

## Main definitions

* `MonopoleFloer.IsTendingFamily hT l z p`: the vectors `p i` tend to `p z`.
* `MonopoleFloer.tendingTerms hT l z`: the algebra of the operators which tend to the one at `z`.

## Main result

* `MonopoleFloer.exists_tendsto_extension`: the extensions.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

universe v

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S} {ι : Type*}

/-- The vectors `p i` tend to `p z` along `l`, in every order. -/
def IsTendingFamily (hT : SolvableOperator T) (l : Filter ι) (z : ι) (p : ι → S) : Prop :=
  ∀ n, Tendsto (fun i => hT.embed n (p i)) l (𝓝 (hT.embed n (p z)))

/-- The operators `K i` have extensions in all orders from the second which tend to those of
`K z`. -/
def HasTendingLifts (hT : SolvableOperator T) (l : Filter ι) (z : ι) (K : ι → End ℝ S) : Prop :=
  ∀ n, 2 ≤ n → ∃ L : ι → Completion S →L[ℝ] Completion S, Tendsto L l (𝓝 (L z)) ∧
    ∀ i v, L i (hT.embed n v) = hT.embed n (K i v)

variable {hT : SolvableOperator T} {l : Filter ι} {z : ι}

namespace HasTendingLifts

variable {K N : ι → End ℝ S}

theorem add (h : HasTendingLifts hT l z K) (h' : HasTendingLifts hT l z N) :
    HasTendingLifts hT l z (K + N) := fun n hn => by
  obtain ⟨L, hL, hv⟩ := h n hn
  obtain ⟨M, hM, hv'⟩ := h' n hn
  exact ⟨fun i => L i + M i, hL.add hM, fun i v => by simp [hv, hv']⟩

theorem mul (h : HasTendingLifts hT l z K) (h' : HasTendingLifts hT l z N) :
    HasTendingLifts hT l z (K * N) := fun n hn => by
  obtain ⟨L, hL, hv⟩ := h n hn
  obtain ⟨M, hM, hv'⟩ := h' n hn
  exact ⟨fun i => L i * M i, hL.mul hM, fun i v => by simp [hv, hv']⟩

theorem smul {s : ι → ℝ} (hs : Tendsto s l (𝓝 (s z))) (h : HasTendingLifts hT l z K) :
    HasTendingLifts hT l z fun i => s i • K i := fun n hn => by
  obtain ⟨L, hL, hv⟩ := h n hn
  exact ⟨fun i => s i • L i, hs.smul hL, fun i v => by simp [hv]⟩

theorem const {Q : End ℝ S} (hQ : ∀ n, hT.IsScaleBounded n n Q) :
    HasTendingLifts hT l z fun _ => Q := fun n _ =>
  ⟨fun _ => SolvableOperator.scaleMap (hQ n), tendsto_const_nhds, fun _ v => by
    simp [SolvableOperator.scaleMap_embed]⟩

end HasTendingLifts

variable (hT l z) in
/-- The operators which have formal adjoints and tend to the one at `z`. -/
def tendingTerms : Subalgebra ℝ (ι → End ℝ S) where
  carrier := {K | HasTendingLifts hT l z K ∧ ∃ K' : ι → End ℝ S, HasTendingLifts hT l z K' ∧
    ∀ i v w, ⟪K i v, w⟫ = ⟪v, K' i w⟫}
  mul_mem' := by
    rintro K N ⟨h, K', hK', hK⟩ ⟨h', N', hN', hN⟩
    exact ⟨h.mul h', N' * K', hN'.mul hK', fun i v w => by simp [hK, hN]⟩
  add_mem' := by
    rintro K N ⟨h, K', hK', hK⟩ ⟨h', N', hN', hN⟩
    exact ⟨h.add h', K' + N', hK'.add hN', fun i v w => by
      simp [hK, hN, inner_add_left, inner_add_right]⟩
  algebraMap_mem' r := by
    have h := fun n => isScaleBounded_smul (hT.isScaleBounded_id (le_refl n)) r
    exact ⟨.const h, _, .const h, fun i v w =>
      (real_inner_smul_left v w r).trans (real_inner_smul_right v w r).symm⟩

variable {K : ι → End ℝ S} {p p' : ι → S}

namespace IsTendingFamily

variable (hp : IsTendingFamily hT l z p) (hp' : IsTendingFamily hT l z p')

include hp

/-- Images under operators of finite order. -/
theorem map {Q : End ℝ S} (hQ : ∀ n, ∃ m, hT.IsScaleBounded m n Q) :
    IsTendingFamily hT l z fun i => Q (p i) := fun n => by
  obtain ⟨m, hm⟩ := hQ n
  simpa only [Function.comp_def, SolvableOperator.scaleMap_embed] using
    ((SolvableOperator.scaleMap hm).continuous.tendsto _).comp (hp m)

/-- Multiples by functions. -/
theorem smul {s : ι → ℝ} (hs : Tendsto s l (𝓝 (s z))) :
    IsTendingFamily hT l z fun i => s i • p i := fun n => by
  simpa only [map_smul] using hs.smul (hp n)

/-- Images under operators which tend to an operator. -/
theorem apply (hK : K ∈ tendingTerms hT l z) : IsTendingFamily hT l z fun i => K i (p i) :=
  fun n => by
    obtain ⟨L, hL, hv⟩ := hK.1 (n + 2) (by omega)
    have h := ((SolvableOperator.scaleMap (hT.isScaleBounded_id
      (show n ≤ n + 2 by omega))).continuous.comp (isBoundedBilinearMap_apply (𝕜 := ℝ)
        (E := Completion S) (F := Completion S)).continuous).tendsto (L z, hT.embed (n + 2) (p z))
    simpa only [Function.comp_def, hv, SolvableOperator.scaleMap_embed, LinearMap.id_apply] using
      h.comp (hL.prodMk_nhds (hp (n + 2)))

include hp'

/-- Sums. -/
theorem add : IsTendingFamily hT l z fun i => p i + p' i := fun n => by
  simpa only [map_add] using (hp n).add (hp' n)

/-- Inner products. -/
theorem inner : Tendsto (fun i => ⟪p i, p' i⟫) l (𝓝 ⟪p z, p' z⟫) := by
  simpa only [hT.embed_zero, Completion.inner_coe] using (hp 0).inner (𝕜 := ℝ) (hp' 0)

end IsTendingFamily

/-- Constant terms. -/
theorem const_mem_tendingTerms {Q : End ℝ S} (hQ : Q ∈ adjointableTerms hT) :
    (fun _ => Q) ∈ tendingTerms hT l z :=
  have ⟨_, h, h'⟩ := hQ
  ⟨.const fun n => (h n).1, _, .const fun n => (h n).2, fun _ => h'⟩

/-- Multiples of terms by functions. -/
theorem smul_mem_tendingTerms {s : ι → ℝ} (hs : Tendsto s l (𝓝 (s z)))
    (hK : K ∈ tendingTerms hT l z) : (fun i => s i • K i) ∈ tendingTerms hT l z :=
  have ⟨h, _, h', h0⟩ := hK
  ⟨h.smul hs, _, h'.smul hs, fun i v w => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      h0]⟩

/-- Terms of rank one. -/
theorem smulRight_mem_tendingTerms (hp : IsTendingFamily hT l z p)
    (hp' : IsTendingFamily hT l z p') :
    (fun i => (innerₛₗ ℝ (p i)).smulRight (p' i)) ∈ tendingTerms hT l z := by
  have key {p p' : ι → S} (hp : IsTendingFamily hT l z p) (hp' : IsTendingFamily hT l z p') :
      HasTendingLifts hT l z fun i => (innerₛₗ ℝ (p i)).smulRight (p' i) := fun n _ => by
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Completion S →L[ℝ] Completion S →L[ℝ] Completion S →L[ℝ] Completion S,
        ∀ a b v : S, Φ (hT.embed 0 a) (hT.embed n b) (hT.embed n v) =
          hT.embed n ((innerₛₗ ℝ a).smulRight b v) := by
      refine ⟨ContinuousLinearMap.smulRightL ℝ (Completion S) (Completion S) ∘L
        ((ContinuousLinearMap.compL ℝ (Completion S) (Completion S) ℝ).flip (hT.inclusion ^ n)) ∘L
          (innerSL ℝ : Completion S →L[ℝ] Completion S →L[ℝ] ℝ), fun a b v => ?_⟩
      have h : ⟪(a : Completion S), (hT.inclusion ^ n) (hT.embed n v)⟫ = ⟪a, v⟫ := by
        rw [inclusion_pow_embed_self, Completion.inner_coe]
      rw [LinearMap.smulRight_apply, innerₛₗ_apply_apply, map_smul, ← h]
      rfl
    exact ⟨fun i => Φ (hT.embed 0 (p i)) (hT.embed n (p' i)),
      (Φ.continuous₂.tendsto (hT.embed 0 (p z), hT.embed n (p' z))).comp
        ((hp 0).prodMk_nhds (hp' n)),
      fun i v => hΦ _ _ v⟩
  exact ⟨key hp hp', _, key hp' hp, fun i v w => by
    simp [real_inner_smul_right, real_inner_comm, mul_comm]⟩

/-- Terms which depend smoothly on a vector. -/
theorem comp_mem_tendingTerms {M : S → End ℝ S} (hM : IsSmoothTerm hT M)
    (hp : IsTendingFamily hT l z p) : (fun i => M (p i)) ∈ tendingTerms hT l z := by
  have h : HasTendingLifts hT l z fun i => M (p i) := fun n hn => by
    obtain ⟨Λ, hΛ, h⟩ := hM.exists_lift n hn
    exact ⟨fun i => Λ (hT.embed n (p i)), (hΛ.continuous.tendsto _).comp (hp n), fun i v => h _ v⟩
  exact ⟨h, _, h, fun i => hM.isSymmetric (p i)⟩

/-- The derivatives of means. -/
theorem _root_.FurtherProofs.MonopoleKnot.IsMeanTerm.mem_tendingTerms {P : End ℝ S} {q : S → S}
    {M : S → End ℝ S} {N N' : S → S → End ℝ S} (hM : IsMeanTerm hT P q M N N')
    (hp : IsTendingFamily hT l z p) (hp' : IsTendingFamily hT l z p') :
    (fun i => N (p i) (p' i)) ∈ tendingTerms hT l z := by
  have h0 : Continuous fun x : (Completion S →L[ℝ] Completion S →L[ℝ] Completion S) ×
      Completion S => x.1 x.2 := isBoundedBilinearMap_apply.continuous
  refine ⟨fun n hn => ?_, fun i => N' (p i) (p' i), fun n hn => ?_, fun i => hM.inner_eq _ _⟩
  · obtain ⟨Λ, hΛ, -, hN⟩ := hM.exists_lift n hn
    have h1 : Continuous fun x => (fderiv ℝ Λ x).flip :=
      (ContinuousLinearMap.flipₗᵢ ℝ (Completion S) (Completion S)
        (Completion S)).continuous.comp (hΛ.continuous_fderiv (by simp))
    exact ⟨fun i => (fderiv ℝ Λ (hT.embed n (p i))).flip (hT.embed n (p' i)),
      (h0.tendsto _).comp (((h1.tendsto _).comp (hp n)).prodMk_nhds (hp' n)), fun i v => hN _ _ v⟩
  · obtain ⟨Λ, hΛ, hN⟩ := hM.exists_adjoint_lift n hn
    exact ⟨fun i => Λ (hT.embed n (p i)) (hT.embed n (p' i)),
      (h0.tendsto _).comp (((hΛ.continuous.tendsto _).comp (hp n)).prodMk_nhds (hp' n)),
      fun i v => hN _ _ v⟩

/-- **The extensions to the completion** tend to the one at `z` in norm. -/
theorem exists_tendsto_extension (hK : K ∈ tendingTerms hT l z) :
    ∃ (B : ι → Completion S →L[ℝ] Completion S) (K' : ι → End ℝ S), Tendsto B l (𝓝 (B z)) ∧
      ∀ i, (∀ v : S, B i v = K i v) ∧ ∀ v : S, ContinuousLinearMap.adjoint (B i) v = K' i v := by
  obtain ⟨h, K', h', h0⟩ := hK
  obtain ⟨L, hL, hv⟩ := h 2 le_rfl
  obtain ⟨L', hL', hv'⟩ := h' 2 le_rfl
  have h1 (i : ι) : HasAdjointLifts hT (K i) (K' i) (L i, L' i) := ⟨h0 i, hv i, hv' i⟩
  refine ⟨fun i => (h1 i).extension, K', ?_, fun i => ⟨(h1 i).extension_coe, fun v =>
    ext_inner_left ℝ fun x => ?_⟩⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun i => norm_nonneg _)
      (fun i => (h1 i).norm_extension_sub_le (h1 z)) ?_)
    exact tendsto_iff_norm_sub_tendsto_zero.1 (hL.prodMk_nhds hL')
  · rw [ContinuousLinearMap.adjoint_inner_right, (h1 i).inner_extension]

end MonopoleFloer
