/-
Traces on modules of finite projective dimension along a pair of ring maps.
-/
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Traces on modules of finite projective dimension

Let `L` be a flat algebra over a noetherian ring `H`, let `c : H → L` be a second ring map, and let
the two maps agree after a map `q : L → Q`.  A matrix over `L` that maps a submodule `K` of a free
module, taken along `c`, to `K` taken along the structure map acts on `K` over `Q`.  If `K` has a
finite projective dimension, then the trace of this action comes from `L`.

## Main results

* `StatementNotions.GenusOne.mem_span_of_mulVec_eq_zero`: the kernel of a matrix over a flat algebra.
* `StatementNotions.GenusOne.exists_trace_eq_of_hasProjectiveDimensionLE`: the trace.
-/

open CategoryTheory Matrix Module Submodule

universe u

namespace StatementNotions.GenusOne

variable {H : Type u} {L Q : Type*} [CommRing H] [CommRing L] [Algebra H L] [CommRing Q]

/-- The vectors over a flat algebra that a matrix kills are combinations of vectors over the ring
that it kills. -/
theorem mem_span_of_mulVec_eq_zero [Flat H L] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix κ ι H) {z : ι → L} (hz : P.map (algebraMap H L) *ᵥ z = 0) :
    z ∈ span L ((fun v => algebraMap H L ∘ v) '' {v | P *ᵥ v = 0}) := by
  classical
  have hx : Fintype.linearCombination H z ∘ₗ Matrix.vecMulLinear P = 0 := by
    ext k
    simpa [Fintype.linearCombination_apply, mulVec, dotProduct, Algebra.smul_def]
      using congrFun hz k
  obtain ⟨n, a, y, hy, ha⟩ := Flat.exists_factorization_of_comp_eq_zero_of_free hx
  have e : z = ∑ b, y (Finsupp.single b 1) • (algebraMap H L ∘ fun j => a (Pi.single j 1) b) := by
    ext j
    have h1 := LinearMap.congr_fun hy (Pi.single j 1)
    rw [Fintype.linearCombination_apply_single, one_smul] at h1
    rw [h1, LinearMap.comp_apply]
    conv_lhs => rw [← Finsupp.univ_sum_single (a (Pi.single j 1))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_one (a (Pi.single j 1) b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      Algebra.smul_def, smul_eq_mul, mul_one, mul_comm]
  rw [e]
  refine sum_mem fun b _ => smul_mem _ _ (subset_span ⟨_, ?_, rfl⟩)
  ext k
  have h1 := DFunLike.congr_fun (LinearMap.congr_fun ha (Pi.single k 1)) b
  rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, single_one_vecMul] at h1
  have h2 : a (P.row k) = ∑ j, P k j • a (Pi.single j 1) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Pi.single_apply]
  simpa [h2, mulVec, dotProduct, Finsupp.finsetSum_apply] using h1

/-- A combination of the vectors of a submodule that is the image of a matrix is the image of a
vector over the algebra. -/
theorem exists_mulVec_of_mem_span {ι κ : Type*} [Fintype κ] (P : Matrix ι κ H)
    {K : Submodule H (ι → H)} (hP : ∀ v ∈ K, ∃ w, P *ᵥ w = v) {z : ι → L}
    (hz : z ∈ span L ((fun v => algebraMap H L ∘ v) '' (K : Set (ι → H)))) :
    ∃ u : κ → L, P.map (algebraMap H L) *ᵥ u = z := by
  have h : span L ((fun v => algebraMap H L ∘ v) '' (K : Set (ι → H))) ≤
      (P.map (algebraMap H L)).mulVecLin.range := by
    rw [span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := hP v hv
    exact ⟨algebraMap H L ∘ w, (funext (RingHom.map_mulVec _ _ _)).symm⟩
  exact h hz

/-- A finitely generated submodule is the image of a matrix; an endomorphism with values in it and
one along two ring maps lift to this matrix. -/
theorem exists_presentation [IsNoetherianRing H] (c : H →+* L) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (K : Submodule H (ι → H)) {R : Matrix ι ι H} (hR : ∀ v, R *ᵥ v ∈ K)
    {Δ : Matrix ι ι L} (hΔ : ∀ v ∈ K, Δ *ᵥ (c ∘ v) ∈
      span L ((fun v => algebraMap H L ∘ v) '' (K : Set (ι → H)))) :
    ∃ (m : ℕ) (π : (Fin m → H) →ₗ[H] K) (P : Matrix ι (Fin m) H) (S : Matrix (Fin m) ι H)
      (l : Matrix (Fin m) (Fin m) L), Function.Surjective π ∧ (∀ w, P *ᵥ w = π w) ∧ P * S = R ∧
        Δ * P.map c = P.map (algebraMap H L) * l := by
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' H K
  have hP (w) : LinearMap.toMatrix' (K.subtype ∘ₗ π) *ᵥ w = π w := LinearMap.toMatrix'_mulVec _ w
  choose s hs using fun j => hπ ⟨R *ᵥ Pi.single j 1, hR _⟩
  choose u hu using fun a => exists_mulVec_of_mem_span _
    (fun v hv => (hπ ⟨v, hv⟩).imp fun w hw => (hP w).trans (congrArg Subtype.val hw))
    (hΔ (π (Pi.single a 1)) (coe_mem _))
  refine ⟨m, π, _, .of fun a j => s j a, .of fun b a => u a b, hπ, hP, ?_, ?_⟩
  · ext i j
    exact (congrFun ((hP (s j)).trans (congrArg Subtype.val (hs j))) i).trans
      (congrFun (R.mulVec_single_one j) i)
  · ext i a
    have h := congrFun (hu a) i
    rw [← hP, mulVec_single_one] at h
    exact h.symm

/-- Let two ring maps to a flat algebra agree after a further map.  An endomorphism, along the two
maps, of a submodule of finite projective dimension has a trace, up to a factor. -/
theorem exists_trace_eq_of_hasProjectiveDimensionLE [IsNoetherianRing H] [Flat H L] (c : H →+* L)
    (q : L →+* Q) (hq : ∀ a, q (c a) = q (algebraMap H L a)) (D : H) (n : ℕ) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (K : Submodule H (ι → H))
      [HasProjectiveDimensionLE (ModuleCat.of H K) n] {R : Matrix ι ι H} (_ : ∀ v, R *ᵥ v ∈ K)
      (_ : ∀ v ∈ K, R *ᵥ v = D • v) {Δ : Matrix ι ι L}
      (_ : ∀ v ∈ K, Δ *ᵥ (c ∘ v) ∈
        span L ((fun v => algebraMap H L ∘ v) '' (K : Set (ι → H)))),
      ∃ F : L, q (algebraMap H L D * F) = q (Δ * R.map (algebraMap H L)).trace := by
  -- The trace of `Δ * R` over `Q`, for two matrices with `R = P * S`.
  have key {ι κ : Type} [Fintype ι] [Fintype κ] (Δ : Matrix ι ι L) (P : Matrix ι κ H)
      (S : Matrix κ ι H) (l : Matrix κ κ L) (h : Δ * P.map c = P.map (algebraMap H L) * l) :
      q (Δ * (P * S).map (algebraMap H L)).trace = q (l * (S * P).map (algebraMap H L)).trace := by
    have hP : (P.map (algebraMap H L)).map q = (P.map c).map q := by
      ext i j
      exact (hq _).symm
    simp only [AddMonoidHom.map_trace, Matrix.map_mul]
    rw [hP, ← Matrix.mul_assoc, ← Matrix.map_mul, h, Matrix.map_mul, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc, ← hP]
  induction n with
  | zero =>
    intro ι _ _ K _ R hRK hR Δ hΔ
    obtain ⟨m, π, P, _, l, hπ, hP, -, hl⟩ := exists_presentation c K hRK hΔ
    have : Projective H K := (IsProjective.iff_projective K).2 inferInstance
    obtain ⟨t, ht⟩ := projective_lifting_property π LinearMap.id hπ
    have hU : P * LinearMap.toMatrix' (t ∘ₗ R.mulVecLin.codRestrict K hRK) = R := by
      refine ext_of_mulVec_single fun j => ?_
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hP, LinearMap.comp_apply]
      exact congrArg Subtype.val (LinearMap.congr_fun ht _)
    have hU' : LinearMap.toMatrix' (t ∘ₗ R.mulVecLin.codRestrict K hRK) * P =
        D • LinearMap.toMatrix' (t ∘ₗ π) := by
      refine ext_of_mulVec_single fun a => ?_
      rw [← mulVec_mulVec, smul_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hP,
        LinearMap.comp_apply, LinearMap.comp_apply, ← map_smul]
      exact congrArg t (Subtype.ext (hR _ (coe_mem _)))
    refine ⟨(l * (LinearMap.toMatrix' (t ∘ₗ π)).map (algebraMap H L)).trace, ?_⟩
    rw [← hU, key Δ P _ l hl, hU', Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, trace_smul,
      smul_eq_mul]
  | succ n ih =>
    intro ι _ _ K _ R hRK hR Δ hΔ
    obtain ⟨m, π, P, S, l, hπ, hP, rfl, hl⟩ := exists_presentation c K hRK hΔ
    have : HasProjectiveDimensionLE (ModuleCat.of H π.ker) n :=
      ((LinearMap.shortExact_shortComplexKer hπ).hasProjectiveDimensionLT_X₃_iff n
        inferInstance).1 ‹_›
    have hk (w) : w ∈ π.ker ↔ P *ᵥ w = 0 := by rw [hP, LinearMap.mem_ker, coe_eq_zero]
    have h1 (w) : (D • 1 - S * P) *ᵥ w ∈ π.ker := by
      rw [hk, sub_mulVec, mulVec_sub, ← mulVec_mulVec, mulVec_mulVec _ P S,
        hR _ (hP w ▸ coe_mem _), smul_mulVec, one_mulVec, mulVec_smul, sub_self]
    have h2 (w) (hw : w ∈ π.ker) : (D • 1 - S * P) *ᵥ w = D • w := by
      rw [sub_mulVec, ← mulVec_mulVec, (hk w).1 hw, mulVec_zero, sub_zero, smul_mulVec, one_mulVec]
    have h3 (w) (hw : w ∈ π.ker) : l *ᵥ (c ∘ w) ∈
        span L ((fun v => algebraMap H L ∘ v) '' (π.ker : Set (Fin m → H))) := by
      rw [Set.ext hk]
      refine mem_span_of_mulVec_eq_zero P ?_
      rw [mulVec_mulVec, ← hl, ← mulVec_mulVec, ← funext (RingHom.map_mulVec c P w), (hk w).1 hw]
      exact (congrArg _ (funext fun _ => map_zero c)).trans (mulVec_zero _)
    obtain ⟨F, hF⟩ := ih π.ker h1 h2 h3
    refine ⟨l.trace - F, ?_⟩
    have e : (D • 1 - S * P).map (algebraMap H L) =
        algebraMap H L D • 1 - (S * P).map (algebraMap H L) := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [key Δ P S l hl, mul_sub, map_sub, hF, e, mul_sub, trace_sub, map_sub, mul_smul_comm,
      mul_one, trace_smul, smul_eq_mul, sub_sub_cancel]

end StatementNotions.GenusOne
