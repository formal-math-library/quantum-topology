/-
Frames of two twists of one self-dual bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameTwist
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.Bordered
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.InfinityGram
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.Splitting

/-!
# Frames of two twists

Let a family of torsors on a two-chart curve have no first cohomology in a twist of the bundle of a
self-paired comatrix.  The pairing at infinity on the sections of a larger twist vanishes exactly on
those of the smaller one.  So frames of two twists are compared by a unit of the parameters, whose
logarithmic derivative is twice the difference of the traces of a derivation in the two frames: the
determinants of the cohomology of the two twists have the same square.

* `SatakeTheory.CoarseFunctor.twistUp`: sections of a twist as sections of a larger one.
* `SatakeTheory.CoarseFunctor.IsTransition`: transition matrices between frames.
* `SatakeTheory.CoarseFunctor.IsTransition.isUnit_det_add`: perfectness of the pairing.
* `SatakeTheory.CoarseFunctor.exists_isUnit_trace_sub`: the unit that compares two frames.
-/

noncomputable section

open TensorProduct Matrix
open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {a a' : ℕ} {m : ℤ} {j : ℕ}

/-- A section of a twist as a section of a larger twist. -/
def twistUp (T : TwoChartTorsor H C R) (c : Fin n → Fin n → H) (j : ℕ) :
    T.P₀.rows c × T.P₁.rows c →ₗ[R] T.P₀.rows c × T.P₁.rows c where
  toFun x := (x.1, ((1 : R) ⊗ₜ[k] (C.s ^ j)) • x.2)
  map_add' x y := by simp
  map_smul' r x := by
    refine Prod.ext rfl ?_
    exact smul_comm _ (algebraMap R (R ⊗[k] C.A₁) r) x.2

/-- The Čech maps of two twists. -/
theorem cech_twistUp (m : ℤ) (j : ℕ) (x : T.P₀.rows c × T.P₁.rows c) :
    T.cech c (m + j) (twistUp T c j x) = T.cech c m x := by
  have hs : (C.res₁ R).restrictScalars k (1 ⊗ₜ[k] (C.s ^ j)) =
      ((C.coord R)⁻¹ ^ j : (R ⊗[k] C.A)ˣ) := by
    rw [Units.val_pow_eq_pow_val, ← C.res₁_tmul_s, ← map_pow]
    simp
  refine congrArg (T.ι₀.mapRows x.1 - ·) ?_
  refine (congrArg _ (T.ι₁.mapRows_smul _ x.2)).trans ?_
  rw [hs, smul_smul, ← Units.val_mul, zpow_add, zpow_natCast, inv_pow, mul_inv_cancel_right]

/-- The coordinate at infinity is regular. -/
theorem _root_.ClassicalLanglands.Picard.TwoChartCurve.s_pow_ne_zero (C : TwoChartCurve k) (j : ℕ) :
    C.s ^ j ≠ 0 :=
  pow_ne_zero j fun h ↦ C.transcendental₁ (h ▸ isAlgebraic_zero)

/-- The map to a larger twist is injective. -/
theorem twistUp_injective (hc : FDComod.IsComatrix (k := k) c) (T : TwoChartTorsor H C R) (j : ℕ) :
    Function.Injective (twistUp T c j) := fun x y hxy ↦ by
  have : Module.Projective (R ⊗[k] C.A₁) (T.P₁.rows c) :=
    T.P₁.isTorsor.projective_equivariantRows hc
  have hs : (1 : R) ⊗ₜ[k] (C.s ^ j) ∈ nonZeroDivisors (R ⊗[k] C.A₁) :=
    one_tmul_mem_nonZeroDivisors (C.s_pow_ne_zero j)
  exact Prod.ext (congrArg Prod.fst hxy :)
    (Module.Flat.isSMulRegular_of_nonZeroDivisors hs (congrArg Prod.snd hxy :))

/-- The map to a larger twist is natural. -/
theorem twistUp_mapPair (h : TwoChartTorsor.Hom f T T') (x : T.P₀.rows c × T.P₁.rows c) :
    twistUp T' c j (h.mapPair x) = h.mapPair (twistUp T c j x) :=
  Prod.ext rfl (Eq.symm ((h.hom₁.mapRows_smul _ x.2).trans
    (congrArg (· • h.hom₁.mapRows x.2) (by simp))))

/-- The matrix expressing sections of a twist by those of a larger twist. -/
def IsTransition (j : ℕ) (v : Fin a → T.P₀.rows c × T.P₁.rows c)
    (v' : Fin a' → T.P₀.rows c × T.P₁.rows c) (A : Matrix (Fin a') (Fin a) R) : Prop :=
  ∀ i, twistUp T c j (v i) = ∑ l, A l i • v' l

variable {v : Fin a → T.P₀.rows c × T.P₁.rows c} {v' : Fin a' → T.P₀.rows c × T.P₁.rows c}
  {A : Matrix (Fin a') (Fin a) R}

/-- Sections of a twist are combinations of a frame of a larger twist. -/
theorem exists_isTransition (hv : ∀ i, v i ∈ T.sections c m) (hv' : T.IsFrame c (m + j) v') :
    ∃ A, IsTransition j v v' A := by
  have h (i : Fin a) : twistUp T c j (v i) ∈ T.sections c (m + j) := by
    rw [LinearMap.mem_ker, cech_twistUp]
    exact hv i
  choose A hA using fun i ↦ (hv'.existsUnique _ (h i)).exists
  exact ⟨Matrix.of fun l i ↦ A i l, fun i ↦ (hA i).symm⟩

/-- Transition matrices are natural. -/
theorem IsTransition.mapPair (hA : IsTransition j v v' A) (h : TwoChartTorsor.Hom f T T') :
    IsTransition j (h.mapPair ∘ v) (h.mapPair ∘ v') (A.map f) := fun i ↦ by
  rw [Function.comp_apply, twistUp_mapPair, hA i, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ h.mapPair_baseSMul _ _

/-- The pairing at infinity vanishes on the sections of the smaller twist. -/
theorem IsTransition.infinityGram_mul (hσ : IsSelfPairing c σ) {τ : C.A₁ →ₗ[k] k}
    (hτ : IsDualising (C.s ^ j) τ) (hA : IsTransition j v v' A) : infinityGram hσ τ v' * A = 0 := by
  ext l i
  have h := functionalPairing_smul_right hσ hτ T.P₁ (v' l).2 (v i).2
  rw [show ((1 : R) ⊗ₜ[k] (C.s ^ j)) • (v i).2 = ∑ p, A p i • (v' p).2 from
    (congrArg Prod.snd (hA i)).trans Prod.snd_sum] at h
  simpa [Matrix.mul_apply, infinityGram, mul_comm] using h

/-- The pairing at infinity vanishes on the sections of the smaller twist. -/
theorem IsTransition.mul_infinityGram (hσ : IsSelfPairing c σ) {τ : C.A₁ →ₗ[k] k}
    (hτ : IsDualising (C.s ^ j) τ) (hA : IsTransition j v v' A) :
    Aᵀ * infinityGram hσ τ v' = 0 := by
  ext i l
  have h := functionalPairing_smul_left hσ hτ T.P₁ (v i).2 (v' l).2
  rw [show ((1 : R) ⊗ₜ[k] (C.s ^ j)) • (v i).2 = ∑ p, A p i • (v' p).2 from
    (congrArg Prod.snd (hA i)).trans Prod.snd_sum] at h
  simpa [Matrix.mul_apply, infinityGram] using h

/-- Derivations commute with the map to a larger twist. -/
theorem mapPair_twistUp (x : Atiyah T) (y : T.P₀.rows c × T.P₁.rows c) :
    x.mapPair (twistUp T c j y) = twistUp T c j (x.mapPair y) := by
  have h1 : x.base 1 = 0 := by simpa using x.leibniz 1 1
  refine Prod.ext rfl ((x.isDerivation₁.mapRows_smul _ y.2).trans ?_)
  rw [LinearMap.rTensor_tmul, h1, zero_tmul, zero_smul, add_zero]
  exact congrArg (· • x.isDerivation₁.mapRows y.2) (by simp)

/-- A frame is linearly independent over the parameters. -/
theorem _root_.ClassicalLanglands.BunG.TwoChartTorsor.IsFrame.eq_of_sum_eq
    (hv : T.IsFrame c m v) {r r' : Fin a → R} (h : ∑ i, r i • v i = ∑ i, r' i • v i) : r = r' :=
  (T.isFrame_iff.1 hv).1 h

/-- Derivations act on transition matrices through their matrices. -/
theorem IsTransition.base_apply (hA : IsTransition j v v' A) (hv' : T.IsFrame c (m + j) v')
    {x : Atiyah T} {N : Matrix (Fin a) (Fin a) R} (hN : IsMatrixOf v x N)
    {N' : Matrix (Fin a') (Fin a') R} (hN' : IsMatrixOf v' x N') (l : Fin a') (i : Fin a) :
    x.base (A l i) = (A * Nᵀ - N'ᵀ * A) l i := by
  have h₁ : x.mapPair (twistUp T c j (v i)) = ∑ l, (∑ p, N i p * A l p) • v' l := by
    have hi : x.mapPair (v i) = ∑ p, N i p • v p := hN i
    rw [mapPair_twistUp, hi, map_sum]
    simp only [map_smul, hA _, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h₂ : x.mapPair (twistUp T c j (v i)) =
      ∑ l, (∑ q, A q i * N' q l + x.base (A l i)) • v' l := by
    rw [hA i, map_sum]
    have hq (q : Fin a') : x.mapPair (A q i • v' q) = A q i • ∑ l, N' q l • v' l +
        x.base (A q i) • v' q := by
      rw [← show x.mapPair (v' q) = ∑ l, N' q l • v' l from hN' q]
      exact x.mapPair_baseSMul _ _
    simp only [hq, Finset.sum_add_distrib, add_smul, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have h := congrFun (hv'.eq_of_sum_eq (h₁.symm.trans h₂)) l
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm (A l _),
    mul_comm _ (A _ i)] at h ⊢
  rw [h, add_sub_cancel_left]

/-- Without first cohomology in the smaller twist the sections of the larger one generate the fibre
at infinity. -/
theorem exists_eq_sum_add (hT : Function.Surjective (T.cech c m)) (hv' : T.IsFrame c (m + j) v')
    (y : T.P₁.rows c) :
    ∃ (r : Fin a' → R) (y' : T.P₁.rows c),
      y = ∑ l, r l • (v' l).2 + ((1 : R) ⊗ₜ[k] (C.s ^ j)) • y' := by
  obtain ⟨x, hx⟩ := hT (T.cech c (m + j) (0, y))
  have hz : (0, y) - twistUp T c j x ∈ T.sections c (m + j) := by
    rw [LinearMap.mem_ker, map_sub, cech_twistUp, hx, sub_self]
  obtain ⟨r, hr⟩ := (hv'.existsUnique _ hz).exists
  refine ⟨r, x.2, ?_⟩
  rw [show ∑ l, r l • (v' l).2 = y - ((1 : R) ⊗ₜ[k] (C.s ^ j)) • x.2 from
    Prod.snd_sum.symm.trans (congrArg Prod.snd hr), sub_add_cancel]

/-- The kernel of the pairing at infinity consists of the sections of the smaller twist. -/
theorem IsTransition.exists_mulVec_eq (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) {τ : C.A₁ →ₗ[k] k} (hτ : IsDualising (C.s ^ j) τ)
    (hA : IsTransition j v v' A) (hT : Function.Surjective (T.cech c m)) (hv : T.IsFrame c m v)
    (hv' : T.IsFrame c (m + j) v') {x : Fin a' → R} (hx : infinityGram hσ τ v' *ᵥ x = 0) :
    ∃ z, A *ᵥ z = x := by
  let w := ∑ l, x l • v' l
  have hw : w ∈ T.sections c (m + j) := Submodule.sum_mem _ fun l _ ↦
    (T.cech_baseSMul (x l) (v' l)).trans (by rw [LinearMap.mem_ker.1 (hv'.mem l), smul_zero])
  have h₁ (l : Fin a') : functionalPairing hσ τ T.P₁ (v' l).2 w.2 = 0 := by
    have h := congrFun hx l
    simpa [w, Prod.snd_sum, Matrix.mulVec, dotProduct, infinityGram, mul_comm] using h
  have h₂ (y : T.P₁.rows c) : functionalPairing hσ τ T.P₁ y w.2 = 0 := by
    obtain ⟨r, y', rfl⟩ := exists_eq_sum_add hT hv' y
    rw [map_add, map_sum]
    simp [h₁, functionalPairing_smul_left hσ hτ]
  obtain ⟨w', hw'⟩ := exists_smul_eq_of_functionalPairing_eq_zero hσ hc (C.s_pow_ne_zero j) hτ h₂
  have hup : twistUp T c j (w.1, w') = w := Prod.ext rfl hw'
  obtain ⟨z, hz⟩ := (hv.existsUnique (w.1, w') (by
    rw [LinearMap.mem_ker, ← cech_twistUp m j, hup]
    exact hw)).exists
  refine ⟨z, hv'.eq_of_sum_eq (Eq.trans ?_ (show _ = w from rfl))⟩
  rw [← hup, ← hz]
  refine Eq.trans ?_ (map_sum (twistUp T c j) _ _).symm
  have hi (i : Fin a) : twistUp T c j (T.baseSMul c (z i) (v i)) = z i • ∑ l, A l i • v' l :=
    (map_smul (twistUp T c j) (z i) (v i)).trans (congrArg _ (hA i))
  simp only [hi, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Matrix.mulVec, dotProduct, mul_comm]

/-- The transition matrix to a larger twist has a left inverse when there is no first cohomology in
the smaller one. -/
theorem IsTransition.exists_mul_eq_one (hc : FDComod.IsComatrix (k := k) c)
    (hA : IsTransition j v v' A) (hT : Function.Surjective (T.cech c m))
    (hv : T.IsFrame c m v) : ∃ K : Matrix (Fin a) (Fin a') R, K * A = 1 := by
  have key (p : Ideal R) [p.IsMaximal] (r : Fin a → R) (hr : ∑ i, r i • (fun l ↦ A l i) ∈
      p • (⊤ : Submodule R (Fin a' → R))) (i : Fin a) : r i ∈ p := by
    let f := Ideal.Quotient.mkₐ k p
    obtain ⟨T', ⟨h⟩⟩ := T.exists_hom f
    have hv' := h.isFrame hc hT hv
    have hA' := hA.mapPair h
    have hr' (l : Fin a') : ∑ i, f (r i) * f (A l i) = 0 := by
      have hl : ∑ i, r i * A l i ∈ p := by
        have h' : ∀ x ∈ p • (⊤ : Submodule R (Fin a' → R)), x l ∈ p := fun x hx ↦
          Submodule.smul_induction_on hx (fun b hb y _ ↦ p.mul_mem_right _ hb)
            fun y z hy hz ↦ p.add_mem hy hz
        simpa using h' _ hr
      refine Eq.trans ?_ (Ideal.Quotient.eq_zero_iff_mem.2 hl)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_mul _ _ _).symm
    have h₀ : ∑ i, f (r i) • (h.mapPair ∘ v) i = 0 := by
      refine twistUp_injective hc T' j ?_
      rw [map_zero, map_sum]
      simp only [map_smul, hA' _, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, Matrix.map_apply, hr', zero_smul, Finset.sum_const_zero]
    have h₁ := hv'.eq_of_sum_eq (r := fun i ↦ f (r i)) (r' := 0) (h₀.trans (by simp))
    exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun h₁ i)
  obtain ⟨φ, hφ⟩ := Module.exists_apply_eq_single (q := fun i l ↦ A l i) key
  refine ⟨LinearMap.toMatrix' φ, Matrix.ext fun i l ↦ ?_⟩
  refine (congrFun ((LinearMap.toMatrix'_mulVec φ _).trans (hφ l)) i).trans ?_
  rw [Matrix.one_apply, Pi.single_apply]

/-- **The pairing at infinity is perfect off the sections of the smaller twist.** -/
theorem IsTransition.isUnit_det_add (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) {τ : C.A₁ →ₗ[k] k} (hτ : IsDualising (C.s ^ j) τ)
    (hA : IsTransition j v v' A) (hT : Function.Surjective (T.cech c m)) (hv : T.IsFrame c m v)
    (hv' : T.IsFrame c (m + j) v') {K : Matrix (Fin a) (Fin a') R} (hK : K * A = 1) :
    IsUnit (infinityGram hσ τ v' + Kᵀ * K).det := by
  by_contra hu
  obtain ⟨p, hp, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  let := Ideal.Quotient.field p
  let f := Ideal.Quotient.mkₐ k p
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom f
  have hT' := h.surjective_cech hc hT
  have hw := h.isFrame hc hT hv
  have hw' := h.isFrame hc (TwoChartTorsor.surjective_cech_mono hT (by omega)) hv'
  have hA' := hA.mapPair h
  have hK' : K.map f * A.map f = 1 := by
    rw [← Matrix.map_mul, hK, Matrix.map_one f (map_zero f) (map_one f)]
  have hdet : (infinityGram hσ τ (h.mapPair ∘ v') + (K.map f)ᵀ * K.map f).det = 0 := by
    rw [infinityGram_mapPair, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_add f (map_add f)]
    exact (RingHom.map_det f.toRingHom _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hmem)
  obtain ⟨x, hx₀, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [Matrix.add_mulVec] at hx
  have hKx : K.map f *ᵥ x = 0 := by
    have h₁ := congrArg ((A.map f)ᵀ *ᵥ ·) hx
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h₁
    rwa [hA'.mul_infinityGram hσ hτ, Matrix.zero_mulVec, zero_add, ← Matrix.mul_assoc,
      ← transpose_mul, hK', transpose_one, Matrix.one_mul] at h₁
  rw [← Matrix.mulVec_mulVec, hKx, Matrix.mulVec_zero, add_zero] at hx
  obtain ⟨z, rfl⟩ := hA'.exists_mulVec_eq hc hσ hτ hT' hw hw' hx
  rw [Matrix.mulVec_mulVec, hK', Matrix.one_mulVec] at hKx
  exact hx₀ (by rw [hKx, Matrix.mulVec_zero])

/-- The determinant of the pairing at infinity of the sections of a twist, bordered by functionals
dual to a frame of a smaller twist without first cohomology, is a unit. -/
theorem isUnit_det_bordered (hc : FDComod.IsComatrix (k := k) c) (hσ : IsSelfPairing c σ)
    {τ : C.A₁ →ₗ[k] k} (hτ : IsDualising (C.s ^ j) τ) (hT : Function.Surjective (T.cech c m))
    (hv : T.IsFrame c m v) (hv' : T.IsFrame c (m + j) v') {r : Fin a → T.P₀.rows c →ₗ[R] R}
    (hr : ∀ l i, r l (v i).1 = if l = i then 1 else 0) :
    IsUnit (bordered (infinityGram hσ τ v') (Matrix.of fun l i ↦ r l (v' i).1)).det := by
  obtain ⟨A, hA⟩ := exists_isTransition hv.mem hv'
  have hK : (Matrix.of fun l i ↦ r l (v' i).1) * A = 1 := Matrix.ext fun l i ↦ by
    rw [Matrix.one_apply, ← hr l i, show (v i).1 = ∑ p, A p i • (v' p).1 from
      (congrArg Prod.fst (hA i)).trans Prod.fst_sum]
    simp [Matrix.mul_apply, mul_comm]
  rw [det_bordered_eq (hA.infinityGram_mul hσ hτ) (hA.mul_infinityGram hσ hτ) hK, hK]
  simpa using (isUnit_one.neg.pow _).mul (hA.isUnit_det_add hc hσ hτ hT hv hv' hK)

/-- **Frames of two twists of one family**: the traces of a derivation of the family in them differ
by half the logarithmic derivative of a unit. -/
theorem exists_isUnit_of_isFrame_add [Infinite k] (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) (hT : Function.Surjective (T.cech c m)) (hv : T.IsFrame c m v)
    (hv' : T.IsFrame c (m + j) v') :
    ∃ g, IsUnit g ∧ ∀ (x : Atiyah T) (N : Matrix (Fin a) (Fin a) R)
      (N' : Matrix (Fin a') (Fin a') R), IsMatrixOf v x N → IsMatrixOf v' x N' →
        x.base g = 2 * (N'.trace - N.trace) * g := by
  obtain ⟨τ, hτ⟩ := exists_isDualising (k := k) (C.s_pow_ne_zero j)
  obtain ⟨A, hA⟩ := exists_isTransition hv.mem hv'
  obtain ⟨K, hK⟩ := hA.exists_mul_eq_one hc hT hv
  refine ⟨_, hA.isUnit_det_add hc hσ hτ hT hv hv' hK, fun x N N' hN hN' ↦ ?_⟩
  exact apply_det_add x.base.toAddMonoidHom x.leibniz (hA.infinityGram_mul hσ hτ)
    (hA.mul_infinityGram hσ hτ) hK (base_infinityGram hσ τ hN') (hA.base_apply hv' hN hN')

/-- **Frames of two twists of one family**: the traces of a derivation of the family in them differ
by half the logarithmic derivative of a unit. -/
theorem exists_isUnit_trace_sub [Infinite k] (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) {m' : ℤ} (hT : Function.Surjective (T.cech c m))
    (hv : T.IsFrame c m v) (hT' : Function.Surjective (T.cech c m')) (hv' : T.IsFrame c m' v') :
    ∃ g, IsUnit g ∧ ∀ (x : Atiyah T) (N : Matrix (Fin a) (Fin a) R)
      (N' : Matrix (Fin a') (Fin a') R), IsMatrixOf v x N → IsMatrixOf v' x N' →
        x.base g = 2 * (N'.trace - N.trace) * g := by
  rcases le_total m m' with hm | hm
  · obtain ⟨j, rfl⟩ := Int.le.dest hm
    exact exists_isUnit_of_isFrame_add hc hσ hT hv hv'
  · obtain ⟨j, rfl⟩ := Int.le.dest hm
    obtain ⟨g, hg, h⟩ := exists_isUnit_of_isFrame_add hc hσ hT' hv' hv
    obtain ⟨g, rfl⟩ := hg
    refine ⟨_, g⁻¹.isUnit, fun x N N' hN hN' ↦ ?_⟩
    have h₁ := h x N' N hN' hN
    have h₂ := x.leibniz (g⁻¹ : Rˣ) g
    have h₃ : x.base 1 = 0 := by simpa using x.leibniz 1 1
    have h₄ : ((g⁻¹ : Rˣ) : R) * g = 1 := g.inv_mul
    rw [h₄, h₃, AlgHom.id_apply, AlgHom.id_apply, h₁] at h₂
    linear_combination -((g⁻¹ : Rˣ) : R) * h₂ - (x.base ((g⁻¹ : Rˣ) : R) +
      2 * (N.trace - N'.trace) * ((g⁻¹ : Rˣ) : R)) * h₄

end SatakeTheory.CoarseFunctor
