import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.Complex.Basic

/-!
# Coordinates of a vector across a framed curve

For a velocity `v`, a framing vector `b` and a third vector `k` of a three-dimensional space the
plane coordinates of a vector are its components along `b` and `k`, read as a complex number.
They do not change under linear isomorphisms, so along curves in a manifold they may be computed
in any chart.
-/

noncomputable section

open Module Bundle Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed volume form on a space of dimension three. -/
def spaceVolume [FiniteDimensional ℝ E] (h : finrank ℝ E = 3) : E [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  (finBasisOfFinrankEq ℝ E h).det

variable [FiniteDimensional ℝ E] (h : finrank ℝ E = 3)

/-- The components along `b` and `k` of `n` in the frame `(v, b, k)`, as one complex number. -/
def frameCoord (v b k n : E) : ℂ :=
  ⟨spaceVolume h ![v, n, k] / spaceVolume h ![v, b, k],
    spaceVolume h ![v, b, n] / spaceVolume h ![v, b, k]⟩

variable {h} {v b k n : E}

/-- A positive triple spans, so its volume is not zero. -/
lemma spaceVolume_ne_zero_of_isPositiveFrame {o : Orientation ℝ E (Fin (finrank ℝ E))}
    (hv : IsPositiveFrame o fun i => ![v, b, k] (Fin.cast h i)) :
    spaceVolume h ![v, b, k] ≠ 0 := by
  obtain ⟨f, -, -, hpos⟩ := hv
  let e := finBasisOfFinrankEq ℝ E h
  intro h0
  have : (f.domDomCongr (finCongr h)) ![v, b, k] = 0 := by
    rw [(f.domDomCongr (finCongr h)).eq_smul_basis_det e, AlternatingMap.smul_apply]
    exact smul_eq_zero_of_right _ h0
  exact hpos.ne' this

/-- A frame of nonzero volume expands a vector by its plane coordinates and a multiple of the
first vector. -/
lemma exists_eq_frameCoord (hne : spaceVolume h ![v, b, k] ≠ 0) (n : E) :
    ∃ α : ℝ, n = α • v + (frameCoord h v b k n).re • b + (frameCoord h v b k n).im • k := by
  obtain ⟨hli, hsp⟩ :=
    ((finBasisOfFinrankEq ℝ E h).is_basis_iff_det (v := ![v, b, k])).2 (isUnit_iff_ne_zero.2 hne)
  let e := Basis.mk hli hsp.ge
  obtain ⟨x, y, z, hn⟩ : ∃ x y z : ℝ, n = x • v + y • b + z • k := by
    refine ⟨e.repr n 0, e.repr n 1, e.repr n 2, ?_⟩
    conv_lhs => rw [← e.sum_repr n]
    simp [Fin.sum_univ_three, e]
  refine ⟨x, ?_⟩
  have h₁ : spaceVolume h ![v, n, k] = y * spaceVolume h ![v, b, k] := by
    have hu : ∀ w, ![v, w, k] = Function.update ![v, b, k] 1 w := fun w => by
      funext i; fin_cases i <;> rfl
    rw [hn, hu, AlternatingMap.map_update_add, AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul, AlternatingMap.map_update_smul,
      AlternatingMap.map_update_smul, ← hu, ← hu, ← hu,
      (spaceVolume h).map_eq_zero_of_eq ![v, v, k] (i := 0) (j := 1) rfl (by decide),
      (spaceVolume h).map_eq_zero_of_eq ![v, k, k] (i := 1) (j := 2) rfl (by decide)]
    simp
  have h₂ : spaceVolume h ![v, b, n] = z * spaceVolume h ![v, b, k] := by
    have hu : ∀ w, ![v, b, w] = Function.update ![v, b, k] 2 w := fun w => by
      funext i; fin_cases i <;> rfl
    rw [hn, hu, AlternatingMap.map_update_add, AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul, AlternatingMap.map_update_smul,
      AlternatingMap.map_update_smul, ← hu, ← hu, ← hu,
      (spaceVolume h).map_eq_zero_of_eq ![v, b, v] (i := 0) (j := 2) rfl (by decide),
      (spaceVolume h).map_eq_zero_of_eq ![v, b, b] (i := 1) (j := 2) rfl (by decide)]
    simp
  simpa [frameCoord, h₁, h₂, mul_div_cancel_right₀ _ hne] using hn

variable (h) in
/-- The volume is linear in its second place. -/
lemma spaceVolume_middle (v k n n' : E) (r r' : ℝ) :
    spaceVolume h ![v, r • n + r' • n', k] =
      r * spaceVolume h ![v, n, k] + r' * spaceVolume h ![v, n', k] := by
  have hu : ∀ w, ![v, w, k] = Function.update ![v, 0, k] 1 w := fun w => by
    funext i; fin_cases i <;> rfl
  rw [hu (r • n + r' • n'), hu n, hu n', AlternatingMap.map_update_add,
    AlternatingMap.map_update_smul, AlternatingMap.map_update_smul, smul_eq_mul, smul_eq_mul]

variable (h) in
/-- The volume is linear in its last place. -/
lemma spaceVolume_last (v b n n' : E) (r r' : ℝ) :
    spaceVolume h ![v, b, r • n + r' • n'] =
      r * spaceVolume h ![v, b, n] + r' * spaceVolume h ![v, b, n'] := by
  have hu : ∀ w, ![v, b, w] = Function.update ![v, b, 0] 2 w := fun w => by
    funext i; fin_cases i <;> rfl
  rw [hu (r • n + r' • n'), hu n, hu n', AlternatingMap.map_update_add,
    AlternatingMap.map_update_smul, AlternatingMap.map_update_smul, smul_eq_mul, smul_eq_mul]

variable (h v b k) in
/-- The plane coordinates are linear in the vector. -/
lemma frameCoord_add_smul (n n' : E) (r r' : ℝ) :
    frameCoord h v b k (r • n + r' • n') =
      r • frameCoord h v b k n + r' • frameCoord h v b k n' := by
  apply Complex.ext
  · simp only [frameCoord, spaceVolume_middle, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [frameCoord, spaceVolume_last, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- The second vector has coordinate one. -/
lemma frameCoord_second (hne : spaceVolume h ![v, b, k] ≠ 0) : frameCoord h v b k b = 1 := by
  apply Complex.ext
  · simp [frameCoord, hne]
  · simp [frameCoord, (spaceVolume h).map_eq_zero_of_eq ![v, b, b] (i := 1) (j := 2) rfl
      (by decide)]

/-- The plane coordinates vanish exactly on the multiples of the first vector. -/
lemma frameCoord_eq_zero_iff (hne : spaceVolume h ![v, b, k] ≠ 0) :
    frameCoord h v b k n = 0 ↔ ∃ α : ℝ, n = α • v := by
  constructor
  · intro h0
    obtain ⟨α, hα⟩ := exists_eq_frameCoord hne n
    exact ⟨α, by simpa [h0] using hα⟩
  · rintro ⟨α, rfl⟩
    have := frameCoord_add_smul h v b k v v α 0
    rw [zero_smul, add_zero, zero_smul, add_zero] at this
    rw [this]
    refine smul_eq_zero_of_right _ (Complex.ext ?_ ?_)
    · simp [frameCoord, (spaceVolume h).map_eq_zero_of_eq ![v, v, k] (i := 0) (j := 1) rfl
        (by decide)]
    · simp [frameCoord, (spaceVolume h).map_eq_zero_of_eq ![v, b, v] (i := 0) (j := 2) rfl
        (by decide)]

/-- An isomorphism changes the volume by its determinant. -/
lemma spaceVolume_map (A : E →ₗ[ℝ] E) (x y z : E) :
    spaceVolume h ![A x, A y, A z] = LinearMap.det A * spaceVolume h ![x, y, z] := by
  rw [spaceVolume, ← Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A linear isomorphism keeps the plane coordinates. -/
lemma frameCoord_map (A : E ≃ₗ[ℝ] E) (v b k n : E) :
    frameCoord h (A v) (A b) (A k) (A n) = frameCoord h v b k n := by
  have hA : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' A).ne_zero
  have := spaceVolume_map (h := h) (A : E →ₗ[ℝ] E)
  simp only [LinearEquiv.coe_coe] at this
  simp only [frameCoord, this, mul_div_mul_left _ _ hA]

variable (h) in
/-- The volume of three smoothly varying vectors varies smoothly. -/
lemma contDiff_spaceVolume :
    ContDiff ℝ ∞ fun p : E × E × E => spaceVolume h ![p.1, p.2.1, p.2.2] := by
  let e := finBasisOfFinrankEq ℝ E h
  have hc : ∀ i, ContDiff ℝ ∞ fun x : E => e.repr x i := fun i =>
    (LinearMap.toContinuousLinearMap (e.coord i)).contDiff
  have hentry : ∀ i j, ContDiff ℝ ∞ fun p : E × E × E =>
      e.toMatrix ![p.1, p.2.1, p.2.2] i j := fun i j => by
    fin_cases j
    exacts [(hc i).comp contDiff_fst, (hc i).comp (contDiff_fst.comp contDiff_snd),
      (hc i).comp (contDiff_snd.comp contDiff_snd)]
  simp only [spaceVolume, Basis.det_apply, Matrix.det_fin_three]
  fun_prop

section Smooth

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] in
/-- The plane coordinates of smoothly varying vectors of one space are smooth. -/
lemma contMDiffAt_frameCoord_const {f g j l : N → E} {x : N}
    (hf : ContMDiffAt I 𝓘(ℝ, E) ∞ f x) (hg : ContMDiffAt I 𝓘(ℝ, E) ∞ g x)
    (hj : ContMDiffAt I 𝓘(ℝ, E) ∞ j x) (hl : ContMDiffAt I 𝓘(ℝ, E) ∞ l x)
    (hne : spaceVolume h ![f x, g x, j x] ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => frameCoord h (f y) (g y) (j y) (l y)) x := by
  have h₁ : ContMDiffAt I 𝓘(ℝ, E × E × E × E) ∞ (fun y => (f y, g y, j y, l y)) x :=
    hf.prodMk_space (hg.prodMk_space (hj.prodMk_space hl))
  have hw : ∀ P : E × E × E × E → E × E × E, ContDiff ℝ ∞ P →
      ContDiff ℝ ∞ fun q => spaceVolume h ![(P q).1, (P q).2.1, (P q).2.2] := fun P hP =>
    (contDiff_spaceVolume h).comp hP
  have hden := hw (fun q => (q.1, q.2.1, q.2.2.1)) (by fun_prop)
  have hre := hw (fun q => (q.1, q.2.2.2, q.2.2.1)) (by fun_prop)
  have him := hw (fun q => (q.1, q.2.1, q.2.2.2)) (by fun_prop)
  have hpair := (hre.contDiffAt.div (x := (f x, g x, j x, l x)) hden.contDiffAt (by exact hne)).prodMk
    (him.contDiffAt.div (x := (f x, g x, j x, l x)) hden.contDiffAt (by exact hne))
  have h₂ : ContDiffAt ℝ ∞ (fun q : E × E × E × E => frameCoord h q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f x, g x, j x, l x) := by
    refine (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ hpair).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    apply Complex.ext <;> simp [frameCoord]
  exact h₂.contMDiffAt.comp x h₁

/-- The plane coordinates of smooth fields along a map are smooth within a set. -/
lemma contMDiffWithinAt_frameCoord {γ : N → M} {v b k n : N → E} {s : Set N} {x : N}
    (hv : ContMDiffWithinAt I J.tangent ∞ (fun y => (TotalSpace.mk' E (E := (TangentSpace J : M → Type _)) (γ y) (v y))) s x)
    (hb : ContMDiffWithinAt I J.tangent ∞ (fun y => (TotalSpace.mk' E (E := (TangentSpace J : M → Type _)) (γ y) (b y))) s x)
    (hk : ContMDiffWithinAt I J.tangent ∞ (fun y => (TotalSpace.mk' E (E := (TangentSpace J : M → Type _)) (γ y) (k y))) s x)
    (hn : ContMDiffWithinAt I J.tangent ∞ (fun y => (TotalSpace.mk' E (E := (TangentSpace J : M → Type _)) (γ y) (n y))) s x)
    (hne : spaceVolume h ![v x, b x, k x] ≠ 0) :
    ContMDiffWithinAt I 𝓘(ℝ, ℂ) ∞ (fun y => frameCoord h (v y) (b y) (k y) (n y)) s x := by
  have hγ : ContMDiffWithinAt I J ∞ γ s x := (Bundle.contMDiffWithinAt_totalSpace.1 hv).1
  set e := trivializationAt E (TangentSpace J : M → Type _) (γ x) with he
  have hx : γ x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ x)
  have hev : ∀ᶠ y in nhdsWithin x s, γ y ∈ e.baseSet :=
    hγ.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)
  let L : ∀ y, γ y ∈ e.baseSet → E ≃ₗ[ℝ] E := fun y hy =>
    (e.continuousLinearEquivAt ℝ (γ y) hy).toLinearEquiv
  have hvol : spaceVolume h ![L x hx (v x), L x hx (b x), L x hx (k x)] ≠ 0 := by
    have hmap := spaceVolume_map (h := h) (L x hx : E →ₗ[ℝ] E) (v x) (b x) (k x)
    simp only [LinearEquiv.coe_coe] at hmap
    rw [hmap]
    exact mul_ne_zero (LinearEquiv.isUnit_det' (L x hx)).ne_zero hne
  have h₁ := (Bundle.contMDiffWithinAt_totalSpace.1 hv).2.prodMk_space
    ((Bundle.contMDiffWithinAt_totalSpace.1 hb).2.prodMk_space
      ((Bundle.contMDiffWithinAt_totalSpace.1 hk).2.prodMk_space
        (Bundle.contMDiffWithinAt_totalSpace.1 hn).2))
  have h₂ : ContMDiffAt 𝓘(ℝ, E × E × E × E) 𝓘(ℝ, ℂ) ∞
      (fun q : E × E × E × E => frameCoord h q.1 q.2.1 q.2.2.1 q.2.2.2)
      (L x hx (v x), L x hx (b x), L x hx (k x), L x hx (n x)) :=
    contMDiffAt_frameCoord_const (h := h) contDiffAt_fst.contMDiffAt
      (contDiffAt_fst.comp _ contDiffAt_snd).contMDiffAt
      (contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)).contMDiffAt
      (contDiffAt_snd.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)).contMDiffAt hvol
  refine (h₂.comp_contMDiffWithinAt x h₁).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with y hy
    exact (frameCoord_map (L y hy) (v y) (b y) (k y) (n y)).symm
  · exact (frameCoord_map (L x hx) (v x) (b x) (k x) (n x)).symm

/-- The plane coordinates of smooth fields along a map are smooth. -/
lemma contMDiffAt_frameCoord {γ : N → M} {v b k n : N → E} {x : N}
    (hv : ContMDiffAt I J.tangent ∞ (fun y => (TotalSpace.mk' E (E := (TangentSpace J : M → Type _)) (γ y) (v y))) x)
    (hb : ContMDiffAt I J.tangent ∞ (fun y => (TotalSpace.mk' E (E := (TangentSpace J : M → Type _)) (γ y) (b y))) x)
    (hk : ContMDiffAt I J.tangent ∞ (fun y => (TotalSpace.mk' E (E := (TangentSpace J : M → Type _)) (γ y) (k y))) x)
    (hn : ContMDiffAt I J.tangent ∞ (fun y => (TotalSpace.mk' E (E := (TangentSpace J : M → Type _)) (γ y) (n y))) x)
    (hne : spaceVolume h ![v x, b x, k x] ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => frameCoord h (v y) (b y) (k y) (n y)) x :=
  contMDiffWithinAt_univ.1 (contMDiffWithinAt_frameCoord hv.contMDiffWithinAt
    hb.contMDiffWithinAt hk.contMDiffWithinAt hn.contMDiffWithinAt hne)

end Smooth

end Canon
