/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.Wall.BandPush
import Canon.Lemmas.Skein.Wall.FramingHomotopy
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Turning closed bands over

In the thickened surface `S × ℝ` of an oriented surface a closed band and the same band turned
over, the transversal variable reversed, are framings of the same core in the same class: the
band is rotated by half a turn about its core.  The rotation needs an orientation of the normal
planes of the core; it is here a consequence of `Skein.KRel.framingHomotopic_of_not_opposite`:
both bands are nowhere opposite to a third band with the same core which is transverse to them.

## Main results

* `Skein.KRel.crossVec`: the vector product of `ℝ³`, with the triple product
  `Skein.KRel.inner_crossVec_map` under a linear map.
* `Skein.KRel.exists_chartPush_finset`: a band is pushed off itself along finitely many fibre
  charts, one after the other (`Skein.KRel.exists_chartPush`).
* `Skein.KRel.exists_transverse_push`: for a fibred map from an oriented three-manifold, a band
  has a band with the same core which is transverse to it along the core: in each fibre chart
  the band is pushed in the direction of the vector product of its two partial derivatives, and
  these directions are on the same side in all fibre charts, because the changes of fibre charts
  preserve the orientation.
* `Skein.KRel.framingHomotopic_flip`: a germ of a tangle and the germ with some closed bands
  turned over are framings in the same class.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### The vector product in the space of a fibre chart -/

/-- The vector product of two vectors of the space `ℝ³` of a fibre chart. -/
def crossVec (A B : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp A) (WithLp.ofLp B))

/-- The first coordinate of the vector product. -/
theorem crossVec_apply_zero (A B : EuclideanSpace ℝ (Fin 3)) :
    crossVec A B 0 = A 1 * B 2 - A 2 * B 1 := by
  simp [crossVec, cross_apply]

/-- The second coordinate of the vector product. -/
theorem crossVec_apply_one (A B : EuclideanSpace ℝ (Fin 3)) :
    crossVec A B 1 = A 2 * B 0 - A 0 * B 2 := by
  simp [crossVec, cross_apply]

/-- The third coordinate of the vector product. -/
theorem crossVec_apply_two (A B : EuclideanSpace ℝ (Fin 3)) :
    crossVec A B 2 = A 0 * B 1 - A 1 * B 0 := by
  simp [crossVec, cross_apply]

/-- The triple product of three vectors of space, in coordinates. -/
theorem inner_crossVec (A B Z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (crossVec A B) Z = (A 1 * B 2 - A 2 * B 1) * Z 0 + (A 2 * B 0 - A 0 * B 2) * Z 1 +
      (A 0 * B 1 - A 1 * B 0) * Z 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, crossVec_apply_zero, crossVec_apply_one,
    crossVec_apply_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The vector product is orthogonal to its first factor. -/
theorem inner_crossVec_left (A B : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (crossVec A B) A = 0 := by
  rw [inner_crossVec]
  ring

/-- The vector product is orthogonal to its second factor. -/
theorem inner_crossVec_right (A B : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (crossVec A B) B = 0 := by
  rw [inner_crossVec]
  ring

/-- The vector product of two linearly independent vectors does not vanish. -/
theorem crossVec_ne_zero {A B : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ x y : ℝ, x • A + y • B = 0 → x = 0 ∧ y = 0) : crossVec A B ≠ 0 := by
  intro h0
  have h00 : A 1 * B 2 - A 2 * B 1 = 0 := by
    rw [← crossVec_apply_zero, h0]; rfl
  have h01 : A 2 * B 0 - A 0 * B 2 = 0 := by
    rw [← crossVec_apply_one, h0]; rfl
  have h02 : A 0 * B 1 - A 1 * B 0 = 0 := by
    rw [← crossVec_apply_two, h0]; rfl
  have key : ∀ i : Fin 3, A i = 0 := by
    intro i
    have h1 : B i • A + (-A i) • B = 0 := by
      ext j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    have := (h _ _ h1).2
    linarith
  have hA : A = 0 := by
    ext i
    simpa using key i
  have := (h 1 0 (by simp [hA])).1
  exact one_ne_zero this

/-- A linear map of space multiplies the triple product by its determinant. -/
theorem inner_crossVec_map (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (A B Z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (crossVec (L A) (L B)) (L Z) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => L (EuclideanSpace.single j (1 : ℝ))) * inner ℝ (crossVec A B) Z := by
  have hv : ∀ v : EuclideanSpace ℝ (Fin 3), ∀ i : Fin 3,
      L v i = v 0 * L (EuclideanSpace.single 0 (1 : ℝ)) i +
        v 1 * L (EuclideanSpace.single 1 (1 : ℝ)) i +
        v 2 * L (EuclideanSpace.single 2 (1 : ℝ)) i := by
    intro v i
    have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
        v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [inner_crossVec, inner_crossVec, Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  rw [hv A 0, hv A 1, hv A 2, hv B 0, hv B 1, hv B 2, hv Z 0, hv Z 1, hv Z 2]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-! ### Pushing a band off itself along fibre charts -/

section Push

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}

/-- **Pushing a band off itself along several fibre charts.**  Let `f` be a smooth map of the
plane of period `1` in the first variable and, for finitely many fibre charts `ψ k`, let `ν k` be
a smooth field of vectors of `ℝ³` of period `1` which vanishes near the parameters whose core
point is not in the image of `ψ k`.  Then there is a smooth map `g` of period `1` with the same
core whose transversal derivative along the core, read in any fibre chart, is that of `f` plus
the sum of the fields `ν k` carried over by the changes of charts. -/
theorem exists_chartPush_finset {ι : Type*} (K : Finset ι)
    {e : ι → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : ι → EuclideanSpace ℝ (Fin 3) → M} (hψ : ∀ k ∈ K, Fibred.IsFibreChart o p (e k) (ψ k))
    {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hper : ∀ s t, f (s + 1, t) = f (s, t))
    {ν : ι → ℝ → EuclideanSpace ℝ (Fin 3)} (hν : ∀ k ∈ K, ContDiff ℝ ∞ (ν k))
    (hνper : ∀ k ∈ K, ∀ s, ν k (s + 1) = ν k s)
    (hsupp : ∀ k ∈ K, ∀ s ∈ tsupport (ν k), f (s, 0) ∈ range (ψ k)) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ s t, g (s + 1, t) = g (s, t)) ∧
      (∀ s, g (s, 0) = f (s, 0)) ∧
      ∀ {e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
        {ψ₀ : EuclideanSpace ℝ (Fin 3) → M}, Fibred.IsFibreChart o p e₀ ψ₀ →
        ∀ s, f (s, 0) ∈ range ψ₀ →
          fderiv ℝ (fun q => Fibred.fibreInv ψ₀ (g q)) (s, 0) (0, 1) =
            fderiv ℝ (fun q => Fibred.fibreInv ψ₀ (f q)) (s, 0) (0, 1) +
              ∑ k ∈ K, fderiv ℝ (fun q => Fibred.fibreInv ψ₀ (ψ k q))
                (Fibred.fibreInv (ψ k) (f (s, 0))) (ν k s) := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨f, hf, hper, fun _ => rfl, fun _ s _ => by simp⟩
  | insert k K hk ih =>
    obtain ⟨g', hg', hg'per, hg'core, hg'd⟩ := ih
      (fun j hj => hψ j (Finset.mem_insert_of_mem hj))
      (fun j hj => hν j (Finset.mem_insert_of_mem hj))
      (fun j hj => hνper j (Finset.mem_insert_of_mem hj))
      (fun j hj => hsupp j (Finset.mem_insert_of_mem hj))
    have hk' := Finset.mem_insert_self k K
    obtain ⟨g, hg, hgper, hgcore, hgd, hgev⟩ := exists_chartPush (hψ k hk') hg' hg'per
      (hν k hk') (hνper k hk') (fun s hs => by rw [hg'core]; exact hsupp k hk' s hs)
    refine ⟨g, hg, hgper, fun s => (hgcore s).trans (hg'core s), ?_⟩
    intro e₀ ψ₀ h₀ s hs
    rw [Finset.sum_insert hk]
    by_cases hsk : f (s, 0) ∈ range (ψ k)
    · have hsk' : g' (s, 0) ∈ range (ψ k) := by rw [hg'core]; exact hsk
      have hsk'' : g (s, 0) ∈ range (ψ k) := by rw [hgcore]; exact hsk'
      have hs' : g' (s, 0) ∈ range ψ₀ := by rw [hg'core]; exact hs
      have hs'' : g (s, 0) ∈ range ψ₀ := by rw [hgcore]; exact hs'
      have e1 := (hψ k hk').fderiv_fibreInv_comp_eq h₀ hg hsk'' hs''
      have e2 := (hψ k hk').fderiv_fibreInv_comp_eq h₀ hg' hsk' hs'
      have e3 : fderiv ℝ (fun q => Fibred.fibreInv ψ₀ (ψ k q)) (Fibred.fibreInv (ψ k) (f (s, 0)))
          (fderiv ℝ (fun q => Fibred.fibreInv (ψ k) (g' q)) (s, 0) (0, 1)) =
          fderiv ℝ (fun q => Fibred.fibreInv ψ₀ (f q)) (s, 0) (0, 1) +
            ∑ k ∈ K, fderiv ℝ (fun q => Fibred.fibreInv ψ₀ (ψ k q))
              (Fibred.fibreInv (ψ k) (f (s, 0))) (ν k s) := by
        rw [← hg'd h₀ s hs, e2, ContinuousLinearMap.comp_apply, hg'core]
      rw [e1, ContinuousLinearMap.comp_apply, (hgd s hsk').2, map_add, hgcore, hg'core, e3]
      abel
    · have hsk' : g' (s, 0) ∉ range (ψ k) := by rw [hg'core]; exact hsk
      have h0 : ν k s = 0 := by
        by_contra hne
        exact hsk (hsupp k hk' s (subset_tsupport _ hne))
      have hev : (fun q => Fibred.fibreInv ψ₀ (g q)) =ᶠ[𝓝 (s, 0)]
          fun q => Fibred.fibreInv ψ₀ (g' q) := by
        filter_upwards [hgev s hsk'] with q hq
        rw [hq]
      rw [hev.fderiv_eq, hg'd h₀ s hs, h0, map_zero, zero_add]

section Chart

variable {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The derivative along the core of a smooth map of the plane read in a fibre chart, applied to
a fixed vector, is a smooth function of the parameter of the core. -/
theorem contDiffAt_fderiv_fibreInv_comp (hψ : Fibred.IsFibreChart o p e ψ) {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {s : ℝ} (hs : f (s, 0) ∈ range ψ) (w : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun s => fderiv ℝ (fun q => Fibred.fibreInv ψ (f q)) (s, 0) w) s := by
  have h1 : ContDiffAt ℝ ∞ (fun q => Fibred.fibreInv ψ (f q)) (s, 0) :=
    hψ.contDiffAt_fibreInv_comp hf hs
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fun q => Fibred.fibreInv ψ (f q))) (s, 0) :=
    h1.fderiv_right (m := ∞) (by simp)
  have h3 : ContDiffAt ℝ ∞ (fun s : ℝ => (s, (0 : ℝ))) s := by fun_prop
  have h4 : ContDiffAt ℝ ∞ (fun s : ℝ => fderiv ℝ (fun q => Fibred.fibreInv ψ (f q)) (s, 0)) s :=
    ContDiffAt.comp s h2 h3
  exact h4.clm_apply contDiffAt_const

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- The derivative along the core of a map of period `1` has period `1`. -/
theorem fderiv_fibreInv_comp_add_one {f : ℝ × ℝ → M} (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (s : ℝ) :
    fderiv ℝ (fun q => Fibred.fibreInv ψ (f q)) (s + 1, 0) =
      fderiv ℝ (fun q => Fibred.fibreInv ψ (f q)) (s, 0) := by
  have h1 : (fun q : ℝ × ℝ => Fibred.fibreInv ψ (f q)) =
      fun q => Fibred.fibreInv ψ (f (q + ((1 : ℝ), (0 : ℝ)))) := by
    funext q
    rw [show q + ((1 : ℝ), (0 : ℝ)) = (q.1 + 1, q.2) by ext <;> simp, hper]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q : ℝ × ℝ => Fibred.fibreInv ψ (f q))
    (x := (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ))
  rw [← h1] at h2
  rw [h2]
  simp

/-- A linear relation between the derivatives of two smooth maps of the plane with the same
value at a parameter, read in a fibre chart. -/
theorem fderiv_fibreInv_comp_eq_of_mfderiv_eq (hψ : Fibred.IsFibreChart o p e ψ)
    {f g : ℝ × ℝ → M} {q : ℝ × ℝ} (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f q)
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g q) (hgf : g q = f q) (hq : f q ∈ range ψ)
    {w u v : ℝ × ℝ} {α β : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ × ℝ) I g q w =
      α • mfderiv 𝓘(ℝ, ℝ × ℝ) I f q u + β • mfderiv 𝓘(ℝ, ℝ × ℝ) I f q v) :
    fderiv ℝ (fun x => Fibred.fibreInv ψ (g x)) q w =
      α • fderiv ℝ (fun x => Fibred.fibreInv ψ (f x)) q u +
        β • fderiv ℝ (fun x => Fibred.fibreInv ψ (f x)) q v := by
  have hq' : g q ∈ range ψ := by rw [hgf]; exact hq
  rw [mfderiv_eq_mfderiv_fibreChart hψ hg hq', mfderiv_eq_mfderiv_fibreChart hψ hf hq,
    mfderiv_eq_mfderiv_fibreChart hψ hf hq, hgf] at h
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (Fibred.fibreInv ψ (f q))
  have hP : Injective P := injective_mfderiv_of_preservesAt (hψ.preserves _)
  have h' : P (fderiv ℝ (fun x => Fibred.fibreInv ψ (g x)) q w) =
      α • P (fderiv ℝ (fun x => Fibred.fibreInv ψ (f x)) q u) +
        β • P (fderiv ℝ (fun x => Fibred.fibreInv ψ (f x)) q v) := h
  apply hP
  rw [h', map_add, map_smul, map_smul]

end Chart

/-- **A band transverse to a given band along its core.**  Let `p : M → F` be fibred, `M`
oriented, and let `f` be a smooth map of the plane into `M`, of period `1` in the first variable,
whose differential is injective along the core `s ↦ f (s, 0)`, the core lying in the interior.
Then there is a smooth map `g` of period `1` with the same core whose transversal derivative
along the core is nowhere in the tangent plane of `f`.  (In a fibre chart the vector product of
the two partial derivatives of `f` is such a direction; the changes of fibre charts preserve the
orientation, so these directions are glued by a partition of unity of the core.) -/
theorem exists_transverse_push (hp : Fibred.IsFibred o p) {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0)))
    (hint : ∀ s, I.IsInteriorPoint (f (s, 0))) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g ∧ (∀ s t, g (s + 1, t) = g (s, t)) ∧
      (∀ s, g (s, 0) = f (s, 0)) ∧
      ∀ s, ∀ α β : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) (0, 1) ≠
        α • mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) (1, 0) +
          β • mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) (0, 1) := by
  classical
  choose e ψ hψ hsrc using fun s₀ : ℝ => hp (f (s₀, 0)) (hint s₀)
  have hmem : ∀ s₀, f (s₀, 0) ∈ range (ψ s₀) := fun s₀ =>
    (hψ s₀).mem_range _ (hint s₀) (hsrc s₀)
  have hcore : Continuous fun s : ℝ => f (s, 0) := hf.continuous.comp (by fun_prop)
  obtain ⟨K, ρ, Sc, hρ, hρper, hSc, -, hScG, hρ0, hsum, hρnn⟩ :=
    Fibred.exists_periodic_partition (n := 1) (fun _ s₀ => {s | f (s, 0) ∈ range (ψ s₀)})
      (fun _ s₀ => (hψ s₀).isOpen_range.preimage hcore) (fun _ s₀ => hmem s₀)
      (fun _ s₀ s => by
        change f (s + 1, 0) ∈ range (ψ s₀) ↔ f (s, 0) ∈ range (ψ s₀)
        rw [hper])
  -- the two partial derivatives along the core, in the charts, and the fields
  let A : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s₀ s =>
    fderiv ℝ (fun q => Fibred.fibreInv (ψ s₀) (f q)) (s, 0) (1, 0)
  let B : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s₀ s =>
    fderiv ℝ (fun q => Fibred.fibreInv (ψ s₀) (f q)) (s, 0) (0, 1)
  let ν : Fin 1 × ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun k s =>
    ρ k 0 s • crossVec (A k.2 s) (B k.2 s)
  have hν0 : ∀ k s, s ∉ Sc k → ν k s = 0 := fun k s hs => by
    simp only [ν, hρ0 k 0 s (Or.inr hs), zero_smul]
  have hνsmooth : ∀ k, ContDiff ℝ ∞ (ν k) := by
    intro k
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s ∈ Sc k
    · have hsG : f (s, 0) ∈ range (ψ k.2) := hScG k hs
      have hA := contDiffAt_euclidean.1 (contDiffAt_fderiv_fibreInv_comp (hψ k.2) hf hsG (1, 0))
      have hB := contDiffAt_euclidean.1 (contDiffAt_fderiv_fibreInv_comp (hψ k.2) hf hsG (0, 1))
      refine (hρ k 0).contDiffAt.smul ?_
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, crossVec_apply_zero]
        exact ((hA 1).mul (hB 2)).sub ((hA 2).mul (hB 1))
      · simp only [Fin.mk_one, crossVec_apply_one]
        exact ((hA 2).mul (hB 0)).sub ((hA 0).mul (hB 2))
      · simp only [Fin.reduceFinMk, crossVec_apply_two]
        exact ((hA 0).mul (hB 1)).sub ((hA 1).mul (hB 0))
    · have h0 : ν k =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(hSc k).isOpen_compl.mem_nhds hs] with s' hs'
        exact hν0 k s' hs'
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hνper : ∀ k s, ν k (s + 1) = ν k s := by
    intro k s
    simp only [ν, A, B, hρper, fderiv_fibreInv_comp_add_one hper]
  have hνsupp : ∀ k, ∀ s ∈ tsupport (ν k), f (s, 0) ∈ range (ψ k.2) := by
    intro k s hs
    have h1 : tsupport (ν k) ⊆ Sc k := closure_minimal (fun s' hs' => by
      by_contra hn
      exact hs' (hν0 k s' hn)) (hSc k)
    exact hScG k (h1 hs)
  obtain ⟨g, hg, hgper, hgcore, hgd⟩ := exists_chartPush_finset K (e := fun k => e k.2)
    (ψ := fun k => ψ k.2) (fun k _ => hψ k.2) hf hper (fun k _ => hνsmooth k)
    (fun k _ => hνper k) (fun k _ => hνsupp k)
  refine ⟨g, hg, hgper, hgcore, fun s α β hαβ => ?_⟩
  -- a chart with positive weight at `s`
  obtain ⟨k₀, hk₀, hk₀ne⟩ : ∃ k ∈ K, ρ k 0 s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hsum 0 s
    rw [Finset.sum_eq_zero hcon] at h1
    exact zero_ne_one h1
  have hk₀pos : 0 < ρ k₀ 0 s := lt_of_le_of_ne (hρnn k₀ 0 s) (Ne.symm hk₀ne)
  have hs₀ : f (s, 0) ∈ range (ψ k₀.2) := by
    refine hScG k₀ ?_
    by_contra hn
    exact hk₀ne (hρ0 k₀ 0 s (Or.inr hn))
  -- the relation read in this chart
  have hrel := fderiv_fibreInv_comp_eq_of_mfderiv_eq (hψ k₀.2) hf.contMDiffAt hg.contMDiffAt
    (hgcore s) hs₀ hαβ
  rw [hgd (hψ k₀.2) s hs₀] at hrel
  -- the two partial derivatives are linearly independent
  have hind : ∀ x y : ℝ, x • A k₀.2 s + y • B k₀.2 s = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have h1 : fderiv ℝ (fun q => Fibred.fibreInv (ψ k₀.2) (f q)) (s, 0) (x, y) = 0 := by
      have h2 : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [h2, map_add, map_smul, map_smul]
      exact hxy
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) (x, y) = 0 := by
      rw [mfderiv_eq_mfderiv_fibreChart (hψ k₀.2) hf.contMDiffAt hs₀, h1]
      exact map_zero _
    have h3 : ((x, y) : ℝ × ℝ) = 0 := hinj s (h2.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  -- the terms of the triple product
  have hterm : ∀ k : Fin 1 × ℝ, ∀ hk : f (s, 0) ∈ range (ψ k.2),
      inner ℝ (crossVec (A k₀.2 s) (B k₀.2 s))
        (fderiv ℝ (fun q => Fibred.fibreInv (ψ k₀.2) (ψ k.2 q))
          (Fibred.fibreInv (ψ k.2) (f (s, 0))) (ν k s)) =
      ρ k 0 s * ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => fderiv ℝ (fun q => Fibred.fibreInv (ψ k₀.2) (ψ k.2 q))
          (Fibred.fibreInv (ψ k.2) (f (s, 0))) (EuclideanSpace.single j (1 : ℝ))) *
        inner ℝ (crossVec (A k.2 s) (B k.2 s)) (crossVec (A k.2 s) (B k.2 s))) := by
    intro k hk
    have e1 := (hψ k.2).fderiv_fibreInv_comp_eq (hψ k₀.2) hf hk hs₀
    have eA : A k₀.2 s = fderiv ℝ (fun q => Fibred.fibreInv (ψ k₀.2) (ψ k.2 q))
        (Fibred.fibreInv (ψ k.2) (f (s, 0))) (A k.2 s) := by
      simp only [A]
      rw [e1]
      rfl
    have eB : B k₀.2 s = fderiv ℝ (fun q => Fibred.fibreInv (ψ k₀.2) (ψ k.2 q))
        (Fibred.fibreInv (ψ k.2) (f (s, 0))) (B k.2 s) := by
      simp only [B]
      rw [e1]
      rfl
    rw [eA, eB]
    simp only [ν]
    rw [map_smul, inner_smul_right, inner_crossVec_map]
  have hdet : ∀ k : Fin 1 × ℝ, ∀ hk : f (s, 0) ∈ range (ψ k.2),
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => fderiv ℝ (fun q => Fibred.fibreInv (ψ k₀.2) (ψ k.2 q))
          (Fibred.fibreInv (ψ k.2) (f (s, 0))) (EuclideanSpace.single j (1 : ℝ))) := by
    intro k hk
    refine (hψ k.2).det_fderiv_transition_pos (hψ k₀.2) ?_
    rw [(hψ k.2).apply_fibreInv hk]
    exact hs₀
  have hpos : 0 < inner ℝ (crossVec (A k₀.2 s) (B k₀.2 s)) (B k₀.2 s + ∑ k ∈ K,
      fderiv ℝ (fun q => Fibred.fibreInv (ψ k₀.2) (ψ k.2 q))
        (Fibred.fibreInv (ψ k.2) (f (s, 0))) (ν k s)) := by
    rw [inner_add_right, inner_crossVec_right, zero_add, inner_sum]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, hk₀, ?_⟩
    · by_cases hk : f (s, 0) ∈ range (ψ k.2)
      · rw [hterm k hk]
        exact mul_nonneg (hρnn k 0 s) (mul_nonneg (hdet k hk).le real_inner_self_nonneg)
      · have h0 : ν k s = 0 := hν0 k s fun hn => hk (hScG k hn)
        rw [h0, map_zero, inner_zero_right]
    · rw [hterm k₀ hs₀]
      refine mul_pos hk₀pos (mul_pos (hdet k₀ hs₀) ?_)
      exact lt_of_le_of_ne real_inner_self_nonneg
        (Ne.symm (inner_self_ne_zero.2 (crossVec_ne_zero hind)))
  have hrel' : B k₀.2 s + ∑ k ∈ K, fderiv ℝ (fun q => Fibred.fibreInv (ψ k₀.2) (ψ k.2 q))
      (Fibred.fibreInv (ψ k.2) (f (s, 0))) (ν k s) = α • A k₀.2 s + β • B k₀.2 s := hrel
  rw [hrel', inner_add_right, inner_smul_right, inner_smul_right, inner_crossVec_left,
    inner_crossVec_right] at hpos
  simp at hpos

end Push

/-! ### Linear algebra of the framings -/

/-- If the image of `(0, 1)` under an injective linear map of the plane is a combination of the
images of `(1, 0)` and `(0, 1)`, the second coefficient is `1`. -/
theorem eq_one_of_apply_eq_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ℝ × ℝ →L[ℝ] V} (hL : Injective L) {α β : ℝ}
    (h : L (0, 1) = α • L (1, 0) + β • L (0, 1)) : β = 1 := by
  have h1 : L (0, 1) = L (α, β) := by
    rw [h, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h2 := congrArg Prod.snd (hL h1)
  exact h2.symm

/-- A linear map of the plane which agrees at `(1, 0)` with an injective linear map and whose
value at `(0, 1)` is not in the image of that map is injective. -/
theorem injective_of_apply_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L L' : ℝ × ℝ →L[ℝ] V} (hL : Injective L) (hT : L' (1, 0) = L (1, 0))
    (hW : ∀ α β : ℝ, L' (0, 1) ≠ α • L (1, 0) + β • L (0, 1)) : Injective L' := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have h1 : L' (x, y) = x • L (1, 0) + y • L' (0, 1) := by
    rw [← hT, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [h1] at hxy
  have hy : y = 0 := by
    by_contra hy
    refine hW (-(x / y)) 0 ?_
    have h2 : y • L' (0, 1) = -(x • L (1, 0)) := eq_neg_of_add_eq_zero_right hxy
    have h3 : L' (0, 1) = y⁻¹ • (y • L' (0, 1)) := by rw [smul_smul, inv_mul_cancel₀ hy, one_smul]
    rw [h3, h2, zero_smul, add_zero, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  rw [hy, zero_smul, add_zero, ← map_smul] at hxy
  have h4 : x • ((1 : ℝ), (0 : ℝ)) = 0 := hL (hxy.trans (map_zero L).symm)
  have hx : x = 0 := by simpa using congrArg Prod.fst h4
  rw [hx, hy]
  rfl

/-- The image of `(0, -1)` under an injective linear map of the plane is not a combination of
its image of `(1, 0)` and of a vector outside its image. -/
theorem false_of_apply_neg_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ℝ × ℝ →L[ℝ] V} (hL : Injective L) {W : V}
    (hW : ∀ α β : ℝ, W ≠ α • L (1, 0) + β • L (0, 1)) {α β : ℝ}
    (h : L (0, -1) = α • L (1, 0) + β • W) : False := by
  by_cases hβ : β = 0
  · rw [hβ, zero_smul, add_zero, ← map_smul] at h
    have h1 := congrArg Prod.snd (hL h)
    simp at h1
  · refine hW (-(α / β)) (-(1 / β)) ?_
    have h2 : β • W = L (0, -1) - α • L (1, 0) := by rw [h]; abel
    have h3 : W = β⁻¹ • (β • W) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
    have h4 : L (0, -1) = -L (0, 1) := by
      rw [← map_neg]
      congr 1
      ext <;> simp
    rw [h3, h2, h4, smul_sub, smul_neg, smul_smul, neg_smul, neg_smul, div_eq_inv_mul,
      div_eq_inv_mul, mul_one]
    abel

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two maps of the plane with the same core have the same derivative along the core. -/
theorem mfderiv_apply_eq_of_core_eq {f g : ℝ × ℝ → M} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (s, 0))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g (s, 0)) (hcore : ∀ s, g (s, 0) = f (s, 0)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0) (1, 0) = mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) (1, 0) := by
  have hγ : HasFDerivAt (fun s : ℝ => (s, (0 : ℝ)))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, (0 : ℝ))) s :=
    hγ.differentiableAt.mdifferentiableAt
  have e : g ∘ (fun s : ℝ => (s, (0 : ℝ))) = f ∘ fun s : ℝ => (s, (0 : ℝ)) := funext hcore
  have h1 := mfderiv_comp s hg hγ'
  have h2 := mfderiv_comp s hf hγ'
  rw [e] at h1
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, (0 : ℝ))) s (1 : ℝ) =
      ((1 : ℝ), (0 : ℝ)) := by
    rw [mfderiv_eq_fderiv, hγ.fderiv]
    rfl
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, (0 : ℝ))) s (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, (0 : ℝ))) s (1 : ℝ)) :=
    DFunLike.congr_fun (h1.symm.trans h2) (1 : ℝ)
  rw [h3] at h4
  exact h4

/-- The differential of a map of the plane with the transversal variable reversed. -/
theorem mfderiv_comp_neg_snd {f : ℝ × ℝ → M} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (s, 0)) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => f (p.1, -p.2)) (s, 0) w =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) (w.1, -w.2) := by
  have hφ : HasFDerivAt (fun p : ℝ × ℝ => (p.1, -p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, (0 : ℝ)) :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  have hφ' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1, -p.2))
      (s, (0 : ℝ)) := hφ.differentiableAt.mdifferentiableAt
  have hpt : (fun p : ℝ × ℝ => (p.1, -p.2)) (s, (0 : ℝ)) = (s, 0) := by simp
  have h1 := mfderiv_comp_of_eq hf hφ' hpt
  have h2 : (fun p : ℝ × ℝ => f (p.1, -p.2)) = f ∘ fun p : ℝ × ℝ => (p.1, -p.2) := rfl
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1, -p.2)) (s, (0 : ℝ)) w =
      (w.1, -w.2) := by
    rw [mfderiv_eq_fderiv, hφ.fderiv]
    rfl
  rw [h2, h1]
  change mfderiv 𝓘(ℝ, ℝ × ℝ) I f ((fun p : ℝ × ℝ => (p.1, -p.2)) (s, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => (p.1, -p.2)) (s, (0 : ℝ)) w) = _
  rw [h3, hpt]

end Manifold

/-! ### Turning closed bands over -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A germ of a tangle whose closed bands are replaced by maps with the same cores and with
injective differentials along them is a germ of a tangle. -/
theorem IsTangleGerm.of_closed_core_eq {X : Set S} {n m : ℕ} {c c' : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (c' i))
    (hper : ∀ i s t, c' i (s + 1, t) = c' i (s, t))
    (hinj : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c' i) (s, 0)))
    (hcore : ∀ i s, c' i (s, 0) = c i (s, 0)) : IsTangleGerm I X c' a where
  closed := ⟨hc, hper, hinj, fun i j s s' h =>
    hg.closed.2.2.2.1 i j s s' (by rw [← hcore, ← hcore]; exact h), fun i s => by
      rw [hcore]
      exact hg.closed.2.2.2.2 i s⟩
  contMDiffOn := hg.contMDiffOn
  injective_mfderivWithin := hg.injective_mfderivWithin
  arc_injective := hg.arc_injective
  closed_ne_arc := fun i s j t ht => by
    rw [hcore]
    exact hg.closed_ne_arc i s j t ht
  mem_boundary_iff := hg.mem_boundary_iff
  end_vertical := hg.end_vertical
  end_upward := hg.end_upward
  end_height := hg.end_height

/-- **Turning closed bands over.**  In the thickened oriented surface a germ of a tangle and the
same germ with some of its closed bands turned over (the transversal variable reversed) are
framings of the same cores in the same class: both are joined, by
`Skein.KRel.framingHomotopic_of_not_opposite`, to a germ with the same cores whose turned bands
are transverse to the given ones (`Skein.KRel.exists_transverse_push`). -/
theorem framingHomotopic_flip [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {X : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (δ : Fin n → Bool) :
    FramingHomotopic I X c (fun i p => c i (p.1, if δ i then -p.2 else p.2)) a a := by
  classical
  have hfib := Fibred.isFibred_fst hE o
  have hmd : ∀ i s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) := fun i s =>
    (hg.closed.1 i).mdifferentiable (by simp) (s, 0)
  -- bands with the same cores, transverse to the given ones
  choose h hh hhper hhcore hhtr using fun i => exists_transverse_push hfib (hg.closed.1 i)
    (hg.closed.2.1 i) (hg.closed.2.2.1 i) (hg.closed.2.2.2.2 i)
  have hhmd : ∀ i s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (h i) (s, 0) := fun i s =>
    (hh i).mdifferentiable (by simp) (s, 0)
  have hhT : ∀ i s, mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (h i) (s, 0) (1, 0) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0) (1, 0) := fun i s =>
    mfderiv_apply_eq_of_core_eq (hmd i s) (hhmd i s) (hhcore i)
  have hhinj : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (h i) (s, 0)) := by
    intro i s
    have h1 := injective_of_apply_ne (V := E × ℝ)
      (L := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0))
      (L' := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (h i) (s, 0))
      (hg.closed.2.2.1 i s) (hhT i s) (hhtr i s)
    exact h1
  -- the three germs
  set c₁ : Fin n → ℝ × ℝ → S × ℝ := fun i => if δ i then h i else c i with hc₁
  set c₂ : Fin n → ℝ × ℝ → S × ℝ := fun i p => c i (p.1, if δ i then -p.2 else p.2) with hc₂
  have hc₁t : ∀ i, δ i = true → c₁ i = h i := fun i hi => if_pos hi
  have hc₁f : ∀ i, δ i = false → c₁ i = c i := fun i hi => if_neg (by simp [hi])
  have hc₂t : ∀ i, δ i = true → c₂ i = fun p : ℝ × ℝ => c i (p.1, -p.2) := fun i hi => by
    funext p
    simp only [hc₂, hi, if_true]
  have hc₂f : ∀ i, δ i = false → c₂ i = c i := fun i hi => by
    funext p
    simp [hc₂, hi]
  have hneg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (p.1, -p.2)) :=
    (contDiff_fst.prodMk contDiff_snd.neg).contMDiff
  have hg₁ : IsTangleGerm I X c₁ a := by
    refine hg.of_closed_core_eq (fun i => ?_) (fun i s t => ?_) (fun i s => ?_) (fun i s => ?_)
    all_goals cases hi : δ i
    · rw [hc₁f i hi]; exact hg.closed.1 i
    · rw [hc₁t i hi]; exact hh i
    · rw [hc₁f i hi]; exact hg.closed.2.1 i s t
    · rw [hc₁t i hi]; exact hhper i s t
    · rw [hc₁f i hi]; exact hg.closed.2.2.1 i s
    · rw [hc₁t i hi]; exact hhinj i s
    · rw [hc₁f i hi]
    · rw [hc₁t i hi]; exact hhcore i s
  have hg₂ : IsTangleGerm I X c₂ a := by
    refine hg.of_closed_core_eq (fun i => ?_) (fun i s t => ?_) (fun i s => ?_) (fun i s => ?_)
    all_goals cases hi : δ i
    · rw [hc₂f i hi]; exact hg.closed.1 i
    · rw [hc₂t i hi]; exact (hg.closed.1 i).comp hneg
    · rw [hc₂f i hi]; exact hg.closed.2.1 i s t
    · rw [hc₂t i hi]; exact hg.closed.2.1 i s (-t)
    · rw [hc₂f i hi]; exact hg.closed.2.2.1 i s
    · rw [hc₂t i hi]
      intro w w' hww
      have e1 := mfderiv_comp_neg_snd (hmd i s) w
      have e2 := mfderiv_comp_neg_snd (hmd i s) w'
      have h1 := hg.closed.2.2.1 i s ((e1.symm.trans hww).trans e2)
      have h2 := congrArg Prod.fst h1
      have h3 := congrArg Prod.snd h1
      simp only [neg_inj] at h2 h3
      exact Prod.ext h2 h3
    · rw [hc₂f i hi]
    · rw [hc₂t i hi]; simp
  have harc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ α β : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (1, 0) +
          β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (0, 1) → 0 < β := by
    intro j t ht α β hab
    have h1 := eq_one_of_apply_eq_of_injective (V := E × ℝ)
      (L := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0))
      (hg.injective_mfderivWithin j t ht) hab
    rw [h1]
    exact one_pos
  have h01 : FramingHomotopic I X c c₁ a a := by
    refine framingHomotopic_of_not_opposite hg hg₁ ?_ ?_ harc
    · rintro (i | j) s -
      · change c i (s, 0) = c₁ i (s, 0)
        cases hi : δ i
        · rw [hc₁f i hi]
        · rw [hc₁t i hi, hhcore]
      · rfl
    · intro i s α β hab
      cases hi : δ i
      · rw [hc₁f i hi] at hab
        have h1 := eq_one_of_apply_eq_of_injective (V := E × ℝ)
          (L := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)) (hg.closed.2.2.1 i s) hab
        rw [h1]
        exact one_pos
      · rw [hc₁t i hi] at hab
        exact absurd hab (hhtr i s α β)
  have h12 : FramingHomotopic I X c₁ c₂ a a := by
    refine framingHomotopic_of_not_opposite hg₁ hg₂ ?_ ?_ harc
    · rintro (i | j) s -
      · change c₁ i (s, 0) = c₂ i (s, 0)
        cases hi : δ i
        · rw [hc₁f i hi, hc₂f i hi]
        · rw [hc₁t i hi, hc₂t i hi, hhcore]
          simp
      · rfl
    · intro i s α β hab
      cases hi : δ i
      · rw [hc₁f i hi, hc₂f i hi] at hab
        have h1 := eq_one_of_apply_eq_of_injective (V := E × ℝ)
          (L := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0)) (hg.closed.2.2.1 i s) hab
        rw [h1]
        exact one_pos
      · rw [hc₁t i hi, hc₂t i hi, mfderiv_comp_neg_snd (hmd i s), hhT i s] at hab
        exact (false_of_apply_neg_eq (V := E × ℝ)
          (L := mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c i) (s, 0))
          (hg.closed.2.2.1 i s) (hhtr i s) hab).elim
  exact h01.trans h12

end Skein.KRel
