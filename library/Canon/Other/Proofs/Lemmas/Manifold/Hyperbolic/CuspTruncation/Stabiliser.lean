import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso
import Canon.Other.Proofs.Manifold.Hyperbolic.CuspTruncation

/-!
# The cusps of a horoball truncation

In a horoball truncation, orientable or not, the stabiliser of each horoball is the lattice of
translations in whose basis the boundary torus is parametrised.

## Main results

* `Canon.IsHoroballTruncationBy.translation`
* `Canon.IsHoroballTruncationBy.exists_eq_translation`
-/

noncomputable section

open Set Topology Filter
open scoped MatrixGroups ComplexConjugate

namespace Canon

namespace UpperHalfSpace3

/-- The Poincaré extension of an upper triangular matrix with `|d| = 1`. -/
theorem smul_of_upper {A : SL(2, ℂ)} (hc : A 1 0 = 0) (hd : Complex.normSq (A 1 1) = 1)
    (p : UpperHalfSpace3) : (A • p).height = p.height ∧
      (A • p).base = (A 0 0 * p.base + A 0 1) * conj (A 1 1) := by
  have hN : p.heightFactor A = 1 := by simp [heightFactor, hc, hd]
  constructor <;> simp [smul_def, poincareExtension, hN, hc]

/-- A Poincaré extension that keeps one horizontal plane is upper triangular, with `|d| = 1`. -/
theorem upper_of_height_eq {A : SL(2, ℂ)} {h : ℝ} (hh : 0 < h)
    (hA : ∀ z, (A • (⟨z, h, hh⟩ : UpperHalfSpace3)).height = h) :
    A 1 0 = 0 ∧ Complex.normSq (A 1 1) = 1 := by
  have hN : ∀ z, Complex.normSq (A 1 0 * z + A 1 1) + Complex.normSq (A 1 0) * h ^ 2 = 1 := by
    intro z
    have h1 := hA z
    simp only [smul_def, poincareExtension, heightFactor] at h1
    have h2 : 0 < Complex.normSq (A 1 0 * z + A 1 1) + Complex.normSq (A 1 0) * h ^ 2 :=
      heightFactor_pos ⟨z, h, hh⟩ A
    rw [div_eq_iff h2.ne'] at h1
    exact mul_left_cancel₀ hh.ne' (h1.symm.trans (mul_one h).symm)
  have hc : A 1 0 = 0 := by
    by_contra hc
    have h1 := hN (-(A 1 1) / A 1 0)
    have h2 := hN ((1 - A 1 1) / A 1 0)
    rw [mul_div_cancel₀ _ hc] at h1 h2
    simp at h1 h2
    rcases h2 with h2 | h2
    · exact hc h2
    · exact hh.ne' h2
  exact ⟨hc, by simpa [hc] using hN 0⟩

/-- An isometry that translates one horizontal plane translates all of space; in particular it
preserves orientation. -/
theorem eq_translation_of_plane {f : UpperHalfSpace3 → UpperHalfSpace3} (hf : Isometry f) {w : ℂ}
    {h : ℝ} (hh : 0 < h) (hfw : ∀ z, f ⟨z, h, hh⟩ = ⟨z + w, h, hh⟩) (p : UpperHalfSpace3) :
    f p = translationMatrix w • p := by
  obtain ⟨A, hA | hA⟩ := exists_eq_smul_or_eq_smul_conjugation hf
  · have hz : ∀ z, A • (⟨z, h, hh⟩ : UpperHalfSpace3) = ⟨z + w, h, hh⟩ := fun z =>
      (hA _).symm.trans (hfw z)
    obtain ⟨hc, hd⟩ := upper_of_height_eq hh fun z => congrArg height (hz z)
    have hb : ∀ z, (A 0 0 * z + A 0 1) * conj (A 1 1) = z + w := fun z => by
      rw [← (smul_of_upper hc hd ⟨z, h, hh⟩).2, hz z]
    rw [hA]
    ext1
    · rw [(smul_of_upper hc hd p).2, hb, translationMatrix_smul_base]
    · rw [(smul_of_upper hc hd p).1, translationMatrix_smul_height]
  · have hz : ∀ z, A • (⟨z, h, hh⟩ : UpperHalfSpace3) = ⟨conj z + w, h, hh⟩ := fun z => by
      have := hfw (conj z)
      rw [hA] at this
      simpa [conjugation] using this
    obtain ⟨hc, hd⟩ := upper_of_height_eq hh fun z => congrArg height (hz z)
    have hb : ∀ z, (A 0 0 * z + A 0 1) * conj (A 1 1) = conj z + w := fun z => by
      rw [← (smul_of_upper hc hd ⟨z, h, hh⟩).2, hz z]
    have h0 := hb 0
    have h1 := hb 1
    have hI := hb Complex.I
    simp only [map_zero, map_one, Complex.conj_I] at h0 h1 hI
    refine absurd ?_ Complex.I_ne_zero
    linear_combination (hI - Complex.I * h1 + (Complex.I - 1) * h0) / 2

end UpperHalfSpace3

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M]

/-- The horoball `g i • {height > h i}`. -/
def horoball (g : ι → SL(2, ℂ)) (h : ι → ℝ) (i : ι) : Set UpperHalfSpace3 :=
  (fun p => g i • p) '' {p | h i < p.height}

theorem mem_horoball {g : ι → SL(2, ℂ)} {h : ι → ℝ} {i : ι} {p : UpperHalfSpace3} :
    p ∈ horoball g h i ↔ h i < ((g i)⁻¹ • p).height :=
  ⟨fun ⟨q, hq, e⟩ => by subst e; simpa using hq, fun hp => ⟨_, hp, smul_inv_smul _ _⟩⟩

namespace IsHoroballTruncationBy

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

include H in
/-- Two translates of the horoballs that meet are equal and belong to one cusp. -/
theorem eq_of_mem {i k : ι} {γ δ : Γ} {p : UpperHalfSpace3} (hi : γ • p ∈ horoball g h i)
    (hk : δ • p ∈ horoball g h k) :
    i = k ∧ (fun q => (δ * γ⁻¹) • q) '' horoball g h i = horoball g h k :=
  H.eq_of_inter_nonempty i k (δ * γ⁻¹) ⟨δ • p, ⟨γ • p, hi,
    show (δ * γ⁻¹) • γ • p = δ • p by rw [mul_smul, inv_smul_smul]⟩, hk⟩

/-- The point of the horosphere of the cusp `i` with coordinates `x` in the basis `a i`, `b i`. -/
def spherePoint (i : ι) (x : ℝ × ℝ) : UpperHalfSpace3 :=
  g i • ⟨x.1 * a i + x.2 * b i, h i, H.height_pos i⟩

/-- The horosphere coordinates are continuous. -/
theorem continuous_spherePoint (i : ι) : Continuous (H.spherePoint i) :=
  (continuous_const_smul _).comp (continuous_mk (by fun_prop) continuous_const _)

/-- The torus, read in horosphere coordinates. -/
theorem apply_spherePoint (i : ι) (x : ℝ × ℝ) :
    j (e i (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2))) =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (H.spherePoint i x) :=
  H.apply_torus i x.1 x.2 _ rfl rfl

include H in
/-- The coordinates of a point of a horizontal plane exist and are unique. -/
theorem existsUnique_coordinates (i : ι) (z : ℂ) :
    ∃! x : ℝ × ℝ, z = x.1 * a i + x.2 * b i := by
  have hli := H.linearIndependent i
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Complex.finrank_real_complex])
  have hB : ⇑B = ![a i, b i] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  refine ⟨(B.repr z 0, B.repr z 1), ?_, fun x hx => ?_⟩
  · show z = _
    conv_lhs => rw [← B.sum_repr z]
    simp [Fin.sum_univ_two, hB, Complex.real_smul]
  · have hr : B.repr z = Finsupp.equivFunOnFinite.symm ![x.1, x.2] := by
      apply B.repr.symm.injective
      rw [LinearEquiv.symm_apply_apply, hx, Module.Basis.repr_symm_apply,
        Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp [Fin.sum_univ_two, hB, Complex.real_smul]
    rw [hr]
    simp

/-- Every point of a horosphere has coordinates. -/
theorem exists_eq_spherePoint (i : ι) {p : UpperHalfSpace3} (hp : ((g i)⁻¹ • p).height = h i) :
    ∃ x, p = H.spherePoint i x := by
  obtain ⟨x, hx, -⟩ := H.existsUnique_coordinates i ((g i)⁻¹ • p).base
  refine ⟨x, inv_smul_eq_iff.1 ?_⟩
  ext1
  exacts [hx, hp]

include H in
/-- The translation by `m a i + n b i` at the cusp `i`, as a map of hyperbolic space. -/
theorem exists_translation (i : ι) (m n : ℤ) : ∃ γ : Γ, ∀ p : UpperHalfSpace3,
    γ • p = g i • translationMatrix (m * a i + n * b i) • (g i)⁻¹ • p := by
  have hU := H.isUniformizingGroup
  let v := H.spherePoint i
  let w : ℝ × ℝ → UpperHalfSpace3 := fun x => v (x + ((m : ℝ), (n : ℝ)))
  have hv : Continuous v := H.continuous_spherePoint i
  have hw : Continuous w := hv.comp (continuous_id.add continuous_const)
  have horb : ∀ x, ∃ γ : Γ, γ • v x = w x := fun x => by
    have h1 := H.apply_spherePoint i (x + ((m : ℝ), (n : ℝ)))
    have h2 := H.apply_spherePoint i x
    have he : ∀ (s : ℝ) (k : ℤ),
        Circle.exp (2 * Real.pi * (s + k)) = Circle.exp (2 * Real.pi * s) := fun s k =>
      Circle.exp_eq_exp.2 ⟨k, by ring⟩
    simp only [Prod.fst_add, Prod.snd_add, he] at h1
    exact MulAction.orbitRel_apply.1 (Quotient.exact' (h1.symm.trans h2))
  choose γ hγ using horb
  have hloc : IsLocallyConstant γ := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_
    obtain ⟨V, hVo, hxV, hV⟩ := hU.exists_nhds_disjoint_smul (w x)
    filter_upwards [(hw.tendsto x).eventually (hVo.mem_nhds hxV),
      (((continuous_const_smul (γ x)).comp hv).tendsto x).eventually
        (hVo.mem_nhds (show γ x • v x ∈ V by rw [hγ]; exact hxV))] with y hy hy'
    have := hV (γ y * (γ x)⁻¹) (γ x • v y) hy' (by rw [mul_smul, inv_smul_smul, hγ]; exact hy)
    exact mul_inv_eq_one.1 this
  refine ⟨γ 0, fun p => ?_⟩
  have hiso : Isometry fun q : UpperHalfSpace3 => (g i)⁻¹ • γ 0 • g i • q :=
    ((toIsometryEquiv (g i)⁻¹).isometry.comp (γ 0).1.isometry).comp (toIsometryEquiv (g i)).isometry
  have key := eq_translation_of_plane hiso (w := m * a i + n * b i) (H.height_pos i) (fun z => by
    obtain ⟨x, hx, -⟩ := H.existsUnique_coordinates i z
    rw [hx, show g i • (⟨_, h i, _⟩ : UpperHalfSpace3) = v x from rfl,
      hloc.apply_eq_of_preconnectedSpace 0 x, hγ, inv_smul_eq_iff]
    refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ rfl)
    push_cast [Prod.fst_add, Prod.snd_add]
    ring) ((g i)⁻¹ • p)
  rw [smul_inv_smul, inv_smul_eq_iff] at key
  exact key

/-- The element of `Γ` translating by `m a i + n b i` at the cusp `i`. -/
def translation (i : ι) (m n : ℤ) : Γ := (H.exists_translation i m n).choose

theorem translation_smul (i : ι) (m n : ℤ) (p : UpperHalfSpace3) :
    H.translation i m n • p = g i • translationMatrix (m * a i + n * b i) • (g i)⁻¹ • p :=
  (H.exists_translation i m n).choose_spec p

/-- A translation at a cusp keeps the height in that cusp. -/
theorem height_translation_smul (i : ι) (m n : ℤ) (p : UpperHalfSpace3) :
    ((g i)⁻¹ • H.translation i m n • p).height = ((g i)⁻¹ • p).height := by
  rw [H.translation_smul, inv_smul_smul, translationMatrix_smul_height]

/-- A translation at a cusp shifts the horosphere coordinates. -/
theorem translation_spherePoint (i : ι) (m n : ℤ) (x : ℝ × ℝ) :
    H.translation i m n • H.spherePoint i x = H.spherePoint i (x + ((m : ℝ), (n : ℝ))) := by
  rw [H.translation_smul, spherePoint, inv_smul_smul, spherePoint]
  refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ ?_)
  · rw [translationMatrix_smul_base]
    push_cast [Prod.fst_add, Prod.snd_add]
    ring
  · rw [translationMatrix_smul_height]

include H in
/-- An element carrying one horosphere point to another lies in the lattice of one cusp. -/
theorem eq_of_smul_spherePoint {i k : ι} {γ : Γ} {x y : ℝ × ℝ}
    (hxy : γ • H.spherePoint i x = H.spherePoint k y) :
    i = k ∧ ∃ m n : ℤ, γ = H.translation i m n := by
  have h1 : j (e i (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2))) =
      j (e k (Circle.exp (2 * Real.pi * y.1), Circle.exp (2 * Real.pi * y.2))) := by
    rw [H.apply_spherePoint, H.apply_spherePoint, ← hxy]
    exact Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ⁻¹, inv_smul_smul _ _⟩)
  have h2 := H.isEmbedding_torus.injective (a₁ := ⟨i, _⟩) (a₂ := ⟨k, _⟩)
    (H.isEmbedding.injective h1)
  obtain rfl : i = k := congrArg Sigma.fst h2
  refine ⟨rfl, ?_⟩
  have h3 := eq_of_heq (Sigma.mk.inj h2).2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h3).symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h3).symm
  have hy : y = x + ((m : ℝ), (n : ℝ)) := by
    refine Prod.ext ?_ ?_
    · change y.1 = x.1 + m
      nlinarith [Real.pi_pos]
    · change y.2 = x.2 + n
      nlinarith [Real.pi_pos]
  refine ⟨m, n, H.isUniformizingGroup.eq_of_smul_eq (p := H.spherePoint i x) ?_⟩
  rw [hxy, H.translation_spherePoint, hy]

include H in
/-- The stabiliser of a horoball consists of the translations of its lattice. -/
theorem exists_eq_translation {i : ι} {γ : Γ}
    (hγ : (fun p => γ • p) '' horoball g h i = horoball g h i) :
    ∃ m n : ℤ, γ = H.translation i m n := by
  -- an element that keeps the open horoball keeps its horosphere
  set u := (g i)⁻¹ • γ • H.spherePoint i 0 with hu
  have hle : h i ≤ u.height := by
    let φ : ℝ → ℝ := fun t => ((g i)⁻¹ • γ • g i •
      (⟨0, max t (h i), lt_max_of_lt_right (H.height_pos i)⟩ : UpperHalfSpace3)).height
    have hφ : Continuous φ := continuous_height.comp ((continuous_const_smul _).comp
      ((continuous_const_smul γ).comp ((continuous_const_smul _).comp
        (continuous_mk continuous_const (continuous_id.max continuous_const) _))))
    have hu' : u.height = φ (h i) := by simp [u, φ, spherePoint]
    rw [hu']
    refine ge_of_tendsto ((hφ.tendsto (h i)).mono_left (nhdsWithin_le_nhds (s := Ioi (h i))))
      (eventually_nhdsWithin_of_forall fun t (ht : h i < t) => ?_)
    exact (mem_horoball.1 (hγ.subset ⟨_, ⟨_, lt_max_of_lt_left ht, rfl⟩, rfl⟩)).le
  have hge : u.height ≤ h i := not_lt.1 fun hlt => by
    obtain ⟨q, hq, hqe⟩ := hγ.symm.subset (mem_horoball.2 hlt)
    rw [MulAction.injective γ hqe] at hq
    simpa [spherePoint] using mem_horoball.1 hq
  obtain ⟨y, hy⟩ := H.exists_eq_spherePoint i (p := γ • H.spherePoint i 0) (le_antisymm hge hle)
  exact (H.eq_of_smul_spherePoint hy).2

end IsHoroballTruncationBy

end Canon

end
