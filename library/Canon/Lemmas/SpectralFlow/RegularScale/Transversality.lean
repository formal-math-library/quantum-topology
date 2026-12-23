/-
Regular solutions of semilinear equations on the scale and perturbations which reach every
obstruction.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Semilinear
import Canon.Lemmas.SpectralFlow.RegularScale.Transversality.Basic

/-!
# Transversality for semilinear equations

A smooth solution is regular if its smooth linearised solutions have the dimension of the index;
then the derivative in every order is onto.  Perturbations of the constant term make the family
transverse at a smooth point as soon as no element of the kernel of the symmetrised linearisation
in the image of `Q` is orthogonal to all of them.

## Main definitions and results

* `SpectralFlow.SemilinearEquation.translate`: the equation with a translated constant.
* `SpectralFlow.SemilinearEquation.IsRegularAt`: regularity at a smooth point.
* `SpectralFlow.SemilinearEquation.exists_linearised_eq_add`: the perturbed linearisation is onto.
* `SpectralFlow.SemilinearEquation.exists_linearised_eq_add_of_adjoint`: the same from an adjoint
  of the term of order zero.
* `SpectralFlow.SemilinearEquation.eq_zero_of_forall_apply_eq_zero`: the same on functionals.
* `SpectralFlow.SemilinearEquation.isRegularAt_iff_of_equiv`: symmetries keep regularity.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

namespace SemilinearEquation

variable {hT : SolvableOperator T} (D : SemilinearEquation hT)

/-- The equation with the constant moved by the image of `s`. -/
def translate (s : S) : SemilinearEquation hT :=
  { D with
    src := D.src + D.Q s
    apply_Q_src := by rw [map_add, D.apply_Q_src, D.apply_Q] }

/-- The translation of the constant in order `m`. -/
def translation (m : ℕ) : S →ₗ[ℝ] D.cod m :=
  ((hT.embed m).comp D.Q).codRestrict _ fun s =>
    SolvableOperator.embed_mem_part _ (D.apply_Q s)

/-- The translated equation. -/
theorem eqMap_translate {m : ℕ} (hm : 3 ≤ m) (s : S) (x : D.dom m) :
    (D.translate s).eqMap hm x = D.eqMap hm x + D.translation m s := by
  refine Subtype.ext ?_
  simp only [eqMap, translation, srcPoint, Submodule.coe_add, LinearMap.codRestrict_apply,
    LinearMap.comp_apply]
  change _ + _ + hT.embed m (D.src + D.Q s) = _
  rw [map_add, ← add_assoc]
  rfl

/-- The smooth images in the equations are dense there. -/
theorem denseRange_translation (m : ℕ) : DenseRange (D.translation m) := by
  set R := (SolvableOperator.scaleMap (D.isScaleBounded_Q m)).rangeRestrict
  have hR : Function.Surjective R := LinearMap.surjective_rangeRestrict _
  have h : ⇑(D.translation m) = R ∘ hT.embed m := funext fun s =>
    Subtype.ext (SolvableOperator.scaleMap_embed (D.isScaleBounded_Q m) s).symm
  rw [h]
  exact hR.denseRange.comp (hT.denseRange_embed m) R.continuous

/-- The linearised equation at a smooth point. -/
def linearised (p : S) : S →ₗ[ℝ] S := T + D.B p + D.B.flip p

/-- The value of the linearised equation. -/
theorem linearised_apply (p v : S) : D.linearised p v = T v + D.B p v + D.B v p := rfl

/-- The smooth solution `p` is regular: its linearised solutions have the dimension of the
index. -/
def IsRegularAt (p : S) : Prop :=
  (finrank ℝ (D.linearSolutions p) : ℤ) =
    (finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.P) : ℤ) -
      finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.Q)

/-- Regularity does not see the constant. -/
theorem isRegularAt_translate {p : S} (s : S) :
    (D.translate s).IsRegularAt p ↔ D.IsRegularAt p :=
  Iff.rfl

/-- A regular point is one at which the derivative is onto in a given order. -/
theorem surjective_iff_isRegularAt {m : ℕ} (hm : 3 ≤ m) {p : S} (hp : D.P p = p) {x : D.dom m}
    (hx : hT.embed (m + 1) p = (x : Completion S)) :
    Function.Surjective (D.eqDeriv hm x) ↔ D.IsRegularAt p := by
  obtain rfl : (⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩ : D.dom m) = x :=
    Subtype.ext hx
  exact D.surjective_eqDeriv_iff hm hp

/-- **The perturbed linearisation is onto.**  Let `C` carry the image of `P` to that of `Q` and
`T + C + C'` be symmetric and solvable and exchange `P` and `Q`, for symmetric idempotents, and
agree there with the linearised equation at `p`.  If no solution `w` of it in the image of `Q` but
zero is orthogonal to the perturbations `V`, every section in the image of `Q` is a value of the
linearised equation plus a perturbation. -/
theorem exists_linearised_eq_add {p : S} (T' : End ℝ S) (hT' : SolvableOperator T')
    (hQsymm : ∀ u v, ⟪D.Q u, v⟫ = ⟪u, D.Q v⟫)
    (hP' : ∀ u, T' (D.P u) = D.Q (T' u)) (hQ' : ∀ u, T' (D.Q u) = D.P (T' u))
    (hlin : ∀ v, D.P v = v → T' v = D.linearised p v) (V : Submodule ℝ S)
    (hV : ∀ w, D.Q w = w → T' w = 0 → (∀ s ∈ V, ⟪w, D.Q s⟫ = 0) → w = 0) {z : S}
    (hz : D.Q z = z) : ∃ v s, D.P v = v ∧ s ∈ V ∧ D.linearised p v + D.Q s = z := by
  classical
  have hfin : FiniteDimensional ℝ (LinearMap.ker T') := by
    have h := hT'.toRegularOperator.finiteDimensional_ker_sub 0
    rwa [zero_smul, sub_zero] at h
  set K : Submodule ℝ S := LinearMap.ker T' ⊓ LinearMap.range D.Q
  have : FiniteDimensional ℝ K := Submodule.finiteDimensional_of_le inf_le_left
  -- the pairing of the perturbations with the obstructions is onto
  let φ : V →ₗ[ℝ] K :=
    K.orthogonalProjectionOnto.toLinearMap.comp (D.Q.comp V.subtype)
  have hφ : LinearMap.range φ = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    refine (Submodule.eq_bot_iff _).2 fun w hw => Subtype.ext (hV w ?_ ?_ fun s hs => ?_)
    · obtain ⟨u, hu⟩ := w.2.2
      rw [← hu, D.apply_Q]
    · exact w.2.1
    · have h := (Submodule.mem_orthogonal' _ _).1 hw (φ ⟨s, hs⟩) ⟨_, rfl⟩
      simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe] at h
      rwa [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at h
  obtain ⟨⟨s, hs⟩, hsz⟩ : K.orthogonalProjectionOnto z ∈ LinearMap.range φ := hφ ▸ trivial
  set f := z - D.Q s with hf
  have hQf : D.Q f = f := by rw [hf, map_sub, hz, D.apply_Q]
  have horth : ∀ w ∈ K, ⟪f, w⟫ = 0 := fun w hw => by
    have h0 : K.orthogonalProjectionOnto f = 0 := by
      rw [hf, map_sub, sub_eq_zero]
      exact hsz.symm
    rw [real_inner_comm, ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨w, hw⟩ f, h0,
      inner_zero_right]
  obtain ⟨u, hu, -⟩ := hT'.exists_apply_sub_eq 0 (f := f) fun k hk => by
    rw [zero_smul] at hk
    rw [← hQf, hQsymm]
    exact horth _ ⟨LinearMap.mem_ker.2 (by rw [hQ', hk, map_zero]), k, rfl⟩
  rw [zero_smul, sub_zero] at hu
  refine ⟨D.P u, s, D.apply_P u, hs, ?_⟩
  rw [← hlin _ (D.apply_P u), hP', hu, hQf, hf, sub_add_cancel]

/-- The term of order zero of the linearisation at `p`, on the unknowns. -/
def zeroOrderAt (p : S) : S →ₗ[ℝ] S := (D.B p + D.B.flip p).comp D.P

/-- The value of the term of order zero. -/
theorem zeroOrderAt_apply (p u : S) : D.zeroOrderAt p u = D.B p (D.P u) + D.B (D.P u) p := rfl

/-- **The perturbed linearisation is onto**, from an adjoint `C'` of the term `C` of order zero
such that `T + C + C'` is solvable: it suffices that an element `w` of the image of `Q` killed by
that operator, orthogonal to all linearised values and to the perturbations, is zero. -/
theorem exists_linearised_eq_add_of_adjoint {p : S} (hPsymm : ∀ u v, ⟪D.P u, v⟫ = ⟪u, D.P v⟫)
    (hQsymm : ∀ u v, ⟪D.Q u, v⟫ = ⟪u, D.Q v⟫) (hQP : ∀ u, D.Q (D.P u) = 0) (C' : End ℝ S)
    (hadj : ∀ u v, ⟪D.zeroOrderAt p u, v⟫ = ⟪u, C' v⟫)
    (hT' : SolvableOperator (T + (D.zeroOrderAt p + C'))) (V : Submodule ℝ S)
    (hV : ∀ w, D.Q w = w → (T + (D.zeroOrderAt p + C')) w = 0 →
      (∀ v, D.P v = v → ⟪w, D.linearised p v⟫ = 0) → (∀ s ∈ V, ⟪w, D.Q s⟫ = 0) → w = 0) {z : S}
    (hz : D.Q z = z) : ∃ v s, D.P v = v ∧ s ∈ V ∧ D.linearised p v + D.Q s = z := by
  set C := D.zeroOrderAt p with hC
  have hPQ : ∀ u, D.P (D.Q u) = 0 := fun u =>
    ext_inner_right ℝ fun v => by rw [hPsymm, hQsymm, hQP, inner_zero_right, inner_zero_left]
  have hCP : ∀ u, C (D.P u) = C u := fun u => by
    rw [hC, zeroOrderAt_apply, zeroOrderAt_apply, D.apply_P]
  have hQC : ∀ u, D.Q (C u) = C u := fun u => by
    rw [hC, zeroOrderAt_apply, map_add, D.apply_Q_B, D.apply_Q_B]
  have hPC : ∀ u, D.P (C u) = 0 := fun u => by rw [← hQC, hPQ]
  have hCQ : ∀ u, C (D.Q u) = 0 := fun u => by rw [← hCP, hPQ, map_zero]
  -- the same for the adjoint, with the idempotents exchanged
  have hPC' : ∀ u, D.P (C' u) = C' u := fun u =>
    ext_inner_left ℝ fun v => by rw [← hPsymm, ← hadj, hCP, hadj]
  have hC'P : ∀ u, C' (D.P u) = 0 := fun u =>
    ext_inner_left ℝ fun v => by rw [← hadj, ← hPsymm, hPC, inner_zero_left, inner_zero_right]
  have hC'Q : ∀ u, C' (D.Q u) = C' u := fun u =>
    ext_inner_left ℝ fun v => by rw [← hadj, ← hQsymm, hQC, hadj]
  have hQC' : ∀ u, D.Q (C' u) = 0 := fun u => by rw [← hPC', hQP]
  have hlin : ∀ v, D.P v = v → (T + (C + C')) v = D.linearised p v := fun v hv => by
    rw [linearised_apply, LinearMap.add_apply, LinearMap.add_apply, ← hv, hC'P, hv, add_zero,
      hC, zeroOrderAt_apply, hv, add_assoc]
  refine D.exists_linearised_eq_add (T + (C + C')) hT' hQsymm (fun u => ?_) (fun u => ?_) hlin V
    (fun w hw hw' => hV w hw hw' fun v hv => ?_) hz
  · simp only [LinearMap.add_apply, map_add, D.apply_T_P, hCP, hC'P, hQC, hQC']
  · simp only [LinearMap.add_apply, map_add, D.apply_T_Q, hCQ, hC'Q, hPC, hPC']
  · rw [← hlin v hv, ← hT'.isSymmetric, hw', inner_zero_left]

/-- In an order, a functional which kills the range of the derivative at a smooth point and all
perturbations is zero if the perturbed linearisation is onto among smooth sections. -/
theorem eq_zero_of_forall_apply_eq_zero {m : ℕ} (hm : 3 ≤ m) {p : S} (hp : D.P p = p)
    {x : D.dom m} (hx : hT.embed (m + 1) p = (x : Completion S)) (V : Submodule ℝ S)
    (honto : ∀ z, D.Q z = z → ∃ v s, D.P v = v ∧ s ∈ V ∧ D.linearised p v + D.Q s = z)
    {f : StrongDual ℝ (D.cod m)} (hf : ∀ v, f (D.eqDeriv hm x v) = 0)
    (hfV : ∀ s ∈ V, f (D.translation m s) = 0) : f = 0 := by
  obtain rfl : (⟨hT.embed (m + 1) p, SolvableOperator.embed_mem_part _ hp⟩ : D.dom m) = x :=
    Subtype.ext hx
  refine ContinuousLinearMap.coeFn_injective
    ((D.denseRange_translation m).equalizer f.continuous continuous_zero (funext fun z => ?_))
  obtain ⟨v, s, hv, hs, hvs⟩ := honto (D.Q z) (D.apply_Q z)
  have h : D.translation m z = D.eqDeriv hm ⟨hT.embed (m + 1) p,
      SolvableOperator.embed_mem_part _ hp⟩
        ⟨hT.embed (m + 1) v, SolvableOperator.embed_mem_part _ hv⟩ + D.translation m s := by
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, D.coe_eqDeriv_embed hm hp hv, translation,
      LinearMap.codRestrict_apply, LinearMap.comp_apply, ← hvs, map_add, linearised_apply]
  simp [h, hf, hfV s hs]

/-- **Symmetries keep regularity**: if linear bijections `L` of the unknowns and `L'` intertwine
the linearised equations at `p` and at `p'`, the two points are regular together. -/
theorem isRegularAt_iff_of_equiv {p p' : S} (L : S ≃ₗ[ℝ] S) (L' : S →ₗ[ℝ] S)
    (hL' : Function.Injective L') (hP : ∀ v, L (D.P v) = D.P (L v))
    (h : ∀ v, D.P v = v → D.linearised p' (L v) = L' (D.linearised p v)) :
    D.IsRegularAt p' ↔ D.IsRegularAt p := by
  suffices hmap : (D.linearSolutions p).map L.toLinearMap = D.linearSolutions p' by
    rw [IsRegularAt, IsRegularAt, ← hmap, LinearEquiv.finrank_map_eq]
  ext w
  constructor
  · rintro ⟨v, ⟨⟨u, rfl⟩, hv⟩, rfl⟩
    refine ⟨⟨L u, (hP u).symm⟩, ?_⟩
    show D.linearised p' (L (D.P u)) = 0
    rw [h _ (D.apply_P u), show D.linearised p (D.P u) = 0 from hv, map_zero]
  · rintro ⟨⟨u, rfl⟩, hw⟩
    have hu : L.symm (D.P u) = D.P (L.symm u) :=
      L.injective (by rw [L.apply_symm_apply, hP, L.apply_symm_apply])
    refine ⟨D.P (L.symm u), ⟨⟨_, rfl⟩, hL' ?_⟩, by rw [← hu]; exact L.apply_symm_apply _⟩
    show L' (D.linearised p (D.P (L.symm u))) = L' 0
    rw [map_zero, ← h _ (D.apply_P _), ← hu, L.apply_symm_apply]
    exact hw

end SemilinearEquation

end SpectralFlow
