/-
The monopoles up to conjugation in the proofs and the official Seiberg-Witten moduli spaces.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ConjugationTransport
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndOperatorData
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.SpinorBound
import Canon.Published3.SeibergWitten.ModuliSpace

/-!
# The moduli spaces of monopoles of all structures

On a manifold with torus ends the proofs take the monopoles of all spin-c structures together, up to
conjugation.  The official moduli space is that of one structure, given by a field without zeros, up
to gauge.  The first is the disjoint union of the second over the structures.

## Main definitions and results

* `Published3.Links.Monopole.isAsymptoticMonopole_iff`: the monopoles of one field agree.
* `Published3.Links.Monopole.smoothGaugeEquivalent_iff`: gauge equivalence is conjugation of
  configurations of one field.
* `Published3.Links.Monopole.toZero`: the map from the moduli space of one structure.
* `Published3.Links.Monopole.exists_bijective_toZero`: the disjoint union.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold MeasureTheory Module SeibergWitten SeibergWitten.Cylinder
  SeibergWitten.TorsionSide Published3.Monopole

noncomputable section

namespace Published3.Links.Monopole

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {R c c' : SmoothConfiguration I M}

/-- Official gauge equivalence is conjugation of configurations of one field. -/
theorem smoothGaugeEquivalent_iff
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)) (hu0 : ∀ x, u x ≠ 0) :
    SmoothGaugeEquivalent he u c c' ↔ IsConjugate he (u, c) (u, c') := by
  rw [isConjugate_self_iff (contMDiff_direction he u hu hu0)
    fun x => dotProduct_direction_self he u (hu0 x)]
  refine exists_congr fun γ => and_congr_right fun _ => and_congr_right fun hγ => ?_
  have h (x : M) : (γ x)⁻¹ = starRingEnd ℂ (γ x) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hγ x]
    simp
  simp only [h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The official monopoles with the limits of a reference are those of the proofs. -/
theorem isAsymptoticMonopole_iff :
    IsAsymptoticMonopole he u η R c ↔ IsEndMonopole he u η R c := by
  have hd (i : Fin 3) : frameDeriv e i (fun x => c x - R x) =
      fun x => frameDeriv e i c x - frameDeriv e i R x := funext fun x =>
    congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) => L (e i x))
      ((c.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (R.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hw (i : Fin 3) := isWeakFrameDeriv_frameDeriv he i
    ((c.contMDiff.sub R.contMDiff).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp))
  constructor
  · rintro ⟨h, h1, g, hg⟩
    exact ⟨c.contMDiff, h, h1, fun i => by
      rw [← hd i]
      exact (hg i).2.ae_eq ((hg i).1.ae_eq (hw i))⟩
  · intro h
    exact ⟨h.equation, h.memLp_sub, fun i => frameDeriv e i fun x => c x - R x, fun i =>
      ⟨hw i, (memLp_congr_ae (ae_of_all _ (congrFun (hd i)))).2 (h.memLp_frameDeriv_sub i)⟩⟩

end General

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- The reference configuration of a datum, as a smooth configuration. -/
def reference : SmoothConfiguration (𝓡 3) P.carrier :=
  ⟨d.reference, d.contMDiff_reference⟩

variable {u v : P.Field}

/-- The class of a monopole of one structure among the monopoles of all structures. -/
def toZero (hu : IsEndField d.isFrame d.endField u) :
    ModuliSpace d.isFrame u (d.form u) (reference d) → d.Zero :=
  Quot.map (fun c => ⟨(u, c.1), hu, isAsymptoticMonopole_iff.1 c.2⟩) fun _ _ h =>
    (smoothGaugeEquivalent_iff hu.contMDiff hu.ne_zero).1 h

/-- A monopole of one structure and one of another have the same class exactly when they are
conjugate. -/
theorem toZero_mk_eq_iff (hu : IsEndField d.isFrame d.endField u)
    (hv : IsEndField d.isFrame d.endField v)
    (c : {c // IsAsymptoticMonopole d.isFrame u (d.form u) (reference d) c})
    (c' : {c // IsAsymptoticMonopole d.isFrame v (d.form v) (reference d) c}) :
    toZero d hu (Quot.mk _ c) = toZero d hv (Quot.mk _ c') ↔
      IsConjugate d.isFrame (u, c.1) (v, c'.1) :=
  endZero_mk_eq_iff ⟨(u, c.1), hu, isAsymptoticMonopole_iff.1 c.2⟩
    ⟨(v, c'.1), hv, isAsymptoticMonopole_iff.1 c'.2⟩

/-- Monopoles of one structure are conjugate only if they are gauge equivalent. -/
theorem injective_toZero (hu : IsEndField d.isFrame d.endField u) :
    Function.Injective (toZero d hu) := by
  intro x y h
  obtain ⟨c, rfl⟩ := Quot.exists_rep x
  obtain ⟨c', rfl⟩ := Quot.exists_rep y
  exact Quot.sound ((smoothGaugeEquivalent_iff hu.contMDiff hu.ne_zero).2
    ((toZero_mk_eq_iff d hu hu c c').1 h))

/-- The spinor of a monopole is bounded. -/
theorem exists_norm_spinor_le (hu : IsEndField d.isFrame d.endField u)
    {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f) : ∃ K, ∀ x, ‖(f x).1‖ ≤ K := by
  by_cases hE : P.numEnds = 0
  · have := P.compactSpace_of_numEnds_eq_zero hE
    obtain ⟨K, hK⟩ := (isCompact_range
      (continuous_fst.comp hf.contMDiff.continuous).norm).bddAbove
    exact ⟨K, fun x => hK (mem_range_self x)⟩
  · obtain ⟨_, B, -, hd⟩ := d.exists_isControlled
    refine ⟨1 + (16 * d.strength ^ 2 + (128 * (3 * B + 14 * B ^ 2) ^ 2 + 96 * B ^ 2)),
      fun x => ?_⟩
    nlinarith [hd.norm_pow_four_le hE hu hf x, sq_nonneg (‖(f x).1‖ ^ 2 - 1),
      sq_nonneg (‖(f x).1‖ - 1)]

/-- The direction of a field has bounded derivatives. -/
theorem exists_norm_frameDeriv_direction_le (hu : IsEndField d.isFrame d.endField u) :
    ∃ D, ∀ x i, ‖imQ (frameDeriv d.frame i (direction d.isFrame u) x)‖ ≤ D := by
  obtain ⟨K, hK, h⟩ := hu.exists_compact
  obtain ⟨T, hT⟩ := (hK.image d.contMDiff_exhaustion.continuous).bddAbove
  obtain ⟨D, hD⟩ := d.exists_bound_frameDeriv_direction_of_eq (T := T)
    (fun x hx => h x fun hxK => hx.not_ge (hT (mem_image_of_mem _ hxK))) hu
  exact ⟨‖imQCLM‖ * D, fun x i => (imQCLM.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hD x i) (norm_nonneg _))⟩

/-- If some monopoles of two structures are conjugate, every monopole of the first is conjugate to
one of the second. -/
theorem range_toZero_subset (hu : IsEndField d.isFrame d.endField u)
    (hv : IsEndField d.isFrame d.endField v) {z : d.Zero} (hz : z ∈ range (toZero d hu))
    (hz' : z ∈ range (toZero d hv)) : range (toZero d hu) ⊆ range (toZero d hv) := by
  obtain ⟨x, rfl⟩ := hz
  obtain ⟨y, hxy⟩ := hz'
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  obtain ⟨c, rfl⟩ := Quot.exists_rep w
  have hconj := (toZero_mk_eq_iff d hu hv a b).1 hxy.symm
  have ha := isAsymptoticMonopole_iff.1 a.2
  have hb := isAsymptoticMonopole_iff.1 b.2
  have hc := isAsymptoticMonopole_iff.1 c.2
  obtain ⟨K, hK⟩ := exists_norm_spinor_le d hu ha
  obtain ⟨L, hL⟩ := exists_norm_spinor_le d hu hc
  obtain ⟨D, hD⟩ := exists_norm_frameDeriv_direction_le d hu
  obtain ⟨D', hD'⟩ := exists_norm_frameDeriv_direction_le d hv
  obtain ⟨k, hk, hck, -⟩ := hconj.exists_transport_monopole
    (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero)
    (fun x => dotProduct_direction_self d.isFrame u (hu.ne_zero x)) (D := max D D')
    (fun x i => (hD x i).trans (le_max_left _ _)) (fun x i => (hD' x i).trans (le_max_right _ _))
    ha.contMDiff ha.memLp_sub ha.memLp_frameDeriv_sub hb.contMDiff hb.memLp_sub
    hb.memLp_frameDeriv_sub hc fun x => (norm_sub_le _ _).trans (add_le_add (hL x) (hK x))
  rw [d.form_conjugate _ _ hck] at hk
  exact ⟨Quot.mk _ ⟨⟨k, hk.contMDiff⟩, isAsymptoticMonopole_iff.2 hk⟩,
    ((toZero_mk_eq_iff d hu hv c _).2 hck).symm⟩

/-- **The monopoles of all structures up to conjugation** are the disjoint union of the official
moduli spaces of single structures: for a suitable set of fields the classes of the monopoles of
these fields exhaust them without repetition. -/
theorem exists_bijective_toZero :
    ∃ (S : Set P.Field) (hS : ∀ u ∈ S, IsEndField d.isFrame d.endField u),
      Function.Bijective fun x : Σ u : S, ModuliSpace d.isFrame u (d.form u) (reference d) =>
        toZero d (hS x.1 x.1.2) x.2 := by
  let s := Setoid.ker fun u : {u // IsEndField d.isFrame d.endField u} => range (toZero d u.2)
  refine ⟨range fun q : Quotient s => q.out.1, forall_mem_range.2 fun q => q.out.2, ?_,
    fun z => ?_⟩
  · rintro ⟨⟨_, q, rfl⟩, x⟩ ⟨⟨_, q', rfl⟩, y⟩ h
    have hx : toZero d q.out.2 x = toZero d q'.out.2 y := h
    obtain rfl : q = q' := Quotient.out_equiv_out.1 <| subset_antisymm
      (range_toZero_subset d _ _ ⟨x, rfl⟩ ⟨y, hx.symm⟩)
      (range_toZero_subset d _ _ ⟨y, hx.symm⟩ ⟨x, rfl⟩)
    rw [injective_toZero d _ hx]
  · obtain ⟨⟨⟨u, f⟩, hu, hf⟩, rfl⟩ := Quot.exists_rep z
    let q : Quotient s := Quotient.mk s ⟨u, hu⟩
    have hq : range (toZero d q.out.2) = range (toZero d hu) := Quotient.mk_out (s := s) ⟨u, hu⟩
    obtain ⟨x, hx⟩ := hq.ge ⟨Quot.mk _ ⟨⟨f, hf.contMDiff⟩, isAsymptoticMonopole_iff.2 hf⟩, rfl⟩
    exact ⟨⟨⟨_, q, rfl⟩, x⟩, hx⟩

end Published3.Links.Monopole

end
