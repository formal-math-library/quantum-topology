/-
The size of monopoles near a generator off its lines, for a path of data.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathAligned
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathMonopoles

/-!
# Monopoles near a generator off its lines

We look at a path of metrics and exact fields that does not move near the lines of a generator of a
Heegaard diagram. Off these lines the spinors of the monopoles near this generator are large and
nearly parallel to the field, with one bound for the whole path. This is said for data whose frames
are opposite to those of the fields.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsLabelSection.exists_eventually_datum`
-/

open Filter HeegaardFloer Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot (DataPath IsStationary)
open SeibergWitten.LargeField SymmetricProductSpace
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The derivatives of a spinor in opposite frames** have the same length. -/
private theorem norm_spinorDeriv_oppositeField {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : AreOpposite e e' u u' q q') (z : MonopoleFloer.Field Y) (y : Y) (p : ℍ[ℝ]) :
    ‖VortexSurface.spinorDeriv he' u' (fun _ y => imQ ((oppositeField z).1 y))
      (fun _ => (oppositeField z).2) 0 y p‖ =
        ‖VortexSurface.spinorDeriv he u (fun _ y => imQ (z.1 y)) (fun _ => z.2) 0 y p‖ := by
  rw [← norm_neg]
  congr 1
  have h1 : imQ ((oppositeField z).1 y) = -imQ (z.1 y) := map_neg imQCLM (z.1 y)
  simp only [VortexSurface.spinorDeriv, VortexSurface.pathDeriv, h.direction he he', h.frameDeriv,
    h1, inner_neg_left, deriv_const]
  simp only [oppositeField]
  module

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {x : SymmetricProductSpace S g} {k : ℕ}
  {E : ℝ → ExactField o} {l μ ε : ℝ} {n : M → Fin 3 → ℝ} {s₀ : M → ℍ[ℝ]}

/-- **Off the lines of a generator** the spinors of the monopoles near this generator are large and
nearly parallel to the fields, for data whose frames are opposite to those of the fields. -/
theorem PlugField.IsLabelSection.exists_eventually_datum [ConnectedSpace M]
    (hs₀ : F.IsLabelSection (E 0) n x k s₀) (hD : IsPlugDiagram a b c T)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hE : IsMildPath E)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (E s) l μ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hEO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, s₀ y = 0 →
      (∀ k, (E s).frame k y = (E 0).frame k y) ∧ (E s).field y = (E 0).field y) {B : Set M}
    (hB : {y | (E 0).field y = 0 ∨ s₀ y = 0} ⊆ interior B) (hε : F.IsFine ε)
    (hC : ∀ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
      (∀ s, IsVacuumData (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field (W s) (τ s)) →
      ∃ C₀ : ℝ, ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z,
        IsPath (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field 0 r (fun _ => z) → ∀ z',
          MonopoleFloer.IsSmoothField z' → F.HasLabel n ε x k z' →
          (∀ y, ‖z.2 y - z'.2 y‖ ≤ 1 / 16) → F.HasLabel n ε x k z ∧
            VortexLine.energy (E s).isFrame (fun y => (E s).vector (n y) y)
              (fun y k => (E s).form y fun _ => (E s).frame k y) (W s) z ≤ C₀) :
    ∃ c D : ℝ, 0 < c ∧ ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (X : DataPath M V) (p : V), X.direction = n → ∀ s ∈ Icc (0 : ℝ) 1,
      (X.frame p = fun k y => -(E s).frame k y) → X.form p = r • (E s).field →
      ∀ z ∈ F.labelSet n ε r x k, IsStationary (X.isLocalFrameOn p) (X.datum p).field
        (X.datum p).perturbation z → ∀ y ∉ interior B, ‖z.2 y‖ ≤ D * √r ∧
          c * √r ^ 2 + ∑ k, ‖VortexSurface.spinorDeriv (X.isLocalFrameOn p) (X.datum p).field
            (fun _ y => imQ (z.1 y)) (fun _ => z.2) 0 y (VortexSurface.unit k)‖ ≤ ‖z.2 y‖ ^ 2 ∧
          ‖betaPart ((√((E s).field y ⬝ᵥ (E s).field y))⁻¹ • (E s).field y) (n y) (z.2 y)‖ ≤ D := by
  borelize M
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨W, τ, hW, -⟩ := exists_isVacuumData (he := fun s => (E s).isFrame)
    (u := fun s z => (E s).vector (n z) z) hE.isFrameFamily
    (by simpa only [ExactField.direction_eq hn1] using isSmoothFunctionFamily_const hn)
    (fun s z => by rw [ExactField.direction_eq hn1, hn1]) hE.isSmoothFunctionFamily_field
    fun s => (E s).codifferential_eq_zero
  obtain ⟨C₀, hC₀⟩ := hC W τ hW
  obtain ⟨c, D, R, hc, H⟩ := hs₀.exists_forall_isMonopole hD hx hE hv hn hn1 hEO hB hε hW C₀
  obtain ⟨D', R', H'⟩ := hE.exists_norm_betaPart_le hn hn1 (K := (interior B)ᶜ)
    isOpen_interior.isClosed_compl.isCompact fun y hy s hs h => hy (hB (.inl (by
      obtain ⟨i, rfl | rfl⟩ := (hv s hs).eq_of_field_eq_zero y h
      exacts [((hv 0 h0).isSimpleZero_lower i).1, ((hv 0 h0).isSimpleZero_upper i).1])))
  refine ⟨c, max D D', hc, ?_⟩
  filter_upwards [hC₀, eventually_gt_atTop 0, eventually_ge_atTop R, eventually_ge_atTop R'] with r
    h1 hr hR hR' V _ _ X p hXn s hs hXe hXf z ⟨z', hz', hl, hzz'⟩ hz y hy
  have h3 : AreOpposite (X.frame p) (E s).frame (X.datum p).field (fun y => (E s).vector (n y) y)
      (X.datum p).perturbation fun _ => (r • (E s).field, 0) := by
    change AreOpposite _ _ _ _ (fun _ => (X.form p, 0)) _
    rw [hXf, ← hXn]
    exact ExactField.areOpposite_smul hXe X.direction r
  have h4 : IsStationary (E s).isFrame (fun y => (E s).vector (n y) y)
      (fun _ => (r • (E s).field, 0)) (oppositeField z) := by
    refine ⟨⟨hz.smooth.1.neg, hz.smooth.2⟩, ?_⟩
    rw [h3.gradient (X.isLocalFrameOn p) (E s).isFrame, hz.gradient_eq_zero]
    exact Prod.ext (neg_neg _) neg_zero
  have h5 := (E s).isPath_const_of_isStationary hr h4
  obtain ⟨h6, h7⟩ := h1 s hs _ h5 z' hz' hl fun y => (hzz' y).le.trans (by norm_num)
  obtain ⟨h8, h9⟩ := (H r hR s hs _ h4 h6 h7).2 y hy
  have h10 := H' s hs r hR' _ h5 y hy
  have h11 (i : Fin 4) := norm_spinorDeriv_oppositeField (he := X.isLocalFrameOn p)
    (he' := (E s).isFrame) h3 z y (VortexSurface.unit i)
  rw [Finset.sum_congr rfl fun i _ => h11 i] at h9
  refine ⟨h8.trans (by gcongr; exact le_max_left _ _), h9, ?_⟩
  have h12 : betaPart ((√((E s).field y ⬝ᵥ (E s).field y))⁻¹ • (E s).field y) (n y)
      (((√r)⁻¹ • z.2) y) = (√r)⁻¹ • betaPart ((√((E s).field y ⬝ᵥ (E s).field y))⁻¹ •
        (E s).field y) (n y) (z.2 y) := by
    simp only [betaPart, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm (√r)⁻¹]
  have h13 := Real.sqrt_pos.2 hr
  rw [show ((oppositeField z).1, (√r)⁻¹ • (oppositeField z).2).2 = (√r)⁻¹ • z.2 from rfl, h12,
    norm_smul, norm_inv, Real.norm_of_nonneg h13.le, inv_mul_eq_div,
    div_le_div_iff_of_pos_right h13] at h10
  exact h10.trans (le_max_right _ _)

end SeibergWitten.HeegaardPlug
