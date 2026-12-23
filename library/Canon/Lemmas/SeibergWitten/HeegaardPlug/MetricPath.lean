/-
Paths of metrics for one exact one-form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReframedField

/-!
# Paths of metrics

We change the frame of an exact field, but not its one-form, and nothing near its zeros. The lines
stay the same. So all fields of the path are variants of the field of a plug if one of them is.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.HasMildZeros.exists_isGrowing_of_matrix`: the path.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.of_isGrowing`: variants in different frames.
-/

open Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The one-form in different frames** that do not change near the zeros. -/
theorem isGrowing_of_form_eq {G : ℝ → ExactField o} (h : (G 0).HasMildZeros) (hs : ∀ i j,
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M =>
        frameMatrix (G 0).isFrame (G p.1).frame p.2 i j) (hG : ∀ s, (G s).form = (G 0).form)
    (hz : ∀ x, (G 0).field x = 0 → ∀ᶠ y in 𝓝 x, ∀ s k, (G s).frame k y = (G 0).frame k y) :
    IsGrowing G 0 where
  contMDiff_frame := hs
  contMDiff_form i := by
    simp only [hG]
    exact (contMDiff_pi_space.1 (G 0).contMDiff_form i).comp contMDiff_snd
  hasMildZeros := h
  eventually_eq x hx := ⟨fun _ => 1, (hz x hx).mono fun y hy s => ⟨by rw [hG], fun i => by
    rw [hy, one_smul]⟩⟩
  density_pos s x hx := by
    obtain ⟨c, hc, h1⟩ := ExactField.exists_vector_eq_smul_vector (F := G 0) (N := G s) (x := x)
      (by rw [hG])
    rw [ExactField.density, hG, h1]
    exact (form_smul (E := EuclideanSpace ℝ (Fin 3)) ((G 0).form x) c _).symm ▸
      mul_pos hc (h.density_pos x hx)
  continuous_rate := continuous_const
  deriv_mem_Icc s x := by simp [hG]

/-- **A path of metrics for one one-form.** The frames are those of `e`, multiplied by the matrices
`P`. Nothing changes near the zeros. -/
theorem ExactField.HasMildZeros.exists_isGrowing_of_matrix {F : ExactField o} (hF : F.HasMildZeros)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    {P : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ}
    (hP : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => P p i j) (hP0 : ∀ p, 0 < (P p).det)
    (hPF : ∀ k x, F.frame k x = ∑ i, P (0, x) k i • e i x)
    (hz : ∀ x, F.field x = 0 → ∀ᶠ y in 𝓝 x, ∀ s, P (s, y) = P (0, y)) :
    ∃ G : ℝ → ExactField o, G 0 = F ∧ IsGrowing G 0 ∧
      ∀ s, (G s).form = F.form ∧ ∀ k x, (G s).frame k x = ∑ i, P (s, x) k i • e i x := by
  choose G hG hGF using fun s : ℝ => exists_exactField (he.sum_smul (R := fun x => P (s, x))
    (fun i j => (hP i j).comp (contMDiff_const.prodMk contMDiff_id)) fun x => hP0 (s, x))
    F.isSmoothForm
  have hG' (s k x) : (G s).frame k x = ∑ i, P (s, x) k i • e i x := by rw [hG]
  obtain rfl : G 0 = F :=
    eq_of_form_eq ((hG 0).trans (funext₂ fun k x => (hPF k x).symm)) (hGF 0)
  refine ⟨G, rfl, isGrowing_of_form_eq hF (fun i j => ?_) hGF fun x hx => (hz x hx).mono
    fun y hy s k => by rw [hG', hG', hy], fun s => ⟨hGF s, hG' s⟩⟩
  have h1 (p : ℝ × M) : frameMatrix (G 0).isFrame (G p.1).frame p.2 =
      P p * frameMatrix (G 0).isFrame e p.2 :=
    frameMatrix_eq_of_forall_eq_sum_smul _ fun i => by
      simp only [hG' p.1, Matrix.mul_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [← Finset.smul_sum, sum_frameMatrix_smul]
  simp only [h1, Matrix.mul_apply]
  exact contMDiff_finsetSum fun k _ => (hP i k).mul
    ((contMDiff_frameMatrix (G 0).isFrame he.isFrame k j).comp contMDiff_snd)

/-- Simple zeros depend on the one-form and on the frame near the zero only. -/
theorem ExactField.IsSimpleZero.congr {G G' : ExactField o} {s : SignType} {z : M}
    (h : G.IsSimpleZero s z) (hG : G'.form = G.form)
    (hz : ∀ᶠ x in 𝓝 z, ∀ k, G'.frame k x = G.frame k x) : G'.IsSimpleZero s z := by
  have h0 {x : M} (hx : ∀ k, G'.frame k x = G.frame k x) : G'.field x = G.field x :=
    funext fun k => by rw [G'.field_apply, G.field_apply, hG, hx, hx]
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 hz
  obtain ⟨h1, h2, f, ρ, hf, hf0, rfl, hρ, hi, h3⟩ := h
  have hV : IsOpen (f.source ∩ f ⁻¹' U) := f.isOpen_inter_preimage hUo
  refine ⟨(h0 (hU _ hzU)).trans h1, h2.trans_eq (map_congr (hz.mono fun x hx => (h0 hx).symm)),
    f.restrOpen _ hV, ρ, hf.restrOpen hV, ⟨hf0, hf0, hzU⟩, rfl, hρ, ?_, fun p hp => ?_⟩
  · have h4 {x : M} (hx : x ∈ (f.restrOpen _ hV).target) : x ∈ f.target ∧ x ∈ U :=
      ⟨hx.1, f.right_inv hx.1 ▸ hx.2.2⟩
    intro x hx y hy hxy
    rw [h0 (hU x (h4 hx).2), h0 (hU y (h4 hy).2)] at hxy
    exact hi (h4 hx).1 (h4 hy).1 hxy
  · have h4 : f p ∈ U := hp.2.2
    have h5 (i : Fin 3) : frameDeriv G'.frame i G'.field (f p) =
        frameDeriv G.frame i G.field (f p) := by
      rw [frameDeriv_eq_of_eventuallyEq (eventually_of_mem (hUo.mem_nhds h4) fun x hx =>
        h0 (hU x hx)), frameDeriv, frameDeriv, hU _ h4]
    refine ⟨(h3 p hp.1).1.trans_eq (congrArg (fun A => _ * (Matrix.of A).det) (funext h5)).symm,
      fun v => ((h3 p hp.1).2 v).trans ?_⟩
    exact Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (hU _ h4 k).symm

/-- **Variants in different frames**: if the one-form stays the same, and the frames do not change
near the zeros and off the handles, then all fields of a path are variants. -/
theorem PlugField.IsVariant.of_isGrowing [CompactSpace M] {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {G : ℝ → ExactField o} {m : ℝ → ℝ}
    (h : F.IsVariant A (G 0) E μ) (hG : IsGrowing G m) (hGf : ∀ s, (G s).form = (G 0).form)
    (hA : ∀ s, ∀ x ∉ A, ∀ k, (G s).frame k x = (G 0).frame k x)
    (hz : ∀ x, (G 0).field x = 0 → ∀ᶠ y in 𝓝 x, ∀ s k, (G s).frame k y = (G 0).frame k y) (s : ℝ) :
    F.IsVariant A (G s) E μ := by
  have hz' {z : M} (h : (G 0).field z = 0) : ∀ᶠ x in 𝓝 z, ∀ k, (G s).frame k x = (G 0).frame k x :=
    (hz z h).mono fun x hx => hx s
  exact h.of_form_eq h.isClosed h.handles_subset h.disjoint
    (fun x hx k => (hA s x hx k).trans (h.frame_eq x hx k)) h.form_eq (hGf s)
    (hG.hasMildZeros_apply s)
    (fun i => (h.isSimpleZero_lower i).congr (hGf s) (hz' (h.isSimpleZero_lower i).1))
    fun i => (h.isSimpleZero_upper i).congr (hGf s) (hz' (h.isSimpleZero_upper i).1)

end SeibergWitten.HeegaardPlug
