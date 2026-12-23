/-
The direction in which a closed transversal crosses the leaves of a co-oriented foliation.
-/
import Canon.Topology.Pseudogroup.Taut
import Canon.Lemmas.Topology.Pseudogroup.Transversal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The direction of a transversal of a co-oriented foliation

* `Topology.Pseudogroup.CrossesUpward S γ`: in the charts of the family `S` the transverse
  coordinate increases along the curve `γ`.
* `Topology.Pseudogroup.IsClosedTransversal.crossesUpward_or`: in charts whose transitions keep
  the transverse direction, a closed transversal crosses upwards everywhere or, run backwards,
  crosses upwards everywhere.
* `Topology.Pseudogroup.IsC1ClosedTransversal.comp_neg`: a `C¹` closed transversal run backwards
  is one.
-/

namespace Topology.Pseudogroup

open Set Filter
open scoped _root_.Manifold _root_.Topology ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- Along the curve `γ` the transverse coordinate is, near each parameter, strictly increasing in
every chart of the family `S`. -/
def CrossesUpward
    (S : Set (OpenPartialHomeomorph M
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))))
    (γ : ℝ → M) : Prop :=
  ∀ t, ∀ φ ∈ S, γ t ∈ φ.source → ∃ δ > 0,
    StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))

variable {F : CodimensionFoliation n 1 M}
  {S : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)))}

/-- Where two charts keep the transverse direction, a curve that rises in the one rises in the
other, and a curve that falls in the one falls in the other. -/
theorem exists_monotone_transition
    {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))}
    (hP : PreservesTransverseDirection φ ψ) {γ : ℝ → M} (hγ : Continuous γ) {t : ℝ}
    (hφ : γ t ∈ φ.source) (hψ : γ t ∈ ψ.source) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    (StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ₀) (t + δ₀)) → ∃ δ > 0,
        StrictMonoOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ))) ∧
      (StrictAntiOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ₀) (t + δ₀)) → ∃ δ > 0,
        StrictAntiOn (fun s => (ψ (γ s)).2 0) (Ioo (t - δ) (t + δ))) := by
  obtain ⟨U, hU, hlt⟩ := hP (φ (γ t))
    ⟨φ.map_source hφ, show φ.symm (φ (γ t)) ∈ ψ.source by rw [φ.left_inv hφ]; exact hψ⟩
  have hev : ∀ᶠ s in 𝓝 t, φ (γ s) ∈ U ∧ γ s ∈ φ.source :=
    (((φ.continuousAt hφ).comp hγ.continuousAt).eventually hU).and
      (hγ.continuousAt.eventually (φ.open_source.mem_nhds hφ))
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.eventually_nhds_iff.1 hev
  have hI : ∀ s ∈ Ioo (t - min δ₀ δ₁) (t + min δ₀ δ₁),
      s ∈ Ioo (t - δ₀) (t + δ₀) ∧ φ (γ s) ∈ U ∧ γ s ∈ φ.source := fun s hs => by
    refine ⟨⟨?_, ?_⟩, hb ?_⟩
    · linarith [hs.1, min_le_left δ₀ δ₁]
    · linarith [hs.2, min_le_left δ₀ δ₁]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_right δ₀ δ₁]
  have key : ∀ a ∈ Ioo (t - min δ₀ δ₁) (t + min δ₀ δ₁), ∀ b ∈ Ioo (t - min δ₀ δ₁) (t + min δ₀ δ₁),
      (φ (γ a)).2 0 < (φ (γ b)).2 0 → (ψ (γ a)).2 0 < (ψ (γ b)).2 0 := fun a ha b hb h => by
    have := hlt _ (hI a ha).2.1 _ (hI b hb).2.1 h
    rwa [OpenPartialHomeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
      φ.left_inv (hI a ha).2.2, φ.left_inv (hI b hb).2.2] at this
  exact ⟨fun hm => ⟨_, lt_min hδ₀ hδ₁, fun a ha b hb hab =>
      key a ha b hb (hm (hI a ha).1 (hI b hb).1 hab)⟩,
    fun hm => ⟨_, lt_min hδ₀ hδ₁, fun a ha b hb hab =>
      key b hb a ha (hm (hI a ha).1 (hI b hb).1 hab)⟩⟩

/-- In charts that cover the space and keep the transverse direction, a closed transversal crosses
upwards everywhere or crosses upwards everywhere when it is run backwards. -/
theorem IsClosedTransversal.crossesUpward_or (hS : S ⊆ F.charts)
    (hcover : ∀ x, ∃ φ ∈ S, x ∈ φ.source)
    (hP : ∀ φ ∈ S, ∀ ψ ∈ S, PreservesTransverseDirection φ ψ) {γ : ℝ → M}
    (hγ : IsClosedTransversal F γ) :
    CrossesUpward S γ ∨ CrossesUpward S fun t => γ (-t) := by
  set Up : Set ℝ := {t | ∀ φ ∈ S, γ t ∈ φ.source → ∃ δ > 0,
    StrictMonoOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))} with hUp
  set Down : Set ℝ := {t | ∀ φ ∈ S, γ t ∈ φ.source → ∃ δ > 0,
    StrictAntiOn (fun s => (φ (γ s)).2 0) (Ioo (t - δ) (t + δ))} with hDown
  have hcases : ∀ t, t ∈ Up ∨ t ∈ Down := fun t => by
    obtain ⟨φ, hφ, ht⟩ := hcover (γ t)
    obtain ⟨δ, hδ, hm | hm⟩ := hγ.2.2 t φ (hS hφ) ht
    · exact Or.inl fun ψ hψ hψt =>
        (exists_monotone_transition (hP φ hφ ψ hψ) hγ.1 ht hψt hδ).1 hm
    · exact Or.inr fun ψ hψ hψt =>
        (exists_monotone_transition (hP φ hφ ψ hψ) hγ.1 ht hψt hδ).2 hm
  have hdisj : ∀ t ∈ Up, t ∉ Down := fun t hu hd => by
    obtain ⟨φ, hφ, ht⟩ := hcover (γ t)
    obtain ⟨a, ha, hma⟩ := hu φ hφ ht
    obtain ⟨b, hb, hmb⟩ := hd φ hφ ht
    have h0 : 0 < min a b := lt_min ha hb
    have m1 := min_le_left a b
    have m2 := min_le_right a b
    exact lt_asymm
      (hma (show t ∈ Ioo (t - a) (t + a) by constructor <;> linarith)
        (show t + min a b / 2 ∈ Ioo (t - a) (t + a) by constructor <;> linarith) (by linarith))
      (hmb (show t ∈ Ioo (t - b) (t + b) by constructor <;> linarith)
        (show t + min a b / 2 ∈ Ioo (t - b) (t + b) by constructor <;> linarith) (by linarith))
  have near : ∀ (φ : OpenPartialHomeomorph M
      (EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1))) (t δ : ℝ), 0 < δ → γ t ∈ φ.source →
      ∀ᶠ s in 𝓝 t, γ s ∈ φ.source ∧ ∃ e > 0, Ioo (s - e) (s + e) ⊆ Ioo (t - δ) (t + δ) := by
    intro φ t δ hδ ht
    refine (hγ.1.continuousAt.eventually (φ.open_source.mem_nhds ht)).and ?_
    filter_upwards [Ioo_mem_nhds (show t - δ / 2 < t by linarith)
      (show t < t + δ / 2 by linarith)] with s hs
    exact ⟨δ / 2, by linarith, Ioo_subset_Ioo (by linarith [hs.1]) (by linarith [hs.2])⟩
  have hUpOpen : IsOpen Up := isOpen_iff_eventually.2 fun t ht => by
    obtain ⟨φ, hφ, hts⟩ := hcover (γ t)
    obtain ⟨δ, hδ, hm⟩ := ht φ hφ hts
    filter_upwards [near φ t δ hδ hts] with s ⟨hs, e, he, hsub⟩
    exact fun ψ hψ hψs =>
      (exists_monotone_transition (hP φ hφ ψ hψ) hγ.1 hs hψs he).1 (hm.mono hsub)
  have hDownOpen : IsOpen Down := isOpen_iff_eventually.2 fun t ht => by
    obtain ⟨φ, hφ, hts⟩ := hcover (γ t)
    obtain ⟨δ, hδ, hm⟩ := ht φ hφ hts
    filter_upwards [near φ t δ hδ hts] with s ⟨hs, e, he, hsub⟩
    exact fun ψ hψ hψs =>
      (exists_monotone_transition (hP φ hφ ψ hψ) hγ.1 hs hψs he).2 (hm.mono hsub)
  have hcompl : Upᶜ = Down := by
    ext t
    exact ⟨fun h => (hcases t).resolve_left h, fun h h' => hdisj t h' h⟩
  rcases (isClopen_iff.1 (⟨isOpen_compl_iff.1 (hcompl ▸ hDownOpen), hUpOpen⟩ : IsClopen Up))
    with h | h
  · refine Or.inr fun t φ hφ ht => ?_
    have hd : -t ∈ Down := (hcases (-t)).resolve_left fun h' => by rw [h] at h'; exact h'
    obtain ⟨δ, hδ, hm⟩ := hd φ hφ ht
    exact ⟨δ, hδ, fun a ha b hb hab => hm (show -b ∈ Ioo (-t - δ) (-t + δ) by
      constructor <;> linarith [hb.1, hb.2]) (show -a ∈ Ioo (-t - δ) (-t + δ) by
      constructor <;> linarith [ha.1, ha.2]) (by linarith)⟩
  · refine Or.inl fun t => ?_
    have ht : t ∈ Up := by rw [h]; exact mem_univ t
    exact ht

section Differentiable

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} [ChartedSpace H M] [IsManifold I 1 M]

/-- A `C¹` closed transversal run backwards is a `C¹` closed transversal. -/
theorem IsC1ClosedTransversal.comp_neg {γ : ℝ → M} (hγ : IsC1ClosedTransversal I F γ) :
    IsC1ClosedTransversal I F fun t => γ (-t) := by
  refine ⟨hγ.1, hγ.2.1.comp contDiff_neg.contMDiff, fun t => ?_, fun t φ hφ hL ht => ?_⟩
  · show γ (-(t + 1)) = γ (-t)
    rw [show -(t + 1) = -t - 1 by ring]
    exact hγ.2.2.1.sub_eq _
  rintro ⟨v, hv⟩
  refine hγ.2.2.2 (-t) φ hφ hL ht ⟨-v, ?_⟩
  have hneg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t :=
    differentiableAt_id.neg.mdifferentiableAt
  have h1 := mfderiv_comp_apply t (hγ.2.1.mdifferentiableAt one_ne_zero) hneg (1 : ℝ)
  have h2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) t (1 : ℝ) : ℝ) = -(1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (F := ℝ) (f := fun s : ℝ => -s) (x := t)).trans
      (deriv_neg'' t)
  set L : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] V :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I
      (fun u => φ.symm (u, (φ (γ (-t))).2)) (φ (γ (-t))).1
  set D : ℝ →L[ℝ] V := mfderiv 𝓘(ℝ, ℝ) I γ (-t)
  have h3 : L v = D (-(1 : ℝ)) :=
    hv.trans (h1.trans (congrArg (fun r : ℝ => D r) h2))
  show L (-v) = D 1
  rw [map_neg, h3, map_neg, neg_neg]

end Differentiable

end Topology.Pseudogroup
