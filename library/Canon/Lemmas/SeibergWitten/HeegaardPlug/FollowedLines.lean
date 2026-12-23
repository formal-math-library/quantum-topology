/-
Lines of moving fields that follow a disc, as a sequence of paths.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence
import Canon.Lemmas.SeibergWitten.MovingPath.LineOver
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine

/-!
# Lines of moving fields that follow a disc

We consider solutions for larger and larger multiples of a moving field which follow a holomorphic
disc after their times are moved. Read backwards, they are a sequence of paths that follows this
disc.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsMotion.shift`: moved times.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.eq_of_notMem`: where nothing moves.
* `SeibergWitten.HeegaardPlug.PlugField.exists_followDisc`: the sequence.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_followDisc`: the sequence for stopped fields.
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A property of arbitrarily large numbers holds along an increasing sequence. -/
theorem exists_strictMono_of_frequently {p : ℝ → Prop} (h : ∃ᶠ r in atTop, p r) :
    ∃ r : ℕ → ℝ, StrictMono r ∧ Tendsto r atTop atTop ∧ ∀ n, p (r n) := by
  obtain ⟨r, hr, h⟩ := exists_seq_forall_of_frequently h
  obtain ⟨φ, hφ, hr'⟩ := strictMono_subseq_of_tendsto_atTop hr
  exact ⟨r ∘ φ, hr', hr.comp hφ.tendsto_atTop, fun n => h (φ n)⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The motion of a field, with moved times. -/
theorem PlugField.IsMotion.shift {κ : ℝ} {v : ℝ → M → Fin 3 → ℝ} (h : F.IsMotion A f κ v)
    (s : ℝ) : F.IsMotion A f κ fun t => v (t + s) := by
  obtain ⟨S, hS⟩ := h.exists_eq
  refine ⟨isSmoothFunctionFamily_comp_add_const h.smooth s, ⟨|S| + |s|, fun t => ?_⟩, fun t x =>
    (derivSize_comp_add_const 2 v s t x).trans_le (h.derivSize_le _ x), h.frame_eq,
    fun t => h.eq_field _⟩
  refine (hS _).trans (Eq.trans (congrArg v ?_) (hS _).symm)
  rcases abs_cases S with h1 | h1 <;> rcases abs_cases s with h2 | h2 <;>
    rw [h1.1, h2.1] <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- Off the set `A` a field that follows a disc is the field of the plug. -/
theorem AlignedField.IsGuided.eq_of_notMem {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {G₁ G₂ : ExactField o}
    (h : N.IsGuided K κ ℓ η q G ξ V) (hG : IsMovingField G A G₁ G₂) (hB : H.radius 0 < B) {x : M}
    (hx : x ∉ A) : G₁.form x = F.form x ∧ ∀ k, G₁.frame k x = F.frame k x := by
  refine ⟨?_, fun k => ?_⟩
  · rw [← hG.form_eq 0 x hx, h.form_eq 0 x fun j p hp ht hpx => hx (hpx ▸
      N.line_mem j p (h.mem_lineDomain j p hp.1 hp.2.le) hp.1.1), N.form_eq]
    rintro j ⟨p, hp, rfl⟩
    exact hx (N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸
      closedBall_subset_ball ((H.le_radius 0 le_rfl).trans_lt hB) hp)))
  · rw [← hG.frame_eq 0, h.frame_eq, N.frame_eq x hx]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Lines that follow a disc** after their times are moved: read backwards, they are a sequence of
paths that follows the disc. -/
theorem PlugField.exists_followDisc {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {κ : ℝ}
    {v : ℕ → ℝ → M → Fin 3 → ℝ} (hv : ∀ i, F.IsMotion A f κ (v i)) {r : ℕ → ℝ} (hr : StrictMono r)
    (hr' : Tendsto r atTop atTop) {z : ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ i, IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r i • v i t, 0)) univ (z i))
    {D ε c₀ : ℝ}
    (hD : ∀ i a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D * r i)
    {E : ℕ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ} {J : Type*}
    {q : J → SymmetricProductSpace S g} {x y : J × ℕ}
    (hl : ∀ i, ∃ l l', l.label = y ∧ l'.label = x ∧ l.degree ≤ l'.degree + 1 ∧
      (∀ᶠ t in atBot, z i t ∈ F.gradedSet d ε (r i) c₀ (E i) q l) ∧
        ∀ᶠ t in atTop, z i t ∈ F.gradedSet d ε (r i) c₀ (E i) q l') {C : PageFunction c → ℝ}
    {V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {σ : ℕ → ℝ}
    (hV : ∀ i τ, (discMeans C u τ, F.pageMeans hf (fun x => ∑ k, d x k • f k x)
      fun t => z i (t + (σ i + τ))) ∈ V) :
    ∃ E' P, F.FollowDisc A d ε c₀ D E' q C V u x y P ∧ P.strength = r ∧
      ∀ i, P.path i = scaledPath (r i) fun t => reverseField (z i) (t - σ i) := by
  have hdir := ExactField.direction_eq (G := F.toExactField) hd1
  have hP (i : ℕ) : MonopoleFloer.IsSmoothFamily
      (scaledPath (r i) fun t => reverseField (z i) (t - σ i)) := by
    have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × M =>
        (-(p.1 - σ i), p.2) :=
      ((contDiff_id.sub contDiff_const).neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ⟨((hz i).1.1.comp h0).neg, ((√(r i))⁻¹ • ContinuousLinearMap.id ℝ _).contMDiff.comp
      ((hz i).1.2.comp h0)⟩
  choose τ hτ using fun i => LargeField.exists_isWindingForm (he := F.isFrame)
    (u := fun x => F.vector (d x) x) (v := F.field) (hdir.symm ▸ hd) (fun y => by rw [hdir, hd1])
      F.contMDiff (hP i)
  refine ⟨Function.extend r E 0, ⟨fun _ => F.toExactField, d, r, _, τ, hd, hd1, hr', hτ⟩,
    ⟨fun _ => rfl, rfl, f, hf, κ, fun i => ⟨fun t => v i (t + σ i), fun t => z i (t + σ i),
      (hv i).shift (σ i), (hz i).shift (σ i), fun t => ?_, fun a b hab => ?_, ?_,
        fun τ => ?_⟩⟩, rfl, fun _ => rfl⟩
  · have h1 : -(t - σ i) = -t + σ i := by ring
    exact congrArg (fun t => (-(z i t).1, (√(r i))⁻¹ • (z i t).2)) h1
  · simp only [timeDeriv_shift]
    rw [intervalIntegral.integral_comp_add_right fun t => fieldNorm f 0 (timeDeriv 1 (z i) t) ^ 2]
    exact hD i _ _ (add_le_add_left hab _)
  · obtain ⟨l, l', h1, h2, h3, h4, h5⟩ := hl i
    refine ⟨l, l', h1, h2, h3, ?_⟩
    rw [hr.injective.extend_apply]
    exact ⟨(tendsto_atBot_add_const_right _ _ tendsto_id).eventually h4,
      (tendsto_atTop_add_const_right _ _ tendsto_id).eventually h5⟩
  · have h1 (t : ℝ) : t + τ + σ i = t + (σ i + τ) := by ring
    simp only [h1]
    exact hV i τ

/-- **Lines of stopped fields that follow a disc** are a sequence of paths that follows the disc, as
well. -/
theorem IsMovingField.exists_followDisc {G : ℝ → ExactField o} {G₁ G₂ : ExactField o}
    (h : IsMovingField G A G₁ G₂) (hA : IsClosed A)
    (hGF : ∀ x ∉ A, G₁.form x = F.form x ∧ ∀ k, G₁.frame k x = F.frame k x) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hfG : ∀ k x, f k x = -G₁.frame k x) {r R : ℕ → ℝ} (hr : StrictMono r)
    (hr' : Tendsto r atTop atTop) (hR : ∀ i, 0 ≤ R i) {z : ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ i, IsFlowOn hf (fun x => ∑ k, d x k • f k x)
      (fun t _ => (r i • stoppedField G G₁ G₂ (R i) (-t), 0)) univ (z i)) {D ε c₀ : ℝ}
    (hD : ∀ i a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D * r i)
    {E : ℕ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ} {J : Type*}
    {q : J → SymmetricProductSpace S g} {x y : J × ℕ}
    (hl : ∀ i, ∃ l l', l.label = y ∧ l'.label = x ∧ l.degree ≤ l'.degree + 1 ∧
      (∀ᶠ t in atBot, z i t ∈ F.gradedSet d ε (r i) c₀ (E i) q l) ∧
        ∀ᶠ t in atTop, z i t ∈ F.gradedSet d ε (r i) c₀ (E i) q l') {C : PageFunction c → ℝ}
    {V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ))}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {σ : ℕ → ℝ}
    (hV : ∀ i τ, (discMeans C u τ, F.pageMeans hf (fun x => ∑ k, d x k • f k x)
      fun t => z i (t + (σ i + τ))) ∈ V) :
    ∃ E' P, F.FollowDisc A d ε c₀ D E' q C V u x y P ∧ P.strength = r ∧
      ∀ i, P.path i = scaledPath (r i) fun t => reverseField (z i) (t - σ i) := by
  obtain ⟨κ, hκ⟩ := h.exists_isMotion hfG hA hGF
  exact F.exists_followDisc hd hd1 hf (fun i => hκ (R i) (hR i)) hr hr' hz hD hl hV

end SeibergWitten.HeegaardPlug
