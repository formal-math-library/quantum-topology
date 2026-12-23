/-
Sequences for a plug from trajectories of monopole Floer theory.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OffSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialPath

/-!
# Sequences of trajectories

If there are trajectories with some property for arbitrarily thin handles, some of them form a
sequence of solutions for the plug. So statements about such sequences hold for all trajectories as
soon as the handles are thin.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isPlugSequence_of_isPathOff`: from solutions off small sets.
* `SeibergWitten.HeegaardPlug.exists_isPlugSequence_of_frequently`: from trajectories.
-/

open Filter FloerAnalysis HeegaardFloer Manifold Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (IsFlowOn)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

omit [T2Space M] [CompactSpace M] in
/-- **Solutions for thin handles.** If there are paths with the property `p` for arbitrarily thin
handles and arbitrarily large numbers `r` that, read backwards, solve the equations off `A n`, some
of them form a sequence for the plug. -/
theorem exists_isPlugSequence_of_isPathOff (hF : IsThinning F) (hA : IsShrinking F A)
    {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (D : ℝ) (R : ℕ → ℝ) {p : ℕ → ℝ → (ℝ → MonopoleFloer.Field M) → Prop}
    (h : ∃ᶠ n in atTop, ∃ᶠ r in atTop, ∃ z : ℝ → MonopoleFloer.Field M, (F n).IsPathOff (A n) d D r
      (fun t => (-(z (-t)).1, (√r)⁻¹ • (z (-t)).2)) ∧ p n r z) :
    ∃ (φ : ℕ → ℕ) (P : PathSequence o) (z : ℕ → ℝ → MonopoleFloer.Field M), StrictMono φ ∧
      P.direction = d ∧ (∀ n, R (φ n) ≤ P.strength n ∧ 0 < P.strength n) ∧
        IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P ∧ ∀ n,
          MonopoleFloer.IsSmoothFamily (P.path n) ∧ p (φ n) (P.strength n) (z n) ∧
            ∀ t, P.path n t = (-(z n (-t)).1, (√(P.strength n))⁻¹ • (z n (-t)).2) := by
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop h
  have h1 (n : ℕ) :=
    ((h n).and_eventually (eventually_ge_atTop (max (max (R (φ n)) 1) n))).exists
  choose r h1 hr using h1
  choose z h3 hp using h1
  obtain ⟨P, hPd, rfl, hPz, hP⟩ := exists_isPlugSequence hF hA hφ hd hd1
    (tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hr n)) tendsto_natCast_atTop_atTop)
    (fun n => (h3 n).1) (fun n => (h3 n).2.1) fun n => (h3 n).2.2
  have hr' (n : ℕ) := max_le_iff.1 ((le_max_left _ _).trans (hr n))
  exact ⟨φ, P, z, hφ, hPd, fun n => ⟨(hr' n).1, one_pos.trans_le (hr' n).2⟩, hP,
    fun n => ⟨hPz ▸ (h3 n).1, hp n, fun t => by rw [hPz]⟩⟩

/-- **Trajectories for thin handles.** If there are trajectories with the property `p` for
arbitrarily thin handles and arbitrarily large perturbations, some of them form, read backwards, a
sequence for the plug. -/
theorem exists_isPlugSequence_of_frequently (hF : IsThinning F) (hA : IsShrinking F A)
    {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (D : ℝ) (R : ℕ → ℝ) {p : ℕ → ℝ → (ℝ → MonopoleFloer.Field M) → Prop}
    (h : ∃ᶠ n in atTop, ∃ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ), ∃ᶠ r in atTop,
        ∃ v, (F n).IsMotion (A n) f κ v ∧ ∃ z, IsFlowOn hf (fun x => ∑ k, d x k • f k x)
          (fun t _ => (r • v t, 0)) univ z ∧ (∀ a b, a ≤ b → ∫ t in a..b,
            MonopoleFloer.fieldNorm f 0 (MonopoleFloer.timeDeriv 1 z t) ^ 2 ≤ D * r) ∧ p n r z) :
    ∃ (φ : ℕ → ℕ) (P : PathSequence o) (z : ℕ → ℝ → MonopoleFloer.Field M), StrictMono φ ∧
      P.direction = d ∧ (∀ n, R (φ n) ≤ P.strength n ∧ 0 < P.strength n) ∧
        IsPlugSequence (fun n => F (φ n)) (fun n => A (φ n)) D P ∧ ∀ n,
          MonopoleFloer.IsSmoothFamily (P.path n) ∧ p (φ n) (P.strength n) (z n) ∧
            ∀ t, P.path n t = (-(z n (-t)).1, (√(P.strength n))⁻¹ • (z n (-t)).2) := by
  refine exists_isPlugSequence_of_isPathOff hF hA hd hd1 D R (h.mono fun n h => ?_)
  obtain ⟨f, hf, κ, h⟩ := h
  refine (h.and_eventually ((F n).eventually_isPathAt (hA.isClosed _)
    ((hA.handles_subset _).trans interior_subset) hd hd1 hf κ D)).mono fun r h => ?_
  obtain ⟨⟨v, hv, z, hz, hzD, hp⟩, h⟩ := h
  exact ⟨z, h v hv z hz hzD, hp⟩

/-- There are finitely many labels. -/
theorem finite_labels [RiemannSurface S] [ConnectedSpace S] (hD : IsPlugDiagram a b c T) :
    {q : SymmetricProductSpace S g × ℕ | q.1 ∈ (torus fun j => range (a j)) ∩
      torus (fun j => range (b j)) ∧ q.2 < T}.Finite :=
  ((finite_generators hD.isCurveFamily_lower hD.isCurveFamily_upper hD.crosses).prod
    ((finite_lt_nat ⌈T⌉₊).subset fun k (hk : (k : ℝ) < T) => Nat.lt_ceil.2 hk)).subset
      fun _ hq => hq

end SeibergWitten.HeegaardPlug
