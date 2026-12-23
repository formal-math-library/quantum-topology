/-
The labels of the solutions do not rise along trajectories, for fields at rest.
-/
import Canon.Lemmas.MonopoleFloer.Lines.OnePerturbation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallingLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitLabels

/-!
# Labels for fields at rest

The solutions for large perturbations of a plug have labels, and these do not rise along the
trajectories if the field is at rest.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_keepsLabels`: one frame.
* `SeibergWitten.HeegaardPlug.exists_forall_keepsLabels_of_isFrameFamily`: for many frames at once.
-/

open Filter HeegaardFloer Metric Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hA : IsShrinking F A) {d : M → Fin 3 → ℝ}
  (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {J : Type*}
  {q : J → SymmetricProductSpace S g}
  (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  (hμ : ∀ (y x : SymmetricProductSpace S g)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)),
    IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        ∃ μ, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j))
          y x u μ ∧ (1 ≤ μ ∨ μ = 0 ∧ ∀ w, u w = x))
  (hact : ∀ (y x : SymmetricProductSpace S g) u
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u) (n : ℕ),
    IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
      HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
        (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n →
          (∀ w, u w = x) ∨ (F 0).action y < (F 0).action x + n)
  (hq : Function.Injective q)
  (hqd : ∀ (y : SymmetricProductSpace S g) j u, IsWhitneyDisk (torus fun j => range (a j))
    (torus fun j => range (b j)) y (q j) u → y ∈ range q)
include hD hF hA hd hd1 hqT hμ hact hq hqd

/-- The labels do not rise along the trajectories for frames and fields that are those of the plug
off the sets `A n`, if the spinors of the trajectories are bounded there. -/
private theorem exists_forall_keepsLabels_of_norm_le :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
        ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K (range q) Ref E e →
          ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) → ∀ᶠ n in atTop,
            ∀ᶠ r in atTop, ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
              (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
              (∀ k, ∀ x ∉ A (χ n), f k x = -(F (χ n)).frame k x) → ∀ v : M → Fin 3 → ℝ,
              (∀ x ∉ A (χ n), v x = (F (χ n)).field x) →
              (∀ z, IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun _ _ => (r • v, 0)) univ z →
                ∀ t, ∀ y ∉ A (χ n), ‖(√r)⁻¹ • (z t).2 y‖ ≤ 2) → ∀ (B : ℕ → ℝ) (N : ℕ),
                  KeepsLabels hf (fun x => ∑ k, d x k • f k x)
                    ((F (χ n)).gradedSet d ε r c₀ (E n r) q) (fun (_ : Unit) _ => (r • v, 0)) B N 0
                      (D * r) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_exists_mem_gradedSet_of_isPathOff hD hF hA hd hd1 hqT
  obtain ⟨ε₂, hε₂, h2⟩ := exists_forall_exists_le hD hF hA hd hd1 hμ hact hq hqT hqd
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε' K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀ => ?_⟩
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hε
  filter_upwards [hχ.tendsto_atTop.eventually (h1 ε hε1 hε' K hK hK1 hK2 c₀ hc₀),
    h2 ε hε2 hε' K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀, hE.eventually_eq] with n h1 h2 h3
  filter_upwards [h1, h2, h3, eventually_gt_atTop 0] with r h1 h2 h3 hr f hf hfF v hv hb
  refine .of_forall_exists_le (fun x hx => h1 _ (fun q z w hz hw => (h3 q z w hz hw).2) x hx.smooth
    (PlugField.isPathOff_of_isStationary (hA.isClosed _) hd1 hf hfF hv hr hx
      (hb _ (isFlowOn_const hx) 0)) f hf) fun z hz hzD l => h2 z ?_ l
  exact PlugField.isPathOff_of_isFlowOn (hA.isClosed _) hd1 hf hfF (fun _ => hv) hr hz hzD (hb z hz)

/-- **The labels do not rise** along the trajectories for fields at rest. -/
theorem exists_forall_keepsLabels :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
        ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K (range q) Ref E e →
          ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) → ∀ᶠ n in atTop,
            ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
              (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ),
              ∀ᶠ r in atTop, ∀ v, (F (χ n)).IsMotion (A (χ n)) f κ (fun _ => v) →
                ∀ (B : ℕ → ℝ) (N : ℕ), KeepsLabels hf (fun x => ∑ k, d x k • f k x)
                  ((F (χ n)).gradedSet d ε r c₀ (E n r) q) (fun (_ : Unit) _ => (r • v, 0)) B N 0
                    (D * r) := by
  obtain ⟨ε₁, hε₁, h1⟩ :=
    exists_forall_keepsLabels_of_norm_le hD hF hA hd hd1 hqT hμ hact hq hqd
  refine ⟨ε₁, hε₁, fun ε hε hε' K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀ => ?_⟩
  filter_upwards [h1 ε hε hε' K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀] with n h1 f hf κ
  filter_upwards [h1, (F (χ n)).eventually_norm_spinor_le
    ((hA.handles_subset _).trans interior_subset) hd hd1 hf κ] with r h1 h2 v hv
  exact h1 f hf hv.frame_eq v (hv.eq_field 0) (h2 _ hv)

/-- **The labels do not rise** along the trajectories for fields at rest, for all members of a
smooth family of frames and fields at once. -/
theorem exists_forall_keepsLabels_of_isFrameFamily :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ K : Set S, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε)) →
        ∀ χ : ℕ → ℕ, StrictMono χ → ∀ Ref E e, HasDegrees (fun n => F (χ n)) d K (range q) Ref E e →
          ∀ c₀ D : ℝ, (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) → ∀ᶠ n in atTop,
            ∀ G : ℝ → ExactField o, LargeField.IsFrameFamily (fun s => (G s).frame) →
              IsSmoothFunctionFamily (fun s => (G s).field) →
              (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ A (χ n),
                (∀ k, (G s).frame k x = (F (χ n)).frame k x) ∧
                  (G s).field x = (F (χ n)).field x) →
              ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
                ∀ (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
                  (fun k x => -(G s).frame k x) univ) (B : ℕ → ℝ) (N : ℕ),
                  KeepsLabels hf (fun x => ∑ k, d x k • -(G s).frame k x)
                    ((F (χ n)).gradedSet d ε r c₀ (E n r) q)
                      (fun (_ : Unit) _ => (r • (G s).field, 0)) B N 0 (D * r) := by
  obtain ⟨ε₁, hε₁, h1⟩ :=
    exists_forall_keepsLabels_of_norm_le hD hF hA hd hd1 hqT hμ hact hq hqd
  refine ⟨ε₁, hε₁, fun ε hε hε' K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀ => ?_⟩
  filter_upwards [h1 ε hε hε' K hK hK1 hK2 χ hχ Ref E e hE c₀ D hc₀] with n h1 G hG hG' hGF
  filter_upwards [h1, (F (χ n)).eventually_forall_norm_spinor_le
    ((hA.handles_subset _).trans interior_subset) hd hd1 hG hG' isCompact_Icc
      fun s hs x hx => (hGF s hs x hx).2] with r h1 h2 s hs hf
  exact h1 _ hf (fun k x hx => congrArg Neg.neg ((hGF s hs x hx).1 k)) _
    (fun x hx => (hGF s hs x hx).2) (h2 s hs hf)

end SeibergWitten.HeegaardPlug
