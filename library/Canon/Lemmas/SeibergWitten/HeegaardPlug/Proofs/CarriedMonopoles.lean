/-
The monopoles near a generator on the copies of one turn about a handle.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GaugedMonopoles
import Canon.Lemmas.MonopoleFloer.Levels.SmoothMonopoles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData

/-!
# Monopoles on the copies of a turn

In a turn about a handle there is a part where a field is carried along by an isotopy. The isotopy
also carries a monopole for this field along. If the monopole is near a generator at the beginning,
then it stays near it.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isMonopolePath_copies`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
include hD hz hF hcl hv hwind hm hm1 hw hA

/-- **Monopoles that are carried along** by the copies of a turn: if the first one is near a
generator, then they form a path of monopoles near it. -/
theorem exists_holds_isMonopolePath_copies : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ (y : E.spinGenerators s) (x : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x j) ∈ SymmetricProductSpace.points y.1.1) → ∀ j,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G₀ G₁ : ExactField (-o)) Q,
      G.frame = N.frame → IsFieldPath Q G → N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → N.IsStill η x G₀ →
      N.IsStill η (Function.update x j (x j + w)) G₁ → ∀ ζ Θ K K',
      N.IsTurnWay y.1.1 x j ζ G G₀ G₁ Θ K K' → ∀ᶠ r in atTop, ∀ k : ℕ, k < T →
        ∀ {ψ : ℝ → ℝ}, ContinuousOn ψ (Icc 0 1) → MapsTo ψ (Icc 0 1) (Icc 0 1) → ψ 0 = 0 →
        -- the monopoles
        ∀ {W : DataPath Y} {I : ℝ → PairIso Y Y} {z : ℝ → MonopoleFloer.Field Y}, W.direction = m →
        (∀ t ∈ Icc (0 : ℝ) 1, W.frame t = (fun i y => -(K (3 + ψ t, 0)).frame i y) ∧
          W.form t = r • (K (3 + ψ t, 0)).field) →
        (∀ t, (I t).CarriesGradient (W.isLocalFrameOn 0) (W.datum 0).field (W.datum 0).perturbation
          (W.isLocalFrameOn t) (W.datum t).field (W.datum t).perturbation) →
        IsSmoothFamily z → (∀ t, z t = (I t).pair (z 0)) → z 0 ∈ (F n).labelSet m ε₁ r y.1.1 k →
        -- all data of the copies
        ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : DataPath Y V} {τ : ℝ → V},
        X.direction = m → (∀ t ∈ Icc (0 : ℝ) 1, X.frame (τ t) =
          (fun i y => -(K (3 + ψ t, 0)).frame i y) ∧ X.form (τ t) = r • (K (3 + ψ t, 0)).field) →
        IsStationary (X.isLocalFrameOn (τ 0)) (X.datum (τ 0)).field (X.datum (τ 0)).perturbation
          (z 0) → X.IsMonopolePath τ ((F n).labelSet m ε₁ r y.1.1 k) z := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  borelize Y
  obtain ⟨e₁, he₁, h1⟩ := exists_holds_exists_monopole_path_turn (s := s) hD hz hF hcl hv hwind hm
    hm1 hw hA
  obtain ⟨e₂, he₂, h2⟩ := exists_forall_mem_labelSet_of_isStationary hD hF hA.toIsShrinking hm hm1
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun ε₁ hε₁ hfine y x hx j => ?_⟩
  simp only [lt_min_iff] at hε₁
  have hn {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => p n :=
    .of_eventually (hp.mono fun n hn _ => hn)
  refine ((h1 ε₁ hε₁.1 hfine y x hx j).and (hn (h2 ε₁ hε₁.2 hfine))).mono
    fun {n d H μ B} η N _ h G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK => ?_
  obtain ⟨h1, h2⟩ := h
  have hp : ContDiff ℝ ∞ fun t : ℝ => (3 + t, (0 : ℝ)) :=
    (contDiff_const.add contDiff_id).prodMk contDiff_const
  filter_upwards [h1 G G₀ G₁ Q hG hQ hfit hQm hs hG₀ hG₁ ζ Θ K K' hK,
    h2 _ (hK.isVariantFamily.isMildPath hp) ζ fun _ _ => hK.isVariantFamily.isVariant _]
    with r h1 h2 k hk ψ hψ hψ01 hψ0 W I z hWm hW hI hz hzI hz0 V _ _ X τ hXm hX hst
  obtain ⟨X₀, h3, h4, h5⟩ := hK.isVariantFamily.exists_dataPath hm
    (fun y h => by simpa [h] using hm1 y) r
  obtain ⟨z₀, hz₀⟩ := (h1 k hk).1 X₀ ⟨h4, fun p => ⟨h3 p, h5 p⟩⟩ 3 (by simp)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  replace hst := (DataPath.datum_iff ((hX 0 h0).1.trans (hW 0 h0).1.symm) (hXm.trans hWm.symm)
    ((hX 0 h0).2.trans (hW 0 h0).2.symm) fun he u q => IsStationary he u q (z 0)).1 hst
  refine ((hz₀.comp hψ hψ01).of_isSmoothFamily (fun x hx hx' =>
    PlugField.exists_forall_mem_labelSet_of_lt (X₀.isLocalFrameOn _) hx' hx)
      (fun t ht x hxs hx => ?_) hz (fun t ht => ?_) hz0).congr (h4.trans hXm.symm) fun t ht =>
        ⟨(h3 _).trans (hX t ht).1.symm, (h5 _).trans (hX t ht).2.symm⟩
  · have h6 : X₀.frame (3 + 0, 0) = X₀.frame (3 + ψ 0, 0) := by rw [hψ0]
    exact h2 (X₀.comp hp) (fun _ => h3 _) h4 (fun _ _ => h5 _) y.1.1 ⟨y.1.2.2, y.1.2.1⟩ k hk (ψ t)
      (hψ01 ht) x hxs fun i ρ hρ => (hx i ρ hρ).imp fun v hv => ⟨hv.1, hv.2.1,
        (congrArg (fun e => fieldNorm e i (v - x)) h6).trans_lt hv.2.2⟩
  · refine (DataPath.datum_iff ((hW t ht).1.trans (h3 _).symm) (hWm.trans h4.symm)
      ((hW t ht).2.trans (h5 _).symm) fun he u q => IsStationary he u q (z t)).1 ?_
    rw [hzI]
    exact (hI t).isStationary_pair_iff.2 hst

end SeibergWitten.HeegaardPlug
