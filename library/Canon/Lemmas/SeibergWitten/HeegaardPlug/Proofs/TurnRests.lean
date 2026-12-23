/-
The last part of the closed way of a turn about a handle.
-/
import Canon.Lemmas.MonopoleFloer.Lines.SameTurns
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnLegs

/-!
# The end of the closed way of a turn

A turn about a handle is a closed way of fields.  In the last part of it the fields rest, so the
entries of normal maps are the products of the signs of the generators.

## Main results

* `SeibergWitten.HeegaardPlug.IsCopyWay.eq_last`: the fields.
* `SeibergWitten.HeegaardPlug.exists_holdsForTurns_hasEntry_last`: **the entries**.
-/

open Filter HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The way through copies rests** in its last part. -/
theorem IsCopyWay.eq_last {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {L : Set M}
    {Φ Θ Θ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ × ℝ → ExactField o} (h : IsCopyWay G L Φ Θ Θ' K) {u : ℝ}
    (hu : 5 ≤ u) : K (u, 0) = K (5, 0) :=
  ExactField.eq_of_form_eq ((h.frame_slide' u (by linarith)).trans
    (h.frame_slide' 5 (by norm_num)).symm) (h.form_last u hu)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
  {a : ℝ} (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {I : Type*} [Finite I] (l : I → E.spinGenerators s × ℕ)
  (x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
  (hxl : ∀ i j, P j (x i j) ∈ SymmetricProductSpace.points (l i).1.1.1)
  (k : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx ha hm hm1 hxl

/-- **The entries of the last part of a turn** are the products of the signs. -/
theorem exists_holdsForTurns_hasEntry_last :
    HoldsForTurns F w A P ν ε δ a x' m (fun i => (l i).1) x k
      fun {n _ _ _ _} _ _ _ _ r _ _ _ _ _ X _ lab =>
      let h := (F n).reducibleValue (A n) / 4 * r ^ 2
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      (∀ i, act (l i) ≤ a) → ∀ O : OfficialLines, ∃ r₁ > 0, ∀ i,
        (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) h lab (l i) (O.signs r₁ act a) (5, 0) (6, 0) 1 := by
  refine ((exists_holdsForTurns_hasClusters hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx
    ha hm hm1 (fun i => (l i).1) x k).and (exists_holdsForTurns_isMonopolePath hD hz hF hcl hwind hv
      hw hA hLT haL hm hm1 (fun i => (l i).1) x k hxl)).mono_of_isTurnWay ?_
  rintro n d H μ B σ η N G Q r G₀ Z₀ Z₁ K K' X X' lab ζ - - hK hX ⟨h, h'⟩ e act hl O
  have h1 (i : I) : ∃ r₁ > 0, ∀ r₂ ≤ r₁, (X i).HasEntry (Icc 0 6 ×ˢ Icc 0 1) e lab (l i)
      (O.signs r₂ act a) (5, 0) (6, 0) 1 := by
    obtain ⟨κ, γ, η, C, b, -, hC, -⟩ := h i
    obtain ⟨z, hz, -⟩ := (h' i (l i).2 (hl i)).1 5 (by simp)
    obtain ⟨h2, h3, h4⟩ := hz 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨r₁, hr₁, h5⟩ := hC.exists_hasEntry_self (hl i) (p := (5 + 0, 0))
      ⟨⟨by norm_num, by norm_num⟩, le_rfl, zero_le_one⟩ h3
      ((mem_iUnion.1 h2).imp' (⟨l i, ·⟩) fun d hd => ⟨hd, rfl⟩)
      (fun y hy m hm hml => h4 y (mem_iUnion.2 ⟨m.degree, hml ▸ hm⟩) hy) (O.isLimitLine _)
      (O.isPathSign _)
    refine ⟨r₁, hr₁, fun r₂ hr => ?_⟩
    have h6 := h5 (O.signs r₂ act a) fun {Z g μ} ⟨v, hv, x, s, e, h1, h2, h3, h4, h5⟩ => by
      obtain rfl : v = (X i).form (5 + 0, 0) := congrArg Prod.fst (congrFun hv 0).symm
      exact ⟨x, s, e, h1, h2, h3, h4, h5.mono hr⟩
    obtain ⟨-, -, Θ, hK⟩ := hK i
    have h7 (u : ℝ) : 5 + Real.smoothTransition u ∈ Icc (5 : ℝ) 6 :=
      ⟨by linarith [Real.smoothTransition.nonneg u], by linarith [Real.smoothTransition.le_one u]⟩
    have h8 := DataPath.HasEntry.of_eq (P' := X i) (C' := Icc 0 6 ×ˢ Icc 0 1)
      (hC.hasPathWays (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 6).prod (convex_Icc 0 1)))
      (τ := fun _ => (5 + 0, 0)) contDiff_const
      (fun _ _ => ⟨⟨by norm_num, by norm_num⟩, le_rfl, zero_le_one⟩)
      (τ' := fun u => (5 + Real.smoothTransition u, 0)) (by fun_prop)
      (fun u _ => ⟨⟨by linarith [(h7 u).1], (h7 u).2⟩, le_rfl, zero_le_one⟩) rfl (fun u => by
        rw [((hX i).1.eq _).1, ((hX i).1.eq _).1, ((hX i).1.eq _).2, ((hX i).1.eq _).2,
          hK.isCopyWay.eq_last (h7 u).1, hK.isCopyWay.eq_last (by norm_num)]
        exact ⟨rfl, rfl⟩) (hl i) h6
    simpa only [Real.smoothTransition.zero, Real.smoothTransition.one, add_zero,
      show (5 : ℝ) + 1 = 6 by norm_num] using h8
  choose r₁ hr₁ h1 using h1
  obtain ⟨r₀, hr, hr₀⟩ := ((eventually_all.2 fun i => (eventually_le_nhds (hr₁ i)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  exact ⟨r₀, hr₀, fun i => h1 i r₀ (hr i)⟩

end SeibergWitten.HeegaardPlug
