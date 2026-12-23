/-
Signs of the generators of data near still fields.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillClusters

/-!
# Signs of the generators of data near still fields

A still field of a generator has one monopole for each label near the generator, and this monopole
is nondegenerate.  So the generators of data near the still field have signs.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_hasSign`
-/

open Filter HeegaardFloer MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {w : ℝ}
  (hw : 0 < w) {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hv hwind hw hA hx'

/-- **The generators of late data near still fields** have signs. -/
theorem exists_holdsForStars_hasSign (hLT : L ≤ T) {a : ℝ} (haL : a < L)
    (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {y : E.spinGenerators s}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) :
    HoldsForStars F w A P ν ε δ a x' m (fun _ : Unit => y')
      fun {n _ _ _ _} _ _ _ Q r _ _ G' lab =>
      let B := Q.opposite.datum r
      ∀ {ρ κ}, B.IsLimitLine ρ → SliceDatum.IsPathSign ρ κ → ∀ i : ℕ, (F n).action y.1.1 + i ≤ a →
        ∀ r₁ > 0, ∀ p, B.TendsToForm p (r • (G' ()).field) → ∀ᶠ k in atTop,
          ∀ X : B.LabelledDatum lab a, X.perturbation = p k → ∀ g, X.label g = (y, i) →
            ∃ μ : ℤˣ, X.HasSign ρ κ r₁ (r • (G' ()).field) g μ := by
  have h0 : 0 ≤ (F 0).action y.1.1 := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := y.1.1) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points
        (show y.1.1 ∈ (torus fun j => range (E.upper j)) ∩ torus fun j => range (E.lower j) from
          ⟨y.1.2.2, y.1.2.1⟩) h).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    rwa [hF.action_eq] at h1
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_holds_still hE hD hz hF ht hcl hshort hv hwind hw hA hx' hLT
    haL hx hm hm1
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => (h ε₁ hε₁ hf K hK hK1 hK2 hK3 1 one_pos 0 y y'
    hy').holdsWithScale.mono fun {n _ _ _ _} _ η N h G G₀ Q hG hQ hG₀ hs G' hG' => ?_⟩
  filter_upwards [(h G G₀ Q hG hQ hG₀ hs (G' ()) (hG' ())).2] with r h D hD
  obtain ⟨⟨b, hb⟩, h⟩ := h D hD
  intro B ρ κ hρ hκ i hi r₁ hr₁ p hp
  obtain ⟨z, hz, ⟨_, hzN⟩, hu⟩ := h i (by
    rw [hF.action_eq n] at hi
    linarith)
  refine hb.eventually_exists_hasSign (t := 0) ⟨le_rfl, zero_le_one⟩ hp hzN
    (m := ⟨(y, i), -D (y.1.1, i) (z.1, (√r)⁻¹ • z.2)⟩) ⟨hi, hz, (neg_neg _).symm⟩ hi
    (fun {z' l} hz' hl hly => ?_) hρ hκ hr₁
  obtain ⟨γ, hγ, hγz⟩ := hu z' (by
    have h1 := hl.2.1
    rwa [hly] at h1) hz'
  exact ⟨_, inv_mem_gaugeGroup hγ, hγz ▸ gaugeField_inv_gaugeField B.field_ne_zero hγ _⟩

end SeibergWitten.HeegaardPlug
