/-
The ends of the lines of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ClusterLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantValues
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLine

/-!
# The ends of the lines of a plug

Monopole equations with moving one-forms rest at early and late times. There the one-form is a large
multiple of a variant of the field of the plug. The monopoles for it have labels, and their values
are small, but those of reducible monopoles are large.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_forall_isLevelEnd`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open scoped ContDiff Manifold Matrix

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
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT

/-- **The ends of lines of variants**: the labels of the monopoles for all variants of the field of
the plug along a path, and the bounds for their values. -/
theorem exists_holds_forall_isLevelEnd {a : ℝ} (haL : a < L)
    (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ μ > 0, ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ C : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} ξ N =>
      ∀ G G₀ Q, N.IsStar ξ x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ Z : ℝ → ExactField (-o),
          IsMildPath Z → (∀ p ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (Z p) L μ) → ∀ β > 0,
          ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
            (fun x => (G x).field) ε₁ r K D → ∀ p ∈ Icc (0 : ℝ) 1, ∀ b, (Z p).IsZeroEnergy m b →
            ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (X : DataPath Y V) (t : V),
              X.frame t = (fun k y => -(Z p).frame k y) → X.direction = m →
              ∀ ζ : Y → Fin 3 → ℝ, exactForm (X.datum t).isLocalFrameOn ζ = r • (Z p).field →
                (X.datum t).IsLevelEnd
                  ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1)
                  (Real.pi * r)⁻¹ b a (1 / 2) (C * r) (β * r ^ 2)
                    ((F n).reducibleValue (A n) * r ^ 2) ζ := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  obtain ⟨η, hη, hη2, hη1, hηL, hgap⟩ :=
    exists_gap_above (fun x : E.spinGenerators s => (F 0).action x.1.1) haL one_half_pos
  obtain ⟨μ, hμ, hμη⟩ := exists_pos_mul_lt hη (E.genus + 1 - 1 : ℕ)
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_forall_isClusterLabelling (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT (fun x => (hx x).trans_lt haL) hm hm1 (a := a)
  refine ⟨μ, hμ, ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 C =>
    (h ε₁ hε₁ hfine K hK hK1 hK2 hK3 η hη hη1 hηL hgap μ hμη C).mono ?_⟩
  intro n _ _ _ _ ξ N _ h G G₀ Q hG hQ hG₀ hQs Z hZ hZv β hβ
  obtain ⟨b₀, hb₀, hbZ⟩ := hZ.exists_isZeroEnergy hm hm1
  have hm0 (y : Y) (h : m y = 0) : False := by simpa [h] using hm1 y
  filter_upwards [h G G₀ Q hG hQ hG₀ hQs Z hZ hZv,
    hZ.eventually_value_le hm hm1 hb₀
      (A := fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) a η (hβ),
    hZ.eventually_reducibleValue_le hZv hm hm0] with r h1 h2 h3 D hD p hp b hb V _ _ X t hX hXm ζ hζ
  obtain rfl := hb.eq (hZ.hasMildZeros p hp) hm hm0 (hbZ p hp)
  let X' : DataPath Y := X.comp (σ := fun _ => t) contDiff_const
  have h4 := h1.2 D hD p hp _ hb X' 0 hX hXm
  have h5 (q) (hq : q = fun _ => (r • (Z p).field, 0))
      (hq' : IsTame (X.datum t).isLocalFrameOn (X.datum t).field q) {y}
      (hf : HasFlatConnection (X.datum t).isLocalFrameOn (X.datum t).field)
      (hy : IsStationary (X.datum t).isLocalFrameOn (X.datum t).field q y) :
      ((∃ l, y ∈ (F n).gradedSet m ε₁ r a D (fun x : E.spinGenerators s => x.1.1) l ∧
        (F n).action l.label.1.1.1 + l.label.2 ≤ a) →
          ((X.datum t).perturb hq').value y 0 ≤ β * r ^ 2) ∧
        (y.2 = 0 → (F n).reducibleValue (A n) * r ^ 2 ≤ ((X.datum t).perturb hq').value y 0) := by
    subst hq
    exact ⟨fun ⟨l, hl, hla⟩ => h2 p hp X' 0 hX hXm hf h4 hy hl hla,
      h3 p hp X' 0 hX hXm hf hq' y hy⟩
  exact ⟨hζ ▸ h4.mono le_rfl hη2 le_rfl, fun hξ _ hf hy =>
    h5 (exactPerturbation _ ζ) (funext fun _ => Prod.ext hζ rfl) hξ hf hy⟩

end SeibergWitten.HeegaardPlug
