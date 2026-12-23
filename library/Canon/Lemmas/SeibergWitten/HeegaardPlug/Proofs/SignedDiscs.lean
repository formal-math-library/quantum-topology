/-
The sums over the rigid discs between two labels, with signs, for all fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscVelocity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscLineSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscRegions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.GeneratorData
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SignedDiscSums

/-!
# Signed sums over rigid discs for fine fields

For large multiples of a fine field, the monopoles near the generators of a Heegaard diagram have
labels. The differential between two labels is the sum over the rigid discs between the two
generators. The sign of a disc here is its sign in Heegaard Floer homology, up to signs of the
generators and of the ends.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_hasCurveSum`
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open Set Topology Uniformity
open scoped ContDiff ENNReal Manifold Matrix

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
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hLT haL hx hx'

/-- **The sums over rigid discs, with signs**, for all pairs of labels. The first ends of the discs
have the lifts `x'`, and the second ones the lifts `b`. -/
theorem exists_holdsForStars_hasCurveSum
    (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a) {or : E.Orientations}
    (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ (σ : ℤˣ → E.spinGenerators s → ℤˣ) (b : ∀ {x y : E.spinGenerators s} {i : ℤ},
        RigidDisc y x i → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
      (∀ σ₀ x y n, RigidDisc x y n → σ σ₀ y = σ₀ * σ σ₀ x) ∧
      (∀ {x y i} (q : RigidDisc y x i), (∀ j, P j (b q j) ∈ SymmetricProductSpace.points y.1.1) ∧
        AreLiftedEnds P (x' x) (b q)) ∧
    ∀ (x y : E.spinGenerators s) (i j : ℕ), x ≠ y → ∃ n₁ : ℕ, ∀ n₀ ≥ n₁,
      HoldsForStars F w A P ν ε δ a x' m (fun q : RigidDisc y x (j - i) => b q)
        fun {n _ _ _ _} sc η N Q r G₀ G G' lab =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        let B := Q.opposite.datum r
        let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
        act (x, i) < act (y, j) → act (y, j) ≤ a →
          (Nonempty (RigidDisc y x (j - i)) → ∃ l : Fin 2 → GradedLabel act, (l 0).label = (y, j) ∧
            (l 1).label = (x, i) ∧ (l 0).degree = (l 1).degree + 1 ∧
              ∀ i, ∃ x ∈ lab (l i), IsSmoothField x) ∧
          ∀ {ρ}, B.IsLimitLine ρ →
            (∀ σ₀ e e', N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e → N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e' →
              ∀ q : RigidDisc y x (j - i), e (b q, j) * e (x' x, i) = e' (b q, j) * e' (x' x, i)) ∧
            ∀ {κ}, SliceDatum.IsPathSign ρ κ → ∀ σ₀ e, N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e →
              ∃ r₁ > 0, Q.opposite.HasCurveSum (lab := lab) (a := a) r
                ((F n).reducibleValue (A n) / 4 * r ^ 2) (r • G₀.field) (r • (G x).field)
                (fun q : RigidDisc y x (j - i) => r • (G' q).field) (y, j) (x, i)
                (fun v X g μ => X.HasSign ρ κ r₁ v g μ) fun q =>
                  σ σ₀ x * q.sign or * (e (b q, j) * e (x' x, i)) := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨C, hC⟩ := exists_hasVacuumMeans hD hF m
  refine (exists_holds_hasCurveSum (s := s) hE hD hz hF ht hcl hshort hpos hwind hv hw hA hLT haL hx
    hx' hm hm1 hC (p := 4) (by norm_num) (by norm_num)).elim fun χ h1 => h1.elim fun δ₁ h1 =>
      h1.2.elim fun η₁ hsum => (exists_hasClockSign hE hD hz hF ht hcl hwind hv hw hA hLT haL
        hx' Ω hm hm1 C (p := 4) (by norm_num) (by norm_num)).elim fun σ h2 =>
          h2.2.elim fun δ₂ h3 => h3.2.elim fun η₂ htop => ?_
  have hδ := lt_min h1.1 h3.1
  have hη := lt_min hsum.1 htop.1
  choose u hu hinj hall using fun (x y : E.spinGenerators s) n => RigidDisc.exists_isRigidDisc y x n
  choose jq D H κ ℓ C₁ y' K₁ hj hclk hκ hℓ hy' hlift n₁ htop using
    fun x y i (q : RigidDisc y x i) => htop.2 _ ⟨hδ, min_le_right _ _⟩ _ ⟨hη, min_le_right _ _⟩ q
      (hu x y i q).1 (hu x y i q).2
  refine ⟨fun σ₀ x => χ * σ σ₀ x, fun q => y' _ _ _ q, fun σ₀ x y n q =>
    (congrArg _ (h2.1 σ₀ x y n q)).trans (mul_left_comm _ _ _),
      fun q => ⟨hy' _ _ _ q, hlift _ _ _ q⟩, fun x y i j hxy => ?_⟩
  have : Finite (RigidDisc y x (j - i)) := hE.finite_rigidDisc y x (j - i)
  have := Fintype.ofFinite (RigidDisc y x (j - i))
  have hne : x.1.1 ≠ y.1.1 := fun h => hxy (Subtype.ext (Subtype.ext h))
  choose k₀ hk₀ hk₀' hk₀0 using fun q => discMeans_ne_zero hne.symm (D x y (j - i) q) (hclk x y _ q)
  refine (hsum.2 _ ⟨hδ, min_le_left _ _⟩ _ ⟨hη, min_le_left _ _⟩ (Q := RigidDisc y x (j - i)) hxy
    (fun q => (hu x y _ q).2) (hinj x y _) (hall x y _) (fun q => (hj x y _ q).symm) (D x y _)
    (hclk x y _) hk₀ hk₀' (fun q => hk₀0 q _) (C₁ x y _) (K₁ x y _) (hκ x y _) (hℓ x y _)
    (hy' x y _)).elim fun ε₁ hε₁ => hε₁.2.elim fun D₁ hsum => ?_
  choose ε₂ hε₂ hreg using fun q => exists_holds_hasNormalRegions (s := s) hE hD hz hF ht hcl hshort
    hpos hwind hv hw hA hx' hLT haL hx ha hm hm1 hC (x := (x, i)) (y := (y, j))
    (hu x y _ q).2.choose (hu x y _ q).2.choose_spec.1
    (by rw [hz]; exact (hu x y _ q).2.choose_spec.2.2) (hy' x y _ q) (hκ x y _ q) (hℓ x y _ q)
    (C₁ x y _ q) (K₁ x y _ q)
  obtain ⟨ε₃, hε₃, hlate⟩ := exists_holdsForStars_exists_labelledDatum (s := s) hE hD hz hF ht hcl
    hshort hwind hv hw hA hLT haL hx hx' hm hm1
  refine (Finite.exists_le fun q : RigidDisc y x (j - i) => n₁ x y _ q).imp fun n₂ hn₂ n₀ hn₀ => ?_
  choose ε₀ hε₀ htop using fun q => htop x y _ q n₀ ((hn₂ q).trans hn₀)
  obtain ⟨e, he, he0⟩ := ((eventually_all.2 fun q => ((eventually_le_nhds (hε₀ q)).and
    (eventually_le_nhds (hε₂ q))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨min e (min ε₁ ε₃), lt_min he0 (lt_min hε₁.1 hε₃), fun ε' hε' hf K hK hK1 hK2 hK3 => ?_⟩
  have h0 := lt_min_iff.1 hε'
  have h1 := lt_min_iff.1 h0.2
  choose V hV hreg using fun q => hreg q ε' (h0.1.trans_le (he q).2) hf K hK hK1 hK2 hK3 D₁
  refine ((((hsum ε' h1.1 hf K hK hK1 hK2 hK3 _ (iInter_mem.2 hV)).and
    (HoldsForFineFields.finite_forall hreg)).holdsWithScale.and
      (hlate ε' h1.2 hf K hK hK1 hK2 hK3)).and (HoldsWithScale.finite_forall fun q =>
        htop q ε' (h0.1.trans_le (he q).1) hf)).mono ?_
  clear hsum hreg hlate htop
  intro n d H' μ B sc η N hN G G₀ Q hG hQ hG₀ hs G' hG'
  by_cases hxy' : (F n).action x.1.1 + i < (F n).action y.1.1 + j
  swap
  · exact .of_forall fun r Δ hΔ h => absurd h hxy'
  obtain hya | hya := lt_or_ge a ((F n).action y.1.1 + j)
  · exact .of_forall fun r Δ hΔ _ h => absurd h hya.not_ge
  have hij (q : RigidDisc y x (j - i)) : i + jq x y _ q = j := by
    have := hj x y _ q
    omega
  choose _ v hvs hv0 hv' htop using fun q => hN.2 q G G₀ Q hG hQ hG₀ hs
  choose R x₁ x₂ z hRc hRs hz' hsign using fun q => htop q (G' q) (hG' q) i (by rwa [hij])
  have e1 := hN.1.1.1 G G₀ Q hG hQ hG₀ hs v G' hvs hv0 hv' hG' R hRc hRs x₁ x₂ z hz' hxy' hya
  have e2 := eventually_all.2 fun q => hN.1.1.2 q G G₀ Q hG hQ hG₀ hs _ (v q) (G' q) _ _ _ _ _ _ _
    (R q) (hG' q) hya
  have e3 := hN.1.2 G G₀ Q hG hQ hG₀ hs (fun j => j.elim) fun j => j.elim
  filter_upwards [e1, e2, e3, eventually_all.2 hsign] with r e1 e2 e3 hsign Δ hΔ B₁ act _ _
  obtain ⟨h1, h2, h3⟩ := e1 Δ hΔ
  refine ⟨h1, fun {ρ} hρ => ⟨fun σ₀ e e' he he' q => ?_, fun {κ'} hκ' σ₀ e he => ?_⟩⟩
  · obtain ⟨left, right, path, s₀, t₀, ⟨⟨γ, hγ, rfl⟩, hrig⟩, hs₀, ht₀⟩ := h2 q
    have h4 {e} (he) := hsign q ρ hρ σ₀ e he (k₀ q) (hk₀ q) (hk₀' q) γ hγ left right hrig s₀ t₀ hs₀
      ht₀
    have h5 := (h4 he).eq (h4 he')
    rw [hij, mul_assoc, mul_assoc _ (e' _ : ℤ)] at h5
    have h6 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (Units.ne_zero _) (by split_ifs <;> simp))
      (hE.isUnit_sign or q).ne_zero) h5
    exact Units.ext (by exact_mod_cast h6)
  · obtain ⟨r₁, hr₁, h⟩ := h3 hρ hκ' (n₀ := fun q => σ σ₀ x * (if 0 < discMeans (fun h => C h.1)
        (u x y _ q) 0 (Prod.map Weight.velocity id (k₀ q)) then -1 else 1) * q.sign or *
          e (y' x y _ q, i + jq x y _ q) * e (x' x, i)) (fun q left right path s₀ t₀ h hs₀ ht₀ => by
        obtain ⟨⟨γ, hγ, rfl⟩, hrig⟩ := h
        exact hsign q ρ hρ σ₀ e he (k₀ q) (hk₀ q) (hk₀' q) γ hγ left right hrig s₀ t₀ hs₀ ht₀)
      (e3 Δ hΔ x i (hxy'.le.trans hya)) fun q => (e2 q Δ hΔ).imp fun N₂ hN₂ q₀ p hp hq₀ hpt =>
        fun L h0 h1 h2 h3 h4 => hN₂ hp hq₀ hpt L h0 h1 h2 h3 fun τ => mem_iInter.1 (h4 τ) q
    refine ⟨r₁, hr₁, (congrArg (Q.opposite.HasCurveSum r _ _ _ _ _ _ _) (funext fun q => ?_)).mpr h⟩
    rw [hij]
    split_ifs <;> push_cast <;> ring

end SeibergWitten.HeegaardPlug
