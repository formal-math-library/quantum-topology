/-
The differential near the generators of a diagram is a sum over the rigid discs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterDifferential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCounts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscVelocity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ClusterLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscCurveLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.SumOverCurves

/-!
# Sums over rigid discs

For large multiples of a fine field, the monopoles near the generators of a Heegaard diagram have
labels: a generator and a degree. We perturb the equations a little, near a field that leads the
lines of one generator to the handles. The solutions that end at this generator follow rigid discs,
and near each disc there is one region of them. So this part of the differential is a sum over the
rigid discs, of functionals that count the solutions in one region.

## Main result

* `SeibergWitten.HeegaardPlug.holdsForLabels_hasDiscSums`
-/

open Filter FloerAnalysis HeegaardFloer Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Labels

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ}
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {a : ℝ}
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {m : Y → Fin 3 → ℝ}

/-- **Finitely many properties of the labels** hold at once. -/
theorem HoldsForLabels.finite_forall {J : Type*} [Finite J]
    {Φ : J → (n : ℕ) → DataPath Y → ℝ → ExactField (-o) → (E.spinGenerators s → ExactField (-o)) →
      {N : ℕ} → (E.spinGenerators s × ℕ → ZMod N) →
      ((GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2) →
        Set (MonopoleFloer.Field Y)) → Prop}
    (h : ∀ j, HoldsForLabels F w A P ν ε δ a x' m (Φ j)) :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r G₀ G _ d lab => ∀ j, Φ j n Q r G₀ G d lab := by
  choose ε₀ hε₀ h using h
  obtain ⟨e, he, he0⟩ := ((eventually_all.2 fun j => (eventually_le_nhds (hε₀ j)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨e, he0, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ?_⟩
  choose η₀ hη₀ C h using fun j => h j ε₁ (hε₁.trans_le (he j)) hf K hK hK1 hK2 hK3
  obtain ⟨η₁, hη₁, hη0⟩ := ((eventually_all.2 fun j => (eventually_le_nhds (hη₀ j)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨C₁, hC₁⟩ := Finite.exists_le C
  refine ⟨η₁, hη0, C₁, (HoldsForFineFields.finite_forall h).mono fun {n _ _ _ _} η N _ h => ?_⟩
  intro G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb'
  filter_upwards [eventually_all.2 fun j => h j G G₀ Q hG hm hG₀ hs b hb N₀ hN₀ d b' hd hb',
    eventually_ge_atTop 0] with r h hr D hD _ hdeg hlab j
  exact h j D hD hdeg fun x => (hlab x).mono le_rfl (hη₁ j) (mul_le_mul_of_nonneg_right (hC₁ j) hr)

end Labels

section Diagram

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
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ}
  (hw : 0 < w) {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx

omit hpos in
/-- Pairs near the same generator have degrees of the same parity. -/
private theorem holdsForLabels_degree_ne {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    HoldsForLabels F w A P ν ε δ a x' m fun n _ _ _ _ _ _ lab =>
      ∀ l : Fin 2 → GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2,
        (l 0).label.1 = (l 1).label.1 → (l 0).degree = (l 1).degree + 1 →
          ∃ k, ∀ z ∈ lab (l k), ¬ IsSmoothField z := by
  obtain ⟨ε₃, hε₃, hleaf⟩ := exists_holds_isClusterLabelling (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx hm hm1
  refine ⟨ε₃, hε₃, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ⟨1, one_pos, 0,
    (hleaf ε₁ hε₁ hf K hK hK1 hK2 hK3 1 one_pos 0).mono ?_⟩⟩
  intro n d H' μ B η N hN h G G₀ Q hG hQ hG₀ hs b hb N₀ hN₀ d' b' hd' hb'
  obtain ⟨d₂, b₂, hd₂, -, h⟩ := h G G₀ Q hG hQ hG₀ hs b hb 2 (Q.datum 0).hasDegreePeriod_two
  filter_upwards [h] with r h Δ hΔ lab hdeg hlab l hl hld
  by_contra! h2
  have h3 (k) : ((l k).degree : ZMod 2) = d₂ (l k).label := by
    obtain ⟨z, hz, hzs⟩ := h2 k
    exact (h.2 Δ hΔ).1 _ z hz hzs
  have h4 (x k) : d₂ (x, k) = d₂ (x, 0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [hd₂, ih, show (2 : ZMod 2) = 0 from rfl, add_zero]
  have h5 := (h3 0).trans ((h4 _ _).trans (hl ▸ ((h3 1).trans (h4 _ _)).symm))
  rw [hld] at h5
  simp at h5

omit hpos in
/-- Near the field of a generator the perturbations cut off above the monopoles have labels. -/
private theorem holdsForLabels_exists_toChange_eq {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r _ G _ _ lab =>
      let B := Q.opposite.datum r
      ∀ (x : E.spinGenerators s) p (hp : ∀ k, IsTame B.isLocalFrameOn B.field (p k)),
        (∀ k, IsAdmissiblePerturbation B.isLocalFrameOn B.field (p k)) →
        B.TendsToForm p (r • (G x).field) → ∀ᶠ k in atTop, ∃ X : B.LabelledDatum lab a,
          X.toChange = B.lowChange (hp k) ((F n).reducibleValue (A n) / 4 * r ^ 2) := by
  obtain ⟨ε₀, hε₀, hlevel⟩ := exists_holds_exists_isLevelEnd (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx hm hm1
  have := AnalyticBridge.finite_generator E
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ⟨1, one_pos, 0,
    (HoldsForFineFields.finite_forall fun z =>
      hlevel ε₁ hε₁ hf K hK hK1 hK2 hK3 0 z (x' z) (hx' z)).mono ?_⟩⟩
  intro n d H' μ B η N hN h1 G G₀ Q hG hQ hG₀ hs b hb N₀ hN₀ d' b' hd' hb'
  have hi0 := (F n).reducibleValue_pos (A n)
  filter_upwards [eventually_all.2 fun z => h1 z G G₀ Q hG hQ hG₀ hs (G z) (hG.isStill z) _
    (div_pos hi0 (by norm_num : (0 : ℝ) < 8)), eventually_gt_atTop 0]
    with r e1 hr Δ hΔ lab hdeg hlab B x p hp hpa hpw
  obtain ⟨b₁, hb₁⟩ := e1 x Δ hΔ
  have hr2 : 0 < (F n).reducibleValue (A n) * r ^ 2 := by positivity
  have hξ := (G x).exactForm_smul (Q.opposite.isLocalFrameOn r) (fun k y => by
    rw [(hG.isStill x).frame_eq, ← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl) r
  obtain ⟨k, hk⟩ := exists_nat_gt (a - (F n).action x.1.1)
  exact hb₁.isClusterLabelling.exists_labelledDatum_lowChange ⟨le_rfl, zero_le_one⟩
    (fun hflat z hz => hb₁.value_mem (hb₁.isClusterLabelling.isTame 0) hflat hz) (l₀ := (x, k))
    (by linarith) (hξ ▸ hpw) hp hpa (α := (F n).reducibleValue (A n) / 4 * r ^ 2)
    ⟨by gcongr; norm_num, by gcongr; linarith⟩

/-- **The sums over rigid discs**, for one generator with a label and one height of the pairs. -/
private theorem holdsForLabels_isFunctionalSum {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {x y : E.spinGenerators s} (hxy : x ≠ y) (i j : ℕ) : HoldsForLabels F w A P ν ε δ a x' m
      fun n Q r _ G _ _ lab =>
      let B := Q.opposite.datum r
      let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
      act (x, i) < act (y, j) → act (y, j) ≤ a →
        ∀ p (hp : ∀ k, IsTame B.isLocalFrameOn B.field (p k)),
          (∀ k, IsAdmissiblePerturbation B.isLocalFrameOn B.field (p k)) →
          B.TendsToForm p (r • (G x).field) → ∀ᶠ k in atTop, ∀ X : B.LabelledDatum lab a,
            X.toChange = B.lowChange (hp k) ((F n).reducibleValue (A n) / 4 * r ^ 2) →
            ∀ t, X.label t = (x, i) → X.degree t = 0 → (∀ g, X.label g = (x, i) → g = t) →
              ∃ (_ : Fintype (RigidDisc y x (j - i))) (ε : RigidDisc y x (j - i) → ℤˣ)
                (ζ : RigidDisc y x (j - i) → (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ),
                IsFunctionalSum act X.label X.degree X.counted.differential (y, j) t ε ζ := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have : Finite (RigidDisc y x (j - i)) := hE.finite_rigidDisc y x (j - i)
  have := Fintype.ofFinite (RigidDisc y x (j - i))
  obtain ⟨u, hu, hinj, hall⟩ := RigidDisc.exists_isRigidDisc y x (j - i)
  obtain ⟨C, hC⟩ := exists_hasVacuumMeans hD hF m
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨δ₁, hδ₁, η₁, hη₁, hline⟩ := exists_forall_isRigidLine (s := s) hE hD hz hF ht hcl hshort
    hpos hwind hv hw hA hLT haL hx hx' hm hm1 hC (p := 4) (by norm_num) (by norm_num)
  obtain ⟨δ₂, hδ₂, η₂, hη₂, hcurve⟩ := exists_holds_exists_curveLine (s := s) hE hD hz hF ht hcl
    hshort hpos hwind hv hw hA hLT haL hx hx' hm hm1 hC (p := 4) (by norm_num) (by norm_num)
  have hδ := lt_min hδ₁ hδ₂
  have hη := lt_min hη₁ hη₂
  choose jq D H κ ℓ C₁ _ y' K₁ hj hclk hκ hℓ _ hy' _ hsurf using fun q =>
    exists_holds_exists_uniformSurface hE hD hz hF hcl hv hwind hw hA hx' (p := 4)
      (by norm_num) (by norm_num) (hu q).2 hδ hη
  have hne : x.1.1 ≠ y.1.1 := fun h => hxy (Subtype.ext (Subtype.ext h))
  choose k₀ hk₀ hk₀' hk₀0 using fun q => discMeans_ne_zero hne.symm (D q) (hclk q)
  have hc1 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hcb : Disjoint (c.symm '' closedBall 0 1) (Manifold3.circleSet E.lower) :=
    disjoint_iUnion_right.2 fun i => ((hD.disjoint_upper i).mono_right (image_mono hc1)).symm
  obtain ⟨hex, hder, hlim, hinj', hend⟩ := discMeans_curves (hc1.trans hD.closedBall_subset) hcb
    hne.symm y.1.2.1 x.1.2.1 (fun q => (hu q).2.choose) (fun q => (hu q).2.choose_spec.1) hinj
    (fun h => C h.1) k₀
  obtain ⟨K₀, r₀, hr₀, hsum⟩ := DataPath.exists_forall_isFunctionalSum
    (x := fun k => discMeans (fun h => C h.1) (.const _ (![(y, j), (x, i)] k).1.1.1) 0 ∘
      clockPlace k₀)
    (c := fun q τ => discMeans (fun h => C h.1) (u q) τ ∘ clockPlace k₀)
    (δ := placeVelocity c (RigidDisc y x (j - i))) (k := fun q => .inr (q, 0))
    hex (fun q k τ => hder q k τ) hlim hinj' (fun q τ => Fin.forall_fin_two.2 (hend q τ))
    fun q => hk₀0 q _
  choose ε₁ hε₁ _ hline using fun q => hline _ ⟨hδ, min_le_left _ _⟩ _ ⟨hη, min_le_left _ _⟩ x y
    (jq q) _ u (fun v => hj q ▸ (hu v).2) hinj (fun v hv => hall v (hj q ▸ hv)) q (D q) (H q)
    (hclk q) (κ q) (ℓ q) (C₁ q) (K₁ q) (y' q) (hκ q) (hℓ q) (hy' q)
  obtain ⟨ε₂, hε₂, D₁, D₂, hD₁, hcurve⟩ := hcurve _ ⟨hδ, min_le_right _ _⟩ _ ⟨hη, min_le_right _ _⟩
    (fun q => (hu q).2) hinj hall (fun q => (hj q).symm) D hclk hk₀ hk₀' C₁ K₁ hκ hℓ hy' K₀ hr₀
  obtain ⟨e, he, he0⟩ := ((eventually_all.2 fun q => (eventually_le_nhds (hε₁ q)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨min e ε₂, lt_min he0 hε₂, fun ε₀ hε₀ hf K hK hK1 hK2 hK3 => ⟨1, one_pos, 0, ?_⟩⟩
  obtain ⟨hε₀1, hε₀2⟩ := lt_min_iff.1 hε₀
  filter_upwards [hcurve ε₀ hε₀2 hf K hK hK1 hK2 hK3, eventually_all.2 fun q =>
    hline q ε₀ (hε₀1.trans_le (he q)) hf K hK hK1 hK2 hK3, self_mem_nhdsWithin]
    with ρ hcurve hline hρ
  filter_upwards [hcurve, eventually_all.2 hline, self_mem_nhdsWithin] with δ' hcurve hline hδ'
  obtain ⟨J, r₁, hJ, hcurve⟩ := hcurve
  choose _ _ _ hline using hline
  obtain ⟨V, hV, hsum⟩ := hsum J r₁ hJ
  refine ((((HoldsForFineFields.finite_forall fun q => (hsurf q).exists_scale).holdsInBalls hA hF hD
    ht hw hρ hδ').and (HoldsInBalls.finite_forall fun q => hline q _ univ_mem)).and
      (hcurve V hV _ univ_mem)).mono ?_
  clear hsurf hline hcurve
  intro n d H' μ B η N hN ⟨⟨hsurf, hline⟩, hcurve⟩ G G₀ Q hG hQ hG₀ hs b hb N₀ hN₀ d' b' hd' hb'
  by_cases hxy' : (F n).action x.1.1 + i < (F n).action y.1.1 + j
  swap
  · exact .of_forall fun r D hD hdeg hlab h => absurd h hxy'
  obtain hya | hya := lt_or_ge a ((F n).action y.1.1 + j)
  · exact .of_forall fun r D hD hdeg hlab _ h => absurd h hya.not_ge
  have hiq (q) : i + jq q = j := by
    have := hj q
    omega
  have hjT : (j : ℝ) < T := by linarith [hF.action_nonneg hD hv y.1 n]
  choose s' hsurf using hsurf
  choose hG₂ v hvs hv0 hv _ hR using fun q => hsurf q G G₀ Q hG hs
  choose G₂ hG₂ using hG₂
  choose R hRc hRs _ using fun q => hR q (G₂ q) (hG₂ q) i (by rwa [hiq q])
  choose x₁ x₂ z hz' using fun q => (hline q G G₀ Q hG hQ hG₀ hs (v q) (G₂ q) (hvs q) (hv0 q)
    (hQ ▸ hv q) (hG₂ q) i (R q) (hRc q) (hRs q) (by rwa [hiq q])).1
  obtain ⟨k, hk, hcurve⟩ := (hcurve G G₀ Q hG hQ hG₀ hs v G₂ hvs hv0 (fun q => hQ ▸ hv q) hG₂ R
    hRc hRs hxy' hya).2 x₁ x₂ z hz'
  have hfr (r : ℝ) (k p) : Q.opposite.frame r k p = -N.frame k p := by
    rw [← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  obtain ⟨C₀, hC₀, hsum⟩ := hsum Q.opposite fun t => by
    funext k p
    rw [hfr, hfr]
  filter_upwards [hcurve C₀] with r hcurve Δ hΔ lab hdeg hlab B act _ _ p hp hpa hpw
  obtain ⟨hr0, hE₂, hsh, hL, hl, hlines⟩ := hcurve Δ hΔ
  by_cases hl' : ∃ l : Fin 2 → GradedLabel act, (l 0).label = (y, j) ∧ (l 1).label = (x, i) ∧
      (l 0).degree = (l 1).degree + 1 ∧ ∀ i, ∃ x ∈ lab (l i), IsSmoothField x
  swap
  · have : IsEmpty (RigidDisc y x (j - i)) := ⟨fun q => hl' (hl ⟨q⟩)⟩
    refine .of_forall fun k X hX t ht ht0 ht1 => ⟨inferInstance, isEmptyElim, isEmptyElim,
      ⟨fun {g} hg hg0 => ?_, fun _ q => isEmptyElim q, fun _ q => isEmptyElim q,
        fun q => isEmptyElim q⟩⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact X.differential_apply_eq_zero hL hya (hxy'.le.trans hya) (fun l' h0 h1 h2 =>
      by_contra fun h3 => hl' ⟨l', h0, h1, h2, fun i => by_contra fun h4 =>
        h3 ⟨i, fun x hx hs => h4 ⟨x, hx, hs⟩⟩⟩) hg hg0 ht ht0
  obtain ⟨l, hl⟩ := hl'
  obtain ⟨hendx, hlines⟩ := hlines l hl
  obtain ⟨hl0, hl1, hld, hls⟩ := hl
  have hh : 0 < (F n).reducibleValue (A n) / 4 * r ^ 2 :=
    mul_pos (div_pos ((F n).reducibleValue_pos _) four_pos) (by positivity)
  have hξ := (G x).exactForm_smul (Q.opposite.isLocalFrameOn r)
    (fun k p => by rw [hfr, (hG.isStill x).frame_eq]) r
  refine (hsum (s := r) hsh hls (by rwa [hl0, hl1]) hld (hl0 ▸ hya) (by
      obtain ⟨k, hk⟩ := exists_nat_gt (a - (F n).action x.1.1)
      exact ⟨(x, k), by linarith⟩)
    (fun j => ⟨congrArg Prod.fst (clockPlace_placeVelocity k j),
      congrArg (fun h => (F n).pageField h.2) (clockPlace_placeVelocity k j),
      ((F n).contMDiff_indicator _).smul (F n).contMDiff⟩) (by positivity) le_rfl hr0
    (by positivity) hE₂ (by linarith) hendx (fun q => (hlines q).nonempty) hp hpa
    (hξ ▸ hpw)).mono fun k h X hX t ht ht0 ht1 => ?_
  obtain ⟨ε, ζ, h⟩ := h X hX t (ht.trans hl1.symm) ht0 fun g hg => ht1 g (hg.trans hl1)
  exact ⟨_, ε, ζ, hl0 ▸ h⟩

/-- **The differential is a sum over the rigid discs**, as far as it leads to one generator. -/
theorem holdsForLabels_hasDiscSums {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    HoldsForLabels F w A P ν ε δ a x' m fun n Q r _ G _ _ lab => ∀ x,
      HasDiscSums (A := fun x : E.spinGenerators s => (F n).action x.1.1) Q.opposite r x
        (r • (G x).field) lab a := by
  have h1 := holdsForLabels_exists_toChange_eq hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL
    hx hm hm1
  have h3 := holdsForLabels_degree_ne hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx hm
    hm1
  have := AnalyticBridge.finite_generator E
  refine ((h1.and h3).and (HoldsForLabels.finite_forall
    fun p : {p : E.spinGenerators s × E.spinGenerators s // p.1 ≠ p.2} × Fin (⌊a⌋₊ + 1) ×
      Fin (⌊a⌋₊ + 1) => holdsForLabels_isFunctionalSum hE hD hz hF ht hcl hshort hpos hwind hv hw hA
        hx' hLT haL hx hm hm1 p.1.2 p.2.1 p.2.2)).of_isClusterLabelling one_pos 0 ?_
  intro n Q r G₀ G N d lab hr hlab ⟨⟨h1, h3⟩, h2⟩ x q hq hqa
  have hL := (hlab x).choose_spec
  have hw : IsTame (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
      fun _ => (r • (G x).field, 0) := by
    have h := hL.isTame 1
    rwa [one_smul, add_sub_cancel] at h
  have hqt (k) : IsTame (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field (q k) := by
    obtain ⟨_, _, _, _, Z, e, -, hZ⟩ := hq
    rw [show q k = (fun _ => (r • (G x).field, 0)) + Z.map (e k) from funext (hZ k)]
    exact isTame_add (SliceDatum.contMDiff_field _) (SliceDatum.field_ne_zero _) hw (Z.isTame (e k))
  filter_upwards [h1 x q hqt hqa hq, eventually_all.2 fun p : {y // x ≠ y} × Fin (⌊a⌋₊ + 1) ×
    Fin (⌊a⌋₊ + 1) => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
      h2 ⟨⟨(x, p.1), p.1.2⟩, p.2⟩ h h' q hqt hqa hq] with k ⟨X, hX⟩ h5
  refine ⟨X, congrArg _ hX, fun i l t hil hla ht ht0 ht1 => ?_⟩
  have h6 (y : E.spinGenerators s) (j : ℕ) (h : (F n).action y.1.1 + j ≤ a) : j < ⌊a⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.le_floor (by linarith [hF.action_nonneg hD hv y.1 n]))
  by_cases hxl : x = l.1
  · have : IsEmpty (RigidDisc l.1 x (l.2 - i)) := by
      rw [← hxl]
      exact isEmpty_rigidDisc_self x _
    have := Fintype.ofIsEmpty (α := RigidDisc l.1 x (l.2 - i))
    refine ⟨this, isEmptyElim, isEmptyElim, ⟨fun {g} hg hg0 => ?_,
      fun _ q => isEmptyElim q, fun _ q => isEmptyElim q, fun q => isEmptyElim q⟩⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact X.differential_apply_eq_zero hL.isLabelling hla (hil.le.trans hla) (fun l' h0 h1 =>
      h3 l' (by rw [h0, h1, hxl])) hg hg0 ht ht0
  · exact h5 ⟨⟨l.1, hxl⟩, ⟨i, h6 x i (hil.le.trans hla)⟩, ⟨l.2, h6 l.1 l.2 hla⟩⟩ hil hla X hX _ ht
      ht0 ht1

end Diagram

end SeibergWitten.HeegaardPlug
