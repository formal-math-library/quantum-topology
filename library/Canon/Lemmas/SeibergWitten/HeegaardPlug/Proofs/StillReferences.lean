/-
The monopoles near a generator for two fields that lead its lines to the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineMaps
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PageDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RankedLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniqueMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentReferences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceDegrees

/-!
# Monopoles near a generator for two static fields

Two static fields lead the lines of a generator of a Heegaard diagram to the handles of a plug, but
the lines may turn about the curves of the diagram more often for one of them. For large multiples
of both fields there is one monopole near the generator. We show for all fine fields that these
monopoles have the same degrees if they have the same phases.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_exists_isReference_still`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **A level** above those of finitely many generators, with no labels near it. -/
private theorem exists_level {J : Type*} [Finite J] {A : J → ℝ} {L : ℝ} (hA : ∀ j, A j < L) :
    ∃ a η : ℝ, 0 < η ∧ 2 * η ≤ 1 ∧ a + 5 * η ≤ L ∧ (∀ j, A j ≤ a) ∧
      (∀ l : J × ℕ, A l.1 + l.2 ≤ a → A l.1 + l.2 + 10 * η ≤ a ∧
        ∀ l' : J × ℕ, A l'.1 + l'.2 < A l.1 + l.2 + 10 * η → A l'.1 + l'.2 ≤ A l.1 + l.2) ∧
      ∀ l : J × ℕ, A l.1 + l.2 ≤ a ∨ a + 4 * η < A l.1 + l.2 := by
  obtain ⟨b, hbL, hb⟩ : ∃ b < L, ∀ j, A j ≤ b :=
    (eventually_mem_nhdsWithin.and (eventually_all.2 fun j =>
      mem_of_superset (Ioo_mem_nhdsLT (hA j)) fun _ h => h.1.le)).exists
  obtain ⟨a, ha, hba, haL⟩ := ((countable_range fun l : J × ℕ => A l.1 + l.2).dense_compl
    ℝ).exists_between hbL
  obtain ⟨γ, hγ, h⟩ := exists_gap A fun x i h => ha ⟨(x, i), h⟩
  have h1 : min (γ / 20) (1 / 2) ≤ γ / 20 := min_le_left _ _
  have h2 : min (γ / 20) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  refine ⟨a - γ / 2, min (γ / 20) (1 / 2), by positivity, by linarith, by linarith,
    fun j => ?_, fun l hl => ?_, fun l => ?_⟩
  · have := (h (j, 0) (by simpa using (hb j).trans hba.le)).1
    simp only [CharP.cast_eq_zero, add_zero] at this
    linarith
  · obtain ⟨h3, h4⟩ := h l (by linarith)
    exact ⟨by linarith, fun l' hl' => h4 l' (by linarith)⟩
  · obtain h3 | h3 := le_or_gt (A l.1 + l.2) a
    · exact .inl (by linarith [(h l h3).1])
    · exact .inr (by linarith)

/-- References for one of several generators. -/
private theorem PlugField.isReference_unit {M : Type} {S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε r : ℝ}
    {F : PlugField o ι a b c thin T L} {Q : DataPath M} {J : Type*}
    {y : J → SymmetricProductSpace S g} (hy : Function.Injective y) {v : J → M → Fin 3 → ℝ} {j : J}
    {k : ℕ} {z : MonopoleFloer.Field M} {i : ℤ} :
    F.IsReference Q (fun _ : Unit => y j) (fun _ => v j) ε r (y j, k) z i ↔
      F.IsReference Q y v ε r (y j, k) z i := by
  refine ⟨fun ⟨hk, _, _, h⟩ => ⟨hk, j, rfl, h⟩, fun ⟨hk, j', hj, h⟩ => ?_⟩
  obtain rfl := hy hj
  exact ⟨hk, (), rfl, h⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hL : ∀ x : E.spinGenerators s, (F 0).action x.1.1 < L) (hLT : L ≤ T)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
include hE hD hz hF hcl ht hv hwind hshort hL hLT hm hm1 hw hA

/-- **References for two static fields** have the same degrees if they have the same phases. -/
theorem exists_holds_exists_isReference_still : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ (x : E.spinGenerators s) (x' x'' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (x' j) ∈ SymmetricProductSpace.points x.1.1) →
    (∀ j, P j (x'' j) ∈ SymmetricProductSpace.points x.1.1) →
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ (G G' G₀ : ExactField (-o)) Q,
      N.IsStill η x' G → N.IsStill η x'' G' → G₀.frame = N.frame → G₀.form = (F n).form →
      IsFieldPath Q G₀ → N.IsFitting Q.direction → Q.direction = m →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ v v' : E.spinGenerators s → Y → Fin 3 → ℝ, v x = G.field → v' x = G'.field →
      ∀ᶠ r in atTop, ∀ k z i,
        (F n).IsReference Q (fun x : E.spinGenerators s => x.1.1) v' ε₁ r (x.1.1, k) z i →
        ∃ z', (F n).IsReference Q (fun x : E.spinGenerators s => x.1.1) v ε₁ r (x.1.1, k) z' i ∧
          (F n).phaseClass m K z z' = 1 := by
  have := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hinj : Function.Injective fun x : E.spinGenerators s => x.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  have hxT (x : E.spinGenerators s) :
      x.1.1 ∈ (torus fun j => range (E.upper j)) ∩ torus fun j => range (E.lower j) :=
    ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨a, η₀, hη₀, hη1, haL, ha, hgap, hgap'⟩ := exists_level hL
  set C := 5 * Real.pi * (|a| + 4) + 1
  obtain ⟨e₁, he₁, h1⟩ := exists_holds_exists_monopole_of_isStill (s := s) hE hD hz hF hcl ht hv
    hwind hm hm1 hw hA
  obtain ⟨e₂, he₂, h2⟩ := hA.exists_holds_isClusterLabelling (s := s) hF hD hz (hcl 0) ht hv hw hm
    hm1 hLT
  obtain ⟨rank, e₃, he₃, h3⟩ := hA.exists_holds_exists_keepsLabels (s := s) hF hD hz hshort ht hv hw
    hm hm1 (a := a) (by linarith)
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃),
    fun ε₁ hε₁ hfine K hK hK1 hK2 hlog x x' x'' hx' hx'' => ?_⟩
  simp only [lt_min_iff] at hε₁
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have hall {y} (hy : ∀ j, P j (y j) ∈ SymmetricProductSpace.points x.1.1) :=
    ((h1 ε₁ hε₁.1 hfine x y hy).and (h2 ε₁ hε₁.2.1 hfine K hK hK1 hK2 η₀ hη₀ (by linarith) a
      (by linarith) (fun x k => (hgap' (x, k)).imp_right (by intro h; linarith)) x.1.1 (hxT x) y
        hy)).and ((h3 ε₁ hε₁.2.2 hfine K hK hK1 hK2 C x.1.1 (hxT x) y hy).and
      (holds_exists_isReference_still hE hD hz hF hcl ht hv hwind hm hm1 hw hA hfine hK.isCompact
        hK1 hK2 x hy))
  refine (((hall hx').and (hall hx'')).and (.of_eventually
    (Q := fun {n _ _ _ _} _ _ => (F n).IsThin)
      ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn))).mono ?_
  rintro n _ _ _ _ η N - ⟨⟨⟨⟨h1, h2⟩, h3, hstep⟩, ⟨h1', h2'⟩, h3', hstep'⟩, hthin⟩ G G' G₀ Q hG hG'
    hfr hfo hQ hfit rfl hs v v' hv hv'
  have hfine' := (hF.isFine_iff n).2 hfine
  obtain ⟨X, β, hX, hXf, hβ, -, h2⟩ := h2 G G₀ Q hG hfr hfo hQ rfl hs
  obtain ⟨X', β', hX', hXf', hβ', -, h2'⟩ := h2' G' G₀ Q hG' hfr hfo hQ rfl hs
  have hend {Z : ℝ → ExactField (-o)} {G : ExactField (-o)} (hZ : ∀ t, (Z t).frame = N.frame ∧
      (Z t).field = G₀.field + t • (G.field - G₀.field)) :
      IsFieldPath Q (Z 0) ∧ (Z 0).field = G₀.field ∧ (Z 1).field = G.field := by
    have h0 : (Z 0).field = G₀.field := by rw [(hZ 0).2, zero_smul, add_zero]
    exact ⟨⟨fun t => (hQ.frame_eq t).trans (hfr.trans (hZ 0).1.symm),
      fun t y => h0 ▸ hQ.form_eq t y⟩, h0, by rw [(hZ 1).2, one_smul, add_sub_cancel]⟩
  obtain ⟨hQX, hX0, hX1⟩ := hend hXf
  obtain ⟨hQX', hX0', hX1'⟩ := hend hXf'
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hβ
  obtain ⟨B', hB'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hβ'
  have hact := hF.action_eq n
  have hT : 0 < T := by linarith [hD.lt]
  filter_upwards [h1 G G₀ Q hG hfr hfo hQ hfit rfl hs, h1' G' G₀ Q hG' hfr hfo hQ hfit rfl hs,
    h2 C, h2' C, h3 G G₀ Q hG hfr hfo hQ rfl Empty.elim Empty.elim,
    h3' G' G₀ Q hG' hfr hfo hQ rfl Empty.elim Empty.elim,
    hstep G G₀ Q v hG hv hfr hQ hfit rfl hs, hstep' G' G₀ Q v' hG' hv' hfr hQ hfit rfl hs,
    hX.eventually_sub_eq (F := F n) (K := K) (x₀ := (Empty.elim : Empty → E.SymProduct))
      (v₀ := Empty.elim) hm1 hthin hfine' hK1 hK2 hinj hxT hX' hQX hQX' (hX0'.trans hX0.symm)
      (hv.trans hX1.symm) (hv'.trans hX1'.symm) (c₀ := a) (k := 0) (by simpa [hact] using ha x)
      (γ := 10 * η₀) (by positivity) (by simpa only [hact] using hgap) le_rfl hη1 le_rfl (max B B')]
    with r h1 h1' h2 h2' h3 h3' hstep hstep' hsub k z i hz
  have h4 : ∀ u ∈ ({v x, v' x} : Set (Y → Fin 3 → ℝ)), ∀ k : ℕ, k < T →
      ∃ z ∈ (F n).labelSet Q.direction ε₁ r x.1.1 k,
        (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • u, 0)) h).IsNondegenerate z) ∧
          ∀ z' ∈ (F n).labelSet Q.direction ε₁ r x.1.1 k, IsStationary
            (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
              (fun _ => (r • u, 0)) z' → ∃ γ ∈ gaugeGroup Y, gaugeField
                (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ z = z' := by
    rintro _ (rfl | rfl)
    · rwa [hv]
    · rwa [hv']
  have hunit {u : E.spinGenerators s → Y → Fin 3 → ℝ} {k z i} :=
    PlugField.isReference_unit (F := F n) (Q := Q) (ε := ε₁) (r := r) hinj (v := u) (j := x)
      (k := k) (z := z) (i := i)
  -- the numbers of the pairs
  have h0 (D)
      (hD' : (F n).HasLabelDegrees Q (Empty.elim : Empty → E.SymProduct) Empty.elim ε₁ r K D)
      {w i w' i'} (hw : (F n).IsReference Q (fun x : E.spinGenerators s => x.1.1) v' ε₁ r
        (x.1.1, 0) w i) (hw' : (F n).IsReference Q (fun x : E.spinGenerators s => x.1.1) v ε₁ r
          (x.1.1, 0) w' i') : D (x.1.1, 0) w - i = D (x.1.1, 0) w' - i' := by
    obtain ⟨k₀, h3⟩ := h3 D hD'
    obtain ⟨k₁, h3'⟩ := h3' D hD'
    have h6 := hD'.add fun q => max k₀ k₁ * rank q
    have h9 := hsub (fun u hu z hz z' hz' hs hs' => by
        obtain ⟨z₀, -, -, h⟩ := h4 u hu 0 (by simpa using hT)
        exact SliceDatum.exists_gaugeField_eq (D := Q.opposite.datum r) h hz hs hz' hs') _ h6 β β'
      (fun t ht => (hB t ht).trans (le_max_left _ _))
      (fun t ht => (hB' t ht).trans (le_max_right _ _))
      (by simpa only [(hXf _).2] using h2 h6 (h3 _ (le_max_left _ _)))
      (by simpa only [(hXf' _).2] using h2' h6 (h3' _ (le_max_right _ _))) w' i' w i hw' hw
    beta_reduce at h9
    linarith
  obtain ⟨z', hz', h5⟩ := hthin.exists_isReference (K := K) (y := fun _ : Unit => x.1.1)
    (v := fun _ => v x) (v' := fun _ => v' x) hm1 hfine' hK1 hK2 (fun _ => hxT x)
    (Function.injective_of_subsingleton _) hT
    (by
      rintro _ (rfl | rfl) -
      exacts [h4 _ (.inl rfl), h4 _ (.inr rfl)])
    (by
      rintro _ (rfl | rfl) - k hk
      · obtain ⟨z₀, z₁, i, h5, h6, h7⟩ := hstep k hk
        exact ⟨z₀, z₁, i, hunit.2 h5, hunit.2 h6, h7⟩
      · obtain ⟨z₀, z₁, i, h5, h6, h7⟩ := hstep' k hk
        exact ⟨z₀, z₁, i, hunit.2 h5, hunit.2 h6, h7⟩)
    (hthin.exists_hasLabelDegrees hK0 hm1 (fun γ hγ h _ _ hx hk =>
      (F n).hasDegree_gaugeField hK1 hlog hγ h hx hk) (fun x => x.elim) fun j => j.elim)
    (fun D hD' _ w i w' i' hw hw' => h0 D hD' (hunit.1 hw) (hunit.1 hw')) () k (hunit.2 hz)
  exact ⟨z', hunit.1 hz', h5⟩

end SeibergWitten.HeegaardPlug
