/-
The labels of the slices of a path near a generator of a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.FlatTuples
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePhase
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Labels of slices

A path of pairs is near a generator of the Floer complex of a Heegaard diagram if its slices have
the label of this generator, and conversely if the part `α` is not too small off the zeros.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsThin.isNearLabel_of_hasLabel`
* `SeibergWitten.HeegaardPlug.PlugField.IsThin.hasLabel_of_isNearLabel`
-/

open Complex EmbeddedContact Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField (alphaPart alphaPath)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε s s' : ℝ}
  {F : PlugField o ι a b c thin T L} {P P' : PathSequence o} {y : SymmetricProductSpace S g}
  {k m n : ℕ}

omit [RiemannSurface S] in
/-- **Near the screen** a field with thin handles has length one. -/
theorem PlugField.IsThin.eventually_dotProduct_self (hF : F.IsThin) (hT : 6 < T) :
    ∀ᶠ z in 𝓝ˢ F.screen, F.field z ⬝ᵥ F.field z = 1 := by
  refine eventually_nhdsSet_iff_forall.2 fun z hz => ?_
  have h1 (h : z ∉ F.handles) : ∀ᶠ z in 𝓝 z, F.field z ⬝ᵥ F.field z = 1 := by
    filter_upwards [F.isClosed_handles.isOpen_compl.mem_nhds h] with z hz
    exact F.dotProduct_self z hz
  have h2 (p : ℝ × ℂ) (hp : ‖p.2‖ < F.short.radius) (hz : z = F.short p) :
      ∀ᶠ z in 𝓝 z, F.field z ⬝ᵥ F.field z = 1 := by
    rw [hz, ← (F.short.isLocalDiffeomorphAt F.isFrame hp).map_nhds_eq', eventually_map]
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    simp [F.field_short q hq, dotProduct, Fin.sum_univ_three]
  have h3 (h0 : F.winding z = 0) : ∀ᶠ z in 𝓝 z, F.field z ⬝ᵥ F.field z = 1 := by
    obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff z).1 h0
    exact h2 (t, 0) (by simpa using F.short.radius_pos) ht
  rcases hz with (hz | hz) | ⟨p, hp : ‖p.2‖ ≤ _, rfl⟩
  · by_cases h0 : F.winding z = 0
    · exact h3 h0
    obtain ⟨q, hq, hqt, rfl⟩ := F.exists_page_eq hT (by norm_num) (by norm_num) hz h0
    exact h1 (hF q.1 (fun h4 => (F.page_source ▸ hq).1 h4) q.2 hqt)
  · by_cases h0 : F.winding z = 0
    · exact h3 h0
    obtain ⟨q, hq, hqt, rfl⟩ := F.exists_back_eq hT (by norm_num) (by linarith) hz h0
    refine h1 fun h4 => ?_
    obtain ⟨t, ht, h5⟩ := F.winding_handles _ h4
    rw [F.winding_back _ hq, ← zero_add (t * I : ℂ), ← ofReal_zero] at h5
    have h6 := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨?_, ?_⟩) h5
    all_goals linarith [hqt.1, hqt.2, ht.1, ht.2]
  · exact h2 p (hp.trans_lt (by linarith [F.short.radius_pos])) rfl

omit [RiemannSurface S] in
private theorem alphaPath_eq (h : P.field n = F.toExactField) (t : ℝ) (z : M) :
    alphaPath (P.field n).isFrame (fun z => (P.field n).vector (P.direction z) z)
      (P.field n).field (P.path n) t z =
        alphaPart (F.field z) (P.direction z) ((P.path n t).2 z) := by
  rw [alphaPath, P.direction_eq, h]

omit [RiemannSurface S] in
/-- The points where the spinors for the field of a plug are small. -/
theorem mem_smallSet_iff (h : P.field n = F.toExactField) (t : ℝ) (z : M) :
    (t, z) ∈ P.smallSet n ↔
      ‖alphaPart (F.field z) (P.direction z) ((P.path n t).2 z)‖ ^ 2 < 3 / 4 := by
  rw [← alphaPath_eq h]
  rfl

/-- The generator near which a path lies depends on the zeros of its slices and on one slice. -/
private theorem IsNearLabel.of_eq (h : IsNearLabel P F ε y k n s) (hF : F.IsThin)
    (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε)
    (hy : ∀ p ∈ points y, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)
    (hPF : P.field n = F.toExactField) (hPF' : P'.field m = F.toExactField)
    (hd : P'.direction = P.direction) (hP : MonopoleFloer.IsSmoothFamily (P.path n))
    (hP' : MonopoleFloer.IsSmoothFamily (P'.path m))
    (h0 : ∀ t, |t - s'| ≤ 1 → ∀ z ∈ F.screen, ε ≤ ‖F.winding z‖ →
      (∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t' ∈ Ioo 1 2, z ≠ F.page (q, t')) →
        (t, z) ∉ P'.smallSet m)
    (hs : ∀ z, (P'.path m s').2 z = (P.path n s).2 z) : IsNearLabel P' F ε y k m s' := by
  obtain ⟨U, hU, hFU, hU1⟩ :=
    eventually_nhdsSet_iff_exists.1 (hF.eventually_dotProduct_self hD.lt)
  have hdisc {E : ℂ → M} (hE : F.IsLabelDisc ε y E) :
      ∫ ζ in ball 0 1, discDensity (P'.form m) (fun ζ => (s', E ζ)) ζ =
        ∫ ζ in ball 0 1, discDensity (P.form n) (fun ζ => (s, E ζ)) ζ := by
    refine (P.isWindingForm n).integral_discDensity_eq (P.contMDiff_direction_field n)
      (P.direction_field_self n) (P'.contMDiff_direction_field m) (P'.direction_field_self m)
      (P.field n).contMDiff (P'.field m).contMDiff hP hP' (P'.isWindingForm m)
      (hE.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball hU)
      (fun ζ hζ => ⟨closedBall_subset_ball (by norm_num) hζ,
        hFU (hE.mem_screen ζ (mem_closedBall_zero_iff.1 hζ))⟩)
      (hE.contMDiffOn.mono inter_subset_left) (fun ζ hζ => ?_) fun ζ hζ => ?_
    · rw [P.direction_eq, P'.direction_eq, hd, hPF, hPF']
      exact ⟨hU1 _ hζ.2, rfl, rfl⟩
    · have h2 := h.notMem s (by simp) _ (hE.mem_screen ζ hζ.le) (hE.le_norm_winding ζ hζ)
        (hE.ne_page_of_mem ζ hζ)
      rw [mem_smallSet_iff hPF, not_lt] at h2
      rw [alphaPath_eq hPF, alphaPath_eq hPF', hd, hs, sub_self, norm_zero]
      exact ⟨h2, h2, by_contra fun h3 => by nlinarith [norm_nonneg (alphaPart (F.field (E ζ))
        (P.direction (E ζ)) ((P.path n s).2 (E ζ)))]⟩
  exact ⟨h0, fun p hp => (hdisc (hε.isLabelDisc_page hy hp)).trans (h.integral_page p hp),
    (hdisc (hε.isLabelDisc_short hy hD)).trans h.integral_short⟩

variable [T2Space M] [CompactSpace M]

/-- Constant paths form a sequence. -/
theorem PathSequence.exists_const (G : ExactField o) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ z, d z ⬝ᵥ d z = 1)
    {x : MonopoleFloer.Field M} (hx : MonopoleFloer.IsSmoothFamily fun _ : ℝ => x) :
    ∃ P : PathSequence o, P.field 0 = G ∧ P.direction = d ∧ P.path 0 = fun _ => x := by
  have h1 : SeibergWitten.direction G.isFrame (fun z => G.vector (d z) z) = d :=
    funext fun z => direction_sum_smul _ <| by simpa only [dotProduct, ← sq] using hd1 z
  obtain ⟨τ, hτ⟩ := LargeField.exists_isWindingForm (he := G.isFrame) (h1.symm ▸ hd)
    (fun z => by rw [h1, hd1]) G.contMDiff hx
  exact ⟨⟨fun _ => G, d, fun i => i, fun _ _ => x, fun _ => τ, hd, hd1,
    tendsto_natCast_atTop_atTop, fun _ => hτ⟩, rfl, rfl, rfl⟩

omit [RiemannSurface S] in
/-- **The generator of a pair is unique**, and near pairs have the same generator. -/
theorem PlugField.HasLabel.eq (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε)
    (hF : ∀ p ≠ c.symm 0, ∀ᶠ z in 𝓝 (F.page (p, 3 / 2)), F.field z ⬝ᵥ F.field z = 1)
    {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ z, d z ⬝ᵥ d z = 1)
    {x x' : MonopoleFloer.Field M} (hx : MonopoleFloer.IsSmoothFamily fun _ : ℝ => x)
    {y y' : SymmetricProductSpace S g} {k k' : ℕ}
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hy' : y' ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hxy : F.HasLabel d ε y k x) (hxy' : F.HasLabel d ε y' k' x')
    (h : ∀ z, ‖x.2 z - x'.2 z‖ ≤ 1 / 16) : y = y' ∧ k = k' := by
  obtain ⟨P, hP, hPd, hPx⟩ := PathSequence.exists_const F.toExactField hd hd1 hx
  have hPs : MonopoleFloer.IsSmoothFamily (P.path 0) := hPx ▸ hx
  refine (hxy P 0 0 hP hPd hPs fun t _ z => by simp [hPx]).eq hD hε (fun p hp w hw => ?_) hy hy'
    (hxy' P 0 0 hP hPd hPs fun t _ z => hPx ▸ h z)
  refine (P.isWindingForm 0).eq_zero_of_eventually (P.contMDiff_direction_field 0)
    (P.direction_field_self 0) (P.field 0).contMDiff hPs ?_
  rw [hP]
  exact hF _ fun h0 => hε.notMem_basepoint hp (mem_image_of_mem _ (closedBall_subset_ball
    (by linarith [hε.pos]) hw)) ⟨0, by simp, h0.symm⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
private theorem isSmoothFamily_slice {z : ℝ → MonopoleFloer.Field M}
    (hz : MonopoleFloer.IsSmoothFamily z) (t : ℝ) : MonopoleFloer.IsSmoothFamily fun _ : ℝ => z t :=
  ⟨hz.1.comp (contMDiff_const.prodMk contMDiff_snd),
    hz.2.comp (contMDiff_const.prodMk contMDiff_snd)⟩

/-- **A path is near a generator** if its slices are near pairs with this label. -/
theorem PlugField.IsThin.isNearLabel_of_hasLabel (hF : F.IsThin) (hD : IsPlugDiagram a b c T)
    (hε : F.IsFine ε) (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hPF : P.field m = F.toExactField) (hP : MonopoleFloer.IsSmoothFamily (P.path m))
    (h : ∀ t, |t - s| ≤ 1 → ∃ x, MonopoleFloer.IsSmoothField x ∧
      F.HasLabel P.direction ε y k x ∧ ∀ z, ‖(P.path m t).2 z - x.2 z‖ ≤ 1 / 16) :
    IsNearLabel P F ε y k m s := by
  have hyc (p : S) (hp : p ∈ points y) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
    ⟨mem_circleSet_of_mem_torus hy.1 hp, mem_circleSet_of_mem_torus hy.2 hp⟩
  have key (t : ℝ) (ht : |t - s| ≤ 1) : ∃ Q : PathSequence o, Q.field 0 = F.toExactField ∧
      Q.direction = P.direction ∧ (Q.path 0 = fun _ => P.path m t) ∧ IsNearLabel Q F ε y k 0 0 := by
    obtain ⟨Q, hQ, hQd, hQp⟩ := PathSequence.exists_const F.toExactField P.contMDiff_direction
      P.direction_self (isSmoothFamily_slice hP t)
    obtain ⟨x, -, hx, hxt⟩ := h t ht
    exact ⟨Q, hQ, hQd, hQp, hx Q 0 0 hQ hQd (hQp ▸ isSmoothFamily_slice hP t)
      fun _ _ z => hQp ▸ hxt z⟩
  obtain ⟨Q, hQ, hQd, hQp, hQn⟩ := key s (by simp)
  refine hQn.of_eq hF hD hε hyc hQ hPF hQd.symm (hQp ▸ isSmoothFamily_slice hP s) hP
    (fun t ht z hz h1 h2 h3 => ?_) fun z => by rw [hQp]
  obtain ⟨Q', hQ', hQd', hQp', hQn'⟩ := key t ht
  refine hQn'.notMem 0 (by simp) z hz h1 h2 ((mem_smallSet_iff hQ' 0 z).2 ?_)
  rw [hQd', hQp']
  exact (mem_smallSet_iff hPF t z).1 h3

/-- **A slice has the label of a generator** if the path is near it, and the part `α` is not too
small off the lines of its points. -/
theorem PlugField.IsThin.hasLabel_of_isNearLabel (hF : F.IsThin) (hD : IsPlugDiagram a b c T)
    (hε : F.IsFine ε) (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hPF : P.field m = F.toExactField) (hP : MonopoleFloer.IsSmoothFamily (P.path m))
    (h : IsNearLabel P F ε y k m s) (hα : ∀ z ∈ F.screen, ε ≤ ‖F.winding z‖ →
      (∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t ∈ Ioo 1 2, z ≠ F.page (q, t)) →
        7 / 8 ≤ ‖alphaPart (F.field z) (P.direction z) ((P.path m s).2 z)‖ ^ 2) :
    F.HasLabel P.direction ε y k (P.path m s) := by
  have hyc (p : S) (hp : p ∈ points y) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
    ⟨mem_circleSet_of_mem_torus hy.1 hp, mem_circleSet_of_mem_torus hy.2 hp⟩
  obtain ⟨Q, hQ, hQd, hQp⟩ := PathSequence.exists_const F.toExactField P.contMDiff_direction
    P.direction_self (isSmoothFamily_slice hP s)
  have hQs := hQp ▸ isSmoothFamily_slice hP s
  have hQn : IsNearLabel Q F ε y k 0 0 := by
    refine h.of_eq hF hD hε hyc hPF hQ hQd hP hQs (fun t ht z hz h1 h2 h3 => ?_)
      fun z => by rw [hQp]
    have h4 := (mem_smallSet_iff hQ t z).1 h3
    rw [hQd, hQp] at h4
    linarith [hα z hz h1 h2]
  intro P' m' s' hP' hd' hPs' hs'
  refine hQn.of_norm_sub_le hD hε hyc ?_ (hd'.trans hQd.symm) hQs hPs' (fun t ht z hz h1 h2 => ?_)
    fun t ht z hz => ?_
  · filter_upwards [hF.eventually_dotProduct_self hD.lt] with z hz
    rw [hP', hQ]
    exact ⟨fun _ => rfl, rfl, hz⟩
  · rw [alphaPath_eq hQ, hQd, hQp]
    exact hα z hz h1 h2
  · rw [hQp]
    exact hs' _ (by simpa using ht) z

end SeibergWitten.HeegaardPlug
