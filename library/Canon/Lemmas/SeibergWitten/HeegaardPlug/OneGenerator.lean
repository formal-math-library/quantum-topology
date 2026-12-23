/-
One generator of the complex for each label near a static field of a plug.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod
import Canon.Lemmas.MonopoleFloer.Lines.OneMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallingDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentValues

/-!
# One generator for each label

For large multiples of some fields of a plug there is one monopole near each generator `[y, k]`, up
to gauge transformations. Then the complexes of near perturbations have one generator for each of
these labels.

## Main result

* `SeibergWitten.HeegaardPlug.IsMildSegment.eventually_exists_criticalClass`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

/-- If a monopole has gauge transforms of low degree, the generator near it is in the complex in low
degrees. -/
private theorem FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_existsUnique
    {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ}
    {κ a η E t : ℝ} {b : ℝ → ℝ} {m : GradedLabel A} {x : MonopoleFloer.Field D.Slice}
    {c : D.Slice → Fin 3 → ℝ}
    (h : D.IsClusterLabelling lab w κ b a η E) (hc : D.perturbation = fun _ => (c, 0))
    (ht : t ∈ Icc 0 1) {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : ∀ i, IsTame D.isLocalFrameOn D.field (q i)) (hqw : D.TendsToForm q (w t))
    (hx : (D.perturb (h.isTame t)).IsNondegenerate x) (hxm : x ∈ lab m)
    (hk : D.HasDegree x m.degree)
    (hu : ∀ y, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → ∀ l, y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x = y)
    {a' : ℝ} (ha : A m.label ≤ a') {n : ℤ} (hn : ∃ g ∈ gaugeGroup D.Slice, ∃ k ≤ n,
      D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) k) :
    ∀ᶠ i in atTop, ∀ l deg, ((D.perturb (hq i)).upTo n).HasClusters lab a' l deg →
      ∃ y, l y = m.label ∧ deg y = 0 ∧ ∀ z, l z = m.label → z = y := by
  obtain ⟨g, hg, i, hi, hgi⟩ := hn
  have hu0 := D.field_ne_zero
  refine h.eventually_exists_forall_eq hc ht hq hqw (m := ⟨m.label, i⟩)
    ⟨hx.1.gaugeField (h.isTame t) hu0 (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
      D.contMDiff_field hu0) hg, ?_⟩ ?_ hgi (fun y hy l hl hlm => ?_) ha hi
  · change MonopoleFloer.IsNondegenerate _ _ _ (blowUp D.frame _)
    rw [blowUp_gaugeField hu0 hg]
    exact hx.2.gauge D.contMDiff_field hu0 (h.isTame t) hg
  · simpa using h.gaugeField_mem hg hxm hx.1.smooth hk hgi
  · obtain ⟨g', hg', rfl⟩ := hu y hy l hl hlm
    refine ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hg', ?_⟩
    rw [← gaugeField_gaugeField hu0 hg' (inv_mem_gaugeGroup hg), gaugeField_inv_gaugeField hu0 hg]

namespace SeibergWitten.HeegaardPlug.IsMildSegment

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {G : ℝ → ExactField o} (hG : IsMildSegment G) {Q : DataPath M}
  (hQ : IsFieldPath Q (G 0)) (hd : ∀ y, Q.direction y ⬝ᵥ Q.direction y = 1)
include hG hQ hd

/-- Stationary pairs with labels have gauge transforms of low degree. -/
private theorem eventually_exists_hasDegree {Λ : Type*} {A : Λ → ℝ} (a B η : ℝ) : ∀ᶠ r in atTop,
    ∀ (lab : GradedLabel A → Set (MonopoleFloer.Field M)) (b : ℝ → ℝ) (C : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, |b t| ≤ B) → (Q.opposite.datum r).IsClusterLabelling lab
        (fun t => r • (G t).field) (Real.pi * r)⁻¹ b a η C → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
        IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
          (fun _ => (r • (G t).field, 0)) x → ∀ m, x ∈ lab m → A m.label ≤ a →
          ∃ g ∈ gaugeGroup M, ∃ k ≤ ⌊r⌋, (Q.opposite.datum r).HasDegree
            (gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field g x) k := by
  filter_upwards [hG.eventually_abs_degree_le Q.contMDiff_direction hd
    (Real.pi * (|a| + |η| + B)) one_pos,
    eventually_gt_atTop 0] with r h2 hr lab b C hb h t ht x hx m hm hma
  let D := Q.opposite.datum r
  by_cases hf : HasFlatConnection (Q.opposite.isLocalFrameOn r) (Q.opposite.datum r).field
  · have hT := SliceDatum.zeroPart_mem_symmOps (D := D) hx.smooth
    obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow hT
    have hTx : ‖D.zeroPart x - D.zeroPart x‖ ≤ 1 := by
      rw [sub_self, ContinuousLinearMap.opNorm_zero]
      exact zero_le_one
    have h5 := (abs_le.1 (h.abs_level_sub_le ht hx hT hTx hk hm)).2
    have h6 : (D.perturb (h.isTame t)).value x k ≤ Real.pi * (|a| + |η| + B) * r := by
      have h7 : (Real.pi * r)⁻¹ * (D.perturb (h.isTame t)).value x k ≤ |a| + |η| + B := by
        linarith [le_abs_self a, le_abs_self η, (abs_le.1 (hb t ht)).1]
      rw [inv_mul_le_iff₀ (by positivity)] at h7
      linarith
    refine ⟨_, const_mem_gaugeGroup norm_one, k, Int.le_floor.2 ?_,
      (gaugeField_one (x := x)).symm ▸ hk⟩
    linarith [le_abs_self (k : ℝ), (h2 t ht Q.opposite r (hG.frame_opposite hQ r t) rfl hf
      (h.isTame t) x hx _ hT hTx k hk h6).1]
  · exact SliceDatum.mem_allowed_upTo (D := D) hf hx.smooth _

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε : ℝ}
  {F : PlugField o ι a b c thin T L} {J : Type*} {y : J → SymmetricProductSpace S g}
  {v : J → M → Fin 3 → ℝ}

/-- **One generator for each label**, near a field with one monopole for each label. -/
theorem eventually_exists_criticalClass (hF : F.IsThin) (hε : F.IsFine ε) {K : Set S}
    (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    (hyT : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {j : J}
    (hj : v j = (G 1).field) {c₀ : ℝ} (hc₀ : F.action (y j) ≤ c₀)
    (hT : ∀ k : ℕ, F.action (y j) + k ≤ c₀ → k < T) (B η : ℝ) :
    ∀ᶠ r in atTop, (∀ k : ℕ, k < T → ∃ z ∈ F.labelSet Q.direction ε r (y j) k,
      (∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • v j, 0)) h).IsNondegenerate z) ∧
        ∀ z' ∈ F.labelSet Q.direction ε r (y j) k, IsStationary (Q.opposite.datum r).isLocalFrameOn
          (Q.opposite.datum r).field (fun _ => (r • v j, 0)) z' → ∃ γ ∈ gaugeGroup M,
            gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ z = z') →
      ∀ E, F.HasLabelDegrees Q y v ε r K E → ∀ β : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, |β t| ≤ B) → ∀ C,
      (Q.opposite.datum r).IsClusterLabelling (F.gradedSet Q.direction ε r c₀ E y)
        (fun t => r • (G t).field) (Real.pi * r)⁻¹ β c₀ η C →
      ∀ (q : ℕ → MonopoleFloer.Field M → MonopoleFloer.Field M) (hq : ∀ i, IsTame
        (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field (q i)),
        (Q.opposite.datum r).TendsToForm q (r • (G 1).field) → ∀ᶠ i in atTop, ∀ l deg,
          (((Q.opposite.datum r).perturb (hq i)).upTo ⌊r⌋).HasClusters
            (F.gradedSet Q.direction ε r c₀ E y) c₀ l deg →
          ∃ y' : ℕ → (((Q.opposite.datum r).perturb (hq i)).upTo ⌊r⌋).CriticalClass, ∀ k : ℕ,
            F.action (y j) + k ≤ c₀ → l (y' k) = (j, k) ∧ deg (y' k) = 0 ∧
              ∀ z, l z = (j, k) → z = y' k := by
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  filter_upwards [hG.eventually_exists_hasDegree hQ hd c₀ B η] with r h1 hU E hE β hβ C h q hq hqw
  let D := Q.opposite.datum r
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key (k : ℕ) (hk : F.action (y j) + k ≤ c₀) : ∀ᶠ i in atTop, ∀ l deg,
      ((D.perturb (hq i)).upTo ⌊r⌋).HasClusters (F.gradedSet Q.direction ε r c₀ E y) c₀ l deg →
        ∃ y', l y' = (j, k) ∧ deg y' = 0 ∧ ∀ z, l z = (j, k) → z = y' := by
    obtain ⟨z, hz, hzN, hu⟩ := hU k (hT k hk)
    -- the monopole has the label
    obtain ⟨i₀, hi₀⟩ := SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps (D := D)
      hzN.choose_spec.1.smooth)
    have hw : F.IsReference Q y v ε r (y j, k) (z.1, (√r)⁻¹ • z.2) (-i₀) :=
      ⟨hT k hk, j, rfl, z, hz, hzN, (neg_neg i₀).symm ▸ hi₀, rfl⟩
    have hzm : z ∈ F.gradedSet Q.direction ε r c₀ E y ⟨(j, k), i₀⟩ := by
      obtain ⟨_, e, he, -, -, h3⟩ := hE
      have hc := hw.isClear hd hε hK1 hK2 hyT
      refine ⟨hk, hz, ?_⟩
      rw [(h3 _ _ _ hc hc).1 _ hw, PlugField.phaseClass_self hF hK0 hd
        Q.contMDiff_direction.continuous hc, he, add_zero]
    rw [hj] at hzN hu
    obtain ⟨_, hzN⟩ := hzN
    refine h.eventually_existsUnique rfl h01 hq hqw hzN hzm hi₀ (fun z' hz' l hl hlk => ?_) hk
      (h1 _ _ _ hβ h 1 h01 z hzN.1.toIsStationary _ hzm hk)
    obtain ⟨-, hl, -⟩ := hl
    rw [hlk] at hl
    exact hu z' hl hz'
  have hfin : {k : ℕ | F.action (y j) + k ≤ c₀}.Finite :=
    (finite_Iic ⌊c₀ - F.action (y j)⌋₊).subset fun k (hk : F.action (y j) + k ≤ c₀) =>
      Nat.le_floor (by linarith)
  filter_upwards [(eventually_all_finite hfin).2 key] with i hi l deg hcl
  have : Nonempty ((D.perturb (hq i)).upTo ⌊r⌋).CriticalClass :=
    ⟨(hi 0 (by simpa using hc₀) l deg hcl).choose⟩
  choose! y' hy' using fun k hk => hi k hk l deg hcl
  exact ⟨y', hy'⟩

end SeibergWitten.HeegaardPlug.IsMildSegment
