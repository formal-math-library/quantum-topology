/-
The monopoles near the generators of a plug for two segments of fields.
-/
import Canon.Lemmas.MonopoleFloer.Lines.OneGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.References
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentMaps

/-!
# Monopoles near the generators for two segments

Two segments of exact fields begin with the same field. For each of the two last fields there is one
monopole near some generator of a plug, up to gauge transformations. If the monopoles of all fields
of the segments have the same labels, then the degrees of these two monopoles differ like the
numbers of the pairs.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsReference.eventually_exists_forall_eq`: one generator of
  the complex near the monopole.
* `SeibergWitten.HeegaardPlug.IsMildSegment.eventually_sub_eq`: **two segments**.
-/

open ContinuousLog Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot
open Set SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε : ℝ}
  {F : PlugField o ι a b c thin T L} {Q : DataPath M}
  (hd1 : ∀ z, Q.direction z ⬝ᵥ Q.direction z = 1) (hF : F.IsThin) (hε : F.IsFine ε) {K : Set S}
  (hK1 : Disjoint K (c.symm '' closedBall 0 1))
  (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
  {J J₀ : Type*} {y : J → SymmetricProductSpace S g} (hy : Function.Injective y)
  (hyT : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
  {v v' : J → M → Fin 3 → ℝ} {x₀ : J₀ → SymmetricProductSpace S g} {v₀ : J₀ → M → Fin 3 → ℝ}
  {c₀ : ℝ} {j : J} {k : ℕ}
include hd1 hF hε hK1 hK2 hy hyT

/-- **One generator near the monopole** of a reference belongs to the complexes for near data, if
this monopole is alone. Its degree in its cluster is the number of the reference without the degree
of the monopole. -/
theorem PlugField.IsReference.eventually_exists_forall_eq {r : ℝ} {z : MonopoleFloer.Field M}
    {i : ℤ} (h : F.IsReference Q y v ε r (y j, k) z i)
    (hU : ∀ x ∈ F.labelSet Q.direction ε r (y j) k, ∀ x' ∈ F.labelSet Q.direction ε r (y j) k,
      IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
        (fun _ => (r • v j, 0)) x →
      IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
        (fun _ => (r • v j, 0)) x' → ∃ γ ∈ gaugeGroup M, gaugeField
          (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x = x')
    {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    (hE : F.HasLabelDegrees Q x₀ v₀ ε r K E) {w : ℝ → M → Fin 3 → ℝ} {κ η C t : ℝ} {β : ℝ → ℝ}
    (hw : (Q.opposite.datum r).IsClusterLabelling (F.gradedSet Q.direction ε r c₀ E y) w κ β c₀ η C)
    (ht : t ∈ Icc (0 : ℝ) 1) (hwt : w t = r • v j) (hk : F.action (y j) + k ≤ c₀)
    {q : ℕ → MonopoleFloer.Field M → MonopoleFloer.Field M}
    (hq : (Q.opposite.datum r).TendsToForm q (w t)) : ∀ᶠ n in atTop,
      ∀ X : (Q.opposite.datum r).LabelledDatum (F.gradedSet Q.direction ε r c₀ E y) c₀,
        X.perturbation = q n → ∃ σ, X.label σ = (j, k) ∧ (∀ g, X.label g = (j, k) → g = σ) ∧
          X.degree σ = E (y j, k) z - i := by
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have hz := h.isClear hd1 hε hK1 hK2 hyT
  obtain ⟨-, j', hj, x, hxL, ⟨hr, hx⟩, hm, hzx⟩ := h
  obtain rfl := hy hj
  have hxm : x ∈ F.gradedSet Q.direction ε r c₀ E y ⟨(j', k), -E (y j', k) z⟩ :=
    ⟨hk, hxL, by rw [neg_neg, hE.apply_eq hd1 hF hK0 hz (z' := (x.1, (√r)⁻¹ • x.2)) hzx.symm]⟩
  have hxN : ((Q.opposite.datum r).perturb (hw.isTame t)).IsNondegenerate x := by
    have h1 {u : M → Fin 3 → ℝ} (hu : u = r • v j')
        (h : IsTame (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
          fun _ => (u, 0)) : ((Q.opposite.datum r).perturb h).IsNondegenerate x := by
      subst hu
      exact hx
    exact h1 hwt _
  filter_upwards [hw.eventually_exists_isRepresentedBy ht hq hxN hxm hk
    (fun {x' l} hx' hl hlk => by
      obtain ⟨-, hl, -⟩ := hl
      rw [hlk] at hl
      rw [hwt] at hx'
      exact hU x' hl x hxL hx' hx.1.toIsStationary) one_pos] with n hn X hX
  obtain ⟨σ, h1, h2, h3, -⟩ := hn X hX
  refine ⟨σ, h1, h2, (h3 (-i) ?_).trans (by ring)⟩
  exact (SliceDatum.hasDegree_iff_of_const rfl (hw.isTame t) hx.1.smooth).2 hm

/-- **Two segments** with the same first field: if the monopoles have the same labels along both of
them, then near each generator the degrees of the monopoles for the two last fields differ like
their numbers. -/
theorem IsMildSegment.eventually_sub_eq {G G' : ℝ → ExactField o} (hG : IsMildSegment G)
    (hG' : IsMildSegment G') (hQ : IsFieldPath Q (G 0)) (hQ' : IsFieldPath Q (G' 0))
    (h0 : (G' 0).field = (G 0).field) (hv : v j = (G 1).field) (hv' : v' j = (G' 1).field)
    (hk : F.action (y j) + k ≤ c₀) {γ η C : ℝ} (hγ : 0 < γ)
    (hγA : ∀ l : J × ℕ, F.action (y l.1) + l.2 ≤ c₀ → F.action (y l.1) + l.2 + γ ≤ c₀ ∧
      ∀ l' : J × ℕ, F.action (y l'.1) + l'.2 < F.action (y l.1) + l.2 + γ →
        F.action (y l'.1) + l'.2 ≤ F.action (y l.1) + l.2)
    (hη : 10 * η ≤ γ) (hη1 : 2 * η ≤ 1) (hC : 5 * Real.pi * (|c₀| + 4) + 1 ≤ C) (B : ℝ) :
    ∀ᶠ r in atTop, (∀ u ∈ ({v j, v' j} : Set (M → Fin 3 → ℝ)),
      ∀ x ∈ F.labelSet Q.direction ε r (y j) k, ∀ x' ∈ F.labelSet Q.direction ε r (y j) k,
        IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
          (fun _ => (r • u, 0)) x →
        IsStationary (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field
          (fun _ => (r • u, 0)) x' → ∃ γ ∈ gaugeGroup M, gaugeField
            (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ x = x') →
      ∀ E, F.HasLabelDegrees Q x₀ v₀ ε r K E → ∀ β β' : ℝ → ℝ,
        (∀ t ∈ Icc (0 : ℝ) 1, |β t| ≤ B) → (∀ t ∈ Icc (0 : ℝ) 1, |β' t| ≤ B) →
        (Q.opposite.datum r).IsClusterLabelling (F.gradedSet Q.direction ε r c₀ E y)
          (fun t => r • (G t).field) (Real.pi * r)⁻¹ β c₀ η (C * r) →
        (Q.opposite.datum r).IsClusterLabelling (F.gradedSet Q.direction ε r c₀ E y)
          (fun t => r • (G' t).field) (Real.pi * r)⁻¹ β' c₀ η (C * r) →
        ∀ z i z' i', F.IsReference Q y v ε r (y j, k) z i →
          F.IsReference Q y v' ε r (y j, k) z' i' → E (y j, k) z - i = E (y j, k) z' - i' := by
  have h₀ : ∃ l : J × ℕ, c₀ < F.action (y l.1) + l.2 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c₀ - F.action (y j))
    exact ⟨(j, k), by linarith⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  filter_upwards [hG.eventually_isOfficial hQ hd1 hγ hγA hη hη1 hC h₀ B,
    hG'.eventually_isOfficial hQ' hd1 hγ hγA hη hη1 hC h₀ B,
    hG.eventually_exists_labelledDatum hQ hd1 (η := η) (C := C) h₀ B,
    hG'.eventually_exists_labelledDatum hQ' hd1 (η := η) (C := C) h₀ B]
    with r h1 h2 h3 h4 hU E hE β β' hβ hβ' h h' z i z' i' hz hz'
  obtain ⟨_, _, _, _, -, h1⟩ := h1
  obtain ⟨_, _, _, _, -, h2⟩ := h2
  obtain ⟨hδ, h1⟩ := h1 _ β hβ h
  obtain ⟨-, h2⟩ := h2 _ β' hβ' h'
  -- data near the three fields
  obtain ⟨q, hq, hX⟩ := h3 _ β hβ h 1 h01
  obtain ⟨q₀, hq₀, hX₀⟩ := h3 _ β hβ h 0 h00
  obtain ⟨q', hq', hX'⟩ := h4 _ β' hβ' h' 1 h01
  obtain ⟨n, ⟨X, hX⟩, ⟨X₀, hX₀⟩, ⟨X', hX'⟩, hδ, hP, hP', hσ, hσ'⟩ := (hX.and <| hX₀.and <|
    hX'.and <| (hδ 1 h01 q hq).and <| (h1 1 (fun _ _ => one_pos) 1 h01 0 h00 q q₀ hq hq₀).and <|
      (h2 1 (fun _ _ => one_pos) 0 h00 1 h01 q₀ q' (h0 ▸ hq₀) hq').and <|
        (hz.eventually_exists_forall_eq hd1 hF hε hK1 hK2 hy hyT (hU _ (.inl rfl)) hE h h01
          (by rw [hv]) hk hq).and <|
        hz'.eventually_exists_forall_eq hd1 hF hε hK1 hK2 hy hyT (hU _ (.inr rfl)) hE h' h01
          (by rw [hv']) hk hq').exists
  obtain ⟨P, hP⟩ := hP X X₀ hX hX₀
  obtain ⟨P', hP'⟩ := hP' X₀ X' hX₀ hX'
  obtain ⟨σ, hσl, hσ, hσd⟩ := hσ X hX
  obtain ⟨σ', -, hσ', hσd'⟩ := hσ' X' hX'
  obtain ⟨_, h5⟩ := (hP'.isEquiv.comp hP.isEquiv).exists_inverse
  rw [← hσd, ← hσd']
  exact (h5.degree_eq (hδ X hX).1 (hσl ▸ hk) (hσl ▸ hσ) (hσl ▸ hσ')).symm

end SeibergWitten.HeegaardPlug
