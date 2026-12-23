/-
Pairs near a generator of a plug differ by gauge transformations.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.Following
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClearPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegrees

/-!
# Gauge transformations between pairs with the same label

Let each generator of a plug have a nondegenerate monopole near it. The pairs near a generator may
have several degrees. Gauge transformations lead from each of these degrees to the other ones, and
they change the degrees of all pairs by the difference.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.hasShifts`
-/

open HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SymmetricProductSpace
open scoped ContDiff Manifold Matrix

noncomputable section

/-- Gauge transformations that change the degrees by `m` and `m'` differ by one that changes them
by the difference. -/
private theorem exists_forall_hasDegree_gaugeField {D : SliceDatum} {k : (D.Slice → ℂ) → ℤ}
    (hk : ∀ γ ∈ gaugeGroup D.Slice, ∀ x m, IsSmoothField x → D.HasDegree x m →
      D.HasDegree (gaugeField D.isLocalFrameOn D.field γ x) (m - k γ)) {γ γ' : D.Slice → ℂ}
    (hγ : γ ∈ gaugeGroup D.Slice) (hγ' : γ' ∈ gaugeGroup D.Slice) :
    ∃ g ∈ gaugeGroup D.Slice, ∀ x m, IsSmoothField x → D.HasDegree x m →
      D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) (m + k γ - k γ') := by
  have hi := inv_mem_gaugeGroup hγ
  refine ⟨fun y => (γ y)⁻¹ * γ' y, mul_mem_gaugeGroup hi hγ', fun x m hx hm => ?_⟩
  have hs : IsSmoothField (gaugeField D.isLocalFrameOn D.field (fun y => (γ y)⁻¹) x) :=
    isSmoothField_gaugeField (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
      D.contMDiff_field D.field_ne_zero) hi hx
  have h1 := hk _ hi x m hx hm
  have h2 := hk γ hγ _ _ hs h1
  rw [gaugeField_gaugeField D.field_ne_zero hγ hi] at h2
  have h3 : (fun y => (γ y)⁻¹ * γ y) = fun _ => 1 :=
    funext fun y => inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hγ.2 y]))
  rw [h3, gaugeField_one] at h2
  have h4 := hm.eq h2
  have h5 := hk γ' hγ' _ _ hs h1
  rw [gaugeField_gaugeField D.field_ne_zero hγ' hi] at h5
  convert h5 using 1
  omega

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {Q : DataPath M} {J : Type*}
  {y : J → SymmetricProductSpace S g} {v : J → M → Fin 3 → ℝ} {ε r : ℝ}

/-- **Pairs with the same label** differ by gauge transformations, which change all degrees by the
difference, if there are monopoles near all generators. -/
theorem HasLabelDegrees.hasShifts {K : Set S}
    {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    (hE : F.HasLabelDegrees Q y v ε r K E) (hd1 : ∀ x, Q.direction x ⬝ᵥ Q.direction x = 1)
    (hε : F.IsFine ε) (hK1 : Disjoint K (c.symm '' Metric.closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
    (hy : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {c₀ : ℝ}
    (hU : ∀ j, ∀ k : ℕ, F.action (y j) + k ≤ c₀ → k < T ∧ ∃ z ∈ F.labelSet Q.direction ε r (y j) k,
      ∃ h, ((Q.opposite.datum r).perturb (q := fun _ => (r • v j, 0)) h).IsNondegenerate z)
    {w : ℝ → M → Fin 3 → ℝ} {κ a' η E₀ : ℝ} {b' : ℝ → ℝ}
    (h : (Q.opposite.datum r).IsClusterLabelling (F.gradedSet Q.direction ε r c₀ E y) w κ b' a' η
      E₀) : (Q.opposite.datum r).HasShifts (F.gradedSet Q.direction ε r c₀ E y) := by
  obtain ⟨k, e, -, hk, he, hE⟩ := hE
  have hclear {j : J} {l : ℕ} {x : MonopoleFloer.Field M}
      (hx : x ∈ F.labelSet Q.direction ε r (y j) l) (hxs : IsSmoothField x) :
      F.IsClear Q.direction K (x.1, (√r)⁻¹ • x.2) := by
    obtain ⟨x', -, hL, hxx'⟩ := hx
    exact hL.isClear Q.contMDiff_direction hd1 hε hK1 hK2 (hy j)
      ⟨hxs.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ (Quaternion ℝ)).contMDiff.comp hxs.2⟩
      fun z => (hxx' z).le.trans (by norm_num)
  rintro ⟨⟨j, l⟩, m⟩ ⟨_, m'⟩ x x' ⟨hc, hx, hxm⟩ ⟨-, hx', hxm'⟩ hxs hxs' rfl
  obtain ⟨hl, z, hz, hn⟩ := hU j l hc
  have hzs := hn.choose_spec.1.smooth
  obtain ⟨n, hzn⟩ : ∃ n, (Q.opposite.datum r).HasDegree z n :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hzs)
  have key {x m} (hx : x ∈ F.labelSet Q.direction ε r (y j) l) (hxs : IsSmoothField x)
      (hxm : E (y j, l) (x.1, (√r)⁻¹ • x.2) = -m) : ∃ γ ∈ gaugeGroup M, -m = -n + k γ := by
    obtain ⟨γ, hγ, h1⟩ := (he _).1
    exact ⟨γ, hγ, hxm ▸ h1 ▸ (hE _ _ _ (hclear hx hxs) (hclear hz hzs)).1 _
      ⟨hl, j, rfl, z, hz, hn, by rwa [neg_neg], rfl⟩⟩
  obtain ⟨γ, hγ, h1⟩ := key (m := m) hx hxs hxm
  obtain ⟨γ', hγ', h2⟩ := key (m := m') hx' hxs' hxm'
  obtain ⟨g, hg, h3⟩ := exists_forall_hasDegree_gaugeField (D := Q.opposite.datum r) hk hγ hγ'
  have h4 {x n} (hx : IsSmoothField x) (hn : (Q.opposite.datum r).HasDegree x n) :
      (Q.opposite.datum r).HasDegree (gaugeField (Q.opposite.datum r).isLocalFrameOn
        (Q.opposite.datum r).field g x) (n + m' - m) := by
    rw [show n + m' - m = n + k γ - k γ' by omega]
    exact h3 _ _ hx hn
  refine ⟨g, hg, fun x hx => ⟨fun hxl => ?_, fun n hn => h4 hx hn⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, (Q.opposite.datum r).HasDegree x n :=
    SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hx)
  have h5 := h.gaugeField_mem hg hxl hx hn (h4 hx hn)
  rwa [show m + (n + m' - m) - n = m' by omega] at h5

end SeibergWitten.HeegaardPlug.PlugField
