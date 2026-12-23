/-
The way back, and the number of a turn.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns

/-!
# The entries of turns

The normal maps from data near one one-form to data near another, through data near a third, have an
entry between two generators, beside their signs.  The maps in the other direction have the same
entry, and it is unique.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasTurn.mono`: fewer signs.
* `FurtherProofs.MonopoleKnot.DataPath.HasTurn.symm`: the way back.
* `FurtherProofs.MonopoleKnot.DataPath.HasTurn.eq`: the entry is unique.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ} {Q : DataPath Y} {r h : ℝ}
  {v₀ v v' : Y → Fin 3 → ℝ} {l : Λ} {σ : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a}
  {c d : ℤ}

/-- **Fewer signs.** -/
theorem HasTurn.mono (h1 : Q.HasTurn r h v₀ v v' l σ c)
    {σ' : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a}
    (hσ : ∀ v X g μ, σ' v X g μ → σ v X g μ) : Q.HasTurn r h v₀ v v' l σ' c := by
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, fun hq₀ hq hq' => (hN hq₀ hq hq').mono fun k h1 X₀ X X' K P g g' μ μ' => ?_⟩
  exact fun h2 h3 h4 h5 h6 h7 h8 h9 h10 => h1 X₀ X X' g g' μ μ' h2 h3 h4 h5 h6 h7 h8
    (hσ _ _ _ _ h9) (hσ _ _ _ _ h10)

/-- **The way back** has the same entry. -/
theorem HasTurn.symm (hl : A l ≤ a) (h1 : Q.HasTurn r h v₀ v v' l σ c)
    (s1 : Q.HasSegment r h v₀ v lab a) (s2 : Q.HasSegment r h v₀ v' lab a) :
    Q.HasTurn r h v₀ v' v l σ c := by
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := Q.exists_nets r h lab a
  obtain ⟨hs1, s1⟩ := s1
  obtain ⟨hs2, s2⟩ := s2
  let N : Q.Nets r := fun hw => (N₁ hw).inf (N₂ hw)
  refine ⟨N, fun {q₀ q' q} hq₀ hq' hq => ?_⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 (v : Y → Fin 3 → ℝ) : v₀ + (0 : ℝ) • (v - v₀) = v₀ := by rw [zero_smul, add_zero]
  have e1 (v : Y → Fin 3 → ℝ) : v₀ + (1 : ℝ) • (v - v₀) = v := by rw [one_smul, add_sub_cancel]
  have t0 : hs1.toPath.TendsTo 0 q₀ := AreForms.tendsTo hq₀ (e0 v)
  have t1 : hs1.toPath.TendsTo 1 q := AreForms.tendsTo hq (e1 v)
  have t2 : hs2.toPath.TendsTo 0 q₀ := AreForms.tendsTo hq₀ (e0 v')
  have t3 : hs2.toPath.TendsTo 1 q' := AreForms.tendsTo hq' (e1 v')
  filter_upwards [hN₁ hq₀ hq hq', s1.exists_isNormalWay (N hs1) i1 i0 t1 t0,
    s2.exists_isNormalWay (N hs2) i0 i1 t2 t3, (N₂ hs1).eventually_mem i1 t1,
    (N₂ hs2).eventually_mem i0 t2, s1.eventually_isClusterMap i1 t1]
    with k k1 k2 k3 k4 k5 k6 X₀ X' X K P g' g μ' μ hX₀ hX' hX hK hP hg' hg hμ' hμ
  obtain ⟨K₁, hK₁, hKe⟩ := k2 (X.on _ 1) (X₀.on _ 0) hX hX₀
  obtain ⟨P₁, hP₁, hPe⟩ := k3 (X₀.on _ 0) (X'.on _ 1) hX₀ hX'
  have j1 : P₁ (K₁ (single g 1)) g' = c * (μ * μ') :=
    k1 X₀ X X' g g' μ μ' hX₀ hX hX' ⟨hKe, hs1, hK₁.left⟩ ⟨hPe, hs2, hP₁.left⟩ hg hg' hμ hμ'
  obtain ⟨K₂, hK₂⟩ := hKe.exists_inverse
  obtain ⟨P₂, hP₂⟩ := hPe.exists_inverse
  obtain ⟨K₃, hK₃⟩ := hK.1.exists_inverse
  obtain ⟨P₃, hP₃⟩ := hP.1.exists_inverse
  -- there and back along both segments
  have j2 : AreFilteredHomotopic A a X₀.label X₀.label X₀.counted.differential
      X₀.counted.differential .id (K ∘ₗ P₁) :=
    (hN₂ hs2 s2).areFilteredHomotopic (X := X₀.on hs2 0) (X' := X₀.on hs2 0) (.refl i0 (hX₀ ▸ k5))
      (hP₁.right.comp hK.2.choose_spec.right)
  have j3 : AreFilteredHomotopic A a X.label X.label X.counted.differential
      X.counted.differential .id (P ∘ₗ K₁) :=
    (hN₂ hs1 s1).areFilteredHomotopic (X := X.on hs1 1) (X' := X.on hs1 1) (.refl i1 (hX ▸ k4))
      (hK₁.right.comp hP.2.choose_spec.right)
  have j4 := j3.trans <| (j2.comp_right hK₂.isClusterMap.isFilteredMap fun g hg =>
    (hK₂.comp_differential g hg).symm).comp_left hP₃.isClusterMap.isFilteredMap fun g hg =>
      (hP₃.comp_differential g hg).symm
  have hgl : X.label g = l := (hg g).2 rfl
  have j5 := j4.apply_eq (k6 (X.on hs1 1) hX) (k6 (X.on hs1 1) hX) (g := g) (g' := g) (hgl ▸ hl)
    (fun i hi => (hg i).1 (hi.trans hgl)) (hgl ▸ hg)
  have j6 : IsClusterMap A a X.label X.degree X'.label X'.degree (0 + 0) (P₁ ∘ₗ K₁) :=
    hK₂.isClusterMap.comp hP₂.isClusterMap
  have j7 : IsFilteredMap A a X'.label X.label (P ∘ₗ K) :=
    hK₃.isClusterMap.isFilteredMap.comp hP₃.isClusterMap.isFilteredMap
  have j8 := j6.comp_apply j7 (hgl ▸ hl) (hgl ▸ hg') rfl
  have j9 : c * (μ * μ') * P (K (single g' 1)) g = 1 := by
    rw [← j1]
    refine j8.symm.trans (j5.symm.trans ?_)
    simp
  rw [← Int.eq_of_mul_eq_one j9, mul_comm μ μ']

/-- **The entry of a turn** is unique. -/
theorem HasTurn.eq (h1 : Q.HasTurn r h v₀ v v' l σ c) (h2 : Q.HasTurn r h v₀ v v' l σ d)
    (s1 : Q.HasSegment r h v₀ v lab a) (s2 : Q.HasSegment r h v₀ v' lab a)
    (o₀ : ∃ q₀, (Q.datum r).TendsTo q₀ v₀ ∧ ∀ᶠ k in atTop,
      ∃ X₀ : (Q.datum r).LabelledDatum lab a, X₀.perturbation = q₀ k)
    (o1 : (Q.datum r).HasOnly v l (σ v)) (o2 : (Q.datum r).HasOnly v' l (σ v')) : c = d := by
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  obtain ⟨hs1, s1⟩ := s1
  obtain ⟨hs2, s2⟩ := s2
  obtain ⟨q₀, hq₀, o₀⟩ := o₀
  obtain ⟨q, hq, o1⟩ := o1
  obtain ⟨q', hq', o2⟩ := o2
  let N : Q.Nets r := fun hw => (N₁ hw).inf (N₂ hw)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 (v : Y → Fin 3 → ℝ) : v₀ + (0 : ℝ) • (v - v₀) = v₀ := by rw [zero_smul, add_zero]
  have e1 (v : Y → Fin 3 → ℝ) : v₀ + (1 : ℝ) • (v - v₀) = v := by rw [one_smul, add_sub_cancel]
  obtain ⟨k, k1, k2, k3, k4, ⟨X₀, hX₀⟩, ⟨X, g, μ, hX, hg, hμ⟩, X', g', μ', hX', hg', hμ'⟩ :=
    ((hN₁ hq₀ hq hq').and <| (hN₂ hq₀ hq hq').and <|
      (s1.exists_isNormalWay (N hs1) i1 i0 (AreForms.tendsTo hq (e1 v))
        (AreForms.tendsTo hq₀ (e0 v))).and <|
      (s2.exists_isNormalWay (N hs2) i0 i1 (AreForms.tendsTo hq₀ (e0 v'))
        (AreForms.tendsTo hq' (e1 v'))).and <| o₀.and <| o1.and o2).exists
  obtain ⟨K, hK, hKe⟩ := k3 (X.on _ 1) (X₀.on _ 0) hX hX₀
  obtain ⟨P, hP, hPe⟩ := k4 (X₀.on _ 0) (X'.on _ 1) hX₀ hX'
  have j1 := k1 X₀ X X' g g' μ μ' hX₀ hX hX' ⟨hKe, hs1, hK.left⟩ ⟨hPe, hs2, hP.left⟩ hg hg' hμ hμ'
  have j2 := k2 X₀ X X' g g' μ μ' hX₀ hX hX' ⟨hKe, hs1, hK.right⟩ ⟨hPe, hs2, hP.right⟩ hg hg' hμ
    hμ'
  exact mul_right_cancel₀ (mul_ne_zero μ.ne_zero μ'.ne_zero) (j1.symm.trans j2)

end FurtherProofs.MonopoleKnot.DataPath
