/-
Coordinates of the pages near their edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageRigidity

/-!
# Coordinates of the pages near their edges

A holomorphic map of a strip to the symmetric product may have one point in each of the thin collars
of the curves of a diagram near the edges of the strip. These points have smooth coordinates, which
are holomorphic for the complex structures of the collars.

## Main results

* `SeibergWitten.HeegaardPlug.eventually_disjoint_collar`: disjoint collars.
* `SeibergWitten.HeegaardPlug.eventually_exists_edge_coordinates`
-/

open Complex Filter FloerAnalysis.GenericCurves Function HeegaardFloer Set Topology
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}

/-- The points of tuples with one point in each of some disjoint collars have continuous
coordinates. -/
private theorem exists_continuousOn_lift {C : Fin g → Set S} {w δ : ℝ} {P : Fin g → ℂ → S}
    (hw : w ≠ 0) (hP : ∀ i, IsCollar (C i) w δ (P i))
    (hd : Pairwise (Disjoint on fun i => P i '' {z | |z.im| < δ})) {A : Set (ℝ × ℝ)}
    (hA : Convex ℝ A) {V : ℝ × ℝ → SymmetricProductSpace S g} (hV : ContinuousOn V A)
    (hVP : ∀ x ∈ A, V x ∈ SymmetricProductSpace.mk '' univ.pi fun i => P i '' {z | |z.im| < δ}) :
    ∃ Y : Fin g → ℝ × ℝ → ℂ, (∀ i, ContinuousOn (Y i) A ∧ ∀ x ∈ A, |(Y i x).im| < δ) ∧
      ∀ x ∈ A, V x = SymmetricProductSpace.mk fun i => P i (Y i x) := by
  obtain rfl | ⟨x₀, hx₀⟩ := A.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  obtain ⟨π, hπ⟩ := exists_contMDiffAt_points (fun i => (hP i).isOpen_image) hd
  have := hA.contractibleSpace ⟨x₀, hx₀⟩
  have := hA.locallyPathConnectedSpace
  have h1 (x : A) : ∃ p ∈ univ.pi fun i => P i '' {z | |z.im| < δ},
      SymmetricProductSpace.mk p = V x ∧ π (V x) = p := by
    obtain ⟨p, hp, h⟩ := hVP x x.2
    exact ⟨p, hp, h, h ▸ (hπ p hp).1⟩
  have h2 (i) : Continuous fun x : A => π (V x) i := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨p, hp, h, -⟩ := h1 x
    have h3 := ((hπ p hp).2 i).continuousAt
    rw [h] at h3
    exact h3.comp (f := fun x : A => V x) hV.domRestrict.continuousAt
  have h3 (i) (x : A) : π (V x) i ∈ P i '' {z | |z.im| < δ} := by
    obtain ⟨p, hp, -, h⟩ := h1 x
    exact h ▸ hp i trivial
  choose z hz hz' using fun i => h3 i ⟨x₀, hx₀⟩
  choose f hf _ hfP using fun i => (hP i).exists_lift hw (h2 i) (h3 i) (a := ⟨x₀, hx₀⟩) (hz i)
    (hz' i)
  have h4 (i) (x : A) : extend Subtype.val (f i) 0 (x : ℝ × ℝ) = f i x :=
    Subtype.val_injective.extend_apply (f i) 0 x
  refine ⟨fun i => extend Subtype.val (f i) 0, fun i => ⟨?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 ((hf i).congr fun x => (h4 i x).symm)
  · have h5 := (hfP i ⟨x, hx⟩).1
    rwa [← h4] at h5
  · obtain ⟨p, -, h, h5⟩ := h1 ⟨x, hx⟩
    rw [← h, ← h5]
    exact congrArg _ (funext fun i => ((hfP i ⟨x, hx⟩).2.symm.trans
      (congrArg (P i) (h4 i ⟨x, hx⟩).symm)))

omit [Nonempty S] in
/-- **Thin collars are disjoint** if they belong to curves of the same family. -/
theorem eventually_disjoint_collar {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {w δ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j)) :
    ∀ᶠ δ₁ in 𝓝[>] (0 : ℝ), ∀ i j : Fin g ⊕ Fin g, i ≠ j → (zeroSign i : ℝ) = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ₁}) (P j '' {z | |z.im| < δ₁}) := by
  filter_upwards [eventually_pairwise_disjoint_collar (fun i => hP (.inl i)) hw hδ
      (fun i => isCompact_range (ha.continuous i)) ha.disjoint,
    eventually_pairwise_disjoint_collar (fun i => hP (.inr i)) hw hδ
      (fun i => isCompact_range (hb.continuous i)) hb.disjoint] with δ₁ h1 h2 i j hij hs
  have h3 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases i with i | i <;> rcases j with j | j
  exacts [h1 fun h => hij (congrArg _ h), (h3 hs.symm).elim, (h3 hs).elim,
    h2 fun h => hij (congrArg _ h)]

/-- **Coordinates of the pages near their edges**: if the tuples near the edges have one point in
each thin collar, then they are given there by smooth functions. -/
theorem eventually_exists_edge_coordinates {a b : Fin g → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {w δ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j)) :
    ∀ᶠ δ₁ in 𝓝[>] 0, ∀ (ε s₀ ℓ : ℝ) (U : ℂ → SymmetricProductSpace S g), 0 < ℓ → ε + ℓ ≤ s₀ →
      s₀ ≤ 1 / 2 → (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
        (ζ.re < s₀ →
          U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => P (.inr j) '' {z | |z.im| < δ₁}) ∧
        (1 - s₀ < ζ.re →
          U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun j => P (.inl j) '' {z | |z.im| < δ₁})) →
      ∃ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ, (∀ j, ContDiffOn ℝ ∞ (Y j) (univ ×ˢ Ioo (-ℓ) 0) ∧
        ∀ s, ∀ t ∈ Ioo (-ℓ) 0, |(Y j (s, t)).im| < δ₁ ∧ fderiv ℝ (Y j) (s, t) (1, 0) =
          zeroSign j * quarterTurn (ν j (Y j (s, t), 0)) (fderiv ℝ (Y j) (s, t) (0, 1))) ∧
        ∀ s, ∀ t ∈ Ioo (-ℓ) 0,
          (U ⟨1 - ε + t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
            U ⟨ε - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t)) := by
  obtain ⟨ε₁, hε₁, H⟩ := exists_forall_contDiffOn_collar ha hb hw hδ hP
  have h1 := eventually_pairwise_disjoint_collar (fun i => (hP (.inl i)).1) hw hδ
    (fun i => isCompact_range (ha.continuous i)) ha.disjoint
  have h2 := eventually_pairwise_disjoint_collar (fun i => (hP (.inr i)).1) hw hδ
    (fun i => isCompact_range (hb.continuous i)) hb.disjoint
  filter_upwards [h1, h2, Ioc_mem_nhdsGT (lt_min hε₁ hδ)] with δ₁ h1 h2 hδ₁ ε s₀ ℓ U hℓ hεℓ hs₀ hU
  have hδ₁' := le_min_iff.1 hδ₁.2
  have hre {t : ℝ} (ht : t ∈ Ioo ε (ε + ℓ)) (s : ℝ) :
      (⟨1 - t, s⟩ : ℂ).re ∈ Ioo ε (1 - ε) ∧ (⟨t, s⟩ : ℂ).re ∈ Ioo ε (1 - ε) :=
    ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ht.1, by linarith [ht.2]⟩
  have hA : Convex ℝ (univ ×ˢ Ioo ε (ε + ℓ) : Set (ℝ × ℝ)) := convex_univ.prod (convex_Ioo _ _)
  have hc {β : ℝ × ℝ → ℂ} (hβ : Continuous β)
      (h : ∀ x ∈ univ ×ˢ Ioo ε (ε + ℓ), (β x).re ∈ Ioo ε (1 - ε)) :
      ContinuousOn (fun x => U (β x)) (univ ×ˢ Ioo ε (ε + ℓ)) := fun x hx =>
    ((hU _ (h x hx)).1.continuousAt.comp hβ.continuousAt).continuousWithinAt
  have hcont {β : ℝ × ℝ → ℝ × ℝ} (hβ : Continuous β) :
      Continuous fun x => (⟨(β x).1, (β x).2⟩ : ℂ) := equivRealProdCLM.symm.continuous.comp hβ
  obtain ⟨Y₁, hY₁, hUY₁⟩ := exists_continuousOn_lift hw.ne'
    (fun i => (hP (.inl i)).1.mono hδ₁'.2) h1 hA
    (hc (hcont (β := fun x => (1 - x.2, x.1)) (by fun_prop)) fun x hx => (hre hx.2 x.1).1)
    fun x hx => (hU _ (hre hx.2 x.1).1).2.2 (by linarith [hx.2.2])
  obtain ⟨Y₂, hY₂, hUY₂⟩ := exists_continuousOn_lift hw.ne'
    (fun i => (hP (.inr i)).1.mono hδ₁'.2) h2 hA
    (hc (hcont (β := fun x => (x.2, x.1)) (by fun_prop)) fun x hx => (hre hx.2 x.1).2)
    fun x hx => (hU _ (hre hx.2 x.1).2).2.1 (hx.2.2.trans_le hεℓ)
  let Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ := Sum.elim Y₁ Y₂
  have hY (j) : ContinuousOn (Y j) (univ ×ˢ Ioo ε (ε + ℓ)) ∧
      ∀ x ∈ univ ×ˢ Ioo ε (ε + ℓ), |(Y j x).im| < δ₁ := by
    rcases j with i | i
    exacts [hY₁ i, hY₂ i]
  have hYs := H U _ Y (isOpen_univ.prod isOpen_Ioo) (fun j => (hY j).1) fun x hx =>
    ⟨⟨(hU _ (hre hx.2 x.1).1).1, (hU _ (hre hx.2 x.1).2).1⟩, hUY₁ x hx, hUY₂ x hx,
      fun j => ((hY j).2 x hx).le.trans hδ₁'.1⟩
  have hmem {t : ℝ} (ht : t ∈ Ioo (-ℓ) 0) : ε - t ∈ Ioo ε (ε + ℓ) :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun j x => Y j (x.1, ε - x.2), fun j => ⟨(hYs j).1.comp
    (f := fun x : ℝ × ℝ => (x.1, ε - x.2)) (by fun_prop) fun x hx => ⟨trivial, hmem hx.2⟩,
      fun s t ht => ⟨(hY j).2 _ ⟨trivial, hmem ht⟩, ?_⟩⟩,
        fun s t ht => ⟨?_, hUY₂ (s, ε - t) ⟨trivial, hmem ht⟩⟩⟩
  · have hx : (s, ε - t) ∈ univ ×ˢ Ioo ε (ε + ℓ) := ⟨trivial, hmem ht⟩
    have h5 := fderiv_comp_narrow (l := 1) (μ := ε) (x := (s, t)) (G := Y j) (by
      simpa using ((hYs j).1.contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds hx)).differentiableAt (by simp))
    have h6 := eq_mul_quarterTurn (l := 1) (σ := zeroSign j)
      ((hP j).2.im_pos _ 0 (((hY j).2 _ hx).trans_le hδ₁'.2)).ne' (by cases j <;> simp [zeroSign])
        ((hYs j).2 _ hx)
    simp only [div_one, inv_one, one_smul, neg_smul] at h5 h6
    rw [h5.1, h5.2, h6]
  · rw [show 1 - ε + t = 1 - (ε - t) by ring]
    exact hUY₁ (s, ε - t) ⟨trivial, hmem ht⟩

end SeibergWitten.HeegaardPlug
