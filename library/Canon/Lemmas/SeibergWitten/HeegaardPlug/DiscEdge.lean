/-
The edges of a holomorphic disc in the collars of the curves of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.SeparatedPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeCoordinate

/-!
# The edges of a holomorphic disc in the collars of the curves

Near one of its edges a holomorphic disc in a symmetric product of a surface is a tuple with one
point in the collar of each curve of one family. We give these points by smooth coordinates.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isEdge`: the edges of the disc.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves Function HeegaardFloer Metric Set
open SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {a b : Fin g → Circle → S} {x y : SymmetricProductSpace S g}

/-- The edge of a holomorphic disc in the torus of the curves `c`. -/
private theorem exists_isEdge_of_torus {c : Fin g → Set S} (hc : ∀ i, IsCompact (c i))
    (hd : Pairwise (Disjoint on c)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {Tα Tβ : Set (SymmetricProductSpace S g)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hs : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (he : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hx : x ∈ torus c) (hy : y ∈ torus c)
    (hcu : ∀ s, stripForm u (1 / 2 + σ * (1 / 2 - 0), s) ∈ torus c)
    {P : Fin g → ℂ → S} {ν : Fin g → ℂ × ℝ → ℂ} {x' : Fin g → ℝ}
    (hP : ∀ i, P i (x' i) ∈ points x ∧ IsCollar (c i) w δ (P i) ∧ IsSqueeze w δ (P i) (ν i)) :
    ∃ (f : Fin g → ℝ × ℝ → ℂ) (y' : Fin g → ℝ), (∀ i,
      Tendsto (fun s => f i (s, 0)) atBot (𝓝 (x' i : ℂ)) ∧
        Tendsto (fun s => f i (s, 0)) atTop (𝓝 (y' i : ℂ)) ∧ P i (y' i) ∈ points y) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i, (∀ᶠ K in atTop, IsEdge σ ε ε K (ν i) (f i)) ∧
        ∀ s, ∀ r ∈ Ioo (-ε) ε, |(f i (s, r)).im| < δ) ∧ ∀ s, ∀ r ∈ Icc 0 ε,
          stripForm u (1 / 2 + σ * (1 / 2 - r), s) =
            SymmetricProductSpace.mk fun i => P i (f i (s, r)) := by
  obtain ⟨δ', hd', hδ'⟩ := ((eventually_pairwise_disjoint_collar (fun i => (hP i).2.1) hw hδ hc
    hd).and (Ioo_mem_nhdsGT hδ)).exists
  let W (i : Fin g) : Set S := P i '' {z | |z.im| < δ'}
  have hW (i : Fin g) : IsOpen (W i) := ((hP i).2.1.mono hδ'.2.le).isOpen_image
  obtain ⟨π, hπ⟩ := exists_contMDiffAt_points hW hd'
  have hN : IsOpen (SymmetricProductSpace.mk '' univ.pi W) :=
    isOpenMap_mk _ (isOpen_set_pi finite_univ fun i _ => hW i)
  have h0 (i : Fin g) (t : ℝ) : P i t ∈ W i := mem_image_of_mem _ (by simpa using hδ'.1)
  have h1 {s} (hs : s ∈ torus c) :
      ∃ p ∈ univ.pi W, SymmetricProductSpace.mk p = s ∧ ∀ i, p i ∈ c i := by
    obtain ⟨p, hp, rfl⟩ := hs
    refine ⟨p, fun i _ => ?_, rfl, hp⟩
    obtain ⟨z, hz, h⟩ := (hP i).2.1.subset (hp i)
    rw [← h, show z = (z.re : ℂ) from Complex.ext rfl hz]
    exact h0 i _
  have h2 {s} (hs : s ∈ torus c) : s ∈ SymmetricProductSpace.mk '' univ.pi W :=
    (h1 hs).imp fun p h => ⟨h.1, h.2.1⟩
  obtain ⟨ℓ, hℓ, h3⟩ := exists_forall_stripForm_mem hu hσ hN (h2 hx) (h2 hy) fun s => h2 (hcu s)
  have h4 (i : Fin g) : P i (x' i) = π x i := by
    have h4 := (hP i).1
    obtain ⟨p, hp, rfl, -⟩ := h1 hx
    obtain ⟨j, hj⟩ := mem_points_mk.1 h4
    rw [(hπ p hp).1]
    by_contra h5
    exact disjoint_left.1 (hd' (by rintro rfl; exact h5 hj.symm)) (hp j trivial) (hj ▸ h0 i _)
  have h5 (i : Fin g) : π y i ∈ points y := by
    obtain ⟨p, hp, rfl, -⟩ := h1 hy
    rw [(hπ p hp).1]
    exact mem_points_mk.2 ⟨i, rfl⟩
  choose f y' h6 h7 h8 h9 using fun i => exists_isEdge_of_mapsTo (hP i).2.1 (hP i).2.2
    hw hδ hσ hu hJ hs he hN (q := fun s => π s i) (by rintro _ ⟨p, hp, rfl⟩; exact (hπ p hp).2 i)
    (by
      rintro _ ⟨p, hp, rfl⟩
      simp only [(hπ p hp).1]
      exact image_mono (fun z hz => lt_trans hz hδ'.2) (hp i trivial))
    (h2 hx) (h2 hy) (h4 i) hℓ h3 fun s => by
      obtain ⟨p, hp, h, hpc⟩ := h1 (hcu s)
      rw [← h, (hπ p hp).1]
      exact hpc i
  refine ⟨f, y', fun i => ⟨h6 i, h7 i, h8 i ▸ h5 i⟩, ?_⟩
  filter_upwards [eventually_all.2 h9, Ioc_mem_nhdsGT hℓ.1] with ε hε hεℓ
  refine ⟨fun i => ⟨(hε i).1, (hε i).2.1⟩, fun s r hr => ?_⟩
  obtain ⟨p, hp, h⟩ := h3 s r ⟨hr.1, hr.2.trans hεℓ.2⟩
  rw [← h]
  congr 1
  ext1 i
  rw [(hε i).2.2 s r hr, ← h, (hπ p hp).1]

/-- **The edges of a holomorphic disc** in the collars of the curves. -/
theorem exists_isEdge (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hs : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (he : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {x' : Fin g ⊕ Fin g → ℝ}
    (hP : ∀ j, P j (x' j) ∈ points x ∧ IsCollar (range (Sum.elim a b j)) w δ (P j) ∧
      IsSqueeze w δ (P j) (ν j)) :
    ∃ (κ ℓ : ℝ) (C : ℕ → ℝ) (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (y' : Fin g ⊕ Fin g → ℝ), 0 < κ ∧
      0 < ℓ ∧ ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧
        Tendsto (fun s => f j (s, 0)) atBot (𝓝 (x' j : ℂ)) ∧
        Tendsto (fun s => f j (s, 0)) atTop (𝓝 (y' j : ℂ)) ∧ P j (y' j) ∈ points y ∧
        (∀ s, ∀ r ∈ Ioo (-ℓ) ℓ, |(f j (s, r)).im| < δ) ∧
        ∀ s, ∀ r ∈ Ico 0 ℓ, ∀ p,
          p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
            ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r)) := by
  have h0 {T : Set (SymmetricProductSpace S g)}
      (hT : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 → u z ∈ T) :
      x ∈ T ∧ y ∈ T :=
    ⟨hu.1 ⟨-I, by simp⟩ rfl ▸ hT _ (by simp) (by simp),
      hu.2.1 ⟨I, by simp⟩ rfl ▸ hT _ (by simp) (by simp)⟩
  obtain ⟨hxa, hya⟩ := h0 fun z hz hz' => hu.2.2.1 z hz hz'.ge
  obtain ⟨hxb, hyb⟩ := h0 fun z hz hz' => hu.2.2.2 z hz hz'.le
  obtain ⟨fa, ya, h1, h2⟩ := exists_isEdge_of_torus (fun i => isCompact_range (ha.continuous i))
    ha.disjoint (.inl rfl) hu hJ hs he hw hδ hxa hya (fun s => by
      rw [show (1 / 2 + 1 * (1 / 2 - 0) : ℝ) = 1 by norm_num]
      exact StripDisc.stripForm_mem_of_one hu s) fun i => hP (.inl i)
  obtain ⟨fb, yb, h3, h4⟩ := exists_isEdge_of_torus (fun i => isCompact_range (hb.continuous i))
    hb.disjoint (.inr rfl) hu hJ hs he hw hδ hxb hyb (fun s => by
      rw [show (1 / 2 + -1 * (1 / 2 - 0) : ℝ) = 0 by norm_num]
      exact StripDisc.stripForm_mem_of_zero hu s) fun i => hP (.inr i)
  obtain ⟨ℓ, ⟨⟨h2, h5⟩, h4, h6⟩, hℓ⟩ := ((h2.and h4).and self_mem_nhdsWithin).exists
  have h7 : ∀ᶠ K in atTop, ∀ j, IsEdge (zeroSign j) ℓ ℓ K (ν j) (Sum.elim fa fb j) := by
    rw [eventually_all]
    rintro (i | i)
    exacts [(h2 i).1, (h4 i).1]
  obtain ⟨K, h7⟩ := h7.exists
  refine ⟨ℓ, ℓ, K, Sum.elim fa fb, Sum.elim ya yb, hℓ, hℓ, ?_⟩
  rintro (i | i)
  · obtain ⟨h8, h9, h10⟩ := h1 i
    refine ⟨h7 _, h8, h9, h10, (h2 i).2, fun s r hr p => ?_⟩
    rw [show zeroSign (Sum.inl i) = 1 from rfl, h5 s r (Ico_subset_Icc_self hr), mem_points_mk]
    norm_num [zeroSign, Sum.exists, eq_comm (a := p)]
  · obtain ⟨h8, h9, h10⟩ := h3 i
    refine ⟨h7 _, h8, h9, h10, (h4 i).2, fun s r hr p => ?_⟩
    rw [show zeroSign (Sum.inr i) = -1 from rfl, h6 s r (Ico_subset_Icc_self hr), mem_points_mk]
    norm_num [zeroSign, Sum.exists, eq_comm (a := p)]

end SeibergWitten.HeegaardPlug
