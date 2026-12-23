import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Restrict

/-!
# Gluing families of bordisms over a cover of a box

A subset over the box of a grid which, over each of two open sets covering the box, is a family of
bordisms over a grid carrying the given intervals is itself a family of bordisms.

## Main results

* `Canon.Bordism.IsBordismFamily.of_cover`
* `Canon.Bordism.BordismFamily.exists_of_cover`
-/

open CategoryTheory Set Filter
open scoped Topology

namespace Canon.Bordism

variable {n m l : ℕ} {k k₁ k₂ : Fin n → ℕ}

/-- Over the set `U` of times and parameters the grid `J` lies inside the grid `I`: the box inside
the box, and times over the intervals over intervals of `I`. -/
structure IntervalGrid.RefinesOn (J : IntervalGrid k l) (I : IntervalGrid k₁ l)
    (U : Set ((Fin n → ℝ) × TopologicalSimplex l)) : Prop where
  mem_box : ∀ q ∈ J.box, q ∈ U → q ∈ I.box
  mem_interval : ∀ q ∈ J.box, q ∈ U → ∀ i j, q.1 i ∈ Icc ((J i).lo j q.2) ((J i).hi j q.2) →
    ∃ j', q.1 i ∈ Icc ((I i).lo j' q.2) ((I i).hi j' q.2)

section

variable {J : IntervalGrid k l} {I₁ : IntervalGrid k₁ l} {I₂ : IntervalGrid k₂ l}
  {U V : Set ((Fin n → ℝ) × TopologicalSimplex l)}

/-- Being a family of bordisms can be checked over two open sets covering the box. -/
theorem IsBordismFamily.of_cover {M M₁ M₂ : Set (Point n l)} (hM₁ : IsBordismFamily I₁ M₁)
    (hM₂ : IsBordismFamily I₂ M₂) (hU : IsOpen U) (hV : IsOpen V) (hcov : J.box ⊆ U ∪ V)
    (hI₁ : J.RefinesOn I₁ U) (hI₂ : J.RefinesOn I₂ V) (hbox : ∀ p ∈ M, timeParam p ∈ J.box)
    (h₁ : ∀ p, timeParam p ∈ J.box → timeParam p ∈ U → (p ∈ M ↔ p ∈ M₁))
    (h₂ : ∀ p, timeParam p ∈ J.box → timeParam p ∈ V → (p ∈ M ↔ p ∈ M₂)) :
    IsBordismFamily J M := by
  have hev : ∀ {W : Set ((Fin n → ℝ) × TopologicalSimplex l)} {N : Set (Point n l)}, IsOpen W →
      (∀ p, timeParam p ∈ J.box → timeParam p ∈ W → (p ∈ M ↔ p ∈ N)) →
      ∀ p ∈ M, timeParam p ∈ W → ∀ᶠ q in 𝓝 p, q ∈ M ↔ q ∈ N := fun {W N} hW h p hp hpW ↦
    ((((J.isOpen_box.inter hW).preimage continuous_timeParam).eventually_mem
      (⟨hbox p hp, hpW⟩ : timeParam p ∈ J.box ∩ W))).mono fun q hq ↦ h q hq.1 hq.2
  have hclosed : ∀ p ∈ closure M, timeParam p ∈ J.box → p ∈ M := by
    intro p hp hpJ
    have key : ∀ {W : Set ((Fin n → ℝ) × TopologicalSimplex l)} {N : Set (Point n l)}, IsOpen W →
        timeParam p ∈ W → (∀ q, timeParam q ∈ J.box → timeParam q ∈ W → (q ∈ M ↔ q ∈ N)) →
        p ∈ closure N := fun {W N} hW hpW h ↦ by
      refine closure_mono (fun q (hq : q ∈ timeParam ⁻¹' W ∩ M) ↦
        (h q (hbox q hq.2) hq.1).1 hq.2) ?_
      exact (hW.preimage continuous_timeParam).inter_closure ⟨hpW, hp⟩
    rcases hcov hpJ with hpU | hpV
    · exact (h₁ p hpJ hpU).2 (hM₁.isClosed p (key hU hpU h₁) (hI₁.mem_box _ hpJ hpU))
    · exact (h₂ p hpJ hpV).2 (hM₂.isClosed p (key hV hpV h₂) (hI₂.mem_box _ hpJ hpV))
  have hsub : M ⊆ M₁ ∪ M₂ := fun p hp ↦
    (hcov (hbox p hp)).imp (fun h ↦ (h₁ p (hbox p hp) h).1 hp)
      fun h ↦ (h₂ p (hbox p hp) h).1 hp
  have hbdd : Bornology.IsBounded ((fun p : Point n l ↦ p.1.1) '' M) :=
    ((hM₁.bounded.union hM₂.bounded).subset
      ((image_mono hsub).trans (image_union _ _ _).subset))
  obtain ⟨N₁, hN₁⟩ := hM₁.exists_chart_le
  obtain ⟨N₂, hN₂⟩ := hM₂.exists_chart_le
  obtain ⟨hA₀, hA⟩ := hN₁ (max N₁ N₂) (le_max_left _ _)
  obtain ⟨hB₀, hB⟩ := hN₂ (max N₁ N₂) (le_max_right _ _)
  refine
    { mem_box := hbox
      exists_chart := ⟨max N₁ N₂, fun p hp ↦ (hsub hp).elim (hA₀ p) (hB₀ p),
        IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩
      isClosed := hclosed
      proper := fun K hK hKJ ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKJ
      bounded := hbdd
      submersive := fun p hp i j ht ↦ ?_ }
  · have hqJ := hbox _ hq
    rcases hcov hqJ with hqW | hqW
    · obtain ⟨W, hWS, hW, hqW'⟩ := mem_nhds_iff.1
        ((continuous_inclPoint _).continuousAt.eventually (hev hU h₁ _ hq hqW))
      exact ⟨_, W, hA, (h₁ _ hqJ hqW).1 hq, hW, hqW', fun x hx ↦ hWS hx⟩
    · obtain ⟨W, hWS, hW, hqW'⟩ := mem_nhds_iff.1
        ((continuous_inclPoint _).continuousAt.eventually (hev hV h₂ _ hq hqW))
      exact ⟨_, W, hB, (h₂ _ hqJ hqW).1 hq, hW, hqW', fun x hx ↦ hWS hx⟩
  · have hpJ := hbox p hp
    rcases hcov hpJ with hpW | hpW
    · obtain ⟨j', hj'⟩ := hI₁.mem_interval _ hpJ hpW i j ht
      rw [verticalTangent_eq_of_eventually (c := _root_.id) (hev hU h₁ p hp hpW)]
      exact hM₁.submersive p ((h₁ p hpJ hpW).1 hp) i j' hj'
    · obtain ⟨j', hj'⟩ := hI₂.mem_interval _ hpJ hpW i j ht
      rw [verticalTangent_eq_of_eventually (c := _root_.id) (hev hV h₂ p hp hpW)]
      exact hM₂.submersive p ((h₂ p hpJ hpW).1 hp) i j' hj'

namespace BordismFamily

/-- Two families which agree over the common part of two open sets covering the box of a grid,
inside whose grids it lies there, glue to a family over that grid. -/
theorem exists_of_cover (σ₁ : BordismFamily n m k₁ l) (σ₂ : BordismFamily n m k₂ l)
    (hU : IsOpen U) (hV : IsOpen V) (hcov : J.box ⊆ U ∪ V)
    (hI₁ : J.RefinesOn σ₁.intervals U) (hI₂ : J.RefinesOn σ₂.intervals V)
    (hagree : ∀ β p, timeParam p ∈ J.box → timeParam p ∈ U → timeParam p ∈ V →
      (p ∈ σ₁.part β ↔ p ∈ σ₂.part β)) :
    ∃ σ : BordismFamily n m k l, σ.intervals = J ∧
      (∀ β p, timeParam p ∈ J.box → timeParam p ∈ U → (p ∈ σ.part β ↔ p ∈ σ₁.part β)) ∧
      ∀ β p, timeParam p ∈ J.box → timeParam p ∈ V → (p ∈ σ.part β ↔ p ∈ σ₂.part β) := by
  let M : Fin m → Set (Point n l) := fun β ↦ {p | timeParam p ∈ J.box ∧
    (timeParam p ∈ U ∧ p ∈ σ₁.part β ∨ timeParam p ∈ V ∧ p ∈ σ₂.part β)}
  have h₁ : ∀ β p, timeParam p ∈ J.box → timeParam p ∈ U → (p ∈ M β ↔ p ∈ σ₁.part β) :=
    fun β p hp hpU ↦ ⟨fun h ↦ h.2.elim And.right fun h' ↦ (hagree β p hp hpU h'.1).2 h'.2,
      fun h ↦ ⟨hp, Or.inl ⟨hpU, h⟩⟩⟩
  have h₂ : ∀ β p, timeParam p ∈ J.box → timeParam p ∈ V → (p ∈ M β ↔ p ∈ σ₂.part β) :=
    fun β p hp hpV ↦ ⟨fun h ↦ h.2.elim (fun h' ↦ (hagree β p hp h'.1 hpV).1 h'.2) And.right,
      fun h ↦ ⟨hp, Or.inr ⟨hpV, h⟩⟩⟩
  exact ⟨⟨J, M, fun β ↦ IsBordismFamily.of_cover (σ₁.isBordismFamily β) (σ₂.isBordismFamily β)
      hU hV hcov hI₁ hI₂ (fun p hp ↦ hp.1) (h₁ β) (h₂ β),
    fun β γ hne ↦ disjoint_left.2 fun p hp hq ↦ (hcov hp.1).elim
      (fun hpU ↦ disjoint_left.1 (σ₁.disjoint hne) ((h₁ β p hp.1 hpU).1 hp)
        ((h₁ γ p hp.1 hpU).1 hq))
      fun hpV ↦ disjoint_left.1 (σ₂.disjoint hne) ((h₂ β p hp.1 hpV).1 hp)
        ((h₂ γ p hp.1 hpV).1 hq)⟩, rfl, h₁, h₂⟩

end BordismFamily

end

end Canon.Bordism
