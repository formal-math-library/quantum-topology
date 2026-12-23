/-
The pieces of a tangle glued from an arc system and a fan along an edge.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcPieces

/-!
# The gluing pairs of an arc system glued to a fan

Let a triangulated surface `(S, lam)` and a triangulated surface `(T, lam₂)`, both without inner
edges, be glued along an edge of each.  Let `x` be an arc system of `lam` and `y` an arc system
of `lam₂` (the fan) whose arcs start on the glued edge, exactly at the ends of `x` on that edge,
and end elsewhere.  This file determines the pairs of stated tangles of the two pieces that glue
to a stated tangle `M` of the glued surface made of the two systems: they are the tangle of `x`
and the tangle of the fan with their heights, with any states at the glued ends, the same on
both sides.

The tangle `M` enters through its two sets only: its band set is the union of the images of the
bands of the two systems, and its ends are the images of the ends off the glued edge.

## Main result

* `Skein.isGluing_iff_of_bandSet_eq`: the gluing pairs.
-/

open scoped Manifold ContDiff
open Set Surface Surface.IdealTriangulation

universe u v t

namespace Skein

variable {S T Q : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Q]
  [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) T]
  [ChartedSpace (EuclideanHalfSpace 2) Q] [IsManifold (𝓡∂ 2) ∞ Q] [IsManifold (𝓡∂ 2) ∞ S]
  [IsManifold (𝓡∂ 2) ∞ T] {F F₂ FQ : Type v} {E E₂ EQ : Type t}
  {lam : IdealTriangulation S F E} {lam₂ : IdealTriangulation T F₂ E₂}
  {lamQ : IdealTriangulation Q FQ EQ} {m n : ℕ} {G : Gluing lam lam₂ lamQ} {f : Fin m → F}
  {x : Fin m → ℝ → Fin 3 → ℝ} {g : Fin n → F₂} {y : Fin n → ℝ → Fin 3 → ℝ}
  {ends : Fin n → Fin m × Bool}

/-- **The gluing pairs.**  Let `M` be a stated tangle of the glued surface whose band set is
the union of the images of the bands of the arc system `x`, with the heights `η`, and of the
bands of the fan, with the heights of `η` at the ends where its arcs start, and whose ends are
the ends of `x` on no arc of the fan, with the states `σ`, and the far ends of the fan, with the
states `s`.  Then the pairs of stated tangles of the two pieces that glue to `M` are exactly the
arc system with the states `t` at the glued ends and `σ` elsewhere, and the fan with the states
`t` at the starts and `s` at the far ends, for the states `t` of the glued ends. -/
theorem isGluing_iff_of_bandSet_eq
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2)
    (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends)
    (hrange : ∀ p, EndOn lam f x p G.edge₁ ↔ p ∈ Set.range ends)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂)
    (hjoin : ∀ i, G.map₁ (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2)) =
      G.map₂ (lam₂.arcCurve (g i) (y i) 0))
    {η : Fin m → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r)
    (hζ : IsArcParam lam₂ g y (fun i _ => arcEndHeight η (ends i)) r)
    (σ : Fin m → Bool → ℤˣ) (s : Fin n → ℤˣ) (M : StatedSurfaceTangle (𝓡∂ 2) Q)
    (hM : M.1.1 = Prod.map G.map₁ id '' arcBandSet (arcBands lam f x η r) ∪
      Prod.map G.map₂ id ''
        arcBandSet (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r))
    (hMe : ∀ l, M.1.2 l =
      {p | ∃ q : Fin m × Bool, q ∉ range ends ∧ σ q.1 q.2 = l ∧
          p.1 = G.map₁ (lam.arcCurve (f q.1) (x q.1) (endParam q.2)) ∧
          |p.2 - arcEndHeight η q| ≤ r} ∪
        {p | ∃ i, s i = l ∧ p.1 = G.map₂ (lam₂.arcCurve (g i) (y i) 1) ∧
          |p.2 - arcEndHeight η (ends i)| ≤ r})
    (L₁ : StatedSurfaceTangle (𝓡∂ 2) S) (L₂ : StatedSurfaceTangle (𝓡∂ 2) T) :
    StatedTangle.IsGluing G.map₁ G.map₂ M L₁ L₂ ↔ ∃ t : Fin n → ℤˣ,
      L₁ = arcSystemTangle hη (restate σ ends t) ∧
      L₂ = arcSystemTangle hζ fun i b => if b then s i else t i := by
  have hr : 0 < r := hη.2.1
  have hηB : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      (fun j => verticalBand (lam.arcCurve (f j) (x j)) (η j) r) := hη.2.2
  have hζB : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary T) (fun i : Fin 0 => i.elim0)
      (fun i => verticalBand (lam₂.arcCurve (g i) (y i)) (fun _ => arcEndHeight η (ends i)) r) :=
    hζ.2.2
  have hinj₁ : Function.Injective G.map₁ := G.map₁_injective
  have hinj₂ : Function.Injective G.map₂ := G.map₂_injective
  have hemem : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := by
    intro b
    cases b <;> simp [endParam]
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the restated states
  have hre_in : ∀ (u : Fin n → ℤˣ) (i : Fin n), restate σ ends u (ends i).1 (ends i).2 = u i :=
    fun u i => hends.extend_apply u _ i
  have hre_out : ∀ (u : Fin n → ℤˣ) (p : Fin m × Bool), p ∉ Set.range ends →
      restate σ ends u p.1 p.2 = σ p.1 p.2 :=
    fun u p hp => Function.extend_apply' _ _ _ hp
  -- two glued points lie on the glued edges
  have hglued : ∀ (a : S) (b : T), G.map₁ a = G.map₂ b →
      a ∈ lam.edgeSet G.edge₁ ∧ b ∈ lam₂.edgeSet G.edge₂ := by
    intro a b hab
    obtain ⟨f', k, g', l, a', b', e₁, e₂, rfl, rfl, ha, hb, -⟩ := (G.map₁_eq_map₂_iff a b).1 hab
    exact ⟨⟨f', k, a', e₁, ha, rfl⟩, ⟨g', l, b', e₂, hb, rfl⟩⟩
  -- a point of an arc of `x` glued to a point of the second piece is an end on the glued edge
  have hxglued : ∀ (j : Fin m) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 → ∀ b : T,
      G.map₁ (lam.arcCurve (f j) (x j) τ) = G.map₂ b →
      ∃ i c, ends i = (j, c) ∧ τ = endParam c ∧ b = lam₂.arcCurve (g i) (y i) 0 := by
    intro j τ hτ b hb
    have hmem := (hglued _ _ hb).1
    have hbd := (hx.arcCurve_mem_boundary_iff j hτ).1
      (edgeSet_subset_boundary G.isBoundaryEdge₁ hmem)
    have hc : ∃ c : Bool, τ = endParam c := by
      rcases hbd with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨c, rfl⟩ := hc
    obtain ⟨i, hi⟩ := (hrange (j, c)).1 (hx.endOn_of_arcCurve_mem_edgeSet (p := (j, c)) hmem)
    refine ⟨i, c, hi, rfl, hinj₂ ?_⟩
    rw [← hb, ← hjoin i, hi]
  -- a point of an arc of the fan glued to a point of the first piece is its start
  have hyglued : ∀ (i : Fin n) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 → ∀ a : S,
      G.map₁ a = G.map₂ (lam₂.arcCurve (g i) (y i) τ) →
      τ = 0 ∧ a = lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2) := by
    intro i τ hτ a ha
    have hmem := (hglued _ _ ha).2
    have hbd := (hy.arcCurve_mem_boundary_iff i hτ).1
      (edgeSet_subset_boundary G.isBoundaryEdge₂ hmem)
    rcases hbd with rfl | rfl
    · exact ⟨rfl, hinj₁ (ha.trans (hjoin i).symm)⟩
    · exact absurd (hy.endOn_of_arcCurve_mem_edgeSet (p := (i, true)) hmem) (hy₁ i)
  -- the band sets of the two systems
  have hmem₁ : ∀ p : S × ℝ, p ∈ arcBandSet (arcBands lam f x η r) ↔
      ∃ j, ∃ τ ∈ Icc (0 : ℝ) 1, p.1 = lam.arcCurve (f j) (x j) τ ∧ |p.2 - η j τ| ≤ r := by
    intro p
    rw [← mem_bandSystemSet_verticalBand_iff _ _ hr, bandSystemSet, bandSet_fin_zero,
      empty_union]
    rfl
  have hmem₂ : ∀ p : T × ℝ,
      p ∈ arcBandSet (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r) ↔
      ∃ i, ∃ τ ∈ Icc (0 : ℝ) 1, p.1 = lam₂.arcCurve (g i) (y i) τ ∧
        |p.2 - arcEndHeight η (ends i)| ≤ r := by
    intro p
    rw [← mem_bandSystemSet_verticalBand_iff (fun i => lam₂.arcCurve (g i) (y i))
      (fun i _ => arcEndHeight η (ends i)) hr, bandSystemSet, bandSet_fin_zero, empty_union]
    rfl
  -- the two band sets are the preimages of the band set of `M`
  have hB₁ : bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun j => verticalBand (lam.arcCurve (f j) (x j)) (η j) r) =
      Prod.map G.map₁ id ⁻¹' M.1.1 := by
    ext ⟨z, a⟩
    rw [mem_preimage, hM, bandSystemSet, bandSet_fin_zero, empty_union]
    change (z, a) ∈ arcBandSet (arcBands lam f x η r) ↔ _
    constructor
    · intro h
      exact Or.inl ⟨(z, a), h, rfl⟩
    · rintro (⟨⟨z', a'⟩, h, he⟩ | ⟨⟨z', a'⟩, h, he⟩)
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        obtain rfl : z' = z := hinj₁ h1
        obtain rfl : a' = a := h2
        exact h
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        have h1' : G.map₂ z' = G.map₁ z := h1
        obtain rfl : a' = a := h2
        obtain ⟨i, τ, hτ, hz', hle⟩ := (hmem₂ _).1 h
        have hz'' : z' = lam₂.arcCurve (g i) (y i) τ := hz'
        rw [hz''] at h1'
        obtain ⟨-, rfl⟩ := hyglued i τ hτ z h1'.symm
        exact (hmem₁ _).2 ⟨(ends i).1, endParam (ends i).2, hemem _, rfl, hle⟩
  have hB₂ : bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun i => verticalBand (lam₂.arcCurve (g i) (y i)) (fun _ => arcEndHeight η (ends i)) r) =
      Prod.map G.map₂ id ⁻¹' M.1.1 := by
    ext ⟨z, a⟩
    rw [mem_preimage, hM, bandSystemSet, bandSet_fin_zero, empty_union]
    change (z, a) ∈ arcBandSet (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r) ↔ _
    constructor
    · intro h
      exact Or.inr ⟨(z, a), h, rfl⟩
    · rintro (⟨⟨z', a'⟩, h, he⟩ | ⟨⟨z', a'⟩, h, he⟩)
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        have h1' : G.map₁ z' = G.map₂ z := h1
        obtain rfl : a' = a := h2
        obtain ⟨j, τ, hτ, hz', hle⟩ := (hmem₁ _).1 h
        have hz'' : z' = lam.arcCurve (f j) (x j) τ := hz'
        rw [hz''] at h1'
        obtain ⟨i, c, hi, rfl, rfl⟩ := hxglued j τ hτ z h1'
        refine (hmem₂ _).2 ⟨i, 0, h0mem, rfl, ?_⟩
        rw [hi]
        exact hle
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        obtain rfl : z' = z := hinj₂ h1
        obtain rfl : a' = a := h2
        exact h
  -- the ends of `M` over an end of `x` off the glued edge
  have hMout : ∀ (p : Fin m × Bool), p ∉ Set.range ends → ∀ (a : ℝ) (l : ℤˣ),
      |a - arcEndHeight η p| ≤ r →
      ((G.map₁ (lam.arcCurve (f p.1) (x p.1) (endParam p.2)), a) ∈ M.1.2 l ↔
        σ p.1 p.2 = l) := by
    intro p hp a l ha
    rw [hMe]
    constructor
    · rintro (⟨q, -, hl, h1, -⟩ | ⟨i, -, h1, -⟩)
      · have h1' : lam.arcCurve (f p.1) (x p.1) (endParam p.2) =
            lam.arcCurve (f q.1) (x q.1) (endParam q.2) := hinj₁ h1
        obtain ⟨hj, hb⟩ := (hx.arcCurve_eq_iff (hemem _) (hemem _)).1 h1'
        have : p = q := Prod.ext hj (endParam_injective hb)
        rw [this]
        exact hl
      · have h1' : G.map₁ (lam.arcCurve (f p.1) (x p.1) (endParam p.2)) =
            G.map₂ (lam₂.arcCurve (g i) (y i) 1) := h1
        exact absurd (hyglued i 1 h1mem _ h1').1 one_ne_zero
    · intro hl
      exact Or.inl ⟨p, hp, hl, rfl, ha⟩
  -- the ends of `M` over the far end of an arc of the fan
  have hMfar : ∀ (i : Fin n) (a : ℝ) (l : ℤˣ), |a - arcEndHeight η (ends i)| ≤ r →
      ((G.map₂ (lam₂.arcCurve (g i) (y i) 1), a) ∈ M.1.2 l ↔ s i = l) := by
    intro i a l ha
    rw [hMe]
    constructor
    · rintro (⟨q, -, -, h1, -⟩ | ⟨i', hl, h1, -⟩)
      · have h1' : G.map₁ (lam.arcCurve (f q.1) (x q.1) (endParam q.2)) =
            G.map₂ (lam₂.arcCurve (g i) (y i) 1) := h1.symm
        exact absurd (hyglued i 1 h1mem _ h1').1 one_ne_zero
      · have h1' : lam₂.arcCurve (g i) (y i) 1 = lam₂.arcCurve (g i') (y i') 1 := hinj₂ h1
        obtain ⟨rfl, -⟩ := (hy.arcCurve_eq_iff h1mem h1mem).1 h1'
        exact hl
    · intro hl
      exact Or.inr ⟨i, hl, rfl, ha⟩
  -- an end of `x` over the boundary of the glued surface is off the glued edge
  have hnotin : ∀ p : Fin m × Bool,
      G.map₁ (lam.arcCurve (f p.1) (x p.1) (endParam p.2)) ∈ (𝓡∂ 2).boundary Q →
      p ∉ Set.range ends := fun p hp hmem =>
    G.map₁_notMem_boundary (hx.arcCurve_mem_edgeSet ((hrange p).2 hmem)) hp
  -- an end of `x` off the glued edge lies over the boundary of the glued surface
  have hbd₁ : ∀ p : Fin m × Bool, p ∉ Set.range ends →
      G.map₁ (lam.arcCurve (f p.1) (x p.1) (endParam p.2)) ∈ (𝓡∂ 2).boundary Q := by
    intro p hp
    obtain ⟨e, he, -⟩ := hx.existsUnique_endOn p
    have hne : e ≠ G.edge₁ := fun h => hp ((hrange p).1 (h ▸ he))
    exact G.map₁_mem_boundary (Surface.IdealTriangulation.isBoundaryEdge_of_injective hside e) hne
      (hx.arcCurve_mem_edgeSet he)
  -- the far end of an arc of the fan lies over the boundary of the glued surface
  have hbd₂ : ∀ i, G.map₂ (lam₂.arcCurve (g i) (y i) 1) ∈ (𝓡∂ 2).boundary Q := by
    intro i
    obtain ⟨e, he, -⟩ := hy.existsUnique_endOn (i, true)
    have hne : e ≠ G.edge₂ := fun h => hy₁ i (h ▸ he)
    exact G.map₂_mem_boundary (Surface.IdealTriangulation.isBoundaryEdge_of_injective hside₂ e) hne
      (hy.arcCurve_mem_edgeSet (p := (i, true)) he)
  -- the start of an arc of the fan does not lie over the boundary of the glued surface
  have hstart : ∀ i, G.map₂ (lam₂.arcCurve (g i) (y i) 0) ∉ (𝓡∂ 2).boundary Q := by
    intro i
    rw [← hjoin i]
    exact G.map₁_notMem_boundary (hx.arcCurve_mem_edgeSet ((hrange _).2 ⟨i, rfl⟩))
  have hz : ∀ a : ℝ, |a - a| ≤ r := fun a => by rw [sub_self, abs_zero]; exact hr.le
  constructor
  · rintro ⟨-, hL₁, hL₂, h4, h5, h6⟩
    obtain ⟨σ₁, hσ₁⟩ := L₁.exists_labels_of_bandSystemSet_eq hηB (hL₁.trans hB₁.symm)
    obtain ⟨τ₂, hτ₂⟩ := L₂.exists_labels_of_bandSystemSet_eq hζB (hL₂.trans hB₂.symm)
    -- the states of the first piece off the glued edge
    have hσout : ∀ p : Fin m × Bool, p ∉ Set.range ends → σ₁ p.1 p.2 = σ p.1 p.2 := by
      intro p hp
      have hmem : (lam.arcCurve (f p.1) (x p.1) (endParam p.2), η p.1 (endParam p.2)) ∈
          L₁.1.2 (σ₁ p.1 p.2) := by
        rw [hσ₁]
        exact (IsTangleParam.mem_bandEnds_verticalBand_iff
          (γ := fun j => lam.arcCurve (f j) (x j)) (η := η) hηB hr σ₁ p
          (p := (lam.arcCurve (f p.1) (x p.1) (endParam p.2), η p.1 (endParam p.2))) rfl
          (hz _) _).2 rfl
      have hmem' := (h4 (σ₁ p.1 p.2)
        (lam.arcCurve (f p.1) (x p.1) (endParam p.2), η p.1 (endParam p.2)) (hbd₁ p hp)).1 hmem
      exact ((hMout p hp _ _ (hz _)).1 hmem').symm
    -- the states of the second piece at the far ends
    have hτfar : ∀ i, τ₂ i true = s i := by
      intro i
      have hmem : (lam₂.arcCurve (g i) (y i) 1, arcEndHeight η (ends i)) ∈
          L₂.1.2 (τ₂ i true) := by
        rw [hτ₂]
        exact (IsTangleParam.mem_bandEnds_verticalBand_iff
          (γ := fun i => lam₂.arcCurve (g i) (y i))
          (η := fun i _ => arcEndHeight η (ends i)) hζB hr τ₂ (i, true)
          (p := (lam₂.arcCurve (g i) (y i) 1, arcEndHeight η (ends i))) rfl (hz _) _).2 rfl
      have hmem' := (h5 (τ₂ i true) (lam₂.arcCurve (g i) (y i) 1, arcEndHeight η (ends i))
        (hbd₂ i)).1 hmem
      exact ((hMfar i _ _ (hz _)).1 hmem').symm
    -- the states of the two pieces at the glued ends
    have hτstart : ∀ i, τ₂ i false = σ₁ (ends i).1 (ends i).2 := by
      intro i
      have hmem : (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2),
          arcEndHeight η (ends i)) ∈ L₁.1.2 (σ₁ (ends i).1 (ends i).2) := by
        rw [hσ₁]
        exact (IsTangleParam.mem_bandEnds_verticalBand_iff
          (γ := fun j => lam.arcCurve (f j) (x j)) (η := η) hηB hr σ₁ (ends i)
          (p := (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2),
            arcEndHeight η (ends i))) rfl (hz _) _).2 rfl
      have hmem' : (lam₂.arcCurve (g i) (y i) 0, arcEndHeight η (ends i)) ∈
          L₂.1.2 (σ₁ (ends i).1 (ends i).2) :=
        (h6 (σ₁ (ends i).1 (ends i).2)
          (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2),
            arcEndHeight η (ends i))
          (lam₂.arcCurve (g i) (y i) 0, arcEndHeight η (ends i)) (hjoin i) rfl).1 hmem
      rw [hτ₂] at hmem'
      exact (IsTangleParam.mem_bandEnds_verticalBand_iff
        (γ := fun i => lam₂.arcCurve (g i) (y i))
        (η := fun i _ => arcEndHeight η (ends i)) hζB hr τ₂ (i, false)
        (p := (lam₂.arcCurve (g i) (y i) 0, arcEndHeight η (ends i))) rfl (hz _) _).1 hmem'
    have hσ₁' : σ₁ = restate σ ends fun i => σ₁ (ends i).1 (ends i).2 := by
      funext j b
      by_cases hp : (j, b) ∈ Set.range ends
      · obtain ⟨i, hi⟩ := hp
        have := hre_in (fun i => σ₁ (ends i).1 (ends i).2) i
        rw [hi] at this
        exact this.symm
      · rw [hre_out _ (j, b) hp]
        exact hσout (j, b) hp
    have hτ₂' : τ₂ = fun i b => if b then s i else σ₁ (ends i).1 (ends i).2 := by
      funext i b
      cases b
      · exact hτstart i
      · exact hτfar i
    refine ⟨fun i => σ₁ (ends i).1 (ends i).2, ?_, ?_⟩
    · refine Subtype.ext (Prod.ext (hL₁.trans hB₁.symm) ?_)
      rw [hσ₁, ← hσ₁']
      rfl
    · refine Subtype.ext (Prod.ext (hL₂.trans hB₂.symm) ?_)
      rw [hτ₂, ← hτ₂']
      rfl
  · rintro ⟨t, rfl, rfl⟩
    refine ⟨G.boundaryGluing, hB₁, hB₂, ?_, ?_, ?_⟩
    · intro l p hp
      constructor
      · intro hmem
        obtain ⟨e, hl, h1, h2⟩ := exists_of_mem_bandEnds_verticalBand _ _ hr hmem
        have he : e ∉ Set.range ends := hnotin e (h1 ▸ hp)
        have h1' : p.1 = lam.arcCurve (f e.1) (x e.1) (endParam e.2) := h1
        have := (hMout e he p.2 l h2).2 (by rw [← hre_out t e he]; exact hl)
        rw [← h1'] at this
        exact this
      · intro hmem
        rw [hMe] at hmem
        rcases hmem with ⟨q, hq, hl, h1, h2⟩ | ⟨i, -, h1, -⟩
        · have hp1 : p.1 = lam.arcCurve (f q.1) (x q.1) (endParam q.2) := hinj₁ h1
          refine (IsTangleParam.mem_bandEnds_verticalBand_iff
            (γ := fun j => lam.arcCurve (f j) (x j)) (η := η) hηB hr (restate σ ends t) q
            hp1 h2 l).2 ?_
          rw [hre_out t q hq]
          exact hl
        · have h1' : G.map₁ p.1 = G.map₂ (lam₂.arcCurve (g i) (y i) 1) := h1
          exact absurd (hyglued i 1 h1mem _ h1').1 one_ne_zero
    · intro l p hp
      constructor
      · intro hmem
        have hmem₂ : p ∈ bandEnds (fun i => verticalBand (lam₂.arcCurve (g i) (y i))
            (fun _ => arcEndHeight η (ends i)) r) (fun i b => if b then s i else t i) l := hmem
        obtain ⟨⟨i, b⟩, hl, h1, h2⟩ := exists_of_mem_bandEnds_verticalBand
          (fun i => lam₂.arcCurve (g i) (y i)) (fun i _ => arcEndHeight η (ends i)) hr hmem₂
        cases b
        · exact absurd (h1 ▸ hp) (hstart i)
        · have h1' : p.1 = lam₂.arcCurve (g i) (y i) 1 := h1
          have := (hMfar i p.2 l h2).2 hl
          rw [← h1'] at this
          exact this
      · intro hmem
        rw [hMe] at hmem
        rcases hmem with ⟨q, hq, -, h1, -⟩ | ⟨i, hl, h1, h2⟩
        · exfalso
          have h1' : G.map₁ (lam.arcCurve (f q.1) (x q.1) (endParam q.2)) = G.map₂ p.1 :=
            h1.symm
          obtain ⟨i, c, hi, hc, -⟩ := hxglued q.1 (endParam q.2) (hemem _) p.1 h1'
          exact hq ⟨i, hi.trans (Prod.ext rfl (endParam_injective hc).symm)⟩
        · have hp1 : p.1 = lam₂.arcCurve (g i) (y i) 1 := hinj₂ h1
          exact (IsTangleParam.mem_bandEnds_verticalBand_iff
            (γ := fun i => lam₂.arcCurve (g i) (y i))
            (η := fun i _ => arcEndHeight η (ends i)) hζB hr
            (fun i b => if b then s i else t i) (i, true) hp1 h2 l).2 hl
    · intro l p₁ p₂ hglue hheight
      constructor
      · intro hmem
        obtain ⟨e, hl, h1, h2⟩ := exists_of_mem_bandEnds_verticalBand _ _ hr hmem
        have h1' : p₁.1 = lam.arcCurve (f e.1) (x e.1) (endParam e.2) := h1
        rw [h1'] at hglue
        obtain ⟨i, c, hi, hc, hp2⟩ := hxglued e.1 (endParam e.2) (hemem _) p₂.1 hglue
        have he : ends i = e := hi.trans (Prod.ext rfl (endParam_injective hc).symm)
        subst he
        refine (IsTangleParam.mem_bandEnds_verticalBand_iff
          (γ := fun i => lam₂.arcCurve (g i) (y i))
          (η := fun i _ => arcEndHeight η (ends i)) hζB hr
          (fun i b => if b then s i else t i) (i, false) hp2 ?_ l).2 ?_
        · rw [← hheight]
          exact h2
        · rw [hre_in t i] at hl
          exact hl
      · intro hmem
        have hmem₂ : p₂ ∈ bandEnds (fun i => verticalBand (lam₂.arcCurve (g i) (y i))
            (fun _ => arcEndHeight η (ends i)) r) (fun i b => if b then s i else t i) l := hmem
        obtain ⟨⟨i, b⟩, hl, h1, h2⟩ := exists_of_mem_bandEnds_verticalBand
          (fun i => lam₂.arcCurve (g i) (y i)) (fun i _ => arcEndHeight η (ends i)) hr hmem₂
        have h1' : p₂.1 = lam₂.arcCurve (g i) (y i) (endParam b) := h1
        rw [h1'] at hglue
        obtain ⟨hb, hp1⟩ := hyglued i (endParam b) (hemem _) p₁.1 hglue
        cases b
        · refine (IsTangleParam.mem_bandEnds_verticalBand_iff
            (γ := fun j => lam.arcCurve (f j) (x j)) (η := η) hηB hr (restate σ ends t)
            (ends i) hp1 ?_ l).2 ?_
          · rw [hheight]
            exact h2
          · rw [hre_in t i]
            exact hl
        · exact absurd hb one_ne_zero

end Skein
