/-
Points of cells in glued spaces.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CentralModels
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors

/-!
# Points of the central cells in the glued space

A point with at most one vanishing coordinate has the image of itself and of its mate alone.  So
the glued image of cells off the edges is known when the hexagons in the faces are.  Two maps of a
compact space with the same fibres have homeomorphic images.

## Main results

* `NormalSurfaces.mk_eq_mk_iff_of_face`, `NormalSurfaces.exists_homeomorph_range`.
* `NormalSurfaces.prism_pair_disjoint`, `NormalSurfaces.prism_zero_coord`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- Two continuous maps of a compact space with the same fibres have homeomorphic images. -/
theorem exists_homeomorph_range {A X Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {f₁ : A → X} {f₂ : A → Y}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h : ∀ a b, f₁ a = f₁ b ↔ f₂ a = f₂ b) :
    ∃ Φ : range f₁ ≃ₜ range f₂, ∀ a, (Φ ⟨f₁ a, mem_range_self a⟩ : Y) = f₂ a := by
  let p : A → range f₁ × range f₂ := fun a => (⟨f₁ a, mem_range_self a⟩, ⟨f₂ a, mem_range_self a⟩)
  have hp : Continuous p := (h₁.subtype_mk _).prodMk (h₂.subtype_mk _)
  have : CompactSpace (range p) := isCompact_iff_compactSpace.1 (isCompact_range hp)
  have hb₁ : Function.Bijective fun z : range p => z.1.1 := by
    refine ⟨?_, fun ⟨_, a, rfl⟩ => ⟨⟨p a, mem_range_self a⟩, rfl⟩⟩
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext he (Subtype.ext ((h a b).1 he')))
  have hb₂ : Function.Bijective fun z : range p => z.1.2 := by
    refine ⟨?_, fun ⟨_, a, rfl⟩ => ⟨⟨p a, mem_range_self a⟩, rfl⟩⟩
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext (Subtype.ext ((h a b).2 he')) he)
  let e₁ : range p ≃ₜ range f₁ :=
      (continuous_fst.comp continuous_subtype_val).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hb₁)
  let e₂ : range p ≃ₜ range f₂ :=
      (continuous_snd.comp continuous_subtype_val).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hb₂)
  refine ⟨e₁.symm.trans e₂, fun a => ?_⟩
  have h₃ : e₁.symm ⟨f₁ a, mem_range_self a⟩ = ⟨p a, mem_range_self a⟩ :=
    e₁.symm_apply_eq.2 rfl
  rw [Homeomorph.trans_apply, h₃]
  rfl

variable {τ : Type} {g : TetrahedralGluing τ}

/-- The points with the image of a point that has at most one vanishing coordinate. -/
theorem mk_eq_mk_iff_of_face {p p' : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (hp : ∀ a b, (p.2 : Fin 4 → ℝ) a = 0 → (p.2 : Fin 4 → ℝ) b = 0 → a = b) :
    Quot.mk g.Glued p = Quot.mk g.Glued p' ↔ p' = p ∨ ∃ a, (p.2 : Fin 4 → ℝ) a = 0 ∧
      p' = ⟨(g.partner (p.1, a)).1, relabelPoint (g.vertexMap (p.1, a))⁻¹ p.2⟩ := by
  constructor
  · refine fun h => mem_of_mk_eq (S := {r | r = p ∨ ∃ a, (p.2 : Fin 4 → ℝ) a = 0 ∧
      r = ⟨(g.partner (p.1, a)).1, relabelPoint (g.vertexMap (p.1, a))⁻¹ p.2⟩}) ?_ (Or.inl rfl) h
    rintro r (rfl | ⟨a, ha, rfl⟩) s hrs
    · obtain ⟨a, ha⟩ := hrs.exists_eq_zero
      exact .inr ⟨a, ha, eq_of_glued_of_unique (fun c hc => hp c a hc ha) hrs⟩
    · have hm : ∀ c, (relabelPoint (g.vertexMap (p.1, a))⁻¹ p.2 : Fin 4 → ℝ) c = 0 →
          c = (g.partner (p.1, a)).2 := fun c hc => by
        rw [← g.vertexMap_self (p.1, a)]
        have := hp _ _ (by simpa using hc) ha
        simpa [Perm.inv_def, Equiv.symm_apply_eq] using this
      refine .inl ((eq_of_glued_of_unique hm hrs).trans ?_)
      simp only [Prod.mk.eta, g.partner_partner, g.vertexMap_partner]
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext c
      simp
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · rfl
    · exact Quot.sound ⟨a, ha, rfl, fun c => by simp⟩

variable {x : τ × Fin 10 → ℕ} {η ε : ℝ} {t : τ} {k : Fin 3} {c : Fin 4} {y : Fin 4 → ℝ}

/-- A central core has no point with two vanishing coordinates. -/
theorem core_zero_coord (hm : IsMargin x η ε) (hy : ∀ i, 0 ≤ coreForm x η ε t i y) {a b : Fin 4}
    (ha : y a = 0) (hb : y b = 0) : a = b := by
  by_contra hab
  have h := hy (.inr (.inr ⟨{a, b}, Finset.card_pair hab⟩))
  simp only [coreForm, Finset.sum_pair hab] at h
  linarith [hm.eps_pos]

/-- A point of a prism vanishes only at one of the two faces. -/
theorem prism_zero_coord (hm : IsMargin x η ε) (hy : ∀ i, 0 ≤ prismForm x η ε t k c i y)
    {a : Fin 4} (ha : y a = 0) :
    (a = c ∧ y (squareMate k c) ≠ 0) ∨ (a = squareMate k c ∧ y c ≠ 0) := by
  have h := hy (.inr (.inr (squareMate k c)))
  rw [prismForm_mate_strip] at h
  have hε := hm.eps_pos
  rcases eq_or_ne a c with rfl | hac
  · exact .inl ⟨rfl, fun e => by linarith⟩
  rcases eq_or_ne a (squareMate k c) with rfl | ham
  · exact .inr ⟨rfl, fun e => by linarith⟩
  · have h' := hy (.inr (.inr a))
    rw [(prismForm_other hac ham y).2] at h'
    linarith

/-- The prisms at the two sides of the squares are apart. -/
theorem prism_pair_disjoint (hm : IsMargin x η ε) (hQ : squares x t k ≠ 0) {c' : Fin 4}
    (hc : c' ≠ c) (hcm : c' ≠ squareMate k c) (hsum : y ∈ sumOne)
    (hy : ∀ i, 0 ≤ prismForm x η ε t k c i y) (hy' : ∀ i, 0 ≤ prismForm x η ε t k c' i y) :
    False := by
  have hmne : squareMate k c' ≠ c ∧ squareMate k c' ≠ squareMate k c :=
    (by decide : ∀ (k : Fin 3) (c c' : Fin 4), c' ≠ c → c' ≠ squareMate k c →
      squareMate k c' ≠ c ∧ squareMate k c' ≠ squareMate k c) k c c' hc hcm
  have h1 := hy (.inr (.inl (squareMate k c)))
  have h2 := hy' (.inr (.inl (squareMate k c')))
  rw [prismForm_mate_corner hc hcm hmne.1 hmne.2 (squareMate_ne k c').symm hsum] at h1
  rw [prismForm_mate_corner hc.symm hmne.1.symm hcm.symm hmne.2.symm (squareMate_ne k c).symm
    hsum] at h2
  have hs := (sum_prism_coords hc hcm hmne.1 hmne.2 (squareMate_ne k c').symm y).symm.trans hsum
  have hQ' : (1 : ℝ) ≤ squares x t k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hQ
  have e : (y c + y (squareMate k c) + y c' + y (squareMate k c')) *
      (squares x t k - 1 + 2 * η) = squares x t k - 1 + 2 * η := by rw [hs, one_mul]
  linarith [hm.eta_pos]

end NormalSurfaces
