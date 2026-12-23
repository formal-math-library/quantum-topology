/-
The boundary of a 3-manifold cut along a surface.
-/
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The boundary of a cut manifold

A collar of a surface `S` in a 3-manifold `M` is an open embedding of `S × ℝ`. What it leaves
outside `S × (-1, 1)` has as boundary the points on `∂M` and the two ends `S × {-1}`, `S × {1}`.

## Main results

* `TopManifold.IsTopologicalManifold.isClosed_boundary`: the boundary of a manifold is closed.
* `Manifold3.boundary_compl_band`: the boundary of the cut manifold.
-/

open Set Topology

namespace TopManifold

/-- The boundary of a manifold is closed. -/
theorem IsTopologicalManifold.isClosed_boundary {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    (h : IsTopologicalManifold n X) : IsClosed (TopManifold.boundary n X) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hΨ : ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
    by_contra hno
    exact hx ((h.mem_boundary_iff x).2 hno)
  obtain ⟨Ψ, hΨ⟩ := hΨ
  filter_upwards [Ψ.open_source.mem_nhds hΨ] with y hy
  exact notMem_boundary_of_mem_source Ψ hy

end TopManifold

namespace Manifold3

open TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- The closed half line is the half-space of dimension one. -/
private theorem exists_chart_Ici (a : ℝ) (t : Ici a) :
    ∃ Φ : OpenPartialHomeomorph (Ici a) (EuclideanHalfSpace 1), t ∈ Φ.source ∧
      ((Φ t).1 0 = 0 ↔ (t : ℝ) = a) := by
  let e : Ici a ≃ₜ EuclideanHalfSpace 1 :=
    { toFun := fun x => ⟨EuclideanSpace.single 0 ((x : ℝ) - a), by
        simpa using mem_Ici.1 x.2⟩
      invFun := fun v => ⟨v.1 0 + a, by
        have := v.2
        simpa using this⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by
        ext i
        fin_cases i
        simp)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i
          simpa [Pi.sub_def] using continuous_subtype_val.sub continuous_const)
      continuous_invFun := by fun_prop }
  exact ⟨e.toOpenPartialHomeomorph, mem_univ _, by simp [e, sub_eq_zero]⟩

/-- **The boundary of a cut manifold** is the part of the old boundary and the two ends. -/
theorem boundary_compl_band {S : Set M}
    (hS : TopManifold.IsTopologicalManifold 2 S) {c : S × ℝ → M} (hc : IsOpenEmbedding c)
    (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
    (hZ : TopManifold.IsTopologicalManifold 3 ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    boundary 3 ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ =
      Subtype.val ⁻¹' (boundary 3 M ∪ c '' {p | p.2 = -1 ∨ p.2 = 1}) := by
  set Z := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ
  -- off the closed band
  set O : Set M := (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ
  have hOZ : O ⊆ Z := compl_subset_compl.2 (image_mono fun p hp => Ioo_subset_Icc_self hp)
  have hOfun : IsOpenEmbedding (Set.inclusion hOZ) :=
    ⟨IsEmbedding.inclusion hOZ, by
      rw [range_inclusion]
      exact hcl.isOpen_compl.preimage continuous_subtype_val⟩
  have hoff : ∀ z : Z, (z : M) ∈ O → (z ∈ boundary 3 Z ↔ (z : M) ∈ boundary 3 M) := fun z hz => by
    rw [show z = Set.inclusion hOZ ⟨z, hz⟩ from Subtype.ext rfl,
      mem_boundary_iff_of_isOpenEmbedding hOfun,
      ← mem_boundary_iff_of_isOpenEmbedding hcl.isOpen_compl.isOpenEmbedding_subtypeVal]
  -- the ends
  have hends : ∀ (y : S) (σ : ℝ), σ = -1 ∨ σ = 1 → ∀ hz : c (y, σ) ∈ Z,
      (⟨c (y, σ), hz⟩ : Z) ∈ boundary 3 Z := by
    intro y σ hσ hz
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let g : S × Ici (1 : ℝ) → Z := fun p => ⟨c (p.1, σ * p.2), by
      rintro ⟨q, hq, e⟩
      obtain rfl := hc.injective e
      have h1 : (1 : ℝ) ≤ p.2 := p.2.2
      rcases hσ with rfl | rfl <;> simp only [mem_ofPred_eq, mem_Ioo] at hq <;> linarith [hq.1, hq.2]⟩
    have hg : IsOpenEmbedding g := by
      refine ⟨?_, ?_⟩
      · refine (IsEmbedding.subtypeVal.of_comp_iff).1 ?_
        exact hc.isEmbedding.comp (IsEmbedding.id.prodMap
          ((Homeomorph.mulLeft₀ σ (by intro h; simp [h] at hσ2)).isEmbedding.comp
            IsEmbedding.subtypeVal))
      · have : range g = Subtype.val ⁻¹' (c '' {p | 0 < σ * p.2}) := by
          ext z
          constructor
          · rintro ⟨p, rfl⟩
            refine ⟨(p.1, σ * p.2), ?_, rfl⟩
            show 0 < σ * (σ * (p.2 : ℝ))
            rw [← mul_assoc, hσ2, one_mul]
            exact zero_lt_one.trans_le p.2.2
          · rintro ⟨⟨y', s⟩, hs, e⟩
            have h1 : (1 : ℝ) ≤ σ * s := by
              by_contra! hlt
              refine z.2 ⟨(y', s), ?_, e⟩
              have hs' : 0 < σ * s := hs
              rcases hσ with rfl | rfl <;> simp only [mem_ofPred_eq, mem_Ioo] <;>
                constructor <;> linarith
            refine ⟨(y', ⟨σ * s, h1⟩), Subtype.ext ?_⟩
            show c (y', σ * (σ * s)) = z
            rw [← mul_assoc, hσ2, one_mul, e]
        rw [this]
        exact (hc.isOpenMap _ (isOpen_lt continuous_const
          (continuous_const.mul continuous_snd))).preimage continuous_subtype_val
    have hmid : ∀ y' : S, y' ∉ boundary 2 S → g (y', ⟨1, mem_Ici.2 le_rfl⟩) ∈ boundary 3 Z := by
      intro y' hy'
      rw [mem_boundary_iff_of_isOpenEmbedding hg]
      obtain hΦ : ∃ Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), y' ∈ Φ.source := by
        obtain h | ⟨Φ, hΦ, h0⟩ := hS.exists_chart y'
        exacts [h, absurd ⟨Φ, hΦ, h0⟩ hy']
      obtain ⟨Ψ, hΨ, hΨ0⟩ := exists_chart_Ici 1 ⟨1, mem_Ici.2 le_rfl⟩
      have hk : (y', (⟨1, mem_Ici.2 le_rfl⟩ : Ici (1 : ℝ))) ∈ boundary (2 + 1) (S × Ici (1 : ℝ)) :=
        (mem_boundary_prod_iff' hΦ ⟨Ψ, hΨ⟩).2
          ((mem_boundary_iff_of_mem_source Ψ hΨ).2 (hΨ0.2 rfl))
      exact hk
    have hg1 : ∀ y' : S, (g (y', ⟨1, mem_Ici.2 le_rfl⟩) : M) = c (y', σ) := fun y' => by simp [g]
    rw [show (⟨c (y, σ), hz⟩ : Z) = g (y, ⟨1, mem_Ici.2 le_rfl⟩) from Subtype.ext (hg1 y).symm]
    by_cases hy : y ∈ boundary 2 S
    swap
    · exact hmid y hy
    -- points further out over a rim point are old boundary points
    have hclosed : IsClosed (g ⁻¹' boundary 3 Z) :=
      hZ.isClosed_boundary.preimage hg.continuous
    have hsub : ({y} : Set S) ×ˢ Ioi (⟨1, mem_Ici.2 le_rfl⟩ : Ici (1 : ℝ)) ⊆
        g ⁻¹' boundary 3 Z := by
      rintro ⟨y', t⟩ ⟨rfl, ht⟩
      have ht1 : (1 : ℝ) < t := ht
      have hzO : (g (y', t) : M) ∈ O := by
        rintro ⟨q, hq, e⟩
        obtain rfl := hc.injective e
        rcases hσ with rfl | rfl <;> simp only [mem_ofPred_eq, mem_Icc] at hq <;>
          linarith [hq.1, hq.2]
      refine (hoff _ hzO).2 ?_
      show c (y', σ * t) ∈ boundary 3 M
      rw [mem_boundary_iff_of_isOpenEmbedding hc]
      exact (mem_boundary_prod_iff (k := 2) (m := 1) (let ⟨Φ, hΦ, _⟩ := hy; ⟨Φ, hΦ⟩)
        ⟨(EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
          (Homeomorph.funUnique (Fin 1) ℝ) |>.symm.toOpenPartialHomeomorph, mem_univ _⟩).2 hy
    exact hclosed.closure_subset_iff.2 hsub (by
      rw [closure_prod_eq]
      refine ⟨subset_closure rfl, ?_⟩
      rw [closure_subtype, mem_closure_iff_seq_limit]
      exact ⟨fun n => 1 + 1 / (n + 1), fun n => ⟨⟨1 + 1 / (n + 1), by
        show (1 : ℝ) ≤ _; simp; positivity⟩, by show (1 : ℝ) < _; simp; positivity, rfl⟩,
        by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)⟩)
  ext z
  by_cases hz : (z : M) ∈ O
  · simp only [mem_preimage, mem_union, hoff z hz]
    exact ⟨Or.inl, fun h => h.resolve_right fun ⟨p, hp, e⟩ => hz ⟨p, by
      rcases hp with h | h <;> simp [h], e⟩⟩
  · obtain ⟨⟨y, s⟩, hs, e⟩ := not_not.1 hz
    have hσ : s = -1 ∨ s = 1 := by
      by_contra! hne
      exact z.2 ⟨(y, s), ⟨lt_of_le_of_ne hs.1 hne.1.symm, lt_of_le_of_ne hs.2 hne.2⟩, e⟩
    refine iff_of_true ?_ (Or.inr ⟨(y, s), hσ, e⟩)
    rw [show z = ⟨c (y, s), e ▸ z.2⟩ from Subtype.ext e.symm]
    exact hends y s hσ _

end Manifold3
