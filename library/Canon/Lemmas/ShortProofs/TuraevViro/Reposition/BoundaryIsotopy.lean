/-
An isotopy of the boundary of a compact manifold gives a homeomorphism of the manifold.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Isotopies of the boundary extend

An isotopy of the boundary of a compact topological manifold that ends at the identity, played out
in a thin collar, gives a homeomorphism of the manifold: the start of the isotopy on the boundary
and the identity near any finitely many given inner points.

## Main results

* `ShortProofs.TuraevViroExtended.exists_homeomorph_of_boundaryIsotopy`
-/

open Set Filter Topology TopManifold
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- **An isotopy of the boundary extends** to a homeomorphism which is the identity near given
inner points. -/
theorem exists_homeomorph_of_boundaryIsotopy (hX : IsTopologicalManifold n X)
    (G : I → boundary n X → boundary n X) (hG : Continuous fun p : I × boundary n X => G p.1 p.2)
    (hbij : ∀ t, Function.Bijective (G t)) (h1 : ∀ y, G 1 y = y) {F : Set X} (hF : F.Finite)
    (hFi : Disjoint F (boundary n X)) :
    ∃ H : X ≃ₜ X, (∀ y : boundary n X, H y = G 0 y) ∧ ∀ x ∈ F, ∀ᶠ z in 𝓝 x, H z = z := by
  classical
  have : T2Space X := hX.t2Space
  obtain ⟨k, hk, hk0, hkb, hkopen⟩ := exists_boundaryCollar hX
  have : CompactSpace (boundary n X) :=
    isCompact_iff_compactSpace.1 (isClosed_boundary_of_forall_exists_chart
      fun x => hX.exists_halfSpace_chart x).isCompact
  -- a height below which the collar has none of the given points
  have hfin : ((fun p : boundary n X × I => (p.2 : ℝ)) '' (k ⁻¹' F)).Finite :=
    (hF.preimage hk.injective.injOn).image _
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl 0 (by
    rintro ⟨⟨y, t⟩, hp, ht : (t : ℝ) = 0⟩
    rw [show t = 0 from Subtype.ext ht, mem_preimage, hk0] at hp
    exact disjoint_left.1 hFi hp y.2)
  set ε := min ε₀ 1 / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min hε₀ one_pos)
  have hε1 : ε < 1 := by linarith [min_le_right ε₀ 1]
  have hεF : ∀ p, k p ∈ F → ε < p.2 := fun p hp => by
    by_contra h
    refine hball ?_ ⟨p, hp, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg p.2.2.1]
    linarith [not_lt.1 h, min_le_left ε₀ 1]
  -- the isotopy on the collar
  let s : I → I := fun t => projIcc 0 1 zero_le_one ((t : ℝ) / ε)
  have hs : Continuous s := continuous_projIcc.comp (continuous_subtype_val.div_const ε)
  have hs0 : s 0 = 0 := by simp [s, projIcc_left]
  have hs1 : ∀ t : I, ε ≤ t → s t = 1 := fun t ht => by
    simp only [s, projIcc_of_right_le zero_le_one ((one_le_div hε).2 ht)]
    rfl
  let Φ : boundary n X × I → boundary n X × I := fun p => (G (s p.2) p.1, p.2)
  have hΦc : Continuous Φ :=
    (hG.comp ((hs.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd
  have hΦb : Function.Bijective Φ := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk_inj.1 h
      rw [h₂] at h₁
      exact Prod.ext ((hbij _).1 h₁) h₂
    · obtain ⟨y, hy⟩ := (hbij (s q.2)).2 q.1
      exact ⟨(y, q.2), Prod.ext hy rfl⟩
  have hΦid : ∀ p : boundary n X × I, ε ≤ p.2 → Φ p = p := fun p hp =>
    Prod.ext (by show G (s p.2) p.1 = p.1; rw [hs1 _ hp, h1]) rfl
  let H : X → X := Function.extend k (k ∘ Φ) id
  have hHk : ∀ p, H (k p) = k (Φ p) := fun p => hk.injective.extend_apply _ _ p
  have hHout : ∀ x, x ∉ k '' {p | (p.2 : ℝ) < ε} → H x = x := fun x hx => by
    by_cases hr : ∃ p, k p = x
    · obtain ⟨p, rfl⟩ := hr
      rw [hHk, hΦid p (not_lt.1 fun h => hx ⟨p, h, rfl⟩)]
    · exact Function.extend_apply' _ _ _ hr
  have hopen : IsOpen (k '' {p | (p.2 : ℝ) < ε}) := by
    obtain ⟨V, hV, hVe⟩ := hk.isInducing.isOpen_iff.1
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const :
        IsOpen {p : boundary n X × I | (p.2 : ℝ) < ε})
    have heq : k '' {p | (p.2 : ℝ) < ε} = V ∩ k '' {p | (p.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hVe.symm.subset hp, p, lt_trans hp hε1, rfl⟩
      · rintro ⟨hx, p, -, rfl⟩
        exact ⟨p, hVe.subset hx, rfl⟩
    rw [heq]
    exact hV.inter hkopen
  have hHc : Continuous H := by
    rw [← continuousOn_univ, ← union_compl_self (k '' {p | (p.2 : ℝ) < ε})]
    refine ((ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hHout)
      hk.isClosed_range hopen.isClosed_compl)).mono
        (union_subset_union_left _ (image_subset_range _ _))
    refine continuousOn_iff_continuous_domRestrict.2
      (hk.isEmbedding.toHomeomorph.comp_continuous_iff'.1 ?_)
    exact (k.continuous.comp hΦc).congr fun p => (hHk p).symm
  have hHb : Function.Bijective H := by
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · by_cases hx : ∃ p, k p = x <;> by_cases hx' : ∃ p, k p = x'
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨p', rfl⟩ := hx'
        rw [hHk, hHk] at h
        rw [hΦb.1 (hk.injective h)]
      · obtain ⟨p, rfl⟩ := hx
        rw [hHk, show H x' = x' from Function.extend_apply' _ _ _ hx'] at h
        exact absurd ⟨_, h⟩ hx'
      · obtain ⟨p', rfl⟩ := hx'
        rw [hHk, show H x = x from Function.extend_apply' _ _ _ hx] at h
        exact absurd ⟨_, h.symm⟩ hx
      · rwa [show H x = x from Function.extend_apply' _ _ _ hx,
          show H x' = x' from Function.extend_apply' _ _ _ hx'] at h
    · by_cases hz : ∃ p, k p = z
      · obtain ⟨p, rfl⟩ := hz
        obtain ⟨q, rfl⟩ := hΦb.2 p
        exact ⟨k q, hHk q⟩
      · exact ⟨z, Function.extend_apply' _ _ _ hz⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hHb) hHc,
    fun y => ?_, fun x hx => ?_⟩
  · show H y = _
    have h := hHk (y, 0)
    simp only [Φ, hs0, hk0] at h
    exact h
  · have hclosed : IsClosed (k '' {p | (p.2 : ℝ) ≤ ε}) :=
      (((isClosed_le (continuous_subtype_val.comp continuous_snd)
        continuous_const).isCompact).image k.continuous).isClosed
    have hxn : x ∉ k '' {p | (p.2 : ℝ) ≤ ε} := by
      rintro ⟨p, hp, rfl⟩
      exact (hεF p hx).not_ge hp
    filter_upwards [hclosed.isOpen_compl.mem_nhds hxn] with z hz
    exact hHout z fun ⟨p, hp, e⟩ => hz ⟨p, le_of_lt (α := ℝ) hp, e⟩

end ShortProofs.TuraevViroExtended

end
