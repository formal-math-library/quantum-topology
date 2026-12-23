/-
The sector in which a side of a graph turns round a vertex.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Winding
import Canon.Lemmas.Surface.FanCorner

/-!
# Corners on a side

Where an arc of a side ends and the next one on this side begins, the germs of the surface in the
open solid torus go into one sector of each fan at the vertex, and the two arcs arrive along the
two rays of this sector. So different corners have different sectors.

## Main results

* `Manifold3.SeifertIsotopy.IsGraphSide.exists_cornerSector`
-/

open Set Function Topology Filter Port Surface
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {S : Type} [TopologicalSpace S] {M : Type*} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {c : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t : ℤ}

/-- The arc comes at the time `ε₀` to the centre of `e` along the ray of `v`. -/
def IsRayEnd (e : ℂ → S) (a : C(I, S)) (ε₀ : I) (v : ℂ) : Prop :=
  (∀ᶠ s in 𝓝 ε₀, 0 < s → s < 1 → ∃ x : ℝ, 0 < x ∧ a s = e ((x : ℂ) * v)) ∧
    ∀ N ∈ 𝓝 ε₀, ∃ ρ > 0, ∀ x ∈ Ioc (0 : ℝ) ρ,
      ∃ s ∈ N, 0 < s ∧ s < 1 ∧ a s = e ((x : ℂ) * v)

/-- The corner after the arc `l` is the sector of `u` in the fan `e`. -/
structure IsCornerSector (j : C(S, M)) (c : ZMod n → C(I, S)) (Φ : C(SolidTorus, M))
    (b : ℤ → C(I, Cover)) (sh : ℤ) (e : ℂ → S) (k : ℕ) (l : ℤ) (u : ℂ) : Prop where
  pow_eq : u ^ k = 1
  centre_in : c l 1 = e 0
  centre_out : c (l + sh : ℤ) 0 = e 0
  rays : (IsRayEnd e (c l) 1 u ∧ IsRayEnd e (c (l + sh : ℤ)) 0 (u * rayStep k)) ∨
    (IsRayEnd e (c l) 1 (u * rayStep k) ∧ IsRayEnd e (c (l + sh : ℤ)) 0 u)
  germs : ∀ᶠ x in 𝓝[sideTrace j Φ] b (l + sh) 0, Φ (coverMap x) ∈ j '' (e '' sector k u)

/-- Different corners have different sectors. -/
theorem IsCornerSector.injective {e : ℂ → S} {k : ℕ} {l l' : ℤ} {u : ℂ} (hP : IsArcGraph P c)
    (h : IsCornerSector j c Φ b sh e k l u) (h' : IsCornerSector j c Φ b sh e k l' u) :
    (l : ZMod n) = l' := by
  by_contra hne
  rcases h.rays with ⟨hi, -⟩ | ⟨hi, -⟩ <;> rcases h'.rays with ⟨hi', ho'⟩ | ⟨hi', ho'⟩ <;>
    first
      | exact hP.ray_germ_injective (Or.inl hne) hi.2 hi'.2
      | exact hP.ray_germ_injective (Or.inr one_ne_zero) hi.2 ho'.2

namespace IsGraphSide

variable [T2Space M] [T2Space S] [NeZero n] (h : IsGraphSide j P c U Φ b sh q t)
  (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
include h hP hj hends

/-- **Each corner is a sector.** -/
theorem exists_cornerSector {e : ℂ → S} {k : ℕ} (he : IsFan (graph P c) e k) (l : ℤ)
    (hl : c (l + sh : ℤ) 0 = e 0) : ∃ u, IsCornerSector j c Φ b sh e k l u := by
  have hk := he.two_le
  have hec := he.isOpenEmbedding.continuous
  have heP : e 0 ∈ P := hl ▸ (hP.ends _).1
  have hin : c l 1 = e 0 := hj.injective (by
    rw [← h.lift l 1, h.glue, coverMap_shift, h.lift, hl])
  set x₀ := b (l + sh) 0
  obtain ⟨O, hO, hOe⟩ := hj.isInducing.isOpen_iff.1 he.isOpenEmbedding.isOpen_range
  obtain ⟨W, hWO, hWo, hxW, hWc, hWne⟩ := h.exists_cover_nhds hP hj hends (l + sh) 0
    (N := (fun x => Φ (coverMap x)) ⁻¹' O)
    ((Φ.continuous.comp coverMap.continuous).continuousAt.preimage_mem_nhds (hO.mem_nhds (by
      show Φ (coverMap (b (l + sh) 0)) ∈ O
      rw [h.lift]
      exact hOe.ge (hl ▸ mem_range_self 0))))
  -- the germs are in one sector
  set J : Set ℂ := {z | j (e z) ∈ (fun x => Φ (coverMap x)) '' (W ∩ sideTrace j Φ)}
  have hJim : (fun z => j (e z)) '' J = (fun x => Φ (coverMap x)) '' (W ∩ sideTrace j Φ) := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := hx.2.2
    obtain ⟨z, rfl⟩ : y ∈ range e := hOe.le (show j y ∈ O from hy ▸ hWO hx.1)
    exact ⟨z, hy⟩
  have hind : IsInducing fun z => j (e z) :=
    hj.isInducing.comp he.isOpenEmbedding.isInducing
  have hJc : IsPreconnected J := hind.isPreconnected_image.1
    (hJim ▸ hWc.image _ (Φ.continuous.comp coverMap.continuous).continuousOn)
  have hJstar : ∀ z ∈ J, z ∉ Surface.star k := by
    rintro z ⟨x, hx, hxz⟩ hs
    exact h.notMem_graph_of_mem_sideTrace hends hx.2 hxz.symm ((he.mem_iff z).2 hs)
  obtain ⟨z₀, hz₀⟩ : J.Nonempty := image_nonempty.1 (hJim ▸ hWne.image _)
  obtain ⟨u, hu, hz₀u⟩ := exists_mem_sector hk (hJstar z₀ hz₀)
  have hJu : J ⊆ sector k u := by
    refine hJc.subset_left_of_subset_union (isOpen_sector k u)
      (isOpen_biUnion (s := {v : ℂ | v ^ k = 1 ∧ v ≠ u}) (f := sector k) fun v _ =>
        isOpen_sector k v) ?_ ?_ ⟨z₀, hz₀, hz₀u⟩
    · exact disjoint_iUnion₂_right.2 fun v hv => disjoint_left.2 fun z hzu hzv =>
        hv.2 (eq_of_mem_sector hk hv.1 hu hzv hzu)
    · intro z hz
      obtain ⟨v, hv, hzv⟩ := exists_mem_sector hk (hJstar z hz)
      by_cases hvu : v = u
      · exact Or.inl (hvu ▸ hzv)
      · exact Or.inr (mem_biUnion (show v ∈ {v | v ^ k = 1 ∧ v ≠ u} from ⟨hv, hvu⟩) hzv)
  have hWu : ∀ x ∈ W ∩ sideTrace j Φ, Φ (coverMap x) ∈ j '' (e '' sector k u) := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := hJim.ge (mem_image_of_mem _ hx)
    exact ⟨e z, mem_image_of_mem e (hJu hz), hzx⟩
  -- an end over the corner arrives along a ray beside it
  have hside : ∀ (m i : ℤ) (ε₀ : I) (v : ℂ), b m ε₀ = shift i x₀ → v ^ k = 1 →
      IsRayEnd e (c m) ε₀ v → v = u ∨ v = u * rayStep k := by
    intro m i ε₀ v hb hv hend
    have hev := hend.1.and ((b m).continuous.continuousAt.preimage_mem_nhds
      (((shift i).isOpenMap W hWo).mem_nhds (hb ▸ mem_image_of_mem _ hxW)))
    obtain ⟨ρ, hρ, hρs⟩ := hend.2 _ hev
    obtain ⟨s, ⟨-, hsW⟩, -, -, hs⟩ := hρs ρ ⟨hρ, le_rfl⟩
    refine eq_or_eq_of_mem_closure_sector hk hu hv hρ ?_
    rw [he.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, mem_preimage, ← hs,
      mem_closure_iff_nhds]
    intro N hN
    rw [hj.isInducing.nhds_eq_comap, mem_comap] at hN
    obtain ⟨N', hN', hNN⟩ := hN
    have := h.neBot_sideTrace hP hj hends m s
    obtain ⟨x, ⟨⟨y, hy, rfl⟩, hxN⟩, hxT⟩ := Filter.nonempty_of_mem
      (f := 𝓝[sideTrace j Φ] b m s) (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem
        (((shift i).isOpenMap W hWo).mem_nhds hsW)
        ((Φ.continuous.comp coverMap.continuous).continuousAt.preimage_mem_nhds
          (show N' ∈ 𝓝 (Φ (coverMap (b m s))) by rw [h.lift]; exact hN')))) self_mem_nhdsWithin)
    obtain ⟨p, hp, hpx⟩ := hWu y ⟨hy, mem_sideTrace_shift_iff.1 hxT⟩
    refine ⟨p, hNN (show j p ∈ N' from ?_), hp⟩
    rw [hpx, ← coverMap_shift i y]
    exact hxN
  obtain ⟨v₁, hv₁, hi⟩ : ∃ v, v ^ k = 1 ∧ IsRayEnd e (c l) 1 v :=
    (hP.exists_ray_germ he heP hin).imp fun v hv => ⟨hv.1, hv.2.1, hv.2.2⟩
  obtain ⟨v₀, hv₀, ho⟩ : ∃ v, v ^ k = 1 ∧ IsRayEnd e (c (l + sh : ℤ)) 0 v :=
    (hP.exists_ray_germ he heP hl).imp fun v hv => ⟨hv.1, hv.2.1, hv.2.2⟩
  have hne : v₁ ≠ v₀ := fun heq =>
    hP.ray_germ_injective (Or.inr one_ne_zero) hi.2 (heq ▸ ho.2)
  refine ⟨u, hu, hin, hl, ?_, ?_⟩
  · rcases hside l t 1 v₁ (h.glue l) hv₁ hi with h1 | h1 <;>
      rcases hside (l + sh) 0 0 v₀ (shift_zero _).symm hv₀ ho with h0 | h0
    · exact absurd (h1.trans h0.symm) hne
    · exact Or.inl ⟨h1 ▸ hi, h0 ▸ ho⟩
    · exact Or.inr ⟨h1 ▸ hi, h0 ▸ ho⟩
    · exact absurd (h1.trans h0.symm) hne
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hxW), self_mem_nhdsWithin]
      with x hx hx' using hWu x ⟨hx, hx'⟩

end IsGraphSide

end Manifold3.SeifertIsotopy

end
