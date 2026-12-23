/-
Maps and isomorphisms of bifolds over part of the space beneath.
-/
import Canon.InstantonFloer.Webs.Bifold

/-!
# Isomorphisms of bifolds

A map of the space beneath two bifolds is a map of bifolds over a set if it lifts there to smooth
maps of the chart domains.  A homeomorphism is an isomorphism over a set if it and its inverse are
such maps.  Two bifolds made from one foam by normal coordinates are isomorphic away from the
tetrahedral points, but in general not at these.

## Main definitions

* `WebFoams.IsBifoldMapOn`: maps of bifolds over a set.
* `WebFoams.IsBifoldIsoOn`: isomorphisms of bifolds over a set.
* `WebFoams.tetrahedralPoints`: the points of a 4-dimensional bifold with the largest local group.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' S'' : Set M} {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I M S'}
  {A'' : BifoldAtlas n I M S''} {U V : Set M}

/-- Over the set `U` the map `h` is smooth in the charts of the two bifolds: points of chart domains
over a point of `U` and over its image are matched by a smooth map between neighbourhoods that lies
over `h`. -/
def IsBifoldMapOn (A : BifoldAtlas n I M S) (A' : BifoldAtlas n I M S') (U : Set M) (h : M → M) :
    Prop :=
  ∀ i j, ∀ x ∈ A.domain i, ∀ y ∈ A'.domain j, A.chart i x ∈ U → h (A.chart i x) = A'.chart j y →
    ∃ (V : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen V ∧ x ∈ V ∧ V ⊆ A.domain i ∧ ψ x = y ∧
      MapsTo ψ V (A'.domain j) ∧ ContDiffOn ℝ ∞ ψ V ∧ ∀ r ∈ V, A'.chart j (ψ r) = h (A.chart i r)

/-- The identity is a map of bifolds. -/
theorem isBifoldMapOn_id (A : BifoldAtlas n I M S) (U : Set M) : IsBifoldMapOn A A U id :=
  fun i j x hx y hy _ => A.exists_lift i j x hx y hy

/-- A map of bifolds over a set is one over each smaller set. -/
theorem IsBifoldMapOn.mono {h : M → M} (hh : IsBifoldMapOn A A' V h) (hU : U ⊆ V) :
    IsBifoldMapOn A A' U h :=
  fun i j x hx y hy hp => hh i j x hx y hy (hU hp)

/-- Maps of bifolds may be composed. -/
theorem IsBifoldMapOn.comp {h k : M → M} (hk : IsBifoldMapOn A' A'' V k)
    (hh : IsBifoldMapOn A A' U h) (hU : MapsTo h U V) : IsBifoldMapOn A A'' U (k ∘ h) := by
  intro i l x hx z hz hp hxz
  obtain ⟨j, y, hy, hxy⟩ := A'.exists_chart (h (A.chart i x))
  obtain ⟨W, ψ, hW, hxW, hWi, hψx, hψW, hψ, hψc⟩ := hh i j x hx y hy hp hxy.symm
  obtain ⟨W', χ, hW', hyW', -, hχy, hχW', hχ, hχc⟩ :=
    hk j l y hy z hz (hxy ▸ hU hp) ((congrArg k hxy).trans hxz)
  have hm : MapsTo ψ (W ∩ ψ ⁻¹' W') W' := fun r hr => hr.2
  refine ⟨W ∩ ψ ⁻¹' W', χ ∘ ψ, hψ.continuousOn.isOpen_inter_preimage hW hW',
    ⟨hxW, mem_preimage.2 (hψx ▸ hyW')⟩, fun r hr => hWi hr.1, (congrArg χ hψx).trans hχy,
    hχW'.comp hm, hχ.comp (hψ.mono inter_subset_left) hm, fun r hr => ?_⟩
  exact (hχc _ hr.2).trans (congrArg k (hψc r hr.1))

/-- Over the set `U` the homeomorphism `h` is an isomorphism of the two bifolds. -/
def IsBifoldIsoOn (A : BifoldAtlas n I M S) (A' : BifoldAtlas n I M S') (U : Set M) (h : M ≃ₜ M) :
    Prop :=
  IsBifoldMapOn A A' U h ∧ IsBifoldMapOn A' A (h '' U) h.symm

/-- The identity is an isomorphism of bifolds. -/
theorem isBifoldIsoOn_refl (A : BifoldAtlas n I M S) (U : Set M) :
    IsBifoldIsoOn A A U (Homeomorph.refl M) :=
  ⟨isBifoldMapOn_id A U, isBifoldMapOn_id A _⟩

/-- An isomorphism of bifolds over a set is one over each smaller set. -/
theorem IsBifoldIsoOn.mono {h : M ≃ₜ M} (hh : IsBifoldIsoOn A A' V h) (hU : U ⊆ V) :
    IsBifoldIsoOn A A' U h :=
  ⟨hh.1.mono hU, hh.2.mono (image_mono hU)⟩

/-- The inverse of an isomorphism of bifolds is one. -/
theorem IsBifoldIsoOn.symm {h : M ≃ₜ M} (hh : IsBifoldIsoOn A A' U h) :
    IsBifoldIsoOn A' A (h '' U) h.symm :=
  ⟨hh.2, by simpa [image_image] using hh.1⟩

/-- Isomorphisms of bifolds may be composed. -/
theorem IsBifoldIsoOn.trans {h k : M ≃ₜ M} (hh : IsBifoldIsoOn A A' U h)
    (hk : IsBifoldIsoOn A' A'' V k) (hU : MapsTo h U V) : IsBifoldIsoOn A A'' U (h.trans k) := by
  refine ⟨hk.1.comp hh.1 hU, hh.2.comp (hk.2.mono ?_) ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem k (hU hp)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, (k.symm_apply_apply _).symm⟩

/-- The points with the largest local group, of order eight: over a foam the tetrahedral points. -/
def tetrahedralPoints {S : Set M} (A : BifoldAtlas 4 I M S) : Set M :=
  {p | ∃ i, (0 : Coord 4) ∈ A.domain i ∧ A.chart i 0 = p ∧ A.axes i = Finset.univ}

end WebFoams
