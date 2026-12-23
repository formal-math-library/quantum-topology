/-
Diffeomorphisms isotopic to the identity in the two parts of the library.
-/
import Canon.Bridge.Proofs.Surface.MappingClass

/-!
# Diffeomorphisms isotopic to the identity

Let `S` be a compact oriented smooth manifold, possibly with boundary, and `P` a set of marked
points of `S`.

* `Surface.smoothIsotopicToOne o P` consists of the diffeomorphisms that are joined to the
  identity by a smooth isotopy whose stages fix the boundary pointwise and map `P` onto itself.
* `Canon.isotopicToIdSubgroup o' P'` consists of those that are joined to the identity by a smooth
  isotopy whose stages fix every point of `P'`; the boundary is free apart from `P'`.

When `P` is totally disconnected, in particular finite, the first group at `P` is the second at
`P ∪ ∂S`, as subgroups of the group of all self-homeomorphisms of `S`.  For a manifold without
boundary the marked sets are the same.

## Main results

* `Published3.Links.smoothIsotopicToOne_iff`: the two conditions on one diffeomorphism.
* `Published3.Links.map_smoothIsotopicToOne_eq`: the two groups, with boundary.
* `Published3.Links.map_smoothIsotopicToOne_eq_of_boundaryless`: the same without boundary.
-/

open scoped Manifold ContDiff

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {P : Set S}

/-- A diffeomorphism that fixes the boundary pointwise and maps `P` onto itself maps `P ∪ ∂S` onto
itself: it belongs to the group of the other part of the library for the marked set `P ∪ ∂S`. -/
theorem mem_markedDiffeomorphismGroup {f : S ≃ₜ S} (hf : f ∈ Surface.diffeoGroup o P) :
    f ∈ Canon.markedDiffeomorphismGroup o.toOther (P ∪ I.boundary S) := by
  refine ⟨⟨hf.1.1.1, hf.1.1.2.1⟩, (o.preserves_toOther_iff o f).2 hf.1.1.2.2, ?_⟩
  have hP : f '' P = P := hf.2
  have hb : f '' I.boundary S = I.boundary S := by
    refine (Set.image_congr fun x hx => ?_).trans (Set.image_id _)
    exact hf.1.2 x hx
  rw [Set.image_union, hP, hb]

variable [CompactSpace S] [T2Space S]

/-- A self-homeomorphism is isotopic to the identity through diffeomorphisms that fix the boundary
and preserve the totally disconnected set `P` exactly when it is smoothly isotopic to the identity
relative to `P ∪ ∂S`. -/
theorem smoothIsotopicToOne_iff (hP : IsTotallyDisconnected P) (f : S ≃ₜ S) :
    Surface.SmoothIsotopicThrough I (Surface.diffeoGroup o P) f 1 ↔
      Canon.IsSmoothlyIsotopicToId I (P ∪ I.boundary S) f := by
  constructor
  · rintro ⟨F, hF, hs, h0, h1⟩
    let Φ : ℝ → (S ≃ₘ⟮I, I⟯ S) := fun t =>
      { toEquiv := (F (1 - t)).toEquiv
        contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup (hF _)
        contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup (hF _) }
    have hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × S => (1 - p.1, p.2)) :=
      (((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
    have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × S => Φ p.1 p.2 := hs.comp hτ
    have hΦ0 : ∀ x, Φ 0 x = x := fun x => by
      change F (1 - 0) x = x
      rw [sub_zero, h1]
      rfl
    refine ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, hΦ,
      Canon.contMDiff_symm_family Φ hΦ, fun t x => (Φ t).symm_apply_apply x,
      fun t x => (Φ t).apply_symm_apply x, fun t p hp => ?_, hΦ0, fun x => ?_⟩
    · rcases hp with hp | hp
      · have hsub : Set.range (fun t => Φ t p) ⊆ P := by
          rintro _ ⟨t, rfl⟩
          have : F (1 - t) '' P = P := (hF (1 - t)).2
          exact this ▸ Set.mem_image_of_mem _ hp
        have hc : Continuous fun t => Φ t p :=
          hΦ.continuous.comp (continuous_id.prodMk continuous_const)
        exact (hP _ hsub (isPreconnected_range hc) ⟨t, rfl⟩ ⟨0, rfl⟩).trans (hΦ0 p)
      · exact (hF (1 - t)).1.2 p hp
    · change F (1 - 1) x = _
      rw [sub_self, h0]
  · rintro ⟨F, G, hF, hG, hGF, hFG, hfix, h0, h1⟩
    have hFt : ∀ t, ContMDiff I I ∞ fun x => F (t, x) :=
      fun t => hF.comp (contMDiff_const.prodMk contMDiff_id)
    have hGt : ∀ t, ContMDiff I I ∞ fun x => G (t, x) :=
      fun t => hG.comp (contMDiff_const.prodMk contMDiff_id)
    let Φ : ℝ → S ≃ₜ S := fun t =>
      { toFun := fun x => F (1 - t, x)
        invFun := fun x => G (1 - t, x)
        left_inv := fun x => hGF _ x
        right_inv := fun x => hFG _ x
        continuous_toFun := (hFt _).continuous
        continuous_invFun := (hGt _).continuous }
    have hτ : ∀ c : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × S => (c * p.1, p.2)) := fun c =>
      (((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
    refine ⟨Φ, fun t => ⟨⟨⟨hFt _, hGt _, (o.preserves_toOther_iff o _).1 ?_⟩,
      fun x hx => hfix _ x (Or.inr hx)⟩, ?_⟩, hF.comp ((((contDiff_const.sub
        contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd), ?_, ?_⟩
    · refine Canon.IsSmoothlyIsotopicToId.isOrientationPreserving (P := P) o.toOther
        ⟨fun p => F ((1 - t) * p.1, p.2), fun p => G ((1 - t) * p.1, p.2), hF.comp (hτ _),
          hG.comp (hτ _), fun _ x => hGF _ x, fun _ x => hFG _ x,
          fun _ p hp => hfix _ p (Or.inl hp), fun x => ?_, fun x => ?_⟩
      · simp only [mul_zero, h0]
      · simp only [mul_one]
        rfl
    · exact (Set.image_congr fun x hx => hfix _ x (Or.inl hx)).trans (Set.image_id _)
    · ext x
      change F (1 - 0, x) = _
      rw [sub_zero, h1]
    · ext x
      change F (1 - 1, x) = _
      rw [sub_self, h0]
      rfl

/-- **Diffeomorphisms isotopic to the identity.**  On a compact manifold with boundary and a
totally disconnected set `P` of marked points, the subgroup of the official library at `P` and that
of the other part of the library at `P ∪ ∂S` are the same group of self-homeomorphisms. -/
theorem map_smoothIsotopicToOne_eq (hP : IsTotallyDisconnected P) :
    (Surface.smoothIsotopicToOne o P).map (Surface.diffeoGroup o P).subtype =
      (Canon.isotopicToIdSubgroup o.toOther (P ∪ I.boundary S)).map
        (Canon.markedDiffeomorphismGroup o.toOther (P ∪ I.boundary S)).subtype := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, mem_markedDiffeomorphismGroup o g.2⟩, (smoothIsotopicToOne_iff o hP g).1 hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    have h := (smoothIsotopicToOne_iff o hP (g : S ≃ₜ S)).2 hg
    exact ⟨⟨g, h.mem_left⟩, h, rfl⟩

/-- **Diffeomorphisms isotopic to the identity, without boundary.**  On a compact manifold without
boundary and with a totally disconnected set `P` of marked points, the two parts of the library have the same
group of diffeomorphisms isotopic to the identity. -/
theorem map_smoothIsotopicToOne_eq_of_boundaryless [BoundarylessManifold I S]
    (hP : IsTotallyDisconnected P) :
    (Surface.smoothIsotopicToOne o P).map (Surface.diffeoGroup o P).subtype =
      (Canon.isotopicToIdSubgroup o.toOther P).map
        (Canon.markedDiffeomorphismGroup o.toOther P).subtype := by
  have h := map_smoothIsotopicToOne_eq o hP
  rwa [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.union_empty] at h

end Published3.Links
