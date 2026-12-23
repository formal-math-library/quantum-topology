/-
The target triangulation moved inside one cell cut out by a spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.DiscImage
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.Reposition

/-!
# Two triangulations with one complex and one spine

Let a triangulation of the target be the image of a triangulated disc which maps the rim onto a
spine containing the circles.  A second triangulation with the same complex and the same points on
the spine is carried to it by a homeomorphism fixed on the spine.  It is the end of an isotopy by
the Alexander trick, so the cobordism absorbs it.

## Main results

* `ShortProofs.TuraevViroExtended.exists_repositioned_of_isotopic_disc`: the spines may differ by
  an isotopy.
* `ShortProofs.TuraevViroExtended.exists_repositioned_of_disc`: one spine.
-/

open Set Function Metric Topology Filter BordismB TuraevViro AbstractSimplicialComplex
open scoped Manifold unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {T₀ : SurfaceTriangulation reversed S p} {T T' : SurfaceTriangulation reversed S' p}
  {U : Type*} [Fintype U] [DecidableEq U]

open Classical in
/-- **Two triangulations with one complex and isotopic spines.**  The triangles of the target
triangulation `T` are the images under `π` of those of a disc `D` whose rim goes to a spine
containing the circles, without turning back and with some side covered once; `T'` has the same
complex and the points on the spine moved by an isotopy which fixes the circles.  Then a
triangulation of `W` into `T` gives one into `T'` with the same complex and the same positive
orderings. -/
theorem exists_repositioned_of_isotopic_disc (K : CobordismTriangulation W T₀ T)
    {φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices}
    (hφ : StrictMono φ) (hφs : Surjective φ)
    (hfaces : ∀ s, s ∈ T'.triangulation.faces ↔ s.image φ ∈ T.triangulation.faces)
    {w : List U} {D : Finset (Finset U)} (hd : Disc w D)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hone : ∃ p ∈ sides w, ∀ q ∈ sides w,
      ({π q.1, π q.2} : Finset (Fin T.triangulation.numVertices)) = {π p.1, π p.2} → q = p)
    (hcirc : ∀ y, ∃ p ∈ sides w,
      S'.outCollar (⟨0, le_rfl⟩, y) ∈ T.triangulation.simplex {π p.1, π p.2})
    {G₀ : I → S'.carrier → S'.carrier} (hG₀ : Continuous fun q : I × S'.carrier => G₀ q.1 q.2)
    (hG₀b : ∀ t, Bijective (G₀ t)) (hG₀0 : ∀ x, G₀ 0 x = x)
    (hG₀circ : ∀ t y, G₀ t (S'.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, y))
    (hspine : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      (∃ p ∈ sides w, (carrier x).image φ ⊆ {π p.1, π p.2}) →
        T'.triangulation.toHomeomorph ⟨_, hx⟩ = G₀ 1 (T.triangulation.toHomeomorph ⟨_, hy⟩)) :
    ∃ (K' : CobordismTriangulation W T₀ T')
      (f : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices),
      StrictMono f ∧ Surjective f ∧
      (∀ s, s ∈ K'.triangulation.faces ↔ ∃ t ∈ K.triangulation.faces, t.image f = s) ∧
      (∀ u : Fin 4 → Fin K.triangulation.numVertices, Injective u →
        Finset.univ.image u ∈ K.triangulation.faces →
          (K'.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              (f ∘ u) ↔
            K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              u)) ∧
      (∀ x, K'.relative.source x = f (K.relative.source x)) ∧
      ∀ x, K'.relative.target x = f (K.relative.target (φ x)) := by
  set h := T.triangulation.toHomeomorph with hh
  set L := T.triangulation.complex
  obtain ⟨q, hq⟩ := hd.exists_coordinates
  -- the characteristic map of the cell
  obtain ⟨χ, hcell, hχ⟩ := exists_isCell (L := L) h hd hπ hD hturn hq
  -- the homeomorphism fixed on the spine
  have hTmem : ∀ q : S'.carrier, (fun i => (h.symm q : _ → ℝ) (φ i)) ∈
      T'.triangulation.complex.stdRealization := fun q => by
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.1 (h.symm q).2
    refine mem_biUnion ((hfaces (s.preimage φ hφ.injective.injOn)).2 ?_)
      ⟨⟨fun i => hqs.1.1 _, ?_⟩, fun i hi => hqs.2 _ fun hi' => hi (Finset.mem_preimage.2 hi')⟩
    · rwa [Finset.image_preimage,
        Finset.filter_true_of_mem fun k _ => show k ∈ Set.range φ from hφs k]
    · exact (Equiv.ofBijective φ ⟨hφ.injective, hφs⟩).sum_comp (h.symm q).1 |>.trans hqs.1.2
  let g : S'.carrier → S'.carrier := fun q => T'.triangulation.toHomeomorph ⟨_, hTmem q⟩
  have hgc : Continuous g := T'.triangulation.toHomeomorph.continuous.comp
    ((continuous_pi fun i => (continuous_apply (φ i)).comp
      (continuous_subtype_val.comp h.symm.continuous)).subtype_mk _)
  have hgh : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin _ → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin _ → ℝ) ∈ L.stdRealization),
      g (h ⟨_, hy⟩) = T'.triangulation.toHomeomorph ⟨_, hx⟩ := fun x hx hy => by
    refine congrArg T'.triangulation.toHomeomorph (Subtype.ext (funext fun i => ?_))
    show (h.symm (h ⟨_, hy⟩) : _ → ℝ) (φ i) = _
    rw [h.symm_apply_apply]
    exact map_apply_injective hφ.injective x i
  have hgb : Bijective g := by
    refine ⟨fun q q' e' => h.symm.injective (Subtype.ext (funext fun k => ?_)), fun q => ?_⟩
    · obtain ⟨i, rfl⟩ := hφs k
      exact congrFun (congrArg Subtype.val (T'.triangulation.toHomeomorph.injective e') :) i
    · obtain ⟨⟨x, hx⟩, rfl⟩ := T'.triangulation.toHomeomorph.surjective q
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      exact ⟨_, hgh ⟨x, hxs.1⟩ hx ((mem_stdRealization_iff L _).2 (by
        rw [carrier_map hφ.injective]
        exact (hfaces _).1 ((mem_stdRealization_iff T'.triangulation.complex ⟨x, hxs.1⟩).1 hx)))⟩
  have hgfix : ∀ z ∈ sphere (0 : ℂ) 1, g (χ z) = G₀ 1 (χ z) := fun z hz => by
    obtain ⟨y, hyD, rfl⟩ := hq.bijOn.surjOn (sphere_subset_closedBall hz)
    obtain ⟨hyL, hχy⟩ := hχ y hyD
    rw [hχy]
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 ((hq.mem_sphere y hyD).1 hz)
    have hface := affineImage_mem_closedFace π hyr
    rw [Finset.image_insert, Finset.image_singleton] at hface
    have hx := hTmem (h ⟨_, hyL⟩)
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    let x : stdSimplex ℝ (Fin T'.triangulation.numVertices) := ⟨_, hxs.1⟩
    have hval : (stdSimplex.map φ x : Fin _ → ℝ) = affineImage π y := funext fun k => by
      obtain ⟨i, rfl⟩ := hφs k
      rw [map_apply_injective hφ.injective]
      show (h.symm (h ⟨_, _⟩) : _ → ℝ) (φ i) = _
      rw [h.symm_apply_apply]
    have hy' : (stdSimplex.map φ x : Fin _ → ℝ) ∈ L.stdRealization := hval ▸ hyL
    refine (hspine x hx hy' ⟨r, hr, fun k hk => ?_⟩).trans
      (congrArg (G₀ 1) (congrArg h (Subtype.ext hval)))
    by_contra hk'
    rw [← carrier_map hφ.injective, mem_carrier] at hk
    exact hk ((congrFun hval k).trans (hface.2 k hk'))
  -- the isotopy, after the given one
  have : CompactSpace T.triangulation.complex.stdRealization :=
    isCompact_iff_compactSpace.1 (isCompact_realization _)
  have : CompactSpace S'.carrier := h.compactSpace
  let H₀ : S'.carrier ≃ₜ S'.carrier :=
    (hG₀.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (G₀ 1) (hG₀b 1))
  obtain ⟨G, hG, hGb, hG0, hG1, hGrim⟩ := exists_isotopy_of_cell hcell.continuousOn
    hcell.image_eq hcell.injOn hcell.disjoint hcell.locInjOn
    (exists_unique_preimage hd hπ hq hχ hone)
    (H₀.symm ∘ g) (H₀.symm.continuous.comp hgc) (H₀.symm.bijective.comp hgb)
    fun z hz => (congrArg H₀.symm (hgfix z hz)).trans (H₀.symm_apply_apply _)
  refine exists_repositioned K hφ hfaces (fun t x => G₀ t (G t x))
    (hG₀.comp (continuous_fst.prodMk hG)) (fun t => (hG₀b t).comp (hGb t))
    (fun x => (hG₀0 _).trans (hG0 x)) (fun t y => (congrArg (G₀ t) ?_).trans (hG₀circ t y))
    fun x hx hy => (congrArg (G₀ 1) (hG1 _)).trans
      ((H₀.apply_symm_apply _).trans (hgh x hx hy))
  obtain ⟨r, hr, hmem⟩ := hcirc y
  obtain ⟨v, hv, hve⟩ := hmem
  have hv' : (v : Fin _ → ℝ) ∈ closedFace (({r.1, r.2} : Finset U).image π) := by
    rw [Finset.image_insert, Finset.image_singleton]
    exact hv
  obtain ⟨u, hu, hue⟩ := exists_affineImage_eq π hv'
  have hur : u ∈ rimBody w := mem_iUnion₂.2 ⟨r, hr, hu⟩
  have huD := hd.rimBody_subset hur
  obtain ⟨huL, hχu⟩ := hχ u huD
  rw [← hve, ← congrArg h (Subtype.ext hue : (⟨_, huL⟩ : L.stdRealization) = _), ← hχu]
  exact hGrim t _ ((hq.mem_sphere u huD).2 hur)

open Classical in
/-- **Two triangulations with one complex and one spine.**  The triangles of the target
triangulation `T` are the images under `π` of those of a disc `D` whose rim goes to a spine
containing the circles, without turning back and with some side covered once; `T'` has the same
complex and the same points on the spine.  Then a triangulation of `W` into `T` gives one into
`T'` with the same complex and the same positive orderings. -/
theorem exists_repositioned_of_disc (K : CobordismTriangulation W T₀ T)
    {φ : Fin T'.triangulation.numVertices → Fin T.triangulation.numVertices}
    (hφ : StrictMono φ) (hφs : Surjective φ)
    (hfaces : ∀ s, s ∈ T'.triangulation.faces ↔ s.image φ ∈ T.triangulation.faces)
    {w : List U} {D : Finset (Finset U)} (hd : Disc w D)
    {π : U → Fin T.triangulation.numVertices} (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hone : ∃ p ∈ sides w, ∀ q ∈ sides w,
      ({π q.1, π q.2} : Finset (Fin T.triangulation.numVertices)) = {π p.1, π p.2} → q = p)
    (hcirc : ∀ y, ∃ p ∈ sides w,
      S'.outCollar (⟨0, le_rfl⟩, y) ∈ T.triangulation.simplex {π p.1, π p.2})
    (hspine : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map φ x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization),
      (∃ p ∈ sides w, (carrier x).image φ ⊆ {π p.1, π p.2}) →
        T'.triangulation.toHomeomorph ⟨_, hx⟩ = T.triangulation.toHomeomorph ⟨_, hy⟩) :
    ∃ (K' : CobordismTriangulation W T₀ T')
      (f : Fin K.triangulation.numVertices → Fin K'.triangulation.numVertices),
      StrictMono f ∧ Surjective f ∧
      (∀ s, s ∈ K'.triangulation.faces ↔ ∃ t ∈ K.triangulation.faces, t.image f = s) ∧
      (∀ u : Fin 4 → Fin K.triangulation.numVertices, Injective u →
        Finset.univ.image u ∈ K.triangulation.faces →
          (K'.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              (f ∘ u) ↔
            K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
              u)) ∧
      (∀ x, K'.relative.source x = f (K.relative.source x)) ∧
      ∀ x, K'.relative.target x = f (K.relative.target (φ x)) :=
  exists_repositioned_of_isotopic_disc K hφ hφs hfaces hd hπ hD hturn hone hcirc
    (G₀ := fun _ x => x) continuous_snd (fun _ => bijective_id) (fun _ => rfl) (fun _ _ => rfl)
    hspine

end ShortProofs.TuraevViroExtended
