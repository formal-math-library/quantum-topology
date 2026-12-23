/-
Realised maps and the shift of representatives along them.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.InducedMap
import Canon.Lemmas.Surface.FatGraph.SpaceHomotopy

/-!
# Realised maps

* `Surface.FatGraph.FatMap.IsBlowUpSpaceMap`: the map of spaces of the blown up map.
* `Surface.FatGraph.Represents.congr`: representing depends on that map up to homotopy only.
* `Surface.FatGraph.WalkMap.IsInducedBy.symm`: a homotopy inverse of an induced map is induced.
* `Surface.FatGraph.FatMap.IsRealised.comp`, `Surface.FatGraph.Represents.shift`: composites of
  realised maps, and shifting a representative along a realised map.
-/

noncomputable section

open scoped Manifold

namespace Surface

namespace FatGraph

variable {G H K : FatGraph}

namespace FatMap

/-- The map of spaces of the blown up map. -/
def IsBlowUpSpaceMap (p : FatMap G H) (P : C(G.blowUp.Space, H.blowUp.Space)) : Prop :=
  ∃ pb : WalkMap G.blowUp H.blowUp,
    pb.word = p.blowUpWord ∧ pb.base = p.blowUpBase ∧ pb.IsSpaceMap P

/-- Every fat map has a map of blown up spaces. -/
theorem exists_isBlowUpSpaceMap (p : FatMap G H) : ∃ P, p.IsBlowUpSpaceMap P := by
  obtain ⟨pb, hw, hb⟩ := p.exists_blowUpMap
  obtain ⟨P, hP⟩ := pb.exists_isSpaceMap
  exact ⟨P, pb, hw, hb, hP⟩

/-- Realised maps are those whose maps of blown up spaces are restrictions of homeomorphisms, up
to homotopy. -/
theorem isRealised_iff_exists {p : FatMap G H} : p.IsRealised ↔
    ∃ (Φ : G.blowUp.Thickening ≃ₜ H.blowUp.Thickening) (P : C(G.blowUp.Space, H.blowUp.Space)),
      p.IsBlowUpSpaceMap P ∧
        (H.blowUp.toThickening.comp P).Homotopic ((Φ : C(_, _)).comp G.blowUp.toThickening) := by
  constructor
  · rintro ⟨Φ, pb, F, hw, hb, hF, hh⟩
    exact ⟨Φ, F, ⟨pb, hw, hb, hF⟩, hh⟩
  · rintro ⟨Φ, F, ⟨pb, hw, hb, hF⟩, hh⟩
    exact ⟨Φ, pb, F, hw, hb, hF, hh⟩

/-- A map whose blow-up is homotopic to a composite of realised ones is realised. -/
theorem IsRealised.comp {p : FatMap G H} {q : FatMap H K} {k : FatMap G K} (hp : p.IsRealised)
    (hq : q.IsRealised)
    (hk : ∀ P Q M, p.IsBlowUpSpaceMap P → q.IsBlowUpSpaceMap Q → k.IsBlowUpSpaceMap M →
      M.Homotopic (Q.comp P)) : k.IsRealised := by
  obtain ⟨Φ, P, ⟨pb, hpw, hpb, hP⟩, hhP⟩ := isRealised_iff_exists.1 hp
  obtain ⟨Ψ, Q, ⟨qb, hqw, hqb, hQ⟩, hhQ⟩ := isRealised_iff_exists.1 hq
  obtain ⟨M, hM'⟩ := k.exists_isBlowUpSpaceMap
  obtain ⟨kb, hkw, hkb, hM⟩ := hM'
  exact (isRealised_iff k).2 ⟨Φ.trans Ψ, kb, hkw, hkb,
    WalkMap.IsInducedBy.comp ⟨P, hP, hhP⟩ ⟨Q, hQ, hhQ⟩ hP hQ hM
      (hk P Q M ⟨pb, hpw, hpb, hP⟩ ⟨qb, hqw, hqb, hQ⟩ ⟨kb, hkw, hkb, hM⟩)⟩

end FatMap

/-- A map which undoes an induced map, up to homotopy, is induced by the inverse. -/
theorem WalkMap.IsInducedBy.symm {w : WalkMap G H} {w' : WalkMap H G}
    {Φ : G.Thickening ≃ₜ H.Thickening} (h : w.IsInducedBy Φ) {F : C(G.Space, H.Space)}
    {F' : C(H.Space, G.Space)} (hF : w.IsSpaceMap F) (hF' : w'.IsSpaceMap F')
    (hh : (F'.comp F).Homotopic (ContinuousMap.id _)) : w'.IsInducedBy Φ.symm := by
  open ContinuousMap in
  obtain ⟨r, -, hr⟩ := G.exists_retraction
  obtain ⟨r', hr', -⟩ := H.exists_retraction
  set Ψ : C(H.Thickening, G.Thickening) := (Φ.symm : C(H.Thickening, G.Thickening))
  set Q : C(H.Space, G.Space) := r.comp (Ψ.comp H.toThickening)
  have hiQ : (G.toThickening.comp Q).Homotopic (Ψ.comp H.toThickening) :=
    Homotopic.comp hr (.refl (Ψ.comp H.toThickening))
  have hΦ : (Φ : C(G.Thickening, H.Thickening)).comp Ψ = ContinuousMap.id _ :=
    ContinuousMap.ext fun b => Φ.apply_symm_apply b
  have hFQ : (F.comp Q).Homotopic (ContinuousMap.id _) := by
    have h1 : ((H.toThickening.comp F).comp Q).Homotopic
        (((Φ : C(G.Thickening, H.Thickening)).comp G.toThickening).comp Q) :=
      Homotopic.comp (h.homotopic hF) (.refl Q)
    have h2 : (((Φ : C(G.Thickening, H.Thickening)).comp G.toThickening).comp Q).Homotopic
        (((Φ : C(G.Thickening, H.Thickening)).comp Ψ).comp H.toThickening) :=
      Homotopic.comp (.refl (Φ : C(G.Thickening, H.Thickening))) hiQ
    rw [hΦ, id_comp] at h2
    have h3 : (((r'.comp H.toThickening).comp F).comp Q).Homotopic (r'.comp H.toThickening) :=
      Homotopic.comp (.refl r') (h1.trans h2)
    rwa [hr', id_comp] at h3
  have hF'Q : F'.Homotopic Q := by
    have h1 : ((F'.comp F).comp Q).Homotopic F' := Homotopic.comp (.refl F') hFQ
    exact h1.symm.trans (Homotopic.comp hh (.refl Q))
  exact ⟨F', hF', (Homotopic.comp (.refl G.toThickening) hF'Q).trans hiQ⟩

section Represents

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- Maps with homotopic blow-ups represent the same classes. -/
theorem Represents.congr {g g' : FatMap G G} (hr : Represents g f)
    (hg : ∀ F F', g.IsBlowUpSpaceMap F → g'.IsBlowUpSpaceMap F' → F'.Homotopic F) :
    Represents g' f := by
  obtain ⟨θ, φ, gb, F, hφ, hw, hb, hF, hh⟩ := hr
  obtain ⟨F', gb', hw', hb', hF'⟩ := g'.exists_isBlowUpSpaceMap
  exact ⟨θ, φ, gb', F', hφ, hw', hb', hF', (ContinuousMap.Homotopic.comp (.refl _)
    (hg F F' ⟨gb, hw, hb, hF⟩ ⟨gb', hw', hb', hF'⟩)).trans hh⟩

/-- **Shifting a representative.** If `h` after the realised map `p` represents a class, so does
`p` after `h`; here `k` and `k'` stand for the two composites. -/
theorem Represents.shift {p : FatMap G H} {h : FatMap H G} {k : FatMap G G} {k' : FatMap H H}
    (hr : Represents k f) (hp : p.IsRealised)
    (hk : ∀ P Q M, p.IsBlowUpSpaceMap P → h.IsBlowUpSpaceMap Q → k.IsBlowUpSpaceMap M →
      M.Homotopic (Q.comp P))
    (hk' : ∀ P Q M, p.IsBlowUpSpaceMap P → h.IsBlowUpSpaceMap Q → k'.IsBlowUpSpaceMap M →
      M.Homotopic (P.comp Q)) :
    Represents k' f := by
  open ContinuousMap in
  obtain ⟨θ, φ, kb, M, hφ, hw, hb, hM, hh⟩ := hr
  obtain ⟨Φ, P, hP, hhP⟩ := FatMap.isRealised_iff_exists.1 hp
  obtain ⟨Q, hQ⟩ := h.exists_isBlowUpSpaceMap
  obtain ⟨M', kb', hw', hb', hM'⟩ := k'.exists_isBlowUpSpaceMap
  obtain ⟨r, -, hr⟩ := G.blowUp.exists_retraction
  obtain ⟨r', hr', -⟩ := H.blowUp.exists_retraction
  refine ⟨Φ.symm.trans θ, φ, kb', M', hφ, hw', hb', hM', ?_⟩
  refine homotopic_shift (θ := (θ : C(G.blowUp.Thickening, S))) hr (by rw [hr']) Φ hhP ?_
    (hk' P Q M' hP hQ ⟨kb', hw', hb', hM'⟩)
  exact (Homotopic.comp (.refl ((θ : C(G.blowUp.Thickening, S)).comp G.blowUp.toThickening))
    (hk P Q M hP hQ ⟨kb, hw, hb, hM⟩).symm).trans hh

end Represents

end FatGraph

end Surface

end
