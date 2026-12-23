/-
Normal isotopies of a space glued from truncated tetrahedra.
-/
import Canon.Lemmas.NormalEfficiency.Coordinates
import Canon.Lemmas.NormalEfficiency.TruncatedCells
import Canon.Lemmas.NormalEfficiency.TruncatedMaps

/-!
# Normal isotopies from homeomorphisms of the tetrahedra

Two normal surfaces in a space with an ideal triangulation are normally isotopic if homeomorphisms
of the tetrahedra, which agree on glued faces and keep every face and truncation triangle, carry the
parts of the one to those of the other: the homeomorphisms are isotopic to the identity, and the
isotopies can be chosen to agree on glued faces.  Hence normal surfaces are determined by their
vectors up to normal isotopy.

## Main results

* `ComparisonTheorems.NormalEfficiency.exists_isotopy_of_glueStep`: isotopies of the truncated tetrahedra
  that agree on glued faces make an isotopy of the space.
* `ComparisonTheorems.NormalEfficiency.isNormallyIsotopic_of_homeomorph`.
* `ComparisonTheorems.NormalEfficiency.HasCoordinates.isNormallyIsotopic_iff`: two normal surfaces are
  normally isotopic exactly when they have the same vector.
-/

open Set Topology NormalSurface TuraevViro

namespace ComparisonTheorems.NormalEfficiency

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- **Isotopies of the truncated tetrahedra that agree on glued faces** make an isotopy of the
triangulated space. -/
theorem exists_isotopy_of_glueStep
    (k : unitInterval → ∀ t, TuraevViro.truncatedTetrahedron (T.ideal t) ≃
      TuraevViro.truncatedTetrahedron (T.ideal t))
    (hk : ∀ t, Continuous fun p : unitInterval × TuraevViro.truncatedTetrahedron (T.ideal t) =>
      k p.1 t p.2)
    (hstep : ∀ s p q, GlueStep T.side T.perm T.ideal p q ↔
      GlueStep T.side T.perm T.ideal ⟨p.1, k s p.1 p.2⟩ ⟨q.1, k s q.1 q.2⟩) :
    ∃ H : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => H p.1 p.2) ∧
      ∀ s t x, H s (T.homeo (Quot.mk _ ⟨t, x⟩)) = T.homeo (Quot.mk _ ⟨t, k s t x⟩) := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  have := compactSpace_of_gluedTetrahedra T
  have := g.t2Space_space
  have : T2Space M := (isClosedEmbedding_inclusion hg).isEmbedding.t2Space
  let e (s : unitInterval) : M ≃ M := T.homeo.symm.toEquiv.trans
    ((Quot.congr (Equiv.sigmaCongrRight (k s)) (hstep s)).trans T.homeo.toEquiv)
  have he : ∀ s t x, e s (T.homeo (Quot.mk _ ⟨t, x⟩)) = T.homeo (Quot.mk _ ⟨t, k s t x⟩) :=
    fun s t x => congrArg (fun z => T.homeo (Quot.congr (Equiv.sigmaCongrRight (k s)) (hstep s) z))
      (T.homeo.symm_apply_apply _)
  have hec : Continuous fun p : unitInterval × M => e p.1 p.2 := by
    have hq : IsQuotientMap (T.homeo ∘ Quot.mk (GlueStep T.side T.perm T.ideal)) :=
      T.homeo.isQuotientMap.comp isQuotientMap_quot_mk
    refine hq.continuous_lift_prod_right (g := fun p : unitInterval × M => e p.1 p.2) ?_
    show Continuous fun p : unitInterval × (Σ t, TuraevViro.truncatedTetrahedron (T.ideal t)) =>
      e p.1 (T.homeo (Quot.mk _ ⟨p.2.1, p.2.2⟩))
    simp only [he]
    have hσ : Continuous
        fun p : unitInterval × (Σ t, TuraevViro.truncatedTetrahedron (T.ideal t)) =>
          (⟨p.2.1, k p.1 p.2.1 p.2.2⟩ : Σ t, TuraevViro.truncatedTetrahedron (T.ideal t)) := by
      rw [← (Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)).comp_continuous_iff']
      exact continuous_sigma fun t =>
        continuous_sigmaMk.comp ((hk t).comp (continuous_snd.prodMk continuous_fst))
    exact hq.continuous.comp hσ
  exact ⟨fun s => Continuous.homeoOfEquivCompactToT2 (f := e s)
    (hec.comp (continuous_const.prodMk continuous_id)), hec, he⟩

/-- The isotopy of the triangulated space made from isotopies of its truncated tetrahedra. -/
theorem exists_isotopy_of_truncated (hI : ∀ t a, T.ideal t a)
    {K : T.Tet → unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hc : ∀ t, ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => K t p.1 p.2)
      (univ ×ˢ truncatedSimplex))
    (hb : ∀ t s, BijOn (K t s) truncatedSimplex truncatedSimplex)
    (hf : ∀ t s, ∀ x ∈ truncatedSimplex, ∀ a,
      (K t s x : Fin 4 → ℝ) a = 0 ↔ (x : Fin 4 → ℝ) a = 0)
    (hglue : ∀ f s, ∀ x ∈ truncatedSimplex, (x : Fin 4 → ℝ) (T.side (f, false)).2 = 0 →
      K (T.side (f, true)).1 s (permPoint (T.perm f) x) =
        permPoint (T.perm f) (K (T.side (f, false)).1 s x)) :
    ∃ H : unitInterval → M ≃ₜ M, Continuous (fun p : unitInterval × M => H p.1 p.2) ∧
      ∀ s t (x : stdSimplex ℝ (Fin 4)) hx, ∃ hx',
        H s (T.homeo (Quot.mk _ ⟨t, x, hx⟩)) = T.homeo (Quot.mk _ ⟨t, K t s x, hx'⟩) := by
  have hmem : ∀ t (x : stdSimplex ℝ (Fin 4)),
      x.1 ∈ TuraevViro.truncatedTetrahedron (T.ideal t) ↔ x ∈ truncatedSimplex :=
    fun t x => ⟨fun h a => h.2 a (hI t a), fun h => ⟨x.2, fun a _ => h a⟩⟩
  have hmaps : ∀ s t (x : TuraevViro.truncatedTetrahedron (T.ideal t)),
      (K t s ⟨x.1, x.2.1⟩).1 ∈ TuraevViro.truncatedTetrahedron (T.ideal t) := fun s t x =>
    (hmem t _).2 ((hb t s).mapsTo ((hmem t ⟨x.1, x.2.1⟩).1 x.2))
  have hbij : ∀ s t, Function.Bijective fun x : TuraevViro.truncatedTetrahedron (T.ideal t) =>
      (⟨_, hmaps s t x⟩ : TuraevViro.truncatedTetrahedron (T.ideal t)) := fun s t => by
    refine ⟨fun x y hxy => Subtype.ext (Subtype.mk.inj ((hb t s).injOn
      ((hmem t ⟨x.1, x.2.1⟩).1 x.2) ((hmem t ⟨y.1, y.2.1⟩).1 y.2)
      (Subtype.ext (Subtype.mk.inj hxy)))), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := (hb t s).surjOn ((hmem t ⟨y.1, y.2.1⟩).1 y.2)
    exact ⟨⟨x.1, (hmem t x).2 hx⟩,
      Subtype.ext (congrArg (fun z : stdSimplex ℝ (Fin 4) => z.1) hxy)⟩
  let k (s : unitInterval) (t : T.Tet) := Equiv.ofBijective _ (hbij s t)
  have hk : ∀ t, Continuous fun p : unitInterval × TuraevViro.truncatedTetrahedron (T.ideal t) =>
      k p.1 t p.2 := fun t => by
    refine Continuous.subtype_mk (continuous_subtype_val.comp ((hc t).comp_continuous
      (f := fun p : unitInterval × TuraevViro.truncatedTetrahedron (T.ideal t) =>
        (p.1, (⟨p.2.1, p.2.2.1⟩ : stdSimplex ℝ (Fin 4)))) ?_ fun p =>
          ⟨mem_univ _, (hmem t ⟨p.2.1, p.2.2.1⟩).1 p.2.2⟩)) _
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  obtain ⟨H, hH, hHx⟩ := exists_isotopy_of_glueStep (T := T) k hk (by
    rintro s ⟨t, x⟩ ⟨u, y⟩
    refine exists_congr fun f => and_congr_right fun h1 => ?_
    dsimp only at h1
    subst h1
    have hx := (hmem _ ⟨x.1, x.2.1⟩).1 x.2
    have hy := (hmem _ ⟨y.1, y.2.1⟩).1 y.2
    have h2 := hf (T.side (f, false)).1 s _ hx (T.side (f, false)).2
    have h3 := hglue f s _ hx
    constructor
    · rintro ⟨h4, h5, h6⟩
      dsimp only at h5
      subst h5
      have h7 : (⟨y.1, y.2.1⟩ : stdSimplex ℝ (Fin 4)) = permPoint (T.perm f) ⟨x.1, x.2.1⟩ :=
        Subtype.ext h6
      refine ⟨h2.2 h4, rfl, ?_⟩
      exact congrArg (fun z : stdSimplex ℝ (Fin 4) => z.1) ((congrArg (K _ s) h7).trans (h3 h4))
    · rintro ⟨h4, h5, h6⟩
      dsimp only at h5
      subst h5
      have h7 : K (T.side (f, true)).1 s ⟨y.1, y.2.1⟩ = permPoint (T.perm f)
        (K (T.side (f, false)).1 s ⟨x.1, x.2.1⟩) := Subtype.ext h6
      refine ⟨h2.1 h4, rfl, ?_⟩
      exact congrArg (fun z : stdSimplex ℝ (Fin 4) => z.1) ((hb _ s).injOn hy
        (fun b => hx ((T.perm f).symm b)) (h7.trans (h3 (h2.1 h4)).symm)))
  exact ⟨H, hH, fun s t x hx => ⟨_, hHx s t ⟨x, hx⟩⟩⟩

/-- **Normal isotopies from homeomorphisms of the tetrahedra.**  Let all vertices be ideal.
Face-preserving homeomorphisms of the tetrahedra that agree on glued faces, keep the truncation
triangles and carry the parts of `S` to those of `S'` make `S` and `S'` normally isotopic. -/
theorem isNormallyIsotopic_of_homeomorph (hI : ∀ t a, T.ideal t a) (hg : T.HasSamePairings g)
    {S S' : Set M} (h : T.Tet → stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4))
    (hf : ∀ t, IsFacePreserving (h t))
    (hcut : ∀ t x a, (h t x : Fin 4 → ℝ) a = 2 / 3 ↔ (x : Fin 4 → ℝ) a = 2 / 3)
    (hglue : ∀ t a (x : stdSimplex ℝ (Fin 4)), (x : Fin 4 → ℝ) a = 0 →
      h (g.partner (t, a)).1 (permPoint (g.vertexMap (t, a)) x) =
        permPoint (g.vertexMap (t, a)) (h t x))
    (hS : ∀ t, h t '' tetrahedronPart T t S = tetrahedronPart T t S') :
    IsNormallyIsotopic T S S' := by
  have hkeep := fun t => keeps_truncatedSimplex (hf t) (hcut t)
  have hbij : ∀ t (A : Set (stdSimplex ℝ (Fin 4))), (∀ x, h t x ∈ A ↔ x ∈ A) → BijOn (h t) A A :=
    fun t A hA => ⟨fun x hx => (hA x).2 hx, (h t).injective.injOn, fun y hy =>
      ⟨(h t).symm y, (hA _).1 (by rwa [Homeomorph.apply_symm_apply]), (h t).apply_symm_apply y⟩⟩
  have hex := fun t k => exists_isFacetIsotopy (k := k) (h t).continuous.continuousOn
    (hbij t (facet k) fun x => (hkeep t).2 x k) fun x _ => (hkeep t).2 x
  -- isotopies of the truncated faces that agree on glued faces
  obtain ⟨Φ, hΦ⟩ := exists_paired g.partner g.partner_partner g.partner_ne
    (P := fun f Φ => IsFacetIsotopy (f.2, false) (h f.1) Φ)
    (C := fun f Φ Ψ => ∀ s, ∀ y ∈ facet (f.2, false),
      Ψ s (permPoint (g.vertexMap f) y) = permPoint (g.vertexMap f) (Φ s y))
    (fun f => hex f.1 (f.2, false))
    (fun f Φ hΦ => by
      refine ⟨transportFamily (g.vertexMap f) Φ, ?_, fun s y _ => ?_⟩
      · rw [← g.vertexMap_self f]
        exact hΦ.transport (g.vertexMap f) fun x hx => hglue f.1 f.2 x
          (hx.1.trans (if_neg Bool.false_ne_true))
      · rw [transportFamily, Homeomorph.symm_apply_apply])
    (fun f Φ Ψ hC s y hy => by
      obtain ⟨z, rfl⟩ := (permPoint (g.vertexMap f)).surjective y
      rw [← g.vertexMap_self f, permPoint_mem_facet_iff _ _ (f.2, false)] at hy
      rw [g.vertexMap_partner, permPoint_inv, permPoint_inv, hC s z hy,
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply])
  choose Ψ hΨ using fun t a => hex t (a, true)
  choose K hKc hKb hKm hK0 hK1 hKΦ using fun t => exists_truncatedSimplex_isotopy
    (h t).continuous.continuousOn (hbij t truncatedSimplex (hkeep t).1)
    (Φ := fun k => if k.2 then Ψ t k.1 else Φ (t, k.1)) (by
      rintro ⟨a, _ | _⟩
      · exact (hΦ (t, a)).1
      · exact hΨ t a)
  have hface : ∀ {x : stdSimplex ℝ (Fin 4)} {a}, x ∈ truncatedSimplex →
      (x ∈ facet (a, false) ↔ (x : Fin 4 → ℝ) a = 0) := fun hx =>
    (and_iff_left hx).trans (by simp [facetLevel])
  obtain ⟨H, hH, hHx⟩ := exists_isotopy_of_truncated hI hKc hKb
    (fun t s x hx a => by
      rw [← hface hx, ← hface ((hKb t s).mapsTo hx)]
      exact hKm t s x hx (a, false)) (fun f s x hx h0 => by
      obtain ⟨h1, h2⟩ := hg f
      have hxf := (hface hx).2 h0
      have h3 := (hΦ (T.side (f, false))).2 s x hxf
      rw [h1, h2] at h3
      have h4 := hKΦ (T.side (f, true)).1 s ((T.side (f, true)).2, false)
        (permPoint (T.perm f) x) (by
          rw [← T.perm_apex]
          exact (permPoint_mem_facet_iff _ _ ((T.side (f, false)).2, false)).2 hxf)
      rw [h4, hKΦ _ s _ x hxf]
      exact h3)
  have hzero : ∀ t s, ∀ x ∈ truncatedSimplex, ∀ a,
      (K t s x : Fin 4 → ℝ) a = 0 ↔ (x : Fin 4 → ℝ) a = 0 := fun t s x hx a => by
    rw [← hface hx, ← hface ((hKb t s).mapsTo hx)]
    exact hKm t s x hx (a, false)
  have hmem : ∀ {t} {x : stdSimplex ℝ (Fin 4)},
      (x : Fin 4 → ℝ) ∈ TuraevViro.truncatedTetrahedron (T.ideal t) → x ∈ truncatedSimplex :=
    fun {t x} h a => h.2 a (hI t a)
  have hrep : ∀ p, ∃ t, ∃ (x : stdSimplex ℝ (Fin 4)) (hx : _),
      T.homeo (Quot.mk _ ⟨t, x, hx⟩) = p := fun p => by
    obtain ⟨t, x, hx⟩ := exists_homeo_mk_eq T p
    exact ⟨t, ⟨x.1, x.2.1⟩, x.2, hx⟩
  have hcongr : ∀ {t} {x y : stdSimplex ℝ (Fin 4)} (e : x = y) hx,
      T.homeo (Quot.mk _ ⟨t, x, hx⟩) = T.homeo (Quot.mk _ ⟨t, y, e ▸ hx⟩) := by
    rintro t x _ rfl hx
    rfl
  refine ⟨H, hH, fun p => ?_, subset_antisymm ?_ fun p hp => ?_, fun s t F => subset_antisymm ?_ ?_⟩
  · obtain ⟨t, x, hx, rfl⟩ := hrep p
    obtain ⟨hx', e⟩ := hHx 0 t x hx
    exact e.trans (hcongr (hK0 t x (hmem hx)) hx')
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨t, x, hx, rfl⟩ := hrep p
    obtain ⟨hx', e⟩ := hHx 1 t x hx
    obtain ⟨hy, h1⟩ := (hS t).subset (mem_image_of_mem (h t) ⟨hx, hp⟩)
    exact (e.trans (hcongr (hK1 t x (hmem hx)) hx')) ▸ h1
  · obtain ⟨t, y, hy, rfl⟩ := hrep p
    obtain ⟨x, ⟨hx, hxS⟩, rfl⟩ := (hS t).superset ⟨hy, hp⟩
    obtain ⟨hx', e⟩ := hHx 1 t x hx
    exact ⟨_, hxS, e.trans (hcongr (hK1 t x (hmem hx)) hx')⟩
  · rintro _ ⟨p, ⟨x, ⟨hx, hxp⟩, hxF⟩, rfl⟩
    obtain ⟨hx', e⟩ := hHx s t x hx
    exact ⟨K t s x, ⟨hx', by rw [mem_singleton_iff, ← e]; exact congrArg (H s) hxp⟩,
      fun i hi => (hzero t s x (hmem hx) i).2 (hxF i hi)⟩
  · rintro p ⟨y, ⟨hy, hyp⟩, hyF⟩
    obtain ⟨x, hx, rfl⟩ := (hKb t s).surjOn (hmem hy)
    obtain ⟨hx', e⟩ := hHx s t x ⟨x.2, fun a _ => hx a⟩
    exact ⟨_, ⟨x, ⟨_, rfl⟩, fun i hi => (hzero t s x hx i).1 (hyF i hi)⟩, e.trans hyp⟩

/-- **Haken's theorem**: two normal surfaces are normally isotopic exactly when their vectors are
equal. -/
theorem HasCoordinates.isNormallyIsotopic_iff (hT : T.IsOrientedIdeal) {S S' : Set M}
    {N N' : T.NormalSurface} (h : HasCoordinates T S N) (h' : HasCoordinates T S' N') :
    IsNormallyIsotopic T S S' ↔ N = N' := by
  refine ⟨h.eq_of_isNormallyIsotopic hT.not_hasReversedEdge h', ?_⟩
  rintro rfl
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  obtain ⟨φ, hf, hglue, hcut, hS⟩ := exists_truncated_maps hg (fun t => (h.1.2 t).2)
    (fun t => (h'.1.2 t).2) ((hasCoordinates_iff hg).1 h).2 ((hasCoordinates_iff hg).1 h').2
  exact isNormallyIsotopic_of_homeomorph hT.1 hg φ hf (fun t x a => hcut t x a (hT.1 t a)) hglue hS

end ComparisonTheorems.NormalEfficiency
