/-
A vertical gluing of two triangulated cobordisms with corners is triangulated.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.CollapsedGluing
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.GluedLinks
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering

/-!
# The triangulation of a vertical gluing

Let `X` be a vertical gluing of `W` and `W'`, triangulated so that the two triangulations induce
one triangulation on the middle surface and share no further simplex there.  The collapsed `X`,
which is the union of the collapsed pieces along the middle surface, is then triangulated by the
union of the two complexes, and this triangulation is their composite.

## Main results

* `exists_glued_cobordism`: the triangulation of the gluing, a composite of the two.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB TuraevViro TriangulationB

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Ordering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M₁ : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I 1 M₁]
  {X X₁ : Type*} [TopologicalSpace X] [TopologicalSpace X₁]

/-- A part of a triangulated manifold has the positive orderings of the whole on a simplex over
whose inner points only the part lies, included as an oriented local diffeomorphism. -/
theorem isPositiveOrderingOver_comp_iff_of_inner {T : TriangulationB X}
    {T₁ : TriangulationB X₁} {f : Fin T₁.numVertices → Fin T.numVertices} (hf : Injective f)
    {Φ : X₁ → X} (hΦ : Injective Φ)
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
      (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
      (hy : (stdSimplex.map f x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      T.toHomeomorph ⟨_, hy⟩ = Φ (T₁.toHomeomorph ⟨_, hx⟩))
    {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I M₁} {π : M → X} {π₁ : M₁ → X₁}
    {ψ : M₁ → M} (hψi : Injective ψ) (hπ : ∀ p, π (ψ p) = Φ (π₁ p)) {d : ℕ} [NeZero d]
    {s : Fin (d + 1) → Fin T₁.numVertices} (hs₁ : Finset.univ.image s ∈ T₁.faces)
    (hs : Finset.univ.image (f ∘ s) ∈ T.faces)
    (hinner : ∀ (t : openSimplex d) (g : M₁) hx,
      π₁ g = T₁.toHomeomorph ⟨(stdSimplex.map s (barycentric t) :
        Fin T₁.numVertices → ℝ), hx⟩ → IsLocalDiffeomorphAt I I ∞ ψ g ∧ o₁.PreservesAt o ψ g)
    (hlift : ∀ (t : openSimplex d) (m : M) hx,
      π m = Φ (T₁.toHomeomorph ⟨(stdSimplex.map s (barycentric t) :
        Fin T₁.numVertices → ℝ), hx⟩) → m ∈ range ψ) :
    T.IsPositiveOrderingOver o π (f ∘ s) ↔ T₁.IsPositiveOrderingOver o₁ π₁ s := by
  have hmem : ∀ t : openSimplex d,
      (stdSimplex.map s (barycentric t) : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization :=
    fun t => T₁.complex.map_mem_realization s hs₁
      (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j)) _
  have key : ∀ (t : openSimplex d) hy, T.toHomeomorph ⟨(stdSimplex.map (f ∘ s) (barycentric t) :
      Fin T.numVertices → ℝ), hy⟩ = Φ (T₁.toHomeomorph ⟨_, hmem t⟩) := by
    intro t hy
    have hy' : (stdSimplex.map f (stdSimplex.map s (barycentric t)) : Fin T.numVertices → ℝ) ∈
        T.complex.stdRealization := by
      rwa [stdSimplex.map_comp_apply]
    refine Eq.trans (congrArg T.toHomeomorph (Subtype.ext ?_)) (hpoint _ (hmem t) hy')
    exact congrArg (fun z : stdSimplex ℝ (Fin T.numVertices) => (z : Fin T.numVertices → ℝ))
      (stdSimplex.map_comp_apply _ _ _).symm
  constructor
  · rintro ⟨hi, hs', F, hF, hFp⟩
    have hG : ∀ t, ∃ g, ψ g = F t := fun t => hlift t _ _ ((hF t).trans (key t _))
    choose G hG using hG
    have hGp : ∀ t, π₁ (G t) = T₁.toHomeomorph ⟨_, hmem t⟩ := fun t => hΦ (by
      rw [← hπ, hG]
      exact (hF t).trans (key t _))
    refine ⟨hi.of_comp, hs₁, G, hGp, fun t => ?_⟩
    obtain ⟨hd, hp⟩ := hinner t (G t) _ (hGp t)
    have hdm := hd.mdifferentiableAt (by simp)
    obtain ⟨Ψ, hxΨ, hΨ⟩ := hd
    have hFd : MDifferentiableAt _ I F t := mdifferentiableAt_of_preservesAt (hFp t)
    have hFt : F t ∈ Ψ.target := by
      rw [← hG t, hΨ hxΨ]
      exact Ψ.map_source' hxΨ
    have hev : G =ᶠ[𝓝 t] Ψ.symm ∘ F := by
      filter_upwards [hFd.continuousAt.preimage_mem_nhds (Ψ.open_target.mem_nhds hFt)] with u hu
      refine hψi ((hG u).trans ?_)
      exact ((Ψ.right_inv' hu).symm.trans (hΨ (Ψ.map_target' hu)).symm)
    have hΨd : MDifferentiableAt I I Ψ.symm (F t) :=
      (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hFt)).mdifferentiableAt (by simp)
    have hGd : MDifferentiableAt _ I G t := (hΨd.comp t hFd).congr_of_eventuallyEq hev
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := ψ) hp ?_ hdm hGd
    exact (hFp t).congr_of_eventuallyEq (Eventually.of_forall fun u => (hG u).symm)
  · rintro ⟨hi, hs', F, hF, hFp⟩
    refine ⟨hf.comp hi, hs, ψ ∘ F, fun t => ?_, fun t => ?_⟩
    · rw [key t]
      exact (hπ (F t)).trans (congrArg Φ (hF t))
    · obtain ⟨hd, hp⟩ := hinner t (F t) _ (hF t)
      exact hp.comp (hFp t) (hd.mdifferentiableAt (by simp))
        (mdifferentiableAt_of_preservesAt (hFp t))

end Ordering

/-- A point of a realisation as a point of the standard simplex. -/
theorem mem_stdSimplex_of_mem_stdRealization {k : ℕ} {K : AbstractSimplicialComplex (Fin k)}
    {x : Fin k → ℝ} (hx : x ∈ K.stdRealization) : x ∈ stdSimplex ℝ (Fin k) := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 hx
  exact hs.1

/-- An inner point of a tetrahedron is not a point of a surface. -/
theorem map_barycentric_ne_map {p n : ℕ} {A : PreAbstractSimplicialComplex (Fin n)}
    {φ : Fin n → Fin p} (hφ : Injective φ) (hA : ∀ s ∈ A.faces, s.card ≤ 3) {σ : Fin 4 → Fin p}
    (hσ : Injective σ) (t : openSimplex 3) {z : stdSimplex ℝ (Fin n)} (hz : carrier z ∈ A.faces) :
    stdSimplex.map σ (barycentric t) ≠ stdSimplex.map φ z := by
  intro he
  have hb : carrier (barycentric t) = Finset.univ := Finset.eq_univ_of_forall fun i =>
    mem_carrier.2 (by
      refine Fin.cases ?_ (fun k => ?_) i
      · exact ne_of_gt (show (0 : ℝ) < 1 - ∑ k, t.1 k by linarith [t.2.2])
      · exact ne_of_gt (t.2.1 k))
  have hc := congrArg (fun w => (carrier w).card) he
  simp only [carrier_map hσ, carrier_map hφ, hb, Finset.card_image_of_injective _ hσ,
    Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin] at hc
  have := hA _ hz
  omega

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' S'' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W : TwoBordism S S'} {W' : TwoBordism S' S''} {X : TwoBordism S S''}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {T'' : SurfaceTriangulation reversed S'' p}
  {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

/-- An inner point of a tetrahedron lies off the target face. -/
theorem ne_mk_targetCollar (K : CobordismTriangulation W T T')
    {σ : Fin 4 → Fin K.triangulation.numVertices} (hσ : Injective σ) (t : openSimplex 3) (hx)
    (q : S'.carrier) :
    K.triangulation.toHomeomorph
        ⟨(stdSimplex.map σ (barycentric t) : Fin K.triangulation.numVertices → ℝ), hx⟩ ≠
      Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q)) := by
  intro he
  obtain ⟨⟨z, hz⟩, rfl⟩ := T'.triangulation.toHomeomorph.surjective q
  let z' : stdSimplex ℝ (Fin T'.triangulation.numVertices) :=
    ⟨z, mem_stdSimplex_of_mem_stdRealization (K := T'.triangulation.complex) hz⟩
  have h := he.trans (K.target_point z' hz (map_mem_stdRealization
    K.relative.target_strictMono.injective K.relative.image_target_mem hz)).symm
  have h' := congrArg Subtype.val (K.triangulation.toHomeomorph.injective h)
  exact map_barycentric_ne_map K.relative.target_strictMono.injective T'.closure.card_le_three hσ t
    ((mem_stdRealization_iff T'.triangulation.complex z').1 hz) (Subtype.ext h')

/-- An inner point of a tetrahedron lies off the source face. -/
theorem ne_mk_sourceCollar (K : CobordismTriangulation W' T' T'')
    {σ : Fin 4 → Fin K.triangulation.numVertices} (hσ : Injective σ) (t : openSimplex 3) (hx)
    (q : S'.carrier) :
    K.triangulation.toHomeomorph
        ⟨(stdSimplex.map σ (barycentric t) : Fin K.triangulation.numVertices → ℝ), hx⟩ ≠
      Quot.mk _ (W'.sourceCollar (⟨0, le_rfl⟩, q)) := by
  intro he
  obtain ⟨⟨z, hz⟩, rfl⟩ := T'.triangulation.toHomeomorph.surjective q
  let z' : stdSimplex ℝ (Fin T'.triangulation.numVertices) :=
    ⟨z, mem_stdSimplex_of_mem_stdRealization (K := T'.triangulation.complex) hz⟩
  have h := he.trans (K.source_point z' hz (map_mem_stdRealization
    K.relative.source_strictMono.injective K.relative.image_source_mem hz)).symm
  have h' := congrArg Subtype.val (K.triangulation.toHomeomorph.injective h)
  exact map_barycentric_ne_map K.relative.source_strictMono.injective T'.closure.card_le_three hσ t
    ((mem_stdRealization_iff T'.triangulation.complex z').1 hz) (Subtype.ext h')

/-- Reversing both orientations keeps a map orientation-preserving at a point. -/
theorem preservesAt_orientBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    {f : M → M'} {x : M} (reversed : Bool) (h : o.PreservesAt o' f x) :
    (orientBy reversed o).PreservesAt (orientBy reversed o') f x := by
  cases reversed
  exacts [h, h.neg_neg]

/-- **A vertical gluing of triangulated cobordisms is triangulated by a composite.** -/
theorem exists_glued_cobordism (h : TwoBordism.IsVerticalGluing W W' X j j')
    (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
    (hcommon : ∀ u : Finset (Fin T'.triangulation.numVertices),
      u.image K.relative.target ∈ K.triangulation.faces →
      u.image K'.relative.source ∈ K'.triangulation.faces → u ∈ T'.triangulation.faces) :
    ∃ (K'' : CobordismTriangulation X T T'')
      (f : Fin K.triangulation.numVertices → Fin K''.triangulation.numVertices)
      (g : Fin K'.triangulation.numVertices → Fin K''.triangulation.numVertices),
      RelativeComplex.IsComposite K''.relative K.relative K'.relative f g := by
  classical
  obtain ⟨-, hji, ⟨-, -⟩, hoff, hoff', -⟩ := h.1
  obtain ⟨Φ, Φ', hΦc, hΦ'c, hΦi, hΦ'i, hΦ, hΦ', hcov, hmeet, hsrc, htgt⟩ := exists_collapsed_maps h
  set U := T'.triangulation
  set TA := K.triangulation
  set TB := K'.triangulation
  have hmeet' : ∀ x y, Φ (TA.toHomeomorph x) = Φ' (TB.toHomeomorph y) ↔
      ∃ z : stdSimplex ℝ (Fin U.numVertices),
        (z : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization ∧
        (stdSimplex.map K.relative.target z : Fin TA.numVertices → ℝ) = x ∧
        (stdSimplex.map K'.relative.source z : Fin TB.numVertices → ℝ) = y := by
    intro x y
    rw [hmeet]
    constructor
    · rintro ⟨q, hx, hy⟩
      obtain ⟨⟨z, hz⟩, rfl⟩ := U.toHomeomorph.surjective q
      rw [← zero_eq_halfLineMk] at hx hy
      let z' : stdSimplex ℝ (Fin U.numVertices) :=
        ⟨z, mem_stdSimplex_of_mem_stdRealization (K := U.complex) hz⟩
      refine ⟨z', hz, ?_, ?_⟩
      · exact congrArg Subtype.val (TA.toHomeomorph.injective ((K.target_point z' hz
          (map_mem_stdRealization K.relative.target_strictMono.injective
            K.relative.image_target_mem hz)).trans hx.symm))
      · exact congrArg Subtype.val (TB.toHomeomorph.injective ((K'.source_point z' hz
          (map_mem_stdRealization K'.relative.source_strictMono.injective
            K'.relative.image_source_mem hz)).trans hy.symm))
    · rintro ⟨z, hz, hzx, hzy⟩
      refine ⟨U.toHomeomorph ⟨_, hz⟩, ?_, ?_⟩ <;> rw [← zero_eq_halfLineMk]
      · exact Eq.trans (congrArg TA.toHomeomorph (Subtype.ext hzx.symm)) (K.target_point z hz
          (map_mem_stdRealization K.relative.target_strictMono.injective
            K.relative.image_target_mem hz))
      · exact Eq.trans (congrArg TB.toHomeomorph (Subtype.ext hzy.symm)) (K'.source_point z hz
          (map_mem_stdRealization K'.relative.source_strictMono.injective
            K'.relative.image_source_mem hz))
  obtain ⟨T₃, f, g, hf, hg, hfg, hmv, -, hfaces, hpA, hpB, -⟩ :=
    exists_glued_triangulation TA TB U.complex K.relative.target_strictMono
      K'.relative.source_strictMono hcommon hΦc hΦ'c hΦi
    hΦ'i hcov hmeet'
  have hP : TuraevViro.Excision.IsPushout U.complex.toPreAbstractSimplicialComplex
      TA.complex.toPreAbstractSimplicialComplex TB.complex.toPreAbstractSimplicialComplex
      T₃.complex.toPreAbstractSimplicialComplex K.relative.target K'.relative.source f g :=
    { strictMono_left := K.relative.target_strictMono
      strictMono_right := K'.relative.source_strictMono
      strictMono_inl := hf
      strictMono_inr := hg
      image_left_mem := K.relative.image_target_mem
      image_right_mem := K'.relative.image_source_mem
      comp_eq := hfg
      faces_iff := hfaces
      common := fun t ht t' ht' he => by
        have hex : ∀ x ∈ t, ∃ c, K.relative.target c = x ∧ K'.relative.source c ∈ t' := by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (he.le (Finset.mem_image_of_mem f hx))
          obtain ⟨c, rfl, rfl⟩ := hmv x y hxy.symm
          exact ⟨c, rfl, hy⟩
        refine ⟨Finset.univ.filter fun c => K.relative.target c ∈ t, ?_, ?_⟩
        · refine hcommon _ ?_ ?_
          · convert ht using 1
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨c, hc, hcx⟩ => hcx ▸ hc,
              fun hx => let ⟨c, hc, _⟩ := hex x hx; ⟨c, hc.symm ▸ hx, hc⟩⟩
          · convert ht' using 1
            ext y
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨c, hc, hcy⟩ => ?_, fun hy => ?_⟩
            · obtain ⟨c', hc', hc''⟩ := hex _ hc
              exact hcy ▸ K.relative.target_strictMono.injective hc' ▸ hc''
            · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 (he.ge (Finset.mem_image_of_mem g hy))
              obtain ⟨c, rfl, rfl⟩ := hmv x y hxy
              exact ⟨c, hx, rfl⟩
        · ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨c, hc, hcx⟩ => hcx ▸ hc,
            fun hx => let ⟨c, hc, _⟩ := hex x hx; ⟨c, hc.symm ▸ hx, hc⟩⟩
      singleton_mem_left := TA.singleton_mem
      singleton_mem_right := TB.singleton_mem
      singleton_mem := T₃.singleton_mem }
  -- the positive orderings of the union
  have hzero : ∀ {A : Type} {F : Type} (c : EuclideanHalfSpace 1 × F → A) {a : A},
      (∀ q, a ≠ c (⟨0, le_rfl⟩, q)) → a ∉ c '' {p | p.1.1 0 = 0} := by
    intro A F c a ha
    rintro ⟨⟨u, q⟩, hu, rfl⟩
    obtain rfl : u = ⟨0, le_rfl⟩ :=
      ((halfLine_coord_eq_zero_iff u).1 hu).trans zero_eq_halfLineMk.symm
    exact ha q rfl
  have hleft : ∀ σ : Fin 4 → Fin TA.numVertices, Injective σ → Finset.univ.image σ ∈ TA.faces →
      (T₃.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) (f ∘ σ) ↔
        TA.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) σ) := by
    intro σ hσ hσA
    refine isPositiveOrderingOver_comp_iff_of_inner hf.injective hΦi hpA hji.1
      (fun q => (hΦ q).symm) hσA (by rw [← Finset.image_image]; exact hP.image_inl_mem _ hσA)
      (fun t w hx hw => ?_) (fun t m hx hm => ?_)
    · obtain ⟨hd, hp⟩ := hoff w (hzero _ fun q hq =>
        ne_mk_targetCollar K hσ t hx q (hw.symm.trans (congrArg (Quot.mk _) hq)))
      exact ⟨hd, preservesAt_orientBy reversed hp⟩
    · rcases h.1.2.2.1.1.ge (mem_univ m) with hm' | ⟨w', rfl⟩
      · exact hm'
      · obtain ⟨q, hq, -⟩ := (hmeet _ _).1 (hm.symm.trans (hΦ' w').symm)
        exact absurd hq (by rw [← zero_eq_halfLineMk]; exact ne_mk_targetCollar K hσ t hx q)
  have hright : ∀ σ : Fin 4 → Fin TB.numVertices, Injective σ → Finset.univ.image σ ∈ TB.faces →
      (T₃.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) (g ∘ σ) ↔
        TB.IsPositiveOrderingOver (orientBy reversed W'.orientation) (Quot.mk _) σ) := by
    intro σ hσ hσB
    refine isPositiveOrderingOver_comp_iff_of_inner hg.injective hΦ'i hpB hji.2
      (fun q => (hΦ' q).symm) hσB (by rw [← Finset.image_image]; exact hP.image_inr_mem _ hσB)
      (fun t w hx hw => ?_) (fun t m hx hm => ?_)
    · obtain ⟨hd, hp⟩ := hoff' w (hzero _ fun q hq =>
        ne_mk_sourceCollar K' hσ t hx q (hw.symm.trans (congrArg (Quot.mk _) hq)))
      exact ⟨hd, preservesAt_orientBy reversed hp⟩
    · rcases h.1.2.2.1.1.ge (mem_univ m) with ⟨w', rfl⟩ | hm'
      · obtain ⟨q, -, hq⟩ := (hmeet _ _).1 ((hΦ w').trans hm)
        exact absurd hq (by rw [← zero_eq_halfLineMk]; exact ne_mk_sourceCollar K' hσ t hx q)
      · exact hm'
  have hQ : {s : Fin 4 → Fin T₃.numVertices |
        T₃.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) s} =
      gluedOrientation f g
        {s | TA.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) s}
        {s | TB.IsPositiveOrderingOver (orientBy reversed W'.orientation) (Quot.mk _) s} := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsi, hsT, -⟩ := id hs
      rcases (hfaces _).1 hsT with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
      · obtain ⟨a, ha, hat, rfl⟩ := exists_lift hf.injective hsi he
        exact Or.inl ⟨a, (hleft a ha (hat ▸ ht)).1 hs, rfl⟩
      · obtain ⟨a, ha, hat, rfl⟩ := exists_lift hg.injective hsi he
        exact Or.inr ⟨a, (hright a ha (hat ▸ ht)).1 hs, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact (hleft a ha.1 ha.2.1).2 ha
      · exact (hright a ha.1 ha.2.1).2 ha
  let R : RelativeComplex T.closure T''.closure T₃.complex.toPreAbstractSimplicialComplex
      {s | T₃.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) s} :=
    { source := f ∘ K.relative.source
      target := g ∘ K'.relative.target
      source_strictMono := hf.comp K.relative.source_strictMono
      target_strictMono := hg.comp K'.relative.target_strictMono
      singleton_mem := T₃.singleton_mem
      isManifold := isCombinatorialManifoldWithBoundary_glued hP
      isOrientation := hQ ▸ isOrientation_glued hP
      boundary_faces := boundary_faces_glued hP
      common_faces := common_faces_glued hP
      source_orientation := fun t w ht htK hw hL => by
        rw [hQ]
        exact source_orientation_glued hP t w ht htK hw hL
      target_orientation := fun t w ht htK hw hL => by
        rw [hQ]
        exact target_orientation_glued hP t w ht htK hw hL
      disc_sides := disc_sides_glued hP }
  have hcomp : ∀ {a b c : ℕ} (φ : Fin b → Fin c) (ψ : Fin a → Fin b) (x : stdSimplex ℝ (Fin a)),
      (stdSimplex.map (φ ∘ ψ) x : Fin c → ℝ) = stdSimplex.map φ (stdSimplex.map ψ x) :=
    fun φ ψ x => congrArg (fun z : stdSimplex ℝ _ => (z : _ → ℝ))
      (stdSimplex.map_comp_apply _ _ _).symm
  refine ⟨{ triangulation := T₃
            relative := R
            source_point := fun x hx hy => ?_
            target_point := fun x hx hy => ?_ }, f, g, ?_⟩
  · have hA := map_mem_stdRealization K.relative.source_strictMono.injective
      K.relative.image_source_mem hx
    have hy' : (stdSimplex.map f (stdSimplex.map K.relative.source x) : Fin T₃.numVertices → ℝ) ∈
        T₃.complex.stdRealization := hcomp f K.relative.source x ▸ hy
    refine (congrArg T₃.toHomeomorph (Subtype.ext (hcomp f K.relative.source x))).trans
      ((hpA _ hA hy').trans ?_)
    rw [K.source_point x hx hA]
    exact (by simpa only [zero_eq_halfLineMk] using hsrc (T.triangulation.toHomeomorph ⟨_, hx⟩))
  · have hB := map_mem_stdRealization K'.relative.target_strictMono.injective
      K'.relative.image_target_mem hx
    have hy' : (stdSimplex.map g (stdSimplex.map K'.relative.target x) : Fin T₃.numVertices → ℝ) ∈
        T₃.complex.stdRealization := hcomp g K'.relative.target x ▸ hy
    refine (congrArg T₃.toHomeomorph (Subtype.ext (hcomp g K'.relative.target x))).trans
      ((hpB _ hB hy').trans ?_)
    rw [K'.target_point x hx hB]
    exact (by simpa only [zero_eq_halfLineMk] using htgt (T''.triangulation.toHomeomorph ⟨_, hx⟩))
  · exact
      { strictMono_left := hf
        strictMono_right := hg
        comp_target := hfg
        source_eq := fun _ => rfl
        target_eq := fun _ => rfl
        faces_iff := hfaces
        common := hP.common
        orientation_left := fun σ => (Set.ext_iff.1 hQ _).trans
          (comp_mem_gluedOrientation_left hP σ.toFun_injective (σ.image_toFun ▸ σ.2.2.2.2))
        orientation_right := fun σ => (Set.ext_iff.1 hQ _).trans
          (comp_mem_gluedOrientation_right hP (σ.image_toFun ▸ σ.2.2.2.2)) }

end ShortProofs.TuraevViroExtended
