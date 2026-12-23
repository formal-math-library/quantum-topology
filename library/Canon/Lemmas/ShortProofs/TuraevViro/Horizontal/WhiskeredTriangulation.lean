/-
The triangulation of a collapsed whiskering.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Pushout
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.CollapsedWhisker
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.LiftedOrderings

/-!
# The triangulation of a collapsed whiskering

Let the surface `A` be `S` glued to `l`, and let its triangulation `U` contain the triangulation
`T` of `S`.  A triangulated cylinder over `A` ending in `U` and a triangulated cobordism `W` from
`T` to `T'`, which share no simplex outside `T`, make a triangulation of the collapsed whiskering
of `W`: their union along `T`, with the positive orderings of both; vertices of the cylinder
below those of `T` come before those of the cobordism.

## Main results

* `exists_whiskered_triangulation`: this triangulation.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB TuraevViro TuraevViro.Excision

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N P : ClosedOrientedManifold 1} {reversed : Bool} {ι ι' : Type}
  {p : ι → N.carrier} {p' : ι' → P.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {l : BordismB N P}
  {A B : BordismB (ClosedOrientedManifold.empty 1) P}
  {W : BordismB.TwoBordism S S'} {X : BordismB.TwoBordism A B}
  {a₁ : S.carrier → A.carrier} {a₂ : l.carrier → A.carrier}
  {b₁ : S'.carrier → B.carrier} {b₂ : l.carrier → B.carrier}
  {j : W.carrier → X.carrier} {j' : (TwoBordism.cylinder l).carrier → X.carrier}

/-- The collapse is injective on the interior. -/
theorem injOn_mk_interior {M N : ClosedOrientedManifold 1} {S S' : BordismB M N}
    (W : BordismB.TwoBordism S S') :
    InjOn (Quot.mk W.SameSegment) (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).interior W.carrier) := by
  intro x hx x' _ he
  rcases (collapsed_mk_eq_iff W).1 he with he | ⟨y, u, u', rfl, -⟩
  · exact he
  · exact absurd ⟨(halfLineMk 0, (cylinderDiffeomorph N).symm (u, y)),
      halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
      (notMem_image_zero_of_isInteriorPoint W.isLocalDiffeomorph_outCollar hx)

/-- The triangulation of a triangulated cobordism is compatible with its smooth structure. -/
theorem isSmoothlyOrientable_of_triangulation {W : BordismB.TwoBordism S S'}
    {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
    (K : CobordismTriangulation W T T') :
    K.triangulation.IsSmoothlyOrientable (orientBy reversed W.orientation) (Quot.mk _) 3 := by
  intro s hs
  obtain ⟨-, hswap, -, -, hcard⟩ := K.relative.isOrientation
  refine ⟨hcard s hs, fun hc => ?_⟩
  let v : Fin 4 → Fin K.triangulation.numVertices := s.orderEmbOfFin hc
  have hvi : Injective v := (s.orderEmbOfFin hc).injective
  have hvs : Finset.univ.image v = s := Finset.image_orderEmbOfFin_univ s hc
  have hv := hswap v hvi (hvs ▸ hs) (Equiv.swap 0 1)
  rw [Equiv.Perm.sign_swap (by decide)] at hv
  by_cases hq : K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation)
      (Quot.mk _) v
  · exact ⟨v, hvs, hq⟩
  · exact ⟨v ∘ Equiv.swap 0 1, by rw [← Finset.image_image, Finset.image_univ_equiv, hvs],
      hv.2 (iff_of_false hq (by decide))⟩

/-- **A collapsed cobordism that is the union of two collapsed cobordisms along a part is
triangulated by the union of their triangulations**, with the same positive orderings.  The
vertices of the first below all of the part come before those of the second, and those above all
of a nonempty part after them. -/
theorem exists_union_triangulation {A₀ A₁ : BordismB (ClosedOrientedManifold.empty 1) P}
    {E : BordismB.TwoBordism A₀ A₁} {a : S.carrier → A₁.carrier}
    {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
    (K : CobordismTriangulation W T T') {U₀ : SurfaceTriangulation reversed A₀ p'}
    {U : SurfaceTriangulation reversed A₁ p'} (Z : CobordismTriangulation E U₀ U)
    {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices} (he : StrictMono e)
    (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
    (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a (T.triangulation.toHomeomorph ⟨_, hx⟩))
    (hfull : ∀ u : Finset (Fin T.triangulation.numVertices),
      u.image (Z.relative.target ∘ e) ∈ Z.triangulation.faces →
        u.image K.relative.source ∈ K.triangulation.faces → u ∈ T.triangulation.faces)
    {Φ : E.Collapsed → X.Collapsed} {Φ' : W.Collapsed → X.Collapsed}
    {φ : E.carrier → X.carrier} {φ' : W.carrier → X.carrier} (hc : Continuous Φ)
    (hc' : Continuous Φ') (hi : Injective Φ) (hi' : Injective Φ')
    (hφ : ∀ q, Φ (Quot.mk _ q) = Quot.mk _ (φ q)) (hφ' : ∀ q, Φ' (Quot.mk _ q) = Quot.mk _ (φ' q))
    (hcov : range Φ ∪ range Φ' = univ)
    (hmeet : ∀ x y, Φ x = Φ' y ↔ ∃ q : S.carrier,
      x = Quot.mk _ (E.targetCollar (halfLineMk 0, a q)) ∧
        y = Quot.mk _ (W.sourceCollar (halfLineMk 0, q)))
    (hI : ∀ q, ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint q →
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) φ q ∧
        E.orientation.PreservesAt X.orientation φ q)
    (hI' : ∀ q, ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint q →
      MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) φ' q ∧
        W.orientation.PreservesAt X.orientation φ' q) :
    ∃ (V : TriangulationB X.Collapsed) (f : Fin Z.triangulation.numVertices → Fin V.numVertices)
      (g : Fin K.triangulation.numVertices → Fin V.numVertices),
      IsPushout T.triangulation.complex.toPreAbstractSimplicialComplex
          Z.triangulation.complex.toPreAbstractSimplicialComplex
          K.triangulation.complex.toPreAbstractSimplicialComplex
          V.complex.toPreAbstractSimplicialComplex (Z.relative.target ∘ e) K.relative.source f g ∧
      V.IsSmoothlyOrientable (orientBy reversed X.orientation) (Quot.mk _) 3 ∧
      (∀ σ : Fin 4 → Fin Z.triangulation.numVertices, Injective σ →
        Finset.univ.image σ ∈ Z.triangulation.faces →
        (V.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) (f ∘ σ) ↔
          Z.triangulation.IsPositiveOrderingOver (orientBy reversed E.orientation) (Quot.mk _)
            σ)) ∧
      (∀ σ : Fin 4 → Fin K.triangulation.numVertices, Injective σ →
        Finset.univ.image σ ∈ K.triangulation.faces →
        (V.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) (g ∘ σ) ↔
          K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
            σ)) ∧
      (∀ (x : stdSimplex ℝ (Fin Z.triangulation.numVertices))
        (hx : (x : Fin Z.triangulation.numVertices → ℝ) ∈
          Z.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map f x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization),
        V.toHomeomorph ⟨_, hy⟩ = Φ (Z.triangulation.toHomeomorph ⟨_, hx⟩)) ∧
      (∀ (x : stdSimplex ℝ (Fin K.triangulation.numVertices))
        (hx : (x : Fin K.triangulation.numVertices → ℝ) ∈
          K.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map g x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization),
        V.toHomeomorph ⟨_, hy⟩ = Φ' (K.triangulation.toHomeomorph ⟨_, hx⟩)) ∧
      ∀ x y, ((∀ z, x < Z.relative.target (e z)) → f x < g y) ∧
        (0 < T.triangulation.numVertices → (∀ z, Z.relative.target (e z) < x) → g y < f x) := by
  have hUmem := fun x hx => CobordismTriangulation.map_mem_stdRealization
    (A := T.triangulation.complex) (L := U.triangulation.complex) e heU x hx
  -- the two copies of `T` in the pieces
  have hA : ∀ (z : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hz : (z : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map (Z.relative.target ∘ e) z : Fin Z.triangulation.numVertices → ℝ) ∈
          Z.triangulation.complex.stdRealization,
        Z.triangulation.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (E.targetCollar
            (halfLineMk 0, a (T.triangulation.toHomeomorph ⟨_, hz⟩))) := fun z hz => by
    rw [← hep z hz (hUmem z hz), ← stdSimplex.map_comp_apply]
    exact ⟨_, Z.target_apply _ (hUmem z hz)⟩
  have hmeet' : ∀ x y, Φ (Z.triangulation.toHomeomorph x) = Φ' (K.triangulation.toHomeomorph y) ↔
      ∃ z : stdSimplex ℝ (Fin T.triangulation.numVertices),
        (z : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization ∧
        (stdSimplex.map (Z.relative.target ∘ e) z : Fin Z.triangulation.numVertices → ℝ) = x ∧
        (stdSimplex.map K.relative.source z : Fin K.triangulation.numVertices → ℝ) = y := by
    intro x y
    rw [hmeet]
    constructor
    · rintro ⟨q, hx, hy⟩
      obtain ⟨⟨z, hz⟩, rfl⟩ := T.triangulation.toHomeomorph.surjective q
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz
      let z' : stdSimplex ℝ (Fin T.triangulation.numVertices) := ⟨z, hzw.1⟩
      obtain ⟨hm, hZ⟩ := hA z' hz
      exact ⟨z', hz, congrArg Subtype.val (Z.triangulation.toHomeomorph.injective
          (hZ.trans hx.symm) : (⟨_, hm⟩ : Z.triangulation.complex.stdRealization) = x),
        congrArg Subtype.val (K.triangulation.toHomeomorph.injective
          ((K.source_apply z' hz).trans hy.symm))⟩
    · rintro ⟨z, hz, hx, hy⟩
      obtain ⟨hm, hZ⟩ := hA z hz
      exact ⟨_, by rw [← hZ]; exact congrArg _ (Subtype.ext hx.symm),
        by rw [← K.source_apply z hz]; exact congrArg _ (Subtype.ext hy.symm)⟩
  obtain ⟨V, f, g, hf, hg, hfg, hmeetv, hcovv, hfaces, hpf, hpg, hlt⟩ := exists_glued_triangulation
    Z.triangulation K.triangulation T.triangulation.complex (a := Z.relative.target ∘ e)
    (b := K.relative.source) (Z.relative.target_strictMono.comp he) K.relative.source_strictMono
    hfull hc hc' hi hi' hcov hmeet'
  have hA' : ∀ s ∈ Z.triangulation.faces, s.image f ∈ V.faces := fun s hs =>
    (hfaces _).2 (Or.inl ⟨s, hs, rfl⟩)
  have hB' : ∀ s ∈ K.triangulation.faces, s.image g ∈ V.faces := fun s hs =>
    (hfaces _).2 (Or.inr ⟨s, hs, rfl⟩)
  have hZK : ∀ σ : Fin 4 → Fin Z.triangulation.numVertices, Injective σ →
      Finset.univ.image σ ∈ Z.triangulation.faces →
      (V.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) (f ∘ σ) ↔
        Z.triangulation.IsPositiveOrderingOver
          (orientBy reversed E.orientation) (Quot.mk _) σ) :=
    fun σ hσ hσm => isPositiveOrderingOver_lift_iff hf.injective hA' hpf (φ := φ)
      (fun q => (hφ q).symm)
      (fun q hq => ⟨(hI q hq).1,
        preservesAt_orientBy_both reversed (hI q hq).2⟩)
      (injOn_mk_interior X) (isSmoothlyOrientable_of_triangulation Z)
      hσ hσm
  have hKK : ∀ σ : Fin 4 → Fin K.triangulation.numVertices, Injective σ →
      Finset.univ.image σ ∈ K.triangulation.faces →
      (V.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) (g ∘ σ) ↔
        K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) σ) :=
    fun σ hσ hσm => isPositiveOrderingOver_lift_iff hg.injective hB' hpg (φ := φ')
      (fun q => (hφ' q).symm)
      (fun q hq => ⟨(hI' q hq).1,
        preservesAt_orientBy_both reversed (hI' q hq).2⟩)
      (injOn_mk_interior X) (isSmoothlyOrientable_of_triangulation K) hσ hσm
  have hpush : IsPushout T.triangulation.complex.toPreAbstractSimplicialComplex
      Z.triangulation.complex.toPreAbstractSimplicialComplex
      K.triangulation.complex.toPreAbstractSimplicialComplex
      V.complex.toPreAbstractSimplicialComplex (Z.relative.target ∘ e) K.relative.source f g :=
    { strictMono_left := Z.relative.target_strictMono.comp he
      strictMono_right := K.relative.source_strictMono
      strictMono_inl := hf
      strictMono_inr := hg
      image_left_mem := fun u hu => by
        rw [← Finset.image_image]
        exact Z.relative.image_target_mem _ (heU u hu)
      image_right_mem := fun u hu => K.relative.image_source_mem u hu
      comp_eq := hfg
      faces_iff := hfaces
      common := fun t ht t' ht' heq => by
        classical
        let u := Finset.univ.filter fun z => (Z.relative.target ∘ e) z ∈ t
        have hu : u.image (Z.relative.target ∘ e) = t := by
          refine Finset.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
            exact (Finset.mem_filter.1 hz).2
          · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (heq.le (Finset.mem_image_of_mem f hx))
            obtain ⟨z, rfl, -⟩ := hmeetv x y hy.symm
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ z, hx⟩)
        have hu' : u.image K.relative.source = t' := by
          refine Finset.image_injective hg.injective ?_
          rw [← heq, ← hu, Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun z _ => (hfg z).symm
        exact ⟨u, hfull u (hu.symm ▸ ht) (hu'.symm ▸ ht'), hu⟩
      singleton_mem_left := Z.relative.singleton_mem
      singleton_mem_right := K.relative.singleton_mem
      singleton_mem := fun w => V.singleton_mem w }
  refine ⟨V, f, g, hpush, fun s hs => ?_, hZK, hKK, hpf, hpg, hlt⟩
  rcases (hfaces s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨hc₁, hex⟩ := isSmoothlyOrientable_of_triangulation Z t ht
    rw [Finset.card_image_of_injective _ hf.injective]
    refine ⟨hc₁, fun hc => ?_⟩
    obtain ⟨v, rfl, hv⟩ := hex hc
    exact ⟨f ∘ v, Finset.image_image.symm, (hZK v hv.1 ht).2 hv⟩
  · obtain ⟨hc₁, hex⟩ := isSmoothlyOrientable_of_triangulation K t ht
    rw [Finset.card_image_of_injective _ hg.injective]
    refine ⟨hc₁, fun hc => ?_⟩
    obtain ⟨v, rfl, hv⟩ := hex hc
    exact ⟨g ∘ v, Finset.image_image.symm, (hKK v hv.1 ht).2 hv⟩

/-- **The collapsed whiskering is triangulated by the union of a triangulated cylinder over the
glued surface and the triangulated cobordism.** -/
theorem exists_whiskered_triangulation
    (h : TwoBordism.IsHorizontalGluing W (TwoBordism.cylinder l) X a₁ a₂ b₁ b₂ j j')
    {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
    (K : CobordismTriangulation W T T') {U₀ U : SurfaceTriangulation reversed A p'}
    (Z : CobordismTriangulation (TwoBordism.cylinder A) U₀ U)
    {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices} (he : StrictMono e)
    (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
    (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a₁ (T.triangulation.toHomeomorph ⟨_, hx⟩))
    (hfull : ∀ u : Finset (Fin T.triangulation.numVertices),
      u.image (Z.relative.target ∘ e) ∈ Z.triangulation.faces →
        u.image K.relative.source ∈ K.triangulation.faces → u ∈ T.triangulation.faces) :
    ∃ (V : TriangulationB X.Collapsed) (f : Fin Z.triangulation.numVertices → Fin V.numVertices)
      (g : Fin K.triangulation.numVertices → Fin V.numVertices),
      IsPushout T.triangulation.complex.toPreAbstractSimplicialComplex
          Z.triangulation.complex.toPreAbstractSimplicialComplex
          K.triangulation.complex.toPreAbstractSimplicialComplex
          V.complex.toPreAbstractSimplicialComplex (Z.relative.target ∘ e) K.relative.source f g ∧
      V.IsSmoothlyOrientable (orientBy reversed X.orientation) (Quot.mk _) 3 ∧
      (∀ σ : Fin 4 → Fin Z.triangulation.numVertices, Injective σ →
        Finset.univ.image σ ∈ Z.triangulation.faces →
        (V.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) (f ∘ σ) ↔
          Z.triangulation.IsPositiveOrderingOver
            (orientBy reversed (TwoBordism.cylinder A).orientation) (Quot.mk _) σ)) ∧
      (∀ σ : Fin 4 → Fin K.triangulation.numVertices, Injective σ →
        Finset.univ.image σ ∈ K.triangulation.faces →
        (V.IsPositiveOrderingOver (orientBy reversed X.orientation) (Quot.mk _) (g ∘ σ) ↔
          K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
            σ)) ∧
      (∀ (x : stdSimplex ℝ (Fin U₀.triangulation.numVertices))
        (hx : (x : Fin U₀.triangulation.numVertices → ℝ) ∈
          U₀.triangulation.complex.stdRealization),
        ∃ hy : (stdSimplex.map (f ∘ Z.relative.source) x : Fin V.numVertices → ℝ) ∈
            V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ =
            Quot.mk _ (X.sourceCollar (halfLineMk 0, U₀.triangulation.toHomeomorph ⟨_, hx⟩))) ∧
      (∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
        (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈
          T'.triangulation.complex.stdRealization),
        ∃ hy : (stdSimplex.map (g ∘ K.relative.target) x : Fin V.numVertices → ℝ) ∈
            V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ =
            Quot.mk _
              (X.targetCollar (halfLineMk 0, b₁ (T'.triangulation.toHomeomorph ⟨_, hx⟩)))) ∧
      (∀ (x : stdSimplex ℝ (Fin U.triangulation.numVertices))
        (hx : (x : Fin U.triangulation.numVertices → ℝ) ∈ U.triangulation.complex.stdRealization)
        (q : l.carrier), U.triangulation.toHomeomorph ⟨_, hx⟩ = a₂ q →
        ∃ hy : (stdSimplex.map (f ∘ Z.relative.target) x : Fin V.numVertices → ℝ) ∈
            V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ = Quot.mk _ (X.targetCollar (halfLineMk 0, b₂ q))) ∧
      ∀ x y, (∀ z, x < Z.relative.target (e z)) → f x < g y := by
  obtain ⟨Φ, Φ', φ, φ', hc, hc', hi, hi', hφ, hφ', hcov, hmeet, hsrc, htgt₂, htgt₁, hI, hI'⟩ :=
    exists_collapsed_whisker_maps h
  obtain ⟨V, f, g, hpush, hV, hZK, hKK, hpf, hpg, hlt⟩ := exists_union_triangulation K Z he heU
    hep hfull hc hc' hi hi' hφ hφ' hcov hmeet
    (fun q hq => ⟨(hI q hq).1.mdifferentiableAt (by simp), (hI q hq).2⟩)
    fun q hq => ⟨(hI' q hq).1.mdifferentiableAt (by simp), (hI' q hq).2⟩
  have hA' := fun s (hs : s ∈ Z.triangulation.faces) => hpush.image_inl_mem s hs
  have hB' := fun s (hs : s ∈ K.triangulation.faces) => hpush.image_inr_mem s hs
  refine ⟨V, f, g, hpush, hV, hZK, hKK, fun x hx => ?_, fun x hx => ?_,
    fun x hx q hq => ?_, fun x y => (hlt x y).1⟩
  · rw [← stdSimplex.map_comp_apply]
    refine ⟨CobordismTriangulation.map_mem_stdRealization (A := Z.triangulation.complex) f hA' _
      (CobordismTriangulation.map_mem_stdRealization Z.relative.source
        (fun u hu => Z.relative.image_source_mem u hu) x hx), ?_⟩
    rw [hpf _ (CobordismTriangulation.map_mem_stdRealization Z.relative.source
      (fun u hu => Z.relative.image_source_mem u hu) x hx), Z.source_apply x hx]
    exact hsrc _
  · rw [← stdSimplex.map_comp_apply]
    refine ⟨CobordismTriangulation.map_mem_stdRealization (A := K.triangulation.complex) g hB' _
      (CobordismTriangulation.map_mem_stdRealization K.relative.target
        (fun u hu => K.relative.image_target_mem u hu) x hx), ?_⟩
    rw [hpg _ (CobordismTriangulation.map_mem_stdRealization K.relative.target
      (fun u hu => K.relative.image_target_mem u hu) x hx), K.target_apply x hx]
    exact htgt₁ _
  · rw [← stdSimplex.map_comp_apply]
    refine ⟨CobordismTriangulation.map_mem_stdRealization (A := Z.triangulation.complex) f hA' _
      (CobordismTriangulation.map_mem_stdRealization Z.relative.target
        (fun u hu => Z.relative.image_target_mem u hu) x hx), ?_⟩
    rw [hpf _ (CobordismTriangulation.map_mem_stdRealization Z.relative.target
      (fun u hu => Z.relative.image_target_mem u hu) x hx), Z.target_apply x hx, hq]
    exact htgt₂ q

end ShortProofs.TuraevViroExtended
