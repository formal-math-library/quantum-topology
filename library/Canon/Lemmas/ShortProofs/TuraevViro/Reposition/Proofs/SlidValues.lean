/-
The values of a slide of an arc onto the chord of a slid disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.SlideValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlidRim
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineBand
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SlidCorners

/-!
# Values across the chord of a slid disc

On a surface cut open to a disc with a chord, a band along the old spine whose rim runs along two
arcs beside the chord, and a band along the spine with the chord in the place of the second arc,
have rims that differ by a slide.  So their values from another surface agree in the row of the
discs up to weights.

## Main results

* `IsBandIn.hasBandValue`, `exists_hasBandValue_of_spine`: bands with their values.
* `IsBandIn.dart_word`: the rim of a band as a round list of darts.
* `exists_slid_values`: **the star rim and the values.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open ShortProofs.TuraevViro
open TuraevViro.Excision (leftDualColours)
open scoped Manifold

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TreeShape DiscMoves

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : κ → F}

/-- **The rim of a band as a round list of darts.** -/
theorem IsBandIn.dart_word [Finite Rm] (h : IsBandIn S M o base Y Γ j disc) {pair : Rm → Rm}
    {b₀ : Rm} {T : TreeShape} {arcs segs : List (List Rm)} {cs : List κ}
    (hrim : IsSubdividedRim S pair b₀ T arcs cs segs) :
    (segs.map (·.map j)).flatten.Nodup ∧ (segs.map (·.map j)).flatten.head? = some (j b₀) ∧
      (∀ x, (Y (M.face x) = none ∧ M.edge x ∈ Γ) ↔ x ∈ (segs.map (·.map j)).flatten) ∧
      ((segs.map (·.map j)).flatten ++ [j b₀]).IsChain fun x y => IsNextIn M Γ y (M.flip x) := by
  rw [← List.map_flatten]
  have hhead : segs.flatten.head? = some b₀ := by
    obtain ⟨A, segs', hs, hA⟩ := hrim.head_eq
    subst hs
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil (hrim.ne_nil A List.mem_cons_self)
    exact congrArg some hA
  refine ⟨((hrim.segWord.perm.flatten).nodup_iff.2 hrim.nodup).map h.cutRim.injective,
    by rw [List.head?_map, hhead]; rfl, fun x => ?_, ?_⟩
  · refine (Set.ext_iff.1 h.cutRim.range_eq x).symm.trans ⟨?_, fun hx => ?_⟩
    · rintro ⟨b, rfl⟩
      exact List.mem_map_of_mem (hrim.cover b)
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨b, rfl⟩
  · obtain ⟨hc, hl⟩ := hrim.isChain_flatten
    have hR : ∀ {a b : Rm}, S.next b = a → IsNextIn M Γ (j b) (M.flip (j a)) := fun {a b} e =>
      e ▸ h.isNextIn_next b
    refine List.isChain_append.2 ⟨(List.isChain_map j).2 (hc.imp fun a b e => hR e),
      List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    obtain rfl := hy
    rw [List.getLast?_map] at hx
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact hR (hl a ha b₀ hhead)

end Word

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {V : Type*} {N : ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation reversed S₀ p} {T : SurfaceTriangulation reversed S p}
  {ρ : Fin T.triangulation.numVertices → V}

omit [Fintype ι] in
/-- Edges named by their labels. -/
theorem labelledEdges_image_eq (hρ : Injective ρ)
    (Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ
      ((fun e : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge =>
          (ρ e.1.1, ρ e.1.2)) '' Γ) = Γ := by
  ext e
  refine ⟨?_, fun he => ⟨e, he, rfl⟩⟩
  rintro ⟨e', he', ee⟩
  obtain rfl : e' = e := Subtype.ext (Prod.ext (hρ (congrArg Prod.fst ee))
    (hρ (congrArg Prod.snd ee)))
  exact he'

/-- **The values of a band**, with its spine and its sides named by their labels. -/
theorem IsBandIn.hasBandValue {Rm κ : Type} [Finite Rm] [Fintype κ] {Sh : BandShape C Rm κ}
    {idx : κ → ι} (hD : D.1 ≠ 0) (hρ : Injective ρ) (K : CobordismTriangulation W T₀ T)
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y) Γ j
      fun i => Sum.inr (idx i))
    (hcut : h.cutRim.IsCutSphere k C T.closure.orientation T.closure.base) :
    HasBandValue W T₀ Y r D Sh idx
      ((fun e : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge =>
          (ρ e.1.1, ρ e.1.2)) '' Γ)
      (fun b => (ρ (j b).1.1, ρ (j b).1.2))
      (fun g θ => (h.bandFunctional hcut g θ r.1 D.1⁻¹).comp (K.relative.map k Y r D)) T ρ := by
  have hΓ := labelledEdges_image_eq hρ Γ
  have key : ∀ Γ', Γ = Γ' →
      ∀ (h' : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base
        (T.closure.colours Y) Γ' j fun i => Sum.inr (idx i))
        (hcut' : h'.cutRim.IsCutSphere k C T.closure.orientation T.closure.base) g θ,
      h'.bandFunctional hcut' g θ r.1 D.1⁻¹ = h.bandFunctional hcut g θ r.1 D.1⁻¹ := by
    rintro _ rfl h' hcut' g θ
    rfl
  have h' : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ
        ((fun e : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge =>
          (ρ e.1.1, ρ e.1.2)) '' Γ)) j
      fun i => Sum.inr (idx i) := hΓ.symm ▸ h
  have hcut' : h'.cutRim.IsCutSphere k C T.closure.orientation T.closure.base := by
    revert h'
    rw [hΓ]
    exact fun h' => hcut
  refine ⟨j, h', hcut', fun b => rfl, ⟨K⟩, fun K' g θ => ?_⟩
  rw [key _ hΓ.symm h' hcut' g θ, TVInvariance.map_eq_map Y r D hD K' K]

/-- **A band along a spine, with its values.** -/
theorem exists_hasBandValue_of_spine (hD : D.1 ≠ 0) (hρ : Injective ρ)
    (hne : Nonempty (CobordismTriangulation W T₀ T))
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ) :
    ∃ (Rm : Type) (_ : Finite Rm) (Sh : BandShape C Rm ι) (ΓV : Set (V × V))
      (jV : Rm → V × V) (F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
        (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)),
      labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV = Γ ∧
        (∀ e ∈ ΓV, ∃ x ∈ Γ, (ρ x.1.1, ρ x.1.2) = e) ∧
        HasBandValue W T₀ Y r D Sh id ΓV jV F₀ T ρ := by
  obtain ⟨Rm, hfin, Sh, j, h, hcut⟩ :=
    exists_isBandIn_of_spine T.closure k (categoryDim_ne_zero k D.2 hD) hs Y
  obtain ⟨K⟩ := hne
  exact ⟨Rm, hfin, Sh, _, _, _, labelledEdges_image_eq hρ Γ, fun e he => he,
    h.hasBandValue Y r D (idx := id) hD hρ K hcut⟩

variable {Rm₁ Rm₂ κ₁ κ₂ : Type} [Finite Rm₁] [Finite Rm₂] [Fintype κ₁] [Fintype κ₂] [Nonempty κ₁]
  [Nonempty κ₂] {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂} {idx₁ : κ₁ → ι}
  {idx₂ : κ₂ → ι} {pair₁ : Rm₁ → Rm₁} {b₁ : Rm₁}
  {ΓV₁ ΓV₂ : Set (V × V)} {jV₁ : Rm₁ → V × V} {jV₂ : Rm₂ → V × V}
  {F₁ : (∀ lam q, 𝟙_ C ⟶ S₁.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S₁.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {F₂ : (∀ lam q, 𝟙_ C ⟶ S₂.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S₂.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {U : Type*} [DecidableEq U] {π : U → Fin T.triangulation.numVertices} {U₀ : List U} {I J : U}
  {u u' zs : List U} {D₁ D₂ : Finset (Finset U)}

open Classical in
/-- **The star rim and the values.**  The band along the old spine has a rim in which `AQ` follows
`AP`, and the two run beside the chord.  A band along the spine with the chord and without `AQ`
has the star rim, and the values of the two agree in the row. -/
theorem exists_slid_values (hD : D.1 ≠ 0)
    (hC : IsChordedDisc T.triangulation.complex.toPreAbstractSimplicialComplex π U₀ I J u u' zs
      D₁ D₂)
    (hrun : ((I :: u ++ [J]).map π).Nodup) (hρ : Injective ρ)
    (hold : labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₁ =
      pairEdges _ (sides (U₀.map π)))
    {j₁ : Rm₁ → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h₁ : IsBandIn S₁ T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₁) j₁
      fun i => Sum.inr (idx₁ i))
    (hj₁ : ∀ b, (ρ (j₁ b).1.1, ρ (j₁ b).1.2) = jV₁ b)
    (hv₁ : HasBandValue W T₀ Y r D S₁ idx₁ ΓV₁ jV₁ F₁ T ρ)
    {j₂ : Rm₂ → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h₂ : IsBandIn S₂ T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₂) j₂
      fun i => Sum.inr (idx₂ i))
    (hj₂ : ∀ b, (ρ (j₂ b).1.1, ρ (j₂ b).1.2) = jV₂ b)
    (hv₂ : HasBandValue W T₀ Y r D S₂ idx₂ ΓV₂ jV₂ F₂ T ρ)
    (hs₂ : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₂))
    (hp₁ : ∀ b, pair₁ b ≠ b → T.closure.toMap.flip (j₁ b) = j₁ (pair₁ b))
    (hp₁' : ∀ b, pair₁ b = b →
      T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip (j₁ b))) ≠ none)
    {q a r₀ c : TreeShape} (hq : q.len 0 ≠ 0) (ha : a.len 0 ≠ 0) (hr₀ : r₀.len 0 ≠ 0)
    {Wq Wa Wr Wc aq aa ar ac Cq Ca Cr Cc : List (List Rm₁)} {AP AQ : List Rm₁} {cs₁ : List κ₁}
    (hwq : q.IsSegmentWord (fun A => (A.map pair₁).reverse) Wq aq Cq)
    (hwa : a.IsSegmentWord (fun A => (A.map pair₁).reverse) Wa aa Ca)
    (hwr : r₀.IsSegmentWord (fun A => (A.map pair₁).reverse) Wr ar Cr)
    (hwc : c.IsSegmentWord (fun A => (A.map pair₁).reverse) Wc ac Cc)
    (hcirc : Cq ++ Ca ++ Cr ++ Cc = cs₁.map fun i => (S₁.side i).reverse)
    (hrim : IsSubdividedRim S₁ pair₁ b₁ (q.append (spike (spike a r₀) c))
      (aq ++ AP :: AQ :: ((aa ++ ar) ++ ac)) cs₁ (Wq ++ AP :: ((AQ :: (Wa ++
        (AQ.map pair₁).reverse :: Wr)) ++ (AP.map pair₁).reverse :: Wc)))
    (hQ : AQ ≠ []) (hlong : AP.tail ≠ [])
    (hverts : ((AP ++ AQ).map j₁).map T.closure.toMap.vert ++
          [T.closure.toMap.vert (T.closure.toMap.flip (j₁ (AQ.getLast hQ)))] =
          (I :: u ++ [J]).map π ∨
        ((AP ++ AQ).map j₁).map T.closure.toMap.vert ++
          [T.closure.toMap.vert (T.closure.toMap.flip (j₁ (AQ.getLast hQ)))] =
          ((I :: u ++ [J]).map π).reverse)
    (hΓ₂ : ∀ x, T.closure.toMap.edge x ∈
        labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₂ ↔
      T.closure.toMap.edge x ∈ chordEdges _ π U₀ I J zs ∧
        x ∉ AQ.map j₁ ∧ T.closure.toMap.flip x ∉ AQ.map j₁) :
    ∃ (CH : List T.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
      (pair₂ : Rm₂ → Rm₂) (b₂ : Rm₂) (aq' R₁' R₂' segs₂ : List (List Rm₂)) (AP' CH' : List Rm₂)
      (cs₂ : List κ₂),
      (∃ hL : CH ≠ [], CH.map T.closure.toMap.vert ++
          [T.closure.toMap.vert (T.closure.toMap.flip (CH.getLast hL))] =
          (I :: zs ++ [J]).map π ∨
        CH.map T.closure.toMap.vert ++
          [T.closure.toMap.vert (T.closure.toMap.flip (CH.getLast hL))] =
          ((I :: zs ++ [J]).map π).reverse) ∧
      IsSubdividedRim S₂ pair₂ b₂ (q.append (spike a (spike r₀ c)))
        (aq' ++ CH' :: (R₁' ++ AP' :: R₂')) cs₂ segs₂ ∧
      segs₂.map (·.map j₂) = Wq.map (·.map j₁) ++ CH :: (Wa.map (·.map j₁) ++
        (CH.map T.closure.toMap.flip).reverse :: AP.map j₁ :: (Wr.map (·.map j₁) ++
          ((AP.map pair₁).reverse.map j₁) :: Wc.map (·.map j₁))) ∧
      CH'.map j₂ = CH ∧ AP'.map j₂ = AP.map j₁ ∧ aq'.map (·.map j₂) = aq.map (·.map j₁) ∧
      R₁'.map (·.map j₂) = aa.map (·.map j₁) ∧ R₂'.map (·.map j₂) = (ar ++ ac).map (·.map j₁) ∧
      cs₂.map idx₂ = cs₁.map idx₁ ∧ j₂ b₂ = j₁ b₁ ∧
      (∀ b, pair₂ b ≠ b → T.closure.toMap.flip (j₂ b) = j₂ (pair₂ b)) ∧
      (∀ b, pair₂ b = b →
        T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip (j₂ b))) ≠ none) ∧
      ∀ x ∈ LinearMap.range (T₀.closure.projector k Y ⟨r.1, r.2.1⟩),
    ∃ (σ₁ τ₁ : Rm₁ → Rm₁) (d₁ : Rm₁ → κ₁) (l₁ : List Rm₁)
      (σ₂ τ₂ : Rm₂ → Rm₂) (d₂ : Rm₂ → κ₂) (l₂ : List Rm₂),
      l₁ = ((cs₁.map fun i => (S₁.side i).reverse).map fun A => A.tail.reverse).flatten ++
        ((AQ :: (aq ++ AP :: ((aa ++ ar) ++ ac))).map fun A => A.tail.reverse).flatten ∧
      l₂ = ((cs₂.map fun i => (S₂.side i).reverse).map fun A => A.tail.reverse).flatten ++
        ((CH' :: (aq' ++ AP' :: (R₁' ++ R₂'))).map fun A => A.tail.reverse).flatten ∧
      IsTreePathShape { S₁ with sign := rimSign pair₁ (aq ++ AP :: AQ :: ((aa ++ ar) ++ ac)) }
        pair₁ l₁ b₁ (q.append (spike (spike a r₀) c)) σ₁ τ₁ d₁ ∧
      IsTreePathShape { S₂ with sign := rimSign pair₂ (aq' ++ CH' :: (R₁' ++ AP' :: R₂')) } pair₂
        l₂ b₂ (q.append (spike a (spike r₀ c))) σ₂ τ₂ d₂ ∧
      ((q.append (spike (spike a r₀) c)).leaves σ₁ b₁).map d₁ = cs₁ ∧
      ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map d₂ = cs₂ ∧
      let z₁ := fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
      let z₂ := fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
      ∃ (f₁ : 𝟙_ C ⟶ ((q.append (spike (spike a r₀) c)).block σ₁ z₁ b₁).1)
        (f₂ : 𝟙_ C ⟶ ((q.append (spike a (spike r₀ c))).block σ₂ z₂ b₂).1)
        (e : ((q.append (spike (spike a r₀) c)).leaves σ₁ b₁).map z₁ =
          ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map z₂),
        IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ S₁ pair₁ b₁
            (rimSign pair₁ (aq ++ AP :: AQ :: ((aa ++ ar) ++ ac))) l₁
            (q.append (spike (spike a r₀) c)) (fun g θ => F₁ g θ x) _ f₁ ∧
          IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ S₂ pair₂ b₂
            (rimSign pair₂ (aq' ++ CH' :: (R₁' ++ AP' :: R₂'))) l₂
            (q.append (spike a (spike r₀ c))) (fun g θ => F₂ g θ x) _ f₂ ∧
          D.1⁻¹ ^ CH'.tail.length •
              (f₂ ≫ (flatIso σ₂ z₂ (q.append (spike a (spike r₀ c))) b₂).hom.f) =
            D.1⁻¹ ^ AQ.tail.length • (f₁ ≫ ((flatIso σ₁ z₁ (q.append (spike (spike a r₀) c))
              b₁).hom ≫ eqToHom (congrArg (listObj id) e)).f) := by
  set M := T.closure.toMap
  set bk₁ : List Rm₁ → List Rm₁ := fun A => (A.map pair₁).reverse
  set segs₁ := Wq ++ AP :: ((AQ :: (Wa ++ (AQ.map pair₁).reverse :: Wr)) ++
    (AP.map pair₁).reverse :: Wc) with hsegs₁
  set arcs₁ := aq ++ AP :: AQ :: ((aa ++ ar) ++ ac) with harcs₁
  have hP : AP ≠ [] := fun e => hlong (by rw [e]; rfl)
  -- arcs are turned back by flipping
  have hback : ∀ A ∈ arcs₁, ((A.map pair₁).reverse).map j₁ = ((A.map j₁).map M.flip).reverse :=
    fun A hA => by
      rw [List.map_reverse, List.map_map, List.map_map]
      refine congrArg List.reverse (List.map_congr_left fun b hb => (hp₁ b ?_).symm)
      exact fun e => hrim.notMem_map_pair (List.mem_append_left _ hA) hb
        (e ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hA, hb⟩))
  have hmapw : ∀ {T' : TreeShape} {W' a' c' : List (List Rm₁)}, (∀ A ∈ a', A ∈ arcs₁) →
      T'.IsSegmentWord bk₁ W' a' c' → T'.IsSegmentWord (fun A => (A.map M.flip).reverse)
        (W'.map (·.map j₁)) (a'.map (·.map j₁)) (c'.map (·.map j₁)) :=
    fun ha' h => h.map (·.map j₁) fun A hA => hback A (ha' A hA)
  have hnonempty : ∀ A ∈ segs₁, A ≠ [] := hrim.ne_nil
  have hW : ∀ {T' : TreeShape} {W' a' c' : List (List Rm₁)}, T'.len 0 ≠ 0 →
      T'.IsSegmentWord bk₁ W' a' c' → W' ≠ [] := fun h0 h e => h0 (by rw [← h.length, e]; rfl)
  obtain ⟨hnd, hd₀, hrange, hchain⟩ := h₁.dart_word hrim
  have hAPa : AP ∈ arcs₁ := by simp [arcs₁]
  have hAQa : AQ ∈ arcs₁ := by simp [arcs₁]
  have hflat : (segs₁.map (·.map j₁)) = Wq.map (·.map j₁) ++ AP.map j₁ :: ((AQ.map j₁ ::
      (Wa.map (·.map j₁) ++ ((AQ.map j₁).map M.flip).reverse :: Wr.map (·.map j₁))) ++
        ((AP.map j₁).map M.flip).reverse :: Wc.map (·.map j₁)) := by
    simp only [segs₁, List.map_append, List.map_cons]
    rw [hback AP hAPa, hback AQ hAQa]
  simp only [hflat] at hnd hd₀ hrange hchain
  have hWq := hW hq hwq
  have hqd : (Wq.map (·.map j₁)).flatten.head? = some (j₁ b₁) := by
    rw [List.flatten_append, List.head?_append_of_ne_nil] at hd₀
    · exact hd₀
    · obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil Wq hWq
      exact fun e => hnonempty A (by simp [segs₁, hA]) (List.map_eq_nil_iff.1
        (List.flatten_eq_nil_iff.1 e _ (List.mem_map_of_mem hA)))
  -- the meeting point
  have hP' : AP.map j₁ ≠ [] := by simpa using hP
  have hQ' : AQ.map j₁ ≠ [] := by simpa using hQ
  have hturn : IsNextIn M (pairEdges _ (sides (U₀.map π))) ((AQ.map j₁).head hQ')
      (M.flip ((AP.map j₁).getLast hP')) := by
    rw [← hold]
    have e := (List.isChain_append.1 hchain).1
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc] at e
    have := ((List.isChain_append.1 (List.isChain_append.1 e).2.1).2.2 _
      (List.getLast?_eq_some_getLast hP') ((AQ.map j₁).head hQ')
      (by rw [List.head?_append_of_ne_nil _ hQ', List.head?_eq_some_head hQ']; rfl))
    exact this
  have hWr := hW hr₀ hwr
  obtain ⟨Ar, hAr⟩ := List.exists_mem_of_ne_nil Wr hWr
  have hrf : (Wr.map (·.map j₁)).flatten ≠ [] := fun e => hnonempty Ar (by simp [segs₁, hAr])
    (List.map_eq_nil_iff.1 (List.flatten_eq_nil_iff.1 e _ (List.mem_map_of_mem hAr)))
  have hthird : ∃ d, M.vert d = M.vert ((AQ.map j₁).head hQ') ∧
      M.edge d ∈ pairEdges _ (sides (U₀.map π)) ∧ d ≠ (AQ.map j₁).head hQ' ∧
      d ≠ M.flip ((AP.map j₁).getLast hP') := by
    refine ⟨(Wr.map (·.map j₁)).flatten.head hrf, ?_, ?_, fun e => ?_, fun e => ?_⟩
    · have e := (List.isChain_append.1 hchain).1
      simp only [List.flatten_append, List.flatten_cons, List.append_assoc] at e
      have e₂ := (List.isChain_append.1 (List.isChain_append.1 (List.isChain_append.1
        (List.isChain_append.1 e).2.1).2.1).2.1).2.1
      have hb : ((AQ.map j₁).map M.flip).reverse ≠ [] := by simpa using hQ
      have := (List.isChain_append.1 e₂).2.2 _ (List.getLast?_eq_some_getLast hb)
        ((Wr.map (·.map j₁)).flatten.head hrf)
        (by rw [List.head?_append_of_ne_nil _ hrf, List.head?_eq_some_head hrf]; rfl)
      simp only [List.getLast_reverse, List.head_map] at this
      rw [← this.vert_eq, List.head_map]
      exact congrArg M.vert (M.flip_flip _)
    · rw [← hold]
      refine ((hrange _).2 ?_).2
      simp [List.head_mem hrf]
    · simp only [List.flatten_append, List.flatten_cons, List.nodup_append] at hnd
      exact hnd.2.1.2.1.1.2.2 _ (List.head_mem hQ') _
        (by simp [List.head_mem hrf]) e.symm
    · simp only [List.flatten_append, List.flatten_cons, List.nodup_append] at hnd
      refine hnd.2.1.2.1.2.2 _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.head_mem hrf)))) _
        (List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem (List.getLast_mem hP')))) e
  have hcons : ((AP.map j₁) ++ (AQ.map j₁)).IsChain fun x y => M.vert (M.flip x) = M.vert y := by
    have e := (List.isChain_append.1 hchain).1
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc] at e
    have e₂ := (List.isChain_append.1 e).2.1
    rw [← List.append_assoc] at e₂
    exact (List.isChain_append.1 e₂).1.imp fun x y h' => h'.vert_eq
  obtain ⟨CH, hL, hΓ, hsub, hch, hCHv, hnodC, hvP, hvQ, hvL, hoff, hCH₁, hYC, hjP, hjQ, hjL⟩ :=
    hC.exists_corners T.closure (AP := AP.map j₁) (AQ := AQ.map j₁) hP' hQ' hcons
      (by simpa only [List.map_append, List.getLast_map] using hverts) hrun hturn hthird
  rw [← hold] at hΓ hsub hoff hCH₁
  have hY : ∀ x ∈ CH, T.closure.colours Y (M.face x) = none ∧
      T.closure.colours Y (M.face (M.flip x)) = none := fun x hx => by
    have key : ∀ f, f ∈ range Sum.inl → T.closure.colours Y f = none := fun f hf => by
      have : f ∈ {f | T.closure.colours Y f = none} := by rwa [setOf_colours_eq_none]
      exact this
    exact ⟨key _ (hYC x hx).1, key _ (hYC x hx).2⟩
  have hsub₂ : labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV₂ ⊆
      chordEdges _ π U₀ I J zs := fun e he => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    exact ((hΓ₂ d).1 he).1
  -- the star rim
  have hne' : ∀ A ∈ Wq.map (·.map j₁) ++ Wa.map (·.map j₁) ++ Wr.map (·.map j₁) ++
      Wc.map (·.map j₁), A ≠ [] := fun A hA => by
    simp only [List.mem_append, List.mem_map] at hA
    rcases hA with ((⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩) | ⟨B, hB, rfl⟩) | ⟨B, hB, rfl⟩ <;>
      simpa using hnonempty B (by simp [segs₁, hB])
  obtain ⟨pair₂, b₂, arcs₂, segs₂, cs₂, hrim₂, hsegs₂, harcs₂, hdisc₂, hb₂, hp₂, hp₂'⟩ :=
    h₁.exists_slid_rim h₂ hrim.covered (cs := cs₁)
      (by rw [← List.map_append, ← List.map_append, ← List.map_append, hcirc, List.map_map]
          exact List.map_congr_left fun i _ => List.map_reverse)
      (hmapw (fun A hA => by simp [arcs₁, hA]) hwq) (hmapw (fun A hA => by simp [arcs₁, hA]) hwa)
      (hmapw (fun A hA => by simp [arcs₁, hA]) hwr) (hmapw (fun A hA => by simp [arcs₁, hA]) hwc)
      hne' (by simpa using hWq) (by simpa using hW ha hwa) (by simpa using hWr) hP' hQ' hL hqd
      hnd hrange hchain hsub hsub₂ hΓ hΓ₂ hch hnodC hoff hCH₁ hY hjP hjL
  -- its blocks
  obtain ⟨Vq, Vrest, hseg_eq, hVq, hVrest⟩ := List.map_eq_append_iff.1 hsegs₂
  obtain ⟨CH', V', hVcons, hCH', hV'⟩ := List.map_eq_cons_iff.1 hVrest
  obtain ⟨aq', arest, harcs_eq, haq', harest⟩ := List.map_eq_append_iff.1 harcs₂
  obtain ⟨CH₂, atail, hacons, hCH₂, hatail⟩ := List.map_eq_cons_iff.1 harest
  obtain ⟨R₁', arest', harest_eq, hR₁', harest'⟩ := List.map_eq_append_iff.1 hatail
  obtain ⟨AP', R₂', hAP'eq, hAP', hR₂'⟩ := List.map_eq_cons_iff.1 harest'
  obtain rfl : CH₂ = CH' := List.map_injective_iff.2 h₂.cutRim.injective (hCH₂.trans hCH'.symm)
  subst hseg_eq hVcons harcs_eq hacons harest_eq hAP'eq
  have hidx : cs₂.map idx₂ = cs₁.map idx₁ := by
    have := congrArg (List.filterMap
      (fun f : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ ι =>
        f.getRight?))
      hdisc₂
    simpa [List.filterMap_map, Function.comp_def] using this
  refine ⟨CH, pair₂, b₂, aq', R₁', R₂', _, AP', CH₂, cs₂, ⟨hL, hCHv⟩, hrim₂, ?_, hCH₂, hAP',
    haq', hR₁', by rw [hR₂', List.map_append], hidx, hb₂, hp₂, hp₂', fun x hx => ?_⟩
  · rw [hsegs₂, hback AP hAPa]
  · have hQv : M.vert (j₁ (AQ.head hQ)) ≠ M.vert (M.flip (j₁ (AQ.getLast hQ))) := by
      have hZ : (((AP ++ AQ).map j₁).map M.vert ++
          [M.vert (M.flip (j₁ (AQ.getLast hQ)))]).Nodup := by
        rcases hverts with e | e <;> rw [e]
        exacts [hrun, List.nodup_reverse.2 hrun]
      exact (List.nodup_append.1 hZ).2.2 _ (List.mem_map_of_mem (List.mem_map_of_mem
        (List.mem_append_right _ (List.head_mem hQ)))) _ List.mem_cons_self
    refine exists_slide_values Y r D hD ?_ hs₂.component_eq hs₂.eulerChar
      (fun v w hv hw => hC.joined T.closure _ (fun _ e => e) hv hw) h₁ hj₁ h₂ hj₂ hρ hv₁ hv₂ hp₁
      hp₁' hp₂ hp₂' hrim rfl hwq.length hq hrim₂ rfl ?_ ?_ hidx hP hQ ?_ hlong hsub hsub₂ ?_
      hΓ₂ ?_ ?_ ?_ hQv ?_ ?_ ?_ hx
    · rw [setOf_colours_eq_none]
      exact hC.isFullSpine T.closure
    · rw [← List.length_map (·.map j₂), hVq, List.length_map, hwq.length]
    · simp only [List.map_append, List.map_cons, haq', hAP', hR₁', hR₂', List.append_assoc]
    · exact fun e => hL (by rw [← hCH₂, e]; rfl)
    · rw [hCH₂]
      exact hΓ
    · intro b hb
      exact hCH₁ _ (hCH₂ ▸ List.mem_map_of_mem hb)
    · intro b hb
      refine hoff _ ?_
      rw [← hCH₂, ← List.map_tail]
      exact List.mem_map_of_mem hb
    · simp only [← hCH₂, List.head_map, List.getLast_map] at hvL
      exact hvL
    · simp only [← hCH₂, List.head_map] at hjP
      exact hjP
    · simp only [List.head_map, List.getLast_map] at hjQ
      exact hjQ
    · simp only [← hCH₂, List.getLast_map] at hjL
      exact hjL

end ShortProofs.TuraevViroExtended

end
