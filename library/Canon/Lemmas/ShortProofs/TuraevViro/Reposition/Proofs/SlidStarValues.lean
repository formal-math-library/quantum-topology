/-
The rim and the values of the star after a slide, for every band along it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SlidBand

/-!
# The star after a slide and its values

After a slide of a branch, every band along the star has a rim whose word is known by the labels,
and its values agree in the row of the discs with those of the band of the first spine up to
weights.

## Main results

* `map_val_chord`: the chord by labels.
* `HasStarRows`: the rims and rows of the bands along a star.
* `exists_slid_star_values`: **the star with its rims and values.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open ShortProofs.TuraevViro TuraevViro.Surfaces
open TuraevViro.Excision (leftDualColours)
open scoped Manifold unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TreeShape DiscMoves

/-- **The chord by labels.**  Darts head to tail from the first label of a chord to its last read
the chord forwards. -/
theorem map_val_chord {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {V : Type*}
    {ρ : Fin n → V} (hρ : Function.Injective ρ) {CH : List K.Dart} (hL : CH ≠ [])
    (hch : CH.IsChain fun x y => x.1.2 = y.1.1) {L : List (Fin n)} (hnd : L.Nodup)
    (hverts : CH.map (fun x => x.1.1) ++ [(CH.getLast hL).1.2] = L ∨
      CH.map (fun x => x.1.1) ++ [(CH.getLast hL).1.2] = L.reverse) {o : V} {m : ℕ}
    {vc : Fin (m + 2) → Fin n} (hvc : List.ofFn vc = L ∨ List.ofFn vc = L.reverse)
    (hhead : ρ (CH.head hL).1.1 = o) (ho : ρ (vc 0) = o) :
    CH.map (fun x => (ρ x.1.1, ρ x.1.2)) = pairs ((List.ofFn vc).map ρ) := by
  have hZ : CH.map (fun x => x.1.1) ++ [(CH.getLast hL).1.2] = List.ofFn vc := by
    set Z := CH.map (fun x => x.1.1) ++ [(CH.getLast hL).1.2] with hZ
    have hh : Z.head? = (List.ofFn vc).head? := by
      rw [hZ, List.head?_append_of_ne_nil _ (by simpa using hL), List.head?_map,
        List.head?_eq_some_head hL, head?_ofFn_succ]
      exact congrArg some (hρ (hhead.trans ho.symm))
    have hor : Z = List.ofFn vc ∨ Z = (List.ofFn vc).reverse := by
      rcases hverts with e | e <;> rcases hvc with e' | e' <;> rw [e, e'] <;>
        simp [List.reverse_reverse]
    rcases hor with e | e
    · exact e
    · exfalso
      have hnd' : (List.ofFn vc).Nodup := by
        rcases hvc with e' | e' <;> rw [e']
        exacts [hnd, List.nodup_reverse.2 hnd]
      rw [e, List.head?_reverse, getLast?_ofFn_succ, head?_ofFn_succ,
        Option.some.injEq] at hh
      have := congrArg Fin.val (List.nodup_ofFn.1 hnd' hh)
      simp at this
  rw [pairs_map, ← hZ, ← map_val_of_isChain hL hch, List.map_map]
  rfl

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  {Y : ι → Center C}
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {Rm κ : Type} [Finite Rm] [Fintype κ] [Nonempty κ] {Sh : BandShape C Rm κ} {idx : κ → ι}
  {V : Type*} [LinearOrder V] {ΓV : Set (V × V)} {jV : Rm → V × V}
  {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation reversed S₀ p}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
  {pair : Rm → Rm} {U : Type} [DecidableEq U] {π : U → Fin T.triangulation.numVertices}
  {w : List U} {k' : ℕ} {κc : S.carrier → ℂ} {cen rad : Fin k' → ℝ} {o : S.carrier} {N' : ℕ}
  {e' : Fin N' → S.carrier} {m : Fin N' → ℕ}
  {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices}
  {α : Fin N' → ℝ → S.carrier} {l₀ : Fin N'} {n : ℕ} {z : Fin n → V}
  {b₀ : Rm} {q a r₀ c : TreeShape} {Wq Wa Wr Wc aq aa ar ac Cq Ca Cr Cc : List (List Rm)}
  {AP AQ : List Rm} {cs : List κ}

open Classical in
variable (Y r D idx jV W T₀ pair b₀ q a r₀ c Wq Wa Wr Wc aq aa ar ac AP AQ cs) in
/-- Every band along `Γ₂` has a rim which reads by the labels the word of the first rim with the
chord `zL` for `AQ` and `AP` behind it, and has the values `F₀` of the band of the first spine in
the row of the discs, up to weights. -/
def HasStarRows (F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k))
    (zL : List V) (T' : SurfaceTriangulation reversed S p)
    (ρ' : Fin T'.triangulation.numVertices → V)
    (Γ₂ : Set T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) : Prop :=
  ∀ {Rm₂ κ₂ : Type} [Finite Rm₂] [Fintype κ₂] [Nonempty κ₂] {S₂ : BandShape C Rm₂ κ₂}
    {idx₂ : κ₂ → ι} {ΓV₂ : Set (V × V)} {jV₂ : Rm₂ → V × V}
    {F₂ : (∀ lam q, 𝟙_ C ⟶ S₂.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ S₂.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
    {j₂ : Rm₂ → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart},
    labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV₂ = Γ₂ →
    IsBandIn S₂ T'.closure.toMap T'.closure.orientation T'.closure.base (T'.closure.colours Y)
      (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV₂) j₂
      (fun i => Sum.inr (idx₂ i)) →
    (∀ b, (ρ' (j₂ b).1.1, ρ' (j₂ b).1.2) = jV₂ b) →
    HasBandValue W T₀ Y r D S₂ idx₂ ΓV₂ jV₂ F₂ T' ρ' →
    ∃ (pair₂ : Rm₂ → Rm₂) (b₂ : Rm₂) (aq' R₁' R₂' segs₂ : List (List Rm₂))
      (AP' CH' : List Rm₂) (cs₂ : List κ₂),
      IsSubdividedRim S₂ pair₂ b₂ (q.append (spike a (spike r₀ c)))
        (aq' ++ CH' :: (R₁' ++ AP' :: R₂')) cs₂ segs₂ ∧
      (∀ b, pair₂ b ≠ b → T'.closure.toMap.flip (j₂ b) = j₂ (pair₂ b)) ∧
      (∀ b, pair₂ b = b →
        T'.closure.colours Y (T'.closure.toMap.face (T'.closure.toMap.flip (j₂ b))) ≠ none) ∧
      segs₂.flatten.map jV₂ = Wq.flatten.map jV ++
        (pairs zL ++
          (Wa.flatten.map jV ++
            (((pairs zL).map
              Prod.swap).reverse ++
              (AP.map jV ++ (Wr.flatten.map jV ++
                ((AP.map pair).reverse.map jV ++ Wc.flatten.map jV)))))) ∧
      (aq' ++ CH' :: (R₁' ++ AP' :: R₂')).flatten.map jV₂ = aq.flatten.map jV ++
        (pairs zL ++
          (aa.flatten.map jV ++ (AP.map jV ++ (ar ++ ac).flatten.map jV))) ∧
      cs₂.map idx₂ = cs.map idx ∧ CH'.map jV₂ = pairs zL ∧ AP'.tail ≠ [] ∧ jV₂ b₂ = jV b₀ ∧
    ∀ x ∈ LinearMap.range (T₀.closure.projector k Y ⟨r.1, r.2.1⟩),
  ∃ (σ₁ τ₁ : Rm → Rm) (d₁ : Rm → κ) (l₁ : List Rm)
    (σ₂ τ₂ : Rm₂ → Rm₂) (d₂ : Rm₂ → κ₂) (l₂ : List Rm₂),
    l₁ = ((cs.map fun i => (Sh.side i).reverse).map fun A => A.tail.reverse).flatten ++
      ((AQ :: (aq ++ AP :: ((aa ++ ar) ++ ac))).map fun A => A.tail.reverse).flatten ∧
    l₂ = ((cs₂.map fun i => (S₂.side i).reverse).map fun A => A.tail.reverse).flatten ++
      ((CH' :: (aq' ++ AP' :: (R₁' ++ R₂'))).map fun A => A.tail.reverse).flatten ∧
    IsTreePathShape { Sh with sign := rimSign pair (aq ++ AP :: AQ :: ((aa ++ ar) ++ ac)) }
      pair l₁ b₀ (q.append (spike (spike a r₀) c)) σ₁ τ₁ d₁ ∧
    IsTreePathShape { S₂ with sign := rimSign pair₂ (aq' ++ CH' :: (R₁' ++ AP' :: R₂')) } pair₂
      l₂ b₂ (q.append (spike a (spike r₀ c))) σ₂ τ₂ d₂ ∧
    ((q.append (spike (spike a r₀) c)).leaves σ₁ b₀).map d₁ = cs ∧
    ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map d₂ = cs₂ ∧
    let z₁ := fun b => treeColour (leftDualColours (fun i => some (Sh.colour i)) (d₁ b))
    let z₂ := fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
    ∃ (f₁ : 𝟙_ C ⟶ ((q.append (spike (spike a r₀) c)).block σ₁ z₁ b₀).1)
      (f₂ : 𝟙_ C ⟶ ((q.append (spike a (spike r₀ c))).block σ₂ z₂ b₂).1)
      (e : ((q.append (spike (spike a r₀) c)).leaves σ₁ b₀).map z₁ =
        ((q.append (spike a (spike r₀ c))).leaves σ₂ b₂).map z₂),
      IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ Sh pair b₀
          (rimSign pair (aq ++ AP :: AQ :: ((aa ++ ar) ++ ac))) l₁
          (q.append (spike (spike a r₀) c)) (fun g θ => F₀ g θ x) _ f₁ ∧
        IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ S₂ pair₂ b₂
          (rimSign pair₂ (aq' ++ CH' :: (R₁' ++ AP' :: R₂'))) l₂
          (q.append (spike a (spike r₀ c))) (fun g θ => F₂ g θ x) _ f₂ ∧
        D.1⁻¹ ^ CH'.tail.length •
            (f₂ ≫ (flatIso σ₂ z₂ (q.append (spike a (spike r₀ c))) b₂).hom.f) =
          D.1⁻¹ ^ AQ.tail.length • (f₁ ≫ ((flatIso σ₁ z₁ (q.append (spike (spike a r₀) c))
            b₀).hom ≫ eqToHom (congrArg (listObj id) e)).f)

open Classical in
/-- **The star with its rims and values.**  The band of the first spine has a rim along `AP` and
`AQ`, the path that slides; after the slide every band along the star reads by the labels the word
with the chord in the place of `AQ` and `AP` moved behind it, with values in the same row. -/
theorem exists_slid_star_values [Nonempty ι] [T2Space S.carrier] [PreconnectedSpace S.carrier]
    (hD : D.1 ≠ 0) (hρ : StrictMono ρ) (hv : ∀ l, Function.Injective (v l)) (hn : 0 < n)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hpairs : pairEdges _ (DiscMoves.sides (w.map π)) =
      labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV)
    {E : Finset (Finset U)} (hd : Disc w E) (hπ : IsImmersed π w E)
    (hE : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ E, s ⊆ t.image π)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, ∃ x ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex
      ρ ΓV, (ρ x.1.1, ρ x.1.2) = e)
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) j
      fun i => Sum.inr (idx i))
    (hj : ∀ b, (ρ (j b).1.1, ρ (j b).1.2) = jV b)
    (hp : ∀ b, pair b ≠ b → T.closure.toMap.flip (j b) = j (pair b))
    (hp' : ∀ b, pair b = b →
      T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip (j b))) ≠ none)
    (hq : q.len 0 ≠ 0) (ha : a.len 0 ≠ 0) (hr₀ : r₀.len 0 ≠ 0)
    (hwq : q.IsSegmentWord (fun A => (A.map pair).reverse) Wq aq Cq)
    (hwa : a.IsSegmentWord (fun A => (A.map pair).reverse) Wa aa Ca)
    (hwr : r₀.IsSegmentWord (fun A => (A.map pair).reverse) Wr ar Cr)
    (hwc : c.IsSegmentWord (fun A => (A.map pair).reverse) Wc ac Cc)
    (hcirc : Cq ++ Ca ++ Cr ++ Cc = cs.map fun i => (Sh.side i).reverse)
    (hrim : IsSubdividedRim Sh pair b₀ (q.append (spike (spike a r₀) c))
      (aq ++ AP :: AQ :: ((aa ++ ar) ++ ac)) cs (Wq ++ AP :: ((AQ :: (Wa ++
        (AQ.map pair).reverse :: Wr)) ++ (AP.map pair).reverse :: Wc)))
    (hdisc : ∀ b ∈ Wa.flatten, pair b = b) (hlong : AP.tail ≠ []) (hQ : AQ.tail ≠ [])
    (hQ' : AQ ≠ [])
    (hverts : ((AP ++ AQ).map j).map T.closure.toMap.vert ++
      [T.closure.toMap.vert (T.closure.toMap.flip (j (AQ.getLast hQ')))] = List.ofFn (v l₀))
    (hchord : HasSlidChord (HasBandValue W T₀ Y r D Sh idx ΓV jV F₀) T ρ π w κc cen rad o e' v α
      l₀ z) :
    ∃ (T' : SurfaceTriangulation reversed S p) (ρ' : Fin T'.triangulation.numVertices → V)
      (Γ₂ : Set T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge)
      (v' : ∀ l, Fin (m l + 1) → Fin T'.triangulation.numVertices)
      (vc : Fin (n + 2) → Fin T'.triangulation.numVertices) (β : ℝ → S.carrier)
      (R : I → S.carrier → S.carrier),
      StrictMono ρ' ∧ Nonempty (CobordismTriangulation W T₀ T') ∧
      (∀ b, (jV b).1 ∈ range ρ' ∧ (jV b).2 ∈ range ρ') ∧
      IsFullSpine T'.closure.toMap (range Sum.inl) Γ₂ ∧
      IsSphereSpine T'.closure.toMap (range Sum.inl) Γ₂ ∧
      (∀ x, T'.closure.toMap.edge x ∈ Γ₂ →
        ((ρ' x.1.1, ρ' x.1.2) ∈ range jV ∨ (ρ' x.1.2, ρ' x.1.1) ∈ range jV) ∧
            (ρ' x.1.1, ρ' x.1.2) ∉ AQ.map jV ∧ (ρ' x.1.2, ρ' x.1.1) ∉ AQ.map jV ∨
          ∃ i : Fin (n + 1), x.1 = (vc i.castSucc, vc i.succ) ∨
            x.1 = (vc i.succ, vc i.castSucc)) ∧
      SamePoints T.triangulation T'.triangulation ρ ρ'
        {y | ∃ s ∈ sides (w.map (ρ ∘ π)), y = {s.1, s.2}} ∧
      (∀ l a, ρ' (v' l a) = ρ (v l a)) ∧
      (∀ l, IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph
        (v' l) (α l)) ∧
      (Function.Injective vc ∧ ρ' (vc 0) = ρ (v l₀ 0) ∧
        ρ' (vc (Fin.last (n + 1))) = ρ (v l₀ (Fin.last (m l₀))) ∧
        (∀ a : Fin n, ρ' (vc a.castSucc.succ) = z a) ∧
        ∀ a : Fin (n + 1), ({vc a.castSucc, vc a.succ} : Finset _) ∈ T'.triangulation.faces) ∧
      IsPathCurve (L := T'.triangulation.complex) T'.triangulation.toHomeomorph vc β ∧
      IsIsotopyFixing (rimPoints κc cen rad) R ∧
      IsLowerArc κc cen rad o (e' l₀) (R 1 ∘ β) ∧
      (∀ l, IsLowerArc κc cen rad o (e' l) (R 1 ∘ α l)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, β s ∉ rimPoints κc cen rad ∧
        ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, β s ≠ α l t) ∧
      HasStarRows Y r D idx jV W T₀ pair b₀ q a r₀ c Wq Wa Wr Wc aq aa ar ac AP AQ cs F₀
        (ρ (v l₀ 0) :: List.ofFn z ++ [ρ (v l₀ (Fin.last (m l₀)))]) T' ρ' Γ₂ := by
  obtain ⟨T', ρ', j', U₂, _, π', U₀, i₂, k₂, u, u', zs, D₁, D₂, Γ₂, v', vc, β, R, hρ',
    ⟨h', hj', hQv, hq₁, hq₁'⟩, hC, hrun, hold, hverts', hvc, ⟨hfull₂, hs₂, hΓ₂, hcov⟩, hsame, hv',
    hαv', hvc', hβ, hR, hβl, hαl, hoff⟩ :=
    exists_slid_band hρ hv hn hturn hpairs hd hπ hE hs hΓV h hj hp hp' hrim rfl
      (by simp) (by simp) (fun e => ha (by rw [← hwa.length, e]; rfl))
      (fun e => hr₀ (by rw [← hwr.length, e]; rfl)) hdisc hQ hQ' hverts hchord
  obtain ⟨j'', -, -, -, hK, -⟩ := id hQv
  refine ⟨T', ρ', Γ₂, v', vc, β, R, hρ', hK,
    fun b => ⟨⟨_, congrArg Prod.fst (hj' b)⟩, _, congrArg Prod.snd (hj' b)⟩, hfull₂, hs₂,
    fun x hx => ?_, hsame, hv', hαv', hvc', hβ, hR, hβl, hαl, hoff, ?_⟩
  · rcases hcov x hx with ⟨h1, h2, h3⟩ | h1
    · refine Or.inl ⟨?_, fun e => h2 ?_, fun e => h3 ?_⟩
      · rcases hC.isFullSpine T'.closure |>.face_or x ((hΓ₂ x).1 hx).1 with e | e
        · obtain ⟨b, hb⟩ := h'.cutRim.mem_range.2 ⟨by
            obtain ⟨t, ht⟩ := e; rw [← ht]; rfl, h1⟩
          exact Or.inl ⟨b, (hj' b).symm.trans (by rw [hb])⟩
        · obtain ⟨b, hb⟩ := h'.cutRim.mem_range.2 ⟨by
            obtain ⟨t, ht⟩ := e; rw [← ht]; rfl, by
              rw [CombinatorialMapB.edge_flip_eq]; exact h1⟩
          exact Or.inr ⟨b, (hj' b).symm.trans (by rw [hb]; rfl)⟩
      · obtain ⟨b, hb, e⟩ := List.mem_map.1 e
        rw [← hj' b, Prod.mk.injEq] at e
        exact List.mem_map.2 ⟨b, hb, Subtype.ext (Prod.ext (hρ'.injective e.1)
          (hρ'.injective e.2))⟩
      · obtain ⟨b, hb, e⟩ := List.mem_map.1 e
        rw [← hj' b, Prod.mk.injEq] at e
        exact List.mem_map.2 ⟨b, hb, Subtype.ext (Prod.ext (hρ'.injective e.1)
          (hρ'.injective e.2))⟩
    · exact Or.inr h1
  · intro Rm₂ κ₂ _ _ _ S₂ idx₂ ΓV₂ jV₂ F₂ j₂ hΓV₂ h₂ hj₂ hv₂
    subst hΓV₂
    obtain ⟨CH, pair₂, b₂, aq', R₁', R₂', segs₂, AP', CH', cs₂, ⟨hL, hCHv⟩, hrim₂, hsegs₂, hCH',
      hAP', haq', hR₁', hR₂', hidx, hb₂, hp₂, hp₂', hval⟩ :=
      exists_slid_values Y r D hD hC hrun hρ'.injective hold h' hj' hQv h₂ hj₂ hv₂ hs₂ hq₁ hq₁'
        hq ha hr₀ hwq hwa hwr hwc hcirc hrim hQ' hlong hverts' hΓ₂
    set lab : T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart → V × V :=
      fun x => (ρ' x.1.1, ρ' x.1.2)
    have hflip : ∀ x, lab (T'.closure.toMap.flip x) = (lab x).swap := fun x => rfl
    have hl₁ : ∀ A : List Rm, (A.map j').map lab = A.map jV := fun A => by
      rw [List.map_map]
      exact List.map_congr_left fun b _ => hj' b
    have hl₂ : ∀ A : List Rm₂, (A.map j₂).map lab = A.map jV₂ := fun A => by
      rw [List.map_map]
      exact List.map_congr_left fun b _ => hj₂ b
    have hflat₁ : ∀ L : List (List Rm), (L.map (·.map j')).flatten.map lab = L.flatten.map jV :=
      fun L => by rw [← List.map_flatten, hl₁]
    have hflat₂ : ∀ L : List (List Rm₂), (L.map (·.map j₂)).flatten.map lab =
      L.flatten.map jV₂ := fun L => by rw [← List.map_flatten, hl₂]
    -- the chord by labels
    obtain ⟨-, -, hchain₂, hchain₂'⟩ := h₂.dart_word hrim₂
    rw [hsegs₂] at hchain₂'
    have hne := hrim.ne_nil
    have hWq : Wq ≠ [] := fun e => hq (by rw [← hwq.length, e]; rfl)
    obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil Wq hWq
    have hqf : (Wq.map (·.map j')).flatten ≠ [] := fun e => hne A (List.mem_append_left _ hA)
      (List.map_eq_nil_iff.1 (List.flatten_eq_nil_iff.1 e _ (List.mem_map_of_mem hA)))
    have hP : AP ≠ [] := fun e => hlong (by rw [e]; rfl)
    obtain ⟨-, -, -, hchain₁⟩ := h'.dart_word hrim
    have hchain₁' := (List.isChain_append.1 hchain₁).1
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc] at hchain₁'
    have hchain₂'' := (List.isChain_append.1 hchain₂').1
    simp only [List.flatten_append, List.flatten_cons] at hchain₂''
    have e₁ : T'.closure.toMap.vert ((AP.map j').head (by simpa using hP)) =
        T'.closure.toMap.vert (CH.head hL) := by
      have u₁ := ((List.isChain_append.1 hchain₁').2.2 _ (List.getLast?_eq_some_getLast hqf) _
        (by rw [List.head?_append_of_ne_nil _ (by simpa using hP),
          List.head?_eq_some_head (by simpa using hP)]; rfl)).vert_eq
      have u₂ := ((List.isChain_append.1 hchain₂'').2.2 _ (List.getLast?_eq_some_getLast hqf) _
        (by rw [List.head?_append_of_ne_nil _ hL, List.head?_eq_some_head hL]; rfl)).vert_eq
      exact u₁.symm.trans u₂
    have hfirst : ρ' (CH.head hL).1.1 = ρ (v l₀ 0) := by
      have e₂ := congrArg List.head? hverts
      rw [List.map_append, List.map_append, List.append_assoc,
        List.head?_append_of_ne_nil _ (by simpa using hP), head?_ofFn_succ, List.map_map,
        List.head?_map, List.head?_eq_some_head hP] at e₂
      have e₃ := Option.some.inj e₂
      change ρ' (T'.closure.toMap.vert (CH.head hL)) = _
      rw [← e₁, List.head_map, ← e₃]
      exact (congrArg Prod.fst ((hj' (AP.head hP)).trans (hj (AP.head hP)).symm))
    have hchainC : CH.IsChain fun x y => x.1.2 = y.1.1 :=
      (List.isChain_append.1 (List.isChain_append.1 hchain₂'').2.1).1.imp
        fun x y hxy => hxy.vert_eq
    have hCHlab : CH.map lab = pairs (ρ (v l₀ 0) :: List.ofFn z ++
        [ρ (v l₀ (Fin.last (m l₀)))]) := by
      rw [map_val_chord hρ'.injective hL hchainC hC.nodup_chord hCHv hvc hfirst hvc'.2.1]
      refine congrArg pairs ?_
      rw [List.ofFn_succ, List.ofFn_succ_last]
      simp only [List.map_cons, List.map_append, List.map_nil, List.map_ofFn, List.cons_append]
      refine congrArg₂ List.cons hvc'.2.1 ?_
      refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_))
        (congrArg ([·]) ?_)
      · exact (congrArg (fun t => ρ' (vc t)) (Fin.ext rfl)).trans (hvc'.2.2.2.1 i)
      · exact (congrArg (fun t => ρ' (vc t)) (Fin.ext rfl)).trans hvc'.2.2.1
    refine ⟨pair₂, b₂, aq', R₁', R₂', segs₂, AP', CH', cs₂, hrim₂, hp₂, hp₂', ?_, ?_, hidx,
      (by rw [← hl₂, hCH', hCHlab]), ?_, ?_,
      hval⟩
    · rw [← hflat₂, hsegs₂]
      simp only [List.flatten_append, List.flatten_cons, List.map_append, hflat₁, hl₁, hCHlab]
      rw [show ((CH.map T'.closure.toMap.flip).reverse).map lab =
        ((CH.map lab).map Prod.swap).reverse from by
          rw [List.map_reverse, List.map_map, List.map_map]; rfl, hCHlab]
    · rw [← hflat₂]
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, hCH',
        hAP', haq', hR₁', hR₂', hflat₁, hl₁, hCHlab]
    · intro e
      refine hlong ?_
      have := congrArg List.tail hAP'
      rw [← List.map_tail, ← List.map_tail, e] at this
      exact List.map_eq_nil_iff.1 this.symm
    · rw [← hj₂, ← hj', hb₂]

end ShortProofs.TuraevViroExtended

end
