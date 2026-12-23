/-
The band of a spine after a slide of one of its branches.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BranchEnds
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SlidSpine
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SlidValues

/-!
# The band after a slide

The rim of a band runs along the stem and the branch of a path of its spine, round the disc at
its end and back.  After a slide of the path to a chord, the band is on the new triangulation with
the same pairs, the triangles are a chorded disc, and the spine with the chord in the place of the
branch is a full spine of the sphere.

## Main results

* `exists_mem_pairs_ofFn`: the steps of a list of values.
* `pairing_of_labels`: pairs of sides read by the labels.
* `exists_slid_band`: **the band and the star after a slide.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open ShortProofs.TuraevViro TuraevViro.Surfaces
open scoped Manifold unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

/-- The steps of a list of values. -/
theorem exists_mem_pairs_ofFn {U : Type*} : ∀ {m : ℕ} {v : Fin (m + 1) → U} {p : U × U},
    p ∈ pairs (List.ofFn v) → ∃ a : Fin m, p = (v a.castSucc, v a.succ)
  | 0, v, p, h => by simp [List.ofFn_succ, pairs_singleton] at h
  | m + 1, v, p, h => by
    rw [List.ofFn_succ, List.ofFn_succ, pairs_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨a, ha⟩ := exists_mem_pairs_ofFn (v := fun i => v i.succ) (by rwa [List.ofFn_succ])
      exact ⟨a.succ, ha⟩

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  {Y : ι → Center C}
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {Rm κ : Type} [Finite Rm] [Fintype κ] {Sh : BandShape C Rm κ} {idx : κ → ι}
  {V : Type*} [LinearOrder V] {ΓV : Set (V × V)} {jV : Rm → V × V}
  {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation reversed S₀ p}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}
  {T T' : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
  {ρ' : Fin T'.triangulation.numVertices → V} {pair : Rm → Rm}

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [Fintype ι] [Finite Rm] [Fintype κ] [LinearOrder V] in
/-- **Pairs of sides read by labels.**  Two bands of one shape with the same labels of the darts
pair the same sides. -/
theorem pairing_of_labels (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ')
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) j
      fun i => Sum.inr (idx i))
    (hj : ∀ b, (ρ (j b).1.1, ρ (j b).1.2) = jV b)
    {j' : Rm → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h' : IsBandIn Sh T'.closure.toMap T'.closure.orientation T'.closure.base
      (T'.closure.colours Y)
      (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV) j'
      fun i => Sum.inr (idx i))
    (hj' : ∀ b, (ρ' (j' b).1.1, ρ' (j' b).1.2) = jV b)
    (hp : ∀ b, pair b ≠ b → T.closure.toMap.flip (j b) = j (pair b))
    (hp' : ∀ b, pair b = b →
      T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip (j b))) ≠ none) :
    (∀ b, pair b ≠ b → T'.closure.toMap.flip (j' b) = j' (pair b)) ∧
      ∀ b, pair b = b →
        T'.closure.colours Y (T'.closure.toMap.face (T'.closure.toMap.flip (j' b))) ≠ none := by
  have key : ∀ b c, T.closure.toMap.flip (j b) = j c ↔ T'.closure.toMap.flip (j' b) = j' c :=
    fun b c => by
    have hb := (hj b).trans (hj' b).symm
    have hc := (hj c).trans (hj' c).symm
    simp only [Prod.mk.injEq] at hb hc
    constructor <;> intro e
    · have e₁ : (j b).1.2 = (j c).1.1 := congrArg (fun d => d.1.1) e
      have e₂ : (j b).1.1 = (j c).1.2 := congrArg (fun d => d.1.2) e
      refine Subtype.ext (Prod.ext (hρ' ?_) (hρ' ?_))
      · exact hb.2.symm.trans ((congrArg ρ e₁).trans hc.1)
      · exact hb.1.symm.trans ((congrArg ρ e₂).trans hc.2)
    · have e₁ : (j' b).1.2 = (j' c).1.1 := congrArg (fun d => d.1.1) e
      have e₂ : (j' b).1.1 = (j' c).1.2 := congrArg (fun d => d.1.2) e
      refine Subtype.ext (Prod.ext (hρ ?_) (hρ ?_))
      · exact hb.2.trans ((congrArg ρ' e₁).trans hc.1.symm)
      · exact hb.1.trans ((congrArg ρ' e₂).trans hc.2.symm)
  refine ⟨fun b hb => (key b _).1 (hp b hb), fun b hb hn => ?_⟩
  obtain ⟨c, hc⟩ := h'.cutRim.mem_range.2
    ⟨hn, by rw [CombinatorialMapB.edge_flip_eq]; exact h'.cutRim.edge_rim b⟩
  exact hp' b hb (((key b c).2 hc.symm).symm ▸ h.face_side c)

variable {q r₀ : TreeShape} {U : Type} [DecidableEq U]
  {π : U → Fin T.triangulation.numVertices} {w : List U} {k' : ℕ} {κc : S.carrier → ℂ}
  {cen rad : Fin k' → ℝ} {o : S.carrier} {N' : ℕ} {e' : Fin N' → S.carrier} {m : Fin N' → ℕ}
  {v : ∀ l, Fin (m l + 1) → Fin T.triangulation.numVertices}
  {α : Fin N' → ℝ → S.carrier} {l₀ : Fin N'} {n : ℕ} {z : Fin n → V}
  {b₀ : Rm} {Tr : TreeShape} {arcs segs Wq Wa Wr Wc : List (List Rm)} {cs : List κ}
  {AP AQ : List Rm}

open Classical in
/-- **The band and the star after a slide.**  The rim of the band runs along `AP` and `AQ`, which
are the path `v l₀`, round one disc and back along `AQ`; further sides are between this and the
way back along `AP`. -/
theorem exists_slid_band [Nonempty ι] [T2Space S.carrier] [PreconnectedSpace S.carrier]
    (hρ : StrictMono ρ) (hv : ∀ l, Function.Injective (v l)) (hn : 0 < n)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c)
    (hpairs : pairEdges _ (sides (w.map π)) =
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
    (hrim : IsSubdividedRim Sh pair b₀ Tr arcs cs segs)
    (hsegs : segs = Wq ++ AP :: ((AQ :: (Wa ++ (AQ.map pair).reverse :: Wr)) ++
      (AP.map pair).reverse :: Wc))
    (hAP : AP ∈ arcs) (hAQ : AQ ∈ arcs) (hWa : Wa ≠ []) (hWr : Wr ≠ [])
    (hdisc : ∀ b ∈ Wa.flatten, pair b = b) (hQ : AQ.tail ≠ []) (hQ' : AQ ≠ [])
    (hverts : ((AP ++ AQ).map j).map T.closure.toMap.vert ++
      [T.closure.toMap.vert (T.closure.toMap.flip (j (AQ.getLast hQ')))] = List.ofFn (v l₀))
    (hchord : HasSlidChord (HasBandValue W T₀ Y r D Sh idx ΓV jV F₀) T ρ π w κc cen rad o e' v α
      l₀ z) :
    ∃ (T' : SurfaceTriangulation reversed S p) (ρ' : Fin T'.triangulation.numVertices → V)
      (j' : Rm → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
      (U₂ : Type) (_ : DecidableEq U₂) (π' : U₂ → Fin T'.triangulation.numVertices)
      (U₀ : List U₂) (i₂ k₂ : U₂) (u u' zs : List U₂) (D₁ D₂ : Finset (Finset U₂))
      (Γ₂ : Set T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge)
      (v' : ∀ l, Fin (m l + 1) → Fin T'.triangulation.numVertices)
      (vc : Fin (n + 2) → Fin T'.triangulation.numVertices) (β : ℝ → S.carrier)
      (R : I → S.carrier → S.carrier),
      StrictMono ρ' ∧
      (IsBandIn Sh T'.closure.toMap T'.closure.orientation T'.closure.base (T'.closure.colours Y)
          (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV) j'
          (fun i => Sum.inr (idx i)) ∧
        (∀ b, (ρ' (j' b).1.1, ρ' (j' b).1.2) = jV b) ∧
        HasBandValue W T₀ Y r D Sh idx ΓV jV F₀ T' ρ' ∧
        (∀ b, pair b ≠ b → T'.closure.toMap.flip (j' b) = j' (pair b)) ∧
        ∀ b, pair b = b →
          T'.closure.colours Y (T'.closure.toMap.face (T'.closure.toMap.flip (j' b))) ≠ none) ∧
      IsChordedDisc T'.triangulation.complex.toPreAbstractSimplicialComplex π' U₀ i₂ k₂ u u' zs
        D₁ D₂ ∧
      ((i₂ :: u ++ [k₂]).map π').Nodup ∧
      labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV =
        pairEdges _ (sides (U₀.map π')) ∧
      (((AP ++ AQ).map j').map T'.closure.toMap.vert ++
            [T'.closure.toMap.vert (T'.closure.toMap.flip (j' (AQ.getLast hQ')))] =
          (i₂ :: u ++ [k₂]).map π' ∨
        ((AP ++ AQ).map j').map T'.closure.toMap.vert ++
            [T'.closure.toMap.vert (T'.closure.toMap.flip (j' (AQ.getLast hQ')))] =
          ((i₂ :: u ++ [k₂]).map π').reverse) ∧
      (List.ofFn vc = (i₂ :: zs ++ [k₂]).map π' ∨
        List.ofFn vc = ((i₂ :: zs ++ [k₂]).map π').reverse) ∧
      (IsFullSpine T'.closure.toMap (range Sum.inl) Γ₂ ∧
        IsSphereSpine T'.closure.toMap (range Sum.inl) Γ₂ ∧
        (∀ x, T'.closure.toMap.edge x ∈ Γ₂ ↔
          T'.closure.toMap.edge x ∈ chordEdges _ π' U₀ i₂ k₂ zs ∧ x ∉ AQ.map j' ∧
            T'.closure.toMap.flip x ∉ AQ.map j') ∧
        ∀ x, T'.closure.toMap.edge x ∈ Γ₂ →
          (T'.closure.toMap.edge x ∈
              labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV ∧
            x ∉ AQ.map j' ∧ T'.closure.toMap.flip x ∉ AQ.map j') ∨
          ∃ a : Fin (n + 1), x.1 = (vc a.castSucc, vc a.succ) ∨
            x.1 = (vc a.succ, vc a.castSucc)) ∧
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
      ∀ s ∈ Ioo (0 : ℝ) 1, β s ∉ rimPoints κc cen rad ∧
        ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, β s ≠ α l t := by
  obtain ⟨i, jj, u, u', hrot, hrun, T', ρ', π', D₁, D₂, v', vc, β, R, hρ', hQv,
    ⟨hd₁, hd₂, hmeet, hdu, himm, hfaces, hlab, ⟨hi₁, hi₂⟩, hvc⟩, hsame, hv', hαv', hvc', hβ, hR,
    hβl, hαl, hoff⟩ := hchord
  obtain ⟨j', h', -, hj', -, -⟩ := id hQv
  obtain ⟨hq, hq'⟩ := pairing_of_labels hρ.injective hρ'.injective h hj h' hj' hp hp'
  have hC := isChordedDisc_slid hρ hn (hv l₀) hrot hrun hlab hturn hd₁ hd₂ hmeet hdu himm hfaces
    hi₁ hi₂
  have hstep : ∀ p ∈ sides ((w.map (Sum.inl (β := ChordNames n (i :: u ++ jj :: u').length))).map
      π'), p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset _) ∈
        T'.triangulation.complex.toPreAbstractSimplicialComplex.faces :=
    fun p hp => hC.step_map (List.mem_append_left _ hp)
  have hold : labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV =
      pairEdges _ (sides ((w.map Sum.inl).map π')) := by
    have e : ((sides ((w.map Sum.inl).map π')).map fun p => (ρ' p.1, ρ' p.2)) =
        (sides (w.map π)).map fun p => (ρ p.1, ρ p.2) := by
      rw [← sides_map, ← sides_map]
      simp only [List.map_map]
      exact congrArg DiscMoves.sides (List.map_congr_left fun a ha => hlab a ha)
    rw [← labelledEdges_image_pairEdges
      (K := T.triangulation.complex.toPreAbstractSimplicialComplex)
      hρ hρ' e (fun p => step_of_sides hd hπ hE) hstep, hpairs]
    refine congrArg (labelledEdges _ ρ') (Set.ext fun x => ⟨hΓV x, ?_⟩)
    rintro ⟨y, hy, rfl⟩
    exact hy
  -- the branch on the first triangulation
  set M := T.closure.toMap
  obtain ⟨hnd, -, hrange, hchain⟩ := h.dart_word hrim
  have hback : ∀ A ∈ arcs, ((A.map pair).reverse).map j = ((A.map j).map M.flip).reverse :=
    fun A hA => by
      rw [List.map_reverse, List.map_map, List.map_map]
      refine congrArg List.reverse (List.map_congr_left fun b hb => (hp b ?_).symm)
      exact fun e => hrim.notMem_map_pair (List.mem_append_left _ hA) hb
        (e ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hA, hb⟩))
  have hne : ∀ A ∈ segs, A ≠ [] := hrim.ne_nil
  have hP : AP ≠ [] := hne AP (by simp [hsegs])
  have hflat : ∀ {L : List (List Rm)}, L ≠ [] → (∀ A ∈ L, A ∈ segs) →
      (L.map (·.map j)).flatten ≠ [] := fun {L} hL hLs e => by
    obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil L hL
    exact hne A (hLs A hA) (List.map_eq_nil_iff.1
      (List.flatten_eq_nil_iff.1 e _ (List.mem_map_of_mem hA)))
  have h₁ : (Wa.map (·.map j)).flatten ≠ [] := hflat hWa fun A hA => by simp [hsegs, hA]
  have h₂ : (Wr.map (·.map j)).flatten ++ (((AP.map j).map M.flip).reverse ++
      (Wc.map (·.map j)).flatten) ≠ [] := by simp [hP]
  have hL : (segs.map (·.map j)).flatten = (Wq.map (·.map j)).flatten ++ (AP.map j ++ (AQ.map j ++
      ((Wa.map (·.map j)).flatten ++ (((AQ.map j).map M.flip).reverse ++
        ((Wr.map (·.map j)).flatten ++ (((AP.map j).map M.flip).reverse ++
          (Wc.map (·.map j)).flatten)))))) := by
    rw [hsegs]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc, hback AP hAP, hback AQ hAQ]
  have hQj : AQ.map j ≠ [] := by simpa using hQ'
  have hPj : AP.map j ≠ [] := by simpa using hP
  have hfix : ∀ x ∈ (Wa.map (·.map j)).flatten, T.closure.colours Y (M.face (M.flip x)) ≠ none :=
    fun x hx => by
      rw [← List.map_flatten] at hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact hp' b (hdisc b hb)
  have hone₂ : M.flip ((AP.map j).getLast hPj) ≠ ((Wr.map (·.map j)).flatten ++
      (((AP.map j).map M.flip).reverse ++ (Wc.map (·.map j)).flatten)).head h₂ := fun e => by
    have hrf := hflat hWr fun A hA => by simp [hsegs, hA]
    rw [List.head_append_of_ne_nil hrf] at e
    simp only [hL, List.nodup_append] at hnd
    exact hnd.2.1.2.1.2.1.2.1.2.1.2.2 _ (List.head_mem hrf) _ (List.mem_append_left _
      (List.mem_reverse.2 (List.mem_map_of_mem (List.getLast_mem hPj)))) e.symm
  obtain ⟨hinner, hkeep⟩ := branch_of_round hL hnd (List.isChain_append.1 hchain).1
    (fun x hx => ((hrange x).2 hx).2) hPj hQj h₁ h₂
    (fun e => hfix _ (List.getLast_mem h₁) (e ▸ ((hrange _).2 (by
      rw [hL]; simp [List.head_mem h₁])).1)) hone₂
  have hcQ : (AQ.map j).IsChain fun x y => x.1.2 = y.1.1 := by
    have e := (List.isChain_append.1 hchain).1
    rw [hL] at e
    exact (List.isChain_append.1 (List.isChain_append.1 (List.isChain_append.1 e).2.1).2.1).1.imp
      fun x y hxy => hxy.vert_eq
  -- its list of points
  set x := M.vert (j (AQ.head hQ'))
  set y := M.vert (M.flip (j (AQ.getLast hQ')))
  set rs := (AQ.tail.map j).map M.vert
  have hbr : x :: rs ++ [y] = (AQ.map j).map M.vert ++ [y] := by
    conv_rhs => rw [← List.cons_head_tail hQ']
    rfl
  have hval₀ : (AQ.map j).map Subtype.val = pairs (x :: rs ++ [y]) := by
    rw [hbr, map_val_of_isChain hQj hcQ]
    simp only [y, List.getLast_map]
    rfl
  have hmem : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ pairEdges _ (pairs (x :: rs ++ [y])) ↔ d ∈ AQ.map j ∨ M.flip d ∈ AQ.map j :=
    fun d => by
    rw [edge_mem_pairEdges, ← hval₀]
    simp only [List.mem_map]
    exact or_congr ⟨fun ⟨c, hc, e⟩ => Subtype.ext e ▸ hc, fun hc => ⟨d, hc, rfl⟩⟩
      ⟨fun ⟨c, hc, e⟩ => (show M.flip d = c from Subtype.ext e.symm) ▸ hc,
        fun hc => ⟨M.flip d, hc, rfl⟩⟩
  have hends : ∀ z, z = x ∨ z = y →
      ∃ d₁ d₂ : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d₁ ≠ d₂ ∧ d₁.1.1 = z ∧ d₂.1.1 = z ∧
      (d₁.edge ∈ pairEdges _ (sides (w.map π)) ∧
        d₁.edge ∉ pairEdges _ (pairs (x :: rs ++ [y]))) ∧
      (d₂.edge ∈ pairEdges _ (sides (w.map π)) ∧
        d₂.edge ∉ pairEdges _ (pairs (x :: rs ++ [y]))) := fun z hz => by
    obtain ⟨d₁, d₂, hne', e₁, e₂, ⟨m₁, n₁, n₁'⟩, m₂, n₂, n₂'⟩ := hkeep z
      (hz.imp (fun e => e.trans (by rw [List.head_map])) fun e => e.trans
        (by rw [List.getLast_map]))
    refine ⟨d₁, d₂, hne', e₁, e₂, ⟨?_, fun e => ((hmem _).1 e).elim n₁ n₁'⟩, ?_,
      fun e => ((hmem _).1 e).elim n₂ n₂'⟩ <;> rw [hpairs]
    exacts [m₁, m₂]
  obtain ⟨x', r', y', hx', hr', hy', -, hfull₂, hs₂⟩ :=
    exists_slid_star hρ hρ' (hv l₀) hrot hrun hlab (hv' l₀) hC hd hπ hE (hpairs.symm ▸ hs)
      (x := x) (y := y) (r := rs) (fun e => hQ (List.map_eq_nil_iff.1 (List.map_eq_nil_iff.1 e)))
      ⟨((AP.map j).map M.vert), by rw [← hverts, hbr]; simp [y]⟩
      (fun d hdr hd' => by
        obtain ⟨b, hb, e⟩ := List.mem_map.1 hdr
        rw [List.map_tail] at hb
        exact (hmem d).2 (hinner b hb d e.symm (hpairs ▸ hd')))
      hends
      (fun d hd' => by
        have hmn : ∀ f, T.closure.colours Y f = none → f ∈ range Sum.inl := fun f hf => by
          have : f ∈ {f | T.closure.colours Y f = none} := hf
          rwa [setOf_colours_eq_none] at this
        refine hmn _ ((hrange d).2 ?_).1
        rw [hL]
        rcases (hmem d).1 hd' with hd' | hd'
        · simp [hd']
        · have : d ∈ ((AQ.map j).map M.flip).reverse :=
            List.mem_reverse.2 (List.mem_map.2 ⟨_, hd', M.flip_flip d⟩)
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ this)))))
  -- the branch on the new one
  have hjv : ∀ b, ρ' (T'.closure.toMap.vert (j' b)) = ρ (M.vert (j b)) ∧
      ρ' (T'.closure.toMap.vert (T'.closure.toMap.flip (j' b))) = ρ (M.vert (M.flip (j b))) :=
    fun b => ⟨congrArg Prod.fst ((hj' b).trans (hj b).symm),
      congrArg Prod.snd ((hj' b).trans (hj b).symm)⟩
  have hverts' : ∀ (L : List Rm) (hL : L ≠ []),
      ((L.map j').map T'.closure.toMap.vert ++
        [T'.closure.toMap.vert (T'.closure.toMap.flip (j' (L.getLast hL)))]).map ρ' =
      ((L.map j).map M.vert ++ [M.vert (M.flip (j (L.getLast hL)))]).map ρ := fun L hL => by
    simp [List.map_map, Function.comp_def, hjv]
  have hbr' : x' :: r' ++ [y'] = (AQ.map j').map T'.closure.toMap.vert ++
      [T'.closure.toMap.vert (T'.closure.toMap.flip (j' (AQ.getLast hQ')))] := by
    refine List.map_injective_iff.2 hρ'.injective ?_
    rw [hverts' AQ hQ', ← hbr]
    simp [hx', hy', hr']
  have hcQ' : (AQ.map j').IsChain fun a b => a.1.2 = b.1.1 := by
    rw [List.isChain_map] at hcQ ⊢
    exact hcQ.imp fun a b e => hρ'.injective
      ((hjv a).2.trans ((congrArg ρ e).trans (hjv b).1.symm))
  have hmem' : ∀ d : T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ pairEdges _ (pairs (x' :: r' ++ [y'])) ↔
        d ∈ AQ.map j' ∨ T'.closure.toMap.flip d ∈ AQ.map j' := fun d => by
    have e : (AQ.map j').map Subtype.val = pairs (x' :: r' ++ [y']) := by
      rw [hbr', map_val_of_isChain (by simpa using hQ') hcQ', List.getLast_map]
      rfl
    rw [edge_mem_pairEdges, ← e]
    simp only [List.mem_map]
    exact or_congr ⟨fun ⟨c, ⟨b, hb, hc⟩, e⟩ => ⟨b, hb, hc.trans (Subtype.ext e)⟩,
        fun ⟨b, hb, e⟩ => ⟨_, ⟨b, hb, rfl⟩, congrArg Subtype.val e⟩⟩
      ⟨fun ⟨c, ⟨b, hb, hc⟩, e⟩ => ⟨b, hb, hc.trans (Subtype.ext e)⟩,
        fun ⟨b, hb, e⟩ => ⟨_, ⟨b, hb, rfl⟩, congrArg Subtype.val e⟩⟩
  refine ⟨T', ρ', j', _, inferInstance, π', w.map .inl, .inl i, .inl jj, u.map .inl, u'.map .inl,
    _, D₁, D₂, _, v', vc, β, R, hρ', ⟨h', hj', hQv, hq, hq'⟩, hC, ?_, hold, ?_, hvc,
    ⟨hfull₂, hs₂, fun d => ?_, fun d hd' => ?_⟩, hsame, hv', hαv', hvc', hβ, hR, hβl, hαl, hoff⟩
  · rcases slid_path hρ' hrot hrun hlab (hv' l₀) with e | e <;> rw [e]
    all_goals first
      | exact List.nodup_ofFn_ofInjective fun a b e =>
          hv l₀ (hρ.injective (by rw [← hv' l₀ a, ← hv' l₀ b, e]))
      | exact List.nodup_reverse.2 (List.nodup_ofFn_ofInjective fun a b e =>
          hv l₀ (hρ.injective (by rw [← hv' l₀ a, ← hv' l₀ b, e])))
  · have key : (((AP ++ AQ).map j').map T'.closure.toMap.vert ++
        [T'.closure.toMap.vert (T'.closure.toMap.flip (j' (AQ.getLast hQ')))]).map ρ' =
        (List.ofFn (v' l₀)).map ρ' := by
      have e := hverts' (AP ++ AQ) (by simp [hQ'])
      simp only [List.getLast_append_of_ne_nil _ hQ'] at e
      rw [e, hverts, List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext fun a => (hv' l₀ a).symm)
    rw [List.map_injective_iff.2 hρ'.injective key]
    rcases slid_path hρ' hrot hrun hlab (hv' l₀) with e | e <;> rw [e]
    exacts [Or.inl rfl, Or.inr (List.reverse_reverse _).symm]
  · rw [Set.mem_sdiff]
    exact and_congr_right fun _ => (not_congr (hmem' d)).trans not_or
  · obtain ⟨hd₃, hd₄⟩ := hd'
    have hnot := not_or.1 (fun e => hd₄ ((hmem' d).2 e))
    rw [chordEdges, pairEdges_append] at hd₃
    rcases hd₃ with hd₃ | hd₃
    · exact Or.inl ⟨by rw [hold]; exact hd₃, hnot⟩
    · refine Or.inr ?_
      rcases edge_mem_pairEdges.1 hd₃ with e | e <;> rcases hvc with e₁ | e₁
      · obtain ⟨a, ha⟩ := exists_mem_pairs_ofFn (v := vc) (e₁ ▸ e)
        exact ⟨a, Or.inl ha⟩
      · obtain ⟨a, ha⟩ := exists_mem_pairs_ofFn (v := vc) (p := d.1.swap)
          (by rw [e₁, mem_pairs_reverse, Prod.swap_swap]; exact e)
        exact ⟨a, Or.inr (Prod.swap_injective ha)⟩
      · obtain ⟨a, ha⟩ := exists_mem_pairs_ofFn (v := vc) (e₁ ▸ e)
        exact ⟨a, Or.inr (Prod.swap_injective ha)⟩
      · obtain ⟨a, ha⟩ := exists_mem_pairs_ofFn (v := vc) (p := d.1)
          (by rw [e₁, mem_pairs_reverse]; exact e)
        exact ⟨a, Or.inl ha⟩

end ShortProofs.TuraevViroExtended

end
