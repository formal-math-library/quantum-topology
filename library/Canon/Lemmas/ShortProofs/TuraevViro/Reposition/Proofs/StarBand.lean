/-
The band of one star on the triangulation of another with the same word.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.ClassStable
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SameShape

/-!
# One band on two stars

Two triangulated surfaces with one boundary have spines whose rims read the same labels, and the
discs start at the same labels.  Then the band of the first is on the second, with the same labels.

## Main results

* `exists_rim_label`: a spine edge is read on the rim.
* `exists_common_band`: **the band on the second surface.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open ShortProofs.TuraevViro
open scoped Manifold

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type} {Y : ι → Center C}
  {V : Type*} [LinearOrder V] {N : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {reversed : Bool}
  {p : ι → N.carrier}

/-- The ends of an edge in order have the labels of either of its darts in order. -/
private theorem label_edge {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {ρ : Fin n → V}
    (hρ : StrictMono ρ) (d : K.Dart) : (ρ d.edge.1.1, ρ d.edge.1.2) =
      (min (ρ d.1.1) (ρ d.1.2), max (ρ d.1.1) (ρ d.1.2)) := by
  by_cases hd : d.1.1 < d.1.2
  · rw [show d.edge.1 = d.1 from congrArg Subtype.val (dif_pos hd : d.edge = ⟨d.1, hd, d.2.2⟩),
      min_eq_left (hρ hd).le, max_eq_right (hρ hd).le]
  · have hd' : d.1.2 < d.1.1 := lt_of_le_of_ne (not_lt.1 hd) d.2.1.symm
    rw [show d.edge.1 = d.1.swap from congrArg Subtype.val (dif_neg hd :
      d.edge = ⟨d.swap.1, lt_of_le_of_ne (not_lt.1 hd) d.2.1.symm, d.swap.2.2⟩),
      min_eq_right (hρ hd').le, max_eq_left (hρ hd').le]
    rfl

omit [LinearOrder V] in
/-- **A spine edge is read on the rim**, by one of its two darts. -/
theorem exists_rim_label {Rm κ : Type} [Finite Rm] {Sh : BandShape C Rm κ} {idx : κ → ι}
    {T : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge} {jV : Rm → V × V}
    (hf : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y) Γ j
      fun i => Sum.inr (idx i))
    (hj : ∀ b, (ρ (j b).1.1, ρ (j b).1.2) = jV b)
    {d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart} (hd : d.edge ∈ Γ) :
    (ρ d.1.1, ρ d.1.2) ∈ range jV ∨ (ρ d.1.2, ρ d.1.1) ∈ range jV := by
  rcases hf.face_or d hd with e | e
  · obtain ⟨b, rfl⟩ := h.cutRim.mem_range.2 ⟨by obtain ⟨t, ht⟩ := e; rw [← ht]; rfl, hd⟩
    exact Or.inl ⟨b, (hj b).symm⟩
  · obtain ⟨b, hb⟩ := h.cutRim.mem_range.2 ⟨by obtain ⟨t, ht⟩ := e; rw [← ht]; rfl,
      by rw [CombinatorialMapB.edge_flip_eq]; exact hd⟩
    exact Or.inr ⟨b, (hj b).symm.trans (by rw [hb]; rfl)⟩

variable {Rm Rm₂ κ κ₂ : Type} [Finite Rm] [Finite Rm₂] {Sh : BandShape C Rm κ}
  {S₂ : BandShape C Rm₂ κ₂} {idx : κ → ι} {idx₂ : κ₂ → ι} {ΓV ΓV₂ : Set (V × V)}
  {jV : Rm → V × V} {jV₂ : Rm₂ → V × V} {T : SurfaceTriangulation reversed S p}
  {ρ : Fin T.triangulation.numVertices → V} {T' : SurfaceTriangulation reversed S' p}
  {ρ' : Fin T'.triangulation.numVertices → V} {pair : Rm → Rm} {pair₂ : Rm₂ → Rm₂} {b₀ : Rm}
  {b₂ : Rm₂} {Tr Tr₂ : TreeShape} {arcs segs : List (List Rm)} {arcs₂ segs₂ : List (List Rm₂)}
  {cs : List κ} {cs₂ : List κ₂}

open Classical in
/-- **The band on the second surface.** -/
theorem exists_common_band (hρ : StrictMono ρ) (hρ' : StrictMono ρ')
    (hf : IsFullSpine T.closure.toMap (range Sum.inl)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV))
    (hΓV : ∀ e ∈ ΓV, ∃ x ∈ labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex
      ρ ΓV, (ρ x.1.1, ρ x.1.2) = e)
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : IsBandIn Sh T.closure.toMap T.closure.orientation T.closure.base (T.closure.colours Y)
      (labelledEdges T.triangulation.complex.toPreAbstractSimplicialComplex ρ ΓV) j
      fun i => Sum.inr (idx i))
    (hj : ∀ b, (ρ (j b).1.1, ρ (j b).1.2) = jV b)
    (hrim : IsSubdividedRim Sh pair b₀ Tr arcs cs segs)
    (hp : ∀ b, pair b ≠ b → T.closure.toMap.flip (j b) = j (pair b))
    (hp' : ∀ b, pair b = b →
      T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip (j b))) ≠ none)
    (hf₂ : IsFullSpine T'.closure.toMap (range Sum.inl)
      (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV₂))
    {j₂ : Rm₂ → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h₂ : IsBandIn S₂ T'.closure.toMap T'.closure.orientation T'.closure.base
      (T'.closure.colours Y)
      (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV₂) j₂
      fun i => Sum.inr (idx₂ i))
    (hj₂ : ∀ b, (ρ' (j₂ b).1.1, ρ' (j₂ b).1.2) = jV₂ b)
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ Tr₂ arcs₂ cs₂ segs₂)
    (hp₂ : ∀ b, pair₂ b ≠ b → T'.closure.toMap.flip (j₂ b) = j₂ (pair₂ b))
    (hp₂' : ∀ b, pair₂ b = b →
      T'.closure.colours Y (T'.closure.toMap.face (T'.closure.toMap.flip (j₂ b))) ≠ none)
    (hword : segs₂.flatten.map jV₂ = segs.flatten.map jV) (hcs : cs₂.map idx₂ = cs.map idx)
    (hbase : ∀ i, (ρ' (T'.closure.base.1 (Sum.inr i)).1.1,
        ρ' (T'.closure.base.1 (Sum.inr i)).1.2) =
      (ρ (T.closure.base.1 (Sum.inr i)).1.1, ρ (T.closure.base.1 (Sum.inr i)).1.2)) :
    labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV =
        labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV₂ ∧
      ∃ j' : Rm → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        IsBandIn Sh T'.closure.toMap T'.closure.orientation T'.closure.base (T'.closure.colours Y)
          (labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV) j'
          (fun i => Sum.inr (idx i)) ∧
        (∀ b, (ρ' (j' b).1.1, ρ' (j' b).1.2) = jV b) ∧
        (∀ b, pair b ≠ b → T'.closure.toMap.flip (j' b) = j' (pair b)) ∧
        ∀ b, pair b = b →
          T'.closure.colours Y (T'.closure.toMap.face (T'.closure.toMap.flip (j' b))) ≠ none := by
  have hrange : range jV = range jV₂ := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨c, -, hc⟩ := List.mem_map.1 (hword ▸ List.mem_map_of_mem (hrim.cover b) :
        jV b ∈ segs₂.flatten.map jV₂)
      exact ⟨c, hc⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨c, -, hc⟩ := List.mem_map.1 (hword ▸ List.mem_map_of_mem (hrim₂.cover b) :
        jV₂ b ∈ segs.flatten.map jV)
      exact ⟨c, hc⟩
  have hΓ : labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV =
      labelledEdges T'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓV₂ := by
    ext x
    obtain ⟨d, rfl⟩ := T'.closure.toMap.edge_surjective x
    change (ρ' d.edge.1.1, ρ' d.edge.1.2) ∈ ΓV ↔ _
    constructor
    · intro hd
      obtain ⟨y, hy, ey⟩ := hΓV _ hd
      obtain ⟨d', rfl⟩ := T.closure.toMap.edge_surjective y
      rw [label_edge hρ', show (ρ (T.closure.toMap.edge d').1.1, ρ (T.closure.toMap.edge d').1.2) =
        _ from label_edge hρ d', Prod.mk.injEq] at ey
      rcases exists_rim_label hf h hj hy with e | e <;> rw [hrange] at e <;>
        obtain ⟨b, hb⟩ := e <;> rw [← hj₂ b, Prod.mk.injEq] at hb
      all_goals
        have hb' := h₂.cutRim.edge_rim b
        change (ρ' (j₂ b).edge.1.1, ρ' (j₂ b).edge.1.2) ∈ ΓV₂ at hb'
        change (ρ' d.edge.1.1, ρ' d.edge.1.2) ∈ ΓV₂
        rw [label_edge hρ', hb.1, hb.2] at hb'
      · rwa [label_edge hρ', ← ey.1, ← ey.2]
      · rwa [label_edge hρ', ← ey.1, ← ey.2, min_comm, max_comm]
    · intro hd
      rcases exists_rim_label hf₂ h₂ hj₂ hd with e | e <;> rw [← hrange] at e <;>
        obtain ⟨b, hb⟩ := e <;> rw [← hj b, Prod.mk.injEq] at hb
      all_goals
        have hb' := h.cutRim.edge_rim b
        change (ρ (j b).edge.1.1, ρ (j b).edge.1.2) ∈ ΓV at hb'
        rw [label_edge hρ, hb.1, hb.2] at hb'
      · rwa [label_edge hρ']
      · rwa [label_edge hρ', min_comm, max_comm]
  have hside : ∀ {R κ' : Type} {Z : BandShape C R κ'} {ix : κ' → ι}
      {S'' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
      {U : SurfaceTriangulation reversed S'' p} {σ : Fin U.triangulation.numVertices → V}
      {Γ : Set U.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
      {i₀ : R → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {iV : R → V × V}
      {pr : R → R} {a₀ : R} {Tt : TreeShape} {as ss : List (List R)} {ds : List κ'},
      IsBandIn Z U.closure.toMap U.closure.orientation U.closure.base (U.closure.colours Y) Γ i₀
        (fun i => Sum.inr (ix i)) → IsSubdividedRim Z pr a₀ Tt as ds ss →
      (∀ b, (σ (i₀ b).1.1, σ (i₀ b).1.2) = iV b) → ∀ c,
      (Z.side c).head?.map ((fun d => (σ d.1.1, σ d.1.2)) ∘ i₀) =
        some (σ (U.closure.base.1 (Sum.inr (ix c))).1.2,
          σ (U.closure.base.1 (Sum.inr (ix c))).1.1) := by
    intro R κ' Z ix S'' U σ Γ i₀ iV pr a₀ Tt as ss ds hZ hr hi c
    obtain ⟨b, t, e⟩ := List.exists_cons_of_ne_nil (hr.side_ne_nil c)
    have e' := List.getElem_of_eq (hZ.side_eq c) (i := 0) (by simp [e])
    have ew : U.closure.toMap.flip (i₀ b) = U.closure.base.1 (Sum.inr (ix c)) := by
      refine Eq.trans ?_ (e'.trans (List.getElem_iterate ..))
      simp [e]
    rw [e, ← ew]
    rfl
  have hfa : List.Forall₂ (fun c c' => S₂.colour c' = Sh.colour c ∧
      (S₂.side c').head?.map ((fun d => (ρ' d.1.1, ρ' d.1.2)) ∘ j₂) =
        (Sh.side c).head?.map ((fun d => (ρ d.1.1, ρ d.1.2)) ∘ j)) cs cs₂ := by
    refine List.forall₂_iff_get.2
      ⟨by simpa using (congrArg List.length hcs).symm, fun i hi hi' => ?_⟩
    simp only [List.get_eq_getElem]
    have hi₂ : idx₂ cs₂[i] = idx cs[i] := by
      have := List.getElem_of_eq hcs (i := i) (by simpa using hi')
      simpa using this
    refine ⟨Option.some.inj ?_, ?_⟩
    · rw [← h₂.colour_eq, ← h.colour_eq]
      show some (Y (idx₂ cs₂[i])) = some (Y (idx cs[i]))
      rw [hi₂]
    · rw [hside h₂ hrim₂ hj₂, hside h hrim hj, hi₂]
      have := hbase (idx cs[i])
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
  have hinj : ∀ {S'' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
      {U : SurfaceTriangulation reversed S'' p} {σ : Fin U.triangulation.numVertices → V},
      StrictMono σ → Function.Injective
        fun d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart =>
          (σ d.1.1, σ d.1.2) := fun hσ d d' e => Subtype.ext (Prod.ext
      (hσ.injective (congrArg Prod.fst e)) (hσ.injective (congrArg Prod.snd e)))
  have hw : segs.flatten.map ((fun d => (ρ d.1.1, ρ d.1.2)) ∘ j) =
      segs₂.flatten.map ((fun d => (ρ' d.1.1, ρ' d.1.2)) ∘ j₂) :=
    (List.map_congr_left fun b _ => hj b).trans (hword.symm.trans
      (List.map_congr_left fun b _ => (hj₂ b).symm))
  obtain ⟨e, f, he, hf', hband, -, -, hq, hq'⟩ := h.exists_sameShape hrim hp hp' h₂ hrim₂ hp₂ hp₂'
    (ℓ₁ := fun d => (ρ d.1.1, ρ d.1.2)) (ℓ₂ := fun d => (ρ' d.1.1, ρ' d.1.2)) (rev := Prod.swap)
    (fun d _ => rfl) (fun d _ => rfl) (hinj hρ).injOn (hinj hρ').injOn
    (fun d d' _ _ ed => by
      simp only [Prod.mk.injEq] at ed
      show decide (d.1.2 < d.1.1) = decide (d'.1.2 < d'.1.1)
      refine decide_eq_decide.2 ?_
      rw [← hρ.lt_iff_lt, ← hρ'.lt_iff_lt, ed.1, ed.2])
    hw hfa
  have hidx : ∀ c, idx₂ (f c) = idx c := fun c =>
    List.map_inj_left.1 (show cs.map (idx₂ ∘ f) = cs.map idx by
      rw [← List.map_map, hf', hcs]) c (hrim.covered c)
  refine ⟨hΓ, j₂ ∘ e, ?_, fun b => (he b).trans (hj b), hq, hq'⟩
  rw [hΓ, show (fun i => (Sum.inr (idx i) :
    T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle ⊕ ι)) =
      (fun i => Sum.inr (idx₂ i)) ∘ f from funext fun c => congrArg Sum.inr (hidx c).symm]
  exact hband

end ShortProofs.TuraevViroExtended

end
