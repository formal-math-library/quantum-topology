/-
The value of a slice.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.KeyedSlice
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.LegKeys

/-!
# The value of a slice

In a piece of a disc a graph may consist of parallel strands from the legs above to the legs below
and of one event between them: a vertex all of whose half-edges go down, or a turn. The value is
that of parallel strands, followed by the morphism of the event on the legs below.

## Main definitions and results

* `Links5.StringNet.IsJoined`: two legs are joined by a part of an edge in the piece.
-/

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {h : ℂ → S} {Q : Set ℂ} {sm : ℂ → Stop} {L : List (Leg C)}

/-- A part of an edge in the piece runs between two legs. -/
def IsJoined (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (x y : Leg C) : Prop :=
  y.colour = opposite x.colour ∧ ∃ e, ∃ τ₀ ∈ Icc (0 : ℝ) 1, ∃ τ₁ ∈ Icc (0 : ℝ) 1, τ₀ < τ₁ ∧
    G.edge e τ₀ = h (cond x.colour.2 y.point x.point) ∧
    G.edge e τ₁ = h (cond x.colour.2 x.point y.point) ∧ G.edge e '' Icc τ₀ τ₁ ⊆ h '' Q

/-- A leg with its key. -/
noncomputable abbrev keyLeg (sm : ℂ → Stop) (L : List (Leg C)) (x : Leg C) :
    (C × Bool) × PartKey :=
  (x.colour, stopKey (legStops sm L) (sm x.point) x.colour.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The word of the keyed legs. -/
theorem keyed_eq_map (sm : ℂ → Stop) (L : List (Leg C)) :
    keyed (legStops sm L) (L.map (markLeg sm)) = L.map (keyLeg sm L) := by
  rw [keyed, List.map_map]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem revKeyed_append (X Y : List ((C × Bool) × PartKey)) :
    revKeyed opposite (X ++ Y) = revKeyed opposite Y ++ revKeyed opposite X := by
  simp [revKeyed]

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S}

/-- Joined legs have one key. -/
theorem IsJoined.keyLeg_eq {G : ColouredGraph C σ U'} {x y : Leg C}
    (hxy : IsJoined G.toGraphData h Q x y) (hQ : IsPiece Q) (hs : IsStopMap G.toGraphData h sm)
    (H : HasLegs G.toGraphData h Q L) (hx : x ∈ L) (hy : y ∈ L) :
    keyLeg sm L y = (opposite (keyLeg sm L x).1, (keyLeg sm L x).2) := by
  obtain ⟨hc, e, τ₀, h₀, τ₁, h₁, hlt, e₀, e₁, hsub⟩ := hxy
  refine Prod.ext hc ?_
  simp only [hc]
  cases hb : x.colour.2 <;> simp only [hb, cond_true, cond_false] at e₀ e₁
  · exact (stopKey_of_arc G hQ hs H hx hy h₀ h₁ hlt e₀ e₁ hsub).symm
  · exact stopKey_of_arc G hQ hs H hy hx h₀ h₁ hlt e₀ e₁ hsub

/-- The keys of legs joined one by one. -/
theorem map_keyLeg_of_forall₂ {G : ColouredGraph C σ U'} (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h sm) (H : HasLegs G.toGraphData h Q L) :
    ∀ {X Y : List (Leg C)}, List.Forall₂ (IsJoined G.toGraphData h Q) X Y → X ⊆ L → Y ⊆ L →
      (Y.reverse).map (keyLeg sm L) = revKeyed opposite (X.map (keyLeg sm L)) := by
  intro X Y hXY
  induction hXY with
  | nil => simp [revKeyed]
  | @cons x y X Y hxy _ ih =>
    intro hX hY
    have h1 := ih (fun z hz => hX (List.mem_cons_of_mem x hz)) fun z hz =>
      hY (List.mem_cons_of_mem y hz)
    have h2 := hxy.keyLeg_eq hQ hs H (hX List.mem_cons_self) (hY List.mem_cons_self)
    rw [List.reverse_cons, List.map_append, h1]
    simp only [revKeyed, List.map_cons, List.map_nil, List.reverse_cons, h2]

/-- A half-edge runs inside the piece to a leg. -/
def IsGermLeg (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (a : Fin G.numEdges × Bool)
    (x : Leg C) : Prop :=
  x.colour = (G.colour a.1, a.2) ∧ ∃ τ ∈ Icc (0 : ℝ) 1, G.germ a τ = h x.point ∧
    G.germ a '' Icc 0 τ ⊆ h '' Q

/-- The keys of the legs of half-edges. -/
theorem map_keyLeg_of_germ {G : ColouredGraph C σ U'} (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h sm) (H : HasLegs G.toGraphData h Q L) :
    ∀ {A : List (Fin G.numEdges × Bool)} {X : List (Leg C)},
      List.Forall₂ (IsGermLeg G.toGraphData h Q) A X → X ⊆ L →
      X.map (keyLeg sm L) = A.map fun a => ((G.colour a.1, a.2), Sum.inr ((a.1 : ℕ), a.2)) := by
  intro A X hAX
  induction hAX with
  | nil => simp
  | @cons a x A X hax _ ih =>
    intro hX
    obtain ⟨hc, τ, hτ, hg, hsub⟩ := hax
    have h1 := stopKey_of_germ G hQ hs H (hX List.mem_cons_self) hτ hg hsub
    rw [List.map_cons, List.map_cons, ih fun z hz => hX (List.mem_cons_of_mem x hz)]
    refine congrArg (· :: _) (Prod.ext hc ?_)
    simp only [hc]
    exact h1

/-- A value inserted in a word, spelled in another way. -/
theorem inWord_value_eq {U W Y Y' M M' : List (C × Bool)} (e : Y = Y') (h : M = U ++ ([] ++ W))
    (k : M' = U ++ (Y ++ W)) (k' : M' = U ++ (Y' ++ W)) (f : 𝟙_ C ⟶ lineObj Y) :
    inWord (o := lineLetter) U W h k f = inWord U W h k' (f ≫ castLine e) := by
  subst e
  simp [castLine]

variable [PivotalCategoryB C] [T2Space S]

/-- **The value of a slice with a vertex.** -/
theorem hasValue_vertexSlice (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    {v : Fin G.numVertices} (hvQ : G.vertex v ∈ h '' Q) (hone : ∀ w, G.vertex w ∈ h '' Q → w = v)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) {lb lt eb rb rt : List (Leg C)}
    (hl : List.Forall₂ (IsJoined G.toGraphData h Q) lb lt)
    (hr : List.Forall₂ (IsJoined G.toGraphData h Q) rb rt)
    (he : List.Forall₂ (IsGermLeg G.toGraphData h Q) (G.halfEdges v) eb)
    (hL : L = lb ++ (eb ++ (rb ++ (rt.reverse ++ lt.reverse)))) (H : HasLegs G.toGraphData h Q L)
    {l m r T : List (C × Bool)} (hlc : lb.map Leg.colour = l) (hrc : rb.map Leg.colour = r)
    (hm : G.ends v = m) (hT : T = l ++ r)
    (e₁ : revFlip opposite (revFlip opposite T) ++ revFlip opposite T =
      l ++ ([] ++ (r ++ revFlip opposite T)))
    (e₂ : L.map Leg.colour = l ++ (m ++ (r ++ revFlip opposite T))) :
    HasValue G.toGraphData h Q L (linePairing.cup (revFlip opposite T) ≫
      inWord (o := lineLetter) l (r ++ revFlip opposite T) e₁ e₂
        (G.vertexColour v ≫ castLine hm)) := by
  obtain ⟨sm, hs⟩ := exists_isStopMap (h := h) G
  have hN : IsNode G.toGraphData h Q _ _ := .vertex v hvQ
  obtain ⟨c, hv, hF⟩ := exists_isForest G hd hQ hi
    (fun v w hv hw => (hone v hv).trans (hone w hw).symm) hwhole hs H hN
  have hsub : ∀ {X : List (Leg C)}, (∀ x ∈ X, x ∈ lb ∨ x ∈ eb ∨ x ∈ rb ∨ x ∈ rt ∨ x ∈ lt) →
      X ⊆ L := fun h x hx => by simpa [hL] using h x hx
  have hkl := map_keyLeg_of_forall₂ hQ hs H hl (hsub (by tauto)) (hsub (by tauto))
  have hkr := map_keyLeg_of_forall₂ hQ hs H hr (hsub (by tauto)) (hsub (by tauto))
  have hke := map_keyLeg_of_germ hQ hs H he (hsub (by tauto))
  have hkey : keyed (legStops sm L) (L.map (markLeg sm)) = lb.map (keyLeg sm L) ++
      (nodeLegs G.toGraphData v ++ (rb.map (keyLeg sm L) ++
        revKeyed opposite (lb.map (keyLeg sm L) ++ rb.map (keyLeg sm L)))) := by
    rw [revKeyed_append, ← hkl, ← hkr, nodeLegs, ← hke, keyed_eq_map]
    conv_lhs => arg 2; rw [hL]
    simp only [List.map_append]
  rw [hkey] at hF
  have key := eq_of_vertexSlice linePairing_isCyclic hC.isCentral hN.nodup_keys hF (U := l) (W := r)
    (T := T) (by simpa [Function.comp_def] using hlc) (by simpa [Function.comp_def] using hrc) hT e₁
    (by rw [map_fst_nodeLegs, hm]; exact e₂)
  rw [key, inWord_value_eq ((map_fst_nodeLegs G.toGraphData v).trans hm) _ _ e₂] at hv
  convert hv using 3
  simp [castLine]

/-- **The value of a slice with a turn below.** -/
theorem hasValue_birthSlice (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    (hv : ∀ v, G.vertex v ∉ h '' Q) (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q)
    {lb lt rb rt : List (Leg C)} {x y : Leg C}
    (hl : List.Forall₂ (IsJoined G.toGraphData h Q) lb lt)
    (hr : List.Forall₂ (IsJoined G.toGraphData h Q) rb rt) (hxy : IsJoined G.toGraphData h Q y x)
    (hL : L = lb ++ ([x, y] ++ (rb ++ (rt.reverse ++ lt.reverse))))
    (H : HasLegs G.toGraphData h Q L) {l r T : List (C × Bool)} (hlc : lb.map Leg.colour = l)
    (hrc : rb.map Leg.colour = r) (hT : T = l ++ r)
    (e₁ : revFlip opposite (revFlip opposite T) ++ revFlip opposite T =
      l ++ ([] ++ (r ++ revFlip opposite T)))
    (e₂ : L.map Leg.colour = l ++ ([opposite y.colour, y.colour] ++ (r ++ revFlip opposite T))) :
    HasValue G.toGraphData h Q L (linePairing.cup (revFlip opposite T) ≫
      inWord (o := lineLetter) l (r ++ revFlip opposite T) e₁ e₂ (linePairing.unit y.colour)) := by
  obtain ⟨sm, hs⟩ := exists_isStopMap (h := h) G
  obtain ⟨c, hv, hF⟩ := exists_isForest G hd hQ hi (fun v w hvQ => (hv v hvQ).elim) hwhole hs H
    (.empty hv)
  have hsub : ∀ {X : List (Leg C)}, (∀ z ∈ X, z ∈ lb ∨ z = x ∨ z = y ∨ z ∈ rb ∨ z ∈ rt ∨ z ∈ lt) →
      X ⊆ L := fun h z hz => by simpa [hL] using h z hz
  have hkl := map_keyLeg_of_forall₂ hQ hs H hl (hsub (by tauto)) (hsub (by tauto))
  have hkr := map_keyLeg_of_forall₂ hQ hs H hr (hsub (by tauto)) (hsub (by tauto))
  have hke := hxy.keyLeg_eq hQ hs H (hsub (X := [y]) (by simp) List.mem_cons_self)
    (hsub (X := [x]) (by simp) List.mem_cons_self)
  have hkey : keyed (legStops sm L) (L.map (markLeg sm)) = lb.map (keyLeg sm L) ++
      ((opposite y.colour, (keyLeg sm L y).2) :: (y.colour, (keyLeg sm L y).2) ::
        (rb.map (keyLeg sm L) ++
          revKeyed opposite (lb.map (keyLeg sm L) ++ rb.map (keyLeg sm L)))) := by
    rw [revKeyed_append, ← hkl, ← hkr, keyed_eq_map]
    conv_lhs => arg 2; rw [hL]
    simp only [List.map_append, List.map_cons, List.map_nil, hke]
    rfl
  rw [hkey] at hF
  rwa [eq_of_birthSlice linePairing_isCyclic hC.isCentral hF (U := l) (W := r) (T := T)
    (by simpa [Function.comp_def] using hlc) (by simpa [Function.comp_def] using hrc) hT e₁
    e₂] at hv

/-- **The value of a slice with a turn above.** -/
theorem hasValue_deathSlice (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    (hv : ∀ v, G.vertex v ∉ h '' Q) (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q)
    {lb lt rb rt : List (Leg C)} {x y : Leg C}
    (hl : List.Forall₂ (IsJoined G.toGraphData h Q) lb lt)
    (hr : List.Forall₂ (IsJoined G.toGraphData h Q) rb rt) (hxy : IsJoined G.toGraphData h Q x y)
    (hL : L = lb ++ (rb ++ (rt.reverse ++ ([x, y] ++ lt.reverse))))
    (H : HasLegs G.toGraphData h Q L) {l r T : List (C × Bool)} (hlc : lb.map Leg.colour = l)
    (hrc : rb.map Leg.colour = r) (hT : T = l ++ ([x.colour, opposite x.colour] ++ r))
    (e₁ : revFlip opposite (revFlip opposite T) ++ revFlip opposite T =
      l ++ ([x.colour, opposite x.colour] ++ (r ++ revFlip opposite T)))
    (e₂ : L.map Leg.colour = l ++ ([] ++ (r ++ revFlip opposite T))) :
    HasValue G.toGraphData h Q L (linePairing.cup (revFlip opposite T) ≫
      inWord (o := lineLetter) l (r ++ revFlip opposite T) e₁ e₂
        (linePairing.counit x.colour)) := by
  obtain ⟨sm, hs⟩ := exists_isStopMap (h := h) G
  obtain ⟨c, hv, hF⟩ := exists_isForest G hd hQ hi (fun v w hvQ => (hv v hvQ).elim) hwhole hs H
    (.empty hv)
  have hsub : ∀ {X : List (Leg C)}, (∀ z ∈ X, z ∈ lb ∨ z = x ∨ z = y ∨ z ∈ rb ∨ z ∈ rt ∨ z ∈ lt) →
      X ⊆ L := fun h z hz => by
    have := h z hz
    simp only [hL, List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hkl := map_keyLeg_of_forall₂ hQ hs H hl (hsub (by tauto)) (hsub (by tauto))
  have hkr := map_keyLeg_of_forall₂ hQ hs H hr (hsub (by tauto)) (hsub (by tauto))
  have hke := hxy.keyLeg_eq hQ hs H (hsub (X := [x]) (by simp) List.mem_cons_self)
    (hsub (X := [y]) (by simp) List.mem_cons_self)
  have hkey : keyed (legStops sm L) (L.map (markLeg sm)) = lb.map (keyLeg sm L) ++
      (rb.map (keyLeg sm L) ++ (revKeyed opposite (rb.map (keyLeg sm L)) ++
        ((x.colour, (keyLeg sm L x).2) :: (opposite x.colour, (keyLeg sm L x).2) ::
          revKeyed opposite (lb.map (keyLeg sm L))))) := by
    rw [← hkl, ← hkr, keyed_eq_map]
    conv_lhs => arg 2; rw [hL]
    simp only [List.map_append, List.map_cons, List.map_nil, hke]
    rfl
  rw [hkey] at hF
  rwa [eq_of_deathSlice linePairing_isCyclic hC.isCentral hF (U := l) (W := r) (T := T)
    (by simpa [Function.comp_def] using hlc) (by simpa [Function.comp_def] using hrc) hT e₁
    e₂] at hv

end Links5.StringNet
