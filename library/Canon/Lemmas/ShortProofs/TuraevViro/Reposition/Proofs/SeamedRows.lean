/-
The rows of the two seamed trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.CircleBases
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.JoinedTrees
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamedCrossing
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamedLabels

/-!
# The rows of the seamed trees

Triangulations of the two seamed trees which cut the circles alike have bands along their trees of
paths and circles, with rims from the outer circle.  After the slides the two stars read the same
labels, so the values of the two bands carried along the regrouping agree in the row of the discs
up to the weights of the slid branches.

## Main results

* `pairs_ofFn`: the steps of a list of values.
* `map_vert_of_val`: the points of darts over the steps of a path.
* `exists_rows_of_seamed_trees`: **the rows.**
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet PreAbstractSimplicialComplex
open Set Function Manifold TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open BordismB Oriented Oriented.CobBicat BordismPresentation.Model PlanarDomain
open ShortProofs.TuraevViro TuraevViro.Surfaces
open TuraevViro.Excision (leftDualColours)
open scoped Manifold ContDiff ComplexConjugate unitInterval

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TreeShape DiscMoves

/-- The steps of a list of values. -/
theorem pairs_ofFn {U : Type*} : ∀ {m : ℕ} (v : Fin (m + 1) → U),
    pairs (List.ofFn v) = List.ofFn fun c : Fin m => (v c.castSucc, v c.succ)
  | 0, v => by simp [List.ofFn_succ, pairs_singleton]
  | m + 1, v => by
    conv_lhs => rw [List.ofFn_succ, List.ofFn_succ, pairs_cons_cons,
      ← List.ofFn_succ (f := fun i => v i.succ), pairs_ofFn fun i => v i.succ]
    conv_rhs => rw [List.ofFn_succ]
    rfl

/-- The points of darts over the steps of a path. -/
theorem map_vert_of_val {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {R : Type*}
    {j : R → K.Dart} {A : List R} (hA : A ≠ []) {L : ℕ} {v : Fin (L + 1) → Fin n}
    (h : A.map (fun b => (j b).1) = pairs (List.ofFn v)) :
    (A.map j).map (fun d => d.1.1) ++ [(j (A.getLast hA)).1.2] = List.ofFn v := by
  have := (isChain_of_map_val (A := A.map j) (by simpa using hA)
    (by rw [List.map_map]; exact h)).2
  simpa [List.getLast_map] using this

/-- An increasing pair of labels is the edge of a dart with these labels in either order. -/
private theorem edge_labels {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {ρ : Fin n → ℕ}
    (hρ : StrictMono ρ) {d : K.Dart} {a b : ℕ} (hab : a < b)
    (h : (ρ d.1.1, ρ d.1.2) = (a, b) ∨ (ρ d.1.2, ρ d.1.1) = (a, b)) :
    (ρ d.edge.1.1, ρ d.edge.1.2) = (a, b) := by
  simp only [Prod.mk.injEq] at h ⊢
  by_cases hd : d.1.1 < d.1.2
  · rw [show d.edge.1 = d.1 from congrArg Subtype.val (dif_pos hd : d.edge = ⟨d.1, hd, d.2.2⟩)]
    rcases h with h | ⟨h₁, h₂⟩
    · exact h
    · have := hρ hd
      omega
  · have hd' : d.1.2 < d.1.1 := lt_of_le_of_ne (not_lt.1 hd) d.2.1.symm
    rw [show d.edge.1 = d.1.swap from congrArg Subtype.val (dif_neg hd :
      d.edge = ⟨d.swap.1, lt_of_le_of_ne (not_lt.1 hd) d.2.1.symm, d.swap.2.2⟩)]
    rcases h with ⟨h₁, h₂⟩ | h
    · have := hρ hd'
      omega
    · exact h

/-- Labels in the order of the vertices on the circles and along the steps of the paths increase
along the edges of a spine of these. -/
private theorem lt_of_ordered {N₁ : BordismB.ClosedOrientedManifold 1} {κ : Type}
    {p₁ : κ → N₁.carrier} {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
    {T : SurfaceTriangulation false S p₁} {L : ℕ}
    {w : Fin 3 → Fin (L + 1) → Fin T.triangulation.numVertices}
    {ρ : Fin T.triangulation.numVertices → ℕ}
    (hord : ∀ a b, (T.OnCircles {a} ∧ T.OnCircles {b}) ∨
      (∃ l, ∃ c : Fin L, (a = w l c.castSucc ∧ b = w l c.succ) ∨
        (b = w l c.castSucc ∧ a = w l c.succ)) → (a < b ↔ ρ a < ρ b))
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ →
      (∃ l, ∃ a : Fin L,
        ({d.1.1, d.1.2} : Finset _) = {w l a.castSucc, w l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2})
    {y : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge} (hy : y ∈ Γ) :
    ρ y.1.1 < ρ y.1.2 := by
  classical
  let d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart := ⟨y.1, y.2.1.ne, y.2.2⟩
  have hd : d.edge = y := Subtype.ext (congrArg Subtype.val (dif_pos y.2.1 : d.edge = _))
  refine (hord y.1.1 y.1.2 ?_).1 y.2.1
  rcases hcov d (hd.symm ▸ hy) with ⟨l, a, e⟩ | ⟨p, q, hp, hpos⟩
  · have e' : ({y.1.1, y.1.2} : Set (Fin T.triangulation.numVertices)) =
        {w l a.castSucc, w l a.succ} := by
      rw [← Finset.coe_pair, ← Finset.coe_pair]
      exact Finset.coe_inj.2 e
    rcases Set.pair_eq_pair_iff.1 e' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [Or.inr ⟨l, a, Or.inl ⟨h₁, h₂⟩⟩, Or.inr ⟨l, a, Or.inr ⟨h₂, h₁⟩⟩]
  · exact Or.inl ⟨⟨p, q, hp, fun u hu => hpos u (Finset.mem_insert.2
        (Or.inl (Finset.mem_singleton.1 hu)))⟩,
      p, q, hp, fun u hu => hpos u (Finset.mem_insert_of_mem hu)⟩

/-- A list of values with its inner ones named. -/
private theorem ofFn_ends {U : Type*} {L : ℕ} (f : Fin (L + 1 + 1) → U) {z : Fin L → U}
    (hz : ∀ c, f c.castSucc.succ = z c) :
    f 0 :: List.ofFn z ++ [f (Fin.last (L + 1))] = List.ofFn f := by
  rw [List.ofFn_succ (f := f), List.ofFn_succ_last]
  simp [funext hz]

/-- The labels of darts over the steps of a path. -/
private theorem map_labels {R U V' : Type*} {A : List R} {g : R → U × U} {L : ℕ}
    {q : Fin (L + 1) → U} (h : A.map g = pairs (List.ofFn q)) (f : U → V') :
    A.map (fun b => (f (g b).1, f (g b).2)) = pairs (List.ofFn (f ∘ q)) := by
  rw [← List.map_ofFn, pairs_map, ← h, List.map_map]
  rfl

/-- Where two arcs share their start, a step of the one is shared or in its rest. -/
private theorem shared_or_mem {R U : Type*} {A Q Q' : List R} {g : R → U × U} {L : ℕ}
    {q q' : Fin (L + 1) → U} (h : (A ++ Q).map g = pairs (List.ofFn q))
    (h' : (A ++ Q').map g = pairs (List.ofFn q')) (c : Fin L) :
    (q c.castSucc = q' c.castSucc ∧ q c.succ = q' c.succ) ∨
      (q c.castSucc, q c.succ) ∈ Q.map g := by
  rw [pairs_ofFn, List.map_append] at h h'
  have hget : ∀ {B : List R} {f : Fin (L + 1) → U},
      A.map g ++ B.map g = List.ofFn (fun c : Fin L => (f c.castSucc, f c.succ)) →
      (A.map g ++ B.map g)[(c : ℕ)]? = some (f c.castSucc, f c.succ) := fun {B f} e => by
    rw [e, List.getElem?_ofFn, dif_pos c.isLt]
  have e := hget h
  have e' := hget h'
  by_cases hc : (c : ℕ) < (A.map g).length
  · rw [List.getElem?_append_left hc] at e e'
    exact Or.inl (Prod.mk.injEq .. ▸ Option.some.inj (e.symm.trans e'))
  · rw [List.getElem?_append_right (not_lt.1 hc)] at e
    exact Or.inr (List.mem_of_getElem? e)

/-- The two rims crossed: their stars read the same words. -/
private theorem crossed_words {A B X : Type*} {g : A → X × X} {g' : B → X × X} {p : A → A}
    {p' : B → B} {o c₁ c₂ c₃ P' R Q : List A} {o' c₁' c₂' c₃' W' P'' R' : List B}
    {Z Z' : List (X × X)}
    (hp : ∀ L ∈ [P', R, Q], (L.map p).reverse.map g = ((L.map g).map Prod.swap).reverse)
    (hp' : ∀ L ∈ [W', P'', R'], (L.map p').reverse.map g' = ((L.map g').map Prod.swap).reverse)
    (ho : o'.map g' = o.map g) (h₁ : c₁'.map g' = c₁.map g) (h₂ : c₂'.map g' = c₂.map g)
    (h₃ : c₃'.map g' = c₃.map g) (hZ : W'.map g' = Z) (hZ' : Z' = P'.map g ++ R.map g)
    (hQ : P''.map g' ++ R'.map g' = Q.map g) :
    [o', W', c₁', (W'.map p').reverse].flatten.map g' ++ (Z' ++ ([c₂'].flatten.map g' ++
      ((Z'.map Prod.swap).reverse ++ (P''.map g' ++
        ([R', c₃', (R'.map p').reverse].flatten.map g' ++
        ((P''.map p').reverse.map g' ++ ([] : List (List B)).flatten.map g')))))) =
    [o].flatten.map g ++ (Z ++ ([c₁].flatten.map g ++
      ((Z.map Prod.swap).reverse ++ (P'.map g ++ ([R, c₂, (R.map p).reverse].flatten.map g ++
        ((P'.map p).reverse.map g ++ [Q, c₃, (Q.map p).reverse].flatten.map g)))))) ∧
    [W'].flatten.map g' ++ (Z' ++ (P''.map g' ++ R'.map g')) =
      Z ++ (P'.map g ++ (R.map g ++ Q.map g)) := by
  subst hZ hZ'
  simp [hp P', hp R, hp Q, hp' W', hp' P'', hp' R', ho, h₁, h₂, h₃, ← hQ, List.map_append,
    List.reverse_append]

/-- A step of a list of circles is its own partner. -/
private theorem pair_of_mem_circles {C : Type u} [Category.{v} C] [MonoidalCategory C] {R κ : Type}
    {Sh : BandShape C R κ} {pair : R → R} {b₀ : R} {T : TreeShape} {arcs segs Ls : List (List R)}
    {cs : List κ} (hrim : IsSubdividedRim Sh pair b₀ T arcs cs segs)
    (hLs : Ls = cs.map fun i => (Sh.side i).reverse) {A : List R} (hA : A ∈ Ls) {b : R}
    (hb : b ∈ A) : pair b = b := by
  rw [hLs] at hA
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hA
  exact hrim.pair_circle c b (List.mem_reverse.1 hb)

/-- The labels along an arc read back. -/
private theorem back_labels {C : Type u} [Category.{v} C] [MonoidalCategory C] {R κ X : Type}
    {Sh : BandShape C R κ} {pair : R → R} {b₀ : R} {T : TreeShape} {arcs segs : List (List R)}
    {cs : List κ} (hrim : IsSubdividedRim Sh pair b₀ T arcs cs segs) {g : R → X × X}
    (hp : ∀ b, pair b ≠ b → g (pair b) = (g b).swap) {A : List R} (hA : A ∈ arcs) :
    (A.map pair).reverse.map g = ((A.map g).map Prod.swap).reverse := by
  rw [List.map_reverse, List.map_map, List.map_map]
  exact congrArg List.reverse (List.map_congr_left fun b hb => hp b fun e =>
    hrim.notMem_map_pair (List.mem_append_left _ hA) hb
      (e ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨A, hA, hb⟩)))

/-- The labels of the ends of the edges of a spine are labels of points on it. -/
private theorem labels_onSpine {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {κ : Type}
    {sg : Fin n → ℕ} {P' : Set (Fin 3 → Fin n)} {c : κ → Fin n}
    (S : _root_.TuraevViro.DiscClosure K P' c) {Γ : Set K.OrdEdge} {e : ℕ × ℕ}
    (h : ∃ y ∈ Γ, (sg y.1.1, sg y.1.2) = e) :
    e.1 ∈ sg '' {x | OnSpine S.toMap Γ x} ∧ e.2 ∈ sg '' {x | OnSpine S.toMap Γ x} := by
  obtain ⟨y, hy, rfl⟩ := h
  let d : K.Dart := ⟨y.1, y.2.1.ne, y.2.2⟩
  have hd : d.edge = y := Subtype.ext (congrArg Subtype.val (dif_pos y.2.1 : d.edge = _))
  refine ⟨⟨_, ⟨d, rfl, ?_⟩, rfl⟩, _, ⟨S.toMap.flip d, rfl, ?_⟩, rfl⟩
  · show d.edge ∈ Γ
    exact hd.symm ▸ hy
  · rw [CombinatorialMapB.edge_flip_eq]
    show d.edge ∈ Γ
    exact hd.symm ▸ hy

section Circles

variable {N₁ : BordismB.ClosedOrientedManifold 1} {κ : Type} {p₁ : κ → N₁.carrier}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁} {reversed : Bool}
  {T : SurfaceTriangulation reversed S p₁}

/-- The edge of a first side has the labels of a side of the disc of a spine. -/
private theorem base_mem {V' U : Type*} {ρ : Fin T.triangulation.numVertices → V'}
    [DecidableEq V'] {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    {π : U → Fin T.triangulation.numVertices} {w : List U}
    (hpairs : pairEdges _ (DiscMoves.sides (w.map π)) = Γ) (i : κ) :
    ({ρ (T.closure.base.1 (Sum.inr i)).1.1, ρ (T.closure.base.1 (Sum.inr i)).1.2} : Finset V') ∈
      {y | ∃ s ∈ DiscMoves.sides (w.map (ρ ∘ π)), y = {s.1, s.2}} := by
  classical
  have hc : T.OnCircles {(T.closure.base.1 (Sum.inr i)).1.1,
      (T.closure.base.1 (Sum.inr i)).1.2} :=
    (onCircles_pair_iff _).2 (Or.inl ⟨i, T.closure.base.2 (Sum.inr i)⟩)
  have hd := edge_mem_of_onCircles hs (d := T.closure.base.1 (Sum.inr i)) hc
  rw [← hpairs, edge_mem_pairEdges, sides_map, List.mem_map, List.mem_map] at hd
  rcases hd with ⟨s, hs', e⟩ | ⟨s, hs', e⟩ <;> refine ⟨(ρ (π s.1), ρ (π s.2)), ?_, ?_⟩
  · rw [sides_map]
    exact List.mem_map_of_mem (f := fun p => ((ρ ∘ π) p.1, (ρ ∘ π) p.2)) hs'
  · rw [← e]
  · rw [sides_map]
    exact List.mem_map_of_mem (f := fun p => ((ρ ∘ π) p.1, (ρ ∘ π) p.2)) hs'
  · have e₁ : π s.1 = (T.closure.base.1 (Sum.inr i)).1.2 := congrArg Prod.fst e
    have e₂ : π s.2 = (T.closure.base.1 (Sum.inr i)).1.1 := congrArg Prod.snd e
    rw [e₁, e₂]
    exact Finset.pair_comm _ _

/-- The ends of an edge at a coloured disc are on the circles. -/
private theorem onCircles_of_colour {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {Y : κ → Center C}
    {d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : T.closure.colours Y (T.closure.toMap.face (T.closure.toMap.flip d)) ≠ none) :
    T.OnCircles {d.1.1} ∧ T.OnCircles {d.1.2} := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, T.closure.toMap.face (T.closure.toMap.flip d) = Sum.inr i := by
    rcases e : T.closure.toMap.face (T.closure.toMap.flip d) with t | i
    · exact absurd (by rw [e]; rfl) h
    · exact ⟨i, rfl⟩
  obtain ⟨x, y, hxy, hpos⟩ := (onCircles_pair_iff d).2 (Or.inr ⟨i, hi⟩)
  exact ⟨⟨x, y, hxy, fun u hu => hpos u (Finset.mem_insert.2
      (Or.inl (Finset.mem_singleton.1 hu)))⟩,
    x, y, hxy, fun u hu => hpos u (Finset.mem_insert_of_mem hu)⟩

end Circles

/-- A band edge of a renumbered surface is over a step of a path or on the circles. -/
private theorem cover_renumbered {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {N₁ : BordismB.ClosedOrientedManifold 1} {ι₁ : Type} {p₁ : ι₁ → N₁.carrier}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁} {reversed : Bool}
    {T T' : SurfaceTriangulation reversed S p₁}
    {τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices}
    (hτ : SurfaceTriangulation.IsCircleMap T T' τ)
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge} {L : ℕ}
    {w : Fin 3 → Fin (L + 1) → Fin T.triangulation.numVertices}
    (hcov : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ →
      (∃ l, ∃ a : Fin L,
        ({d.1.1, d.1.2} : Finset _) = {w l a.castSucc, w l a.succ}) ∨
      T.OnCircles {d.1.1, d.1.2})
    {Rm κ : Type} [Finite Rm] {Sh : BandShape C Rm κ} {Y : ι₁ → Center C} {idx : κ → ι₁}
    {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hj : ∀ b, (j b).edge ∈ Γ) {Γ' :
      Set T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hf : IsFullSpine T'.closure.toMap (range Sum.inl) Γ')
    {j' : Rm → T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h' : IsBandIn Sh T'.closure.toMap T'.closure.orientation T'.closure.base
      (T'.closure.colours Y) Γ' j' fun i => Sum.inr (idx i))
    (hj' : ∀ b, (j' b).1 = (τ (j b).1.1, τ (j b).1.2))
    (d : T'.triangulation.complex.toPreAbstractSimplicialComplex.Dart) (hd : d.edge ∈ Γ') :
    (∃ l, ∃ a : Fin L,
        ({d.1.1, d.1.2} : Finset _) = {τ (w l a.castSucc), τ (w l a.succ)}) ∨
      T'.OnCircles {d.1.1, d.1.2} := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, ({d.1.1, d.1.2} : Finset _) =
      ({(j b).1.1, (j b).1.2} : Finset (Fin T.triangulation.numVertices)).image τ := by
    rcases exists_rim_label (ρ := id) hf h' (fun b => hj' b) hd with ⟨b, hb⟩ | ⟨b, hb⟩
    all_goals
      refine ⟨b, ?_⟩
      simp only [id, Prod.mk.injEq] at hb
      rw [Finset.image_insert, Finset.image_singleton, ← hb.1, ← hb.2]
    exact Finset.pair_comm _ _
  rcases hcov _ (hj b) with ⟨l, a, e⟩ | e
  · exact Or.inl ⟨l, a, by rw [hb, e, Finset.image_insert, Finset.image_singleton]⟩
  · exact Or.inr (hb ▸ hτ.onCircles_image e)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  {Y : ι → Center C}
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {m : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ιm : BordismB.carrier m → ℂ} {ιC : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ}
  {ιL : BordismB.carrier (leftTree m) → ℂ} {ιR : BordismB.carrier (rightTree m) → ℂ}
  {P : CollarDiffeo (leftTree m) (BordismB.readIn (rightTree m)
    (Tight.sumAssoc (CobBicat.of circle) (CobBicat.of circle) (CobBicat.of circle)))}
  {p : ι → (circle.sum ((circle.sum circle).sum circle).reverse).carrier}
  {S₀ : BordismB (ClosedOrientedManifold.empty 1)
    (circle.sum ((circle.sum circle).sum circle).reverse)}
  {W₁ : TwoBordism S₀ (seamedLeft m).bendIn} {W : TwoBordism S₀ (seamedRight m).bendIn}
  {T₀ : SurfaceTriangulation false S₀ p} {N : ℕ}
  {RmL RmR κL κR : Type} [Finite RmL] [Finite RmR] [Fintype κL] [Fintype κR] [Nonempty κL]
  [Nonempty κR]

open Classical in
/-- **The rows of the seamed trees.**  On the left the rim leaves the outer circle `oL`, runs along
`APL` and `AQL` round the first hole, back to the branch, along `RL` round the second, back to the
start and along `QL` round the third.  On the right it runs along `PR` round the first hole and
back, along `APR` and `AQR` round the second and from the branch along `RR` round the third. -/
theorem exists_rows_of_seamed_trees [Nonempty ι] [T2Space (seamedLeft m).carrier]
    [PreconnectedSpace (seamedLeft m).carrier] [T2Space (seamedRight m).carrier]
    [PreconnectedSpace (seamedRight m).carrier] (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    (hM : IsTreeModels m ιm ιC ιL ιR) {F : ℂ → ℂ} (hF : ∀ z, F (conj z) = conj (F z))
    (hP : ∀ z, ιR (P z) = F (ιL z))
    (hW : TwoBordism.Class.mk W = TwoBordism.Class.vcomp (TwoBordism.Class.mk W₁)
      (TwoBordism.Class.ofDiffeo (Pieces.bendInDiffeo (regroupSeamed P))))
    {TL : SurfaceTriangulation false (seamedLeft m).bendIn p}
    {TR : SurfaceTriangulation false (seamedRight m).bendIn p}
    (KL : CobordismTriangulation W₁ T₀ TL) (KR : CobordismTriangulation W T₀ TR)
    {φ : Fin TL.triangulation.numVertices → Fin TR.triangulation.numVertices}
    (hφ : SurfaceTriangulation.IsCircleMap TL TR φ) (hN : 2 ≤ N)
    -- the paths
    {v : Fin 3 → Fin (N + N + 1 + 1) → Fin TL.triangulation.numVertices}
    {w : Fin 3 → Fin (N + N + 1 + 1) → Fin TR.triangulation.numVertices}
    (hv : ∀ l, Function.Injective (v l)) (hw : ∀ l, Function.Injective (w l))
    {α : Fin 3 → ℝ → (seamedLeft m).carrier} {β : Fin 3 → ℝ → (seamedRight m).carrier}
    (hαv : ∀ l,
      IsPathCurve (L := TL.triangulation.complex) TL.triangulation.toHomeomorph (v l) (α l))
    (hβw : ∀ l,
      IsPathCurve (L := TR.triangulation.complex) TR.triangulation.toHomeomorph (w l) (β l))
    (hα : ∀ l, IsLowerArc (ιL ∘ seamedLeftMap m) leftCentres (fun _ => 1 / 144)
      ((seamedLeft m).outCollar (halfLineMk 0, (1 : Circle))) (leftMark m l) (α l))
    (hβ : ∀ l, IsLowerArc (ιR ∘ seamedRightMap m) rightCentres (fun _ => 1 / 144)
      ((seamedRight m).outCollar (halfLineMk 0, (1 : Circle))) (rightMark m l) (β l))
    (hmarkL : ∀ l, (ιL ∘ seamedLeftMap m) (leftMark m l) = ((leftCentres l + 1 / 144 : ℝ) : ℂ) ∧
      leftMark m l ∈ rimPoints (ιL ∘ seamedLeftMap m) leftCentres fun _ => 1 / 144)
    (hmarkR : ∀ l, (ιR ∘ seamedRightMap m) (rightMark m l) =
        ((rightCentres l + 1 / 144 : ℝ) : ℂ) ∧
      rightMark m l ∈ rimPoints (ιR ∘ seamedRightMap m) rightCentres fun _ => 1 / 144)
    (hbranchL : ∀ l, l ≠ 0 → leftCentres l + 1 / 144 ∈ Ioo (leftCentres 0 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (α l) (Icc 0 t) (α 0 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, α l s ∉ α 0 '' Icc 0 1)
    (hbranchR : ∀ l, l ≠ 1 → l ≠ 0 → rightCentres l + 1 / 144 ∈ Ioo (rightCentres 1 + 1 / 144) 1 ∧
      ∃ t ∈ Ico (0 : ℝ) 1, MapsTo (β l) (Icc 0 t) (β 1 '' Icc 0 1) ∧
        ∀ s ∈ Ioo t 1, β l s ∉ β 1 '' Icc 0 1)
    (hapartL : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hapartR : ∀ i j, i ≠ j → i = 0 ∨ j = 0 →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t)
    (hv₁ : ∀ c : Fin (N + N), v 1 c.castSucc.succ ∉ range (v 2))
    (hw₀ : ∀ c : Fin (N + N), w 0 c.castSucc.succ ∉ range (w 2)) (hw₀' : w 0 0 = w 2 0)
    (hshared : ∀ c : Fin (N + N + 1 + 1), (c : ℕ) ≤ N + 1 → w 1 c = w 2 c)
    (hw₁ : ∀ c : Fin (N + N), N + 1 ≤ (c : ℕ) → w 1 c.castSucc.succ ∉ range (w 2))
    (hupv : ∀ l (c : Fin (N + N + 1)),
      v l c.castSucc < v l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1)
    (hupw : ∀ l (c : Fin (N + N + 1)),
      w l c.castSucc < w l c.succ ↔ (c : ℕ) + 1 ≠ N ∧ (c : ℕ) + 1 ≠ N + N + 1)
    -- the spines
    {ΓL : Set TL.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfullL : IsFullSpine TL.closure.toMap (range Sum.inl) ΓL)
    (hsL : IsSphereSpine TL.closure.toMap (range Sum.inl) ΓL)
    (hveL : ∀ l (a : Fin (N + N + 1)),
      ∃ d : TL.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ ΓL ∧ d.1 = (v l a.castSucc, v l a.succ))
    (hcovL : ∀ d : TL.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ ΓL →
      (∃ l, ∃ a : Fin (N + N + 1),
        ({d.1.1, d.1.2} : Finset _) = {v l a.castSucc, v l a.succ}) ∨
      TL.OnCircles {d.1.1, d.1.2})
    {ΓR : Set TR.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfullR : IsFullSpine TR.closure.toMap (range Sum.inl) ΓR)
    (hsR : IsSphereSpine TR.closure.toMap (range Sum.inl) ΓR)
    (hveR : ∀ l (a : Fin (N + N + 1)),
      ∃ d : TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ ΓR ∧ d.1 = (w l a.castSucc, w l a.succ))
    (hcovR : ∀ d : TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ ΓR →
      (∃ l, ∃ a : Fin (N + N + 1),
        ({d.1.1, d.1.2} : Finset _) = {w l a.castSucc, w l a.succ}) ∨
      TR.OnCircles {d.1.1, d.1.2})
    -- the bands
    {ShL : BandShape C RmL κL} {idxL : κL → ι}
    {jL : RmL → TL.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hL : IsBandIn ShL TL.closure.toMap TL.closure.orientation TL.closure.base
      (TL.closure.colours Y)
      ΓL jL fun i => Sum.inr (idxL i))
    (hcutL : hL.cutRim.IsCutSphere k C TL.closure.orientation TL.closure.base)
    {pairL : RmL → RmL} {bL : RmL}
    {oL c₁L c₂L c₃L APL AQL RL QL : List RmL} {csL : List κL}
    (hrimL : IsSubdividedRim ShL pairL bL
      ((leaf nil).append (spike (spike (leaf nil) (spike (leaf nil) nil)) (spike (leaf nil) nil)))
      [APL, AQL, RL, QL] csL
      [oL, APL, AQL, c₁L, (AQL.map pairL).reverse, RL, c₂L, (RL.map pairL).reverse,
        (APL.map pairL).reverse, QL, c₃L, (QL.map pairL).reverse])
    (hcircL : [oL, c₁L, c₂L, c₃L] = csL.map fun i => (ShL.side i).reverse)
    (hpL : ∀ b, pairL b ≠ b → TL.closure.toMap.flip (jL b) = jL (pairL b))
    (hpL' : ∀ b, pairL b = b →
      TL.closure.colours Y (TL.closure.toMap.face (TL.closure.toMap.flip (jL b))) ≠ none)
    (hv₀L : (APL ++ AQL).map (fun b => (jL b).1) = pairs (List.ofFn (v 0)))
    (hv₁L : (APL ++ RL).map (fun b => (jL b).1) = pairs (List.ofFn (v 1)))
    (hv₂L : QL.map (fun b => (jL b).1) = pairs (List.ofFn (v 2)))
    (hlongL : APL.tail ≠ []) (hQL : AQL.tail ≠ [])
    {ShR : BandShape C RmR κR} {idxR : κR → ι}
    {jR : RmR → TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hR : IsBandIn ShR TR.closure.toMap TR.closure.orientation TR.closure.base
      (TR.closure.colours Y)
      ΓR jR fun i => Sum.inr (idxR i))
    (hcutR : hR.cutRim.IsCutSphere k C TR.closure.orientation TR.closure.base)
    {pairR : RmR → RmR} {bR : RmR}
    {oR c₁R c₂R c₃R PR APR AQR RR : List RmR} {csR : List κR}
    (hrimR : IsSubdividedRim ShR pairR bR
      ((leaf (spike (leaf nil) nil)).append (spike (spike (leaf nil) (spike (leaf nil) nil)) nil))
      [PR, APR, AQR, RR] csR
      [oR, PR, c₁R, (PR.map pairR).reverse, APR, AQR, c₂R, (AQR.map pairR).reverse, RR, c₃R,
        (RR.map pairR).reverse, (APR.map pairR).reverse])
    (hcircR : [oR, c₁R, c₂R, c₃R] = csR.map fun i => (ShR.side i).reverse)
    (hpR : ∀ b, pairR b ≠ b → TR.closure.toMap.flip (jR b) = jR (pairR b))
    (hpR' : ∀ b, pairR b = b →
      TR.closure.colours Y (TR.closure.toMap.face (TR.closure.toMap.flip (jR b))) ≠ none)
    (hw₀R : PR.map (fun b => (jR b).1) = pairs (List.ofFn (w 0)))
    (hw₁R : (APR ++ AQR).map (fun b => (jR b).1) = pairs (List.ofFn (w 1)))
    (hw₂R : (APR ++ RR).map (fun b => (jR b).1) = pairs (List.ofFn (w 2)))
    (hlongR : APR.tail ≠ []) (hQR : AQR.tail ≠ [])
    -- the circles
    (hcircles : [oR, c₁R, c₂R, c₃R].map (·.map fun b => (jR b).1) =
      [oL, c₁L, c₂L, c₃L].map (·.map fun b => (φ (jL b).1.1, φ (jL b).1.2)))
    (hcs : csR.map idxR = csL.map idxL)
    {x : T₀.closure.space k Y}
    (hx : x ∈ LinearMap.range (T₀.closure.projector k Y ⟨r.1, r.2.1⟩)) :
    ∃ (σ₁ τ₁ : RmL → RmL) (d₁ : RmL → κL) (l₁ : List RmL),
      l₁ = ((csL.map fun i => (ShL.side i).reverse).map fun A => A.tail.reverse).flatten ++
        ([AQL, APL, RL, QL].map fun A => A.tail.reverse).flatten ∧
      IsTreePathShape { ShL with sign := rimSign pairL [APL, AQL, RL, QL] } pairL l₁ bL
        ((leaf nil).append (spike (spike (leaf nil) (spike (leaf nil) nil)) (spike (leaf nil) nil)))
        σ₁ τ₁ d₁ ∧
      (((leaf nil).append (spike (spike (leaf nil) (spike (leaf nil) nil))
        (spike (leaf nil) nil))).leaves σ₁ bL).map d₁ = csL ∧
    ∃ (σ₂ τ₂ : RmR → RmR) (d₂ : RmR → κR) (l₂ : List RmR),
      l₂ = ((csR.map fun i => (ShR.side i).reverse).map fun A => A.tail.reverse).flatten ++
        ([AQR, PR, APR, RR].map fun A => A.tail.reverse).flatten ∧
      IsTreePathShape { ShR with sign := rimSign pairR [PR, APR, AQR, RR] } pairR l₂ bR
        ((leaf (spike (leaf nil) nil)).append (spike (spike (leaf nil) (spike (leaf nil) nil)) nil))
        σ₂ τ₂ d₂ ∧
      (((leaf (spike (leaf nil) nil)).append
        (spike (spike (leaf nil) (spike (leaf nil) nil)) nil)).leaves σ₂ bR).map d₂ = csR ∧
      let z₁ := fun b => treeColour (leftDualColours (fun i => some (ShL.colour i)) (d₁ b))
      let z₂ := fun b => treeColour (leftDualColours (fun i => some (ShR.colour i)) (d₂ b))
      let T₁ := (leaf nil).append
        (spike (spike (leaf nil) (spike (leaf nil) nil)) (spike (leaf nil) nil))
      let T₂ := (leaf (spike (leaf nil) nil)).append
        (spike (spike (leaf nil) (spike (leaf nil) nil)) nil)
      ∃ (f₁ : 𝟙_ C ⟶ (T₁.block σ₁ z₁ bL).1) (f₂ : 𝟙_ C ⟶ (T₂.block σ₂ z₂ bR).1)
        (e : (T₁.leaves σ₁ bL).map z₁ = (T₂.leaves σ₂ bR).map z₂),
        IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ ShL pairL bL (rimSign pairL [APL, AQL, RL, QL]) l₁ T₁
            (fun g θ => ((hL.bandFunctional hcutL g θ r.1 D.1⁻¹).comp
              (KL.relative.map k Y r D)) x) _ f₁ ∧
          IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ ShR pairR bR (rimSign pairR [PR, APR, AQR, RR]) l₂ T₂
            (fun g θ => ((hR.bandFunctional hcutR g θ r.1 D.1⁻¹).comp
              (KR.relative.map k Y r D)) x) _ f₂ ∧
          D.1⁻¹ ^ AQL.tail.length • (f₁ ≫ ((flatIso σ₁ z₁ T₁ bL).hom ≫
              eqToHom (congrArg (listObj id) e)).f) =
            D.1⁻¹ ^ AQR.tail.length • (f₂ ≫ (flatIso σ₂ z₂ T₂ bR).hom.f) := by
  classical
  have : PreconnectedSpace (seamedLeft m).bendIn.carrier :=
    inferInstanceAs (PreconnectedSpace (seamedLeft m).carrier)
  have : PreconnectedSpace (seamedRight m).bendIn.carrier :=
    inferInstanceAs (PreconnectedSpace (seamedRight m).carrier)
  have : T2Space (seamedLeft m).bendIn.carrier :=
    inferInstanceAs (T2Space (seamedLeft m).carrier)
  have : T2Space (seamedRight m).bendIn.carrier :=
    inferInstanceAs (T2Space (seamedRight m).carrier)
  -- the labels
  obtain ⟨hstart, hlast, ρR, z, hρR, hkeep, hpath, hz₀, hcircR', ⟨hz, hzw, hzR, hzRw⟩, hord⟩ :=
    exists_seamed_labels hM hN hφ hv hw hαv hβw hα hβ hv₁ hw₀ hw₀' hshared hw₁ hupv hupw
  let ρL : Fin TL.triangulation.numVertices → ℕ := Fin.val
  have hρL : StrictMono ρL := Fin.val_strictMono
  have hendsL : ∀ l, TL.OnCircles {v l 0} ∧ TL.OnCircles {v l (Fin.last _)} := fun l => by
    have key := fun c => (hα l).onCircles_iff (S := (seamedLeft m).bendIn)
      (rimPoints_seamedLeft_eq hM)
      (mem_rimPoints_of_eq_one (outCollar_zero_of_isAxialModel (isAxialModel_seamedLeft hM) 1))
      (hmarkL l).2 (hαv l) c
    exact ⟨(key _).2 (Or.inl rfl), (key _).2 (Or.inr rfl)⟩
  have hends : ∀ l, ρR (w l 0) = (v l 0 : ℕ) ∧
      ρR (w l (Fin.last _)) = (v l (Fin.last _) : ℕ) := fun l => by
    rw [← hstart, ← hlast]
    exact ⟨hkeep _ (hendsL l).1, hkeep _ (hendsL l).2⟩
  -- the spines and bands by labels
  let ΓVL := (fun e : TL.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge =>
    (ρL e.1.1, ρL e.1.2)) '' ΓL
  let ΓVR := (fun e : TR.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge =>
    (ρR e.1.1, ρR e.1.2)) '' ΓR
  let jVL := fun b => (ρL (jL b).1.1, ρL (jL b).1.2)
  let jVR := fun b => (ρR (jR b).1.1, ρR (jR b).1.2)
  let FL : (∀ lam q, 𝟙_ C ⟶ ShL.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ ShL.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k) :=
    fun g θ => (hL.bandFunctional hcutL g θ r.1 D.1⁻¹).comp (KL.relative.map k Y r D)
  let FR : (∀ lam q, 𝟙_ C ⟶ ShR.rootObj lam q) →
      (∀ lam i, (𝟙_ C ⟶ ShR.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k) :=
    fun g θ => (hR.bandFunctional hcutR g θ r.1 D.1⁻¹).comp (KR.relative.map k Y r D)
  have hΓL : labelledEdges TL.triangulation.complex.toPreAbstractSimplicialComplex ρL ΓVL = ΓL :=
    labelledEdges_image_eq hρL.injective ΓL
  have hΓR : labelledEdges TR.triangulation.complex.toPreAbstractSimplicialComplex ρR ΓVR = ΓR :=
    labelledEdges_image_eq hρR ΓR
  have hvL : HasBandValue W₁ T₀ Y r D ShL idxL ΓVL jVL FL TL ρL :=
    hL.hasBandValue Y r D hD hρL.injective KL hcutL
  have hvR : HasBandValue W T₀ Y r D ShR idxR ΓVR jVR FR TR ρR :=
    hR.hasBandValue Y r D hD hρR KR hcutR
  -- the left slide
  obtain ⟨U₁, _, _, π₁, w₁, -, hturn₁, ⟨hpairs₁, E₁, hd₁, hπ₁, hE₁⟩, hchord₁⟩ :=
    exists_slidBand_seamedLeft hD hT₀ hM (ΓV := ΓVL) hρL (hΓL.symm ▸ hfullL) (hΓL.symm ▸ hsL)
      (fun e he => hΓL.symm ▸ labels_onSpine TL.closure he) hv (hΓL.symm ▸ hveL) (hΓL.symm ▸ hcovL)
      hαv
      hα hmarkL hbranchL (n := N + N) (z := z) (by omega) hz hzw hvL
  have hQL' : AQL ≠ [] := fun e => hQL (by rw [e]; rfl)
  have hQR' : AQR ≠ [] := fun e => hQR (by rw [e]; rfl)
  have hvertsL : ((APL ++ AQL).map jL).map TL.closure.toMap.vert ++
      [TL.closure.toMap.vert (TL.closure.toMap.flip (jL (AQL.getLast hQL')))] =
        List.ofFn (v 0) := by
    have := map_vert_of_val (j := jL) (A := APL ++ AQL) (by simp [hQL']) hv₀L
    rw [List.getLast_append_of_ne_nil _ hQL'] at this
    exact this
  have hfixL := fun {A : List RmL} (hA : A ∈ [oL, c₁L, c₂L, c₃L]) {b : RmL} =>
    pair_of_mem_circles hrimL hcircL hA (b := b)
  have hfixR := fun {A : List RmR} (hA : A ∈ [oR, c₁R, c₂R, c₃R]) {b : RmR} =>
    pair_of_mem_circles hrimR hcircR hA (b := b)
  obtain ⟨TL', ρL', ΓL', vL', vcL, βL, IL, hρL', hKL', hrangeL, hfullL', hsL', -, hsameL, hvL',
    hαvL', hvcL, hβL', hIL, hβlL, hαlL, hoffL, hstarL⟩ :=
    exists_slid_star_values (Y := Y) (r := r) (D := D) (pair := pairL) (b₀ := bL)
      (q := leaf nil) (a := leaf nil) (r₀ := spike (leaf nil) nil) (c := spike (leaf nil) nil)
      (Wq := [oL]) (Wa := [c₁L]) (Wr := [RL, c₂L, (RL.map pairL).reverse])
      (Wc := [QL, c₃L, (QL.map pairL).reverse]) (aq := []) (aa := []) (ar := [RL]) (ac := [QL])
      (Cq := [oL]) (Ca := [c₁L]) (Cr := [c₂L]) (Cc := [c₃L]) (AP := APL) (AQ := AQL) (cs := csL)
      hD hρL hv (by omega) hturn₁ hpairs₁ hd₁ hπ₁ hE₁ (hΓL.symm ▸ hsL)
      (fun e he => hΓL.symm ▸ he) (hΓL.symm ▸ hL) (fun _ => rfl) hpL hpL'
      (by simp [len]) (by simp [len]) (by simp [len]) (.leaf .nil) (.leaf .nil)
      (.spike (.leaf .nil) .nil) (.spike (.leaf .nil) .nil) hcircL hrimL
      (fun b hb => hfixL (A := c₁L) (by simp) (by simpa using hb)) hlongL hQL hQL' hvertsL hchord₁
  -- the renumbered right tree and its slide
  have : Nonempty RmR := ⟨bR⟩
  obtain ⟨TR', τ, hτ, hρR', hvR', hfullR', hsR', hwτ, hβwτ, U₂, _, _, π₂, w₂, -, hturn₂,
    ⟨hpairs₂, E₂, hd₂, hπ₂, hE₂⟩, hchord₂⟩ :=
    exists_slidBand_renumbered hD hT₀ hM (ΓV := ΓVR) (n := N + N)
      (z := fun c : Fin (N + N) => (v 1 c.castSucc.succ : ℕ)) hρR hcircR' (hΓR.symm ▸ hfullR)
      (hΓR.symm ▸ hsR) (fun e he => hΓR.symm ▸ labels_onSpine TR.closure he) hw (hΓR.symm ▸ hveR)
      (hΓR.symm ▸ hcovR) hβw hord hβ hmarkR hbranchR
      (hapartR 0 1 (by decide) (Or.inl rfl)) (by omega) hzR hzRw hvR
  let ρ' : Fin TR'.triangulation.numVertices → ℕ := ρR ∘ τ.symm
  have hρτ : ∀ a, ρ' (τ a) = ρR a := fun a => congrArg ρR (τ.symm_apply_apply a)
  obtain ⟨j', hj'band, -, hj', ⟨KR'⟩, -⟩ := id hvR'
  obtain ⟨hqR, hqR'⟩ := pairing_of_labels hρR hρR'.injective (hΓR.symm ▸ hR) (fun _ => rfl)
    hj'band hj' hpR hpR'
  have hjτ : ∀ b, (j' b).1 = (τ (jR b).1.1, τ (jR b).1.2) := fun b => by
    have e := hj' b
    simp only [jVR, Prod.mk.injEq] at e
    exact Prod.ext (hρR'.injective (e.1.trans (hρτ _).symm))
      (hρR'.injective (e.2.trans (hρτ _).symm))
  have hvalτ : ∀ {A : List RmR} {q : Fin (N + N + 1 + 1) → Fin TR.triangulation.numVertices},
      A.map (fun b => (jR b).1) = pairs (List.ofFn q) →
      A.map (fun b => (j' b).1) = pairs (List.ofFn (τ ∘ q)) := fun {A q} h => by
    rw [← List.map_ofFn, pairs_map, ← h, List.map_map]
    exact List.map_congr_left fun b _ => hjτ b
  have hvertsR : ((APR ++ AQR).map j').map TR'.closure.toMap.vert ++
      [TR'.closure.toMap.vert (TR'.closure.toMap.flip (j' (AQR.getLast hQR')))] =
        List.ofFn (τ ∘ w 1) := by
    have := map_vert_of_val (j := j') (A := APR ++ AQR) (by simp [hQR']) (hvalτ hw₁R)
    rw [List.getLast_append_of_ne_nil _ hQR'] at this
    exact this
  have hedgeR : ∀ e ∈ ΓVR, ∃ y ∈ labelledEdges
      TR'.triangulation.complex.toPreAbstractSimplicialComplex ρ' ΓVR,
      (ρ' y.1.1, ρ' y.1.2) = e := by
    rintro _ ⟨y, hy, rfl⟩
    let d : TR.triangulation.complex.toPreAbstractSimplicialComplex.Dart := ⟨y.1, y.2.1.ne, y.2.2⟩
    have hd : d.edge = y := Subtype.ext (congrArg Subtype.val (dif_pos y.2.1 : d.edge = _))
    have hlt : ρR y.1.1 < ρR y.1.2 := lt_of_ordered hord hcovR hy
    rcases exists_rim_label hfullR hR (fun _ => rfl) (hd.symm ▸ hy : d.edge ∈ ΓR) with
      ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      refine ⟨(j' b).edge, hj'band.cutRim.edge_rim b, edge_labels hρR' hlt ?_⟩
    · exact Or.inl ((hj' b).trans hb)
    · exact Or.inr ((congrArg Prod.swap (hj' b)).trans (congrArg Prod.swap hb))
  obtain ⟨TR₂, ρ₂, ΓR₂, wR', vcR, β₂, IR, hρ₂, hKR₂, hrangeR, hfullR₂, hsR₂, hcovR₂, hsameR,
    hwR', hβwR', hvcR, hβ₂, hIR, hβlR, hαlR, hoffR, hstarR⟩ :=
    exists_slid_star_values (Y := Y) (r := r) (D := D) (pair := pairR) (b₀ := bR) (j := j')
      (q := leaf (spike (leaf nil) nil)) (a := leaf nil) (r₀ := spike (leaf nil) nil) (c := nil)
      (Wq := [oR, PR, c₁R, (PR.map pairR).reverse]) (Wa := [c₂R])
      (Wr := [RR, c₃R, (RR.map pairR).reverse]) (Wc := []) (aq := [PR]) (aa := []) (ar := [RR])
      (ac := []) (Cq := [oR, c₁R]) (Ca := [c₂R]) (Cr := [c₃R]) (Cc := []) (AP := APR) (AQ := AQR)
      (cs := csR) hD hρR' hwτ (by omega) hturn₂ hpairs₂ hd₂ hπ₂ hE₂ hsR' hedgeR hj'band hj'
      hqR hqR' (by simp [len]) (by simp [len]) (by simp [len])
      (.leaf (.spike (.leaf .nil) .nil)) (.leaf .nil) (.spike (.leaf .nil) .nil) .nil hcircR hrimR
      (fun b hb => hfixR (A := c₂R) (by simp) (by simpa using hb)) hlongR hQR hQR' hvertsR hchord₂
  -- the labels of the circles and arcs
  have hfixlab : ∀ b, pairL b = b → ρR (φ (jL b).1.1) = ρL (jL b).1.1 ∧
      ρR (φ (jL b).1.2) = ρL (jL b).1.2 := fun b hb =>
    have h := onCircles_of_colour (hpL' b hb)
    ⟨hkeep _ h.1, hkeep _ h.2⟩
  have hcirc : ∀ {A : List RmR} {B : List RmL}, (∀ b ∈ B, pairL b = b) →
      A.map (fun b => (jR b).1) = B.map (fun b => (φ (jL b).1.1, φ (jL b).1.2)) →
      A.map jVR = B.map jVL := fun {A B} hB h => by
    have e := congrArg (List.map fun x => (ρR x.1, ρR x.2)) h
    rw [List.map_map, List.map_map] at e
    exact e.trans (List.map_congr_left fun b hb =>
      Prod.ext (hfixlab b (hB b hb)).1 (hfixlab b (hB b hb)).2)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcircles
  obtain ⟨h₀c, h₁c, h₂c, h₃c⟩ := hcircles
  have ho := hcirc (fun b hb => hfixL (A := oL) (by simp) hb) h₀c
  have hc₁ := hcirc (fun b hb => hfixL (A := c₁L) (by simp) hb) h₁c
  have hc₂ := hcirc (fun b hb => hfixL (A := c₂L) (by simp) hb) h₂c
  have hc₃ := hcirc (fun b hb => hfixL (A := c₃L) (by simp) hb) h₃c
  -- the words
  let zcL : List ℕ := ρL (v 0 0) :: List.ofFn z ++ [ρL (v 0 (Fin.last _))]
  let zcR : List ℕ := ρ' ((τ ∘ w 1) 0) :: List.ofFn (fun c : Fin (N + N) =>
    (v 1 c.castSucc.succ : ℕ)) ++ [ρ' ((τ ∘ w 1) (Fin.last _))]
  have hzL : PR.map jVR = pairs zcL := by
    refine (map_labels hw₀R ρR).trans (congrArg pairs ?_)
    rw [← ofFn_ends (ρR ∘ w 0) (z := z) hz₀]
    simp [zcL, ρL, hends]
  have hzR' : pairs zcR = APL.map jVL ++ RL.map jVL := by
    rw [← List.map_append]
    refine (congrArg pairs ?_).trans (map_labels hv₁L ρL).symm
    rw [← ofFn_ends (ρL ∘ v 1) (z := fun c : Fin (N + N) => (v 1 c.castSucc.succ : ℕ))
      (fun c => rfl)]
    simp [zcR, ρL, hρτ, hends]
  have hQ : APR.map jVR ++ RR.map jVR = QL.map jVL := by
    rw [← List.map_append]
    refine (map_labels hw₂R ρR).trans (Eq.trans ?_ (map_labels hv₂L ρL).symm)
    exact congrArg (fun f => pairs (List.ofFn f)) (funext hpath)
  obtain ⟨hwords, hwarcs⟩ := crossed_words (o := oL) (c₁ := c₁L) (c₂ := c₂L) (c₃ := c₃L)
    (o' := oR) (c₁' := c₁R) (c₂' := c₂R) (c₃' := c₃R) (p := pairL) (p' := pairR) (P' := APL)
    (R := RL) (Q := QL) (W' := PR) (P'' := APR) (R' := RR) (g := jVL) (g' := jVR)
    (fun A hA => back_labels hrimL (fun b hb => by simp only [jVL]; rw [← hpL b hb]; rfl)
      ((((List.Sublist.refl _).cons _).cons_cons _).subset hA))
    (fun A hA => back_labels hrimR (fun b hb => by simp only [jVR]; rw [← hpR b hb]; rfl)
      (((((List.Sublist.refl _).cons _).cons_cons _).cons_cons _).subset hA))
    ho hc₁ hc₂ hc₃ hzL hzR' hQ
  have hlen : zcR.length - 2 = zcL.length - 2 := by simp [zcL, zcR]
  -- the first sides of the discs
  have hbase : ∀ i, (ρ₂ (TR₂.closure.base.1 (Sum.inr i)).1.1,
      ρ₂ (TR₂.closure.base.1 (Sum.inr i)).1.2) =
      (ρL' (TL'.closure.base.1 (Sum.inr i)).1.1, ρL' (TL'.closure.base.1 (Sum.inr i)).1.2) := by
    intro i
    obtain ⟨KL₂⟩ := hKL'
    obtain ⟨KR₂⟩ := hKR₂
    rw [base_labels_of_rim KR' KR₂ hsameR (base_mem hsR' hpairs₂) hj'band hj' hrimR
        (fun b _ _ => hrangeR b) i,
      base_labels_of_isCircleMap KR KR' hτ (fun a _ => hρτ a) i,
      base_labels_of_isCircleMap KL KR hφ hkeep i,
      base_labels_of_rim KL KL₂ hsameL (base_mem hsL (hpairs₁.trans hΓL)) hL (fun _ => rfl) hrimL
        (fun b _ _ => hrangeL b) i]
  obtain ⟨σ₁, τ₁, d₁, l₁, el₁, hS₁, hlv₁, σ₂, τ₂, d₂, l₂, el₂, hS₂, hlv₂, f₁, f₂, e, hf₁, hf₂,
    key⟩ := exists_rows_of_slid_trees hD hρL' hρ₂ hfullL' hsL' hKL' hfullR₂ hsR₂ hKR₂ hstarL hstarR
    hwords (by simpa [zcL, zcR, ρ'] using hwarcs)
    hcs hbase (fun Sh ΓV jV F j₂ hΓl hΓr hΓV hband₂ hj₂ h => by
      refine hasBandValue_of_slid_trees Y r D hD hT₀ hM hF hP hW
        (TL := TL) (TR := TR') (ρL := ρL) (ρR := ρ') (φ := τ ∘ φ) (hφ.comp hτ)
        (fun i hi => (hρτ _).trans (hkeep i hi)) (v := v) (w := fun l => τ ∘ w l)
        (fun l => ⟨(hρτ _).trans (hends l).1, (hρτ _).trans (hends l).2⟩)
        (fun c => (hρτ _).trans (hpath c)) (zL := z)
        (zR := fun c : Fin (N + N) => (v 1 c.castSucc.succ : ℕ))
        (fun c => (hρτ _).trans (hz₀ c)) (fun c => rfl) hsL hsR' (hpairs₁.trans hΓL) hpairs₂
        (cover_renumbered hτ hcovR hR.cutRim.edge_rim hfullR' hj'band hjτ) (jR := j')
        (jVR := jVR) hj'band.cutRim.edge_rim hj' (Q := AQR.map jVR) (fun c => ?_)
        hmarkL hapartL hρL' hsameL hvL' hαvL' ⟨hvcL.2.1, hvcL.2.2.1, hvcL.2.2.2.1⟩ hβL' hIL hβlL
        hαlL hoffL (hΓl.symm ▸ hfullL') (hΓl.symm ▸ hsL') (fun e he => hΓl.symm ▸ hΓV e he)
        hmarkR hapartR hρ₂ hsameR hwR' hβwR' ⟨hvcR.2.1, hvcR.2.2.1, hvcR.2.2.2.1⟩ hβ₂ hIR hβlR
        hαlR hoffR (hΓr.symm ▸ hfullR₂) (hΓr.symm ▸ hsR₂) (fun x hx => hcovR₂ x (hΓr ▸ hx))
        hband₂ hj₂ h
      rcases shared_or_mem hw₁R hw₂R c with e | e
      · exact Or.inl ⟨congrArg τ e.1, congrArg τ e.2⟩
      · obtain ⟨b, hb, eb⟩ := List.mem_map.1 e
        refine Or.inr (Or.inl (List.mem_map.2 ⟨b, hb, ?_⟩))
        show (ρR (jR b).1.1, ρR (jR b).1.2) = _
        rw [eb]
        exact Prod.ext (hρτ _).symm (hρτ _).symm) hx
  refine ⟨σ₁, τ₁, d₁, l₁, el₁, hS₁, hlv₁, σ₂, τ₂, d₂, l₂, el₂, hS₂, hlv₂, f₁, f₂, e, hf₁, hf₂, ?_⟩
  rw [hlen, pow_add, pow_add, mul_smul, mul_smul] at key
  exact smul_right_injective _ (pow_ne_zero _ (inv_ne_zero hD)) key

end ShortProofs.TuraevViroExtended

end
