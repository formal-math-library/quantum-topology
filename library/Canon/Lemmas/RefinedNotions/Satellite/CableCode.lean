/-
Khovanov's homology of the cables of a framed link.
-/
import Canon.Lemmas.FoamCategories.Kirby.DirectedCable
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionSegments
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionTowers
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology
import Canon.Lemmas.RefinedNotions.Satellite.EmptyHom
import Canon.Lemmas.RefinedNotions.Satellite.WordCode

/-!
# The satellites of a framed link and Khovanov's homology of its cables

The satellite functor of a framed link with nothing off takes powers of the essential circle to the
Bar-Natan complex of a cable.  So its homology is Khovanov's homology of the diagram of the cable.

## Main definitions

* `RefinedNotions.cabledDiagram`, `RefinedNotions.cableCode`: the cable and its code.

## Main results

* `RefinedNotions.isPath_cabledDiagram`: the cable is a directed diagram.
* `RefinedNotions.nonempty_homology_satellite_bracket`: **the homology of satellites**.
-/

open CategoryTheory BarNatan FoamCat Diagram Diagram.Layered

namespace RefinedNotions

variable {r : ℕ}

/-! ### The cable as a diagram -/

/-- The cable of a diagram, its parallels alternately directed. -/
def cabledDiagram (ls : List (TangleLayer r)) (m : Fin r → ℕ) : List (TangleLayer r) :=
  (cabledLayers ls (segmentBase ls m)).flatten

/-- The parallels of a row of strands. -/
def cabledStrands (m : Fin r → ℕ) (w : List (TangleStrand r)) : List (TangleStrand r) :=
  directedStrands w (w.map fun x => cableBase m x.1)

/-- The cabled layers are a directed diagram between the parallels of the ends. -/
theorem isPath_flatten_cabledLayers (m : Fin r → ℕ) : ∀ (ls : List (TangleLayer r))
    (a b : List (TangleStrand r)) (μ : ℕ × ℕ → ℕ),
    (∀ j l, ls[j]? = some l → ∀ s σ, (layerSegments l 0)[s]? = some σ →
      μ (j, s) = cableBase m σ.strand.1) →
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (cabledStrands m a)
        (cabledLayers ls μ).flatten (cabledStrands m b)
  | [], a, b, μ, _, h => by
    obtain rfl : a = b := h
    rfl
  | l :: ls, a, b, μ, hμ, h => by
    obtain ⟨rfl, h⟩ := h
    have e : cabledLayers (l :: ls) μ =
        cabledLayer l (fun s => μ (0, s)) :: cabledLayers ls fun s => μ (s.1 + 1, s.2) := by
      rw [cabledLayers, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.zipWith_cons_cons, List.map_map]
      rfl
    have h₀ := hμ 0 l rfl
    have hl := isPath_cableLayer l 0 fun s => μ (0, s)
    rw [map_bottomSlots_eq (cableBase m) _ l 0 h₀, map_topSlots_eq (cableBase m) _ l 0 h₀] at hl
    rw [e, List.flatten_cons]
    exact isPath_append_layers hl (isPath_flatten_cabledLayers m ls _ b _
      (fun j l' hj => hμ (j + 1) l' hj) h)

/-- **The cable of a closed diagram is a closed directed diagram.** -/
theorem isPath_cabledDiagram {ls : List (TangleLayer r)} (m : Fin r → ℕ)
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls []) :
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] (cabledDiagram ls m) [] := by
  refine isPath_flatten_cabledLayers m ls [] [] _ (fun j l hl s σ hs => ?_) h
  have e : ((layerSegments l j)[s]?).map Segment.strand =
      ((layerSegments l 0)[s]?).map Segment.strand := by
    rw [← List.getElem?_map, ← List.getElem?_map, map_strand_layerSegments,
      map_strand_layerSegments]
  rw [hs] at e
  obtain ⟨τ, hτ, hστ⟩ := Option.map_eq_some_iff.1 e
  simp only [segmentBase, segmentAt, hl, Option.bind_some, hτ, Option.elim_some, hστ]

/-- The word of a closed diagram fits. -/
theorem fits_of_isPath : ∀ {ls : List (TangleLayer r)} {a b : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b →
      Fits a.length (ls.map PlanarPiece.ofLayer) ∧
        wordAfter a.length (ls.map PlanarPiece.ofLayer) = b.length
  | [], a, b, h => by
    obtain rfl : a = b := h
    exact ⟨trivial, rfl⟩
  | l :: ls, a, b, h => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨f, f'⟩ := fits_of_isPath h
    have key : (PlanarPiece.ofLayer l).place + (PlanarPiece.ofLayer l).ins ≤
          (l.dom TangleStrand.reverse PEmpty.elim).length ∧
        (PlanarPiece.ofLayer l).after (l.dom TangleStrand.reverse PEmpty.elim).length =
          (l.cod TangleStrand.reverse PEmpty.elim).length := by
      obtain ⟨p, f₀ | x | x | ⟨x, y, o⟩, q⟩ := l
      · exact f₀.elim
      all_goals
        simp only [PlanarPiece.ofLayer, PlanarPiece.place, PlanarPiece.ins, PlanarPiece.after,
          Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.length_append, List.length_cons,
          List.length_nil, and_true]
        omega
    rw [List.map_cons, Fits, wordAfter, key.2]
    exact ⟨⟨key.1, f⟩, f'⟩

/-- The code of the cable of a framed link. -/
def cableCode (T : FramedTangle r [] []) (m : Fin r → ℕ) : PD :=
  wordCode ((cabledDiagram T.layers m).map PlanarPiece.ofLayer)
    (fits_of_isPath (isPath_cabledDiagram m T.isPath)).1
    (fits_of_isPath (isPath_cabledDiagram m T.isPath)).2

/-! ### Its tower -/

/-- The members of a list, one after the other. -/
theorem flatMap_range_elim {α β : Type*} (S : List α) (f : α → List β) :
    ((List.range (S.length + 1)).flatMap fun j => (S[j]?).elim [] f) = S.flatMap f := by
  have e : ((List.range S.length).map fun j => (S[j]?).elim [] f) = S.map f :=
    List.ext_getElem (by simp) fun i h _ => by
      simp [List.getElem?_eq_getElem (show i < S.length by simpa using h)]
  rw [List.range_succ, List.flatMap_append, List.flatMap_def, e, ← List.flatMap_def]
  simp

/-- The word of a diagram cut into blocks. -/
theorem stagesWord_blockTower (D : List (List (TangleLayer r))) :
    stagesWord (blockTower D fun _ => []) = D.flatten.map PlanarPiece.ofLayer := by
  have h := flatMap_range_elim (D.map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer))
    TowerStage.word
  rw [stagesWord, blockTower, List.flatMap_assoc,
    ← List.length_map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer)]
  refine Eq.trans (List.flatMap_congr fun j _ => ?_) (h.trans ?_)
  · rw [List.flatMap_cons, List.nil_append]
    cases (D.map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer))[j]? <;> simp
  · rw [List.flatMap_map, List.map_flatten, ← List.flatMap_def]
    rfl

/-- The shifts of a diagram cut into blocks. -/
theorem stagesShift_blockTower (D : List (List (TangleLayer r))) :
    stagesHShift (blockTower D fun _ => []) = -crossingCount (-1) D.flatten ∧
      stagesQShift (blockTower D fun _ => []) =
        crossingCount 1 D.flatten - 2 * crossingCount (-1) D.flatten := by
  rw [stagesHShift, stagesQShift, blockTower,
    ← List.length_map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer)]
  exact ⟨(sum_map_flatMap_range _ _ _ fun j hj => if_neg hj).trans (sub_add_cancel _ _),
    (sum_map_flatMap_range _ _ _ fun j hj => if_neg hj).trans (sub_add_cancel _ _)⟩

/-! ### The homology of the satellites -/

noncomputable section

/-- Quantum shifts added to the stages of a tower keep its word. -/
theorem stages_mapIdx : ∀ (S : List TowerStage) (c : ℕ → ℤ),
    let S' := S.mapIdx fun p x => (x.1, x.2.1 + c p, x.2.2)
    stagesWord S' = stagesWord S ∧ stagesHShift S' = stagesHShift S ∧
      stagesQShift S' = stagesQShift S + ∑ p ∈ Finset.range S.length, c p
  | [], _ => by simp [stagesWord, stagesHShift, stagesQShift]
  | s :: S, c => by
    obtain ⟨h, h', h''⟩ := stages_mapIdx S fun p => c (p + 1)
    simp only [stagesHShift, stagesQShift] at h' h'' ⊢
    simp only [List.mapIdx_cons, stagesWord_cons, h, List.map_cons, List.sum_cons, h', h'',
      List.length_cons, Finset.sum_range_succ', true_and]
    ring

/-- A normalisation takes its degrees off the shifts of a tower. -/
theorem stages_normalizedTower (ν : Option (ℤ → ℤ × ℤ)) {S : List TowerStage} (hS : S ≠ []) :
    let w := stagesQShift S - stagesHShift S
    let d := ν.elim (w / 2, 3 * w / 2) fun ν => ν w
    stagesWord (normalizedTower ν S) = stagesWord S ∧
      stagesHShift (normalizedTower ν S) = stagesHShift S - d.1 ∧
      stagesQShift (normalizedTower ν S) = stagesQShift S - d.2 ∧
      (normalizedTower ν S).length = S.length := by
  intro w d
  have h : normalizedTower ν S = S.modifyHead (.addShift (-d.1) (-d.2)) := rfl
  rw [h]
  generalize d = d
  cases S with
  | nil => exact absurd rfl hS
  | cons s S =>
    simp only [List.modifyHead_cons, stagesWord_cons, stagesHShift, stagesQShift, List.map_cons,
      List.sum_cons, TowerStage.addShift, List.length_cons, true_and, and_true]
    constructor <;> ring

variable {u v : List Bool} {T : FramedTangle r u v}

/-- The tower of the cable has two stages for each layer and one more. -/
theorem length_cableTower (m : Fin r → ℕ) : (cableTower T m).length = 2 * T.layers.length + 1 := by
  have h : ∀ (S : List TowerStage) (x : ℕ → TowerStage), ((List.range (S.length + 1)).flatMap
      fun j => x j :: S[j]?.toList).length = 2 * S.length + 1 := fun S x => by
    rw [List.range_succ, List.flatMap_append, List.length_append, List.length_flatMap,
      List.map_congr_left (g := fun _ => 2) fun j hj => by
        simp [List.getElem?_eq_getElem (List.mem_range.1 hj)]]
    simp [mul_comm]
  have e : (cabledLayers T.layers (segmentBase T.layers m)).length = T.layers.length := by simp
  rw [cableTower, blockTower, ← e, ← List.length_map fun ls : List (TangleLayer r) =>
    TowerStage.balanced (ls.map PlanarPiece.ofLayer)]
  exact h _ _

/-- A marked point lies at a level of the diagram. -/
theorem point_le_length (M : TangleMarking T) (i : Fin r) : (M.point i).1 ≤ T.layers.length := by
  unfold TangleMarking.point
  cases h : (M.path i).head?.bind (segmentAt T.layers) with
  | none => exact Nat.zero_le _
  | some σ =>
    obtain ⟨s, -, hs⟩ := Option.bind_eq_some_iff.1 h
    have := segmentAt_ends hs
    simp only [Option.elim_some]
    omega

/-- **The tower of colours** has the word of the cable.  Its shifts are those of Khovanov's complex,
less the degrees of the normalisation and those of the colours. -/
theorem stages_colourTower (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ)
    (ν : Option (ℤ → ℤ × ℤ)) :
    let n : ℤ := crossingCount (-1) (cabledDiagram T.layers m)
    let p : ℤ := crossingCount 1 (cabledDiagram T.layers m)
    let d := ν.elim ((p - n) / 2, 3 * (p - n) / 2) fun ν => ν (p - n)
    stagesWord (M.colourTower t m ν) = (cabledDiagram T.layers m).map PlanarPiece.ofLayer ∧
      stagesHShift (M.colourTower t m ν) = -n - d.1 ∧
      stagesQShift (M.colourTower t m ν) = p - 2 * n - d.2 - ∑ i, t i := by
  intro n p d
  have hs : stagesHShift (cableTower T m) = -n ∧ stagesQShift (cableTower T m) = p - 2 * n :=
    stagesShift_blockTower _
  have hw : stagesWord (cableTower T m) = (cabledDiagram T.layers m).map PlanarPiece.ofLayer :=
    stagesWord_blockTower _
  have hl := length_cableTower (T := T) m
  obtain ⟨k₁, k₂, k₃, k₄⟩ := stages_normalizedTower ν (S := cableTower T m)
    (List.ne_nil_of_length_pos (by omega))
  rw [hs.1, hs.2, show p - 2 * n - -n = p - n by ring] at k₂ k₃
  obtain ⟨h₁, h₂, h₃⟩ := stages_mapIdx (normalizedTower ν (cableTower T m)) fun p =>
    ∑ i, if junctionPosition (M.point i).1 = p then -t i else 0
  refine ⟨h₁.trans (k₁.trans hw), h₂.trans k₂, h₃.trans ?_⟩
  rw [k₃, k₄, hl, Finset.sum_comm, sub_eq_add_neg (p - 2 * n - _), ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 _)]
  have := point_le_length M i
  unfold junctionPosition
  omega

/-- The satellite of a framed link coloured by shifted powers of the essential circle is the complex
of the word of the cable, with Khovanov's shifts less the degrees of the normalisation and of the
colours. -/
theorem nonempty_obj_powerTuple_iso {k : Type} [CommRing k] {T : FramedTangle r [] []}
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0} {ν : Option (ℤ → ℤ × ℤ)}
    (hΦ : IsSatelliteFunctor T Φ ν) (t : Fin r → ℤ) (m : Fin r → ℕ)
    (hw : wordAfter 0 ((cabledDiagram T.layers m).map PlanarPiece.ofLayer) = 0) :
    let n : ℤ := crossingCount (-1) (cabledDiagram T.layers m)
    let p : ℤ := crossingCount 1 (cabledDiagram T.layers m)
    let d := ν.elim ((p - n) / 2, 3 * (p - n) / 2) fun ν => ν (p - n)
    Nonempty (Φ.obj (powerTuple k t m) ≅ (tangleClass k 0).obj
      ((castTop hw (wordComplex k 0 ((cabledDiagram T.layers m).map PlanarPiece.ofLayer))).shift
        (-n - d.1) (p - 2 * n - d.2 - ∑ i, t i)).1) := by
  intro n p d
  obtain ⟨-, M, hM, e, -⟩ := hΦ
  obtain ⟨hS, hH, hQ⟩ := stages_colourTower M t m ν
  have key : ∀ (w : List PlanarPiece) (hw : wordAfter 0 w = 0) (H Q : ℤ),
      stagesWord (M.colourTower t m ν) = w → stagesHShift (M.colourTower t m ν) = H →
      stagesQShift (M.colourTower t m ν) = Q →
      Nonempty (towerObj k 0 (M.colourTower t m ν) (hM t m) ≅
        (tangleClass k 0).obj ((castTop hw (wordComplex k 0 w)).shift H Q).1) := by
    rintro _ hw _ _ rfl rfl rfl
    obtain ⟨f⟩ := nonempty_stagesIso (k := k) 0 (M.colourTower t m ν) (hM t m) hw
    exact ⟨HomotopyCategory.isoOfHomotopyEquiv f⟩
  obtain ⟨g⟩ := key _ hw _ _ hS hH hQ
  exact ⟨e t m ≪≫ g⟩

/-- **The homology of satellites is Khovanov's homology of cables**, over the rationals: in the
bidegree `(i, j)` it is that of the bracket of the cable in the height `i` and the degree `-j`, both
moved by its signed crossings, by the degrees of the normalisation and by those of the colours. -/
theorem nonempty_homology_satellite_bracket
    {T : FramedTangle r [] []} {Φ : (Fin r → ShiftedDottedTL ℚ) ⥤ TangleHomotopyCategory ℚ 0}
    {ν : Option (ℤ → ℤ × ℤ)} (hΦ : IsSatelliteFunctor T Φ ν) (t : Fin r → ℤ) (m : Fin r → ℕ)
    (i j : ℤ) :
    let n : ℤ := crossingCount (-1) (cabledDiagram T.layers m)
    let p : ℤ := crossingCount 1 (cabledDiagram T.layers m)
    let d := ν.elim ((p - n) / 2, 3 * (p - n) / 2) fun ν => ν (p - n)
    Nonempty ((tautologicalHomology ℚ).obj (Φ.obj (powerTuple ℚ t m)) (i, j) ≃ₗ[ℚ]
      KhovanovB.bracketHomology ℚ (cableCode T m) (i + d.1 + n)
        (-j + d.2 + ∑ i, t i - p + 2 * n)) := by
  intro n p d
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  have hc := fits_of_isPath (isPath_cabledDiagram m T.isPath)
  obtain ⟨e⟩ := nonempty_obj_powerTuple_iso hΦ t m hc.2
  let K := castTop hc.2 (wordComplex ℚ 0 ((cabledDiagram T.layers m).map PlanarPiece.ofLayer))
  let H := -n - d.1
  let Q := p - 2 * n - d.2 - ∑ i, t i
  obtain ⟨e₁⟩ := nonempty_emptyHom_linearEquiv_homology ℚ (K.shift H Q).1 i (-j)
  obtain ⟨e₂⟩ := ShiftedDotted.nonempty_homology_lift_tqftPart_shiftedComplex (R := ℚ)
    Q H (-j) K.1 i
  rw [show i + d.1 + n = i - H by simp only [H]; ring,
    show -j + d.2 + ∑ i, t i - p + 2 * n = -j - Q by simp only [Q]; ring]
  exact Nonempty.map (fun e₃ =>
    (((linearCoyoneda ℚ (TangleHomotopyCategory ℚ 0)).obj _).mapIso e).toLinearEquiv ≪≫ₗ
      e₁ ≪≫ₗ e₂.toLinearEquiv ≪≫ₗ e₃)
    (nonempty_homology_wordComplex _ hc.1 hc.2 (i - H) (-j - Q))

end

end RefinedNotions
