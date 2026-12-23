import Canon.Other.Proofs.Lemmas.Knot.Band.Shading
import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.MorseMoves

/-!
# A saddle move of planar diagrams gives a chain map of degree minus one

The circles of a state before and after a saddle are read on one set of points: the points of the
diagram with two more for the sides of the band. There the move is a saddle of partitions, and it
commutes with the edges of the cube since the squares of saddles commute.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

section Pullback

variable {E F : Type*} {π : E → F} {s s' : Setoid F} {a c : E}

theorem IsMerge.comap (h : IsMerge s s' (π a) (π c)) :
    IsMerge (Setoid.comap π s) (Setoid.comap π s') a c := by
  refine ⟨h.not_rel, Setoid.ext fun v w => ?_⟩
  show s' (π v) (π w) ↔ _
  rw [h.rel_iff, joinPair_apply]
  rfl

theorem IsSaddle.comap (h : IsSaddle s s' (π a) (π c)) :
    IsSaddle (Setoid.comap π s) (Setoid.comap π s') a c :=
  h.imp IsMerge.comap IsMerge.comap

/-- Labellings are pulled back along a surjection. -/
noncomputable def labellingComap (hπ : Function.Surjective π) (s : Setoid F) :
    Labelling s ≃ Labelling (Setoid.comap π s) where
  toFun l := ⟨l.1 ∘ π, fun _ _ h => l.2 _ _ h⟩
  invFun m := ⟨m.1 ∘ Function.surjInv hπ, fun v w h => m.2 _ _ (by
    show s (π (Function.surjInv hπ v)) (π (Function.surjInv hπ w))
    rwa [Function.surjInv_eq hπ, Function.surjInv_eq hπ])⟩
  left_inv l := Subtype.ext (funext fun v => congrArg l.1 (Function.surjInv_eq hπ v))
  right_inv m := Subtype.ext (funext fun v => m.2 _ _ (by
    show s (π (Function.surjInv hπ (π v))) (π v)
    rw [Function.surjInv_eq hπ]))

theorem saddleMatrix_comap {R : Type*} [CommRing R] (h t : R) (hπ : Function.Surjective π)
    (a c : E) (l : Labelling s) (l' : Labelling s') :
    saddleMatrix h t (Setoid.comap π s) (Setoid.comap π s') a c (labellingComap hπ s l)
        (labellingComap hπ s' l') =
      saddleMatrix h t s s' (π a) (π c) l l' := by
  classical
  unfold saddleMatrix
  refine if_congr ?_ (if_congr Iff.rfl rfl rfl) rfl
  exact ⟨fun H v => by obtain ⟨e, rfl⟩ := hπ v; exact H e, fun H e => H (π e)⟩

/-- The commuting square of saddles, summed over any enumeration of the labellings between. -/
theorem sum_saddleMatrix_square {R : Type*} [CommRing R] (h t : R) [Fintype E] {κ κ' : Type*}
    [Fintype κ] [Fintype κ'] {r₀ r₁ r₂ r₃ : Setoid E} {pc qc pd qd : E}
    (h₁ : IsSaddle r₀ r₁ pc qc) (h₂ : IsSaddle r₁ r₃ pd qd) (h₃ : IsSaddle r₀ r₂ pd qd)
    (h₄ : IsSaddle r₂ r₃ pc qc) (e₁ : κ ≃ Labelling r₁) (e₂ : κ' ≃ Labelling r₂)
    (l₀ : Labelling r₀) (l₃ : Labelling r₃) :
    ∑ x, saddleMatrix h t r₀ r₁ pc qc l₀ (e₁ x) * saddleMatrix h t r₁ r₃ pd qd (e₁ x) l₃ =
      ∑ y, saddleMatrix h t r₀ r₂ pd qd l₀ (e₂ y) * saddleMatrix h t r₂ r₃ pc qc (e₂ y) l₃ := by
  classical
  have hsq := congrFun (congrFun (saddleMatrix_square h t h₁ h₂ h₃ h₄) l₀) l₃
  simp only [Matrix.mul_apply] at hsq
  rw [e₁.sum_comp fun x => saddleMatrix h t r₀ r₁ pc qc l₀ x * saddleMatrix h t r₁ r₃ pd qd x l₃,
    e₂.sum_comp fun y => saddleMatrix h t r₀ r₂ pd qd l₀ y * saddleMatrix h t r₂ r₃ pc qc y l₃]
  exact hsq

end Pullback

variable {D : LinkDiagram}

/-- The points of a diagram with one for each side of a band, read in the diagram. -/
def pointBefore (b : D.SaddleBand) :
    MarkedPoint D.toUnorientedDiagram ⊕ Bool → MarkedPoint D.toUnorientedDiagram :=
  Sum.elim id fun side => cond side b.ends.2 b.ends.1

/-- The points of a diagram with one for each side of a band, read after the saddle. -/
def pointAfter (b : D.SaddleBand) :
    MarkedPoint D.toUnorientedDiagram ⊕ Bool → MarkedPoint (D.saddle b).toUnorientedDiagram :=
  Sum.elim b.point fun side => cond side b.newEnds.2 b.newEnds.1

theorem pointBefore_surjective (b : D.SaddleBand) : Function.Surjective (pointBefore b) :=
  fun z => ⟨.inl z, rfl⟩

theorem point_inl (b : D.SaddleBand) (y : Fin D.numCrossings × Fin 4) :
    b.point (.inl y) = .inl y := by
  cases b <;> rfl

theorem pointAfter_surjective (b : D.SaddleBand) : Function.Surjective (pointAfter b) := by
  rintro (y | k)
  · exact ⟨.inl (.inl y), point_inl b y⟩
  revert k
  cases b with
  | betweenEdges x u => exact fun k => ⟨.inl (.inr k), rfl⟩
  | edgeCircle x i =>
    intro k
    refine ⟨.inl (.inr ((skipEquiv i).symm k).1), ?_⟩
    exact (dif_neg ((skipEquiv i).symm k).2).trans
      (congrArg Sum.inr ((skipEquiv i).apply_symm_apply k))
  | onEdge x | onCircle x =>
    show ∀ k : Fin (D.numFreeCircles + 1), _
    intro k
    induction k using Fin.lastCases with
    | last => exact ⟨.inr true, rfl⟩
    | cast i => exact ⟨.inl (.inr i), rfl⟩
  | betweenCircles i j ne =>
    intro k
    refine ⟨.inl (.inr ((skipEquiv j).symm k).1), ?_⟩
    exact congrArg Sum.inr ((dif_neg ((skipEquiv j).symm k).2).trans
      ((skipEquiv j).apply_symm_apply k))

/-- The circles of a state before the saddle, on the common set of points. -/
def circlesBefore (b : D.SaddleBand) (B : Finset (Fin D.numCrossings)) :
    Setoid (MarkedPoint D.toUnorientedDiagram ⊕ Bool) :=
  Setoid.comap (pointBefore b) (D.circleSetoid B)

/-- The circles of a state after the saddle, on the common set of points. -/
def circlesAfter (b : D.SaddleBand) (B : Finset (Fin D.numCrossings)) :
    Setoid (MarkedPoint D.toUnorientedDiagram ⊕ Bool) :=
  Setoid.comap (pointAfter b) ((D.saddle b).circleSetoid B)

theorem circleSetoid_inr_iff {U : UnorientedDiagram} (B : Finset (Fin U.numCrossings))
    (i : Fin U.numFreeCircles) (z : MarkedPoint U) :
    U.circleSetoid B (.inr i) z ↔ z = .inr i := by
  rcases z with y | j
  · exact iff_of_false Sum.inr_ne_inl Sum.inl_ne_inr
  · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj h).symm, fun h => congrArg Sum.inr
      (Sum.inr.inj h).symm⟩

theorem circleSetoid_inl_inr {U : UnorientedDiagram} (B : Finset (Fin U.numCrossings))
    (y : Fin U.numCrossings × Fin 4) (i : Fin U.numFreeCircles) :
    ¬ U.circleSetoid B (.inl y) (.inr i) :=
  Sum.inl_ne_inr

theorem circleSetoid_inr_inl {U : UnorientedDiagram} (B : Finset (Fin U.numCrossings))
    (y : Fin U.numCrossings × Fin 4) (i : Fin U.numFreeCircles) :
    ¬ U.circleSetoid B (.inr i) (.inl y) :=
  Sum.inr_ne_inl

theorem circleSetoid_inr_inr {U : UnorientedDiagram} (B : Finset (Fin U.numCrossings))
    (i j : Fin U.numFreeCircles) : U.circleSetoid B (.inr i) (.inr j) ↔ i = j :=
  ⟨Sum.inr.inj, congrArg Sum.inr⟩

theorem circleSetoid_eq_ker {U : UnorientedDiagram} (B : Finset (Fin U.numCrossings)) :
    U.circleSetoid B = Setoid.ker (Sum.map (Quotient.mk (U.stateSetoid B)) id) := by
  refine Setoid.ext fun v w => ?_
  rcases v with y | i <;> rcases w with z | j
  · exact (U.circleSetoid_inl_iff B).trans
      ⟨fun h => congrArg Sum.inl (Quotient.sound h), fun h => Quotient.exact (Sum.inl.inj h)⟩
  · exact iff_of_false (circleSetoid_inl_inr B y j) Sum.inl_ne_inr
  · exact iff_of_false (circleSetoid_inr_inl B z i) Sum.inr_ne_inl
  · exact (circleSetoid_inr_inr B i j).trans ⟨congrArg Sum.inr, Sum.inr.inj⟩

/-- A merge stays one when points that keep to themselves are added. -/
theorem IsMerge.sum {α β : Type*} {s s' : Setoid α} {p q : α} (h : IsMerge s s' p q) :
    IsMerge (Setoid.ker (Sum.map (Quotient.mk s) (id : β → β)))
      (Setoid.ker (Sum.map (Quotient.mk s') id)) (.inl p) (.inl q) := by
  refine ⟨fun h' => h.not_rel (Quotient.exact (Sum.inl.inj h')), Setoid.ext fun v w => ?_⟩
  rw [joinPair_apply]
  rcases v with v | i <;> rcases w with w | j <;> simp [Quotient.eq]
  exact h.rel_iff

/-- A saddle at two different circles of which one is free merges them. -/
theorem isMerge_of_free {U V : UnorientedDiagram} {B : Finset (Fin U.numCrossings)}
    {B' : Finset (Fin V.numCrossings)} (φ : MarkedPoint U → MarkedPoint V) {p : MarkedPoint U}
    {i : Fin U.numFreeCircles} (hp : p ≠ .inr i) (hφi : φ (.inr i) = φ p)
    (hφ : ∀ v w, v ≠ .inr i → w ≠ .inr i →
      (V.circleSetoid B' (φ v) (φ w) ↔ U.circleSetoid B v w)) :
    IsMerge (U.circleSetoid B) (Setoid.comap φ (V.circleSetoid B')) p (.inr i) := by
  set s := U.circleSetoid B
  have hi : ∀ z, s z (.inr i) ↔ z = .inr i := fun z =>
    ⟨fun h => (circleSetoid_inr_iff B i z).1 (s.symm h),
      fun h => s.symm ((circleSetoid_inr_iff B i z).2 h)⟩
  have hi' : ∀ z, s (.inr i) z ↔ z = .inr i := circleSetoid_inr_iff B i
  refine ⟨fun h => hp ((hi p).1 h), Setoid.ext fun v w => ?_⟩
  show V.circleSetoid B' (φ v) (φ w) ↔ s v w ∨ ((s v p ∨ s v (.inr i)) ∧ (s w p ∨ s w (.inr i)))
  simp only [hi]
  by_cases hv : v = .inr i <;> by_cases hw : w = .inr i
  · subst hv hw
    simp [Setoid.refl]
  · subst hv
    rw [hφi, hφ p w hp hw]
    simp only [hi', hw, or_false, or_true, true_and, false_or]
    exact ⟨s.symm, s.symm⟩
  · subst hw
    rw [hφi, hφ v p hv hp]
    simp only [hv, or_false, or_true, and_true]
    exact ⟨Or.inr, fun h => h.elim (fun h => absurd ((hi v).1 h) hv) id⟩
  · rw [hφ v w hv hw]
    simp only [hv, hw, or_false]
    exact ⟨Or.inl, fun h => h.elim id fun h => s.trans h.1 (s.symm h.2)⟩

/-- Off the last free circle of a diagram with one more, two points share a circle exactly if the
points of the smaller diagram do. -/
theorem circleSetoid_castSucc_iff {U : UnorientedDiagram} (B : Finset (Fin U.numCrossings))
    (f : Fin (U.numFreeCircles + 1) → MarkedPoint U) (hf : ∀ k, f (Fin.castSucc k) = .inr k)
    (v w : MarkedPoint U.addCircle) (hv : v ≠ .inr (Fin.last U.numFreeCircles))
    (hw : w ≠ .inr (Fin.last U.numFreeCircles)) :
    U.circleSetoid B (Sum.elim .inl f v) (Sum.elim .inl f w) ↔
      U.addCircle.circleSetoid B v w := by
  rcases v with y | i <;> rcases w with z | j
  · exact ⟨fun h => congrArg Sum.inl (Sum.inl.inj h), fun h => congrArg Sum.inl (Sum.inl.inj h)⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h => hw (congrArg Sum.inr h)
    show U.circleSetoid B (.inl y) (f j.castSucc) ↔ _
    rw [hf]
    exact iff_of_false (circleSetoid_inl_inr B y j) Sum.inl_ne_inr
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun h => hv (congrArg Sum.inr h)
    show U.circleSetoid B (f i.castSucc) (.inl z) ↔ _
    rw [hf]
    exact iff_of_false (circleSetoid_inr_inl B z i) Sum.inr_ne_inl
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun h => hv (congrArg Sum.inr h)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h => hw (congrArg Sum.inr h)
    show U.circleSetoid B (f i.castSucc) (f j.castSucc) ↔ _
    rw [hf, hf]
    exact (circleSetoid_inr_inr B i j).trans ⟨fun h => congrArg Sum.inr (congrArg Fin.castSucc h),
      fun h => Fin.castSucc_injective _ (Sum.inr.inj h)⟩

/-- Whether a band joins two different circles or one to itself, a saddle of planar diagrams
merges two circles or splits one in every state. -/
theorem isSaddle_band (b : D.SaddleBand) (hD : D.IsPlanar) (hD' : (D.saddle b).IsPlanar)
    (B : Finset (Fin D.numCrossings)) :
    IsSaddle (circlesBefore b B) (circlesAfter b B) (.inr false) (.inr true) := by
  -- a merge is read on the old points, a split on the new ones
  have merge : IsMerge (D.circleSetoid B) (Setoid.comap b.point ((D.saddle b).circleSetoid B))
      b.ends.1 b.ends.2 → b.point b.ends.1 = b.newEnds.1 → b.point b.ends.2 = b.newEnds.2 →
      IsSaddle (circlesBefore b B) (circlesAfter b B) (.inr false) (.inr true) := fun h h₁ h₂ => by
    have hπ : pointAfter b = b.point ∘ pointBefore b := funext fun e => by
      rcases e with z | (_ | _)
      exacts [rfl, h₁.symm, h₂.symm]
    have hr : circlesAfter b B = Setoid.comap (pointBefore b)
        (Setoid.comap b.point ((D.saddle b).circleSetoid B)) := by
      show Setoid.comap (pointAfter b) _ = _
      rw [hπ]
      rfl
    rw [hr]
    exact Or.inl (IsMerge.comap h)
  have split : ∀ ψ : MarkedPoint (D.saddle b).toUnorientedDiagram →
      MarkedPoint D.toUnorientedDiagram, (∀ z, ψ (b.point z) = z) →
      ψ b.newEnds.1 = b.ends.1 → ψ b.newEnds.2 = b.ends.2 →
      IsMerge ((D.saddle b).circleSetoid B) (Setoid.comap ψ (D.circleSetoid B))
        b.newEnds.1 b.newEnds.2 →
      IsSaddle (circlesBefore b B) (circlesAfter b B) (.inr false) (.inr true) :=
    fun ψ hψ h₁ h₂ h => by
    have hπ : pointBefore b = ψ ∘ pointAfter b := funext fun e => by
      rcases e with z | (_ | _)
      exacts [(hψ z).symm, h₁.symm, h₂.symm]
    have hr : circlesBefore b B = Setoid.comap (pointAfter b)
        (Setoid.comap ψ (D.circleSetoid B)) := by
      show Setoid.comap (pointBefore b) _ = _
      rw [hπ]
      rfl
    rw [hr]
    exact Or.inr (IsMerge.comap h)
  cases b with
  | betweenEdges x u hx hu ne hb =>
    obtain ⟨S, hS⟩ := LinkDiagram.exists_shading_band hx hu ne hb hD hD'
    obtain ⟨hex, heu, heq⟩ := LinkDiagram.edge_saddle_betweenEdges hx hu ne hb
    set b : D.SaddleBand := .betweenEdges x u hx hu ne hb
    let ε := fun z => S.shaded z == S.shaded x
    have hflip : ∀ y z, S.shaded z = !S.shaded y → ε z = !ε y := fun y z h => by
      cases hy : S.shaded y <;> cases hx' : S.shaded x <;> simp [ε, h, hy, hx']
    have hswap : ∀ f g : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4,
        generatedSetoid f g = generatedSetoid g f := fun f g =>
      le_antisymm
        (generatedSetoid_le_iff.2 ⟨generatedSetoid_apply_right g f, generatedSetoid_apply_left g f⟩)
        (generatedSetoid_le_iff.2 ⟨generatedSetoid_apply_right f g, generatedSetoid_apply_left f g⟩)
    have hpart : ∀ z, S.shaded (D.smoothPartner B z) = !S.shaded z := by
      rintro ⟨c, v⟩
      have h0 := S.shaded_turn (c, 0)
      have h1 := S.shaded_turn (c, 1)
      have h2 := S.shaded_turn (c, 2)
      simp only [turn, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
        show (2 : Fin 4) + 1 = 3 from rfl] at h0 h1 h2
      by_cases hc : c ∈ B <;> simp only [smoothPartner, hc, if_true, if_false] <;>
        fin_cases v <;> simp [h0, h1, h2]
    have hedge' : ∀ z, S.shaded ((D.saddle b).edge z) = !S.shaded z := fun z => by
      by_cases h₁ : z = x
      · rw [h₁]; erw [hex]; rw [S.shaded_edge, hS]
      by_cases h₂ : z = u
      · rw [h₂]; erw [heu]; rw [S.shaded_edge, hS]
      by_cases h₃ : z = D.edge x
      · subst h₃
        have : (D.saddle b).edge (D.edge x) = u := by
          rw [← heu]; exact (D.saddle b).edge_edge u
        erw [this]; rw [S.shaded_edge, Bool.not_not, hS]
      by_cases h₄ : z = D.edge u
      · subst h₄
        have : (D.saddle b).edge (D.edge u) = x := by
          rw [← hex]; exact (D.saddle b).edge_edge x
        erw [this]; rw [S.shaded_edge, Bool.not_not, hS]
      erw [heq z h₁ h₂ h₃ h₄]
      exact S.shaded_edge z
    have key := isMerge_or_isMerge_of_alternating (f := D.smoothPartner B) (g := D.edge)
      (g' := (D.saddle b).edge) ε (D.smoothPartner_involutive B) D.edge_edge
      (fun z => hflip z _ (hpart z)) (fun z => hflip z _ (S.shaded_edge z))
      (D.saddle b).edge_edge (fun z => hflip z _ (hedge' z)) (p := x) (q := u)
      (by simp [ε]) (by simp [ε, hS]) ne hex heu heq
    obtain ⟨e₁, e₂⟩ : generatedSetoid (D.smoothPartner B) D.edge = D.stateSetoid B ∧
        generatedSetoid (D.smoothPartner B) (D.saddle b).edge = (D.saddle b).stateSetoid B :=
      ⟨hswap _ _, hswap _ _⟩
    -- the same merge, with the free circles added
    rcases key with ⟨-, hm⟩ | ⟨-, hm⟩ <;> erw [e₁, e₂] at hm <;>
      replace hm := hm.sum (β := Fin D.numFreeCircles)
    · refine merge ?_ rfl rfl
      rw [circleSetoid_eq_ker]
      erw [circleSetoid_eq_ker (U := (D.saddle b).toUnorientedDiagram)]
      exact hm
    · refine split id (fun _ => rfl) rfl rfl ?_
      erw [circleSetoid_eq_ker (U := (D.saddle b).toUnorientedDiagram)]
      erw [circleSetoid_eq_ker (U := D.toUnorientedDiagram)]
      exact hm
  | edgeCircle x i =>
    refine merge (isMerge_of_free _ Sum.inl_ne_inr (dif_pos rfl) ?_) rfl (dif_pos rfl)
    have hp : ∀ j, (h : j ≠ i) → (LinkDiagram.SaddleBand.edgeCircle x i).point (.inr j) =
        .inr (skipEquiv i ⟨j, h⟩) := fun j h => dif_neg h
    rintro (v | j) (w | k) hv hw
    · exact ⟨fun h => congrArg Sum.inl (Sum.inl.inj h), fun h => congrArg Sum.inl (Sum.inl.inj h)⟩
    · rw [hp k fun h => hw (congrArg Sum.inr h)]
      exact iff_of_false (circleSetoid_inl_inr _ _ _) (circleSetoid_inl_inr _ _ _)
    · rw [hp j fun h => hv (congrArg Sum.inr h)]
      exact iff_of_false (circleSetoid_inr_inl _ _ _) (circleSetoid_inr_inl _ _ _)
    · rw [hp j fun h => hv (congrArg Sum.inr h), hp k fun h => hw (congrArg Sum.inr h)]
      refine (circleSetoid_inr_inr _ _ _).trans (Iff.trans ?_ (circleSetoid_inr_inr _ _ _).symm)
      exact (skipEquiv i).injective.eq_iff.trans Subtype.ext_iff
  | betweenCircles i j ne =>
    have hp : ∀ k, (h : k ≠ j) → (LinkDiagram.SaddleBand.betweenCircles i j ne).point (.inr k) =
        .inr (skipEquiv j ⟨k, h⟩) := fun k h => congrArg Sum.inr (dif_neg h)
    have hj : (LinkDiagram.SaddleBand.betweenCircles i j ne).point (.inr j) =
        .inr (skipEquiv j ⟨i, ne⟩) := congrArg Sum.inr (dif_pos rfl)
    refine merge (isMerge_of_free _ (fun h => ne (Sum.inr.inj h))
      (hj.trans (hp i ne).symm) ?_) (hp i ne) hj
    rintro (v | a) (w | c) hv hw
    · exact ⟨fun h => congrArg Sum.inl (Sum.inl.inj h), fun h => congrArg Sum.inl (Sum.inl.inj h)⟩
    · rw [hp c fun h => hw (congrArg Sum.inr h)]
      exact iff_of_false (circleSetoid_inl_inr _ _ _) (circleSetoid_inl_inr _ _ _)
    · rw [hp a fun h => hv (congrArg Sum.inr h)]
      exact iff_of_false (circleSetoid_inr_inl _ _ _) (circleSetoid_inr_inl _ _ _)
    · rw [hp a fun h => hv (congrArg Sum.inr h), hp c fun h => hw (congrArg Sum.inr h)]
      refine (circleSetoid_inr_inr _ _ _).trans (Iff.trans ?_ (circleSetoid_inr_inr _ _ _).symm)
      exact (skipEquiv j).injective.eq_iff.trans Subtype.ext_iff
  | onEdge x =>
    let f : Fin (D.numFreeCircles + 1) → MarkedPoint D.toUnorientedDiagram :=
      Fin.lastCases (motive := fun _ => MarkedPoint D.toUnorientedDiagram) (.inl x) .inr
    have hlast : f (Fin.last _) = .inl x := Fin.lastCases_last
    have hcast : ∀ k, f (Fin.castSucc k) = .inr k := fun k => Fin.lastCases_castSucc k
    refine split (Sum.elim .inl f) ?_ rfl hlast (isMerge_of_free _ Sum.inl_ne_inr hlast ?_)
    · rintro (y | k)
      exacts [rfl, hcast k]
    · exact circleSetoid_castSucc_iff B f hcast
  | onCircle i =>
    let f : Fin (D.numFreeCircles + 1) → MarkedPoint D.toUnorientedDiagram :=
      Fin.lastCases (motive := fun _ => MarkedPoint D.toUnorientedDiagram) (.inr i) .inr
    have hlast : f (Fin.last _) = .inr i := Fin.lastCases_last
    have hcast : ∀ k, f (Fin.castSucc k) = .inr k := fun k => Fin.lastCases_castSucc k
    refine split (Sum.elim .inl f) ?_ (hcast i) hlast (isMerge_of_free _
      (fun h => (Fin.castSucc_lt_last i).ne (Sum.inr.inj h)) (hlast.trans (hcast i).symm) ?_)
    · rintro (y | k)
      exacts [rfl, hcast k]
    · exact circleSetoid_castSucc_iff B f hcast

variable {R : Type*} [CommRing R] (b : D.SaddleBand)

/-- A labelling of the circles of a state before the saddle, read on the common points. -/
noncomputable def labelsBefore (B : Finset (Fin D.numCrossings)) :
    (D.Circle B → KhovanovLabel) ≃ Labelling (circlesBefore b B) :=
  (labellingEquiv B).trans (labellingComap (pointBefore_surjective b) _)

/-- A labelling of the circles of a state after the saddle, read on the common points. -/
noncomputable def labelsAfter (B : Finset (Fin D.numCrossings)) :
    ((D.saddle b).Circle B → KhovanovLabel) ≃ Labelling (circlesAfter b B) :=
  (labellingEquiv (D := (D.saddle b).toUnorientedDiagram) B).trans
    (labellingComap (pointAfter_surjective b) _)

/-- A linear map is read off from its values on generators. -/
theorem apply_eq_sum_single {U V : UnorientedDiagram}
    (T : (KhovanovGenerator U → R) →ₗ[R] (KhovanovGenerator V → R))
    (w : KhovanovGenerator U → R) (k' : KhovanovGenerator V) :
    T w k' = ∑ k, w k * T (Pi.single k 1) k' := by
  conv_lhs => rw [← sum_single_smul w, map_sum]
  simp [Finset.sum_apply]

/-- A sum over generators that only sees one state. -/
theorem sum_of_state {U : UnorientedDiagram} (F : KhovanovGenerator U → R)
    (B : Finset (Fin U.numCrossings)) (h : ∀ k, k.state ≠ B → F k = 0) :
    ∑ k, F k = ∑ l : U.Circle B → KhovanovLabel, F ⟨B, l⟩ := by
  rw [← (equivSigma U).symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single B]
  · rfl
  · exact fun B' _ hB' => Finset.sum_eq_zero fun l _ => h _ hB'
  · exact fun hB => absurd (Finset.mem_univ _) hB

theorem saddleChains_single_of_state_ne (h t : R) {g : KhovanovGenerator D.toUnorientedDiagram}
    {g' : KhovanovGenerator (D.saddle b).toUnorientedDiagram}
    (hne : ¬ @Eq (Finset (Fin D.numCrossings)) g'.state g.state) :
    saddleChains R h t b (Pi.single g 1) g' = 0 :=
  (mulVecLin_single _ g g').trans (if_neg fun hA => hne hA.1)

/-- In one state a saddle move acts by the matrix of a saddle. -/
theorem saddleChains_single (h t : R) {B : Finset (Fin D.numCrossings)}
    (hs : IsSaddle (circlesBefore b B) (circlesAfter b B) (.inr false) (.inr true))
    (l : D.Circle B → KhovanovLabel) (l' : (D.saddle b).Circle B → KhovanovLabel) :
    saddleChains R h t b (Pi.single ⟨B, l⟩ 1) ⟨B, l'⟩ =
      saddleMatrix h t (circlesBefore b B) (circlesAfter b B) (.inr false) (.inr true)
        (labelsBefore b B l) (labelsAfter b B l') := by
  classical
  refine (mulVecLin_single _ _ _).trans ?_
  unfold saddleMatrix
  by_cases hA : AgreeOffBand b ⟨B, l⟩ (⟨B, l'⟩ : KhovanovGenerator (D.saddle b).toUnorientedDiagram)
  · have hall : ∀ e, ¬ circlesBefore b B e (.inr false) → ¬ circlesBefore b B e (.inr true) →
        (labelsBefore b B l).1 e = (labelsAfter b B l').1 e := fun e h₁ h₂ => by
      rcases e with z | (_ | _)
      · exact (hA.2 z h₁ h₂).symm
      · exact absurd ((circlesBefore b B).refl _) h₁
      · exact absurd ((circlesBefore b B).refl _) h₂
    refine (if_pos hA).trans (Eq.trans ?_ (if_pos hall).symm)
    rcases hs with hm | hm
    · exact (if_pos hm.not_rel).trans (if_neg hm.not_rel).symm
    · exact ((if_neg (not_not.2 hm.rel)).trans (if_pos hm.not_rel)).trans (if_pos hm.rel).symm
  · exact (if_neg hA).trans (if_neg fun H => hA ⟨rfl, fun z h₁ h₂ => (H (.inl z) h₁ h₂).symm⟩).symm

/-- The edges of the cube before the saddle, on the common points. -/
theorem edgeCoeff_before (h t : R) (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) (l : D.Circle B → KhovanovLabel)
    (k : D.Circle (insert a B) → KhovanovLabel) :
    edgeCoeff h t a ⟨B, l⟩ ⟨insert a B, k⟩ =
      saddleMatrix h t (circlesBefore b B) (circlesBefore b (insert a B))
        (.inl (.inl (a, 0))) (.inl (.inl (a, 2))) (labelsBefore b B l)
        (labelsBefore b (insert a B) k) :=
  Eq.trans (by exact edgeCoeff_eq_saddleMatrix h t (hD.isSaddle ha) l k)
    (saddleMatrix_comap (s := D.circleSetoid B) (s' := D.circleSetoid (insert a B)) h t
      (pointBefore_surjective b) (.inl (.inl (a, 0))) (.inl (.inl (a, 2)))
      (labellingEquiv B l) (labellingEquiv (insert a B) k)).symm

theorem isSaddle_before (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) :
    IsSaddle (circlesBefore b B) (circlesBefore b (insert a B))
      (.inl (.inl (a, 0))) (.inl (.inl (a, 2))) :=
  IsSaddle.comap (hD.isSaddle ha)

theorem isSaddle_after (hD' : (D.saddle b).IsPlanar) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) :
    IsSaddle (circlesAfter b B) (circlesAfter b (insert a B))
      (.inl (.inl (a, 0))) (.inl (.inl (a, 2))) := by
  refine IsSaddle.comap ?_
  show IsSaddle _ _ (b.point (.inl (a, 0))) (b.point (.inl (a, 2)))
  rw [point_inl, point_inl]
  exact hD'.isSaddle ha

/-- The edges of the cube after the saddle, on the common points. -/
theorem edgeCoeff_after (h t : R) (hD' : (D.saddle b).IsPlanar) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) (l : (D.saddle b).Circle B → KhovanovLabel)
    (k : (D.saddle b).Circle (insert a B) → KhovanovLabel) :
    edgeCoeff (D := (D.saddle b).toUnorientedDiagram) h t a ⟨B, l⟩ ⟨insert a B, k⟩ =
      saddleMatrix h t (circlesAfter b B) (circlesAfter b (insert a B))
        (.inl (.inl (a, 0))) (.inl (.inl (a, 2))) (labelsAfter b B l)
        (labelsAfter b (insert a B) k) := by
  refine Eq.trans ?_ (saddleMatrix_comap h t (pointAfter_surjective b) _ _ _ _).symm
  show _ = saddleMatrix h t _ _ (b.point (.inl (a, 0))) (b.point (.inl (a, 2))) _ _
  rw [point_inl, point_inl]
  exact edgeCoeff_eq_saddleMatrix (D := (D.saddle b).toUnorientedDiagram) h t (hD'.isSaddle ha) l k

/-- A saddle move of planar diagrams commutes with the differentials of the deformed brackets. -/
theorem bracketDifferential_comp_saddleChains (h t : R) (hD : D.IsPlanar)
    (hD' : (D.saddle b).IsPlanar) (g : KhovanovGenerator D.toUnorientedDiagram) :
    bracketDifferential R (D.saddle b).toUnorientedDiagram h t
        (saddleChains R h t b (Pi.single g 1)) =
      saddleChains R h t b (bracketDifferential R D.toUnorientedDiagram h t (Pi.single g 1)) := by
  classical
  funext g''
  obtain ⟨B, l⟩ := g
  obtain ⟨B'', l''⟩ := g''
  change Finset (Fin D.numCrossings) at B''
  -- each side is a sum over the generators of one state
  rw [apply_eq_sum_single (bracketDifferential R _ h t), apply_eq_sum_single (saddleChains R h t b)]
  simp only [bracketDifferential_single]
  refine (sum_of_state (U := (D.saddle b).toUnorientedDiagram) _ B fun k hk => ?_).trans
    (Eq.trans ?_ (sum_of_state (U := D.toUnorientedDiagram) _ B'' fun k hk => ?_).symm)
  · rw [saddleChains_single_of_state_ne b h t (g := ⟨B, l⟩) hk, zero_mul]
  swap
  · rw [saddleChains_single_of_state_ne b h t (g := k) (g' := ⟨B'', l''⟩) (Ne.symm hk), mul_zero]
  simp only [differentialCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ Finset.sum_comm.symm
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : a ∉ B ∧ B'' = insert a B
  swap
  · refine (Finset.sum_eq_zero fun l' _ => ?_).trans (Finset.sum_eq_zero fun k _ => ?_).symm
    · rw [if_neg (by exact hc), mul_zero]
    · rw [if_neg (by exact hc), zero_mul]
  obtain ⟨ha, rfl⟩ := hc
  have hsq := sum_saddleMatrix_square h t (isSaddle_band b hD hD' B)
    (isSaddle_after b hD' ha) (isSaddle_before b hD ha) (isSaddle_band b hD hD' (insert a B))
    (labelsAfter b B) (labelsBefore b (insert a B)) (labelsBefore b B l)
    (labelsAfter b (insert a B) l'')
  set ε : R := (-1) ^ (B.filter fun c => a < c).card
  refine Eq.trans (Finset.sum_congr (g := fun l' =>
      ε * (saddleMatrix h t (circlesBefore b B) (circlesAfter b B) (.inr false) (.inr true)
        (labelsBefore b B l) (labelsAfter b B l') *
      saddleMatrix h t (circlesAfter b B) (circlesAfter b (insert a B)) (.inl (.inl (a, 0)))
        (.inl (.inl (a, 2))) (labelsAfter b B l') (labelsAfter b (insert a B) l'')))
      rfl fun l' _ => ?_)
    (Eq.trans ?_ (Finset.sum_congr (g := fun k =>
      ε * (saddleMatrix h t (circlesBefore b B) (circlesBefore b (insert a B))
        (.inl (.inl (a, 0))) (.inl (.inl (a, 2))) (labelsBefore b B l)
        (labelsBefore b (insert a B) k) *
      saddleMatrix h t (circlesBefore b (insert a B)) (circlesAfter b (insert a B)) (.inr false)
        (.inr true) (labelsBefore b (insert a B) k) (labelsAfter b (insert a B) l'')))
      rfl fun k _ => ?_).symm)
  · refine (congrArg₂ (· * ·) (saddleChains_single b h t (isSaddle_band b hD hD' B) l l')
      ((if_pos ⟨ha, rfl⟩).trans
        (congrArg (ε * ·) (edgeCoeff_after b h t hD' ha l' l'')))).trans ?_
    exact mul_left_comm _ _ _
  · rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg (ε * ·) hsq
  · refine (congrArg₂ (· * ·) ((if_pos ⟨ha, rfl⟩).trans
        (congrArg (ε * ·) (edgeCoeff_before b h t hD ha l k)))
      (saddleChains_single b h t (isSaddle_band b hD hD' (insert a B)) k l'')).trans ?_
    exact mul_assoc _ _ _

/-- A saddle of partitions lowers the sum of the degrees of the labels by one. -/
theorem sum_degree_of_saddleMatrix_ne_zero {E κ κ' : Type*} [Finite E] [Fintype κ] [Fintype κ']
    {r r' : Setoid E} {p q : E} (hs : IsSaddle r r' p q) {f : E → κ} {f' : E → κ'}
    (hf : Function.Surjective f) (hf' : Function.Surjective f')
    (hr : ∀ x y, r x y ↔ f x = f y) (hr' : ∀ x y, r' x y ↔ f' x = f' y)
    (w : κ → KhovanovLabel) (w' : κ' → KhovanovLabel) {L : Labelling r} {L' : Labelling r'}
    (hL : ∀ x, L.1 x = w (f x)) (hL' : ∀ x, L'.1 x = w' (f' x))
    (hne : saddleMatrix (0 : R) 0 r r' p q L L' ≠ 0) :
    (∑ C, (w' C).degree) + 1 = ∑ C, (w C).degree := by
  classical
  unfold saddleMatrix at hne
  split_ifs at hne with hall hpq
  all_goals simp only [hL, hL'] at hne hall
  · have hm := hs.resolve_left fun hm => hm.not_rel hpq
    have hdeg := degree_of_frobeniusComul_ne_zero hne
    have hsum := hm.sum_classes hf' hf hr' hr (fun C => (w' C).degree) (fun C => (w C).degree)
      fun x h₁ h₂ => congrArg _ (hall x (fun h => (hm.rel_left_iff.1 h).elim h₁ h₂) fun h =>
        (hm.rel_left_iff.1 (r.trans h (r.symm hm.rel))).elim h₁ h₂).symm
    linarith
  · have hm := hs.resolve_right fun hm => hpq hm.rel
    have hdeg := degree_of_frobeniusMul_ne_zero hne
    have hsum := hm.sum_classes hf hf' hr hr' (fun C => (w C).degree) (fun C => (w' C).degree)
      fun x h₁ h₂ => congrArg _ (hall x h₁ h₂)
    linarith
  · exact absurd rfl hne

/-- The chain map of a saddle move of planar diagrams has degree minus one and commutes with the
differentials on the nose. -/
theorem isKhovanovChainMap_saddleChains (hD : D.IsPlanar) (hD' : (D.saddle b).IsPlanar) :
    IsKhovanovChainMap R D (D.saddle b) (-1) (saddleChains R 0 0 b) := by
  refine isKhovanovChainMap_of_single (fun g g' hne => ?_)
    (bracketDifferential_comp_saddleChains b 0 0 hD hD')
  obtain ⟨B, l⟩ := g
  obtain ⟨B', l'⟩ := g'
  obtain rfl : B' = B :=
    by_contra fun hB => hne (saddleChains_single_of_state_ne b 0 0 (g := ⟨B, l⟩) hB)
  rw [saddleChains_single b 0 0 (isSaddle_band b hD hD' B')] at hne
  have hsum := sum_degree_of_saddleMatrix_ne_zero (isSaddle_band b hD hD' B')
    ((D.circleOf_surjective B').comp (pointBefore_surjective b))
    (((D.saddle b).circleOf_surjective B').comp (pointAfter_surjective b))
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) l l' (fun _ => rfl) (fun _ => rfl) hne
  refine ⟨rfl, ?_⟩
  show (∑ C, (l' C).degree) + (B'.card : ℤ) + D.numPositive - 2 * D.numNegative =
    (∑ C, (l C).degree) + B'.card + D.numPositive - 2 * D.numNegative + -1
  linarith

end Canon.LinkHomology
