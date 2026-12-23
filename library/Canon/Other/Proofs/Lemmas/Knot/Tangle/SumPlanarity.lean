import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.InnerPartMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SumLabelling

/-!
# Planarity of sums and closures of tangle codes

A code is planar when every cycle of edges modulo two bounds faces. A cycle on a sum or closure
restricts to cycles on the tangles put together, and the face functions of planar tangles fit
together across the joins after a shift, so sums and numerator closures of planar tangles are
planar.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {b b' : ℕ}

/-- A cycle of edges modulo two: equal values at the two places of an edge, with even sum at
every crossing. -/
def IsEdgeCycle (D : UnorientedVirtualTangleDiagram b) (g : D.Place → ZMod 2) : Prop :=
  (∀ x, g (D.edge x) = g x) ∧ ∀ c, ∑ s, g (inl (c, s)) = 0

/-- A function of places that changes by the cycle `g` along edges and from slot to slot at each
crossing; nothing is asked between the ends. -/
def IsPotential (D : UnorientedVirtualTangleDiagram b) (g F : D.Place → ZMod 2) : Prop :=
  (∀ x, F (D.edge x) = F x + g x) ∧
    ∀ c s, F (inl (c, s + 1)) = F (inl (c, s)) + g (inl (c, s))

/-- A cycle of a code with its last two ends joined comes from a cycle of the code before the
join, whose potentials that match at the join pass down. -/
theorem IsEdgeCycle.exists_of_joinLastEnds {J : UnorientedVirtualTangleDiagram (b + 2)}
    {g : (Fin J.numCrossings × Fin 4) ⊕ Fin b → ZMod 2} (hg : J.joinLastEnds.IsEdgeCycle g) :
    ∃ g' : J.Place → ZMod 2, J.IsEdgeCycle g' ∧ (∀ x, g' (keepEnds _ x) = g x) ∧
      g' (inr ⟨b + 1, by omega⟩) = g' (inr ⟨b, by omega⟩) ∧
      ∀ F, J.IsPotential g' F →
        F (inr ⟨b + 1, by omega⟩) = F (inr ⟨b, by omega⟩) + g' (inr ⟨b, by omega⟩) →
        J.joinLastEnds.IsPotential g fun x => F (keepEnds _ x) := by
  classical
  set p : J.Place := inr ⟨b, by omega⟩ with hp
  set q : J.Place := inr ⟨b + 1, by omega⟩ with hq
  have hinj : Injective (keepEnds J.numCrossings (b := b)) := fun x y h => by
    have := congrArg (dropEnds x) h
    rwa [dropEnds_keepEnds, dropEnds_keepEnds] at this
  have hcover : ∀ z : J.Place, z ≠ p → z ≠ q → ∃ x, keepEnds J.numCrossings (b := b) x = z := by
    rintro (a | i) h h'
    · exact ⟨inl a, rfl⟩
    · refine ⟨inr ⟨i, ?_⟩, rfl⟩
      by_contra hi
      rcases (show (i : ℕ) = b ∨ (i : ℕ) = b + 1 by omega) with e | e
      exacts [h (congrArg inr (Fin.ext e)), h' (congrArg inr (Fin.ext e))]
  let u : ZMod 2 := if h : ∃ x, keepEnds J.numCrossings (b := b) x = J.edge p then g h.choose else 0
  let g' : J.Place → ZMod 2 := Function.extend (keepEnds J.numCrossings) g fun _ => u
  have hk : ∀ x, g' (keepEnds _ x) = g x := fun x => hinj.extend_apply g _ x
  have hgp : g' p = u := extend_apply' _ _ _ fun ⟨x, hx⟩ => keepEnds_ne x _ le_rfl hx
  have hgq : g' q = u := extend_apply' _ _ _ fun ⟨x, hx⟩ => keepEnds_ne x _ (by simp) hx
  have hu : ∀ x, keepEnds _ x = J.edge p → u = g x := fun x hx => by
    have h : ∃ x, keepEnds J.numCrossings (b := b) x = J.edge p := ⟨x, hx⟩
    simp only [u, dif_pos h]
    exact congrArg g (hinj (h.choose_spec.trans hx.symm))
  have hedge : ∀ x, g' (J.edge (keepEnds _ x)) = g' (keepEnds _ x) := fun x => by
    by_cases h : J.edge (keepEnds _ x) = p
    · rw [h, hgp, hk, hu x (by rw [← h, J.edge_edge])]
    by_cases h' : J.edge (keepEnds _ x) = q
    · obtain ⟨y, hy⟩ := hcover (J.edge p) (J.edge_ne p) fun e => by
        have := congrArg J.edge e
        rw [J.edge_edge, ← h', J.edge_edge] at this
        exact keepEnds_ne x _ le_rfl this.symm
      have hyx : J.joinLastEnds.edge x = y := hinj <| by
        rw [keepEnds_edge_joinLastEnds, throughJoin]
        exact (if_neg h).trans ((if_pos h').trans hy.symm)
      rw [h', hgq, hk, hu y hy, ← hyx]
      exact hg.1 x
    · obtain ⟨y, hy⟩ := hcover _ h h'
      have hyx : J.joinLastEnds.edge x = y := hinj <| by
        rw [keepEnds_edge_joinLastEnds, throughJoin]
        exact (if_neg h).trans ((if_neg h').trans hy.symm)
      rw [← hy, hk, hk, ← hyx]
      exact hg.1 x
  refine ⟨g', ⟨fun z => ?_, fun c => ?_⟩, hk, hgq.trans hgp.symm, fun F hF hpq => ⟨fun x => ?_,
    fun c s => ?_⟩⟩
  · by_cases hz : z = p ∨ z = q
    · by_cases hez : J.edge z = p ∨ J.edge z = q
      · rcases hz with rfl | rfl <;> rcases hez with h | h <;> simp only [h, hgp, hgq]
      · obtain ⟨y, hy⟩ := hcover _ (fun h => hez (.inl h)) fun h => hez (.inr h)
        have := hedge y
        rw [hy, J.edge_edge] at this
        exact this.symm
    · obtain ⟨x, rfl⟩ := hcover z (fun h => hz (.inl h)) fun h => hz (.inr h)
      exact hedge x
  · simp only [show ∀ s : Fin 4, g' (inl (c, s)) = g (inl (c, s)) from fun s => hk (inl (c, s))]
    exact hg.2 c
  · show F (keepEnds _ (J.joinLastEnds.edge x)) = F (keepEnds _ x) + g x
    rw [← hk x]
    exact potential_joinLastEnds hF.1 (hgq.trans hgp.symm) hpq x
  · have h := hF.2 c s
    rw [show g' (inl (c, s)) = g (inl (c, s)) from hk (inl (c, s))] at h
    exact h

/-- The values of a cycle at the ends have an even sum. -/
theorem IsEdgeCycle.sum_ends {D : UnorientedVirtualTangleDiagram b} {g : D.Place → ZMod 2}
    (hg : D.IsEdgeCycle g) : ∑ i, g (inr i) = 0 :=
  sum_eq_zero_of_labelling hg.1 hg.2

/-- On a planar code a cycle has a potential that changes by it from each end to the end before
it, and every constant may be added. -/
theorem IsPlanar.exists_potential {D : UnorientedVirtualTangleDiagram b} (hD : D.IsPlanar)
    {g : D.Place → ZMod 2} (hg : D.IsEdgeCycle g) :
    ∃ F, D.IsPotential g F ∧ ∀ i, ∀ j : Fin b, D.turn (inr i) = inr j →
      F (inr j) = F (inr i) + g (inr i) := by
  obtain ⟨F, hturn, hedge⟩ := hD.exists_faceFunction hg.1 hg.2 hg.sum_ends
  exact ⟨F, ⟨hedge, fun c s => hturn (inl (c, s))⟩, fun i j h => h ▸ hturn (inr i)⟩

/-- Adding a constant to a potential gives a potential. -/
theorem IsPotential.add_const {D : UnorientedVirtualTangleDiagram b} {g F : D.Place → ZMod 2}
    (hF : D.IsPotential g F) (a : ZMod 2) : D.IsPotential g fun x => F x + a :=
  ⟨fun x => by simp only [hF.1, add_right_comm], fun c s => by
    simp only [hF.2, add_right_comm]⟩

/-- A code with a potential for every cycle, fitting round the rim, is planar. -/
theorem isPlanar_of_potential {D : UnorientedVirtualTangleDiagram b}
    (h : ∀ g, D.IsEdgeCycle g → ∃ F, D.IsPotential g F ∧
      ∀ i, ∀ j : Fin b, D.turn (inr i) = inr j → F (inr j) = F (inr i) + g (inr i)) :
    D.IsPlanar := by
  refine isPlanar_of_forall_exists_faceFunction fun g hg hcross _ => ?_
  obtain ⟨F, hF, hrim⟩ := h g ⟨hg, hcross⟩
  refine ⟨F, ?_, hF.1⟩
  rintro (⟨c, s⟩ | i)
  · exact hF.2 c s
  · exact hrim i _ rfl

/-- Cycles and potentials of a code with its ends renumbered. -/
theorem isEdgeCycle_renumberEnds {D : UnorientedVirtualTangleDiagram b} {σ : Fin b ≃ Fin b'}
    {g : (Fin D.numCrossings × Fin 4) ⊕ Fin b' → ZMod 2}
    (hg : (D.renumberEnds σ).IsEdgeCycle g) :
    D.IsEdgeCycle (fun x => g (Sum.map id σ x)) ∧
      ∀ F : (Fin D.numCrossings × Fin 4) ⊕ Fin b' → ZMod 2,
        D.IsPotential (fun x => g (Sum.map id σ x)) (fun x => F (Sum.map id σ x)) →
        (D.renumberEnds σ).IsPotential g F := by
  set φ := Equiv.sumCongr (Equiv.refl (Fin D.numCrossings × Fin 4)) σ
  refine ⟨⟨fun x => ?_, hg.2⟩, fun F hF => ⟨fun x => ?_, hF.2⟩⟩
  · have h := hg.1 (φ x)
    change g (φ (D.edge (φ.symm (φ x)))) = _ at h
    rwa [φ.symm_apply_apply] at h
  · have h := hF.1 (φ.symm x)
    change F (φ (D.edge (φ.symm x))) = F (φ (φ.symm x)) + g (φ (φ.symm x)) at h
    erw [φ.apply_symm_apply] at h
    exact h

/-- Cycles and potentials of two codes drawn apart. -/
theorem isEdgeCycle_juxtapose {T : UnorientedVirtualTangleDiagram b}
    {S : UnorientedVirtualTangleDiagram b'}
    {g : (Fin (T.numCrossings + S.numCrossings) × Fin 4) ⊕ Fin (b + b') → ZMod 2}
    (hg : (T.juxtapose S).IsEdgeCycle g) :
    T.IsEdgeCycle (fun x => g (juxtaposeEquiv _ _ b b' (inl x))) ∧
      S.IsEdgeCycle (fun x => g (juxtaposeEquiv _ _ b b' (inr x))) ∧
      ∀ F : (Fin (T.numCrossings + S.numCrossings) × Fin 4) ⊕ Fin (b + b') → ZMod 2,
        T.IsPotential (fun x => g (juxtaposeEquiv _ _ b b' (inl x)))
          (fun x => F (juxtaposeEquiv _ _ b b' (inl x))) →
        S.IsPotential (fun x => g (juxtaposeEquiv _ _ b b' (inr x)))
          (fun x => F (juxtaposeEquiv _ _ b b' (inr x))) →
        (T.juxtapose S).IsPotential g F := by
  set φ := juxtaposeEquiv T.numCrossings S.numCrossings b b'
  have he : ∀ y, (T.juxtapose S).edge (φ y) = φ (Sum.map T.edge S.edge y) := fun y => by
    show φ.permCongr (Equiv.sumCongr T.edge S.edge) (φ y) = _
    rw [Equiv.permCongr_apply, φ.symm_apply_apply]
    rfl
  refine ⟨⟨fun x => ?_, fun c => hg.2 (Fin.castAdd _ c)⟩,
    ⟨fun x => ?_, fun c => hg.2 (Fin.natAdd _ c)⟩, fun F hT hS => ⟨fun x => ?_, fun c s => ?_⟩⟩
  · exact (congrArg g (he (inl x))).symm.trans (hg.1 _)
  · exact (congrArg g (he (inr x))).symm.trans (hg.1 _)
  · obtain ⟨y | y, rfl⟩ := φ.surjective x
    · exact (congrArg F (he (inl y))).trans (hT.1 y)
    · exact (congrArg F (he (inr y))).trans (hS.1 y)
  · refine Fin.addCases (fun c => hT.2 c s) (fun c => hS.2 c s) c

private theorem turn_inr_four (D : UnorientedVirtualTangleDiagram 4) (i j : Fin 4) :
    D.turn (inr i) = inr j ↔ j = i - 1 := by
  simp only [turn, Sum.inr.injEq, Fin.ext_iff]
  revert i j
  decide

/-- The sum of two planar tangles is planar. -/
theorem IsPlanar.sum {T S : UnorientedVirtualTangleDiagram 4} (hT : T.IsPlanar)
    (hS : S.IsPlanar) : (T.sum S).IsPlanar := by
  refine isPlanar_of_potential fun g hg => ?_
  -- take the cycle apart at the two joins
  obtain ⟨g₁, hg₁, hk₁, hpq₁, hdown₁⟩ := IsEdgeCycle.exists_of_joinLastEnds
    (J := ((T.juxtapose S).renumberEnds sumOrder).joinLastEnds) (g := g) hg
  obtain ⟨g₂, hg₂, hk₂, hpq₂, hdown₂⟩ := IsEdgeCycle.exists_of_joinLastEnds
    (J := (T.juxtapose S).renumberEnds sumOrder) (g := g₁) hg₁
  obtain ⟨hg₃, hdown₃⟩ := isEdgeCycle_renumberEnds (D := T.juxtapose S) (g := g₂) hg₂
  obtain ⟨hgT, hgS, hdown₄⟩ := isEdgeCycle_juxtapose (T := T) (S := S) hg₃
  obtain ⟨A, hA, hAr⟩ := hT.exists_potential hgT
  obtain ⟨B₀, hB₀, hBr⟩ := hS.exists_potential hgS
  set φ := juxtaposeEquiv T.numCrossings S.numCrossings 4 4
  set gT := fun x => g₂ (Sum.map id sumOrder (φ (inl x)))
  set gS := fun x => g₂ (Sum.map id sumOrder (φ (inr x)))
  set k := A (inr 1) + gT (inr 1) + B₀ (inr 0) with hk
  set ψ : (Fin (T.numCrossings + S.numCrossings) × Fin 4) ⊕ Fin (4 + 4) ≃
      (Fin (T.numCrossings + S.numCrossings) × Fin 4) ⊕ Fin (2 + 2 + 2 + 2) :=
    Equiv.sumCongr (Equiv.refl _) sumOrder
  let F₃ : (Fin (T.numCrossings + S.numCrossings) × Fin 4) ⊕ Fin (2 + 2 + 2 + 2) → ZMod 2 :=
    fun z => Sum.elim A (fun y => B₀ y + k) (φ.symm (ψ.symm z))
  have hF : ∀ y, F₃ (ψ (φ y)) = Sum.elim A (fun y => B₀ y + k) y := fun y => by
    simp only [F₃, ψ.symm_apply_apply, φ.symm_apply_apply]
  have hP : ((T.juxtapose S).renumberEnds sumOrder).IsPotential g₂ F₃ :=
    hdown₃ F₃ (hdown₄ _
      ((congrArg (T.IsPotential _) (funext fun x => hF (inl x))).mpr hA)
      ((congrArg (S.IsPotential _) (funext fun x => hF (inr x))).mpr (hB₀.add_const k)))
  have rimA : ∀ i, A (inr (i - 1)) = A (inr i) + gT (inr i) := fun i =>
    hAr i _ ((turn_inr_four T i _).2 rfl)
  have rimB : ∀ i, B₀ (inr (i - 1)) = B₀ (inr i) + gS (inr i) := fun i =>
    hBr i _ ((turn_inr_four S i _).2 rfl)
  have a₀ := rimA 0
  have a₁ := rimA 1
  have a₂ := rimA 2
  have a₃ := rimA 3
  have b₀ := rimB 0
  have b₁ := rimB 1
  have b₂ := rimB 2
  have b₃ := rimB 3
  -- places of the four ends of each tangle after the renumbering
  have eT : ∀ i : Fin 4, F₃ (inr (sumOrder (Fin.castAdd 4 i))) = A (inr i) :=
    fun i => hF (inl (inr i))
  have eS : ∀ i : Fin 4, F₃ (inr (sumOrder (Fin.natAdd 4 i))) = B₀ (inr i) + k :=
    fun i => hF (inr (inr i))
  have fT : ∀ i : Fin 4, g₂ (inr (sumOrder (Fin.castAdd 4 i))) = gT (inr i) := fun i => rfl
  have fS : ∀ i : Fin 4, g₂ (inr (sumOrder (Fin.natAdd 4 i))) = gS (inr i) := fun i => rfl
  have q₂ : gS (inr 3) = gT (inr 2) := hpq₂
  have q₁ : gS (inr 0) = gT (inr 1) := (hk₂ (inr ⟨5, by omega⟩)).trans
    (hpq₁.trans (hk₂ (inr ⟨4, by omega⟩)).symm)
  have j₂ : B₀ (inr 3) + k = A (inr 2) + gT (inr 2) := by
    simp only [Fin.isValue, show (0 : Fin 4) - 1 = 3 from rfl, show (1 : Fin 4) - 1 = 0 from rfl,
      show (2 : Fin 4) - 1 = 1 from rfl, show (3 : Fin 4) - 1 = 2 from rfl] at *
    grind
  have P₁ := hdown₂ F₃ hP (by
    exact (eS 3).trans (j₂.trans (congrArg₂ (· + ·) (eT 2) (fT 2)).symm))
  have P₀ := hdown₁ _ P₁ (by
    refine (eS 0).trans (Eq.trans ?_ (congrArg₂ (· + ·) (eT 1)
      ((hk₂ (inr ⟨4, by omega⟩)).symm.trans (fT 1))).symm)
    rw [hk]
    grind)
  refine ⟨_, P₀, fun i j h => ?_⟩
  obtain rfl := (turn_inr_four _ i j).1 h
  have gi : ∀ i : Fin 4, g (inr i) = g₂ (inr (⟨(i : ℕ), by omega⟩ : Fin (2 + 2 + 2 + 2))) :=
    fun i => ((hk₁ (inr i)).symm.trans (hk₂ _).symm).trans rfl
  show F₃ (inr ⟨((i - 1 : Fin 4) : ℕ), by omega⟩) = F₃ (inr ⟨(i : ℕ), by omega⟩) + g (inr i)
  rw [gi]
  simp only [Fin.isValue, show (0 : Fin 4) - 1 = 3 from rfl, show (1 : Fin 4) - 1 = 0 from rfl,
    show (2 : Fin 4) - 1 = 1 from rfl, show (3 : Fin 4) - 1 = 2 from rfl] at a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  fin_cases i
  · show F₃ (inr (sumOrder (Fin.castAdd 4 3))) = F₃ (inr (sumOrder (Fin.castAdd 4 0))) +
      g₂ (inr (sumOrder (Fin.castAdd 4 0)))
    rw [eT, eT, fT]; exact a₀
  · show F₃ (inr (sumOrder (Fin.castAdd 4 0))) = F₃ (inr (sumOrder (Fin.natAdd 4 1))) +
      g₂ (inr (sumOrder (Fin.natAdd 4 1)))
    rw [eT, eS, fS]
    grind
  · show F₃ (inr (sumOrder (Fin.natAdd 4 1))) = F₃ (inr (sumOrder (Fin.natAdd 4 2))) +
      g₂ (inr (sumOrder (Fin.natAdd 4 2)))
    rw [eS, eS, fS]
    grind
  · show F₃ (inr (sumOrder (Fin.natAdd 4 2))) = F₃ (inr (sumOrder (Fin.castAdd 4 3))) +
      g₂ (inr (sumOrder (Fin.castAdd 4 3)))
    rw [eT, eS, fT]
    grind

/-- The numerator closure of a planar tangle is planar. -/
theorem IsPlanar.numeratorClosure {T : UnorientedVirtualTangleDiagram 4} (hT : T.IsPlanar) :
    T.numeratorClosure.IsPlanar := by
  refine (isPlanar_toUnorientedDiagram _).2 (isPlanar_of_potential fun g hg => ?_)
  obtain ⟨g₁, hg₁, hk₁, hpq₁, hdown₁⟩ := IsEdgeCycle.exists_of_joinLastEnds
    (J := T.joinLastEnds (b := 2)) (g := g) hg
  obtain ⟨g₂, hg₂, hk₂, hpq₂, hdown₂⟩ := IsEdgeCycle.exists_of_joinLastEnds
    (J := T) (g := g₁) hg₁
  obtain ⟨A, hA, hr⟩ := hT.exists_potential hg₂
  have a₁ := hr 1 0 rfl
  have a₃ := hr 3 2 rfl
  have P₁ := hdown₂ A hA (by
    show A (inr 3) = A (inr 2) + g₂ (inr 2)
    have q : g₂ (inr 3) = g₂ (inr 2) := hpq₂
    grind)
  have P₀ := hdown₁ _ P₁ (by
    show A (inr 1) = A (inr 0) + g₁ (inr (0 : Fin 2))
    have q : g₂ (inr 1) = g₂ (inr 0) :=
      (hk₂ (inr (1 : Fin 2))).trans (hpq₁.trans (hk₂ (inr (0 : Fin 2))).symm)
    have q' : g₂ (inr 0) = g₁ (inr (0 : Fin 2)) := hk₂ (inr (0 : Fin 2))
    grind)
  exact ⟨_, P₀, fun i => i.elim0⟩

/-- A single crossing is a planar tangle. -/
theorem isPlanar_singleCrossing : ∀ p, (singleCrossing p).IsPlanar := by
  unfold IsPlanar
  decide

/-- Turning the four ends of a planar tangle round the disc keeps it planar. -/
theorem IsPlanar.renumberEnds_addRight {T : UnorientedVirtualTangleDiagram 4} (hT : T.IsPlanar)
    (k : Fin 4) : (T.renumberEnds (Equiv.addRight k)).IsPlanar := by
  refine isPlanar_of_potential fun g hg => ?_
  obtain ⟨hg', hdown⟩ := isEdgeCycle_renumberEnds hg
  obtain ⟨F, hF, hr⟩ := hT.exists_potential hg'
  let F' : (Fin T.numCrossings × Fin 4) ⊕ Fin 4 → ZMod 2 :=
    fun x => F (Sum.map id (Equiv.addRight k).symm x)
  have hFF : (fun x => F' (Sum.map id (Equiv.addRight k) x)) = F := by
    funext x; rcases x with x | i <;> simp [F']
  refine ⟨F', hdown F' (hFF ▸ hF), fun i j h => ?_⟩
  obtain rfl := (turn_inr_four _ i j).1 h
  have step : ∀ k i : Fin 4,
      (Equiv.addRight k).symm (i - 1) = (Equiv.addRight k).symm i - 1 := by decide
  have := hr _ _ ((turn_inr_four T ((Equiv.addRight k).symm i) _).2 (step k i))
  exact this.trans (congrArg (fun a => F (inr ((Equiv.addRight k).symm i)) + g (inr a))
    ((Equiv.addRight k).apply_symm_apply i))

/-- The tangle of two horizontal arcs is planar. -/
theorem isPlanar_zeroTangle : zeroTangle.IsPlanar := by
  unfold IsPlanar
  decide

/-- Bands of crossings and rational tangles are planar. -/
theorem isPlanar_rationalTangle (l : List ℤ) : (rationalTangle l).IsPlanar := by
  have hband : ∀ z : ℤ, (integerTangle z).IsPlanar := fun z => by
    suffices ∀ n, ((fun T : UnorientedVirtualTangleDiagram 4 =>
        T.sum (singleCrossing (decide (0 < z))))^[n] zeroTangle).IsPlanar from this _
    intro n
    induction n with
    | zero => exact isPlanar_zeroTangle
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.sum (isPlanar_singleCrossing _)
  suffices ∀ e, (rationalTangleAux e l).IsPlanar from this true
  induction l with
  | nil => exact Bool.rec isPlanar_zeroTangle (isPlanar_zeroTangle.renumberEnds_addRight 1)
  | cons a l ih =>
    exact Bool.rec (((ih true).renumberEnds_addRight _).sum (hband _) |>.renumberEnds_addRight 1)
      ((ih false).sum (hband a))

end Canon.UnorientedVirtualTangleDiagram
