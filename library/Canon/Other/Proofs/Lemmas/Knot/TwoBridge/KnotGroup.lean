import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalLabelling
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Dihedral

/-!
# The group of a two-bridge knot

A knot diagram whose unoriented code is the denominator closure of a rational tangle has a
Wirtinger group with two generators, conjugate to meridians or their inverses, and one relation,
which says that the meridians the half twists bring to the two left ends are inverse.

## Main results

* `Canon.LinkDiagram.exists_pair_of_denominatorClosure`
-/

noncomputable section

namespace Canon

open Sum Function

variable {G : Type*} [Group G]

namespace UnorientedVirtualTangleDiagram

theorem map_halfTwist_zpow {H : Type*} [Group H] (φ : G →* H) (k : ℤ) (x : G × G) :
    Prod.map φ φ ((halfTwist ^ k) x) = (halfTwist ^ k) (Prod.map φ φ x) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    simp only [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp [halfTwist]
  | pred i ih =>
    simp only [zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def]
    simp [halfTwist]

theorem map_addBand {H : Type*} [Group H] (φ : G →* H) (a : ℤ) (e : Fin 4 → G) :
    φ ∘ addBand a e = addBand a (φ ∘ e) := by
  have h := map_halfTwist_zpow φ (-a) (e 1, e 2)
  funext i
  fin_cases i <;> first | rfl | exact congrArg Prod.fst h | exact congrArg Prod.snd h

/-- The meridians at the ends of a rational tangle are natural. -/
theorem map_pairEnds {H : Type*} [Group H] (φ : G →* H) :
    ∀ (h : Bool) (l : List ℤ) (x : G × G), φ ∘ pairEnds h l x = pairEnds h l (φ x.1, φ x.2)
  | true, [], x => by funext i; fin_cases i <;> simp [pairEnds]
  | false, [], x => by funext i; fin_cases i <;> simp [pairEnds]
  | true, a :: l, x => by
    simp only [pairEnds]
    rw [map_addBand, map_pairEnds φ false l]
  | false, a :: l, x => by
    simp only [pairEnds]
    rw [← Function.comp_assoc, map_addBand, ← Function.comp_assoc, map_pairEnds φ true l]

/-- The relation of a two-bridge knot: the two left ends of the tangle have inverse meridians. -/
def TwoBridgeRelation (l : List ℤ) (x : G × G) : Prop :=
  pairEnds true l x 3 = (pairEnds true l x 0)⁻¹

/-- The two right ends then have inverse meridians too. -/
theorem TwoBridgeRelation.right {l : List ℤ} {x : G × G} (h : TwoBridgeRelation l x) :
    pairEnds true l x 2 = (pairEnds true l x 1)⁻¹ := by
  have h₁ := pairEnds_prod true l x
  rw [h, mul_assoc ((pairEnds true l x 0)⁻¹), mul_assoc, inv_mul_eq_one] at h₁
  exact eq_inv_of_mul_eq_one_left (mul_eq_right.1 h₁.symm)

theorem forall_addBand {P : G → Prop} (hconj : ∀ d y, P y → P (d * y * d⁻¹)) (a : ℤ)
    {e : Fin 4 → G} (h : ∀ i, P (addBand a e i)) : ∀ i, P (e i) := by
  have key : ∀ (k : ℤ) (x : G × G), P x.1 → P x.2 →
      P ((halfTwist ^ k) x).1 ∧ P ((halfTwist ^ k) x).2 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact fun x h₁ h₂ => ⟨h₁, h₂⟩
    | succ i ih =>
      intro x h₁ h₂
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact ih _ h₂ (hconj _ _ h₁)
    | pred i ih =>
      intro x h₁ h₂
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      refine ih _ ?_ h₁
      simpa [halfTwist, Equiv.Perm.inv_def] using hconj x.1⁻¹ _ h₂
  intro i
  rw [show e = addBand (-a) (addBand a e) by rw [addBand_addBand, neg_add_cancel, addBand_zero]]
  obtain ⟨h₁, h₂⟩ := key (-(-a)) (addBand a e 1, addBand a e 2) (h 1) (h 2)
  fin_cases i
  exacts [h 0, h₁, h₂, h 3]

/-- A property stable under conjugation that holds of the meridians at the four ends holds of the
pair they come from. -/
theorem forall_pairEnds {P : G → Prop} (hconj : ∀ d y, P y → P (d * y * d⁻¹)) :
    ∀ (b : Bool) (l : List ℤ) (x : G × G), (∀ i, P (pairEnds b l x i)) → P x.1 ∧ P x.2
  | true, [], x, h => ⟨h 0, h 1⟩
  | false, [], x, h => ⟨h 0, h 2⟩
  | true, a :: l, x, h => forall_pairEnds hconj false l x (forall_addBand hconj a h)
  | false, a :: l, x, h => by
    refine forall_pairEnds hconj true l x fun i => ?_
    have h' := forall_addBand hconj (-a) (e := pairEnds true l x ∘ (· + 1))
      (fun j => by simpa [pairEnds] using h (j + 1)) (i - 1)
    simpa using h'

theorem MeridianRule.add_two {v : Fin 4 → G} (h : MeridianRule v) :
    MeridianRule fun s => v (s + 2) :=
  ⟨show v 1 = (v 3)⁻¹ by rw [h.1, inv_inv],
    show v 0 = (v 3)⁻¹ * (v 2)⁻¹ * v 3 by rw [h.1, h.2]; simp [mul_assoc]⟩

/-- The ends removed by a join carry the inverse of a value that stays, unless they close up a
circle. -/
theorem IsMeridianLabelling.forall_keep {b : ℕ} {J : UnorientedVirtualTangleDiagram (b + 2)}
    {f : J.Place → G} (hf : J.IsMeridianLabelling f)
    (hne : J.edge (inr ⟨b, by omega⟩) ≠ inr ⟨b + 1, by omega⟩) {P : G → Prop}
    (hP : ∀ y, P y → P y⁻¹) (h : ∀ x, P (f (keepEnds _ x))) : ∀ z, P (f z) := by
  have hkept : ∀ z : J.Place, z ≠ inr ⟨b, by omega⟩ → z ≠ inr ⟨b + 1, by omega⟩ → P (f z) :=
    fun z h₁ h₂ => by
      obtain ⟨x, hx⟩ : ∃ x : (Fin J.numCrossings × Fin 4) ⊕ Fin b, keepEnds _ x = z := by
        rcases z with y | i
        · exact ⟨inl y, rfl⟩
        · refine ⟨inr ⟨i, ?_⟩, rfl⟩
          by_contra hi
          rcases (show (i : ℕ) = b ∨ (i : ℕ) = b + 1 by omega) with e | e
          exacts [h₁ (congrArg inr (Fin.ext e)), h₂ (congrArg inr (Fin.ext e))]
      exact hx ▸ h x
  intro z
  by_cases h₁ : z = inr ⟨b, by omega⟩
  · subst h₁
    rw [← J.edge_edge (inr _), hf.edge]
    exact hP _ (hkept _ (J.edge_ne _) hne)
  by_cases h₂ : z = inr ⟨b + 1, by omega⟩
  · subst h₂
    rw [← J.edge_edge (inr _), hf.edge]
    exact hP _ (hkept _ (fun e => hne (by rw [← e, J.edge_edge])) (J.edge_ne _))
  exact hkept z h₁ h₂

/-- Labellings of a renumbered code. -/
theorem isMeridianLabelling_renumberEnds_iff {b b' : ℕ} {T : UnorientedVirtualTangleDiagram b}
    {σ : Fin b ≃ Fin b'} {f : (T.renumberEnds σ).Place → G} :
    (T.renumberEnds σ).IsMeridianLabelling f ↔
      T.IsMeridianLabelling (f ∘ Equiv.sumCongr (Equiv.refl _) σ) := by
  set φ := Equiv.sumCongr (Equiv.refl (Fin T.numCrossings × Fin 4)) σ
  refine ⟨fun h => ⟨fun x => ?_, h.rule⟩, fun h => ⟨fun x => ?_, h.rule⟩⟩
  · exact (congrArg f (show φ (T.edge x) = (φ.permCongr T.edge) (φ x) by
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply])).trans (h.edge (φ x))
  · obtain ⟨y, rfl⟩ := φ.surjective x
    exact (congrArg f (show φ.permCongr T.edge (φ y) = φ (T.edge y) by
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply])).trans (h.edge y)

/-- The ends of a tangle in the order in which the denominator closure joins them. -/
private def closureOrder : Fin 4 ≃ Fin 4 where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := by decide
  right_inv := by decide

end UnorientedVirtualTangleDiagram

namespace UnorientedDiagram

open UnorientedVirtualTangleDiagram (MeridianRule)

/-- A labelling of the slots of an unoriented diagram by meridians. -/
structure IsMeridianLabelling (U : UnorientedDiagram) (f : Fin U.numCrossings × Fin 4 → G) :
    Prop where
  edge : ∀ x, f (U.edge x) = (f x)⁻¹
  rule : ∀ c, MeridianRule fun s => f (c, s)

end UnorientedDiagram

namespace LinkDiagram

open UnorientedVirtualTangleDiagram

variable {D : LinkDiagram}

/-- Whether the strand leaves a crossing at a slot. -/
private def leaves (D : LinkDiagram) (x : Fin D.numCrossings × Fin 4) : Bool :=
  ![false, D.isPositive x.1, true, !D.isPositive x.1] x.2

/-- Passes between the meridian of the oriented strand and that of the strand run into the
crossing. -/
def inwardMeridians (D : LinkDiagram) (g : Fin D.numCrossings × Fin 4 → G) :
    Fin D.numCrossings × Fin 4 → G :=
  fun x => if D.leaves x then (g x)⁻¹ else g x

theorem inwardMeridians_inwardMeridians (g : Fin D.numCrossings × Fin 4 → G) :
    D.inwardMeridians (D.inwardMeridians g) = g := by
  funext x
  simp only [inwardMeridians]
  split_ifs <;> simp

theorem isMeridianLabelling_inwardMeridians_iff {g : Fin D.numCrossings × Fin 4 → G} :
    D.toUnorientedDiagram.IsMeridianLabelling (D.inwardMeridians g) ↔ D.IsWirtingerLabelling g := by
  have hedge : ∀ x, D.leaves (D.edge x) = !D.leaves x := D.edge_outgoing
  constructor
  · intro h
    refine ⟨fun x => ?_, fun c => ?_, fun c => ?_⟩
    · have := h.edge x
      simp only [inwardMeridians, hedge] at this
      cases hx : D.leaves x <;> simp [hx] at this <;> exact this
    · have := (h.rule c).1
      cases hc : D.isPositive c <;> simp [inwardMeridians, leaves, hc] at this <;> simp [this]
    · obtain ⟨h₁, h₂⟩ := h.rule c
      cases hc : D.isPositive c <;> simp [inwardMeridians, leaves, hc] at h₁ h₂ <;>
        simp only [Bool.false_eq_true, if_false, if_true] <;> rw [← inv_inv (g (c, 2)), h₂] <;>
        simp [mul_assoc]
  · intro h
    refine ⟨fun x => ?_, fun c => ?_⟩
    · show (if D.leaves (D.edge x) then (g (D.edge x))⁻¹ else g (D.edge x)) = _
      rw [hedge, h.edge]
      cases hx : D.leaves x <;> simp [inwardMeridians, hx]
    · have h₁ := h.upper c
      have h₂ := h.lower c
      cases hc : D.isPositive c <;> simp [hc] at h₂ <;>
        simp [MeridianRule, inwardMeridians, leaves, hc, h₁, h₂, mul_assoc]

/-- Labellings of a diagram and of an isomorphic code correspond. -/
theorem isMeridianLabelling_comp_iso {U U' : UnorientedDiagram}
    {e : Fin U.numCrossings ≃ Fin U'.numCrossings} {r : Fin U.numCrossings → Bool}
    (hφ : ∀ x, ((e (U.edge x).1, (U.edge x).2 + if r (U.edge x).1 then 2 else 0) :
        Fin U'.numCrossings × Fin 4) = U'.edge (e x.1, x.2 + if r x.1 then 2 else 0))
    {f : Fin U'.numCrossings × Fin 4 → G} :
    U.IsMeridianLabelling (fun x => f (e x.1, x.2 + if r x.1 then 2 else 0)) ↔
      U'.IsMeridianLabelling f := by
  have hsurj : ∀ y : Fin U'.numCrossings × Fin 4,
      ∃ x : Fin U.numCrossings × Fin 4, (e x.1, x.2 + if r x.1 then 2 else 0) = y := fun y =>
    ⟨(e.symm y.1, y.2 - if r (e.symm y.1) then 2 else 0), by simp⟩
  constructor
  · intro h
    refine ⟨fun y => ?_, fun c => ?_⟩
    · obtain ⟨x, rfl⟩ := hsurj y
      rw [← hφ]
      exact h.edge x
    · have := h.rule (e.symm c)
      simp only [Equiv.apply_symm_apply] at this
      cases hr : r (e.symm c) <;> simp [hr] at this
      · exact this
      · convert this.add_two using 2 with s
        congr 2
        revert s; decide
  · intro h
    refine ⟨fun x => by simp only [hφ]; exact h.edge _, fun c => ?_⟩
    cases hr : r c
    · simpa [hr] using h.rule (e c)
    · simpa [hr] using (h.rule (e c)).add_two

variable {T : UnorientedVirtualTangleDiagram 4}

/-- The group of a knot diagram with crossings whose code closes up a rational tangle: two
generators `a`, `b`, each conjugate to a meridian or its inverse, and the relation of the
tangle. -/
theorem exists_pair_of_denominatorClosure {l : List ℤ} (hD : D.IsKnotDiagram)
    (x₀ : Fin D.numCrossings × Fin 4)
    (hiso : D.toUnorientedDiagram.IsIso (denominatorClosure (rationalTangle l))) :
    ∃ a b : D.WirtingerGroup,
      TwoBridgeRelation l (a, b) ∧
      (∀ z ∈ ({a, b} : Set D.WirtingerGroup), IsConj z (D.arcGen x₀) ∨ IsConj z (D.arcGen x₀)⁻¹) ∧
      (∀ (H : Type) [Group H] (φ ψ : D.WirtingerGroup →* H), φ a = ψ a → φ b = ψ b → φ = ψ) ∧
      ∀ (H : Type) [Group H] (u v : H), TwoBridgeRelation l (u, v) →
        ∃ φ : D.WirtingerGroup →* H, φ a = u ∧ φ b = v := by
  set T := rationalTangle l
  set T₁ := T.renumberEnds closureOrder
  set T₂ := T₁.joinLastEnds (b := 2)
  set U := denominatorClosure T
  obtain ⟨hcirc, e, r, hφ⟩ := hiso
  have hfree : D.numFreeCircles = 0 := (rel_of_isKnotDiagram hD x₀ x₀).1
  have hU : U.numFreeCircles = 0 := hcirc ▸ hfree
  change T.numFreeCircles + (if T₁.edge (inr ⟨2, by omega⟩) = inr ⟨3, by omega⟩ then 1 else 0) +
    (if T₂.edge (inr ⟨0, by omega⟩) = inr ⟨1, by omega⟩ then 1 else 0) = 0 at hU
  have hne₁ : T₁.edge (inr ⟨2, by omega⟩) ≠ inr ⟨2 + 1, by omega⟩ := fun h => by
    rw [if_pos h] at hU; omega
  have hne₂ : T₂.edge (inr ⟨0, by omega⟩) ≠ inr ⟨0 + 1, by omega⟩ := fun h => by
    rw [if_pos h] at hU; omega
  set φ : Fin D.numCrossings × Fin 4 → Fin U.numCrossings × Fin 4 :=
    fun x => (e x.1, x.2 + if r x.1 then 2 else 0)
  -- the labelling of the tangle given by a labelling of the diagram
  have htoT : ∀ {H : Type} [Group H] {g : Fin D.numCrossings × Fin 4 → H},
      D.IsWirtingerLabelling g → ∃ f : T.Place → H, T.IsMeridianLabelling f ∧
        f (inr 3) = (f (inr 0))⁻¹ ∧
        (∀ x, f (inl (φ x)) = D.inwardMeridians g x) ∧
        ∀ P : H → Prop, (∀ y, P y → P y⁻¹) → (∀ x, P (f (inl x))) → ∀ z, P (f z) := by
    intro H _ g hg
    obtain ⟨fU, hfU, hfUφ⟩ : ∃ fU, U.IsMeridianLabelling fU ∧
        ∀ x, fU (φ x) = D.inwardMeridians g x := by
      refine ⟨fun y => D.inwardMeridians g (e.symm y.1, y.2 - if r (e.symm y.1) then 2 else 0),
        (isMeridianLabelling_comp_iso (fun x => hφ x)).1 ?_, fun x => by simp [φ]⟩
      simpa using isMeridianLabelling_inwardMeridians_iff.2 hg
    have h₀ : T₂.joinLastEnds.IsMeridianLabelling (Sum.elim fU fun i : Fin 0 => i.elim0) := by
      refine ⟨?_, hfU.rule⟩
      rintro (x | i)
      · have h := hfU.edge x
        change fU (Equiv.sumEmpty _ _ (T₂.joinLastEnds.edge (inl x))) = _ at h
        rcases hy : T₂.joinLastEnds.edge (inl x) with y | i
        · rw [hy] at h; exact h
        · exact i.elim0
      · exact i.elim0
    obtain ⟨f₂, hf₂, hp₂, hk₂⟩ := h₀.exists_of_join
    obtain ⟨f₁, hf₁, hp₁, hk₁⟩ := hf₂.exists_of_join
    refine ⟨f₁ ∘ Equiv.sumCongr (Equiv.refl _) closureOrder,
      isMeridianLabelling_renumberEnds_iff.1 hf₁, ?_, fun x => ?_, fun P hP h z => ?_⟩
    · have h0 : f₁ (inr 0) = f₂ (inr 0) := congrFun hk₁ (inr 0)
      have h1 : f₁ (inr 1) = f₂ (inr 1) := congrFun hk₁ (inr 1)
      exact h1.trans ((hp₂.trans (congrArg (·⁻¹) h0.symm)))
    · exact ((congrFun hk₁ (inl (φ x))).trans (congrFun hk₂ (inl (φ x)))).trans (hfUφ x)
    · refine hf₁.forall_keep hne₁ hP (fun y => ?_) _
      rw [show f₁ (keepEnds _ y) = f₂ y from congrFun hk₁ y]
      refine hf₂.forall_keep hne₂ hP (fun y => ?_) y
      rcases y with y | i
      · rw [show f₂ (keepEnds _ (inl y)) = f₁ (inl y) from (congrFun hk₁ (inl y)).symm]
        exact h y
      · exact i.elim0
  have hE : ∀ (H : Type) [Group H], T.HasEndValues (Set.range (pairEnds (G := H) true l)) :=
    fun H _ => hasEndValues_rationalTangleAux true l
  obtain ⟨f, hf, hf03, hfφ, hfP⟩ := htoT D.isWirtingerLabelling_arcGen
  obtain ⟨⟨a, b⟩, hab⟩ := (hE D.WirtingerGroup).mem hf
  have hrel : TwoBridgeRelation l (a, b) := by
    rw [TwoBridgeRelation, hab]
    exact hf03
  have hconj : ∀ x, IsConj (D.arcGen x) (D.arcGen x₀) := fun x =>
    D.isWirtingerLabelling_arcGen.isConj hD x x₀
  have hφsurj : Surjective φ := fun y =>
    ⟨(e.symm y.1, y.2 - if r (e.symm y.1) then 2 else 0), by simp [φ]⟩
  refine ⟨a, b, hrel, ?_, fun H _ χ ψ ha hb => ?_, fun H _ u v huv => ?_⟩
  · set P : D.WirtingerGroup → Prop :=
      fun z => IsConj z (D.arcGen x₀) ∨ IsConj z (D.arcGen x₀)⁻¹
    have hinv : ∀ y, P y → P y⁻¹ := by
      rintro y (h | h) <;> obtain ⟨c, hc⟩ := isConj_iff.1 h
      · exact .inr (isConj_iff.2 ⟨c, by rw [← hc]; simp [mul_assoc]⟩)
      · exact .inl (isConj_iff.2 ⟨c, by rw [← inv_inv (D.arcGen x₀), ← hc]; simp [mul_assoc]⟩)
    have hall : ∀ z, P (f z) := hfP P hinv fun y => by
      obtain ⟨x, rfl⟩ := hφsurj y
      rw [hfφ]
      simp only [inwardMeridians]
      split_ifs
      exacts [hinv _ (.inl (hconj x)), .inl (hconj x)]
    obtain ⟨hPa, hPb⟩ := forall_pairEnds (P := P) (fun d y h =>
      h.imp (fun h' => (isConj_iff.2 ⟨d, rfl⟩ : IsConj y _).symm.trans h')
        fun h' => (isConj_iff.2 ⟨d, rfl⟩ : IsConj y _).symm.trans h') true l (a, b)
      fun i => by rw [hab]; exact hall (inr i)
    rintro z (rfl | rfl)
    exacts [hPa, hPb]
  · have hlab : ∀ χ : D.WirtingerGroup →* H, T.IsMeridianLabelling (χ ∘ f) := fun χ =>
      ⟨fun x => by simp [hf.edge], fun c => ⟨by simp [(hf.rule c).1], by simp [(hf.rule c).2]⟩⟩
    have heq : χ ∘ f = ψ ∘ f := (hE H).ext (hlab χ) (hlab ψ) <| by
      show χ ∘ (f ∘ inr) = ψ ∘ (f ∘ inr)
      exact (congrArg (χ ∘ ·) hab.symm).trans ((map_pairEnds χ true l (a, b)).trans
        ((congrArg (pairEnds true l) (Prod.ext ha hb)).trans
          ((map_pairEnds ψ true l (a, b)).symm.trans (congrArg (ψ ∘ ·) hab))))
    refine WirtingerGroup.hom_ext (fun x => ?_) fun k => (Fin.cast hfree k).elim0
    have hx := congrFun heq (inl (φ x))
    simp only [comp_apply, hfφ, inwardMeridians] at hx
    split_ifs at hx
    · simpa using hx
    · exact hx
  · obtain ⟨f', hf', hfe⟩ := ((hE H).mem_iff _).1 ⟨(u, v), rfl⟩
    have h₁ : T₁.IsMeridianLabelling
        (f' ∘ (Equiv.sumCongr (Equiv.refl _) closureOrder).symm) := by
      refine isMeridianLabelling_renumberEnds_iff.2 ?_
      convert hf' using 1
      funext z
      exact congrArg f' (Equiv.symm_apply_apply _ z)
    have h₂ := h₁.join (b := 2) (by
      show f' (inr 2) = (f' (inr 1))⁻¹
      have e₁ := congrFun hfe 1
      have e₂ := congrFun hfe 2
      simp only [comp_apply] at e₁ e₂
      rw [e₁, e₂]
      exact huv.right)
    have h₃ := h₂.join (b := 0) (by
      show f' (inr 3) = (f' (inr 0))⁻¹
      have e₁ := congrFun hfe 0
      have e₂ := congrFun hfe 3
      simp only [comp_apply] at e₁ e₂
      rw [e₁, e₂]
      exact huv)
    have hgU : U.IsMeridianLabelling fun y => f' (inl y) := by
      refine ⟨fun y => ?_, hf'.rule⟩
      have h := h₃.edge (inl y)
      show f' (inl (Equiv.sumEmpty _ _ (T₂.joinLastEnds.edge (inl y)))) = _
      rcases hy : T₂.joinLastEnds.edge (inl y) with z | i
      · rw [hy] at h; exact h
      · exact i.elim0
    have hg : D.IsWirtingerLabelling (D.inwardMeridians fun x => f' (inl (φ x))) := by
      refine isMeridianLabelling_inwardMeridians_iff.1 ?_
      rw [inwardMeridians_inwardMeridians]
      exact (isMeridianLabelling_comp_iso (fun x => hφ x)).2 hgU
    set χ := hg.hom (fun k => (Fin.cast hfree k).elim0)
    have hlab : T.IsMeridianLabelling (χ ∘ f) :=
      ⟨fun x => by simp [hf.edge], fun c => ⟨by simp [(hf.rule c).1], by simp [(hf.rule c).2]⟩⟩
    have heq : ∀ x, χ (f (inl (φ x))) = f' (inl (φ x)) := fun x => by
      rw [hfφ]
      simp only [inwardMeridians, apply_ite χ, map_inv, χ, IsWirtingerLabelling.hom_arcGen]
      split_ifs <;> simp
    have hff : χ ∘ f = f' := by
      set σ := Equiv.sumCongr (Equiv.refl (Fin T.numCrossings × Fin 4)) closureOrder
      have hc₁ : T₁.IsMeridianLabelling ((χ ∘ f) ∘ σ.symm) := by
        refine isMeridianLabelling_renumberEnds_iff.2 ?_
        convert hlab using 1
        funext z
        exact congrArg (χ ∘ f) (Equiv.symm_apply_apply _ z)
      have hc₂ := hc₁.join (b := 2) (by
        show χ (f (inr 2)) = (χ (f (inr 1)))⁻¹
        rw [← map_inv, show f (inr 2) = (f (inr 1))⁻¹ by
          have e₁ := congrFun hab 1
          have e₂ := congrFun hab 2
          exact (e₂.symm.trans hrel.right).trans (congrArg (·⁻¹) e₁)])
      have key : (χ ∘ f) ∘ σ.symm = f' ∘ σ.symm := hc₁.eq_of_join h₁
        (hc₂.eq_of_join h₂ (funext fun z => by
          rcases z with y | i
          · obtain ⟨x, rfl⟩ := hφsurj y
            exact heq x
          · exact i.elim0) hne₂) hne₁
      exact σ.symm.surjective.injective_comp_right key
    refine ⟨χ, ?_⟩
    have := pairEnds_injective true l (show pairEnds true l (χ a, χ b) = pairEnds true l (u, v) from
      (map_pairEnds χ true l (a, b)).symm.trans
        ((congrArg (χ ∘ ·) hab).trans ((congrArg (· ∘ inr) hff).trans hfe)))
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end LinkDiagram

end Canon

end
