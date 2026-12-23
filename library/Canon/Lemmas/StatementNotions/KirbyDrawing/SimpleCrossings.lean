/-
The crossing of two bundles of strands as a composite of simple crossings.
-/
import Canon.Lemmas.StatementNotions.DiagramDots
import Canon.Lemmas.StatementNotions.RelativeCobordism.DiagramCrossings
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnArcs
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnClasses
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnDirections
import Canon.Lemmas.Tangle.Ribbon.FTBraid
import Canon.StatementNotions.DrawnTangle

/-!
# Composites of simple crossings

The crossing of two bundles of strands and the composite of crossings of two strands have the same
crossings, the same arcs and the same classes of framed tangles.

## Main results

* `StatementNotions.simpleCrossings_induction`: what holds for parallel strands, for crossings of two
  strands and for composites holds for crossings of bundles.
* `StatementNotions.drawsClass_simpleCrossings`, `StatementNotions.DrawsClass.of_simpleCrossings`.
* `StatementNotions.arcLabels_simpleCrossings`.
-/

open CategoryTheory MonoidalCategory Kirby TangleB
open FurtherTheory.KirbyArcs (arcLabels)

namespace StatementNotions

variable {o : Bool} {m n : ℕ}

/-! ### Crossings and dotted unknots -/

theorem numDots_simpleCrossings (o : Bool) (m n : ℕ) : numDots (simpleCrossings o m n) = 0 := by
  have h₁ : numDots (KirbyDiagram.bundleCrossing o 1 1) = 0 := by cases o <;> rfl
  have h₂ (m : ℕ) : numDots (strandCrossings o m) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [strandCrossings, numDots, ih, h₁]
  have h₃ {p q : ℕ} (h : p = q) : numDots (KirbyDiagram.strands h) = 0 := by
    subst h
    rfl
  induction n with
  | zero => exact h₃ _
  | succ n ih => simp [simpleCrossings, numDots, ih, h₂, h₃]

theorem numCrossings_simpleCrossings (o : Bool) (m n : ℕ) :
    numCrossings (simpleCrossings o m n) = m * n := by
  have h₁ : numCrossings (KirbyDiagram.bundleCrossing o 1 1) = 1 := by cases o <;> rfl
  have h₂ (m : ℕ) : numCrossings (strandCrossings o m) = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [strandCrossings, numCrossings, ih, h₁, add_comm]
  have h₃ {p q : ℕ} (h : p = q) : numCrossings (KirbyDiagram.strands h) = 0 := by
    subst h
    rfl
  induction n with
  | zero => exact h₃ _
  | succ n ih => simp [simpleCrossings, numCrossings, ih, h₂, h₃, mul_add]

/-! ### Directions -/

theorem hasDirections_strandCrossings {v w : List Bool}
    (h : HasDirections (strandCrossings o m) v w) :
    ∃ x t, x.length = m ∧ v = x ++ [t] ∧ w = t :: x := by
  induction m generalizing v w with
  | zero =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 h
    exact ⟨[], t, rfl, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨_, ⟨x, y, _, y', rfl, rfl, ⟨rfl, hx⟩, hy⟩, z, z', u, _, e, rfl, hz, rfl, hz'⟩ := h
    obtain ⟨x', t, hx', rfl, rfl⟩ := ih hz
    obtain ⟨s, t', rfl, rfl⟩ : ∃ s t', y = [s, t'] ∧ y' = [t', s] := by
      cases o <;> obtain ⟨p, q, hp, hq, rfl, rfl⟩ := hy <;>
        obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hp <;>
          obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hq
      exacts [⟨q, p, rfl, rfl⟩, ⟨p, q, rfl, rfl⟩]
    obtain ⟨s', rfl⟩ := List.length_eq_one_iff.1 hz'
    obtain ⟨rfl, e⟩ := List.append_inj (e.trans (List.append_assoc _ _ _)) (hx.trans hx'.symm)
    obtain ⟨rfl, rfl⟩ : t' = t ∧ s = s' := by simpa using e
    exact ⟨x ++ [s], t', by simp [hx], by simp, rfl⟩

theorem hasDirections_simpleCrossings {v w : List Bool}
    (h : HasDirections (simpleCrossings o m n) v w) :
    ∃ x y, x.length = m ∧ y.length = n ∧ v = x ++ y ∧ w = y ++ x := by
  induction n generalizing v w with
  | zero =>
    obtain ⟨rfl, hv⟩ := (hasDirections_comp_strands (KirbyDiagram.id m) (Nat.zero_add m).symm).1
      ⟨v, ⟨rfl, h.length.1⟩, h⟩
    exact ⟨v, [], hv, rfl, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨_, ⟨x, y, x', _, rfl, rfl, hx, rfl, hy⟩, h⟩ := h
    rw [hasDirections_comp_strands] at h
    obtain ⟨z, z', _, u, e, rfl, ⟨rfl, hz⟩, hz'⟩ := h
    obtain ⟨p, q, hp, hq, rfl, rfl⟩ := ih hx
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hy
    obtain ⟨r, t', hr, rfl, rfl⟩ := hasDirections_strandCrossings hz'
    rw [List.append_assoc] at e
    obtain ⟨rfl, e₁⟩ := List.append_inj e (hq.trans hz.symm)
    obtain ⟨rfl, e₂⟩ := List.append_inj e₁ (hp.trans hr.symm)
    obtain rfl : t = t' := by simpa using e₂
    exact ⟨p, q ++ [t], hp, by simp [hq], by simp, by simp⟩

/-! ### Classes of framed tangles -/

section Induction

variable {P : ∀ {a b : ℕ}, KirbyDiagram a b → ∀ {v w : FT}, (v ⟶ w) → Prop}
  (hid : ∀ v : List Bool, P (KirbyDiagram.id v.length) (𝟙 (FT.of v)))
  (hcomp : ∀ {a b c : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram b c} {u v w : FT} {F : u ⟶ v}
    {G : v ⟶ w}, P D F → P E G → P (D.comp E) (F ≫ G))
  (htensor : ∀ {a b c d : ℕ} {D : KirbyDiagram a b} {E : KirbyDiagram c d} {v w v' w' : FT}
    {F : v ⟶ w} {G : v' ⟶ w'}, P D F → P E G → P (D.tensor E) (F ⊗ₘ G))
  (hcross : ∀ s t : Bool, P (KirbyDiagram.bundleCrossing o 1 1) (FT.braid o [s] [t]))

include hid hcomp htensor hcross

theorem strandCrossings_induction (t : Bool) {v : List Bool} (hv : v.length = m) :
    P (strandCrossings o m) ((FT.braidedOf o).braiding (FT.of v) (FT.of [t])).hom := by
  have hc {a b : ℕ} {D : KirbyDiagram a b} {v w v' w' : FT} {F : v ⟶ w} (e : v' = v) (e' : w = w')
      (h : P D F) : P D (eqToHom e ≫ F ≫ eqToHom e') := by
    subst e e'
    simpa using h
  let := FT.braidedOf o
  induction m generalizing v with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hv
    have h : P (KirbyDiagram.id 1) ((λ_ (FT.of [t])).hom ≫ 𝟙 _ ≫ (ρ_ (FT.of [t])).inv) :=
      hc rfl (List.append_nil [t]).symm (hid [t])
    rw [Category.id_comp, ← braiding_tensorUnit_left] at h
    exact h
  | succ m ih =>
    obtain ⟨v, s, rfl⟩ : ∃ v' s, v = v' ++ [s] := by
      rcases v.eq_nil_or_concat with rfl | ⟨v', s, rfl⟩
      · simp at hv
      · exact ⟨v', s, by simp⟩
    replace hv : v.length = m := by simpa using hv
    have h₁ : P (KirbyDiagram.id m) (𝟙 (FT.of v)) := hv ▸ hid v
    have h₂ : P (KirbyDiagram.bundleCrossing o 1 1) (β_ (FT.of [s]) (FT.of [t])).hom :=
      FT.braidedOf_braiding_hom o _ _ ▸ hcross s t
    have h₃ : P ((KirbyDiagram.id m).tensor (KirbyDiagram.bundleCrossing o 1 1))
        ((α_ (FT.of v) (FT.of [s]) (FT.of [t])).hom ≫
          (𝟙 _ ⊗ₘ (β_ (FT.of [s]) (FT.of [t])).hom) ≫
            (α_ (FT.of v) (FT.of [t]) (FT.of [s])).inv) :=
      hc (List.append_assoc v [s] [t]) (List.append_assoc v [t] [s]).symm (htensor h₁ h₂)
    have h₄ : P ((strandCrossings o m).tensor (KirbyDiagram.id 1))
        (𝟙 _ ≫ ((β_ (FT.of v) (FT.of [t])).hom ⊗ₘ 𝟙 _) ≫
          (α_ (FT.of [t]) (FT.of v) (FT.of [s])).hom) :=
      hc rfl (List.append_assoc [t] v [s]) (htensor (ih hv) (hid [s]))
    refine (?_ : _ = (β_ (FT.of v ⊗ FT.of [s]) (FT.of [t])).hom) ▸ hcomp h₃ h₄
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp

/-- **What holds for parallel strands, for crossings of two strands and for composites holds for
crossings of bundles.** -/
theorem simpleCrossings_induction {v w : List Bool} (hv : v.length = m) (hw : w.length = n) :
    P (simpleCrossings o m n) ((FT.braidedOf o).braiding (FT.of v) (FT.of w)).hom := by
  have hc {a b : ℕ} {D : KirbyDiagram a b} {v w v' w' : FT} {F : v ⟶ w} (e : v' = v) (e' : w = w')
      (h : P D F) : P D (eqToHom e ≫ F ≫ eqToHom e') := by
    subst e e'
    simpa using h
  have hs {a b : ℕ} (h : a = b) {v : List Bool} (hv : v.length = a) :
      P (KirbyDiagram.strands h) (𝟙 (FT.of v)) := by
    subst h hv
    exact hid v
  let := FT.braidedOf o
  induction n generalizing w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hw
    have h : P (simpleCrossings o m 0) ((ρ_ (FT.of v)).hom ≫ 𝟙 _ ≫ (λ_ (FT.of v)).inv) :=
      hc (List.append_nil v) rfl (hs _ hv)
    rw [Category.id_comp, ← braiding_tensorUnit_right] at h
    exact h
  | succ n ih =>
    obtain ⟨w, t, rfl⟩ : ∃ w' t, w = w' ++ [t] := by
      rcases w.eq_nil_or_concat with rfl | ⟨w', t, rfl⟩
      · simp at hw
      · exact ⟨w', t, by simp⟩
    replace hw : w.length = n := by simpa using hw
    have h₁ : P (KirbyDiagram.id n) (𝟙 (FT.of w)) := hw ▸ hid w
    have h₂ : P ((simpleCrossings o m n).tensor (KirbyDiagram.id 1))
        ((α_ (FT.of v) (FT.of w) (FT.of [t])).inv ≫ ((β_ (FT.of v) (FT.of w)).hom ⊗ₘ 𝟙 _) ≫
          (α_ (FT.of w) (FT.of v) (FT.of [t])).hom) :=
      hc (List.append_assoc v w [t]).symm (List.append_assoc w v [t]) (htensor (ih hw) (hid [t]))
    have h₃ : P (((KirbyDiagram.id n).tensor (strandCrossings o m)).comp
        (KirbyDiagram.strands (Nat.add_assoc n 1 m).symm))
        (𝟙 _ ≫ ((𝟙 _ ⊗ₘ (β_ (FT.of v) (FT.of [t])).hom) ≫ 𝟙 _) ≫
          (α_ (FT.of w) (FT.of [t]) (FT.of v)).inv) :=
      hc rfl (List.append_assoc w [t] v).symm (hcomp (htensor h₁ (strandCrossings_induction hid
        hcomp htensor hcross t hv)) (hs (Nat.add_assoc n 1 m).symm (v := w ++ ([t] ++ v))
          (by simp [hv, hw, add_comm])))
    refine (?_ : _ = (β_ (FT.of v) (FT.of w ⊗ FT.of [t])).hom) ▸ hcomp h₂ h₃
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp

end Induction

theorem drawsClass_bundleCrossing (o : Bool) {v w : List Bool} (hv : v.length = m)
    (hw : w.length = n) : DrawsClass (KirbyDiagram.bundleCrossing o m n) (FT.braid o v w) := by
  subst hv hw
  cases o
  exacts [.crossingInv w v, .crossing v w]

/-- The composite of simple crossings draws the class of the crossing of bundles. -/
theorem drawsClass_simpleCrossings (o : Bool) {v w : List Bool} (hv : v.length = m)
    (hw : w.length = n) : DrawsClass (simpleCrossings o m n) (FT.braid o v w) :=
  FT.braidedOf_braiding_hom o v w ▸ simpleCrossings_induction (P := DrawsClass) .id .comp .tensor
    (fun _ _ => drawsClass_bundleCrossing o rfl rfl) hv hw

/-- What the composite of simple crossings draws is drawn by the crossing of bundles. -/
theorem DrawsClass.of_simpleCrossings {v w : FT} {F : v ⟶ w}
    (h : DrawsClass (simpleCrossings o m n) F) :
    ∃ G : v ⟶ w, DrawsClass (KirbyDiagram.bundleCrossing o m n) G ∧
      FramedHom.HasSameFraming G F := by
  obtain ⟨x, y, hx, hy, rfl, rfl⟩ := hasDirections_simpleCrossings h.hasDirections
  exact ⟨FT.braid o x y, drawsClass_bundleCrossing o hx hy,
    (drawsClass_simpleCrossings o hx hy).hasSameFraming h⟩

/-- The composite of simple crossings joins the ends which the crossing of bundles joins. -/
theorem arcLabels_simpleCrossings {α : Type*} [Nonempty α] (x y : List α) :
    arcLabels (simpleCrossings o m n) x y ↔
      arcLabels (KirbyDiagram.bundleCrossing o m n) x y := by
  have hm := List.length_replicate (n := m) (a := true)
  have hn := List.length_replicate (n := n) (a := true)
  exact (drawsClass_simpleCrossings o hm hn).admits_iff.symm.trans
    (drawsClass_bundleCrossing o hm hn).admits_iff

end StatementNotions
