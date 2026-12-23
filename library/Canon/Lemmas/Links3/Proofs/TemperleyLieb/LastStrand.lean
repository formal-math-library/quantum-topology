import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapBeside
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTangle
import Canon.PlanarAlgebra.Operations
import Canon.TemperleyLieb.Linearization

/-!
# Closing the last strand

`PlanarAlgebraB.TangleB.closeRight` closes the last string of a tangle around the right, and
`Canon.TL.closeLast` the last strand of a morphism of the Temperley–Lieb category.  A flat tangle
gives a morphism of that category, each of its circles being worth the loop value, and every diagram
arises in this way.  The second operation is the linear extension of the first.

## Main definitions

* `LastStrand.value`: the morphism of a flat tangle.

## Main results

* `LastStrand.value_closeRight`: the two operations agree on flat tangles.
* `LastStrand.exists_value_eq`: every diagram is the morphism of a flat tangle.
* `LastStrand.eq_closeLast_iff`: the first operation determines the second.
-/

noncomputable section

open CategoryTheory TemperleyLiebB PlanarAlgebraB Canon.TL
open Canon (PlanarMatching)

namespace Published3.Links.LastStrand

universe u

variable {R : Type u} [CommRing R] (δ : R) {a b c m n : ℕ}

/-- A crossingless diagram with a number of circles, each worth `δ`, as a morphism. -/
def pairValue (p : Diagram m n × ℕ) : Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n :=
  δ ^ p.2 • diagram δ (Diagram.toMatching p.1)

/-- Stacking diagrams with circles is composition. -/
theorem pairValue_stackPair (p : Diagram a b × ℕ) (q : Diagram b c × ℕ) :
    pairValue δ (stackPair p q) = pairValue δ p ≫ pairValue δ q := by
  rw [pairValue, pairValue, pairValue, Linear.smul_comp, Linear.comp_smul, diagram_comp,
    Diagram.loopCount_toMatching, ← Diagram.toMatching_comp, smul_smul, smul_smul, ← pow_add,
    ← pow_add]
  rfl

/-- A flat tangle as a morphism of the Temperley–Lieb category, each circle being worth `δ`. -/
def value (T : TangleB NoLabel false a b) : Canon.TLCat.of δ b ⟶ Canon.TLCat.of δ a :=
  pairValue δ (lin.removeCircles T)

/-- A planar matching between lines whose numbers of points are written in another way. -/
theorem toMatching_cast {m' n' : ℕ} (hm : m = m') (hn : n = n') (D : Diagram m n) :
    Diagram.toMatching (D.cast hm hn) = (Diagram.toMatching D).cast hm hn := by
  subst hm hn
  rfl

/-- The morphism of one slice. -/
def sliceValue (a : ℕ) (g : Slice NoLabel) (h : g.Fits false a) :
    Canon.TLCat.of δ (a - g.top + g.bot) ⟶ Canon.TLCat.of δ a :=
  pairValue δ (lin.sliceDiagram a g h, 0)

/-- The morphism of a list of slices. -/
theorem value_cons (g : Slice NoLabel) (w : List (Slice NoLabel)) (h : Valid false a (g :: w) b) :
    value δ (TangleB.ofWord (g :: w) h) =
      value δ (TangleB.ofWord w h.2) ≫ sliceValue δ a g h.1 :=
  pairValue_stackPair δ (lin.stackWord _ w b h.2) (lin.sliceDiagram a g h.1, 0)

/-- The morphism of a diagram without circles. -/
theorem pairValue_zero (D : Diagram m n) :
    pairValue δ (D, 0) = diagram δ (Diagram.toMatching D) := by
  rw [pairValue, pow_zero, one_smul]

/-- The empty list gives the identity. -/
theorem value_nil (h : Valid false a ([] : List (Slice NoLabel)) a) :
    value δ (TangleB.ofWord [] h) = 𝟙 (Canon.TLCat.of δ a) :=
  (pairValue_zero δ (Diagram.id a)).trans (congrArg _ Diagram.toMatching_id)

/-- A diagram with strands added on the right. -/
theorem diagram_cast_tensor_id {k m' n' : ℕ} (hm : m + k = m') (hn : n + k = n')
    (D : Diagram m n) :
    diagram δ (Diagram.toMatching ((D.tensor (Diagram.id k)).cast hm hn)) =
      padRight k hm hn (diagram δ (Diagram.toMatching D)) := by
  rw [toMatching_cast, padRight_apply, tensorHom_diagram_id, castHom_diagram]
  rfl

/-- Strands added on the right, their number written in another way. -/
theorem padRight_congr {k k' m' n' : ℕ} (hk : k = k') (hm : m + k = m') (hn : n + k = n')
    (f : Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n) :
    padRight k hm hn f = padRight k' (hk ▸ hm) (hk ▸ hn) f := by
  subst hk
  rfl

/-- No strands added on the right. -/
theorem padRight_of_eq_zero {k m' n' : ℕ} (hk : k = 0) (hm : m + k = m') (hn : n + k = n')
    (f : Canon.TLCat.of δ m ⟶ Canon.TLCat.of δ n) :
    padRight k hm hn f = castHom (by omega) (by omega) f := by
  subst hk hm hn
  exact (padRight_zero f).trans (castHom_rfl f).symm

/-- The morphism of a slice of a row with one more string on the right. -/
theorem sliceValue_succ {M : ℕ} (g : Slice NoLabel) (h : g.Fits false a) (h' : g.Fits false M)
    (hM : a + 1 = M) (hN : a - g.top + g.bot + 1 = M - g.top + g.bot) :
    sliceValue δ M g h' = padRight 1 hN hM (sliceValue δ a g h) := by
  subst hM
  rcases g with ⟨i, (_ | _) | x⟩
  · have hi : i + 2 ≤ a := h
    rw [sliceValue, pairValue_zero, sliceValue, pairValue_zero, lin.sliceDiagram, lin.sliceDiagram,
      diagram_cast_tensor_id, diagram_cast_tensor_id]
    exact (padRight_congr δ (by omega) _ _ _).trans (padRight_padRight _ _ _ _ _).symm
  · have hi : i ≤ a := h
    rw [sliceValue, pairValue_zero, sliceValue, pairValue_zero, lin.sliceDiagram, lin.sliceDiagram,
      diagram_cast_tensor_id, diagram_cast_tensor_id]
    exact (padRight_congr δ (by omega) _ _ _).trans (padRight_padRight _ _ _ _ _).symm
  · exact x.2.elim

/-- The morphism of a list of slices with one more string on the right. -/
theorem value_succ {N M : ℕ} (w : List (Slice NoLabel)) (h : Valid false a w b)
    (h' : Valid false M w N) (hM : a + 1 = M) (hN : b + 1 = N) :
    value δ (TangleB.ofWord w h') = padRight 1 hN hM (value δ (TangleB.ofWord w h)) := by
  induction w generalizing a M with
  | nil =>
    have ha : a = b := h
    subst ha hM hN
    rw [value_nil, value_nil, padRight_id]
  | cons g w ih =>
    have hg : a - g.top + g.bot + 1 = M - g.top + g.bot := by
      have := h.1.pos_add_top_le
      omega
    rw [value_cons, value_cons, sliceValue_succ δ g h.1 h'.1 hM hg, ih h.2 h'.2 hg]
    exact (padRight_comp hN hg hM _).symm

/-- The morphism of a concatenated list. -/
theorem value_append {u v : List (Slice NoLabel)} (hu : Valid false a u c) (hv : Valid false c v b)
    (h : Valid false a (u ++ v) b) :
    value δ (TangleB.ofWord (u ++ v) h) =
      value δ (TangleB.ofWord v hv) ≫ value δ (TangleB.ofWord u hu) := by
  refine Eq.trans ?_ (pairValue_stackPair δ _ _)
  exact congrArg (pairValue δ)
    (lin.removeCircles_comp (TangleB.ofWord u hu) (TangleB.ofWord v hv))

/-- One arc at the top. -/
theorem toMatching_rainbowCup :
    Diagram.toMatching (Diagram.rainbowCup 1) = PlanarMatching.nestedCup 1 := by
  decide +kernel

/-- One arc at the bottom. -/
theorem toMatching_rainbowCap :
    Diagram.toMatching (Diagram.rainbowCap 1) = PlanarMatching.nestedCap 1 := by
  decide +kernel

/-- The morphism of a cup on the right of vertical strings. -/
theorem value_cup (h : Valid false (b + 2) [Slice.cup b] b) :
    value δ (TangleB.ofWord [Slice.cup b] h) =
      castHom (add_zero b) rfl
        (tensorHom δ (𝟙 (Canon.TLCat.of δ b)) (diagram δ (PlanarMatching.nestedCup 1))) := by
  refine (value_cons δ (Slice.cup b) [] h).trans ?_
  refine (congrArg (· ≫ sliceValue δ (b + 2) (Slice.cup b) h.1) (value_nil δ (a := b) h.2)).trans ?_
  refine (Category.id_comp _).trans ?_
  rw [tensorHom_id_diagram, ← toMatching_rainbowCup, ← Diagram.toMatching_id,
    ← TemperleyLieb.toMatching_tensor]
  exact (pairValue_zero δ _).trans ((diagram_cast_tensor_id δ _ _ _).trans
    (padRight_of_eq_zero δ (by omega) _ _ _))

/-- The morphism of a cap on the right of vertical strings. -/
theorem sliceValue_cap (h : (Slice.cap a).Fits false a) :
    sliceValue δ a (Slice.cap a) h =
      castHom rfl (add_zero a)
        (tensorHom δ (𝟙 (Canon.TLCat.of δ a)) (diagram δ (PlanarMatching.nestedCap 1))) := by
  rw [tensorHom_id_diagram, ← toMatching_rainbowCap, ← Diagram.toMatching_id,
    ← TemperleyLieb.toMatching_tensor]
  exact (pairValue_zero δ _).trans ((diagram_cast_tensor_id δ _ _ _).trans
    (padRight_of_eq_zero δ (by omega) _ _ _))

/-- Closing the last strand of the morphism of a flat tangle gives the morphism of the tangle with
its last string closed around the right. -/
theorem value_closeRight (T : TangleB NoLabel false (a + 1) (b + 1)) :
    value δ T.closeRight = closeLast b a (value δ T) := by
  obtain ⟨w, h⟩ := T
  have h₁ : Valid false (a + 1 + 1) w (b + 1 + 1) := h.add_right 1
  have h₂ : Valid (L := NoLabel) false (b + 1 + 1) [Slice.cup b] b := ⟨le_rfl, rfl⟩
  refine (value_cons δ (Slice.cap a) (w ++ [Slice.cup b]) ⟨le_rfl, h₁.append h₂⟩).trans ?_
  rw [sliceValue_cap]
  refine (congrArg (· ≫ _) (value_append δ h₁ h₂ _)).trans ?_
  rw [value_cup, value_succ δ w h h₁ rfl rfl, padRight_apply, castHom_rfl]
  show _ = eqToHom _ ≫ _ ≫ castHom _ _ _ ≫ _ ≫ eqToHom _
  simp only [castHom, LinearMap.coe_mk, AddHom.coe_mk, eqToHom_refl, Category.comp_id,
    Category.id_comp, Category.assoc]
  rfl

/-- The morphism of a slice whose diagram is known. -/
theorem exists_value_slice {N : ℕ} (g : Slice NoLabel) (h : g.Fits false a)
    (hN : a - g.top + g.bot = N) (D : PlanarMatching N a)
    (hD : Diagram.toMatching (lin.sliceDiagram a g h) = D.cast hN.symm rfl) :
    ∃ T : TangleB NoLabel false a N, value δ T = diagram δ D := by
  subst hN
  refine ⟨TangleB.ofWord [g] ⟨h, rfl⟩, (value_cons δ g [] _).trans ?_⟩
  rw [value_nil, Category.id_comp, sliceValue, pairValue_zero, hD]
  rfl

/-- The planar matching of a cup between vertical strings. -/
theorem toMatching_cup {i k : ℕ} (h : Slice.Fits (L := NoLabel) false a (i, Sum.inl false))
    (hN : i + 0 + k = a - 2 + 0) (ha : i + (1 + 1) + k = a) :
    Diagram.toMatching (lin.sliceDiagram a (i, Sum.inl false) h) =
      (((PlanarMatching.id i).tensor (Diagram.toMatching (Diagram.rainbowCup 1))).tensor
        (PlanarMatching.id k)).cast hN ha := by
  obtain rfl : k = a - 2 - i := by omega
  rw [lin.sliceDiagram, toMatching_cast]
  rfl

/-- The planar matching of a cap between vertical strings. -/
theorem toMatching_cap {i k : ℕ} (h : Slice.Fits (L := NoLabel) false a (i, Sum.inl true))
    (hN : i + (1 + 1) + k = a - 0 + 2) (ha : i + 0 + k = a) :
    Diagram.toMatching (lin.sliceDiagram a (i, Sum.inl true) h) =
      (((PlanarMatching.id i).tensor (Diagram.toMatching (Diagram.rainbowCap 1))).tensor
        (PlanarMatching.id k)).cast hN ha := by
  obtain rfl : k = a - i := by omega
  rw [lin.sliceDiagram, toMatching_cast]
  rfl

/-- The numbers of points of a matching, written in another way twice. -/
theorem cast_cast {m' n' m'' n'' : ℕ} (hm : m = m') (hn : n = n') (hm' : m' = m'')
    (hn' : n' = n'') (D : PlanarMatching m n) :
    (D.cast hm hn).cast hm' hn' = D.cast (hm.trans hm') (hn.trans hn') := by
  subst hm hn hm' hn'
  rfl

/-- A cap is the morphism of a flat tangle. -/
theorem exists_value_capAt (i : Fin (n + 1)) :
    ∃ T : TangleB NoLabel false n (n + 2), value δ T = diagram δ (PlanarMatching.capAt i) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
  have h : Slice.Fits (L := NoLabel) false (i + k) (i, Sum.inl true) := Nat.le_add_right i k
  have hN : i + k - Slice.top (L := NoLabel) (i, Sum.inl true) +
    Slice.bot (L := NoLabel) (i, Sum.inl true) = i + k + 2 := rfl
  refine exists_value_slice δ _ h hN _ ?_
  rw [← PlanarMatching.id_tensor_capAt_tensor_id,
    show PlanarMatching.capAt (n := 0) 0 = Diagram.toMatching (Diagram.rainbowCap 1) by
      decide +kernel, cast_cast]
  exact toMatching_cap h _ _

/-- A cup is the morphism of a flat tangle. -/
theorem exists_value_cupAt (i : Fin (n + 1)) :
    ∃ T : TangleB NoLabel false (n + 2) n, value δ T = diagram δ (PlanarMatching.cupAt i) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
  have h : Slice.Fits (L := NoLabel) false (i + k + 2) (i, Sum.inl false) :=
    Nat.add_le_add_right (Nat.le_add_right i k) 2
  have hN : i + k + 2 - Slice.top (L := NoLabel) (i, Sum.inl false) +
    Slice.bot (L := NoLabel) (i, Sum.inl false) = i + k := rfl
  refine exists_value_slice δ _ h hN _ ?_
  rw [← PlanarMatching.id_tensor_cupAt_tensor_id,
    show PlanarMatching.cupAt (n := 0) 0 = Diagram.toMatching (Diagram.rainbowCup 1) by
      decide +kernel, cast_cast]
  exact toMatching_cup h _ _

/-- A diagram with an arc between neighbouring points at the bottom is a cap under another
diagram. -/
theorem exists_eq_capAt_comp (D : PlanarMatching m n)
    (hD : ∃ i i' : Fin m, (i' : ℕ) = i + 1 ∧ D.partner (Sum.inl i) = Sum.inl i') :
    ∃ (p : ℕ) (h : p + 2 = m) (i : Fin (p + 1)) (D' : PlanarMatching p n),
      D = ((PlanarMatching.capAt i).comp D').cast h rfl ∧
        (PlanarMatching.capAt i).loopCount D' = 0 := by
  obtain ⟨i, i', hi, h⟩ := hD
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by have := i'.isLt; omega⟩
  obtain ⟨D', rfl⟩ := PlanarMatching.exists_eq_insertCap D ⟨i, by omega⟩ (by
    rw [show (⟨i, _⟩ : Fin (p + 1)).castSucc = i from rfl,
      show (⟨i, _⟩ : Fin (p + 1)).succ = i' from Fin.ext hi.symm]
    exact h)
  obtain ⟨h₁, h₂⟩ := PlanarMatching.capAt_comp (⟨i, by omega⟩ : Fin (p + 1)) D'
  exact ⟨p, rfl, _, D', h₁.symm, h₂⟩

/-- Every diagram is the morphism of a flat tangle. -/
theorem exists_value_eq (D : PlanarMatching m n) :
    ∃ T : TangleB NoLabel false n m, value δ T = diagram δ D := by
  have hcomp {p q r : ℕ} {D : PlanarMatching p q} {E : PlanarMatching q r}
      (hD : ∃ T : TangleB NoLabel false q p, value δ T = diagram δ D)
      (hE : ∃ T : TangleB NoLabel false r q, value δ T = diagram δ E) (h : D.loopCount E = 0) :
      ∃ T : TangleB NoLabel false r p, value δ T = diagram δ (D.comp E) := by
    obtain ⟨⟨v, hv⟩, hD⟩ := hD
    obtain ⟨⟨u, hu⟩, hE⟩ := hE
    exact ⟨TangleB.ofWord (u ++ v) (hu.append hv), (value_append δ hu hv _).trans
      ((congrArg₂ CategoryStruct.comp hD hE).trans (diagram_comp_of_eq rfl h))⟩
  induction h : m + n using Nat.strong_induction_on generalizing m n with
  | _ N ih =>
  subst h
  by_cases hD : ∃ i i' : Fin m, (i' : ℕ) = i + 1 ∧ D.partner (Sum.inl i) = Sum.inl i'
  · obtain ⟨p, rfl, i, D', rfl, h⟩ := exists_eq_capAt_comp D hD
    exact hcomp (exists_value_capAt δ i) (ih _ (by omega) D' rfl) h
  by_cases hD' : ∃ i i' : Fin n, (i' : ℕ) = i + 1 ∧ D.reflect.partner (Sum.inl i) = Sum.inl i'
  · obtain ⟨p, rfl, i, D', h, h'⟩ := exists_eq_capAt_comp D.reflect hD'
    rw [← PlanarMatching.reflect_reflect D, h]
    have := hcomp (ih _ (by omega) D'.reflect rfl) (exists_value_cupAt δ i)
      ((PlanarMatching.loopCount_reflect _ _).trans h')
    rwa [PlanarMatching.cupAt, ← PlanarMatching.reflect_comp] at this
  obtain rfl : m = n := by
    refine le_antisymm (not_lt.1 fun h => hD ?_) (not_lt.1 fun h => hD' ?_)
    exacts [PlanarMatching.exists_adjacent_of_lt D h, PlanarMatching.exists_adjacent_of_lt _ h]
  refine ⟨TangleB.ofWord [] rfl, (value_nil δ _).trans ?_⟩
  rw [not_imp_comm.1 (PlanarMatching.exists_adjacent_of_ne_id D) hD, diagram_id]

/-- Closing the last strand is the linear map that sends the morphism of a flat tangle to the
morphism of the tangle with its last string closed around the right. -/
theorem eq_closeLast_iff (F : (Canon.TLCat.of δ (b + 1) ⟶ Canon.TLCat.of δ (a + 1)) →ₗ[R]
      (Canon.TLCat.of δ b ⟶ Canon.TLCat.of δ a)) :
    F = closeLast b a ↔ ∀ T : TangleB NoLabel false (a + 1) (b + 1),
      F (value δ T) = value δ T.closeRight := by
  refine ⟨fun h T => h ▸ (value_closeRight δ T).symm, fun h => (basis δ _ _).ext fun D => ?_⟩
  obtain ⟨T, hT⟩ := exists_value_eq δ D
  rw [basis_apply, ← hT, h, value_closeRight]

end Published3.Links.LastStrand
