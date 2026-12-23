/-
The presentation of a general planar algebra on its own elements.
-/
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.PlanarAlgebra.WordValue

/-!
# The presentation on the elements themselves

Every presentation `Φ` of a general planar algebra on labels `L` extends to exactly one
presentation `Ψ` on the elements of the algebra in which the box labelled `x` has the value `x`
and which gives a tangle on `L` its value in `Φ` (Jones, Propositions 1.13, 1.14 and the
remarks after Definition 1.17).  The value of a tangle is found by writing the element in each
box as a combination of tangles; that it is unchanged by isotopy uses that every tangle may make
a full turn.

## Main results

* `PlanarAlgebraB.Presentation.exists_selfLabelled`: existence.
* `PlanarAlgebraB.Presentation.selfLabelled_unique`: uniqueness.
* `PlanarAlgebraB.Presentation.wordValue_map_eq_expand`: linear maps to an algebra labelled by its
  own elements that commute with the tangles on the labels commute with the extension.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u} {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

namespace Presentation

variable (Φ : Presentation K L P incl) {k : ℕ}

/-- Isotopy in the list on the labels does not change the value. -/
theorem expand_congr : ∀ (v : List (Slice P)) {c : ℕ} {u u' : List (Slice L)},
    Valid false c v k → IsotopicB false k c u u' → Φ.expand k v u = Φ.expand k v u'
  | [], c, u, u', hv, h => by
    obtain rfl : c = k := hv
    exact Φ.wordValue_eq_of_isotopic h
  | (i, κ) :: v, c, u, u', hv, h => by
    refine Finsupp.sum_congr fun w hw => ?_
    rw [expand_congr v hv.2
      (h.append_right (Φ.valid_shift_slotWords hw (⟨hv.1, rfl⟩ : Valid false c [(i, κ)] _)))]

/-- A list of slices on the labels acts linearly on what is put into a place in it, followed by a
list carrying elements. -/
theorem exists_expand_context : ∀ (v : List (Slice P)) {i j c c' : ℕ} {U post : List (Slice L)},
    Valid false k U c → i + j ≤ c → shade false i = false → Valid false c post c' →
      Valid false c' v k → ∃ F : P j →ₗ[K] P k, ∀ t : List (Slice L), Valid false j t j →
        F (Φ.wordValue j t) = Φ.expand k v (U ++ t.map (Slice.shift i) ++ post)
  | [], i, j, c, c', U, post, hU, hi, hs, hpost, hv => by
    obtain rfl : c' = k := hv
    exact Φ.exists_context hU hi hs hpost
  | (p, κ) :: v, i, j, c, c', U, post, hU, hi, hs, hpost, hv => by
    classical
    have hF : ∀ w : List (Slice L), ∃ F : P j →ₗ[K] P k, w ∈ (Φ.slotWords κ).support →
        ∀ t : List (Slice L), Valid false j t j → F (Φ.wordValue j t) =
          Φ.expand k v (U ++ t.map (Slice.shift i) ++ (post ++ w.map (Slice.shift p))) := by
      intro w
      by_cases hw : w ∈ (Φ.slotWords κ).support
      · obtain ⟨F, hF⟩ := exists_expand_context v hU hi hs
          (hpost.append (Φ.valid_shift_slotWords hw (⟨hv.1, rfl⟩ : Valid false c' [(p, κ)] _))) hv.2
        exact ⟨F, fun _ => hF⟩
      · exact ⟨0, fun h => absurd h hw⟩
    choose F hF using hF
    refine ⟨∑ w ∈ (Φ.slotWords κ).support, Φ.slotWords κ w • F w, fun t ht => ?_⟩
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [LinearMap.smul_apply, hF w hw t ht]
    simp only [List.append_assoc]

/-- A box carrying an element depends linearly on the element, through a map that is fixed by the
values of the lists put in its place. -/
theorem exists_expand_box (v : List (Slice P)) {i j c : ℕ} {U : List (Slice L)}
    (hU : Valid false k U c) (hi : i + j ≤ c) (hs : shade false i = false)
    (hv : Valid false c v k) :
    ∃ F : P j →ₗ[K] P k, (∀ t : List (Slice L), Valid false j t j →
        F (Φ.wordValue j t) = Φ.expand k v (U ++ t.map (Slice.shift i))) ∧
      ∀ x : P j, Φ.expand k (Slice.box i x :: v) U = F x := by
  obtain ⟨F, hF⟩ := Φ.exists_expand_context v hU hi hs (post := []) rfl hv
  simp only [List.append_nil] at hF
  refine ⟨F, hF, fun x => ?_⟩
  rw [← Φ.sum_slotWords_box x F]
  refine Finsupp.sum_congr fun w hw => ?_
  have hx : Valid (shade false i) j w j :=
    Φ.valid_slotWords hw (⟨⟨hi, hs⟩, rfl⟩ : Valid false c [(i, Sum.inr ⟨j, x⟩)] _)
  rw [hs] at hx
  rw [hF w hx]

/-- Cups and caps keep their place. -/
theorem expand_plain (v : List (Slice P)) : ∀ (l : List (ℕ × Bool)) (u : List (Slice L)),
    Φ.expand k (l.map (fun g => (g.1, Sum.inl g.2)) ++ v) u =
      Φ.expand k v (u ++ l.map fun g => (g.1, Sum.inl g.2))
  | [], u => by simp
  | g :: l, u => by
    rw [List.map_cons, List.cons_append, expand, slotWords,
      Finsupp.sum_single_index (by simp), one_smul, expand_plain v l]
    simp [Slice.shift]

/-- Two distant slices may exchange heights. -/
theorem expand_exchange {c c' : ℕ} (g : Slice P) (κ : Bool ⊕ Sigma P) (d : ℕ)
    (v : List (Slice P)) {u : List (Slice L)} (hu : Valid false k u c)
    (hl : Valid false c [g, (g.pos + g.bot + d, κ)] c') (hv : Valid false c' v k) :
    Φ.expand k ([g, (g.pos + g.bot + d, κ)] ++ v) u =
      Φ.expand k ([(g.pos + g.top + d, κ), g] ++ v) u := by
  obtain ⟨p, χ⟩ := g
  have hg : Valid false c [((p, χ) : Slice P)] _ := ⟨hl.1, rfl⟩
  simp only [List.cons_append, List.nil_append, expand, Finsupp.sum, Finset.smul_sum,
    Finset.sum_comm (s := (Φ.slotWords κ).support) (t := (Φ.slotWords χ).support)]
  refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun w' hw' => ?_
  rw [smul_comm]
  congr 2
  have h₁ : Valid false c (w.map (Slice.shift p) ++
      w'.map (Slice.shift (p + Slice.bot ((p, χ) : Slice P) + d))) c' :=
    (Φ.valid_shift_slotWords hw hg).append (Φ.valid_shift_slotWords hw' ⟨hl.2.1, hl.2.2⟩)
  have hb : Slice.bot ((p, χ) : Slice P) = kindBot χ ∧ Slice.top ((p, χ) : Slice P) = kindTop χ := by
    rcases χ with (_ | _) | x <;> exact ⟨rfl, rfl⟩
  refine Φ.expand_congr v hv ?_
  have e : ∀ q, (w'.map (Slice.shift d)).map (Slice.shift q) = w'.map (Slice.shift (q + d)) :=
    fun q => by rw [map_shift_map_shift]
  have hi := IsotopicB.interchange w (Φ.valid_slotWords hw hg) (w'.map (Slice.shift d)) p
    (p + kindBot χ) (p + kindTop χ) rfl rfl ([] : List (Slice L)) [] (s := false) (a := c) (b := c')
    (by simpa [e, hb.1] using h₁)
  simp only [e, List.nil_append, List.append_nil] at hi
  simp only [Slice.pos, hb.1, hb.2, List.append_assoc]
  exact hi.append_left hu

/-- A box with its strings led once around it has the value of the box. -/
theorem expand_rotation {i j c : ℕ} (x : P j) (v : List (Slice P)) {u : List (Slice L)}
    (hu : Valid false k u c) (hi : i + j ≤ c) (hs : shade false i = false)
    (hv : Valid false c v k) (l₁ l₂ : List (ℕ × Bool))
    (hturn : ∀ t : List (Slice L), Valid false j t j →
      IsotopicB false c c (l₁.map (fun g => (g.1, Sum.inl g.2)) ++
        t.map (Slice.shift (i + (j + j))) ++ l₂.map (fun g => (g.1, Sum.inl g.2)))
        (t.map (Slice.shift i))) :
    Φ.expand k (l₁.map (fun g => (g.1, Sum.inl g.2)) ++
        Slice.box (i + (j + j)) x :: (l₂.map (fun g => (g.1, Sum.inl g.2)) ++ v)) u =
      Φ.expand k (Slice.box i x :: v) u := by
  rw [expand_plain]
  refine Finsupp.sum_congr fun w hw => ?_
  rw [Φ.expand_plain v l₂]
  congr 1
  refine Φ.expand_congr v hv ?_
  have hw' : Valid (shade false i) j w j :=
    Φ.valid_slotWords hw (⟨⟨hi, hs⟩, rfl⟩ : Valid false c [(i, Sum.inr ⟨j, x⟩)] _)
  rw [hs] at hw'
  simpa only [List.append_assoc] using (hturn w hw').append_left hu

end Presentation

/-- A tangle on `j` strings among straight strings makes a full turn, the upper strings going
first to the right. -/
theorem IsotopicB.turn_right {i j c : ℕ} {t : List (Slice L)} (ht : Valid false j t j)
    (hi : i + j ≤ c) (hs : shade false i = false) :
    IsotopicB false c c ((nestCaps (j + j)).map (Slice.shift (i + j)) ++
      t.map (Slice.shift (i + (j + j))) ++ (nestCups (j + j)).map (Slice.shift i))
      (t.map (Slice.shift i)) := by
  have e : halfTurnWord j j (halfTurnWord j j t) =
      (nestCaps (j + j)).map (Slice.shift j) ++ t.map (Slice.shift (j + j)) ++
        nestCups (j + j) := by
    simp only [halfTurnWord, nestCaps_add, nestCups_add, List.map_append,
      map_shift_map_shift, List.append_assoc]
  have h := IsotopicB.turn_eq ht
  rw [e] at h
  have h' := IsotopicB.context (u := []) (v := []) (k := c) rfl hi hs rfl h
  simpa only [List.map_append, map_shift_map_shift, List.nil_append, List.append_nil,
    List.append_assoc] using h'

/-- A tangle on `j` strings among straight strings makes a full turn the other way. -/
theorem IsotopicB.turn_left {i j c : ℕ} {t : List (Slice L)} (ht : Valid false j t j)
    (hi : i + j ≤ c) (hs : shade false i = false) :
    IsotopicB false c c ((nestCaps (j + j)).map (Slice.shift i) ++
      t.map (Slice.shift (i + (j + j))) ++ (nestCups (j + j)).map (Slice.shift (i + j)))
      (t.map (Slice.shift i)) := by
  let _ : ∀ k, InvolutiveStar (L k) := fun _ => { star := id, star_involutive := fun _ => rfl }
  have h := (IsotopicB.turn_right (starWord_involutive t ▸ ht.star : Valid false j (starWord t) j)
    hi hs).reflect
  simpa only [starWord_append, starWord_map_shift, starWord_nestCaps, starWord_nestCups, starWord_involutive,
    List.append_assoc] using h

namespace Presentation

variable (Φ : Presentation K L P incl) {k : ℕ}

/-- An isotopy move of lists carrying elements, below a list on the labels, keeps the value. -/
theorem expand_step {l l' : List (Slice P)}
    (h : (Snake l ∧ l' = []) ∨ Exchange l l' ∨ Rotation (fun _ => True) l l')
    {c : ℕ} {u : List (Slice L)} {v : List (Slice P)} (hu : Valid false k u c)
    (hv : Valid false c (l ++ v) k) : Φ.expand k (l ++ v) u = Φ.expand k (l' ++ v) u := by
  obtain ⟨c', hl, hv'⟩ := hv.of_append
  rcases h with ⟨hsn, rfl⟩ | ⟨g, κ, d, rfl, rfl⟩ | ⟨i, j, x, -, rfl, hr⟩
  · obtain ⟨q, hq⟩ := hsn
    obtain ⟨l₀, rfl, h₀, hval⟩ : ∃ l₀ : List (ℕ × Bool),
        l = l₀.map (fun g => (g.1, Sum.inl g.2)) ∧
        Snake (L := L) (l₀.map fun g => (g.1, Sum.inl g.2)) ∧
        (Valid false c l c' → Valid (L := L) false c (l₀.map fun g => (g.1, Sum.inl g.2)) c') := by
      rcases hq with rfl | rfl
      · exact ⟨[(q, true), (q + 1, false)], rfl, ⟨q, Or.inl rfl⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
      · exact ⟨[(q + 1, true), (q, false)], rfl, ⟨q, Or.inr rfl⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    have hc : c = c' := (Snake.valid ⟨q, hq⟩ hl :)
    subst hc
    rw [expand_plain, List.nil_append]
    refine Φ.expand_congr v hv' ?_
    have := IsotopicB.of_snake (u := u) (v := []) h₀
      (by rw [List.append_nil]; exact hu.append (hval hl))
    simpa using this
  · exact Φ.expand_exchange g κ d v hu hl hv'
  · have hl' : (i + j ≤ c ∧ shade false i = false) ∧ c - j + j = c' := hl
    obtain rfl : c' = c := by omega
    obtain ⟨⟨hi, hs⟩, -⟩ := hl'
    rcases hr with rfl | rfl
    · have h := Φ.expand_rotation x v hu hi hs hv'
        ((List.range (j + j)).map fun t => (i + t, true))
        ((List.range (j + j)).reverse.map fun t => (i + j + t, false)) fun t ht => by
          simpa [nestCaps, nestCups, Slice.shift, Slice.cap, Slice.cup, Function.comp_def]
            using IsotopicB.turn_left ht hi hs
      simpa [Function.comp_def, Slice.cap, Slice.cup] using h.symm
    · have h := Φ.expand_rotation x v hu hi hs hv'
        ((List.range (j + j)).map fun t => (i + j + t, true))
        ((List.range (j + j)).reverse.map fun t => (i + t, false)) fun t ht => by
          simpa [nestCaps, nestCups, Slice.shift, Slice.cap, Slice.cup, Function.comp_def]
            using IsotopicB.turn_right ht hi hs
      simpa [Function.comp_def, Slice.cap, Slice.cup] using h.symm

/-- The value of a list carrying elements is unchanged by isotopy moves. -/
theorem expand_eq_of_step {l l' : List (Slice P)}
    (h : (Snake l ∧ l' = []) ∨ Exchange l l' ∨ Rotation (fun _ => True) l l')
    (V : List (Slice P)) : ∀ (U : List (Slice P)) {c : ℕ} {u : List (Slice L)},
      Valid false k u c → Valid false c (U ++ l ++ V) k →
      Φ.expand k (U ++ l ++ V) u = Φ.expand k (U ++ l' ++ V) u
  | [], c, u, hu, hv => Φ.expand_step h hu hv
  | (p, κ) :: U, c, u, hu, hv => by
    refine Finsupp.sum_congr fun w hw => ?_
    exact congrArg ((Φ.slotWords κ) w • ·) (expand_eq_of_step h V U
      (hu.append (Φ.valid_shift_slotWords hw (⟨hv.1, rfl⟩ : Valid false c [(p, κ)] _))) hv.2)

/-- A list on the labels above the whole multiplies the value. -/
theorem expand_mul_left {U : List (Slice L)} (hU : Valid false k U k) :
    ∀ (v : List (Slice P)) {c : ℕ} {u : List (Slice L)}, Valid false k u c → Valid false c v k →
      Φ.expand k v (U ++ u) = Φ.wordValue k U * Φ.expand k v u
  | [], c, u, hu, hv => by
    obtain rfl : c = k := hv
    exact Φ.wordValue_append hU hu
  | (p, κ) :: v, c, u, hu, hv => by
    rw [expand, expand, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun w hw => ?_
    rw [List.append_assoc, expand_mul_left hU v
      (hu.append (Φ.valid_shift_slotWords hw (⟨hv.1, rfl⟩ : Valid false c [(p, κ)] _))) hv.2,
      mul_smul_comm]

/-- Stacking multiplies values. -/
theorem expand_append {w' : List (Slice P)} (hw' : Valid false k w' k) :
    ∀ (w : List (Slice P)) {c : ℕ} {u : List (Slice L)}, Valid false k u c → Valid false c w k →
      Φ.expand k (w ++ w') u = Φ.expand k w u * Φ.expand k w' []
  | [], c, u, hu, hv => by
    obtain rfl : c = k := hv
    have h := Φ.expand_mul_left hu w' (u := []) rfl hw'
    rw [List.append_nil] at h
    exact h
  | (p, κ) :: w, c, u, hu, hv => by
    rw [List.cons_append, expand, expand, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun y hy => ?_
    rw [expand_append hw' w
      (hu.append (Φ.valid_shift_slotWords hy (⟨hv.1, rfl⟩ : Valid false c [(p, κ)] _))) hv.2,
      smul_mul_assoc]

/-- One more string on the right takes the value to its image under the inclusion. -/
theorem expand_addStrand : ∀ (v : List (Slice P)) {c : ℕ} {u : List (Slice L)},
    Valid false k u c → Valid false c v k →
      Φ.expand (k + 1) v u = incl k (Φ.expand k v u)
  | [], c, u, hu, hv => by
    obtain rfl : c = k := hv
    rw [expand, expand, Φ.wordValue_of_valid hu, Φ.wordValue_of_valid (hu.add_right 1),
      ← Φ.map_addStrand]
    rfl
  | (p, κ) :: v, c, u, hu, hv => by
    rw [expand, expand, map_finsuppSum]
    refine Finsupp.sum_congr fun w hw => ?_
    rw [expand_addStrand v
      (hu.append (Φ.valid_shift_slotWords hw (⟨hv.1, rfl⟩ : Valid false c [(p, κ)] _))) hv.2,
      map_smul]

/-- A list put among straight strings, followed by a list, depends linearly on its value. -/
theorem expand_shift_append {i j c : ℕ} {V : List (Slice P)} {u : List (Slice L)}
    (hi : i + j ≤ c) (hs : shade false i = false) {F : P j →ₗ[K] P k}
    (hF : ∀ t : List (Slice L), Valid false j t j →
      F (Φ.wordValue j t) = Φ.expand k V (u ++ t.map (Slice.shift i))) :
    ∀ (t : List (Slice P)) {c' : ℕ} {pre : List (Slice L)}, Valid false j pre c' →
      Valid false c' t j →
      Φ.expand k (t.map (Slice.shift i) ++ V) (u ++ pre.map (Slice.shift i)) =
        F (Φ.expand j t pre)
  | [], c', pre, hpre, ht => by
    obtain rfl : c' = j := ht
    exact (hF pre hpre).symm
  | (p, κ) :: t, c', pre, hpre, ht => by
    rw [List.map_cons, List.cons_append]
    change ((Φ.slotWords κ).sum fun w a => _) = _
    rw [expand, map_finsuppSum]
    refine Finsupp.sum_congr fun w hw => ?_
    rw [map_smul, ← expand_shift_append hi hs hF t
      (hpre.append (Φ.valid_shift_slotWords hw (⟨ht.1, rfl⟩ : Valid false c' [(p, κ)] _))) ht.2]
    simp only [List.map_append, map_shift_map_shift, List.append_assoc]

/-- Lists carrying elements above and below a place act linearly on the value of what is put in
the place. -/
theorem exists_expand_annular {i j c' : ℕ} {V : List (Slice P)} (hi : i + j ≤ c')
    (hs : shade false i = false) (hV : Valid false c' V k) :
    ∀ (U : List (Slice P)) {c : ℕ} {u : List (Slice L)}, Valid false k u c →
      Valid false c U c' → ∃ F : P j →ₗ[K] P k, ∀ t : List (Slice P), Valid false j t j →
        F (Φ.expand j t []) = Φ.expand k (U ++ t.map (Slice.shift i) ++ V) u
  | [], c, u, hu, hU => by
    obtain rfl : c = c' := hU
    obtain ⟨F, hF⟩ := Φ.exists_expand_context V hu hi hs (post := []) rfl hV
    simp only [List.append_nil] at hF
    refine ⟨F, fun t ht => ?_⟩
    rw [← Φ.expand_shift_append hi hs hF t (pre := []) rfl ht]
    simp
  | (p, κ) :: U, c, u, hu, hU => by
    classical
    have hG : ∀ w : List (Slice L), ∃ F : P j →ₗ[K] P k, w ∈ (Φ.slotWords κ).support →
        ∀ t : List (Slice P), Valid false j t j → F (Φ.expand j t []) =
          Φ.expand k (U ++ t.map (Slice.shift i) ++ V) (u ++ w.map (Slice.shift p)) := by
      intro w
      by_cases hw : w ∈ (Φ.slotWords κ).support
      · obtain ⟨F, hF⟩ := exists_expand_annular hi hs hV U
          (hu.append (Φ.valid_shift_slotWords hw (⟨hU.1, rfl⟩ : Valid false c [(p, κ)] _))) hU.2
        exact ⟨F, fun _ => hF⟩
      · exact ⟨0, fun h => absurd h hw⟩
    choose G hG using hG
    refine ⟨∑ w ∈ (Φ.slotWords κ).support, Φ.slotWords κ w • G w, fun t ht => ?_⟩
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [LinearMap.smul_apply, hG w hw t ht]
    rfl

/-- The value in `Φ` of the box labelled `l`. -/
theorem wordValue_box {j : ℕ} (l : L j) :
    Φ.wordValue j [Slice.box 0 l] = Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)) :=
  have hb : Valid false j [Slice.box 0 l] j :=
    ⟨⟨Nat.le_of_eq (Nat.zero_add j), rfl⟩, by show j - j + j = j; omega⟩
  Φ.wordValue_of_valid hb

/-- On lists on the labels the value is the one in `Φ`. -/
theorem expand_relabel : ∀ (v : List (Slice L)) {c : ℕ} {u : List (Slice L)},
    Valid false k u c → Valid false c v k →
      Φ.expand k (v.map (Slice.relabel fun j l =>
          Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) u = Φ.wordValue k (u ++ v)
  | [], c, u, _, _ => by simp [expand]
  | (p, Sum.inl b) :: v, c, u, hu, hv => by
    have h := Φ.expand_plain (k := k) (v.map (Slice.relabel fun j l =>
      Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) [(p, b)] u
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
    rw [List.map_cons]
    refine h.trans ?_
    rw [expand_relabel v (c := c - Slice.top ((p, Sum.inl b) : Slice L) +
        Slice.bot ((p, Sum.inl b) : Slice L)) (hu.append (show Valid false c [(p, Sum.inl b)] _ from ⟨hv.1, rfl⟩)) hv.2]
    simp
  | (p, Sum.inr ⟨j, l⟩) :: v, c, u, hu, hv => by
    have h' : (p + j ≤ c ∧ shade false p = false) ∧ Valid false (c - j + j) v k := hv
    have hc : c - j + j = c := by omega
    have hvc : Valid false c v k := hc ▸ h'.2
    set ψ : ∀ j, L j → P j := fun j l => Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))
    obtain ⟨F, hF, hx⟩ := Φ.exists_expand_box (v.map (Slice.relabel ψ)) hu h'.1.1 h'.1.2
      ((valid_map_relabel ψ).2 hvc)
    have hb : Valid false j [Slice.box 0 l] j :=
      ⟨⟨Nat.le_of_eq (Nat.zero_add j), rfl⟩, by show j - j + j = j; omega⟩
    change Φ.expand k (Slice.box p (ψ j l) :: v.map (Slice.relabel ψ)) u = _
    rw [hx, show ψ j l = Φ.wordValue j [Slice.box 0 l] from (Φ.wordValue_box l).symm, hF _ hb,
      expand_relabel v (hu.append (valid_map_shift h'.1.2 h'.1.1 hb)) hvc]
    simp [Slice.shift, Slice.box]

/-- The value of a box carrying an element is the element. -/
theorem expand_box_zero (x : P k) : Φ.expand k [Slice.box 0 x] [] = x := by
  refine (Finsupp.sum_congr fun w _ => ?_).trans (Φ.sum_slotWords_box x LinearMap.id)
  rw [map_shift_zero, List.nil_append, expand, LinearMap.id_apply]

/-- The value of a tangle carrying elements. -/
noncomputable def expandTangle (k : ℕ) : TangleB P false k k →* P k where
  toFun := Quot.lift (fun w => Φ.expand k w.1 []) fun w w' h => by
    obtain ⟨U, V, l, l', hw, hw', hs⟩ := h
    show Φ.expand k w.1 [] = Φ.expand k w'.1 []
    rw [hw, hw']
    exact Φ.expand_eq_of_step hs V U (c := k) rfl (hw ▸ w.2)
  map_one' := Φ.wordValue_nil k
  map_mul' := by
    rintro ⟨w⟩ ⟨w'⟩
    exact Φ.expand_append w'.2 w.1 (c := k) rfl w.2

/-- **The extension to all elements as labels.** Every presentation extends to a presentation on
the elements of the algebra in which the box labelled `x` has the value `x`. -/
theorem exists_selfLabelled : ∃ Ψ : Presentation K P P incl,
    (∀ (k : ℕ) (x : P k), Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) ∧
      ∀ (k : ℕ) (T : TangleB L false k k), Φ.toFun k (MonoidAlgebra.of K _ T) =
        Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.relabel
          (fun j l => Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) T)) := by
  obtain ⟨Ψ, hΨ⟩ := Presentation.exists_of_monoidHom (K := K) (incl := incl) Φ.expandTangle
    (fun k x => ⟨MonoidAlgebra.single (TangleB.box x) 1, by
      rw [MonoidAlgebra.lift_single, one_smul]
      exact Φ.expand_box_zero x⟩)
    Φ.incl_injective
    (fun k T => by
      obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
      exact Φ.expand_addStrand w (u := []) rfl hw)
    (fun j k A => by
      obtain ⟨U, V, p, c, hU, hp, hs, hV, hA⟩ := A.exists_act_eq_context
      obtain ⟨F, hF⟩ := Φ.exists_expand_annular hp hs hV U (u := []) rfl hU
      refine ⟨F, fun T => ?_⟩
      obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
      obtain ⟨h', e⟩ := hA t ht
      rw [e]
      exact (hF t ht).symm)
  refine ⟨Ψ, fun k x => (hΨ k _).trans (Φ.expand_box_zero x), fun k T => ?_⟩
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  rw [hΨ]
  refine ((Φ.expand_relabel w (u := []) rfl hw).trans ?_).symm
  rw [List.nil_append, Φ.wordValue_of_valid hw]

/-- A family of linear maps to a presentation on its own elements that commutes with the tangles
on the labels commutes with putting tangles into boxes (Jones, Proposition 1.20). -/
theorem wordValue_map_eq_expand {P' : ℕ → Type*} [∀ k, Ring (P' k)] [∀ k, Algebra K (P' k)]
    {incl' : ∀ k, P' k →ₐ[K] P' (k + 1)} {Φ' : Presentation K P' P' incl'}
    {Γ : ∀ k, P k →ₗ[K] P' k}
    (hbox : ∀ (k : ℕ) (x : P' k), Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x)
    (hΓ : ∀ (k : ℕ) (T : TangleB L false k k), Γ k (Φ.toFun k (MonoidAlgebra.of K _ T)) =
      Φ'.toFun k (MonoidAlgebra.of K _ (TangleB.relabel
        (fun j l => Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) T))) :
    ∀ (v : List (Slice P)) {c : ℕ} {u : List (Slice L)}, Valid false k u c → Valid false c v k →
      Φ'.wordValue k (u.map (Slice.relabel fun j l =>
        Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))) ++
          v.map (Slice.relabel fun j x => Γ j x)) = Γ k (Φ.expand k v u) := by
  set α : ∀ j, L j → P' j := fun j l => Γ j (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l)))
  have hL : ∀ {j : ℕ} {w : List (Slice L)}, Valid false j w j →
      Φ'.wordValue j (w.map (Slice.relabel α)) = Γ j (Φ.wordValue j w) := fun {j w} hw => by
    rw [Φ.wordValue_of_valid hw, Φ'.wordValue_of_valid ((valid_map_relabel α).2 hw), hΓ]
    rfl
  have hshift : ∀ (p : ℕ) (w : List (Slice L)),
      (w.map (Slice.shift p)).map (Slice.relabel α) =
        (w.map (Slice.relabel α)).map (Slice.shift p) :=
    fun p w => TangleB.map_shift_relabel α p w
  intro v
  induction v with
  | nil =>
    intro c u hu hv
    obtain rfl : c = k := hv
    rw [List.map_nil, List.append_nil, hL hu]
    rfl
  | cons g v ih =>
    intro c u hu hv
    obtain ⟨p, b | ⟨j, x⟩⟩ := g
    · have e := Φ.expand_plain (k := k) v [(p, b)] u
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at e
      rw [e, ← ih (c := c - Slice.top ((p, Sum.inl b) : Slice P) +
        Slice.bot ((p, Sum.inl b) : Slice P)) (hu.append (by rcases b <;> exact ⟨hv.1, rfl⟩)) hv.2]
      simp [Slice.relabel]
    · have h' : (p + j ≤ c ∧ shade false p = false) ∧ Valid false (c - j + j) v k := hv
      have hvc : Valid false c v k := (show c - j + j = c by omega) ▸ h'.2
      obtain ⟨G, hG⟩ := Φ'.exists_context ((valid_map_relabel α).2 hu) h'.1.1 h'.1.2
        ((valid_map_relabel fun j x => Γ j x).2 hvc)
      obtain ⟨F, hF, hx⟩ := Φ.exists_expand_box v hu h'.1.1 h'.1.2 hvc
      have hb : Valid false j [Slice.box 0 (Γ j x)] j :=
        ⟨⟨Nat.le_of_eq (Nat.zero_add j), rfl⟩, by show j - j + j = j; omega⟩
      have hFG : (Γ k).comp F = G.comp (Γ j) := by
        refine LinearMap.ext fun y => ?_
        rw [← Φ.sum_slotWords_box y ((Γ k).comp F), ← Φ.sum_slotWords_box y (G.comp (Γ j))]
        refine Finsupp.sum_congr fun w hw => ?_
        have hw' : Valid (shade false p) j w j :=
          Φ.valid_slotWords hw (⟨⟨h'.1.1, h'.1.2⟩, rfl⟩ : Valid false c [(p, Sum.inr ⟨j, y⟩)] _)
        rw [h'.1.2] at hw'
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hF w hw', ← hL hw',
          hG _ ((valid_map_relabel α).2 hw'),
          ← ih (hu.append (valid_map_shift h'.1.2 h'.1.1 hw')) hvc]
        rw [List.map_append, hshift, List.append_assoc]
      have hbox' : Φ'.wordValue j [Slice.box 0 (Γ j x)] = Γ j x :=
        (Φ'.wordValue_box (Γ j x)).trans (hbox j (Γ j x))
      change _ = Γ k (Φ.expand k (Slice.box p x :: v) u)
      rw [hx, ← LinearMap.comp_apply, hFG, LinearMap.comp_apply, ← hbox', hG _ hb]
      simp [Slice.shift, Slice.box, Slice.relabel]

/-- **The extension is unique.** -/
theorem selfLabelled_unique {Ψ Ψ' : Presentation K P P incl}
    (hbox : ∀ (k : ℕ) (x : P k), Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x)
    (hΨ : ∀ (k : ℕ) (T : TangleB L false k k), Φ.toFun k (MonoidAlgebra.of K _ T) =
      Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.relabel
        (fun j l => Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) T)))
    (hbox' : ∀ (k : ℕ) (x : P k), Ψ'.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x)
    (hΨ' : ∀ (k : ℕ) (T : TangleB L false k k), Φ.toFun k (MonoidAlgebra.of K _ T) =
      Ψ'.toFun k (MonoidAlgebra.of K _ (TangleB.relabel
        (fun j l => Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) T)))
    (k : ℕ) : Ψ'.toFun k = Ψ.toFun k := by
  refine AlgHom.ext fun y => ?_
  induction y using MonoidAlgebra.induction_on with
  | of T =>
    obtain ⟨v, hv, rfl⟩ := T.exists_ofWord
    have h := Φ.wordValue_map_eq_expand (Γ := fun _ => LinearMap.id) hbox hΨ v (u := []) rfl hv
    have h' := Φ.wordValue_map_eq_expand (Γ := fun _ => LinearMap.id) hbox' hΨ' v (u := []) rfl hv
    have e : v.map (Slice.relabel fun _ (x : P _) => x) = v := by
      rw [List.map_congr_left fun g _ => Slice.relabel_id g, List.map_id']
    simp only [List.map_nil, List.nil_append, LinearMap.id_apply, e] at h h'
    rw [Ψ.wordValue_of_valid hv] at h
    rw [Ψ'.wordValue_of_valid hv] at h'
    exact h'.trans h.symm
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, ha]

end Presentation

end PlanarAlgebraB
