import Canon.Other.Proofs.FiniteType.Goussarov.BrunnianMove
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Vertex
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices

/-!
# Sliced words up to boxes of the Brunnian braid

Plain isotopy of sliced words together with the removal of a box of the braid of the move `Mₙ`
generate a congruence for composition and for straight strands on both sides. The boxes may be
restricted to lines whose strands run in directions of a set `D`, one of them in a direction of a
set `E`. For `E = D` the pure braids that may then be removed from every such line form a normal
subgroup of each braid group, closed under adding
straight strands.

## Main definitions

* `Canon.SlicedTangle.BoxEquivalent`: the congruence.
* `Canon.SlicedTangle.removableBraids`: the braids that it removes.
-/

namespace Canon.SlicedTangle

open BraidGroup (ofWord toPerm pureBraidGroup)
open CodeValue (Word)

variable {κ : Type} {n : ℕ} {D E : Set (TangleEnd κ)} {s t u : List (TangleEnd κ)}
  {w w' w'' : Word κ}

/-- A plain move, or the removal of the braid of the move `Mₙ` from a line whose strands all
run in directions of `D`, one of them in a direction of `E`. -/
def BoxMove (n : ℕ) (D E : Set (TangleEnd κ)) (w w' : Word κ) : Prop :=
  PlainMove w w' ∨ ∃ s : List (TangleEnd κ), s.length = n + 2 ∧
    (∀ a ∈ s, a ∈ D) ∧ (∃ a ∈ s, a ∈ E) ∧
    w = braidSlices s (BraidWord.brunnianWord n) ∧ w' = []

/-- Two words between the same lines joined by plain moves and by boxes of the braid of `Mₙ`. -/
def BoxEquivalent (n : ℕ) (D E : Set (TangleEnd κ)) (s t : List (TangleEnd κ))
    (w w' : Word κ) : Prop :=
  ∃ (h : IsPath s w t) (h' : IsPath s w' t), LocallyEquivalent (BoxMove n D E) ⟨w, h⟩ ⟨w', h'⟩

theorem PlainIsotopic.boxEquivalent (e : PlainIsotopic s t w w') :
    BoxEquivalent n D E s t w w' := by
  obtain ⟨h, h', e⟩ := e
  refine ⟨h, h', Relation.EqvGen.mono (fun x y hxy => ?_) _ _ e⟩
  obtain ⟨b, a, v, v', l, r, hm, hx, hy⟩ := hxy
  exact ⟨b, a, v, v', l, r, Or.inl hm, hx, hy⟩

theorem WordIsotopic.boxEquivalent (e : WordIsotopic s t w w') : BoxEquivalent n D E s t w w' :=
  e.plain.boxEquivalent

theorem BoxEquivalent.refl (h : IsPath s w t) : BoxEquivalent n D E s t w w := ⟨h, h, .refl _⟩

@[symm]
theorem BoxEquivalent.symm : BoxEquivalent n D E s t w w' → BoxEquivalent n D E s t w' w :=
  fun ⟨h, h', e⟩ => ⟨h', h, e.symm⟩

@[trans]
theorem BoxEquivalent.trans :
    BoxEquivalent n D E s t w w' → BoxEquivalent n D E s t w' w'' → BoxEquivalent n D E s t w w'' :=
  fun ⟨h, _, e⟩ ⟨_, h'', e'⟩ => ⟨h, h'', e.trans _ _ _ e'⟩

theorem BoxEquivalent.cast {s' t' : List (TangleEnd κ)} (e : BoxEquivalent n D E s t w w')
    (hs : s = s') (ht : t = t') : BoxEquivalent n D E s' t' w w' :=
  hs ▸ ht ▸ e

/-- More strands may be marked. -/
theorem BoxEquivalent.mono {E' : Set (TangleEnd κ)} (hE : E ⊆ E') :
    BoxEquivalent n D E s t w w' → BoxEquivalent n D E' s t w w' :=
  fun ⟨h, h', e⟩ => ⟨h, h', Relation.EqvGen.mono
    (fun _ _ ⟨b, a, v, v', l, r, hm, hx, hy⟩ => ⟨b, a, v, v', l, r,
      hm.imp_right fun ⟨s₀, hs, hD, ⟨c, hc, hcE⟩, hv, hv'⟩ =>
        ⟨s₀, hs, hD, ⟨c, hc, hE hcE⟩, hv, hv'⟩, hx, hy⟩) _ _ e⟩

theorem BoxEquivalent.append {v v' : Word κ} :
    BoxEquivalent n D E s t w w' → BoxEquivalent n D E t u v v' →
      BoxEquivalent n D E s u (w ++ v) (w' ++ v') :=
  fun ⟨h, h', e⟩ ⟨k, k', f⟩ => ⟨h.append k, h'.append k', LocallyEquivalent.comp e f⟩

theorem BoxEquivalent.appendLeft {v : Word κ} (hv : IsPath u v s)
    (e : BoxEquivalent n D E s t w w') : BoxEquivalent n D E u t (v ++ w) (v ++ w') :=
  (refl hv).append e

theorem BoxEquivalent.appendRight {v : Word κ} (e : BoxEquivalent n D E s t w w')
    (hv : IsPath t v u) : BoxEquivalent n D E s u (w ++ v) (w' ++ v) :=
  e.append (refl hv)

theorem BoxEquivalent.whisker (e : BoxEquivalent n D E s t w w') (l r : List (TangleEnd κ)) :
    BoxEquivalent n D E (l ++ (s ++ r)) (l ++ (t ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) := by
  obtain ⟨h, h', e⟩ := e
  refine ⟨h.whisker l r, h'.whisker l r, ?_⟩
  simpa [SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, Function.comp_def,
    Slice.whisker_whisker] using (e.whiskerRight r).whiskerLeft l

/-- A braid only permutes the strands of a line. -/
theorem mem_of_mem_braidEnds {m : ℕ} {s : List (TangleEnd κ)} {a : TangleEnd κ} :
    ∀ {w : BraidWord m}, a ∈ braidEnds s w → a ∈ s
  | [], h => h
  | l :: w, h => mem_of_mem_braidEnds (w := w) (mem_swapAt h)
where
  mem_swapAt {r : List (TangleEnd κ)} {i : ℕ} (h : a ∈ swapAt r i) : a ∈ r := by
    induction r, i using swapAt.induct <;> simp_all [swapAt] <;> tauto

/-- The pure braids on `m` strands that the congruence removes from every line in the directions
of `D`. -/
def removableBraids (n : ℕ) (D : Set (TangleEnd κ)) (m : ℕ) : Subgroup (BraidGroup m) where
  carrier := {z | z ∈ pureBraidGroup m ∧ ∀ (s : List (TangleEnd κ)) (w : BraidWord m),
    s.length = m → (∀ a ∈ s, a ∈ D) → ofWord w = z → BoxEquivalent n D D s s (braidSlices s w) []}
  one_mem' := ⟨one_mem _, fun s w hs hD hw => by
    have := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) (v := w) (w := []) hs
      (by simpa using hw)).boxEquivalent (n := n) (D := D) (E := D)
    rwa [braidEnds_of_pure hs (hw ▸ one_mem _)] at this⟩
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun s w hs hD hw => by
    obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective x
    obtain ⟨b, rfl⟩ := BraidGroup.ofWord_surjective y
    have hab : ofWord (a ++ b) = ofWord w := by rw [BraidGroup.ofWord_append, hw]
    have i := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) hs hab).boxEquivalent
      (n := n) (D := D) (E := D)
    rw [braidEnds_of_pure hs (by rw [hab, hw]; exact mul_mem hx.1 hy.1), braidSlices_append,
      braidEnds_of_pure hs hy.1] at i
    exact i.symm.trans ((hy.2 s b hs hD rfl).append (hx.2 s a hs hD rfl))⟩
  inv_mem' := fun {x} hx => ⟨inv_mem hx.1, fun s w hs hD hw => by
    obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective x
    have hwp : ofWord w ∈ pureBraidGroup m := hw ▸ inv_mem hx.1
    have hab : ofWord (a ++ w) = ofWord ([] : BraidWord m) := by
      rw [BraidGroup.ofWord_append, hw, mul_inv_cancel]
      simp
    have i := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) hs hab).boxEquivalent
      (n := n) (D := D) (E := D)
    rw [braidEnds_of_pure hs (by rw [hab]; simp [one_mem]), braidSlices_append,
      braidEnds_of_pure hs hwp] at i
    have pw := isPath_braidSlices (Coupon := NoCoupon κ) s w
    rw [braidEnds_of_pure hs hwp] at pw
    have := ((hx.2 s a hs hD rfl).appendLeft pw).symm.trans i
    simpa [braidSlices] using this⟩

/-- The removable braids form a normal subgroup. -/
instance removableBraids_normal (n : ℕ) (D : Set (TangleEnd κ)) (m : ℕ) :
    (removableBraids n D m).Normal := by
  refine ⟨fun x hx g => ⟨(MonoidHom.normal_ker _).conj_mem _ hx.1 g, fun s w hs hD hw => ?_⟩⟩
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective x
  obtain ⟨c, rfl⟩ := BraidGroup.ofWord_surjective g
  obtain ⟨c', hc'⟩ := BraidGroup.ofWord_surjective (ofWord c)⁻¹
  have e : ofWord (c ++ (a ++ c')) = ofWord w := by
    rw [BraidGroup.ofWord_append, BraidGroup.ofWord_append, hc', hw, mul_assoc]
  have i := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) hs e).boxEquivalent
    (n := n) (D := D) (E := D)
  rw [braidEnds_of_pure hs (by rw [e, hw]; exact (MonoidHom.normal_ker _).conj_mem _ hx.1 _),
    braidSlices_append, braidSlices_append, braidEnds_append] at i
  set t := braidEnds s c'
  have ht : t.length = m := by simp [t, hs]
  rw [braidEnds_of_pure ht hx.1] at i
  have hback : braidEnds t c = s := by
    rw [← braidEnds_append]
    exact braidEnds_of_pure hs (by simp [BraidGroup.ofWord_append, hc', one_mem])
  have j := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) (v := c ++ c') (w := []) hs
    (by simp [BraidGroup.ofWord_append, hc'])).boxEquivalent (n := n) (D := D) (E := D)
  rw [braidEnds_append, braidSlices_append] at j
  have pc := isPath_braidSlices (Coupon := NoCoupon κ) t c
  rw [hback] at pc
  have k := ((hx.2 t a ht (fun x hx => hD x (mem_of_mem_braidEnds hx)) rfl).appendLeft
    (isPath_braidSlices (Coupon := NoCoupon κ) s c')).appendRight pc
  rw [List.append_nil] at k
  exact i.symm.trans (k.trans (j.cast rfl hback))

/-- Straight strands on the right keep a braid removable. -/
theorem inclusion_mem_removableBraids {m M : ℕ} (h : m ≤ M) {z : BraidGroup m}
    (hz : z ∈ removableBraids n D m) : BraidGroup.inclusion h z ∈ removableBraids n D M := by
  refine ⟨BraidGroup.inclusion_mem_pure h hz.1, fun s w hs hD hw => ?_⟩
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective z
  have h₀ : ([] : List (TangleEnd κ)).length + m ≤ M := by simpa using h
  have ea : ofWord (shiftWord ([] : List (TangleEnd κ)).length h₀ a) = ofWord w := by
    rw [hw]
    exact BraidGroup.ofWord_map_inclusion h a (fun l => ⟨0 + l, by omega⟩) (by simp)
  have i := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) hs ea).boxEquivalent
    (n := n) (D := D) (E := D)
  rw [braidEnds_of_pure hs (by rw [ea, hw]; exact BraidGroup.inclusion_mem_pure h hz.1)] at i
  have ht : (s.take m).length = m := by simp [hs, h]
  have e := braidSlices_shiftWord (Coupon := NoCoupon κ) (l := []) (t := s.take m)
    (r := s.drop m) ht h₀ a
  rw [List.nil_append, List.take_append_drop] at e
  rw [e] at i
  have j := (hz.2 _ a ht (fun x hx => hD x (List.mem_of_mem_take hx)) rfl).whisker [] (s.drop m)
  rw [List.nil_append, List.take_append_drop, List.map_nil] at j
  exact i.symm.trans j

/-- The braid of the move `Mₙ` is removable. -/
theorem brunnianWord_mem_removableBraids (hp : ofWord (BraidWord.brunnianWord n) ∈
    pureBraidGroup (n + 2)) :
    ofWord (BraidWord.brunnianWord n) ∈ removableBraids n D (n + 2) := by
  refine ⟨hp, fun s w hs hD hw => ?_⟩
  have hends := braidEnds_of_pure hs hp
  have i := (wordIsotopic_braidSlices (Coupon := NoCoupon κ) hs hw.symm).boxEquivalent
    (n := n) (D := D) (E := D)
  rw [hends] at i
  have hpath := isPath_braidSlices (Coupon := NoCoupon κ) s (BraidWord.brunnianWord n)
  rw [hends] at hpath
  refine i.symm.trans ⟨hpath, rfl, .rel _ _ ?_⟩
  exact ⟨[], [], _, _, [], [], Or.inr ⟨s, hs, hD,
    (List.exists_mem_of_length_pos (hs ▸ Nat.succ_pos _)).imp
    fun a ha => ⟨ha, hD a ha⟩, rfl, rfl⟩, by simp, by simp⟩

end Canon.SlicedTangle
