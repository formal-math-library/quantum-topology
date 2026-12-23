/-
Families of closed ribbons that differ by their directions and colours.
-/
import Canon.SurgeredRibbon.Basic
import Canon.Lemmas.RibbonGraph.TangleBridge.Param
import Canon.Lemmas.SurgeredRibbon.Turned

/-!
# The directions of surgery ribbons

Two families of closed ribbons that give directions and colours to the same surgery ribbons have
the same ribbons, and on every ribbon their directions agree everywhere or are opposite everywhere.

## Main results

* `RibbonGraphB.Diagram.exists_ribbon_of_bands_eq`: the statement for one ribbon.
* `RibbonGraphB.Diagram.exists_equiv_of_bands_eq`: the two families as a whole.
* `RibbonGraphB.Turned.figure_withColours_fst`, `RibbonGraphB.Turned.bands_withColours`: the points
  of closed ribbons with new colours.

`RibbonGraphB.Turned.MarkedColour` has the colours of a ribbon graph in which some closed ribbons
are marked.
-/

universe v u
open CategoryTheory MonoidalCategory Set

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- One of finitely many disjoint closed subsets that cover the unit interval is all of it. -/
theorem exists_forall_mem_of_closed_cover {ι : Type*} [Finite ι] {S : ι → Set ℝ}
    (hS : ∀ i, IsClosed (S i ∩ Icc 0 1)) (hcover : ∀ s ∈ Icc (0 : ℝ) 1, ∃ i, s ∈ S i)
    (hdisj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, s ∈ S i → s ∈ S j → i = j) :
    ∃ i, ∀ s ∈ Icc (0 : ℝ) 1, s ∈ S i := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨i, hi⟩ := hcover 0 h0
  refine ⟨i, ?_⟩
  have hv : IsClosed (⋃ j : {j // j ≠ i}, S j ∩ Icc 0 1) :=
    isClosed_iUnion_of_finite fun j => hS j
  have hc : Icc (0 : ℝ) 1 ⊆ (S i ∩ Icc 0 1) ∪ ⋃ j : {j // j ≠ i}, S j ∩ Icc 0 1 := fun s hs => by
    obtain ⟨j, hj⟩ := hcover s hs
    by_cases hji : j = i
    · exact .inl ⟨hji ▸ hj, hs⟩
    · exact .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj, hs⟩)
  have hd : Icc (0 : ℝ) 1 ∩ ((S i ∩ Icc 0 1) ∩ ⋃ j : {j // j ≠ i}, S j ∩ Icc 0 1) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro s ⟨hs, hi, hj⟩
    obtain ⟨⟨j, hj⟩, h, -⟩ := mem_iUnion.1 hj
    exact hj (hdisj s hs _ _ h hi.1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Icc _ _ (hS i) hv hc hd
    with h | h
  · exact fun s hs => (h hs).1
  · obtain ⟨⟨j, hj⟩, h, -⟩ := mem_iUnion.1 (h h0)
    exact absurd (hdisj 0 h0 _ _ h hi) hj

/-- The scalar product of two vectors of space. -/
def dot (p q : ℝ × ℝ × ℝ) : ℝ := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

theorem dot_self_pos {p : ℝ × ℝ × ℝ} (hp : p ≠ 0) : 0 < dot p p := by
  obtain ⟨x, y, z⟩ := p
  simp only [dot]
  by_contra hle
  refine hp ?_
  have hx : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have hy : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  have hz : z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
  rw [hx, hy, hz]
  rfl

/-- Two parameters of one point of a ribbon have the same velocity. -/
theorem deriv_strand_congr (X : Diagram A' B') {r r' : Fin X.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : X.strand r s = X.strand r' s') :
    r = r' ∧ deriv (X.strand r) s = deriv (X.strand r') s' := by
  obtain ⟨rfl, rfl | ⟨ha, hss⟩⟩ := X.strand_injective r r' s s' hs hs' h
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    rcases (abs_eq zero_le_one).1 hss with h1 | h1
    · have := X.deriv_strand_add_intCast ha s' 1
      rwa [Int.cast_one, show s' + 1 = s by linarith] at this
    · have := X.deriv_strand_add_intCast ha s 1
      rw [Int.cast_one, show s + 1 = s' by linarith] at this
      exact this.symm

/-- Two diagrams with the same ribbons, stripped of their directions and colours: every ribbon
of the first is a ribbon of the second, with the same direction everywhere or with the opposite
one everywhere. -/
theorem exists_ribbon_of_bands_eq {W : Diagram A B} {X : Diagram A' B'}
    (h : W.figure.bands = X.figure.bands) (r : Fin W.graph.ribbons) :
    ∃ i : Fin X.graph.ribbons × Bool, ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
      X.strand i.1 s' = W.strand r s ∧
      ∃ a > (0 : ℝ), outward (X.graph.dir i.1) • deriv (X.strand i.1) s' =
        (a * outward i.2) • outward (W.graph.dir r) • deriv (W.strand r) s := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ × ℝ × ℝ, ∀ s, w s = outward (W.graph.dir r) • deriv (W.strand r) s :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin X.graph.ribbons → ℝ → ℝ × ℝ × ℝ, ∀ r' s,
      x r' s = outward (X.graph.dir r') • deriv (X.strand r') s := ⟨_, fun _ _ => rfl⟩
  have hw0 : ∀ s ∈ Icc (0 : ℝ) 1, w s ≠ 0 := fun s hs => by
    rw [hw]
    exact smul_ne_zero (outward_ne_zero _) (W.deriv_strand_ne_zero r hs)
  have hwc : Continuous w := by
    rw [show w = outward (W.graph.dir r) • deriv (W.strand r) from funext hw]
    exact ((W.strand_contDiff r).continuous_deriv (by simp)).const_smul _
  have hxc : ∀ r', Continuous (x r') := fun r' => by
    rw [show x r' = outward (X.graph.dir r') • deriv (X.strand r') from funext (hx r')]
    exact ((X.strand_contDiff r').continuous_deriv (by simp)).const_smul _
  have hxx : ∀ {r₁ r₂ s₁ s₂}, s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 →
      X.strand r₁ s₁ = X.strand r₂ s₂ → r₁ = r₂ ∧ x r₁ s₁ = x r₂ s₂ := fun h₁ h₂ h => by
    obtain ⟨rfl, hd⟩ := X.deriv_strand_congr h₁ h₂ h
    exact ⟨rfl, by rw [hx, hx, hd]⟩
  simp only [← hw, ← hx]
  have hout : ∀ {a a' : ℝ} {b b' : Bool} {v : ℝ × ℝ × ℝ}, v ≠ 0 → 0 < a → 0 < a' →
      (a * outward b) • v = (a' * outward b') • v → b = b' := fun {a a' b b' v} hv ha ha' he => by
    have := smul_left_injective ℝ hv he
    cases b <;> cases b' <;> simp [outward] at this ⊢ <;> linarith
  have hcover : ∀ s ∈ Icc (0 : ℝ) 1, ∃ i : Fin X.graph.ribbons × Bool, ∃ s' ∈ Icc (0 : ℝ) 1,
      X.strand i.1 s' = W.strand r s ∧ ∃ a > (0 : ℝ), x i.1 s' = (a * outward i.2) • w s := by
    intro s hs
    have hz : (W.strand r s, (1 : ℝ) • (1 * outward (W.graph.dir r)) • deriv (W.strand r) s,
        (1 : ℝ) • W.framing r s + (0 : ℝ) • deriv (W.strand r) s) ∈ W.figure.bands :=
      ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, 1, one_ne_zero, rfl⟩
    rw [h] at hz
    obtain ⟨_, ⟨r', s', hs', a, ha, d, hd, c, rfl⟩, a', ha', he⟩ := hz
    have e1 := congrArg Prod.fst he
    have e2 := congrArg (fun z => z.2.1) he
    simp only [one_smul, one_mul, mul_smul, ← hw, ← hx] at e1 e2
    rw [smul_smul] at e2
    have h0 : a' * a ≠ 0 := mul_ne_zero ha' ha.ne'
    refine ⟨(r', decide (0 < a')), s', hs', e1.symm, |a' * a|⁻¹, inv_pos.2 (abs_pos.2 h0), ?_⟩
    rw [e2, smul_smul]
    refine (one_smul ℝ _).symm.trans (congrArg (· • x r' s') ?_)
    rcases lt_or_gt_of_ne ha' with hneg | hpos
    · rw [abs_of_neg (mul_neg_of_neg_of_pos hneg ha), decide_eq_false hneg.le.not_gt]
      simp only [outward]
      field_simp
      simp
    · rw [abs_of_pos (mul_pos hpos ha), decide_eq_true hpos]
      simp only [outward]
      field_simp
      simp
  refine exists_forall_mem_of_closed_cover (S := fun i : Fin X.graph.ribbons × Bool =>
    {s | ∃ s' ∈ Icc (0 : ℝ) 1, X.strand i.1 s' = W.strand r s ∧
      ∃ a > (0 : ℝ), x i.1 s' = (a * outward i.2) • w s}) ?_ hcover ?_
  · rintro ⟨r', b⟩
    have hdot : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => dot p.1 p.2 := by
      unfold dot
      fun_prop
    have hK : IsCompact (((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        {p | X.strand r' p.2 = W.strand r p.1}) ∩ {p | 0 ≤ outward b * dot (x r' p.2) (w p.1)}) :=
      ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq
        ((X.strand_contDiff r').continuous.comp continuous_snd)
        ((W.strand_contDiff r).continuous.comp continuous_fst))).inter_right
        (isClosed_le continuous_const (continuous_const.mul (hdot.comp
          (((hxc r').comp continuous_snd).prodMk (hwc.comp continuous_fst)))))
    refine (congrArg IsClosed (Set.ext fun s => ⟨?_, ?_⟩)).mpr
      (hK.image continuous_fst).isClosed
    · rintro ⟨⟨s', hs', h₁, a, ha, e⟩, hs⟩
      refine ⟨(s, s'), ⟨⟨⟨hs, hs'⟩, h₁⟩, ?_⟩, rfl⟩
      have := dot_self_pos (hw0 s hs)
      have e' : outward b * dot (x r' s') (w s) =
          (outward b * outward b) * a * dot (w s) (w s) := by
        simp only at e
        rw [e]
        simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [mem_ofPred_eq, e', outward_mul_self, one_mul]
      positivity
    · rintro ⟨⟨s, s'⟩, ⟨⟨⟨hs, hs'⟩, h₁⟩, h₂⟩, rfl⟩
      obtain ⟨⟨r'', b'⟩, s'', hs'', h₃, a, ha, e⟩ := hcover s hs
      obtain ⟨rfl, he⟩ := hxx hs'' hs' (h₃.trans h₁.symm)
      obtain rfl : b' = b := by
        have := dot_self_pos (hw0 s hs)
        simp only [mem_ofPred_eq] at h₂ e
        rw [← he, e] at h₂
        have e' : outward b * dot ((a * outward b') • w s) (w s) =
            (outward b * outward b') * (a * dot (w s) (w s)) := by
          simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [e'] at h₂
        have := mul_pos ha this
        cases b <;> cases b' <;> simp [outward] at h₂ ⊢ <;> linarith
      exact ⟨⟨s'', hs'', h₃, a, ha, e⟩, hs⟩
  · rintro s hs ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ ⟨s₁, hs₁, h₁, a₁, ha₁, e₁⟩ ⟨s₂, hs₂, h₂, a₂, ha₂, e₂⟩
    obtain ⟨rfl, he⟩ := hxx hs₁ hs₂ (h₁.trans h₂.symm)
    exact Prod.ext rfl (hout (hw0 s hs) ha₁ ha₂ (e₁.symm.trans (he.trans e₂)))

/-- Two families of closed ribbons with the same ribbons, stripped of their directions and colours:
there is a correspondence `e` of the ribbons and for every ribbon a sign, so that for all colours
the second family becomes the first when its colours are carried along and the ribbons of
negative sign are reversed. -/
theorem exists_equiv_of_bands_eq {W X : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hW : W.graph.coupons = 0) (hX : X.graph.coupons = 0) (h : W.figure.bands = X.figure.bands) :
    ∃ (e : Fin W.graph.ribbons ≃ Fin X.graph.ribbons) (b : Fin W.graph.ribbons → Bool),
      ∀ col : Fin X.graph.ribbons → C,
        (Turned.withColours W hW (fun r => col (e r)) fun r =>
          Turned.turnSign (b r) (W.graph.dir r)).figure =
        (Turned.withColours X hX col X.graph.dir).figure := by
  choose p hp using exists_ribbon_of_bands_eq h
  choose q hq using exists_ribbon_of_bands_eq h.symm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hqp (r) : (q (p r).1).1 = r := by
    obtain ⟨s', hs', h₁, -⟩ := hp r 0 h0
    obtain ⟨s, hs, h₂, -⟩ := hq (p r).1 s' hs'
    exact (W.strand_injective _ _ _ _ hs h0 (h₂.trans h₁)).1
  have hpq (r) : (p (q r).1).1 = r := by
    obtain ⟨s', hs', h₁, -⟩ := hq r 0 h0
    obtain ⟨s, hs, h₂, -⟩ := hp (q r).1 s' hs'
    exact (X.strand_injective _ _ _ _ hs h0 (h₂.trans h₁)).1
  refine ⟨⟨fun r => (p r).1, fun r => (q r).1, hqp, hpq⟩, fun r => !(p r).2, fun col => ?_⟩
  have hband {D : Diagram (Boundary.empty : Boundary C) Boundary.empty} (r : Fin D.graph.ribbons)
      {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {d : ℝ} (hd : 0 < d) (c : ℝ) :
      (D.strand r s, (1 : ℝ) • (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
        d • D.framing r s + c • deriv (D.strand r) s) ∈ D.figure.bands :=
    ⟨_, ⟨r, s, hs, 1, one_pos, d, hd, c, rfl⟩, 1, one_ne_zero, rfl⟩
  have hsign (r) : outward (Turned.turnSign (!(p r).2) (W.graph.dir r)) =
      outward (p r).2 * outward (W.graph.dir r) := by
    rw [Turned.outward_turnSign, Bool.not_not]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩)
    ((Turned.figure_withColours_snd W hW _ _).trans (Turned.figure_withColours_snd X hX _ _).symm)
  · rintro ⟨(r : Fin W.graph.ribbons), s, hs, a, ha, d, hd, c, rfl⟩
    have hz := hband (D := W) r hs hd c
    rw [h] at hz
    obtain ⟨_, ⟨r', s', hs', _, _, d', hd', c', rfl⟩, _, _, he⟩ := hz
    have e1 := congrArg Prod.fst he
    have e3 := congrArg (fun z => z.2.2) he
    obtain ⟨s'', hs'', h₁, a₀, ha₀, e⟩ := hp r s hs
    obtain ⟨hr, hd₀⟩ := X.deriv_strand_congr hs'' hs' (h₁.trans e1)
    subst hr
    refine ⟨_, s', hs', a / a₀, div_pos ha ha₀, d', hd', c', Prod.ext e1 (Prod.ext ?_
      (Prod.ext e3 rfl))⟩
    change (a * outward (Turned.turnSign (!(p r).2) (W.graph.dir r))) • deriv (W.strand r) s =
      (a / a₀ * outward (X.graph.dir (p r).1)) • deriv (X.strand (p r).1) s'
    rw [← hd₀, mul_smul (a / a₀), e, hsign, smul_smul, smul_smul]
    congr 1
    field_simp
  · rintro ⟨(r : Fin X.graph.ribbons), s, hs, a, ha, d, hd, c, rfl⟩
    have hz := hband (D := X) r hs hd c
    rw [← h] at hz
    obtain ⟨_, ⟨r', s', hs', _, _, d', hd', c', rfl⟩, _, _, he⟩ := hz
    have e1 := congrArg Prod.fst he
    have e3 := congrArg (fun z => z.2.2) he
    obtain ⟨s'', hs'', h₁, a₀, ha₀, e⟩ := hp r' s' hs'
    obtain ⟨hr, hd₀⟩ := X.deriv_strand_congr hs'' hs (h₁.trans e1.symm)
    subst hr
    refine ⟨r', s', hs', a * a₀, mul_pos ha ha₀, d', hd', c', Prod.ext e1 (Prod.ext ?_
      (Prod.ext e3 rfl))⟩
    change (a * outward (X.graph.dir (p r').1)) • deriv (X.strand (p r').1) s =
      (a * a₀ * outward (Turned.turnSign (!(p r').2) (W.graph.dir r'))) • deriv (W.strand r') s'
    rw [← hd₀, mul_smul a, e, hsign, smul_smul, smul_smul]
    congr 1
    ring

end RibbonGraphB.Diagram

namespace RibbonGraphB.Turned

section Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a family of closed ribbons with new colours. -/
theorem figure_withColours_fst {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h0 : Λ.graph.coupons = 0) (c : Fin Λ.graph.ribbons → C) :
    (withColours Λ h0 c Λ.graph.dir).figure.1 =
      {z | ∃ (Y : C) (r : Fin Λ.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
        (z.1, z.2.1, z.2.2.1, Y) ∈ Λ.figure.1 ∧ z.1 = Λ.strand r s ∧ z.2.2.2 = c r} := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, s, hs, a, ha, d, hd, e, rfl⟩
    exact ⟨Λ.colouring.ribbon r, r, s, hs, ⟨r, s, hs, a, ha, d, hd, e, rfl⟩, rfl, rfl⟩
  · rintro ⟨Y, r, s, hs, ⟨r', s', hs', a, ha, d, hd, e, he⟩, h₁, h₂⟩
    have e1 := congrArg Prod.fst he
    obtain rfl := (Λ.strand_injective _ _ _ _ hs hs' (h₁.symm.trans e1)).1
    refine ⟨r, s', hs', a, ha, d, hd, e, Prod.ext e1 (Prod.ext (congrArg (fun z => z.2.1) he)
      (Prod.ext (congrArg (fun z => z.2.2.1) he) h₂))⟩

/-- New colours do not change the ribbons stripped of their colours and directions. -/
theorem bands_withColours {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h0 : Λ.graph.coupons = 0) (c : Fin Λ.graph.ribbons → C) :
    (withColours Λ h0 c Λ.graph.dir).figure.bands = Λ.figure.bands := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, d, hd, e, rfl⟩, a', ha', rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, d, hd, e, rfl⟩, a', ha', rfl⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, d, hd, e, rfl⟩, a', ha', rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, d, hd, e, rfl⟩, a', ha', rfl⟩

end Labels

/-- The objects of `C` with a mark, which only those of `L` may carry. -/
structure MarkedColour {C : Type u} (L : Set C) where
  /-- The object. -/
  colour : C
  /-- The mark. -/
  mark : Bool
  mem : mark = true → colour ∈ L

namespace MarkedColour

variable {C : Type u} {L : Set C}

/-- Between any two marked colours there is one morphism. -/
instance : Category.{0} (MarkedColour L) where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance (X Y : MarkedColour L) : Subsingleton (X ⟶ Y) := inferInstanceAs (Subsingleton PUnit)

variable [Category.{v} C] [MonoidalCategory C]

instance : MonoidalCategory (MarkedColour L) where
  tensorObj X _ := X
  tensorUnit := ⟨𝟙_ C, false, by simp⟩
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  associator _ _ _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  leftUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩
  rightUnitor _ := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩

instance : RightRigidCategory (MarkedColour L) where
  rightDual X := { rightDual := X, exact := { coevaluation' := ⟨⟩, evaluation' := ⟨⟩ } }

end MarkedColour

end RibbonGraphB.Turned
