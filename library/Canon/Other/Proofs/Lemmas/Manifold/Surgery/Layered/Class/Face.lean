import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.PathWord

/-!
# Homotopic paths of cut systems have words equivalent below

Each face of the graph of cut systems is an identity of twists after a word reaching its first
system: a backtrack follows from the meridians, a slide from the pair of meridian curves of one
disc, a triangle from the braid relation with the meridians, and a square from the commuting of
twists along disjoint curves. So homotopic paths have words equivalent below.

## Main results

* `CutVertex.Face.haveEquivalentWords`: the two sides of a face have words equivalent below;
* `CutVertex.IsHomotopic.haveEquivalentWords`: so have homotopic paths.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open SignedBand (Positive)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡 2) F} {n : ℕ}
  {c : LayerCollar F}

namespace CutVertex

open LayerCollar.HasTwistMoves (LowerEquivalent)

variable (hm : c.HasTwistMoves o) (x₀ : CutVertex n F)

/-- After a word reaching the first system, a word of the first path may be replaced by one of the
second. -/
def HaveEquivalentWords (p q : List (CutVertex n F)) : Prop :=
  ∀ w s s', (∀ x ∈ p.head?, x₀.IsReached w x) → IsPathWord hm x₀ p s → IsPathWord hm x₀ q s' →
    hm.LowerEquivalent (hm.word w * hm.word s) (hm.word w * hm.word s')

variable {hm x₀} {x y z : CutVertex n F} {i j : Fin n} {w s : List (Positive o)}

/-- A curve is the core of a band of positive sign. -/
theorem exists_letter (o : ManifoldOrientation (𝓡 2) F) (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ b : Positive o, b.1.sign = 1 ∧ b.1.core.range = γ.range :=
  let ⟨b, hs, hb, _⟩ := Positive.exists_of_subset o isOpen_univ (subset_univ γ.range) 1
  ⟨b, hs, hb⟩

/-- The word of a path of one step is one of the step. -/
theorem IsPathWord.of_pair (h : IsPathWord hm x₀ [x, y] s) : IsEdgeWord hm x₀ x y s := by
  cases h with
  | cons h₁ h₂ => cases h₂; simpa using h₁

/-- The word of a path of two steps is made of one of each. -/
theorem IsPathWord.of_triple (h : IsPathWord hm x₀ [x, y, z] s) :
    ∃ s₁ s₂, s = s₁ ++ s₂ ∧ IsEdgeWord hm x₀ x y s₁ ∧ IsEdgeWord hm x₀ y z s₂ := by
  cases h with
  | cons h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂.of_pair⟩

/-- Every word of a neutral step may be dropped. -/
theorem IsEdgeWord.lowerEquivalent_of_isNeutralStep (hx₀ : c.IsLowerSystem x₀)
    (h : IsEdgeWord hm x₀ x y s) (hn : x.IsNeutralStep y) (hw : x₀.IsReached w x) :
    hm.LowerEquivalent (hm.word w * hm.word s) (hm.word w) := by
  rcases h.2 with ⟨-, hs⟩ | ⟨k, hk, hs⟩
  · exact hs w hw
  · exact hk.isNullWord_turn hx₀ hn hs w hw

/-- Every word of a simple step may be replaced by the twists along the new and the old curve. -/
theorem IsEdgeWord.lowerEquivalent_letters [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    (h : IsEdgeWord hm x₀ x y s) (hi : IsSimpleStepAt i x y)
    (hw : x₀.IsReached w x) {e a : Positive o} (hes : e.1.sign = 1) (has : a.1.sign = 1)
    (he : e.1.core.range = (y.curve i).range) (ha : a.1.core.range = (x.curve i).range) :
    hm.LowerEquivalent (hm.word w * hm.word s) (hm.word w * (hm.letter e * hm.letter a)) := by
  obtain ⟨r, hr, hturn⟩ := hi.exists_edgeWord (hm := hm) (x₀ := x₀)
  have hea : hm.word r = hm.letter e * hm.letter a :=
    (hturn.word_eq (s' := [e, a]) ⟨e, a, rfl, hes, has, he, ha⟩).trans (hm.word_cons e [a])
  rw [← hea]
  exact h.lowerEquivalent hx₀ hr hw

variable {x' y' : CutVertex n F}

/-- A step and the step back have a word which may be dropped. -/
theorem haveEquivalentWords_backtrack [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    (hxy : x.IsStep y) :
    HaveEquivalentWords hm x₀ [x, y, x] [x] := by
  intro w s s' hw hs hs'
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := hs.of_triple
  cases hs'
  have hwx : x₀.IsReached w x := hw x rfl
  rw [hm.word_nil, mul_one, hm.word_append, ← mul_assoc]
  rcases hxy with hn | ⟨i, hi⟩
  · have e₂ := h₂.lowerEquivalent_of_isNeutralStep hx₀ hn.symm (h₁.isReached hwx)
    rw [hm.word_append] at e₂
    exact e₂.trans (h₁.lowerEquivalent_of_isNeutralStep hx₀ hn hwx)
  · obtain ⟨a, has, ha⟩ := exists_letter o (x.curve i)
    obtain ⟨e, hes, he⟩ := exists_letter o (y.curve i)
    have e₂ := h₂.lowerEquivalent_letters hx₀ hi.symm (h₁.isReached hwx) has hes ha he
    rw [hm.word_append] at e₂
    have e₁ := (h₁.lowerEquivalent_letters hx₀ hi hwx hes has he ha).mul_right
      (hm.letter a * hm.letter e)
    have e₃ := (hm.lowerEquivalent_meridians hx₀ hwx (e := e) ha (has.trans hes.symm)
      (hi.meetsOnce_core he ha)).mul_right (hm.letter e)
    simp only [mul_assoc, inv_mul_cancel, mul_one] at e₁ e₂ e₃ ⊢
    exact e₂.trans (e₁.trans e₃)

/-- Two neutral steps have the words of one. -/
theorem haveEquivalentWords_neutral (hx₀ : c.IsLowerSystem x₀) (hxy : x.IsNeutralStep y)
    (hyz : y.IsNeutralStep z) (hxz : x.IsNeutralStep z) :
    HaveEquivalentWords hm x₀ [x, y, z] [x, z] := by
  intro w s s' hw hs hs'
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := hs.of_triple
  have hwx : x₀.IsReached w x := hw x rfl
  have e₂ := h₂.lowerEquivalent_of_isNeutralStep hx₀ hyz (h₁.isReached hwx)
  rw [hm.word_append] at e₂
  rw [hm.word_append, ← mul_assoc]
  exact e₂.trans ((h₁.lowerEquivalent_of_isNeutralStep hx₀ hxy hwx).trans
    (hs'.of_pair.lowerEquivalent_of_isNeutralStep hx₀ hxz hwx).symm)

/-- An isotopy commutes with the turns. -/
theorem haveEquivalentWords_transport [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    {h : F → F} {σ : Equiv.Perm (Fin n)}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h)
    (hx : ∀ i, h '' (x.curve i).range = (x'.curve (σ i)).range)
    (hy : ∀ i, h '' (y.curve i).range = (y'.curve (σ i)).range) (hxy : x.IsSimpleStep y)
    (hxy' : x'.IsSimpleStep y') : HaveEquivalentWords hm x₀ [x, x', y'] [x, y, y'] := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨k, hk⟩ := hxy'
  obtain rfl : k = σ i := by
    by_contra hne
    refine hi.range_ne i ((image_eq_image ?_).1 ((hx i).trans ((hk.2 _ fun e => hne e.symm).trans
      (hy i).symm)))
    obtain ⟨φ, rfl⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
    exact φ.injective
  intro w s s' hw hs hs'
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := hs.of_triple
  obtain ⟨t₁, t₂, rfl, g₁, g₂⟩ := hs'.of_triple
  have hwx : x₀.IsReached w x := hw x rfl
  have hxx' : x.IsIsotopyStep x' := ⟨h, σ, hh, hx⟩
  have hyy' : y.IsIsotopyStep y' := ⟨h, σ, hh, hy⟩
  obtain ⟨a, has, ha⟩ := exists_letter o (x.curve i)
  obtain ⟨e, hes, he⟩ := exists_letter o (y.curve i)
  obtain ⟨a', has', ha'⟩ := exists_letter o (x'.curve (σ i))
  obtain ⟨e', hes', he'⟩ := exists_letter o (y'.curve (σ i))
  have e₁ := (h₁.lowerEquivalent_of_isNeutralStep hx₀ (.inl hxx') hwx).mul_right (hm.word s₂)
  have e₂ := h₂.lowerEquivalent_letters hx₀ hk (hwx.trans_isotopyStep hxx') hes' has' he' ha'
  have e₃ := g₂.lowerEquivalent_of_isNeutralStep hx₀ (.inl hyy') (g₁.isReached hwx)
  have e₄ := g₁.lowerEquivalent_letters hx₀ hi hwx hes has he ha
  rw [← hm.letter_eq_of_isotopic hh (a := e) (b := e') (by rw [he, he', hy]) (hes.trans hes'.symm),
    ← hm.letter_eq_of_isotopic hh (a := a) (b := a') (by rw [ha, ha', hx]) (has.trans has'.symm)]
    at e₂
  simp only [hm.word_append, ← mul_assoc] at e₁ e₂ e₃ e₄ ⊢
  exact e₁.trans (e₂.trans (e₄.symm.trans e₃.symm))

/-- A turn at a curve crossing two disjoint curves once is the same at both. -/
theorem haveEquivalentWords_slide [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    (hxy : IsDisjointStepAt i x y) (hyz : IsSimpleStepAt i y z) (hxz : IsSimpleStepAt i x z) :
    HaveEquivalentWords hm x₀ [x, y, z] [x, z] := by
  intro w s s' hw hs hs'
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := hs.of_triple
  have hwx : x₀.IsReached w x := hw x rfl
  obtain ⟨a, has, ha⟩ := exists_letter o (x.curve i)
  obtain ⟨a', has', ha'⟩ := exists_letter o (y.curve i)
  obtain ⟨e, hes, he⟩ := exists_letter o (z.curve i)
  have e₁ := (h₁.lowerEquivalent_of_isNeutralStep hx₀ hxy.isNeutralStep hwx).mul_right
    (hm.letter e * hm.letter a')
  have e₂ := h₂.lowerEquivalent_letters hx₀ hyz (h₁.isReached hwx) hes has' he ha'
  rw [hm.word_append] at e₂
  have e₃ := hs'.of_pair.lowerEquivalent_letters hx₀ hxz hwx hes has he ha
  have hd : Disjoint a'.1.core.range a.1.core.range := by rw [ha', ha]; exact hxy.1.symm
  -- the two meridian curves of the disc of the new curve
  obtain ⟨r, hr, hturn⟩ := hxz.exists_edgeWord (hm := hm) (x₀ := x₀)
  have hmiss : ∀ {u : CutVertex n F} {b : Positive o}, IsSimpleStepAt i u z →
      b.1.core.range = (u.curve i).range →
      (z.curve i).MeetsOnce b.1.core ∧ ∀ l, l ≠ i → Disjoint (z.curve l).range b.1.core.range :=
    fun hu hb => ⟨(hu.1.of_range_eq hb.symm).symm, fun l hl => by
      rw [← hu.2 l hl, hb]
      exact (CutVertex.isCutSystem _).1 hl⟩
  have e₄ := hm.lowerEquivalent_pair hx₀ (hwx.append hr.1) (a := a') (b := a)
    (has'.trans has.symm) hd (hmiss hyz ha').1 (hmiss hxz ha).1 (hmiss hyz ha').2 (hmiss hxz ha).2
  rw [hm.word_append, hturn.word_eq (s' := [e, a]) ⟨e, a, rfl, hes, has, he, ha⟩,
    hm.word_cons e [a]] at e₄
  have hc : hm.letter a * (hm.letter a' * (hm.letter a)⁻¹) = hm.letter a' := by
    rw [← mul_assoc, (hm.letter_commute hd).symm.eq, mul_inv_cancel_right]
  simp only [hm.word_append, mul_assoc, hc] at e₁ e₂ e₃ e₄ ⊢
  exact e₂.trans (e₁.trans (e₄.trans e₃.symm))

/-- Across a triangle the words agree by the braid relation and the meridians. -/
theorem haveEquivalentWords_triangle [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    {e : ℝ × ℝ → F} {ε : ℤˣ} {h : F → F}
    (hxy : IsSimpleStepAt i x y) (hyz : IsSimpleStepAt i y z) (hxz : IsSimpleStepAt i x z)
    (he : IsAnnularBand (𝓡 2) e) (hcore : range (fun t => e (t, 0)) = (y.curve i).range)
    (hh : IsCompactlyIsotopicToId (𝓡 2) h)
    (him : h '' (Band.twist e (ε : ℤ) '' (x.curve i).range) = (z.curve i).range) :
    HaveEquivalentWords hm x₀ [x, y, z] [x, z] := by
  intro w s s' hw hs hs'
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := hs.of_triple
  have hwx : x₀.IsReached w x := hw x rfl
  obtain ⟨a, has, ha⟩ := exists_letter o (x.curve i)
  obtain ⟨b, hbs, hb⟩ := exists_letter o (y.curve i)
  obtain ⟨d, hds, hd⟩ := exists_letter o (z.curve i)
  obtain ⟨b₀, hb₀, -, hbcore, hbt, -⟩ := SignedBand.exists_isPositive o he ε
  set b' : Positive o := ⟨b₀, hb₀⟩
  have hb' : b'.1.core.range = b.1.core.range := (hbcore.trans hcore).trans hb.symm
  -- the third twist is the first conjugated by the second
  have hconj : hm.letter a * hm.letter b' = hm.letter b' * hm.letter d := by
    refine (hm.word_slide a b').trans (congrArg (hm.letter b' * ·) (?_ : hm.letter _ = hm.letter d))
    refine hm.letter_eq_of_isotopic hh ?_ (has.trans hds.symm)
    show h '' (a.1.map b₀.twist).core.range = d.1.core.range
    rw [a.1.range_core_map, ha, image_congr fun p _ => hbt p, him, hd]
  have hbr := hm.letter_braid has hbs (hxy.meetsOnce_core hb ha)
  have habs : hm.LowerEquivalent (hm.word w * hm.letter a) (hm.word w) :=
    hm.lowerEquivalent_absorb hx₀ hwx (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId
      (i := i) (by rw [image_id, ha])
  have habs' : hm.LowerEquivalent (hm.word w * (hm.letter a)⁻¹) (hm.word w) := by
    simpa using (habs.mul_right (hm.letter a)⁻¹).symm
  have hmer := hm.lowerEquivalent_meridians hx₀ hwx (e := b) ha (has.trans hbs.symm)
    (hxy.meetsOnce_core hb ha)
  have e₁ := (h₁.lowerEquivalent_letters hx₀ hxy hwx hbs has hb ha).mul_right
    (hm.letter d * hm.letter b)
  have e₂ := h₂.lowerEquivalent_letters hx₀ hyz (h₁.isReached hwx) hds hbs hd hb
  have e₃ := hs'.of_pair.lowerEquivalent_letters hx₀ hxz hwx hds has hd ha
  rw [hm.word_append] at e₂
  suffices key : hm.LowerEquivalent
      (hm.word w * (hm.letter b * hm.letter a) * (hm.letter d * hm.letter b))
      (hm.word w * (hm.letter d * hm.letter a)) by
    rw [hm.word_append, ← mul_assoc]
    exact e₂.trans (e₁.trans (key.trans e₃.symm))
  generalize hm.word w = W at habs habs' hmer
  generalize hA : hm.letter a = A at hconj hbr habs habs' hmer
  generalize hB : hm.letter b = B at hbr hmer
  generalize hm.letter d = D at hconj
  rcases Int.units_eq_one_or b₀.sign with hs₀ | hs₀
  · rw [hm.letter_eq_of_range hb' (hs₀.trans hbs.symm), hB] at hconj
    have hD : D = B⁻¹ * A * B := by rw [mul_assoc, hconj, inv_mul_cancel_left]
    have l₁ : W * (B * A) * (D * B) = W * A⁻¹ * (B * A * A) * (B * B) := by
      rw [hD]
      calc W * (B * A) * (B⁻¹ * A * B * B)
          = W * (A⁻¹ * (A * B * A) * B⁻¹) * (A * B * B) := by group
        _ = W * A⁻¹ * (B * A * A) * (B * B) := by rw [hbr]; group
    have l₂ : W * (D * A) = W * A * B := by
      rw [hD]
      calc W * (B⁻¹ * A * B * A) = W * B⁻¹ * (A * B * A) := by group
        _ = W * A * B := by rw [hbr]; group
    rw [l₁, l₂]
    refine ((habs'.mul_right _).mul_right _).trans ((hmer.mul_right _).trans ?_)
    rw [show W * B⁻¹ * (B * B) = W * B by group]
    exact (habs.mul_right B).symm
  · have hi' : hm.letter b' = B⁻¹ := by
      rw [← hB, ← hm.letter_inverse]
      exact hm.letter_eq_of_range hb' (hs₀.trans (by
        simp [SignedBand.Positive.inverse, SignedBand.inverse, hbs]))
    rw [hi'] at hconj
    have hD : D = B * A * B⁻¹ := by rw [mul_assoc, hconj, mul_inv_cancel_left]
    have l₁ : W * (B * A) * (D * B) = W * A * (B * A * A) := by
      rw [hD]
      calc W * (B * A) * (B * A * B⁻¹ * B) = W * (B * A * B) * A := by group
        _ = W * A * (B * A * A) := by rw [← hbr]; group
    have l₂ : W * (D * A) = W * A⁻¹ * (B * A * A) := by
      rw [hD]
      calc W * (B * A * B⁻¹ * A) = W * (A⁻¹ * (A * B * A) * B⁻¹) * A := by group
        _ = W * A⁻¹ * (B * A * A) := by rw [hbr]; group
    rw [l₁, l₂]
    exact (habs.mul_right _).trans (habs'.mul_right _).symm

/-- Replacements in different places commute. -/
theorem haveEquivalentWords_square [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    (hij : i ≠ j) (hxy : IsStepAt i x y) (hyz : IsStepAt j y z) (hxy' : IsStepAt j x y')
    (hy'z : IsStepAt i y' z) : HaveEquivalentWords hm x₀ [x, y, z] [x, y', z] := by
  intro w s s' hw hs hs'
  obtain ⟨s₁, s₂, rfl, h₁, h₂⟩ := hs.of_triple
  obtain ⟨t₁, t₂, rfl, g₁, g₂⟩ := hs'.of_triple
  have hwx : x₀.IsReached w x := hw x rfl
  have hwy := h₁.isReached hwx
  have hwy' := g₁.isReached hwx
  -- the steps of either place are of one kind
  have keep : ∀ {u v : CutVertex n F} {k l : Fin n}, IsStepAt k u v → l ≠ k →
      (u.curve l).range = (v.curve l).range :=
    fun h hl => h.elim (·.2 _ hl) (·.2 _ hl)
  have kind : ∀ {k : Fin n} {u v u' v' : CutVertex n F}, IsStepAt k u v → IsStepAt k u' v' →
      (u.curve k).range = (u'.curve k).range → (v.curve k).range = (v'.curve k).range →
      (IsDisjointStepAt k u v ∧ IsDisjointStepAt k u' v') ∨
        (IsSimpleStepAt k u v ∧ IsSimpleStepAt k u' v') := by
    intro k u v u' v' h h' eu ev
    rcases h with h | h <;> rcases h' with h' | h'
    · exact .inl ⟨h, h'⟩
    · exact absurd h.1 (by rw [eu, ev]; exact h'.1.not_disjoint)
    · exact absurd h'.1 (by rw [← eu, ← ev]; exact h.1.not_disjoint)
    · exact .inr ⟨h, h'⟩
  have xi := keep hxy' hij
  have zi := keep hyz hij
  have xj := keep hxy hij.symm
  have zj := keep hy'z hij.symm
  obtain ⟨a, has, ha⟩ := exists_letter o (x.curve i)
  obtain ⟨e, hes, he⟩ := exists_letter o (y.curve i)
  obtain ⟨a', has', ha'⟩ := exists_letter o (x.curve j)
  obtain ⟨e', hes', he'⟩ := exists_letter o (y'.curve j)
  simp only [hm.word_append, ← mul_assoc]
  rcases kind hxy hy'z xi zi with ⟨di, di'⟩ | ⟨si, si'⟩ <;>
    rcases kind hxy' hyz xj zj with ⟨dj, dj'⟩ | ⟨sj, sj'⟩
  · have e₁ := h₂.lowerEquivalent_of_isNeutralStep hx₀ dj'.isNeutralStep hwy
    have e₂ := g₂.lowerEquivalent_of_isNeutralStep hx₀ di'.isNeutralStep hwy'
    simp only [hm.word_append] at e₁ e₂
    exact (e₁.trans (h₁.lowerEquivalent_of_isNeutralStep hx₀ di.isNeutralStep hwx)).trans
      (e₂.trans (g₁.lowerEquivalent_of_isNeutralStep hx₀ dj.isNeutralStep hwx)).symm
  · have e₁ := h₂.lowerEquivalent_letters hx₀ sj' hwy hes' has' (he'.trans zj)
      (ha'.trans xj)
    have e₂ := g₂.lowerEquivalent_of_isNeutralStep hx₀ di'.isNeutralStep hwy'
    simp only [hm.word_append] at e₁ e₂
    exact (e₁.trans ((h₁.lowerEquivalent_of_isNeutralStep hx₀ di.isNeutralStep hwx).mul_right
      _)).trans (e₂.trans (g₁.lowerEquivalent_letters hx₀ sj hwx hes' has' he' ha')).symm
  · have e₁ := h₂.lowerEquivalent_of_isNeutralStep hx₀ dj'.isNeutralStep hwy
    have e₂ := g₂.lowerEquivalent_letters hx₀ si' hwy' hes has (he.trans zi) (ha.trans xi)
    simp only [hm.word_append] at e₁ e₂
    exact (e₁.trans (h₁.lowerEquivalent_letters hx₀ si hwx hes has he ha)).trans
      (e₂.trans ((g₁.lowerEquivalent_of_isNeutralStep hx₀ dj.isNeutralStep hwx).mul_right _)).symm
  · have e₁ := h₂.lowerEquivalent_letters hx₀ sj' hwy hes' has' (he'.trans zj)
      (ha'.trans xj)
    have e₂ := g₂.lowerEquivalent_letters hx₀ si' hwy' hes has (he.trans zi) (ha.trans xi)
    simp only [hm.word_append] at e₁ e₂
    have f₁ := e₁.trans ((h₁.lowerEquivalent_letters hx₀ si hwx hes has he ha).mul_right _)
    have f₂ := e₂.trans
      ((g₁.lowerEquivalent_letters hx₀ sj hwx hes' has' he' ha').mul_right _)
    have hcomm : Commute (hm.letter e * hm.letter a) (hm.letter e' * hm.letter a') := by
      have k₁ : Disjoint e.1.core.range e'.1.core.range := by
        rw [he, he', zi, zj]; exact z.isCutSystem.1 hij
      have k₂ : Disjoint e.1.core.range a'.1.core.range := by
        rw [he, ha', xj]; exact y.isCutSystem.1 hij
      have k₃ : Disjoint a.1.core.range e'.1.core.range := by
        rw [ha, he', xi]; exact y'.isCutSystem.1 hij
      have k₄ : Disjoint a.1.core.range a'.1.core.range := by
        rw [ha, ha']; exact x.isCutSystem.1 hij
      exact ((hm.letter_commute k₁).mul_right (hm.letter_commute k₂)).mul_left
        ((hm.letter_commute k₃).mul_right (hm.letter_commute k₄))
    have hswap : hm.word w * (hm.letter e * hm.letter a) * (hm.letter e' * hm.letter a') =
        hm.word w * (hm.letter e' * hm.letter a') * (hm.letter e * hm.letter a) := by
      rw [mul_assoc, hcomm.eq, ← mul_assoc]
    rw [hswap] at f₁
    exact f₁.trans f₂.symm

/-- The two sides of a face have words equivalent below. -/
theorem Face.haveEquivalentWords [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    {p q : List (CutVertex n F)} (h : Face p q) : HaveEquivalentWords hm x₀ p q := by
  cases h with
  | backtrack h _ => exact haveEquivalentWords_backtrack hx₀ h
  | neutral h h' h'' => exact haveEquivalentWords_neutral hx₀ h h' h''
  | @trivial x =>
    intro w s s' hw hs hs'
    cases hs'
    rw [hm.word_nil, mul_one]
    exact hs.of_pair.lowerEquivalent_of_isNeutralStep hx₀
      (.inl (IsIsotopyStep.of_range_eq (Equiv.refl _) fun _ => rfl)) (hw x rfl)
  | transport _ _ hh hx hy h h' => exact haveEquivalentWords_transport hx₀ hh hx hy h h'
  | triangle _ _ h h' h'' he hcore hh him =>
    exact haveEquivalentWords_triangle hx₀ h h' h'' he hcore hh him
  | slide _ h h' h'' => exact haveEquivalentWords_slide hx₀ h h' h''
  | square _ _ hij h h' h'' h''' =>
    exact haveEquivalentWords_square hx₀ hij h h' h'' h'''

/-- A change inside a path keeps the words up to equivalence below. -/
theorem IsMove.haveEquivalentWords [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    {p q : List (CutVertex n F)} (h : IsMove p q) : HaveEquivalentWords hm x₀ p q := by
  obtain ⟨u, v, f, g, hfg, rfl, rfl, -⟩ := h
  obtain ⟨hhead, hlast, hf, hg⟩ := hfg.ends
  obtain ⟨x, f', rfl⟩ := List.exists_cons_of_ne_nil hf
  obtain ⟨g', rfl⟩ : ∃ g', g = x :: g' := by
    obtain ⟨y, g', rfl⟩ := List.exists_cons_of_ne_nil hg
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact ⟨g', by rw [hhead]⟩
  obtain ⟨z, hz⟩ : ∃ z, (x :: f').getLast? = some z := ⟨_, List.getLast?_eq_some_getLast hf⟩
  obtain ⟨fl, hfl⟩ := List.getLast?_eq_some_iff.1 hz
  obtain ⟨gl, hgl⟩ := List.getLast?_eq_some_iff.1 (hlast.symm.trans hz)
  intro w s s' hw hs hs'
  simp only [List.append_assoc, List.cons_append] at hs hs'
  obtain ⟨s₁, s₂, rfl, k₁, k₂⟩ := IsPathWord.split u hs
  obtain ⟨t₁, t₂, rfl, l₁, l₂⟩ := IsPathWord.split u hs'
  rw [show x :: (f' ++ v) = fl ++ z :: v by rw [← List.cons_append, hfl]; simp] at k₂
  rw [show x :: (g' ++ v) = gl ++ z :: v by rw [← List.cons_append, hgl]; simp] at l₂
  obtain ⟨r₁, r₂, rfl, k₃, k₄⟩ := IsPathWord.split fl k₂
  obtain ⟨q₁, q₂, rfl, l₃, l₄⟩ := IsPathWord.split gl l₂
  rw [← hfl] at k₃
  rw [← hgl] at l₃
  have hw₀ : ∀ y ∈ (u ++ [x]).head?, x₀.IsReached w y := fun y hy => hw y (by
    cases u <;> simpa using hy)
  have hwt : x₀.IsReached (w ++ t₁) x := l₁.isReached hw₀ x (by simp)
  have hwq : x₀.IsReached (w ++ t₁ ++ q₁) z := l₃.isReached (by simpa using hwt) z (by
    rw [hgl]; simp)
  have e₁ := (k₁.lowerEquivalent hx₀ l₁ hw₀).mul_right (hm.word r₁ * hm.word r₂)
  have e₂ := (hfg.haveEquivalentWords (hm := hm) hx₀ (w ++ t₁) r₁ q₁ (by simpa using hwt)
    k₃ l₃).mul_right (hm.word r₂)
  have e₃ := k₄.lowerEquivalent hx₀ l₄ (w := w ++ t₁ ++ q₁) (by simpa using hwq)
  simp only [hm.word_append, mul_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

/-- Homotopic paths have words equivalent below. -/
theorem IsHomotopic.haveEquivalentWords (hx₀ : c.IsLowerSystem x₀) [CompactSpace F]
    {p q : List (CutVertex n F)} (h : IsHomotopic p q) (hp : IsPath p) :
    HaveEquivalentWords hm x₀ p q := by
  induction h with
  | rel _ _ h => exact h.haveEquivalentWords hx₀
  | refl => exact fun w s s' hw hs hs' => hs.lowerEquivalent hx₀ hs' hw
  | symm a b hab ih =>
    intro w s s' hw hs hs'
    exact (ih ((IsHomotopic.isPath_iff hab).2 hp) w s' s
      (by rwa [(IsHomotopic.ends hab).1]) hs' hs).symm
  | trans a b d hab _ ih ih' =>
    intro w s s' hw hs hs'
    have hb := (IsHomotopic.isPath_iff hab).1 hp
    have hends := (IsHomotopic.ends hab).1
    rcases b with _ | ⟨y, r⟩
    · obtain rfl : a = [] := List.head?_eq_none_iff.1 hends
      cases hs
    · obtain ⟨t, ht⟩ := exists_isPathWord (hm := hm) hx₀ y r hb
      exact (ih hp w s t hw hs ht).trans (ih' hb w t s' (hends ▸ hw) ht hs')

end CutVertex

end Canon
