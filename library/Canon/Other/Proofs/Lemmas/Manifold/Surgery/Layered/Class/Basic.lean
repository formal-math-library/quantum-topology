import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.Face
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Class.SameCore
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.SimplyConnected

/-!
# Words of twists with one vertex have one class at the lower end

Every word of twists along non-separating curves is equivalent below to the word of a path from
the lowest system to its image under the twists: at the end of such a word the twist along a
non-separating curve is absorbed at a system containing that curve, and the path there and back
is taken along. Homotopic paths have words equivalent below, and paths with the same ends are
homotopic. So words which carry the lowest system to the same handlebody are equivalent below.

## Main results

* `CutVertex.exists_isPathWord_of_word`: the path of a word;
* `CutVertex.lowerEquivalent_of_reflTransGen`: words with one handlebody are equivalent below.
-/

noncomputable section

open Set Function Relation
open scoped Manifold ContDiff

namespace Canon

open SignedBand (Positive)

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡 2) F} {n : ℕ}

/-- A twist moves to the start of a word as it turns the word by the twist. -/
theorem LayerCollar.HasTwistMoves.word_mul_letter_eq {c : LayerCollar F}
    (hm : c.HasTwistMoves o) (s : List (Positive o)) (b : Positive o) :
    hm.word s * hm.letter b = hm.letter b *
      hm.word (s.map fun a => a.map b.1.twist (b.1.isOrientationPreserving_twist o)) := by
  induction s with
  | nil => rw [List.map_nil, hm.word_nil, one_mul, mul_one]
  | cons a s ih =>
    rw [List.map_cons, hm.word_cons, hm.word_cons, mul_assoc, ih, ← mul_assoc, ← mul_assoc,
      show hm.letter a * hm.letter b =
        hm.letter b * hm.letter (a.map b.1.twist (b.1.isOrientationPreserving_twist o))
      from hm.word_slide a b]

namespace CutVertex

open LayerCollar.HasTwistMoves (LowerEquivalent)

variable {c : LayerCollar F} {hm : c.HasTwistMoves o} {x₀ x y z : CutVertex n F}
  {p q : List (CutVertex n F)} {s t w : List (Positive o)}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A step makes a path from its source to its target. -/
theorem IsStep.isPathBetween (h : x.IsStep y) : IsPathBetween x y [x, y] :=
  ⟨List.IsChain.cons_cons h (List.isChain_singleton y), rfl, rfl⟩

/-- Every path between two systems has a word. -/
theorem IsPathBetween.exists_isPathWord [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    (h : IsPathBetween x y p) : ∃ s, IsPathWord hm x₀ p s := by
  obtain ⟨r, rfl⟩ := h.exists_cons
  exact CutVertex.exists_isPathWord hx₀ x r h.1

/-- Words of two paths give one of the path joined of them. -/
theorem IsPathWord.append (hp : IsPathBetween x y p) (hq : IsPathBetween y z q)
    (hs : IsPathWord hm x₀ p s) (ht : IsPathWord hm x₀ q t) :
    IsPathWord hm x₀ (p ++ q.tail) (s ++ t) := by
  obtain ⟨r, rfl⟩ := hq.exists_cons
  obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 hp.2.2
  simpa using IsPathWord.join u hs ht

/-- A word of a path from the lowest system reaches its end. -/
theorem IsPathWord.isReached_end (hp : IsPathBetween x₀ y p) (hs : IsPathWord hm x₀ p s) :
    x₀.IsReached s y :=
  hs.isReached (w := []) (fun x hx => by
    rw [hp.2.1, Option.mem_def, Option.some.injEq] at hx
    exact hx ▸ isReached_nil x₀) y hp.2.2

/-- Words of homotopic paths from the lowest system are equivalent below. -/
theorem IsPathWord.lowerEquivalent_of_isHomotopic [CompactSpace F] (hx₀ : c.IsLowerSystem x₀)
    (hp : IsPathBetween x₀ y p) (hs : IsPathWord hm x₀ p s) (ht : IsPathWord hm x₀ q t)
    (h : IsHomotopic p q) : hm.LowerEquivalent (hm.word s) (hm.word t) := by
  have h' := h.haveEquivalentWords hx₀ hp.1 [] s t (fun x hx => by
    rw [hp.2.1, Option.mem_def, Option.some.injEq] at hx
    exact hx ▸ isReached_nil x₀) hs ht
  rwa [hm.word_nil, one_mul, one_mul] at h'

/-- A twist carries the words of steps to those of their images. -/
theorem IsEdgeWord.map (hs : IsEdgeWord hm x₀ x y s) (b : Positive o) :
    IsEdgeWord hm x₀ (x.map b.1.twist) (y.map b.1.twist)
      (s.map fun a => a.map b.1.twist (b.1.isOrientationPreserving_twist o)) := by
  set φ := b.1.twist
  set hφ := b.1.isOrientationPreserving_twist o
  have htw : ∀ p, Positive.twists (s.map fun a => a.map φ hφ) (φ p) =
      φ (Positive.twists s p) := fun p => by
    have := TwistWord.toDiffeomorph_map (s.map Subtype.val) φ p
    rw [List.map_map] at this
    show TwistWord.toDiffeomorph ((s.map fun a => a.map φ hφ).map Subtype.val) (φ p) = _
    rw [List.map_map]
    exact this
  refine ⟨IsIsotopyStep.trans (.of_range_eq (Equiv.refl _) fun i => ?_) (hs.1.map φ), ?_⟩
  · simp only [range_map_curve, image_image, Equiv.refl_apply]
    exact image_congr fun p _ => htw p
  rcases hs.2 with ⟨hn, hnull⟩ | ⟨i, hi, hturn⟩
  · refine .inl ⟨hn.map φ, fun w hw => ?_⟩
    have hw' : x₀.IsReached (w ++ [b.inverse]) x := hw.append
      (.of_range_eq (Equiv.refl _) fun i => by
        simp only [range_map_curve, image_image, Equiv.refl_apply]
        refine (image_congr fun p _ => ?_).trans (image_id' _)
        show Band.twist b.1.band ((-b.1.sign : ℤˣ) : ℤ) (b.1.twist p) = p
        rw [Units.val_neg]
        exact b.1.twist.left_inv p)
    have hsb : hm.word s * hm.letter b = hm.letter b * hm.word (s.map fun a => a.map φ hφ) :=
      hm.word_mul_letter_eq s b
    have e := (hnull _ hw').mul_right (hm.letter b)
    rw [hm.word_append, mul_assoc, hsb, hm.word_cons, hm.word_nil, mul_one, ← mul_assoc,
      mul_assoc (hm.word w) (hm.letter b.inverse) (hm.letter b), hm.letter_inverse_mul,
      mul_one] at e
    exact e
  · obtain ⟨e, a, rfl, hes, has, he, ha⟩ := hturn
    refine .inr ⟨i, ⟨?_, fun j hj => by rw [range_map_curve, range_map_curve, hi.2 j hj]⟩,
      e.map φ hφ, a.map φ hφ, rfl, hes, has, ?_, ?_⟩
    · exact hi.1.mapDiffeomorph φ
    · rw [show (e.map φ hφ).1.core.range = _ from e.1.range_core_map φ, he, range_map_curve]
    · rw [show (a.map φ hφ).1.core.range = _ from a.1.range_core_map φ, ha, range_map_curve]

/-- A twist carries the words of paths to those of their images. -/
theorem IsPathWord.map (hs : IsPathWord hm x₀ p s) (b : Positive o) :
    IsPathWord hm x₀ (p.map fun x => x.map b.1.twist)
      (s.map fun a => a.map b.1.twist (b.1.isOrientationPreserving_twist o)) := by
  induction hs with
  | single x => exact .single _
  | cons h _ ih =>
    rw [List.map_append]
    exact .cons (h.map b) ih

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A diffeomorphism carries a path to one between the images of its ends. -/
theorem IsPathBetween.map (h : IsPathBetween x y p) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) :
    IsPathBetween (x.map φ) (y.map φ) (p.map fun u => u.map φ) := by
  refine ⟨?_, by simp [h.2.1], by simp [h.2.2]⟩
  refine (List.isChain_map fun u : CutVertex n F => u.map φ).2 (h.1.imp ?_)
  rintro u v (hn | ⟨i, hi⟩)
  · exact .inl (hn.map φ)
  · exact .inr ⟨i, hi.1.mapDiffeomorph φ,
      fun j hj => by rw [range_map_curve, range_map_curve, hi.2 j hj]⟩

/-- A non-separating curve is a curve of some system. -/
theorem exists_range_curve_eq [ConnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (x : CutVertex n F) {γ : SimpleClosedCurve (𝓡 2) F} (hγ : IsPreconnected γ.rangeᶜ) :
    ∃ (z : CutVertex n F) (i : Fin n), (z.curve i).range = γ.range := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact absurd (by simpa [compl_eq_univ_sdiff] using hγ) (x.maximal γ isEmptyElim)
  obtain ⟨i⟩ := hn
  have hne : ∀ δ : SimpleClosedCurve (𝓡 2) F, IsPreconnected δ.rangeᶜ →
      IsCutSystem fun _ : Fin 1 => δ := fun δ hδ => by
    refine ⟨fun a b h => absurd (Subsingleton.elim a b) h, ?_⟩
    rw [iUnion_const]
    refine ⟨nonempty_compl.2 fun h => ?_, hδ⟩
    have hint : interior δ.range = ∅ :=
      interior_eq_empty_of_subset_curves (I := 𝓡 2) (ι := Unit) (γ := fun _ => δ.toFun)
        (s := fun _ => univ) (by simp)
        (fun _ t _ => (δ.contMDiff_toFun t).of_le (by simp))
        (by simp [SimpleClosedCurve.range, image_univ, iUnion_const])
    rw [h, interior_univ] at hint
    exact univ_nonempty.ne_empty hint
  have hi : IsPreconnected (x.curve i).rangeᶜ := by
    simpa using x.isCutSystem.isPreconnected_compl {i}
  obtain ⟨u, h, -, hh, him⟩ := exists_word_image_eq o (hne _ hi) (hne γ hγ)
  obtain ⟨φ, rfl⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
  refine ⟨x.map ((TwistWord.toDiffeomorph u).trans φ), i, ?_⟩
  rw [range_map_curve, ← him 0, image_image]
  rfl

variable (hx₀ : c.IsLowerSystem x₀)
include hx₀

/-- A word of twists along non-separating curves is equivalent below to the word of a path from
the lowest system to its image. -/
theorem exists_isPathWord_of_word [CompactSpace F] [ConnectedSpace F] (l : List (Positive o))
    (hl : ∀ b ∈ l, IsPreconnected b.1.core.rangeᶜ) :
    ∃ (p : List (CutVertex n F)) (s : List (Positive o)),
      IsPathBetween x₀ (x₀.map (Positive.twists l)) p ∧ IsPathWord hm x₀ p s ∧
        hm.LowerEquivalent (hm.word l) (hm.word s) := by
  induction l using List.reverseRecOn with
  | nil =>
    have h : x₀.IsIsotopyStep (x₀.map (Positive.twists ([] : List (Positive o)))) :=
      .symm (isReached_nil x₀)
    exact ⟨_, [] ++ [], IsStep.isPathBetween (.inl (.inl h)), .cons h.isEdgeWord_nil (.single _),
      LowerEquivalent.refl hm _⟩
  | append_singleton l b ih =>
    obtain ⟨p, s, hp, hs, hls⟩ := ih fun a ha => hl a (List.mem_append_left _ ha)
    set X := x₀.map (Positive.twists l)
    obtain ⟨u, i, hu⟩ := exists_range_curve_eq o x₀ (hl b (by simp))
    obtain ⟨r, hr, hrX, hru⟩ := exists_isPath o X u
    have hr' : IsPathBetween X u r := ⟨hr, hrX, hru⟩
    obtain ⟨t, ht⟩ := hr'.exists_isPathWord (hm := hm) hx₀
    -- a band with the same core whose twist keeps the system
    obtain ⟨b', hb's, hb', hfix⟩ := Positive.exists_of_subset o (u.isOpen_complExcept i)
      (γ := b.1.core) (hu ▸ u.range_subset_complExcept i) b.1.sign
    have hkeep : u.IsIsotopyStep (u.map b'.1.twist) := .of_range_eq (Equiv.refl _) fun j => by
      rw [Equiv.refl_apply, range_map_curve]
      rcases eq_or_ne j i with rfl | hj
      · rw [hu, ← hb']
        exact (b'.1.image_twist_range_core).symm
      · exact ((image_congr fun q hq => hfix q fun hc =>
          hc (mem_biUnion (mem_compl_singleton_iff.2 hj) hq)).trans (image_id' _)).symm
    -- the loop from the image of the path back to itself
    set φ := b'.1.twist
    set hφ := b'.1.isOrientationPreserving_twist o
    have hr₂ := hr'.map φ
    obtain ⟨t', ht'⟩ := hr₂.reverse.exists_isPathWord (hm := hm) hx₀
    have hend : (X.map φ).IsIsotopyStep (x₀.map (Positive.twists (l ++ [b]))) := by
      obtain ⟨h, hh, hhb⟩ := Positive.exists_isotopy_twist b' b hb' hb's
      refine ⟨h, Equiv.refl _, hh, fun j => ?_⟩
      simp only [X, range_map_curve, Equiv.refl_apply, Positive.image_twists_append,
        image_image]
      exact image_congr fun q _ => hhb _
    have hreach : x₀.IsReached (s ++ t) u := (hs.append hp hr' ht).isReached_end (hp.append hr')
    have hreach' : x₀.IsReached (s ++ [b']) (X.map φ) := (hs.isReached_end hp).append
      (.of_range_eq (Equiv.refl _) fun j => by simp only [range_map_curve, Equiv.refl_apply]; rfl)
    -- the new path: out, round, back
    have p₁ := hp.append hr'
    have w₁ := hs.append hp hr' ht
    have p₂ := p₁.append (IsStep.isPathBetween (.inl (.inl hkeep)))
    have w₂ := w₁.append p₁ (IsStep.isPathBetween (.inl (.inl hkeep)))
      (.cons hkeep.isEdgeWord_nil (.single _))
    have p₃ := p₂.append hr₂.reverse
    have w₃ := w₂.append p₂ hr₂.reverse ht'
    have w₄ := w₃.append p₃ (IsStep.isPathBetween (.inl (.inl hend)))
      (.cons hend.isEdgeWord_nil (.single _))
    refine ⟨_, _, p₃.append (IsStep.isPathBetween (.inl (.inl hend))), w₄, ?_⟩
    simp only [List.append_nil, hm.word_append]
    -- the twist slides along the path and is absorbed at its end
    have hbb : hm.letter b = hm.letter b' := hm.letter_eq_of_range hb'.symm hb's.symm
    have habs := hm.lowerEquivalent_absorb hx₀ hreach (a := b') (i := i)
      (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId
      (by rw [image_id, hu, hb'])
    have htb : hm.word t * hm.letter b' = hm.letter b' * hm.word (t.map fun a => a.map φ hφ) :=
      hm.word_mul_letter_eq t b'
    rw [hm.word_append] at habs
    rw [mul_assoc, htb, ← mul_assoc] at habs
    -- the image of the path and its reverse cancel
    obtain ⟨r₀, hr₀⟩ := hr₂.exists_cons
    have hloop : IsHomotopic ((r.map fun v => v.map φ) ++ (r.map fun v => v.map φ).reverse.tail)
        [X.map φ] := by
      rw [hr₀]
      exact isHomotopic_append_reverse r₀ _ (hr₀ ▸ hr₂.1)
    have hback := hloop.haveEquivalentWords hx₀ (hr₂.append hr₂.reverse).1
      (s ++ [b']) _ [] (fun v hv => by
        rw [(hr₂.append hr₂.reverse).2.1, Option.mem_def, Option.some.injEq] at hv
        exact hv ▸ hreach') ((ht.map b').append hr₂ hr₂.reverse ht') (.single _)
    simp only [hm.word_append, hm.word_nil, mul_one, ← mul_assoc] at hback
    show hm.LowerEquivalent (hm.word l * hm.letter b) _
    rw [hbb]
    exact (hls.mul_right _).trans (hback.symm.trans (habs.mul_right _))

/-- Two words of twists along non-separating curves whose images of the lowest system are joined
by neutral steps are equivalent below. -/
theorem lowerEquivalent_of_reflTransGen [CompactSpace F] [ConnectedSpace F]
    {l l' : List (Positive o)} (hl : ∀ b ∈ l, IsPreconnected b.1.core.rangeᶜ)
    (hl' : ∀ b ∈ l', IsPreconnected b.1.core.rangeᶜ)
    (h : ReflTransGen IsNeutralStep (x₀.map (Positive.twists l))
      (x₀.map (Positive.twists l'))) :
    hm.LowerEquivalent (hm.word l) (hm.word l') := by
  have key : ∀ y, ReflTransGen IsNeutralStep (x₀.map (Positive.twists l)) y →
      ∃ (p : List (CutVertex n F)) (s : List (Positive o)),
        IsPathBetween x₀ y p ∧ IsPathWord hm x₀ p s ∧
          hm.LowerEquivalent (hm.word l) (hm.word s) := by
    intro y hy
    induction hy with
    | refl => exact exists_isPathWord_of_word hx₀ l hl
    | @tail a b _ hab ih =>
      obtain ⟨p, s, hp, hs, hls⟩ := ih
      obtain ⟨t, ht, hnull⟩ := hab.exists_edgeWord (hm := hm) hx₀
      refine ⟨_, _, hp.append (IsStep.isPathBetween (.inl hab)),
        hs.append hp (IsStep.isPathBetween (.inl hab)) (.cons ht (.single _)), hls.trans ?_⟩
      rw [List.append_nil, hm.word_append]
      exact (hnull s (hs.isReached_end hp)).symm
  obtain ⟨p, s, hp, hs, hls⟩ := key _ h
  obtain ⟨p', s', hp', hs', hls'⟩ := exists_isPathWord_of_word (hm := hm) hx₀ l' hl'
  exact hls.trans ((hs.lowerEquivalent_of_isHomotopic hx₀ hp hs'
    (isHomotopic o hp.1 hp'.1 (hp.2.1.trans hp'.2.1.symm) (hp.2.2.trans hp'.2.2.symm))).trans
      hls'.symm)

end CutVertex

end Canon
