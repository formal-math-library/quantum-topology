/-
Moving the crossings of a walk along lines of marks.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Path

/-!
# Shifts

A walk is shifted to another when its crossings with the marks slide along the lines to those of
the other one and the segments between agree in the faces, up to factors at the two ends. Shifted
closed walks have conjugate values in the complex, cross the marks equally often and are trivial
together.

## Main definitions

* `PatternedComplex.Shift`.
* `PatternedComplex.piOfFace`: from the group of the faces to that of the complex.

## Main results

* `PatternedComplex.Shift.isTrivialWalk`, `PatternedComplex.Shift.piValue_eq`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- The walk `l` shifts to `l'` with the factor `g` before them and `h` after them. -/
inductive Shift : C.FacePi → List (Fin C.size) → List (Fin C.size) → C.FacePi → Prop
  /-- Segments without marks. -/
  | segment {g h : C.FacePi} {s s' : List (Fin C.size)} : (∀ e ∈ s, C.mark e = false) →
      (∀ e ∈ s', C.mark e = false) → g * C.faceValue s = C.faceValue s' * h → Shift g s s' h
  /-- A crossing slides. -/
  | crossing {g σ τ h : C.FacePi} {s s' l l' : List (Fin C.size)} {d d' : Fin C.size} :
      (∀ e ∈ s, C.mark e = false) → (∀ e ∈ s', C.mark e = false) → C.mark d = true →
      C.mark d' = true → C.Slide d σ d' τ → g * C.faceValue s * σ = C.faceValue s' →
      Shift τ l l' h → Shift g (s ++ d :: l) (s' ++ d' :: l') h

/-- The homomorphism from the group of the faces to that of the complex. -/
noncomputable def piOfFace : C.FacePi →* C.Pi :=
  C.piCochain.toFaceCochain.hom

variable {C}

/-- Values in the faces go to values in the complex. -/
theorem piOfFace_faceValue (l : List (Fin C.size)) :
    C.piOfFace (C.faceValue l) = C.piValue l := by
  simp only [piOfFace, faceValue, piValue, map_walkValue, FaceCochain.hom_corner]
  rfl

/-- Values in the faces multiply along walks. -/
theorem faceValue_append (l m : List (Fin C.size)) :
    C.faceValue (l ++ m) = C.faceValue l * C.faceValue m :=
  walkValue_append _ l m

/-- Values in the complex multiply along walks. -/
theorem piValue_append (l m : List (Fin C.size)) :
    C.piValue (l ++ m) = C.piValue l * C.piValue m :=
  walkValue_append _ l m

/-- The value in the faces from the first crossing. -/
theorem faceValue_cons (d : Fin C.size) (l : List (Fin C.size)) :
    C.faceValue (d :: l) = C.faceValue [d] * C.faceValue l :=
  faceValue_append [d] l

/-- The empty walk has value one in the faces. -/
@[simp]
theorem faceValue_nil : C.faceValue [] = 1 :=
  rfl

/-- Walks that rotate to a trivial one are trivial. -/
theorem IsTrivialWalk.of_rotate {l : List (Fin C.size)} {k : ℕ}
    (h : C.IsTrivialWalk (l.rotate k)) : C.IsTrivialWalk l := by
  cases h with
  | null hm hv =>
    refine .null (fun d hd => hm d (List.mem_rotate.2 hd)) ?_
    rcases eq_or_ne l [] with rfl | hl
    · rfl
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take
      (Nat.mod_lt _ (List.length_pos_of_ne_nil hl)).le, faceValue_append] at hv
    conv_lhs => rw [← List.take_append_drop (k % l.length) l]
    rw [faceValue_append, eq_inv_of_mul_eq_one_left hv, mul_inv_cancel]
  | line n he hd hx hs hsl hb ha =>
    rw [List.rotate_rotate] at he
    exact .line _ he hd hx hs hsl hb ha
  | tripod n d x s a b he hd hs hx hsec =>
    rw [List.rotate_rotate] at he
    exact .tripod _ d x s a b he hd hs hx hsec

/-- All corners round a vertex of the boundary are in the boundary. -/
theorem kind_turn_pow_ne_iff (d : Fin C.size) (n : ℕ) :
    C.kind ((C.turn ^ n) d) ≠ .glued ↔ C.kind d ≠ .glued := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, kind_turn_ne_iff, ih]

/-- A sector stays in the boundary. -/
theorem Sector.kind_ne_iff {d x : Fin C.size} (h : C.Sector d x) :
    C.kind x ≠ .glued ↔ C.kind d ≠ .glued := by
  obtain ⟨-, -, n, -, rfl, -⟩ := h
  exact kind_turn_pow_ne_iff d n

/-- **Sliding** does not change the value of a crossing up to the two paths. -/
theorem Slide.crossing_eq {d d' : Fin C.size} {a b : C.FacePi} (h : C.Slide d a d' b) :
    (C.kind d ≠ .glued ↔ C.kind d' ≠ .glued) ∧ (C.kind d ≠ .glued →
      C.crossing C.piCochain.corner d =
        C.piOfFace a * C.crossing C.piCochain.corner d' * C.piOfFace b) := by
  induction h with
  | refl d => simp
  | @vertex d x hdx hxd hne =>
    have hmate : C.kind (C.boundaryMate x) ≠ .glued ↔ C.kind x ≠ .glued :=
      ⟨fun h hx => h (by rw [boundaryMate_of_glued hx, hx]), kind_boundaryMate_ne⟩
    refine ⟨hdx.kind_ne_iff.symm.trans hmate.symm, fun hd => ?_⟩
    rw [eq_inv_of_mul_eq_one_left (C.piCochain.crossing_mate (hdx.kind_ne_iff.2 hd))]
    have hc : ∀ z, C.piOfFace (C.faceCorner z) = C.piCochain.corner z := fun z =>
      FaceCochain.hom_corner _ z
    simp only [map_mul, map_inv, hc, crossing]
    group
  | @reverse d d' a b _ ih =>
    have hmate : ∀ z, C.kind (C.boundaryMate z) ≠ .glued ↔ C.kind z ≠ .glued := fun z =>
      ⟨fun h hz => h (by rw [boundaryMate_of_glued hz, hz]), kind_boundaryMate_ne⟩
    refine ⟨by rw [hmate, hmate, ih.1], fun hd => ?_⟩
    rw [hmate] at hd
    rw [eq_inv_of_mul_eq_one_left (C.piCochain.crossing_mate hd),
      eq_inv_of_mul_eq_one_left (C.piCochain.crossing_mate (ih.1.1 hd)), ih.2 hd]
    simp only [map_inv]
    group
  | symm _ ih =>
    refine ⟨ih.1.symm, fun hd => ?_⟩
    rw [ih.2 (ih.1.2 hd)]
    simp only [map_inv]
    group
  | trans _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hd => ?_⟩
    rw [ih.2 hd, ih'.2 (ih.1.1 hd)]
    simp only [map_mul]
    group

namespace Shift

/-- Every walk shifts to itself. -/
protected theorem refl (l : List (Fin C.size)) : C.Shift 1 l l 1 := by
  suffices ∀ l, ∀ s : List (Fin C.size), (∀ e ∈ s, C.mark e = false) → C.Shift 1 (s ++ l) (s ++ l) 1
    from this l [] (by simp)
  intro l
  induction l with
  | nil =>
    intro s hs
    rw [List.append_nil]
    exact .segment hs hs (by simp)
  | cons e l ih =>
    intro s hs
    cases he : C.mark e
    · have := ih (s ++ [e]) (by simpa [or_imp, forall_and] using ⟨hs, he⟩)
      simpa using this
    · exact .crossing hs hs he he (.refl e) (by simp) (ih [] (by simp))

/-- Shifts one after the other. -/
theorem append {g h k : C.FacePi} {l l' m m' : List (Fin C.size)} (hl : C.Shift g l l' h)
    (hm : C.Shift h m m' k) : C.Shift g (l ++ m) (l' ++ m') k := by
  induction hl with
  | @segment g h s s' hs hs' he =>
    cases hm with
    | segment ht ht' hf =>
      refine .segment (by simpa [or_imp, forall_and] using ⟨hs, ht⟩)
        (by simpa [or_imp, forall_and] using ⟨hs', ht'⟩) ?_
      rw [faceValue_append, faceValue_append, ← mul_assoc, he, mul_assoc, hf, mul_assoc]
    | crossing ht ht' hd hd' hsl hf hrest =>
      rw [← List.append_assoc, ← List.append_assoc]
      refine .crossing (by simpa [or_imp, forall_and] using ⟨hs, ht⟩)
        (by simpa [or_imp, forall_and] using ⟨hs', ht'⟩) hd hd' hsl ?_ hrest
      rw [faceValue_append, faceValue_append, ← hf, ← mul_assoc, he]
      group
  | crossing hs hs' hd hd' hsl he _ ih =>
    simp only [List.append_assoc, List.cons_append]
    exact .crossing hs hs' hd hd' hsl he (ih hm)

/-- Shifting to a walk without marks. -/
theorem of_unmarked {g h : C.FacePi} {l l' : List (Fin C.size)} (hl : C.Shift g l l' h)
    (h' : ∀ e ∈ l', C.mark e = false) :
    (∀ e ∈ l, C.mark e = false) ∧ g * C.faceValue l = C.faceValue l' * h := by
  cases hl with
  | segment hs _ he => exact ⟨hs, he⟩
  | @crossing _ _ _ _ _ _ _ _ _ d' _ _ _ hd' _ _ _ =>
    exact absurd hd' (by simp [h' d' (by simp)])

/-- A shift splits at a mark of the second walk. -/
theorem exists_split {g h : C.FacePi} {l l' : List (Fin C.size)} (hl : C.Shift g l l' h)
    {p q : List (Fin C.size)} {d' : Fin C.size} (he : l' = p ++ d' :: q)
    (hd' : C.mark d' = true) :
    ∃ p₀ d q₀ σ τ, l = p₀ ++ d :: q₀ ∧ C.mark d = true ∧ C.Slide d σ d' τ ∧
      C.Shift g p₀ p σ⁻¹ ∧ C.Shift τ q₀ q h := by
  induction hl generalizing p with
  | segment _ hs' _ =>
    subst he
    exact absurd hd' (by simp [hs' d' (by simp)])
  | @crossing g σ τ h s s' l l' d e hs hs' hd hde hsl hv hrest ih =>
    rcases List.append_eq_append_iff.1 he with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
    · cases a with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 ha
        rw [List.append_nil]
        exact ⟨s, d, l, σ, τ, rfl, hd, hsl, .segment hs hs' (eq_mul_inv_of_mul_eq hv), hrest⟩
      | cons f a =>
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 ha
        obtain ⟨p₀, d₀, q₀, σ₀, τ₀, rfl, hd₀, hsl₀, hp₀, hq₀⟩ := ih rfl
        exact ⟨s ++ d :: p₀, d₀, q₀, σ₀, τ₀, by simp, hd₀, hsl₀,
          .crossing hs hs' hd hde hsl hv hp₀, hq₀⟩
    · cases a with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 ha
        rw [List.append_nil] at hs' hv
        exact ⟨s, d, l, σ, τ, rfl, hd, hsl, .segment hs hs' (eq_mul_inv_of_mul_eq hv), hrest⟩
      | cons f a =>
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 ha
        exact absurd hd' (by simp [hs' d' (by simp)])

/-- Closed shifts may begin at any mark. -/
theorem exists_rotate {h : C.FacePi} {l l' r' : List (Fin C.size)} (hl : C.Shift h l l' h)
    {n : ℕ} {d' : Fin C.size} (he : l'.rotate n = d' :: r') (hd' : C.mark d' = true) :
    ∃ m d r σ τ, l.rotate m = d :: r ∧ C.mark d = true ∧ C.Slide d σ d' τ ∧
      C.Shift τ r r' σ⁻¹ := by
  have hne : l' ≠ [] := by rintro rfl; simp at he
  have hlt := Nat.mod_lt n (List.length_pos_of_ne_nil hne)
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take hlt.le] at he
  obtain ⟨q, hq⟩ : ∃ q, l'.drop (n % l'.length) = d' :: q := by
    cases hq : l'.drop (n % l'.length) with
    | nil => exact absurd (List.drop_eq_nil_iff.1 hq) (by omega)
    | cons e q =>
      rw [hq] at he
      exact ⟨q, by rw [(List.cons_eq_cons.1 he).1]⟩
  rw [hq, List.cons_append, List.cons_eq_cons] at he
  obtain ⟨p₀, d, q₀, σ, τ, rfl, hd, hsl, hp, hq₀⟩ :=
    hl.exists_split (p := l'.take (n % l'.length)) (q := q)
      (by rw [← hq, List.take_append_drop]) hd'
  refine ⟨p₀.length, d, q₀ ++ p₀, σ, τ, by rw [List.rotate_append_length_eq]; rfl, hd, hsl, ?_⟩
  rw [← he.2]
  exact hq₀.append hp

/-- Shifted walks cross the marks equally often. -/
theorem countP_eq {g h : C.FacePi} {l l' : List (Fin C.size)} (hl : C.Shift g l l' h) :
    l.countP C.mark = l'.countP C.mark := by
  have key : ∀ t : List (Fin C.size), (∀ e ∈ t, C.mark e = false) → t.countP C.mark = 0 :=
    fun t ht => List.countP_eq_zero.2 fun e he => by simp [ht e he]
  induction hl with
  | @segment g h s s' hs hs' _ => rw [key s hs, key s' hs']
  | @crossing g σ τ h s s' l l' d d' hs hs' hd hd' _ _ _ ih =>
    simp [key s hs, key s' hs', hd, hd', ih]

/-- **Shifted walks** have values in the complex that differ by the factors at the ends. -/
theorem piValue_eq {g h : C.FacePi} {l l' : List (Fin C.size)} (hl : C.Shift g l l' h)
    (hk : ∀ e ∈ l, C.kind e ≠ .glued) :
    C.piOfFace g * C.piValue l = C.piValue l' * C.piOfFace h := by
  induction hl with
  | segment _ _ he => rw [← piOfFace_faceValue, ← piOfFace_faceValue, ← map_mul, he, map_mul]
  | @crossing g σ τ h s s' l l' d d' _ _ _ _ hsl he _ ih =>
    have ih := ih fun e he => hk e (by simp [he])
    have h₁ : C.piOfFace g * C.piValue s * C.piOfFace σ = C.piValue s' := by
      rw [← piOfFace_faceValue, ← piOfFace_faceValue, ← map_mul, ← map_mul, he]
    rw [piValue_append, piValue_append, ← h₁]
    change _ = C.piOfFace g * C.piValue s * C.piOfFace σ * C.walkValue _ (d' :: l') * _
    rw [walkValue_cons]
    change C.piOfFace g * (C.piValue s * C.walkValue _ (d :: l)) = _
    rw [walkValue_cons, (hsl.crossing_eq).2 (hk d (by simp))]
    simp only [mul_assoc]
    rw [show C.piOfFace τ * C.walkValue C.piCochain.corner l =
      C.walkValue C.piCochain.corner l' * C.piOfFace h from ih]

/-- **Triviality is kept by shifts**: a walk that shifts to a trivial one is trivial. -/
theorem isTrivialWalk {h : C.FacePi} {l l' : List (Fin C.size)} (hl : C.Shift h l l' h)
    (hl' : C.IsTrivialWalk l') : C.IsTrivialWalk l := by
  cases hl' with
  | null hm hv =>
    obtain ⟨hm', hv'⟩ := hl.of_unmarked hm
    rw [hv, one_mul] at hv'
    exact .null hm' (mul_eq_left.1 hv')
  | @line n d' x' s' t' a b he hd' hx' hst hsl hb ha =>
    obtain ⟨m, d, r, σ, τ, hm, hd, hslide, hr⟩ := hl.exists_rotate he hd'
    obtain ⟨s, e, t, σ₂, τ₂, rfl, hem, hslide₂, hs, ht⟩ :=
      hr.exists_split rfl (by rw [mark_boundaryMate]; exact hx')
    obtain ⟨hsu, hsv⟩ := hs.of_unmarked fun z hz => hst z (List.mem_append_left _ hz)
    obtain ⟨htu, htv⟩ := ht.of_unmarked fun z hz => hst z (List.mem_append_right _ hz)
    have hx : C.Slide x' τ₂ (C.boundaryMate e) σ₂ := by
      simpa [boundaryMate_boundaryMate] using hslide₂.reverse.symm
    refine .line m (x := C.boundaryMate e) (s := s) (t := t) (a := σ * a * τ₂)
      (b := σ₂ * b * τ) ?_ hd (by rw [mark_boundaryMate]; exact hem) ?_
      (by simpa [mul_assoc] using hslide.trans (hsl.trans hx))
      ?_ ?_
    · rw [boundaryMate_boundaryMate]
      simpa using hm
    · simpa [or_imp, forall_and] using ⟨hsu, htu⟩
    · calc σ₂ * b * τ * C.faceValue s = σ₂ * b * (τ * C.faceValue s) := by group
        _ = σ₂ * (b * C.faceValue s') * σ₂⁻¹ := by rw [hsv]; group
        _ = 1 := by rw [hb]; group
    · calc C.faceValue t * (σ * a * τ₂) = τ₂⁻¹ * (τ₂ * C.faceValue t) * σ * a * τ₂ := by group
        _ = τ₂⁻¹ * (C.faceValue t' * a) * τ₂ := by rw [htv]; group
        _ = 1 := by rw [ha]; group
  | @tripod n d' x s' a b he hd' hst hx hsec =>
    obtain ⟨m, d₀, r, σ₀, τ₀, hm, hd₀, hsl₀, hr⟩ := hl.exists_rotate he (hd' 0)
    obtain ⟨r₁, d₂, t₂, σ₂, τ₂, rfl, hd₂, hsl₂, hr₁, ht₂⟩ :=
      hr.exists_split (p := s' 0 ++ d' 1 :: s' 1) (q := s' 2) (by simp) (hd' 2)
    obtain ⟨t₀, d₁, t₁, σ₁, τ₁, rfl, hd₁, hsl₁, ht₀, ht₁⟩ := hr₁.exists_split rfl (hd' 1)
    obtain ⟨hu₀, hv₀⟩ := ht₀.of_unmarked (hst 0)
    obtain ⟨hu₁, hv₁⟩ := ht₁.of_unmarked (hst 1)
    obtain ⟨hu₂, hv₂⟩ := ht₂.of_unmarked (hst 2)
    let d : Fin 3 → Fin C.size := ![d₀, d₁, d₂]
    let s : Fin 3 → List (Fin C.size) := ![t₀, t₁, t₂]
    let σ : Fin 3 → C.FacePi := ![σ₀, σ₁, σ₂]
    let τ : Fin 3 → C.FacePi := ![τ₀, τ₁, τ₂]
    have hsl : ∀ i, C.Slide (d i) (σ i) (d' i) (τ i) := by
      intro i; fin_cases i <;> assumption
    have hv : ∀ i, τ i * C.faceValue (s i) = C.faceValue (s' i) * (σ (i + 1))⁻¹ := by
      intro i; fin_cases i <;> assumption
    have key : ∀ i, b i * τ i * C.faceValue (s i) * (σ (i + 1) * a (i + 1)) =
        b i * C.faceValue (s' i) * a (i + 1) := fun i => by
      rw [mul_assoc (b i), hv]
      group
    refine .tripod m d x s (fun i => σ i * a i) (fun i => b i * τ i) ?_ ?_ ?_ hx ?_
    · simpa [d, s] using hm
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · rcases hsec with hsec | hsec
      · exact Or.inl fun i => ⟨(hsec i).1, (hsl i).trans (hsec i).2.1,
          (key i).trans (hsec i).2.2⟩
      · exact Or.inr fun i => ⟨(hsec i).1, (hsl i).trans (hsec i).2.1,
          (key i).trans (hsec i).2.2⟩

end Shift

end NormalSurfaces.Knottedness.PatternedComplex
