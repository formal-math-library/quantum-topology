import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Face

/-!
# Flips of model triangulations

The dart `x` from `a` to `c` with different faces on its two sides lies in the quadrilateral
`a, b, c, d`. The flip replaces the orbit of the chord `a c` by that of `b d`; the result is again
a triangulation of the model.

## Main definitions

* `Canon.Farey.Triangulation.flip`
-/

namespace Canon.Farey.Triangulation

open FareyCusp

variable {I : Type*} {G : I → Subgroup ModularWord} {P : Triangulation G}

/-- A chord outside the orbit of the dart `x`. -/
def Keep (x : P.Dart) (i : I) (p q : FareyCusp) : Prop :=
  ∃ h : P.chord i p q, P.edgeAt ⟨i, p, q, h⟩ ≠ P.edgeAt x

/-- A chord in the orbit of the other diagonal of the square of `x`. -/
def IsOpposite (x : P.Dart) (i : I) (p q : FareyCusp) : Prop :=
  i = x.idx ∧ ∃ g ∈ G x.idx, (g • x.rev.apex = p ∧ g • x.apex = q) ∨
    (g • x.apex = p ∧ g • x.rev.apex = q)

variable {x : P.Dart} {i : I} {p q : FareyCusp}

/-- Exchanging the ends of a kept chord keeps it. -/
lemma Keep.symm : Keep x i p q → Keep x i q p := fun ⟨h, hne⟩ =>
  ⟨P.symm _ _ _ h, fun e => hne ((edgeAt_rev ⟨i, p, q, h⟩).symm.trans e)⟩

/-- Exchanging the ends of an opposite chord gives one. -/
lemma IsOpposite.symm : IsOpposite x i p q → IsOpposite x i q p :=
  fun ⟨hi, g, hg, h⟩ => ⟨hi, g, hg, h.symm.imp And.symm And.symm⟩

/-- The group keeps kept chords. -/
lemma Keep.smul {g : ModularWord} (hg : g ∈ G i) : Keep x i p q → Keep x i (g • p) (g • q) :=
  fun ⟨h, hne⟩ => ⟨P.invariant i g hg _ _ h, fun e => hne (Eq.trans
    ((edgeAt_eq_iff (x := ⟨i, p, q, h⟩) (y := ⟨i, _, _, P.invariant i g hg _ _ h⟩)).2
      ⟨rfl, g, hg, Or.inl ⟨rfl, rfl⟩⟩) e)⟩

/-- The group keeps opposite chords. -/
lemma IsOpposite.smul {g : ModularWord} (hg : g ∈ G i) :
    IsOpposite x i p q → IsOpposite x i (g • p) (g • q) := by
  rintro ⟨rfl, k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, g * k, mul_mem hg hk, Or.inl ⟨mul_smul _ _ _, mul_smul _ _ _⟩⟩
  · exact ⟨rfl, g * k, mul_mem hg hk, Or.inr ⟨mul_smul _ _ _, mul_smul _ _ _⟩⟩

variable (x) in
/-- The quadrilateral of a dart: `src, rev.apex, dst` and `src, dst, apex` go round positively. -/
lemma quad_sbtw : sbtw x.src x.rev.apex x.dst ∧ sbtw x.src x.dst x.apex ∧
    sbtw x.rev.apex x.dst x.apex ∧ sbtw x.apex x.src x.rev.apex := by
  have h₁ : sbtw x.src x.rev.apex x.dst := sbtw_cyclic_left x.rev.isTriangle.1
  have h₂ := x.isTriangle.1
  exact ⟨h₁, h₂, sbtw_cyclic_right
    (sbtw_trans_right (sbtw_cyclic_left h₂) (sbtw_cyclic_right h₁)),
    sbtw_cyclic_right (sbtw_trans_right h₁ h₂)⟩

variable (x) in
/-- The diagonals of the square of a dart cross. -/
lemma crosses_quad : Crosses x.src x.dst x.rev.apex x.apex :=
  crosses_diagonals (quad_sbtw x).1 (quad_sbtw x).2.1

/-- A chord crossing the other diagonal of the square of `x` is the chord of `x`. -/
lemma eq_of_crosses_opposite (h : P.chord x.idx p q) (hc : Crosses x.rev.apex x.apex p q) :
    (p = x.src ∧ q = x.dst) ∨ (p = x.dst ∧ q = x.src) := by
  rcases crosses_side_of_crosses_diagonal (quad_sbtw x).1 (quad_sbtw x).2.1 hc with
    e | e | e | e | e
  · exact absurd e (P.noncrossing _ _ _ _ _ x.rev.isTriangle.2.2.1 h)
  · exact absurd e (P.noncrossing _ _ _ _ _ x.rev.isTriangle.2.2.2 h)
  · exact absurd e (P.noncrossing _ _ _ _ _ x.isTriangle.2.2.1 h)
  · exact absurd e (P.noncrossing _ _ _ _ _ x.isTriangle.2.2.2 h)
  · exact e

/-- An opposite chord is not a chord. -/
lemma IsOpposite.not_chord (h : IsOpposite x i p q) : ¬P.chord i p q := by
  obtain ⟨rfl, g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> intro hc
  · exact P.noncrossing _ _ _ _ _ (P.invariant _ g hg _ _ x.chord) hc
      ((ModularWord.crosses_smul g).2 (crosses_quad x))
  · exact P.noncrossing _ _ _ _ _ (P.invariant _ g hg _ _ x.chord) (P.symm _ _ _ hc)
      ((ModularWord.crosses_smul g).2 (crosses_quad x))

variable (hx : P.faceAt x ≠ P.faceAt x.rev)
include hx

/-- The four sides of the square are kept. -/
lemma keep_sides : Keep x x.idx x.src x.rev.apex ∧ Keep x x.idx x.rev.apex x.dst ∧
    Keep x x.idx x.dst x.apex ∧ Keep x x.idx x.apex x.src := by
  have hx' : P.faceAt x.rev ≠ P.faceAt x.rev.rev := hx.symm
  refine ⟨⟨x.rev.next.chord, ?_⟩, ?_, ⟨x.next.chord, edgeAt_next_ne hx⟩, ?_⟩
  · exact fun e => edgeAt_next_ne hx' (e.trans (edgeAt_rev x).symm)
  · refine ⟨x.rev.isTriangle.2.2.2, fun e => edgeAt_next_next_ne hx' ?_⟩
    rw [Dart.next_next_eq, edgeAt_rev]
    exact e
  · refine ⟨x.isTriangle.2.2.2, fun e => edgeAt_next_next_ne hx ?_⟩
    rwa [Dart.next_next_eq]

omit hx in
/-- A kept chord does not cross an opposite one. -/
lemma not_crosses_keep_opposite {u v : FareyCusp} (h : Keep x i u v) (ho : IsOpposite x i p q) :
    ¬Crosses p q u v := by
  intro hc
  obtain ⟨rfl, g, hg, e⟩ := ho
  obtain ⟨hch, hne⟩ := h
  have hc' : Crosses (g • x.rev.apex) (g • x.apex) u v := by
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hc, crosses_swap_left.1 hc]
  have hc'' : Crosses x.rev.apex x.apex (g⁻¹ • u) (g⁻¹ • v) := by
    rw [← ModularWord.crosses_smul g, smul_inv_smul, smul_inv_smul]
    exact hc'
  refine hne (edgeAt_eq_iff.2 ⟨rfl, g⁻¹, inv_mem hg, ?_⟩)
  exact eq_of_crosses_opposite (P.invariant _ _ (inv_mem hg) _ _ hch) hc''

/-- Two opposite chords do not cross. -/
lemma not_crosses_opposite_opposite {u v : FareyCusp} (h : IsOpposite x i p q)
    (h' : IsOpposite x i u v) : ¬Crosses p q u v := by
  intro hc
  obtain ⟨rfl, g, hg, e⟩ := h
  have hc' : Crosses x.rev.apex x.apex (g⁻¹ • u) (g⁻¹ • v) := by
    rw [← ModularWord.crosses_smul g, smul_inv_smul, smul_inv_smul]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hc, crosses_swap_left.1 hc]
  have ho := h'.smul (inv_mem hg)
  obtain ⟨k₁, k₂, k₃, k₄⟩ := keep_sides hx
  rcases crosses_side_of_crosses_diagonal (quad_sbtw x).1 (quad_sbtw x).2.1 hc' with
    e | e | e | e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact not_crosses_keep_opposite k₁ ho (crosses_comm.1 e)
  · exact not_crosses_keep_opposite k₂ ho (crosses_comm.1 e)
  · exact not_crosses_keep_opposite k₃ ho (crosses_comm.1 e)
  · exact not_crosses_keep_opposite k₄ ho (crosses_comm.1 e)
  · exact ho.not_chord (by rw [e₁, e₂]; exact x.chord)
  · exact ho.not_chord (by rw [e₁, e₂]; exact P.symm _ _ _ x.chord)

/-- A kept chord has a triangle of the new chords on each side. -/
lemma exists_apex_keep (h : Keep x i p q) : ∃ r, sbtw p q r ∧
    (Keep x i q r ∨ IsOpposite x i q r) ∧ (Keep x i r p ∨ IsOpposite x i r p) := by
  obtain ⟨hch, hne⟩ := h
  let y : P.Dart := ⟨i, p, q, hch⟩
  obtain ⟨k₁, k₂, k₃, k₄⟩ := keep_sides hx
  obtain ⟨q₁, q₂, q₃, q₄⟩ := quad_sbtw x
  have old : Keep x i q y.apex → Keep x i y.apex p → ∃ r, sbtw p q r ∧
      (Keep x i q r ∨ IsOpposite x i q r) ∧ (Keep x i r p ∨ IsOpposite x i r p) :=
    fun a b => ⟨y.apex, y.isTriangle.1, Or.inl a, Or.inl b⟩
  by_cases hx₁ : P.faceAt y = P.faceAt x ∨ P.faceAt y = P.faceAt x.rev
  · -- `y` is carried to a side of the square
    have key : ∀ {z : P.Dart} {r : FareyCusp}, P.mkDart y = P.mkDart z → z.idx = x.idx →
        sbtw z.src z.dst r → (Keep x x.idx z.dst r ∨ IsOpposite x x.idx z.dst r) →
        (Keep x x.idx r z.src ∨ IsOpposite x x.idx r z.src) → ∃ r', sbtw p q r' ∧
          (Keep x i q r' ∨ IsOpposite x i q r') ∧ (Keep x i r' p ∨ IsOpposite x i r' p) := by
      intro z r hyz hz hs ha hb
      obtain ⟨hi, g, hg, e₁, e₂⟩ := mkDart_eq_iff.1 hyz
      change g • p = z.src at e₁
      change g • q = z.dst at e₂
      change g ∈ G i at hg
      have hi' : i = x.idx := hi.trans hz
      subst hi'
      refine ⟨g⁻¹ • r, ?_, ?_, ?_⟩
      · rw [← ModularWord.sbtw_smul g, smul_inv_smul, e₁, e₂]; exact hs
      · have := inv_mem hg
        rw [show q = g⁻¹ • z.dst by rw [← e₂, inv_smul_smul]]
        exact ha.imp (Keep.smul this) (IsOpposite.smul this)
      · have := inv_mem hg
        rw [show p = g⁻¹ • z.src by rw [← e₁, inv_smul_smul]]
        exact hb.imp (Keep.smul this) (IsOpposite.smul this)
    have h₁ : x.next.apex = x.src := x.apex_next
    have h₂ : x.rev.next.apex = x.dst := x.rev.apex_next
    have bd : IsOpposite x x.idx x.rev.apex x.apex :=
      ⟨rfl, 1, one_mem _, Or.inl ⟨one_smul _ _, one_smul _ _⟩⟩
    rcases hx₁ with hf | hf
    · rcases faceAt_eq_iff.1 hf.symm with e | e | e
      · exact absurd (congrArg P.edgeOf e) hne
      · exact key (r := x.rev.apex) e rfl (sbtw_cyclic_left q₃) (Or.inr bd.symm) (Or.inl k₂)
      · refine key (r := x.rev.apex) e rfl ?_ (Or.inl ?_) (Or.inr ?_)
        · show sbtw x.apex x.next.apex x.rev.apex; rw [h₁]; exact q₄
        · show Keep x x.idx x.next.apex x.rev.apex; rw [h₁]; exact k₁
        · exact bd
    · rcases faceAt_eq_iff.1 hf.symm with e | e | e
      · exact absurd ((congrArg P.edgeOf e).trans (edgeAt_rev x)) hne
      · exact key (r := x.apex) e rfl (sbtw_cyclic_left q₄) (Or.inr bd) (Or.inl k₄)
      · refine key (r := x.apex) e rfl ?_ (Or.inl ?_) (Or.inr ?_)
        · show sbtw x.rev.apex x.rev.next.apex x.apex; rw [h₂]; exact q₃
        · show Keep x x.idx x.rev.next.apex x.apex; rw [h₂]; exact k₃
        · exact bd.symm
  · rw [not_or] at hx₁
    have hk : ∀ z : P.Dart, P.faceAt z = P.faceAt y → P.edgeAt z ≠ P.edgeAt x := fun z hz e => by
      rcases P.edgeOf_eq_iff.1 e with e' | e'
      · exact hx₁.1 (hz ▸ congrArg P.faceOf e'.symm)
      · refine hx₁.2 (hz ▸ congrArg P.faceOf ?_)
        show P.mkDart z = rev (P.mkDart x)
        rw [e', rev_rev]
    refine old ⟨y.next.chord, hk _ (faceAt_next y)⟩ ⟨y.isTriangle.2.2.2, ?_⟩
    have := hk y.next.next ((faceAt_next _).trans (faceAt_next y))
    rwa [Dart.next_next_eq] at this

/-- An opposite chord has a triangle of kept chords on each side. -/
lemma exists_apex_opposite (h : IsOpposite x i p q) :
    ∃ r, sbtw p q r ∧ Keep x i q r ∧ Keep x i r p := by
  obtain ⟨rfl, g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · obtain ⟨k₁, -, -, k₄⟩ := keep_sides hx
    exact ⟨g • x.src, (ModularWord.sbtw_smul g).2 (sbtw_cyclic_right (quad_sbtw x).2.2.2),
      k₄.smul hg, k₁.smul hg⟩
  · obtain ⟨-, k₂, k₃, -⟩ := keep_sides hx
    exact ⟨g • x.dst, (ModularWord.sbtw_smul g).2 (sbtw_cyclic_right (quad_sbtw x).2.2.1),
      k₂.smul hg, k₃.smul hg⟩

omit hx in
/-- An element exchanging the ends of the opposite chord exchanges those of the chord of `x`. -/
lemma smul_src_of_smul_opposite {g : ModularWord} (hg : g ∈ G x.idx)
    (hb : g • x.rev.apex = x.apex) (hd : g • x.apex = x.rev.apex) :
    g • x.src = x.dst ∧ g • x.dst = x.src := by
  have hc : Crosses x.rev.apex x.apex (g • x.src) (g • x.dst) := by
    have := (ModularWord.crosses_smul g).2 (crosses_comm.1 (crosses_quad x))
    rw [hb, hd] at this
    exact crosses_swap_left.1 this
  rcases eq_of_crosses_opposite (P.invariant _ g hg _ _ x.chord) hc with ⟨e₁, e₂⟩ | h
  · have h' : sbtw (g • x.apex) (g • x.src) (g • x.rev.apex) :=
      (ModularWord.sbtw_smul g).2 (quad_sbtw x).2.2.2
    rw [e₁, hb, hd] at h'
    exact absurd h' (sbtw_asymm (quad_sbtw x).2.2.2)
  · exact h

/-- The chords after the flip do not cross. -/
lemma not_crosses_new {u v : FareyCusp} (h : Keep x i p q ∨ IsOpposite x i p q)
    (h' : Keep x i u v ∨ IsOpposite x i u v) : ¬Crosses p q u v := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact P.noncrossing _ _ _ _ _ h.1 h'.1
  · exact fun hc => not_crosses_keep_opposite h h' (crosses_comm.1 hc)
  · exact not_crosses_keep_opposite h' h
  · exact not_crosses_opposite_opposite hx h h'

omit hx in
/-- A chord crossing an opposite chord is determined by it. -/
lemma exists_eq_of_crosses_opposite (h : IsOpposite x i p q) : ∃ u₀ v₀ : FareyCusp,
    P.chord i u₀ v₀ ∧ Crosses p q u₀ v₀ ∧
      ∀ u v, P.chord i u v → Crosses p q u v → (u = u₀ ∧ v = v₀) ∨ (u = v₀ ∧ v = u₀) := by
  obtain ⟨rfl, g, hg, e⟩ := h
  have hcr : Crosses (g • x.rev.apex) (g • x.apex) (g • x.src) (g • x.dst) :=
    (ModularWord.crosses_smul g).2 (crosses_comm.1 (crosses_quad x))
  refine ⟨g • x.src, g • x.dst, P.invariant _ g hg _ _ x.chord, ?_, fun u v hch hc => ?_⟩
  · rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hcr, crosses_swap_left.1 hcr]
  have hc' : Crosses x.rev.apex x.apex (g⁻¹ • u) (g⁻¹ • v) := by
    rw [← ModularWord.crosses_smul g, smul_inv_smul, smul_inv_smul]
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hc, crosses_swap_left.1 hc]
  rcases eq_of_crosses_opposite (P.invariant _ _ (inv_mem hg) _ _ hch) hc' with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨inv_smul_eq_iff.1 a, inv_smul_eq_iff.1 b⟩
  · exact Or.inr ⟨inv_smul_eq_iff.1 a, inv_smul_eq_iff.1 b⟩

/-- No element of the group rotates a triangle of the new chords. -/
lemma not_rotate (i : I) (g : ModularWord) (hg : g ∈ G i) (a b c : FareyCusp) (habc : sbtw a b c)
    (hab : Keep x i a b ∨ IsOpposite x i a b) (hbc : Keep x i b c ∨ IsOpposite x i b c)
    (hca : Keep x i c a ∨ IsOpposite x i c a) (hga : g • a = b) (hgb : g • b = c) : False := by
  have smul' : ∀ {p q}, (Keep x i p q ∨ IsOpposite x i p q) →
      (Keep x i (g • p) (g • q) ∨ IsOpposite x i (g • p) (g • q)) := fun h =>
    h.imp (Keep.smul hg) (IsOpposite.smul hg)
  have symm' : ∀ {p q}, (Keep x i p q ∨ IsOpposite x i p q) →
      (Keep x i q p ∨ IsOpposite x i q p) := fun h => h.imp Keep.symm IsOpposite.symm
  have hgc : g • c = a := by
    refine (eq_of_noncrossing (r := fun p q => Keep x i p q ∨ IsOpposite x i p q)
      (fun _ _ _ _ h h' => not_crosses_new hx h h') (sbtw_cyclic_left habc) hca (symm' hab)
      ?_ ?_ ?_).symm
    · have := (ModularWord.sbtw_smul g).2 habc
      rwa [hga, hgb] at this
    · have := smul' hbc; rwa [hgb] at this
    · have := symm' (smul' hca); rwa [hga] at this
  rcases hab with hab | hab
  · have hbc' := hab.smul hg
    rw [hga, hgb] at hbc'
    have hca' := hbc'.smul hg
    rw [hgb, hgc] at hca'
    exact P.free i g hg a b c habc hab.1 hbc'.1 hca'.1 hga hgb
  · obtain ⟨u, v, huv, hcr, -⟩ := exists_eq_of_crosses_opposite hab
    have hbc' := hab.smul hg
    rw [hga, hgb] at hbc'
    have hca' := hbc'.smul hg
    rw [hgb, hgc] at hca'
    have hcr₁ : Crosses b c (g • u) (g • v) := by
      simpa only [hga, hgb] using (ModularWord.crosses_smul g).2 hcr
    obtain ⟨u₀, v₀, -, -, huniq⟩ := exists_eq_of_crosses_opposite hbc'
    -- no chord crosses the first two sides: it would be its image, and cross the third
    have two : ∀ u v, P.chord i u v → Crosses a b u v → Crosses b c u v → False := by
      intro u v huv hcr h
      have huv₁ := P.invariant i g hg _ _ huv
      have h₁ : Crosses b c (g • u) (g • v) := by
        simpa only [hga, hgb] using (ModularWord.crosses_smul g).2 hcr
      have h₂ : Crosses c a (g • u) (g • v) := by
        simpa only [hgb, hgc] using (ModularWord.crosses_smul g).2 h
      refine not_crosses_three hcr h ?_
      rcases huniq u v huv h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases huniq _ _ huv₁ h₁ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at h₂ <;>
        first | exact h₂ | exact crosses_swap_right.1 h₂
    rcases crosses_triangle (c := c) hcr with h | h | h
    · exact two u v huv hcr h
    · refine two _ _ (P.invariant i g hg _ _ huv) ?_ hcr₁
      simpa only [hgc, hga] using (ModularWord.crosses_smul g).2 h
    · -- the crossing chord ends at `c`, its image at `a`, and these two cross
      have key : ∀ {w}, P.chord i c w → Crosses a b c w → False := by
        intro w hw hcw
        rcases crosses_iff_sbtw.1 hcw with ⟨h₁, -⟩ | ⟨hawb, -⟩
        · exact sbtw_asymm habc (sbtw_cyclic_left h₁)
        have hbwc : sbtw b (g • w) c := by
          have := (ModularWord.sbtw_smul g).2 hawb
          rwa [hga, hgb] at this
        have hw' := P.invariant i g hg _ _ hw
        rw [hgc] at hw'
        refine P.noncrossing i c w a (g • w) hw hw' (crosses_of_sbtw
          (sbtw_cyclic_right (sbtw_trans_right hawb habc)) (sbtw_trans_left ?_ hbwc))
        exact sbtw_cyclic_right
          (sbtw_trans_right (sbtw_cyclic_left habc) (sbtw_cyclic_right hawb))
      rcases h with rfl | rfl
      · exact key huv hcr
      · exact key (P.symm _ _ _ huv) (crosses_swap_right.1 hcr)

omit hx in
/-- Elements that agree on the ends of the chord of `x` give the same opposite chord. -/
lemma smul_apex_eq {k l : ModularWord} (hk : k ∈ G x.idx) (hl : l ∈ G x.idx)
    (h₁ : k • x.src = l • x.src) (h₂ : k • x.dst = l • x.dst) :
    k • x.rev.apex = l • x.rev.apex ∧ k • x.apex = l • x.apex := by
  constructor
  · have := x.rev.isTriangle.smul hk
    rw [show k • x.rev.src = l • x.rev.src from h₂,
      show k • x.rev.dst = l • x.rev.dst from h₁] at this
    exact this.apex_unique (x.rev.isTriangle.smul hl)
  · have := x.isTriangle.smul hk
    rw [h₁, h₂] at this
    exact this.apex_unique (x.isTriangle.smul hl)

omit hx in
/-- Only finitely many opposite chords cross a given chord. -/
lemma finite_setOf_opposite (i : I) (u v : FareyCusp) :
    {s : FareyCusp × FareyCusp | IsOpposite x i s.1 s.2 ∧ Crosses u v s.1 s.2}.Finite := by
  rcases em (i = x.idx) with rfl | hi
  swap
  · exact Set.finite_empty.subset fun s hs => absurd hs.1.1 hi
  set F := {r : FareyCusp × FareyCusp | P.chord x.idx r.1 r.2 ∧ Crosses u v r.1 r.2} ∪
    {(u, v), (v, u)} with hF
  have hFfin : F.Finite :=
    (P.finite_crossing x.idx u v).union ((Set.finite_singleton _).insert _)
  -- the images of the ends of the chord of `x`, when one side of the square goes to a given chord
  let ends : FareyCusp → FareyCusp → Set (FareyCusp × FareyCusp) := fun a₁ a₂ =>
    {e | ∃ g ∈ G x.idx, (g • a₁, g • a₂) ∈ F ∧ (g • x.src, g • x.dst) = e}
  have hends : ∀ a₁ a₂, (∀ k ∈ G x.idx, ∀ l ∈ G x.idx, k • a₁ = l • a₁ → k • a₂ = l • a₂ →
      k • x.src = l • x.src ∧ k • x.dst = l • x.dst) → (ends a₁ a₂).Finite := by
    intro a₁ a₂ hdet
    refine (hFfin.biUnion fun r _ =>
      (show {e | ∃ g ∈ G x.idx, (g • a₁, g • a₂) = r ∧ (g • x.src, g • x.dst) = e}.Subsingleton
        from ?_).finite).subset ?_
    · rintro _ ⟨k, hk, hkr, rfl⟩ _ ⟨l, hl, hlr, rfl⟩
      have := hkr.trans hlr.symm
      simp only [Prod.mk.injEq] at this
      obtain ⟨e₁, e₂⟩ := hdet k hk l hl this.1 this.2
      rw [e₁, e₂]
    · rintro e ⟨g, hg, hm, he⟩
      exact Set.mem_biUnion hm ⟨g, hg, rfl, he⟩
  have t := x.isTriangle
  have t' := x.rev.isTriangle
  have apexEq : ∀ {k l : ModularWord} {a b c : FareyCusp}, P.IsTriangle x.idx a b c →
      k ∈ G x.idx → l ∈ G x.idx → k • a = l • a → k • b = l • b → k • c = l • c :=
    fun h hk hl e₁ e₂ => by
      have := h.smul hk
      rw [e₁, e₂] at this
      exact this.apex_unique (h.smul hl)
  have f₁ := hends x.src x.rev.apex fun k hk l hl e₁ e₂ =>
    ⟨e₁, apexEq t'.rotate hk hl e₁ e₂⟩
  have f₂ := hends x.rev.apex x.dst fun k hk l hl e₁ e₂ =>
    ⟨apexEq t'.rotate.rotate hk hl e₁ e₂, e₂⟩
  have f₃ := hends x.dst x.apex fun k hk l hl e₁ e₂ => ⟨apexEq t.rotate hk hl e₁ e₂, e₁⟩
  have f₄ := hends x.apex x.src fun k hk l hl e₁ e₂ =>
    ⟨e₂, apexEq t.rotate.rotate hk hl e₁ e₂⟩
  have f₅ := hends x.src x.dst fun _ _ _ _ e₁ e₂ => ⟨e₁, e₂⟩
  have f₆ := hends x.dst x.src fun _ _ _ _ e₁ e₂ => ⟨e₂, e₁⟩
  -- the opposite chord as a function of those images
  let opp : FareyCusp × FareyCusp → Set (FareyCusp × FareyCusp) := fun e =>
    {s | ∃ g ∈ G x.idx, (g • x.src, g • x.dst) = e ∧
      (s = (g • x.rev.apex, g • x.apex) ∨ s = (g • x.apex, g • x.rev.apex))}
  have hopp : ∀ e, (opp e).Finite := by
    intro e
    rcases Set.eq_empty_or_nonempty (opp e) with h | ⟨_, k, hk, hke, -⟩
    · rw [h]; exact Set.finite_empty
    refine ((Set.finite_singleton (k • x.apex, k • x.rev.apex)).insert
      (k • x.rev.apex, k • x.apex)).subset ?_
    rintro s ⟨g, hg, hge, hs⟩
    have := hge.trans hke.symm
    simp only [Prod.mk.injEq] at this
    obtain ⟨e₁, e₂⟩ := smul_apex_eq hg hk this.1 this.2
    rw [e₁, e₂] at hs
    exact hs
  refine (((f₁.union f₂).union ((f₃.union f₄).union (f₅.union f₆))).biUnion
    fun e _ => hopp e).subset ?_
  rintro ⟨s₁, s₂⟩ ⟨⟨-, g, hg, hs⟩, hc⟩
  change Crosses u v s₁ s₂ at hc
  change g • x.rev.apex = s₁ ∧ g • x.apex = s₂ ∨ g • x.apex = s₁ ∧ g • x.rev.apex = s₂ at hs
  have hs' : (s₁, s₂) ∈ opp (g • x.src, g • x.dst) := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨g, hg, rfl, Or.inl rfl⟩, ⟨g, hg, rfl, Or.inr rfl⟩]
  have hc' : Crosses (g • x.rev.apex) (g • x.apex) u v := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [crosses_comm.1 hc, crosses_swap_left.1 (crosses_comm.1 hc)]
  refine Set.mem_biUnion ?_ hs'
  have mem : ∀ {a₁ a₂}, (g • a₁, g • a₂) ∈ F → (g • x.src, g • x.dst) ∈ ends a₁ a₂ :=
    fun h => ⟨g, hg, h, rfl⟩
  have c₁ : P.chord x.idx (g • x.src) (g • x.rev.apex) := P.invariant _ g hg _ _ t'.2.2.1
  have c₂ : P.chord x.idx (g • x.rev.apex) (g • x.dst) := P.invariant _ g hg _ _ t'.2.2.2
  have c₃ : P.chord x.idx (g • x.dst) (g • x.apex) := P.invariant _ g hg _ _ t.2.2.1
  have c₄ : P.chord x.idx (g • x.apex) (g • x.src) := P.invariant _ g hg _ _ t.2.2.2
  rcases crosses_side_of_crosses_diagonal ((ModularWord.sbtw_smul g).2 (quad_sbtw x).1)
      ((ModularWord.sbtw_smul g).2 (quad_sbtw x).2.1) hc' with
    e | e | e | e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact Or.inl (Or.inl (mem (Or.inl ⟨c₁, crosses_comm.1 e⟩)))
  · exact Or.inl (Or.inr (mem (Or.inl ⟨c₂, crosses_comm.1 e⟩)))
  · exact Or.inr (Or.inl (Or.inl (mem (Or.inl ⟨c₃, crosses_comm.1 e⟩))))
  · exact Or.inr (Or.inl (Or.inr (mem (Or.inl ⟨c₄, crosses_comm.1 e⟩))))
  · exact Or.inr (Or.inr (Or.inl (mem (Or.inr (Or.inl (by rw [e₁, e₂]))))))
  · exact Or.inr (Or.inr (Or.inr (mem (Or.inr (Or.inl (by rw [e₁, e₂]))))))

/-- The flipped triangulation: the orbit of the chord of `x` is replaced by that of the other
diagonal of its square. -/
noncomputable def flip : Triangulation G where
  chord i p q := Keep x i p q ∨ IsOpposite x i p q
  symm _ _ _ h := h.imp Keep.symm IsOpposite.symm
  ne i p q h := by
    rcases h with ⟨h, -⟩ | ⟨rfl, g, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact P.ne _ _ _ h
    · exact (MulAction.injective g).ne (crosses_comm.1 (crosses_quad x)).ne
    · exact (MulAction.injective g).ne (crosses_comm.1 (crosses_quad x)).ne.symm
  noncrossing _ _ _ _ _ h h' := not_crosses_new hx h h'
  finite_crossing i u v := ((P.finite_crossing i u v).union
      (finite_setOf_opposite (x := x) i u v)).subset fun _ ⟨h, hc⟩ =>
    h.elim (fun h => Or.inl ⟨h.1, hc⟩) fun h => Or.inr ⟨h, hc⟩
  exists_apex i p q h := by
    rcases h with h | h
    · exact exists_apex_keep hx h
    · obtain ⟨r, h₁, h₂, h₃⟩ := exists_apex_opposite hx h
      exact ⟨r, h₁, Or.inl h₂, Or.inl h₃⟩
  invariant i g hg p q h := h.imp (Keep.smul hg) (IsOpposite.smul hg)
  finite_orbits := by
    obtain ⟨s, hs, hcov⟩ := P.finite_orbits
    refine ⟨s ∪ {(x.idx, x.rev.apex, x.apex), (x.idx, x.apex, x.rev.apex)},
      hs.union ((Set.finite_singleton _).insert _), ?_⟩
    rintro i p q (⟨h, -⟩ | ⟨rfl, g, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · obtain ⟨g, hg, hm⟩ := hcov i p q h
      exact ⟨g, hg, Or.inl hm⟩
    · exact ⟨g⁻¹, inv_mem hg, Or.inr (by simp)⟩
    · exact ⟨g⁻¹, inv_mem hg, Or.inr (by simp)⟩
  free := not_rotate hx
  halfTurn i g hg p q h hp hq := by
    rcases h with h | ⟨rfl, k, hk, h⟩
    · exact P.halfTurn i g hg p q h.1 hp hq
    exfalso
    have hg' : k⁻¹ * g * k ∈ G x.idx := mul_mem (mul_mem (inv_mem hk) hg) hk
    have hbd : (k⁻¹ * g * k) • x.rev.apex = x.apex ∧ (k⁻¹ * g * k) • x.apex = x.rev.apex := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [mul_smul, hp, hq, inv_smul_smul]
    obtain ⟨e₁, e₂⟩ := smul_src_of_smul_opposite hg' hbd.1 hbd.2
    exact hx (congrArg P.faceOf (mkDart_eq_iff.2 ⟨rfl, _, hg', e₁, e₂⟩))
  nonempty i := by
    rcases em (i = x.idx) with rfl | hi
    · exact ⟨_, _, Or.inl (keep_sides hx).1⟩
    · obtain ⟨a, b, h⟩ := P.nonempty i
      exact ⟨a, b, Or.inl ⟨h, fun e => hi (edgeAt_eq_iff.1 e).1⟩⟩

end Canon.Farey.Triangulation
