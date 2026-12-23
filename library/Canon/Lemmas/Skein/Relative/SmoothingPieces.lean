/-
The pieces of a smoothing of a flat crossing of a system of bands with ends.
-/
import Canon.Lemmas.Skein.FrameSign.CutClosingManifold
import Canon.Lemmas.Skein.Relative.BandSigns
import Canon.Lemmas.Skein.Relative.SmoothingCut
import Canon.Lemmas.Skein.RibbonSurgery.SmoothingPieces

/-!
# The pieces of a smoothing of a flat crossing

Let a system of bands (closed bands and rectangles with ends on the boundary) of a manifold be
cut at a flat crossing in the box of a chart `φ` (`Skein.RelSmoothing.IsPortStrips`).  Each of
the two smoothings of the crossing is swept out by a system of pieces
(`Skein.RibbonSurgery.IsPieceSystem`):

* the bands which miss the ball, each as one piece (a closed band is mated to itself);
* the four strips which leave the box at its faces; two strips which meet outside the box are
  mated at their common end;
* the two bands of the smoothing in the box, run through at the speeds of the strips at their
  two ends, so that a band of the smoothing and the strip of a face continue each other.

A band of the smoothing is entered with the transversals of the flat strip of its first face
reversed, so the strips are run through with transverse signs: the two bands of the smoothing
are ordered in such a way that two strips which meet outside the box belong to a first face and
to a last face.

## Main definitions

* `Skein.RelSmoothing.pieceMap`, `Skein.RelSmoothing.pieceLen`, `Skein.RelSmoothing.pieceMate`:
  the pieces, their lengths and the mating of their ends.

## Main results

* `Skein.RelSmoothing.exists_turnEquiv`: the order of the two bands of the smoothing.
* `Skein.RelSmoothing.isPieceSystem_pieceMap`: the pieces form a system of pieces.
* `Skein.RelSmoothing.exists_pieceMap_eq_iff`: the pieces sweep out the smoothed picture.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open KauffmanSphere KRel RibbonSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### Reflecting bands in their middle lines -/

omit [TopologicalSpace W] in
/-- The bands of a system reflected in their middle lines, as one family. -/
theorem sumElim_comp_sign (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (g : ℝ)
    (x : Fin n ⊕ Fin m) (s t : ℝ) :
    Sum.elim (fun i (q : ℝ × ℝ) => b i (q.1, g * q.2)) (fun j q => a j (q.1, g * q.2)) x (s, t) =
      Sum.elim b a x (s, g * t) := by
  cases x <;> rfl

namespace RelSmoothing

/-! ### The order of the two bands of a smoothing -/

set_option maxRecDepth 100000 in
/-- The two corners of a smoothing can be directed in such a way that two faces joined outside
the box are a first face and a last face. -/
private theorem exists_first_faces : ∀ (p0 p1 p2 p3 : Option (Fin 4)),
    (∀ d d' : Fin 4, (![p0, p1, p2, p3] : Fin 4 → Option (Fin 4)) d = some d' →
      d' ≠ d ∧ (![p0, p1, p2, p3] : Fin 4 → Option (Fin 4)) d' = some d) →
    ∀ β : Bool, ∃ d₀ d₁ : Fin 4, d₁ ≠ d₀ ∧
      d₁ ≠ (if β then (![1, 0, 3, 2] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) d₀ ∧
      ∀ d d' : Fin 4, (![p0, p1, p2, p3] : Fin 4 → Option (Fin 4)) d = some d' →
        ((d = d₀ ∨ d = d₁) ↔ ¬ (d' = d₀ ∨ d' = d₁)) := by
  decide

/-- A pairing of the four faces which joins neighbours is one of the two pairings of the
smoothings. -/
private theorem pairing_eq : ∀ (m0 m1 m2 m3 : Fin 4),
    (∀ d : Fin 4, (![m0, m1, m2, m3] : Fin 4 → Fin 4) ((![m0, m1, m2, m3] : Fin 4 → Fin 4) d) =
      d) →
    (∀ d : Fin 4, (![m0, m1, m2, m3] : Fin 4 → Fin 4) d = d + 1 ∨
      (![m0, m1, m2, m3] : Fin 4 → Fin 4) d = d + 3) →
    ∃ β : Bool, (![m0, m1, m2, m3] : Fin 4 → Fin 4) =
      if β then (![1, 0, 3, 2] : Fin 4 → Fin 4) else ![3, 2, 1, 0] := by
  decide

/-- The ends of two corners which begin at the faces `d₀`, `d₁`. -/
private def turnEnd (μ : Fin 4 → Fin 4) (d₀ d₁ : Fin 4) : Fin 2 × Bool → Fin 4
  | (0, false) => d₀
  | (0, true) => μ d₀
  | (1, false) => d₁
  | (1, true) => μ d₁

/-- The ends of two corners which begin at two faces not joined by the pairing are the four
faces. -/
private theorem turnEnd_bijective : ∀ (β : Bool) (d₀ d₁ : Fin 4), d₁ ≠ d₀ →
    d₁ ≠ (if β then (![1, 0, 3, 2] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) d₀ →
    Bijective (turnEnd (if β then (![1, 0, 3, 2] : Fin 4 → Fin 4) else ![3, 2, 1, 0]) d₀ d₁) := by
  intro β d₀ d₁ h1 h2
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  revert β d₀ d₁
  decide

/-- **The order of the two bands of a smoothing.**  The four faces of the box are joined in
pairs by a smoothing, and some of them are joined in pairs outside the box.  The two bands of
the smoothing can be directed, each from a first face to a last face, in such a way that two
faces joined outside the box are a first face and a last face. -/
theorem exists_turnEquiv {μ : Fin 4 → Fin 4} (hμμ : ∀ d, μ (μ d) = d)
    (hμ : ∀ d, μ d = d + 1 ∨ μ d = d + 3) {π : Fin 4 → Option (Fin 4)}
    (hπ : ∀ d d', π d = some d' → d' ≠ d ∧ π d' = some d) :
    ∃ κ : Fin 2 × Bool ≃ Fin 4, (∀ r, κ (r, true) = μ (κ (r, false))) ∧
      ∀ d d', π d = some d' → (κ.symm d').2 = !(κ.symm d).2 := by
  have hμe : μ = ![μ 0, μ 1, μ 2, μ 3] := by
    funext d
    fin_cases d <;> rfl
  have hπe : π = ![π 0, π 1, π 2, π 3] := by
    funext d
    fin_cases d <;> rfl
  obtain ⟨β, hβ⟩ := pairing_eq (μ 0) (μ 1) (μ 2) (μ 3) (by rw [← hμe]; exact hμμ)
    (by rw [← hμe]; exact hμ)
  rw [← hμe] at hβ
  obtain ⟨d₀, d₁, h1, h2, h3⟩ := exists_first_faces (π 0) (π 1) (π 2) (π 3)
    (by rw [← hπe]; exact hπ) β
  rw [← hπe] at h3
  rw [← hβ] at h2
  have hbij : Bijective (turnEnd μ d₀ d₁) := by
    have := turnEnd_bijective β d₀ d₁ h1 (by rw [← hβ]; exact h2)
    rwa [← hβ] at this
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 2 × Bool ≃ Fin 4, ∀ x, κ x = turnEnd μ d₀ d₁ x :=
    ⟨Equiv.ofBijective _ hbij, fun _ => rfl⟩
  have hfirst : ∀ d, (d = d₀ ∨ d = d₁) ↔ (κ.symm d).2 = false := by
    intro d
    obtain ⟨⟨r, γ⟩, rfl⟩ := κ.surjective d
    rw [Equiv.symm_apply_apply, hκ]
    have hμne : ∀ d, μ d ≠ d := by
      intro d
      have h13 : ∀ d : Fin 4, d + 1 ≠ d ∧ d + 3 ≠ d := by decide
      rcases hμ d with h | h <;> rw [h]
      · exact (h13 d).1
      · exact (h13 d).2
    have h4 : μ d₁ ≠ d₀ := fun h => h2 (by rw [← h, hμμ])
    fin_cases r <;> cases γ <;> simp [turnEnd, hμne, h1, h4, Ne.symm h1, Ne.symm h2]
  refine ⟨κ, fun r => ?_, fun d d' hdd => ?_⟩
  · rw [hκ, hκ]
    fin_cases r <;> rfl
  · have h6 := h3 d d' hdd
    rw [hfirst d, hfirst d'] at h6
    generalize (κ.symm d).2 = x at h6 ⊢
    generalize (κ.symm d').2 = y at h6 ⊢
    cases x <;> cases y <;> simp at h6 ⊢

/-! ### The pieces -/

section Pieces

open RibbonSurgery.SmoothingPieces (OldPiece oldBand oldStart oldDir oldBand_inl oldBand_inr
  oldStart_inl oldStart_inr oldDir_inl oldDir_inr elim_add_eq_of_sameParam)

variable {φ : E3 → W} {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam len e : Fin 4 → ℝ}
  {π : Fin 4 → Option (Fin 4)} {κ : Fin 2 × Bool ≃ Fin 4} {θ : Fin 2 → ℝ → ℝ} {O ρ : ℝ}

/-- The sign of a face of the box in the order of the bands of the smoothing: `-1` at a first
face, `1` at a last face. -/
def faceSign (κ : Fin 2 × Bool ≃ Fin 4) (d : Fin 4) : ℝ :=
  if (κ.symm d).2 then 1 else -1

/-- The transverse sign with which the strip of a face is run through as a piece of the
smoothing whose bands have the transverse sign `O`. -/
def stripSign (κ : Fin 2 × Bool ≃ Fin 4) (e : Fin 4 → ℝ) (O : ℝ) (d : Fin 4) : ℝ :=
  e d * O * faceSign κ d

/-- The length of a piece of the bands: a band which misses the ball is run through once, the
strip of a face on its length. -/
def oldLength (k : Fin 4 → Fin n ⊕ Fin m) (len : Fin 4 → ℝ) : OldPiece k → ℝ :=
  Sum.elim (fun _ => 1) len

/-- The transverse sign of a piece of the bands: a band which misses the ball keeps its
transversals. -/
def oldSign (k : Fin 4 → Fin n ⊕ Fin m) (g : Fin 4 → ℝ) : OldPiece k → ℝ :=
  Sum.elim (fun _ => 1) g

/-- The pieces of a smoothing: the pieces of the bands `b`, `a`, which are lengthwise windows
with a transverse sign, and the two bands of the smoothing in the box, from the face
`κ (r, false)` to the face `κ (r, true)`, seen through `φ` and run through by the changes of
parameter `θ`, with the transverse sign `O`. -/
def pieceMap (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (φ : E3 → W)
    (k : Fin 4 → Fin n ⊕ Fin m) (τ ε e : Fin 4 → ℝ) (κ : Fin 2 × Bool ≃ Fin 4)
    (θ : Fin 2 → ℝ → ℝ) (O : ℝ) : OldPiece k ⊕ Fin 2 → ℝ × ℝ → W :=
  Sum.elim
    (fun o q => Sum.elim b a (oldBand k o)
      (oldStart k τ o + oldDir k ε o * q.1, oldSign k (stripSign κ e O) o * q.2))
    (fun r q => φ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r q.1, O * q.2)))

/-- The lengths of the pieces of a smoothing. -/
def pieceLen (k : Fin 4 → Fin n ⊕ Fin m) (lam len : Fin 4 → ℝ) (κ : Fin 2 × Bool ≃ Fin 4) :
    OldPiece k ⊕ Fin 2 → ℝ :=
  Sum.elim (oldLength k len) fun r => 9 * (lam (κ (r, false)) + lam (κ (r, true))) / 4

/-- The mating of the ends of the pieces of a smoothing: the two ends of a closed band which
misses the ball; the first end of the strip of a face and the end of the band of the smoothing
at that face; the second ends of two strips which meet outside the box. -/
def pieceMate (k : Fin 4 → Fin n ⊕ Fin m) (π : Fin 4 → Option (Fin 4))
    (κ : Fin 2 × Bool ≃ Fin 4) :
    (OldPiece k ⊕ Fin 2) × Bool → Option ((OldPiece k ⊕ Fin 2) × Bool)
  | (Sum.inl (Sum.inl x), β) => if x.1.isLeft then some (Sum.inl (Sum.inl x), !β) else none
  | (Sum.inl (Sum.inr d), false) => some (Sum.inr (κ.symm d).1, (κ.symm d).2)
  | (Sum.inl (Sum.inr d), true) => (π d).map fun d' => (Sum.inl (Sum.inr d'), true)
  | (Sum.inr r, β) => some (Sum.inl (Sum.inr (κ (r, β))), false)

/-! ### Signs -/

/-- The sign of a face is a sign. -/
theorem abs_faceSign (κ : Fin 2 × Bool ≃ Fin 4) (d : Fin 4) : |faceSign κ d| = 1 := by
  unfold faceSign
  split_ifs <;> simp

/-- The sign of the face at an end of a band of the smoothing. -/
theorem faceSign_apply (κ : Fin 2 × Bool ≃ Fin 4) (r : Fin 2) (β : Bool) :
    faceSign κ (κ (r, β)) = if β then 1 else -1 := by
  simp [faceSign]

omit [TopologicalSpace W] in
/-- The transverse sign of a strip is a sign. -/
theorem abs_stripSign (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1) (d : Fin 4) :
    |stripSign κ e O d| = 1 := by
  rw [stripSign, abs_mul, abs_mul, hcut.abs_e, hO, abs_faceSign, one_mul, one_mul]

omit [TopologicalSpace W] in
/-- At the face at an end of a band of the smoothing, the strip of the face is run through with
the transversals of the band of the smoothing. -/
theorem e_mul_stripSign (hcut : IsPortStrips b a φ k τ ε lam len e π) (r : Fin 2) (β : Bool) :
    e (κ (r, β)) * stripSign κ e O (κ (r, β)) = if β then O else -O := by
  have h1 := hcut.e_mul_e (κ (r, β))
  rw [stripSign, faceSign_apply, ← mul_assoc, ← mul_assoc, h1, one_mul]
  split_ifs <;> ring

omit [TopologicalSpace W] in
/-- Two strips which meet outside the box are run through with the same transversals. -/
theorem stripSign_of_some (hcut : IsPortStrips b a φ k τ ε lam len e π)
    (hret : ∀ d d', π d = some d' → (κ.symm d').2 = !(κ.symm d).2) {d d' : Fin 4}
    (hπ : π d = some d') : stripSign κ e O d' = stripSign κ e O d := by
  have h1 := hret d d' hπ
  have h2 : faceSign κ d' = -faceSign κ d := by
    unfold faceSign
    rw [h1]
    cases (κ.symm d).2 <;> simp
  rw [stripSign, stripSign, hcut.e_of_some hπ, h2]
  ring

/-! ### The pieces of the bands -/

omit [TopologicalSpace W] in
/-- The direction of a piece of the bands is a sign. -/
theorem abs_oldDir (hcut : IsPortStrips b a φ k τ ε lam len e π) (o : OldPiece k) :
    |oldDir k ε o| = 1 := by
  rcases o with x | d
  · simp
  · exact hcut.abs_eps d

omit [TopologicalSpace W] in
/-- The direction of a piece of the bands is not zero. -/
theorem oldDir_ne_zero (hcut : IsPortStrips b a φ k τ ε lam len e π) (o : OldPiece k) :
    oldDir k ε o ≠ 0 := fun h0 => by
  have := abs_oldDir hcut o
  rw [h0, abs_zero] at this
  exact zero_ne_one this

omit [TopologicalSpace W] in
/-- The transverse sign of a piece of the bands is a sign. -/
theorem abs_oldSign (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (o : OldPiece k) : |oldSign k (stripSign κ e O) o| = 1 := by
  rcases o with x | d
  · simp [oldSign]
  · exact abs_stripSign hcut hO d

omit [TopologicalSpace W] in
/-- The transverse variable of a piece of the bands stays in the band. -/
theorem oldSign_mul_mem (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (o : OldPiece k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    oldSign k (stripSign κ e O) o * t ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_mul, abs_oldSign hcut hO, one_mul]
  exact abs_le.2 ht

omit [TopologicalSpace W] in
/-- The pieces of the bands have positive lengths. -/
theorem oldLength_pos (hcut : IsPortStrips b a φ k τ ε lam len e π) (o : OldPiece k) :
    0 < oldLength k len o := by
  rcases o with x | d
  · exact one_pos
  · exact hcut.len_pos d

omit [TopologicalSpace W] in
/-- The parameters of a piece of the bands are parameters of its band. -/
theorem old_mem_coreDom (hcut : IsPortStrips b a φ k τ ε lam len e π) (o : OldPiece k) {x : ℝ}
    (hx : x ∈ Icc 0 (oldLength k len o)) :
    oldStart k τ o + oldDir k ε o * x ∈ coreDom (n := n) (m := m) (oldBand k o) := by
  rcases o with y | d
  · simp only [oldBand_inl, oldStart_inl, oldDir_inl, zero_add, one_mul]
    rcases hy : y.1 with i | j
    · exact mem_univ _
    · exact hx
  · exact hcut.mem_coreDom d x (by linarith [hx.1, hcut.lam_pos d]) hx.2

omit [TopologicalSpace W] in
/-- The pieces are longer than the margin. -/
theorem lt_pieceLen (hcut : IsPortStrips b a φ k τ ε lam len e π) (hρ1 : ρ < 1)
    (hρlen : ∀ d, ρ < len d) (hρ : ∀ d, ρ ≤ lam d / 2) (p : OldPiece k ⊕ Fin 2) :
    ρ < pieceLen k lam len κ p := by
  rcases p with (x | d) | r
  · exact hρ1
  · exact hρlen d
  · have h1 := hρ (κ (r, false))
    have h2 := hcut.lam_pos (κ (r, false))
    have h3 := hcut.lam_pos (κ (r, true))
    change ρ < 9 * (lam (κ (r, false)) + lam (κ (r, true))) / 4
    linarith

/-! ### The mating -/

omit [TopologicalSpace W] in
/-- No end of a piece is its own mate. -/
theorem pieceMate_ne (hcut : IsPortStrips b a φ k τ ε lam len e π)
    (e₁ e₂ : (OldPiece k ⊕ Fin 2) × Bool) (h : pieceMate k π κ e₁ = some e₂) : e₂ ≠ e₁ := by
  rcases e₁ with ⟨(x | d) | r, β⟩
  · simp only [pieceMate] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    intro heq
    have h1 := congrArg Prod.snd heq
    simp at h1
  · cases β with
    | false =>
      simp only [pieceMate] at h
      obtain rfl := Option.some.inj h
      intro heq
      have h1 := congrArg Prod.fst heq
      simp at h1
    | true =>
      simp only [pieceMate] at h
      obtain ⟨d', hπ, rfl⟩ := Option.map_eq_some_iff.1 h
      intro heq
      have hd : d' = d := by simpa using heq
      exact (hcut.returns d d' hπ).1 hd
  · simp only [pieceMate] at h
    obtain rfl := Option.some.inj h
    intro heq
    have h1 := congrArg Prod.fst heq
    simp at h1

omit [TopologicalSpace W] in
/-- The mating of the ends of the pieces is symmetric. -/
theorem pieceMate_symm (hcut : IsPortStrips b a φ k τ ε lam len e π)
    (e₁ e₂ : (OldPiece k ⊕ Fin 2) × Bool) (h : pieceMate k π κ e₁ = some e₂) :
    pieceMate k π κ e₂ = some e₁ := by
  rcases e₁ with ⟨(x | d) | r, β⟩
  · simp only [pieceMate] at h
    split_ifs at h with hx
    obtain rfl := Option.some.inj h
    simp [pieceMate, hx]
  · cases β with
    | false =>
      simp only [pieceMate] at h
      obtain rfl := Option.some.inj h
      simp [pieceMate]
    | true =>
      simp only [pieceMate] at h
      obtain ⟨d', hπ, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [pieceMate, (hcut.returns d d' hπ).2.1]
  · simp only [pieceMate] at h
    obtain rfl := Option.some.inj h
    simp [pieceMate]

/-! ### Smoothness and the joins -/

/-- The bands of the smoothing are smooth maps of the plane. -/
theorem contMDiff_turn (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ)
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true)))) (r : Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (pieceMap b a φ k τ ε e κ θ O (Sum.inr r)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r q.1, O * q.2) :=
    (contDiff_smoothingStrip _ _).comp
      (((hθ r).contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  exact hφ.comp h1.contMDiff

omit [TopologicalSpace W] in
/-- A piece of the bands is a lengthwise window of its band, reflected in the middle line
according to its transverse sign. -/
theorem pieceMap_inl (o : OldPiece k) (q : ℝ × ℝ) :
    pieceMap b a φ k τ ε e κ θ O (Sum.inl o) q =
      Sum.elim (fun i (q : ℝ × ℝ) => b i (q.1, oldSign k (stripSign κ e O) o * q.2))
        (fun j q => a j (q.1, oldSign k (stripSign κ e O) o * q.2)) (oldBand k o)
        (oldStart k τ o + oldDir k ε o * q.1, q.2) :=
  (sumElim_comp_sign b a _ _ _ _).symm

/-- The bands reflected according to the transverse sign of a piece form a system of bands. -/
theorem isBandSystem_old (hsys : IsBandSystem I b a)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1) (o : OldPiece k) :
    IsBandSystem I (fun i (q : ℝ × ℝ) => b i (q.1, oldSign k (stripSign κ e O) o * q.2))
      (fun j q => a j (q.1, oldSign k (stripSign κ e O) o * q.2)) :=
  hsys.comp_sign (fun _ => abs_oldSign hcut hO o) fun _ => abs_oldSign hcut hO o

/-- The pieces are smooth. -/
theorem contMDiffOn_pieceMap (hsys : IsBandSystem I b a) (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (p : OldPiece k ⊕ Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (pieceMap b a φ k τ ε e κ θ O p)
      (Icc 0 (pieceLen k lam len κ p) ×ˢ Icc (-1) 1) := by
  rcases p with o | r
  · exact ((isBandSystem_old hsys hcut hO o).contMDiffOn_window (oldBand k o) (oldStart k τ o)
      (oldDir k ε o) fun x hx => old_mem_coreDom hcut o hx).congr fun q _ => pieceMap_inl o q
  · exact (contMDiff_turn hφ hθ r).contMDiffOn

omit [TopologicalSpace W] in
/-- A piece of the bands read from one of its ends is a lengthwise window of its band. -/
theorem endChart_old (o : OldPiece k) (β : Bool) (q : ℝ × ℝ) :
    endChart (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ) (Sum.inl o, β) q =
      Sum.elim b a (oldBand k o)
      ((if β then oldStart k τ o + oldDir k ε o * oldLength k len o else oldStart k τ o) +
        (if β then -oldDir k ε o else oldDir k ε o) * q.1,
          oldSign k (stripSign κ e O) o * q.2) := by
  cases β with
  | false => rfl
  | true =>
    have h1 : oldStart k τ o + oldDir k ε o * (oldLength k len o - q.1) =
        oldStart k τ o + oldDir k ε o * oldLength k len o + -oldDir k ε o * q.1 := by ring
    change Sum.elim b a (oldBand k o)
      (oldStart k τ o + oldDir k ε o * (oldLength k len o - q.1), _) = _
    rw [h1]
    rfl

omit [TopologicalSpace W] in
/-- Read from a mated end, a piece of the bands is a window of its band also a little beyond
the end. -/
theorem old_end_mem_coreDom (hcut : IsPortStrips b a φ k τ ε lam len e π)
    (hρ : ∀ d, ρ ≤ lam d / 2) (hρlen : ∀ d, ρ < len d) (o : OldPiece k) (β : Bool)
    (hm : pieceMate k π κ (Sum.inl o, β) ≠ none) {x : ℝ} (hx : x ∈ Icc (-ρ) ρ) :
    (if β then oldStart k τ o + oldDir k ε o * oldLength k len o else oldStart k τ o) +
      (if β then -oldDir k ε o else oldDir k ε o) * x ∈
        coreDom (n := n) (m := m) (oldBand k o) := by
  rcases o with y | d
  · have hy : y.1.isLeft := by
      by_contra hy
      exact hm (by simp [pieceMate, hy])
    obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 hy
    rw [oldBand_inl, hi, coreDom_inl]
    exact mem_univ _
  · have h1 := hρ d
    have h2 := hρlen d
    cases β with
    | false =>
      exact hcut.mem_coreDom d x (by linarith [hx.1]) (by linarith [hx.2])
    | true =>
      obtain ⟨d', hπ⟩ : ∃ d', π d = some d' := by
        by_contra hne
        have hnone : π d = none := by
          cases hπ : π d with
          | none => rfl
          | some d' => exact absurd ⟨d', hπ⟩ hne
        exact hm (by simp [pieceMate, hnone])
      have h6 : τ d + ε d * len d + -ε d * x = τ d + ε d * (len d - x) := by ring
      change τ d + ε d * len d + -ε d * x ∈ coreDom (n := n) (m := m) (k d)
      rw [h6]
      exact hcut.mem_coreDom_of_some hπ (by linarith [hx.2, hcut.lam_pos d])
        (by linarith [hx.1, hcut.lam_pos d'])

/-- At a mated end a piece is smooth on both sides of the end. -/
theorem contMDiffOn_endChart (hsys : IsBandSystem I b a) (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (hρ : ∀ d, ρ ≤ lam d / 2) (hρlen : ∀ d, ρ < len d) (e₁ : (OldPiece k ⊕ Fin 2) × Bool)
    (hm : pieceMate k π κ e₁ ≠ none) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (endChart (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ) e₁)
      (Ioo (-ρ) ρ ×ˢ Icc (-1) 1) := by
  rcases e₁ with ⟨o | r, β⟩
  · have h1 := (isBandSystem_old (κ := κ) hsys hcut hO o).contMDiffOn_window (oldBand k o)
      (if β then oldStart k τ o + oldDir k ε o * oldLength k len o else oldStart k τ o)
      (if β then -oldDir k ε o else oldDir k ε o) (u := -ρ) (v := ρ)
      fun x hx => old_end_mem_coreDom hcut hρ hρlen o β hm hx
    exact (h1.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).congr
      fun q _ => (endChart_old o β q).trans (sumElim_comp_sign b a _ _ _ _).symm
  · have h1 := contMDiff_turn (b := b) (a := a) (k := k) (τ := τ) (ε := ε) (e := e) (O := O)
      hφ hθ r
    cases β with
    | false => exact h1.contMDiffOn
    | true =>
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
          fun q : ℝ × ℝ => (pieceLen k lam len κ (Sum.inr r) - q.1, q.2) :=
        ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
      exact (h1.comp h2).contMDiffOn

omit [TopologicalSpace W] in
/-- **A band of the smoothing continues the strips of its two faces.**  Read from one of its
ends, a band of the smoothing is, near the end, the strip of the face of this end run through
backwards. -/
theorem endChart_turn (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hbox : ∀ r, IsBoxStrip (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (κ (r, false)) (κ (r, true)))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (r : Fin 2) (β : Bool) {x t : ℝ} (hx : |x| ≤ lam (κ (r, β)) / 2) (ht : |t| ≤ 1) :
    endChart (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ) (Sum.inr r, β) (x, t) =
      pieceMap b a φ k τ ε e κ θ O (Sum.inl (Sum.inr (κ (r, β)))) (-x, t) := by
  have hOt : |O * t| ≤ 1 := by rwa [abs_mul, hO, one_mul]
  have hgt : |stripSign κ e O (κ (r, β)) * t| ≤ 1 := by
    rwa [abs_mul, abs_stripSign hcut hO, one_mul]
  have hstart := hcut.start (κ (r, β)) (-x) (stripSign κ e O (κ (r, β)) * t)
    (by rwa [abs_neg]) hgt
  have hl := hcut.lam_pos (κ (r, false))
  have hl' := hcut.lam_pos (κ (r, true))
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  change _ = Sum.elim b a (k (κ (r, β))) (τ (κ (r, β)) + ε (κ (r, β)) * -x,
    stripSign κ e O (κ (r, β)) * t)
  rw [hstart, ← mul_assoc, e_mul_stripSign hcut]
  cases β with
  | false =>
    have h3 : θ r x = x / lam (κ (r, false)) - 9 / 4 := (hθ r).apply_of_le x (by linarith)
    have h4 : x / lam (κ (r, false)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hl]
      linarith
    change φ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r x, O * t)) = _
    rw [(hbox r).apply_of_le _ _ (by rw [h3]; linarith) hOt, h3]
    simp only [Bool.false_eq_true, if_false]
    congr 2
    · ring
    · ring
  | true =>
    have h3 : θ r (9 * (lam (κ (r, false)) + lam (κ (r, true))) / 4 - x) =
        -x / lam (κ (r, true)) + 9 / 4 := by
      rw [(hθ r).apply_of_ge _ (by linarith)]
      congr 2
      ring
    have h4 : x / lam (κ (r, true)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hl']
      linarith
    change φ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true)))
      (θ r (9 * (lam (κ (r, false)) + lam (κ (r, true))) / 4 - x), O * t)) = _
    rw [(hbox r).apply_of_ge _ _ (by rw [h3, neg_div]; linarith) hOt, h3]
    simp only [if_true]
    congr 2
    ring

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Mated ends continue each other, with the same transversals. -/
theorem pieceMap_join (hper : ∀ i s t, b i (s + 1, t) = b i (s, t))
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hret : ∀ d d', π d = some d' → (κ.symm d').2 = !(κ.symm d).2)
    (hbox : ∀ r, IsBoxStrip (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (κ (r, false)) (κ (r, true)))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (hρ : ∀ d, ρ ≤ lam d / 2) (e₁ e₂ : (OldPiece k ⊕ Fin 2) × Bool)
    (hm : pieceMate k π κ e₁ = some e₂) (x t : ℝ) (hx : |x| < ρ) (ht : |t| ≤ 1) :
    endChart (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ) e₂ (x, t) =
      endChart (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ) e₁ (-x, t) := by
  rcases e₁ with ⟨(y | d) | r, β⟩
  · simp only [pieceMate] at hm
    split_ifs at hm with hy
    obtain rfl := Option.some.inj hm
    obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 hy
    cases β with
    | false =>
      have h1 : (0 : ℝ) + 1 * (1 - x) = -x + 1 := by ring
      have h2 : (0 : ℝ) + 1 * -x = -x := by ring
      change Sum.elim b a y.1 (0 + 1 * (1 - x), 1 * t) = Sum.elim b a y.1 (0 + 1 * -x, 1 * t)
      rw [hi, Sum.elim_inl, h1, h2]
      exact hper i (-x) _
    | true =>
      have h1 : (0 : ℝ) + 1 * (1 - -x) = x + 1 := by ring
      have h2 : (0 : ℝ) + 1 * x = x := by ring
      change Sum.elim b a y.1 (0 + 1 * x, 1 * t) = Sum.elim b a y.1 (0 + 1 * (1 - -x), 1 * t)
      rw [hi, Sum.elim_inl, h1, h2]
      exact (hper i x _).symm
  · cases β with
    | false =>
      simp only [pieceMate] at hm
      obtain rfl := Option.some.inj hm
      have h1 := endChart_turn (len := len) hcut hO hbox hθ (κ.symm d).1 (κ.symm d).2 (x := x)
        (t := t) (by rw [Prod.mk.eta, Equiv.apply_symm_apply]; exact hx.le.trans (hρ d)) ht
      rw [Prod.mk.eta, Equiv.apply_symm_apply] at h1
      exact h1
    | true =>
      simp only [pieceMate] at hm
      obtain ⟨d', hπ, rfl⟩ := Option.map_eq_some_iff.1 hm
      obtain ⟨-, -, -, -, hl, -⟩ := hcut.returns d d' hπ
      have h1 := elim_add_eq_of_sameParam (a := a) hper (hcut.sameParam_of_some hπ (len d + x)) 0
        (stripSign κ e O d * t)
      rw [add_zero, add_zero] at h1
      have e1 : 2 * len d - (len d + x) = len d - x := by ring
      have e2 : len d - -x = len d + x := by ring
      change Sum.elim b a (k d') (τ d' + ε d' * (len d' - x), stripSign κ e O d' * t) =
        Sum.elim b a (k d) (τ d + ε d * (len d - -x), stripSign κ e O d * t)
      rw [hl, stripSign_of_some hcut hret hπ, e2, h1, e1]
  · simp only [pieceMate] at hm
    obtain rfl := Option.some.inj hm
    have h1 := endChart_turn (len := len) hcut hO hbox hθ r β (x := -x) (t := t)
      (by rw [abs_neg]; exact hx.le.trans (hρ _)) ht
    rw [neg_neg] at h1
    exact h1.symm

/-! ### Immersions -/

omit [TopologicalSpace W] in
/-- The parameters of a band of the smoothing stay between the two faces. -/
theorem abs_speed_le (hcut : IsPortStrips b a φ k τ ε lam len e π)
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true)))) (r : Fin 2)
    {y : ℝ} (hy : y ∈ Icc 0 (pieceLen k lam len κ (Sum.inr r))) : |θ r y| ≤ 9 / 4 := by
  have h : θ r y ∈ Icc (-(9 / 4) : ℝ) (9 / 4) := by
    rw [← (hθ r).image_Icc (hcut.lam_pos _) (hcut.lam_pos _)]
    exact ⟨y, hy, rfl⟩
  exact abs_le.2 h

omit [TopologicalSpace W] in
/-- The bands of the smoothing lie in the box. -/
theorem turn_mem_crossBox (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hbox : ∀ r, IsBoxStrip (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (κ (r, false)) (κ (r, true)))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true)))) (r : Fin 2)
    {y t : ℝ} (hy : y ∈ Icc 0 (pieceLen k lam len κ (Sum.inr r))) (ht : t ∈ Icc (-1 : ℝ) 1) :
    smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r y, O * t) ∈ crossBox :=
  (hbox r).mem_crossBox _ _ (abs_speed_le hcut hθ r hy)
    (by rw [abs_mul, hO, one_mul]; exact abs_le.2 ht)

/-- The bands of the smoothing are immersed. -/
theorem injective_mfderivWithin_turn (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hbox : ∀ r, IsBoxStrip (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (κ (r, false)) (κ (r, true)))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true)))) (r : Fin 2)
    {z : ℝ × ℝ} (hz : z ∈ Icc 0 (pieceLen k lam len κ (Sum.inr r)) ×ˢ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (pieceMap b a φ k τ ε e κ θ O (Sum.inr r))
      (Icc 0 (pieceLen k lam len κ (Sum.inr r)) ×ˢ Icc (-1) 1) z) := by
  have hℓ : 0 < pieceLen k lam len κ (Sum.inr r) := by
    have h2 := hcut.lam_pos (κ (r, false))
    have h3 := hcut.lam_pos (κ (r, true))
    change 0 < 9 * (lam (κ (r, false)) + lam (κ (r, true))) / 4
    linarith
  have hO0 : O ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hO
    exact zero_ne_one hO
  have hu := uniqueMDiffWithinAt_rect hℓ hz
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → E3, G = fun q =>
      smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r q.1, O * q.2) := ⟨_, rfl⟩
  have hh : HasFDerivAt (fun q : ℝ × ℝ => (θ r q.1, O * q.2))
      ((deriv (θ r) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (O • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    have h1 : HasDerivAt (θ r) (deriv (θ r) z.1) z.1 :=
      ((hθ r).contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => θ r q.1)
        (deriv (θ r) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      h1.comp_hasFDerivAt z hasFDerivAt_fst
    exact h2.prodMk (hasFDerivAt_snd.const_mul O)
  have hT : DifferentiableAt ℝ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (θ r z.1, O * z.2) :=
    ((hbox r).contDiff.differentiable (by simp)).differentiableAt
  have hGd : HasFDerivAt G
      ((fderiv ℝ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
        (θ r z.1, O * z.2)).comp
        ((deriv (θ r) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (O • ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
    rw [hG]
    exact hT.hasFDerivAt.comp z hh
  have hGm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) G z :=
    hGd.differentiableAt.mdifferentiableAt
  have hφm : MDifferentiableAt 𝓘(ℝ, E3) I φ (G z) := hφ.mdifferentiableAt (by simp)
  have hR : pieceMap b a φ k τ ε e κ θ O (Sum.inr r) = φ ∘ G := by
    rw [hG]
    rfl
  have hOt : |O * z.2| ≤ 1 := by
    rw [abs_mul, hO, one_mul]
    exact abs_le.2 hz.2
  rw [hR, mfderivWithin_eq_mfderiv hu (hφm.comp z hGm), mfderiv_comp z hφm hGm,
    mfderiv_eq_fderiv, hGd.fderiv]
  refine (hder _ ?_).comp (((hbox r).injective_fderiv _ _ hOt).comp ?_)
  · rw [hG]
    exact crossBox_subset_standardBall (turn_mem_crossBox hcut hO hbox hθ r hz.1 hz.2)
  · intro v w hvw
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hvw
    have e1' : deriv (θ r) z.1 * v.1 = deriv (θ r) z.1 * w.1 := e1
    have e2' : O * v.2 = O * w.2 := e2
    exact Prod.ext (mul_left_cancel₀ ((hθ r).deriv_pos z.1).ne' e1') (mul_left_cancel₀ hO0 e2')

/-- The pieces are immersed. -/
theorem injective_mfderivWithin_pieceMap (hsys : IsBandSystem I b a)
    (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hbox : ∀ r, IsBoxStrip (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (κ (r, false)) (κ (r, true)))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (p : OldPiece k ⊕ Fin 2) (z : ℝ × ℝ)
    (hz : z ∈ Icc 0 (pieceLen k lam len κ p) ×ˢ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (pieceMap b a φ k τ ε e κ θ O p)
      (Icc 0 (pieceLen k lam len κ p) ×ˢ Icc (-1) 1) z) := by
  rcases p with o | r
  · have hfun : pieceMap b a φ k τ ε e κ θ O (Sum.inl o) = fun q : ℝ × ℝ =>
        Sum.elim (fun i (q : ℝ × ℝ) => b i (q.1, oldSign k (stripSign κ e O) o * q.2))
          (fun j q => a j (q.1, oldSign k (stripSign κ e O) o * q.2)) (oldBand k o)
          (oldStart k τ o + oldDir k ε o * q.1, q.2) := funext (pieceMap_inl o)
    rw [hfun]
    exact (isBandSystem_old hsys hcut hO o).injective_mfderivWithin_window (oldBand k o)
      (oldStart k τ o) (oldDir_ne_zero hcut o) (oldLength_pos hcut o)
      (fun x hx => old_mem_coreDom hcut o hx) z hz
  · exact injective_mfderivWithin_turn hφ hder hcut hO hbox hθ r hz

/-! ### Coincidences of points of the pieces -/

omit [TopologicalSpace W] in
/-- A transverse sign can be cancelled. -/
theorem sign_mul_cancel {g t t' : ℝ} (hg : |g| = 1) (h : g * t = g * t') : t = t' := by
  refine mul_left_cancel₀ (fun h0 => ?_) h
  rw [h0, abs_zero] at hg
  exact zero_ne_one hg

/-- Two points of pieces of the bands coincide only at mated ends. -/
theorem inj_old_old (hsys : IsBandSystem I b a)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hret : ∀ d d', π d = some d' → (κ.symm d').2 = !(κ.symm d).2) (o₁ o₂ : OldPiece k)
    {x y t t' : ℝ} (hx : x ∈ Icc 0 (oldLength k len o₁)) (hy : y ∈ Icc 0 (oldLength k len o₂))
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : pieceMap b a φ k τ ε e κ θ O (Sum.inl o₁) (x, t) =
      pieceMap b a φ k τ ε e κ θ O (Sum.inl o₂) (y, t')) :
    t = t' ∧ (((Sum.inl o₁ : OldPiece k ⊕ Fin 2) = Sum.inl o₂ ∧ x = y) ∨
      ∃ β γ, pieceMate k π κ (Sum.inl o₁, β) = some (Sum.inl o₂, γ) ∧
        x = endPos (pieceLen k lam len κ) (Sum.inl o₁, β) ∧
          y = endPos (pieceLen k lam len κ) (Sum.inl o₂, γ)) := by
  obtain ⟨hS, htt⟩ := (hsys.elim_eq_iff (old_mem_coreDom hcut o₁ hx)
    (old_mem_coreDom hcut o₂ hy) (oldSign_mul_mem hcut hO o₁ ht)
    (oldSign_mul_mem hcut hO o₂ ht')).1 heq
  rcases o₁ with y₁ | d₁ <;> rcases o₂ with y₂ | d₂
  · -- two bands which miss the ball
    have htt' : t = t' := by simpa [oldSign] using htt
    refine ⟨htt', ?_⟩
    simp only [oldBand_inl, oldStart_inl, oldDir_inl, zero_add, one_mul] at hS
    have hx' : x ∈ Icc (0 : ℝ) 1 := hx
    have hy' : y ∈ Icc (0 : ℝ) 1 := hy
    obtain ⟨hk, hs⟩ := hS
    obtain rfl : y₁ = y₂ := Subtype.ext hk
    rcases hs with rfl | ⟨hl, z, hz⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hz1 : (z : ℝ) ≤ 1 := by linarith [hx'.1, hy'.2]
      have hz2 : (-1 : ℝ) ≤ z := by linarith [hx'.2, hy'.1]
      have hz1' : z ≤ 1 := by exact_mod_cast hz1
      have hz2' : -1 ≤ z := by exact_mod_cast hz2
      obtain rfl | rfl | rfl : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      · push_cast at hz
        refine Or.inr ⟨true, false, by simp [pieceMate, hl], ?_, ?_⟩
        · change x = 1
          linarith [hx'.2, hy'.1]
        · change y = 0
          linarith [hx'.2, hy'.1]
      · push_cast at hz
        exact Or.inl ⟨rfl, by linarith⟩
      · push_cast at hz
        refine Or.inr ⟨false, true, by simp [pieceMate, hl], ?_, ?_⟩
        · change x = 0
          linarith [hx'.1, hy'.2]
        · change y = 1
          linarith [hx'.1, hy'.2]
  · exact absurd hS.1.symm (y₁.2 d₂)
  · exact absurd hS.1 (y₂.2 d₁)
  · -- two strips
    simp only [oldBand_inr, oldStart_inr, oldDir_inr] at hS
    have htt' : stripSign κ e O d₁ * t = stripSign κ e O d₂ * t' := htt
    rcases hcut.sameParam d₁ d₂ x y hx hy hS with ⟨rfl, rfl⟩ | ⟨hπ, h1, h2⟩
    · exact ⟨sign_mul_cancel (abs_stripSign hcut hO d₁) htt', Or.inl ⟨rfl, rfl⟩⟩
    · rw [stripSign_of_some hcut hret hπ] at htt'
      exact ⟨sign_mul_cancel (abs_stripSign hcut hO d₁) htt',
        Or.inr ⟨true, true, by simp [pieceMate, hπ], h1, h2⟩⟩

omit [TopologicalSpace W] in
/-- The flat strip along a half-axis reaches the face of the box. -/
theorem exists_abs_flatEnd_eq (d : Fin 4) (t : ℝ) :
    ∃ i, |flatEnd (axis d) (5 / 2) t i| = 5 / 2 := by
  have h : (0 : ℝ) ≤ 5 / 2 := by norm_num
  fin_cases d
  · exact ⟨0, by simp [flatEnd, axis, h]⟩
  · exact ⟨1, by simp [flatEnd, axis, h]⟩
  · exact ⟨0, by simp [flatEnd, axis, h]⟩
  · exact ⟨1, by simp [flatEnd, axis, h]⟩

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A point of a piece of the bands and a point of a band of the smoothing coincide only at
mated ends. -/
theorem inj_old_turn (hinj : InjOn φ standardBall)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hbox : ∀ r, IsBoxStrip (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (κ (r, false)) (κ (r, true)))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (o₁ : OldPiece k) (r : Fin 2) {x y t t' : ℝ}
    (hx : x ∈ Icc 0 (oldLength k len o₁)) (hy : y ∈ Icc 0 (pieceLen k lam len κ (Sum.inr r)))
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : pieceMap b a φ k τ ε e κ θ O (Sum.inl o₁) (x, t) =
      pieceMap b a φ k τ ε e κ θ O (Sum.inr r) (y, t')) :
    t = t' ∧ ∃ β γ, pieceMate k π κ (Sum.inl o₁, β) = some (Sum.inr r, γ) ∧
      x = endPos (pieceLen k lam len κ) (Sum.inl o₁, β) ∧
        y = endPos (pieceLen k lam len κ) (Sum.inr r, γ) := by
  have hT := turn_mem_crossBox hcut hO hbox hθ r hy ht'
  have hmem : pieceMap b a φ k τ ε e κ θ O (Sum.inl o₁) (x, t) ∈ φ '' crossBox := by
    rw [heq]
    exact mem_image_of_mem φ hT
  have hOt' : |O * t'| ≤ 1 := by
    rw [abs_mul, hO, one_mul]
    exact abs_le.2 ht'
  rcases o₁ with y₁ | d
  · -- a band which misses the ball
    exfalso
    refine hcut.spectator y₁.1 (0 + 1 * x) (1 * t) (old_mem_coreDom hcut (Sum.inl y₁) hx)
      (by rw [one_mul]; exact abs_le.2 ht) y₁.2 ?_
    exact image_mono crossBox_subset_standardBall hmem
  · -- a strip: only its beginning lies in the box
    have hgt : |stripSign κ e O d * t| ≤ 1 := by
      rw [abs_mul, abs_stripSign hcut hO, one_mul]
      exact abs_le.2 ht
    have hx0 : x = 0 := by
      by_contra hne
      exact hcut.notMem_crossBox d x _ (lt_of_le_of_ne hx.1 (Ne.symm hne)) hx.2 hgt hmem
    subst hx0
    have hstart := hcut.start d 0 (stripSign κ e O d * t)
      (by rw [abs_zero]; linarith [hcut.lam_pos d]) hgt
    rw [zero_div, add_zero] at hstart
    have hT' : |e d * (stripSign κ e O d * t)| ≤ 1 := by rwa [abs_mul, hcut.abs_e, one_mul]
    have hP : flatEnd (axis d) (5 / 2) (e d * (stripSign κ e O d * t)) ∈ standardBall :=
      flatEnd_mem_standardBall d (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]; norm_num)
        hT'
    have hpt : flatEnd (axis d) (5 / 2) (e d * (stripSign κ e O d * t)) =
        smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r y, O * t') :=
      hinj hP (crossBox_subset_standardBall hT) (hstart.symm.trans heq)
    have habs : |θ r y| = 9 / 4 := by
      refine le_antisymm (abs_speed_le hcut hθ r hy) (not_lt.1 fun hlt => ?_)
      obtain ⟨i, hi⟩ := exists_abs_flatEnd_eq d (e d * (stripSign κ e O d * t))
      have := (hbox r).abs_lt _ _ hlt hOt' i
      rw [← hpt, hi] at this
      exact lt_irrefl _ this
    have hl := hcut.lam_pos (κ (r, false))
    have hl' := hcut.lam_pos (κ (r, true))
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 9 / 4) |>.1 habs with hθy | hθy
    · -- the end of the band of the smoothing
      have hy0 : y = pieceLen k lam len κ (Sum.inr r) :=
        (hθ r).strictMono.injective (hθy.trans ((hθ r).apply_length hl').symm)
      rw [hθy, (hbox r).apply_of_ge _ _ (by norm_num) hOt'] at hpt
      norm_num at hpt
      obtain ⟨rfl, hσ⟩ := flatEnd_inj (by norm_num) hT' hOt' hpt
      rw [← mul_assoc, e_mul_stripSign hcut] at hσ
      exact ⟨sign_mul_cancel hO hσ, false, true, by simp [pieceMate], rfl, hy0⟩
    · -- the beginning of the band of the smoothing
      have hy0 : y = 0 :=
        (hθ r).strictMono.injective (hθy.trans ((hθ r).apply_zero hl).symm)
      rw [hθy, (hbox r).apply_of_le _ _ (by norm_num) hOt'] at hpt
      norm_num at hpt
      obtain ⟨rfl, hσ⟩ := flatEnd_inj (by norm_num) hT' (by rwa [abs_neg]) hpt
      rw [← mul_assoc, e_mul_stripSign hcut] at hσ
      simp only [Bool.false_eq_true, if_false, neg_mul, neg_inj] at hσ
      exact ⟨sign_mul_cancel hO hσ, false, false, by simp [pieceMate], rfl, hy0⟩

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Two points of bands of the smoothing coincide only if they are equal. -/
theorem inj_turn_turn (hinj : InjOn φ standardBall)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hκ : ∀ r, κ (r, true) = κ (r, false) + 1 ∨ κ (r, true) = κ (r, false) + 3)
    (hdisj : Disjoint (smoothingRegion (axis (κ (0, false))) (axis (κ (0, true))))
      (smoothingRegion (axis (κ (1, false))) (axis (κ (1, true)))))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (r r' : Fin 2) {x y t t' : ℝ} (hx : x ∈ Icc 0 (pieceLen k lam len κ (Sum.inr r)))
    (hy : y ∈ Icc 0 (pieceLen k lam len κ (Sum.inr r'))) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : pieceMap b a φ k τ ε e κ θ O (Sum.inr r) (x, t) =
      pieceMap b a φ k τ ε e κ θ O (Sum.inr r') (y, t')) : t = t' ∧ r = r' ∧ x = y := by
  have hbox := fun r => isBoxStrip_smoothingStrip (hκ r)
  have h1 := turn_mem_crossBox hcut hO hbox hθ r hx ht
  have h2 := turn_mem_crossBox hcut hO hbox hθ r' hy ht'
  have h3 : smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r x, O * t) =
      smoothingStrip (axis (κ (r', false))) (axis (κ (r', true))) (θ r' y, O * t') :=
    hinj (crossBox_subset_standardBall h1) (crossBox_subset_standardBall h2) heq
  have hOt : |O * t| ≤ 1 := by
    rw [abs_mul, hO, one_mul]
    exact abs_le.2 ht
  have hOt' : |O * t'| ≤ 1 := by
    rw [abs_mul, hO, one_mul]
    exact abs_le.2 ht'
  have hreg : ∀ (r : Fin 2) {y t : ℝ}, y ∈ Icc 0 (pieceLen k lam len κ (Sum.inr r)) →
      |O * t| ≤ 1 → smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r y, O * t) ∈
        smoothingRegion (axis (κ (r, false))) (axis (κ (r, true))) := by
    intro r y t hy ht
    have h : smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (θ r y, O * t) ∈
        smoothingRegion (axis (κ (r, false))) (axis (κ (r, true))) ∩ crossBox := by
      rw [← image_smoothingStrip (hκ r)]
      exact ⟨(θ r y, O * t), ⟨abs_le.1 (abs_speed_le hcut hθ r hy), abs_le.1 ht⟩, rfl⟩
    exact h.1
  by_cases hr : r = r'
  · subst hr
    obtain ⟨e1, e2⟩ := (hbox r).inj _ _ _ _ hOt hOt' h3
    exact ⟨sign_mul_cancel hO e2, rfl, (hθ r).strictMono.injective e1⟩
  · exfalso
    have hm := hreg r hx hOt
    have hm' := hreg r' hy hOt'
    rw [h3] at hm
    fin_cases r <;> fin_cases r'
    · exact hr rfl
    · exact Set.disjoint_left.1 hdisj hm hm'
    · exact Set.disjoint_left.1 hdisj hm' hm
    · exact hr rfl

/-- Two points of the pieces coincide only at mated ends. -/
theorem pieceMap_inj (hsys : IsBandSystem I b a) (hinj : InjOn φ standardBall)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hret : ∀ d d', π d = some d' → (κ.symm d').2 = !(κ.symm d).2)
    (hκ : ∀ r, κ (r, true) = κ (r, false) + 1 ∨ κ (r, true) = κ (r, false) + 3)
    (hdisj : Disjoint (smoothingRegion (axis (κ (0, false))) (axis (κ (0, true))))
      (smoothingRegion (axis (κ (1, false))) (axis (κ (1, true)))))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (p q : OldPiece k ⊕ Fin 2) (x y t t' : ℝ) (hx : x ∈ Icc 0 (pieceLen k lam len κ p))
    (hy : y ∈ Icc 0 (pieceLen k lam len κ q)) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (heq : pieceMap b a φ k τ ε e κ θ O p (x, t) = pieceMap b a φ k τ ε e κ θ O q (y, t')) :
    t = t' ∧ ((p = q ∧ x = y) ∨
      ∃ β γ, pieceMate k π κ (p, β) = some (q, γ) ∧
        x = endPos (pieceLen k lam len κ) (p, β) ∧ y = endPos (pieceLen k lam len κ) (q, γ)) := by
  have hbox := fun r => isBoxStrip_smoothingStrip (hκ r)
  rcases p with o₁ | r <;> rcases q with o₂ | r'
  · exact inj_old_old hsys hcut hO hret o₁ o₂ hx hy ht ht' heq
  · obtain ⟨h1, h2⟩ := inj_old_turn hinj hcut hO hbox hθ o₁ r' hx hy ht ht' heq
    exact ⟨h1, Or.inr h2⟩
  · obtain ⟨h1, β, γ, hm, hyβ, hxγ⟩ := inj_old_turn hinj hcut hO hbox hθ o₂ r hy hx ht' ht heq.symm
    exact ⟨h1.symm, Or.inr ⟨γ, β, pieceMate_symm hcut _ _ hm, hxγ, hyβ⟩⟩
  · obtain ⟨h1, rfl, h2⟩ := inj_turn_turn hinj hcut hO hκ hdisj hθ r r' hx hy ht ht' heq
    exact ⟨h1, Or.inl ⟨rfl, h2⟩⟩

/-! ### The boundary -/

/-- The boundary points of the pieces are the points of the ends without a mate. -/
theorem pieceMap_mem_boundary_iff (hsys : IsBandSystem I b a)
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p))
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hbox : ∀ r, IsBoxStrip (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (κ (r, false)) (κ (r, true)))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (p : OldPiece k ⊕ Fin 2) (x : ℝ) (hx : x ∈ Icc 0 (pieceLen k lam len κ p)) (t : ℝ)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    pieceMap b a φ k τ ε e κ θ O p (x, t) ∈ I.boundary W ↔
      ∃ β, pieceMate k π κ (p, β) = none ∧ x = endPos (pieceLen k lam len κ) (p, β) := by
  rcases p with (y | d) | r
  · have h1 := hsys.elim_mem_boundary_iff (s := 0 + 1 * x) (t := 1 * t)
      (old_mem_coreDom hcut (Sum.inl y) hx) (by rwa [one_mul])
    refine h1.trans ?_
    constructor
    · rintro ⟨j, hj, h01⟩
      have hj' : y.1 = Sum.inr j := hj
      rcases h01 with h | h
      · exact ⟨false, by simp [pieceMate, hj'], by change x = 0; linarith⟩
      · exact ⟨true, by simp [pieceMate, hj'], by change x = 1; linarith⟩
    · rintro ⟨β, hm, hxβ⟩
      have hnl : y.1.isRight := by
        by_contra hl
        have hl' : y.1.isLeft := by simpa using hl
        simp [pieceMate, hl'] at hm
      obtain ⟨j, hj⟩ := Sum.isRight_iff.1 hnl
      refine ⟨j, hj, ?_⟩
      cases β with
      | false =>
        left
        change x = 0 at hxβ
        linarith
      | true =>
        right
        change x = 1 at hxβ
        linarith
  · have hx' : x ∈ Icc 0 (len d) := hx
    have h1 := hsys.elim_mem_boundary_iff (s := τ d + ε d * x) (t := stripSign κ e O d * t)
      (old_mem_coreDom hcut (Sum.inr d) hx) (oldSign_mul_mem hcut hO (Sum.inr d) ht)
    refine h1.trans ?_
    constructor
    · rintro ⟨j, hj, h01⟩
      have hj' : k d = Sum.inr j := hj
      have hend : x = len d ∧ π d = none := by
        by_contra hcon
        have h2 := hcut.mem_interior d x (by linarith [hx'.1, hcut.lam_pos d]) hx'.2
          fun hxl hπ => hcon ⟨hxl, hπ⟩
        rw [hj', coreDom_inr, interior_Icc] at h2
        rcases h01 with h | h
        · exact absurd h h2.1.ne'
        · exact absurd h h2.2.ne
      exact ⟨true, by simp [pieceMate, hend.2], hend.1⟩
    · rintro ⟨β, hm, hxβ⟩
      cases β with
      | false => simp [pieceMate] at hm
      | true =>
        have hπ : π d = none := by simpa [pieceMate] using hm
        obtain ⟨j, hj, h01⟩ := hcut.terminal d hπ
        refine ⟨j, hj, ?_⟩
        have hxe : x = len d := hxβ
        rw [hxe]
        exact h01
  · constructor
    · intro hb
      exact absurd hb ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hint _ (crossBox_subset_standardBall (turn_mem_crossBox hcut hO hbox hθ r hx ht))))
    · rintro ⟨β, hm, -⟩
      simp [pieceMate] at hm

/-- Off the boundary the pieces extend smoothly beyond their long edges. -/
theorem pieceMap_exists_extension [FiniteDimensional ℝ E] [IsManifold I ∞ W]
    (hsys : IsBandSystem I b a) (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (p : OldPiece k ⊕ Fin 2) (x : ℝ) (hx : x ∈ Icc 0 (pieceLen k lam len κ p)) (t : ℝ)
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (hb : pieceMap b a φ k τ ε e κ θ O p (x, t) ∉ I.boundary W) :
    ∃ U ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ R' U ∧
        ∀ q ∈ U, |q.2| ≤ 1 → pieceMap b a φ k τ ε e κ θ O p q = R' q := by
  rcases p with o₁ | r
  · have hs := old_mem_coreDom hcut o₁ hx
    have hsys' := isBandSystem_old (κ := κ) hsys hcut hO o₁
    rw [pieceMap_inl] at hb
    have hnb := mt (hsys'.elim_mem_boundary_iff hs ht).2 hb
    have hint : oldStart k τ o₁ + oldDir k ε o₁ * x ∈
        interior (coreDom (n := n) (m := m) (oldBand k o₁)) := by
      generalize oldStart k τ o₁ + oldDir k ε o₁ * x = s at hs hnb ⊢
      generalize oldBand k o₁ = kk at hs hnb ⊢
      rcases kk with i | j
      · simp
      · rw [coreDom_inr] at hs
        rw [coreDom_inr, interior_Icc]
        exact ⟨lt_of_le_of_ne hs.1 fun h => hnb ⟨j, rfl, Or.inl h.symm⟩,
          lt_of_le_of_ne hs.2 fun h => hnb ⟨j, rfl, Or.inr h⟩⟩
    obtain ⟨U, hU, R', hR', hq⟩ := hsys'.exists_extension_window (oldBand k o₁)
      (oldStart k τ o₁) (oldDir_ne_zero hcut o₁) hint ht
    exact ⟨U, hU, R', hR', fun q hqU hq2 => (pieceMap_inl o₁ q).trans (hq q hqU hq2)⟩
  · exact ⟨univ, Filter.univ_mem, pieceMap b a φ k τ ε e κ θ O (Sum.inr r),
      (contMDiff_turn hφ hθ r).contMDiffOn, fun q _ _ => rfl⟩

/-- **The pieces of a smoothing form a system of pieces.** -/
theorem isPieceSystem_pieceMap [FiniteDimensional ℝ E] [IsManifold I ∞ W]
    (hsys : IsBandSystem I b a) (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p))
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hret : ∀ d d', π d = some d' → (κ.symm d').2 = !(κ.symm d).2)
    (hκ : ∀ r, κ (r, true) = κ (r, false) + 1 ∨ κ (r, true) = κ (r, false) + 3)
    (hdisj : Disjoint (smoothingRegion (axis (κ (0, false))) (axis (κ (0, true))))
      (smoothingRegion (axis (κ (1, false))) (axis (κ (1, true)))))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρ : ∀ d, ρ ≤ lam d / 2) (hρlen : ∀ d, ρ < len d) :
    IsPieceSystem I (pieceMap b a φ k τ ε e κ θ O) (pieceLen k lam len κ) (pieceMate k π κ) ρ where
  rho_pos := hρ0
  rho_lt := lt_pieceLen hcut hρ1 hρlen hρ
  mate_ne := pieceMate_ne hcut
  mate_symm := pieceMate_symm hcut
  contMDiffOn := contMDiffOn_pieceMap hsys hφ hcut hO hθ
  contMDiffOn_endChart := fun e₁ e₂ hm =>
    contMDiffOn_endChart hsys hφ hcut hO hθ hρ hρlen e₁ (by rw [hm]; exact Option.some_ne_none _)
  join := pieceMap_join hsys.1.2.1 hcut hO hret (fun r => isBoxStrip_smoothingStrip (hκ r)) hθ hρ
  injective_mfderivWithin := injective_mfderivWithin_pieceMap hsys hφ hder hcut hO
    (fun r => isBoxStrip_smoothingStrip (hκ r)) hθ
  inj := pieceMap_inj hsys hinj hcut hO hret hκ hdisj hθ
  mem_boundary_iff := pieceMap_mem_boundary_iff hsys hint hcut hO
    (fun r => isBoxStrip_smoothingStrip (hκ r)) hθ
  exists_extension := pieceMap_exists_extension hsys hφ hcut hO hθ

/-! ### The pieces sweep out the smoothed picture -/

/-- **The points of the pieces.**  For `0 ≤ c ≤ 1`, the points of the pieces with transverse
variable at most `c` are the points outside the box of the bands, with transverse variable at
most `c`, and the points of the two bands of the smoothing in the box, with transverse variable
at most `c`.  For `c = 1` these are all points of the pieces, for `c = 0` the points of their
middle lines. -/
theorem exists_pieceMap_eq_iff (hsys : IsBandSystem I b a)
    (hcut : IsPortStrips b a φ k τ ε lam len e π) (hO : |O| = 1)
    (hbox : ∀ r, IsBoxStrip (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))))
      (κ (r, false)) (κ (r, true)))
    (hθ : ∀ r, IsSpeedChange (θ r) (lam (κ (r, false))) (lam (κ (r, true))))
    {c : ℝ} (hc1 : c ≤ 1) (z : W) :
    (∃ p, ∃ x ∈ Icc 0 (pieceLen k lam len κ p), ∃ t ∈ Icc (-c) c,
        pieceMap b a φ k τ ε e κ θ O p (x, t) = z) ↔
      ((∃ x, ∃ s ∈ coreDom (n := n) (m := m) x, ∃ t ∈ Icc (-c) c, Sum.elim b a x (s, t) = z) ∧
        z ∉ φ '' crossBox) ∨
      ∃ r, ∃ T ∈ Icc (-(9 / 4) : ℝ) (9 / 4), ∃ u ∈ Icc (-c) c,
        φ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true))) (T, u)) = z := by
  have hsgn : ∀ {g t : ℝ}, |g| = 1 → t ∈ Icc (-c) c → g * t ∈ Icc (-c) c := by
    intro g t hg ht
    rw [mem_Icc, ← abs_le, abs_mul, hg, one_mul]
    exact abs_le.2 ht
  have hone : ∀ {t : ℝ}, t ∈ Icc (-c) c → t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsq : ∀ {g : ℝ} (t : ℝ), |g| = 1 → g * (g * t) = t := by
    intro g t hg
    rw [← mul_assoc, ← abs_mul_abs_self, hg, one_mul, one_mul]
  -- the points of the bands of the smoothing
  have hturn : ∀ (r : Fin 2) {y t : ℝ}, y ∈ Icc 0 (pieceLen k lam len κ (Sum.inr r)) →
      t ∈ Icc (-c) c → ∃ r', ∃ T ∈ Icc (-(9 / 4) : ℝ) (9 / 4), ∃ u ∈ Icc (-c) c,
        φ (smoothingStrip (axis (κ (r', false))) (axis (κ (r', true))) (T, u)) =
          pieceMap b a φ k τ ε e κ θ O (Sum.inr r) (y, t) :=
    fun r y t hy ht => ⟨r, θ r y, abs_le.1 (abs_speed_le hcut hθ r hy), O * t, hsgn hO ht, rfl⟩
  constructor
  · rintro ⟨(y | d) | r, x, hx, t, ht, rfl⟩
    · -- a band which misses the ball
      refine Or.inl ⟨⟨y.1, 0 + 1 * x, old_mem_coreDom hcut (Sum.inl y) hx, 1 * t,
        by rwa [one_mul], rfl⟩, fun hmem => ?_⟩
      exact hcut.spectator y.1 (0 + 1 * x) (1 * t) (old_mem_coreDom hcut (Sum.inl y) hx)
        (by rw [one_mul]; exact abs_le.2 (hone ht)) y.2
        (image_mono crossBox_subset_standardBall hmem)
    · -- a strip
      have hx' : x ∈ Icc 0 (len d) := hx
      have hg := abs_stripSign (κ := κ) hcut hO d
      rcases eq_or_lt_of_le hx'.1 with rfl | hx0
      · -- its beginning is an end of a band of the smoothing
        refine Or.inr ?_
        obtain ⟨r, β, rfl⟩ : ∃ r β, κ (r, β) = d := ⟨(κ.symm d).1, (κ.symm d).2, by simp⟩
        have hℓ : 0 ≤ pieceLen k lam len κ (Sum.inr r) := by
          have h2 := hcut.lam_pos (κ (r, false))
          have h3 := hcut.lam_pos (κ (r, true))
          change 0 ≤ 9 * (lam (κ (r, false)) + lam (κ (r, true))) / 4
          linarith
        have h0 : |(0 : ℝ)| ≤ lam (κ (r, β)) / 2 := by
          rw [abs_zero]
          linarith [hcut.lam_pos (κ (r, β))]
        have h1 := endChart_turn (len := len) hcut hO hbox hθ r β h0 (abs_le.2 (hone ht))
        rw [neg_zero] at h1
        cases β with
        | false =>
          have h2 : φ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true)))
              (θ r 0, O * t)) =
              pieceMap b a φ k τ ε e κ θ O (Sum.inl (Sum.inr (κ (r, false)))) (0, t) := h1
          exact ⟨r, θ r 0, abs_le.1 (abs_speed_le hcut hθ r ⟨le_rfl, hℓ⟩), O * t, hsgn hO ht, h2⟩
        | true =>
          have h2 : φ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true)))
              (θ r (pieceLen k lam len κ (Sum.inr r) - 0), O * t)) =
              pieceMap b a φ k τ ε e κ θ O (Sum.inl (Sum.inr (κ (r, true)))) (0, t) := h1
          have h3 : pieceLen k lam len κ (Sum.inr r) - 0 ∈
              Icc 0 (pieceLen k lam len κ (Sum.inr r)) := by
            rw [sub_zero]
            exact ⟨hℓ, le_rfl⟩
          exact ⟨r, θ r (pieceLen k lam len κ (Sum.inr r) - 0),
            abs_le.1 (abs_speed_le hcut hθ r h3), O * t, hsgn hO ht, h2⟩
      · exact Or.inl ⟨⟨k d, τ d + ε d * x, old_mem_coreDom hcut (Sum.inr d) hx,
          stripSign κ e O d * t, hsgn hg ht, rfl⟩,
          hcut.notMem_crossBox d x _ hx0 hx'.2 (abs_le.2 (hone (hsgn hg ht)))⟩
    · exact Or.inr (hturn r hx ht)
  · rintro (⟨⟨x, s, hs, t, ht, rfl⟩, hn⟩ | ⟨r, T, hT, u, hu, rfl⟩)
    · by_cases hx : ∃ d, k d = x
      · -- a band through the box: the point lies on a strip
        obtain ⟨d, ξ, hξ, hsm⟩ := hcut.cover x s t hs (abs_le.2 (hone ht)) hx hn
        have hg := abs_stripSign (κ := κ) hcut hO d
        have hdom := hcut.mem_coreDom d ξ (by linarith [hξ.1, hcut.lam_pos d]) hξ.2
        refine ⟨Sum.inl (Sum.inr d), ξ, ⟨hξ.1.le, hξ.2⟩, stripSign κ e O d * t, hsgn hg ht, ?_⟩
        change Sum.elim b a (k d) (τ d + ε d * ξ, stripSign κ e O d * (stripSign κ e O d * t)) = _
        rw [hsq t hg]
        exact ((hsys.elim_eq_iff hs hdom (hone ht) (hone ht)).2 ⟨hsm, rfl⟩).symm
      · -- a band which misses the ball
        push Not at hx
        rcases x with i | j
        · refine ⟨Sum.inl (Sum.inl ⟨Sum.inl i, hx⟩), Int.fract s,
            ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, t, ht, ?_⟩
          change b i (0 + 1 * Int.fract s, 1 * t) = b i (s, t)
          rw [zero_add, one_mul, one_mul, ← apply_add_int_of_periodic (hsys.1.2.1 i) (-⌊s⌋) s t]
          congr 2
          rw [Int.fract]
          push_cast
          ring
        · refine ⟨Sum.inl (Sum.inl ⟨Sum.inr j, hx⟩), s, hs, t, ht, ?_⟩
          change a j (0 + 1 * s, 1 * t) = a j (s, t)
          rw [zero_add, one_mul, one_mul]
    · -- a point of a band of the smoothing
      have hT' : T ∈ θ r '' Icc 0 (9 * (lam (κ (r, false)) + lam (κ (r, true))) / 4) := by
        rw [(hθ r).image_Icc (hcut.lam_pos _) (hcut.lam_pos _)]
        exact hT
      obtain ⟨y, hy, rfl⟩ := hT'
      refine ⟨Sum.inr r, y, hy, O * u, hsgn hO hu, ?_⟩
      change φ (smoothingStrip (axis (κ (r, false))) (axis (κ (r, true)))
        (θ r y, O * (O * u))) = _
      rw [hsq u hO]

end Pieces

end RelSmoothing

end Skein
