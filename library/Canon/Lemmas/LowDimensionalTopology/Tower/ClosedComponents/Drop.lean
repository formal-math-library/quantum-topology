/-
Dropping the closed components of a preimage.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.RetractedSplit

/-!
# Dropping closed components

A split map of a surface is given, and insides of some closed components that are simply
connected in the complex.  The map by walks is changed inside them, homotopically and not on the
boundary, so that the other components alone lie over the marked surface, with one explicit bound.

## Main definitions

* `PatternedComplex.Pattern.dropBound`: the bound.

## Main results

* `PatternedComplex.Pattern.IsSplitMap.exists_drop`: dropping closed components.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

/-- The bound after the closed components are dropped, `E` bounding the sizes before. -/
def dropBound (Φ : ℕ → ℕ) (E : ℕ) : ℕ :=
  E ^ 8 * (Φ (E ^ 4) + 1)

variable {C : PatternedComplex} {P : C.Pattern} {V : Type*} {F : V → V → V → Prop}
  {X : V → V → Prop} {pos : V → V → Prop} {L A B : ℕ} {f : C.Vertex → V}
  {π : C.Vertex → C.Vertex → List V} {s : Point P.count → Bool} {r : Point P.count → V × V}
  {τ : Point P.count → List V}

/-- The bounds of the steps of the construction fit into `dropBound`. -/
theorem le_dropBound (Φ : ℕ → ℕ) (hmono : Monotone Φ) {n z L A B E : ℕ}
    (hE : n + z + L + A + B + 8 ≤ E) :
    2 * B + 3 + L * ((n + 2) ^ 2 + 2) ≤ dropBound Φ E ∧
    B + 2 + L * (2 * n + z + 1) ≤ dropBound Φ E ∧
    ∀ K, K = (5 * B + 5) * (2 * n + 1) + Φ (B * (2 * n + 1)) + 6 * B + 8 +
        2 * ((2 * n + 1) * A) + 6 * A →
      (2 * z + 3) * (3 * (n + 2) * (K + 6 * A) + 24 * A) + (4 * ((n + 2) * (n + 2)) + 8) * A +
          8 * B + 24 ≤ dropBound Φ E ∧
      L * ((n + 2) ^ 2 + 2) + (5 * (3 * B + 3) + 5) * ((n + 2) ^ 2 + 3) + 15 * B + 40 +
          2 * ((2 * z + 2) * (n * (K + 6 * A) + 5 * A) + 4 * ((n + 2) ^ 2 + 2) * A + 9 * A) ≤
        dropBound Φ E := by
  set G := Φ (E ^ 4) + 1 with hG
  have hn : n + 2 ≤ E := by omega
  have hA : A ≤ E := by omega
  have hB : B ≤ E := by omega
  have hL : L ≤ E := by omega
  have hz : z ≤ E := by omega
  have hE8 : 8 ≤ E := by omega
  have hG1 : 1 ≤ G := Nat.le_add_left 1 _
  have hEG : ∀ k, E ^ k ≤ E ^ k * G := fun k => Nat.le_mul_of_pos_right _ hG1
  have hP : ∀ {i k : ℕ}, i ≤ k → E ^ i * G ≤ E ^ k * G := fun hik =>
    Nat.mul_le_mul_right G (Nat.pow_le_pow_right (by omega) hik)
  -- a power to spare for every constant
  have hc : ∀ {c : ℕ} (k : ℕ), c ≤ 4096 → k ≤ 4 → c * (E ^ k * G) ≤ E ^ 8 * G := by
    intro c k hc hk
    have h4 : c ≤ E ^ 4 := hc.trans (by simpa using Nat.pow_le_pow_left hE8 4)
    calc c * (E ^ k * G) ≤ E ^ 4 * (E ^ 4 * G) := Nat.mul_le_mul h4 (hP hk)
      _ = E ^ 8 * G := by rw [← Nat.mul_assoc, ← pow_add]
  have hM : (n + 2) ^ 2 + 3 ≤ 2 * E ^ 2 := by
    have := Nat.pow_le_pow_left hn 2
    have : 3 ≤ E ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega) E)
    omega
  have hLM : L * ((n + 2) ^ 2 + 2) ≤ 2 * E ^ 3 := by
    calc L * ((n + 2) ^ 2 + 2) ≤ E * (2 * E ^ 2) := Nat.mul_le_mul hL (by omega)
      _ = 2 * E ^ 3 := by ring
  have h3 : E ≤ E ^ 3 := Nat.le_self_pow (by omega) E
  have e3 := hc (c := 1000) 3 (by omega) (by omega)
  have g3 := hEG 3
  refine ⟨?_, ?_, fun K hK => ?_⟩
  · show _ ≤ E ^ 8 * G
    omega
  · show _ ≤ E ^ 8 * G
    have : L * (2 * n + z + 1) ≤ 3 * E ^ 2 := by
      calc L * (2 * n + z + 1) ≤ E * (3 * E) := Nat.mul_le_mul hL (by omega)
        _ = 3 * E ^ 2 := by ring
    have := Nat.pow_le_pow_right (show 1 ≤ E by omega) (show 2 ≤ 3 by omega)
    omega
  -- the filling of one square
  have hphi : Φ (B * (2 * n + 1)) + 1 ≤ G := by
    have : B * (2 * n + 1) ≤ E ^ 4 := by
      calc B * (2 * n + 1) ≤ E * (2 * E) := Nat.mul_le_mul hB (by omega)
        _ ≤ E * (E * E) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right E (by omega))
        _ = E ^ 3 := by ring
        _ ≤ E ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have := hmono this
    omega
  have hK' : K + 6 * A ≤ 30 * (E ^ 2 * G) := by
    have k₁ : (5 * B + 5) * (2 * n + 1) ≤ 10 * E ^ 2 := by
      calc (5 * B + 5) * (2 * n + 1) ≤ (5 * E) * (2 * E) := Nat.mul_le_mul (by omega) (by omega)
        _ = 10 * E ^ 2 := by ring
    have k₂ : 2 * ((2 * n + 1) * A) ≤ 4 * E ^ 2 := by
      calc 2 * ((2 * n + 1) * A) ≤ 2 * ((2 * E) * E) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) hA)
        _ = 4 * E ^ 2 := by ring
    have k₃ : 8 * E ≤ E ^ 2 := by
      calc 8 * E ≤ E * E := Nat.mul_le_mul_right E hE8
        _ = E ^ 2 := by ring
    have k₄ : G ≤ E ^ 2 * G := Nat.le_mul_of_pos_left G (pow_pos (by omega) 2)
    have k₅ := hEG 2
    omega
  have hE2 : E ≤ E ^ 3 * G := h3.trans g3
  constructor
  · show _ ≤ E ^ 8 * G
    have k₁ : 3 * (n + 2) * (K + 6 * A) + 24 * A ≤ 114 * (E ^ 3 * G) := by
      have : 3 * (n + 2) * (K + 6 * A) ≤ 90 * (E ^ 3 * G) := by
        calc 3 * (n + 2) * (K + 6 * A) ≤ 3 * E * (30 * (E ^ 2 * G)) :=
              Nat.mul_le_mul (by omega) hK'
          _ = 90 * (E ^ 3 * G) := by ring
      omega
    have k₂ : (2 * z + 3) * (3 * (n + 2) * (K + 6 * A) + 24 * A) ≤ 342 * (E ^ 4 * G) := by
      calc _ ≤ (3 * E) * (114 * (E ^ 3 * G)) := Nat.mul_le_mul (by omega) k₁
        _ = 342 * (E ^ 4 * G) := by ring
    have k₃ : (4 * ((n + 2) * (n + 2)) + 8) * A ≤ 8 * E ^ 3 := by
      calc _ ≤ (4 * (2 * E ^ 2)) * E := Nat.mul_le_mul (by rw [← sq]; omega) hA
        _ = 8 * E ^ 3 := by ring
    have := hP (show 3 ≤ 4 by omega)
    have := hc (c := 400) 4 (by omega) le_rfl
    omega
  · show _ ≤ E ^ 8 * G
    have k₁ : (5 * (3 * B + 3) + 5) * ((n + 2) ^ 2 + 3) ≤ 70 * E ^ 3 := by
      calc _ ≤ (35 * E) * (2 * E ^ 2) := Nat.mul_le_mul (by omega) hM
        _ = 70 * E ^ 3 := by ring
    have k₂ : (2 * z + 2) * (n * (K + 6 * A) + 5 * A) ≤ 105 * (E ^ 4 * G) := by
      have : n * (K + 6 * A) + 5 * A ≤ 35 * (E ^ 3 * G) := by
        have : n * (K + 6 * A) ≤ 30 * (E ^ 3 * G) := by
          calc n * (K + 6 * A) ≤ E * (30 * (E ^ 2 * G)) := Nat.mul_le_mul (by omega) hK'
            _ = 30 * (E ^ 3 * G) := by ring
        omega
      calc _ ≤ (3 * E) * (35 * (E ^ 3 * G)) := Nat.mul_le_mul (by omega) this
        _ = 105 * (E ^ 4 * G) := by ring
    have k₃ : 4 * ((n + 2) ^ 2 + 2) * A ≤ 8 * E ^ 3 := by
      calc _ ≤ (4 * (2 * E ^ 2)) * E := Nat.mul_le_mul (by omega) hA
        _ = 8 * E ^ 3 := by ring
    have := hP (show 3 ≤ 4 by omega)
    have := hc (c := 500) 4 (by omega) le_rfl
    omega

/-- **Closed components with simply connected insides are dropped.**  The other components lie
over a map by walks that is homotopic to the first one and equal to it on the boundary. -/
theorem IsSplitMap.exists_drop (h : IsSplitMap F X pos f π B s r τ) (hC : C.IsTriangular)
    (hs : P.IsCoorientation s) (hne : ∀ p, (P.arc p).1 ≠ p.1) {In : P.SplitNode → Prop}
    (hIn : P.IsInside s In) (hπ : IsWalkMap C.CellFill F L A f π)
    (hrev : ∀ a b, π b a = (π a b).reverse)
    (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) (hrefl : ∀ a, F a a a)
    {Φ : ℕ → ℕ} (hmono : Monotone Φ)
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {l r l' r' : List V}, SlideWalk F X p q k l r →
      SlideWalk F X p q k' l' r' → (∃ i, MovesWithin F i r r') →
      MovesWithin (offFaces F X) (Φ (k + k')) l l') :
    ∃ (hk : P.IsPartition fun p => ¬ P.IsDropped In p) (f' : C.Vertex → V)
      (π' : C.Vertex → C.Vertex → List V) (θ : C.Vertex → List V)
      (τ' : Point (part hk).count → List V),
      (part hk).IsRelativeSplitMap F X pos f π
        (dropBound Φ (Fintype.card (Point P.count) + C.size + L + A + B + 8)) f' π' θ
        (s ∘ oldPoint fun p => ¬ P.IsDropped In p) (r ∘ oldPoint fun p => ¬ P.IsDropped In p)
        τ' := by
  set n := Fintype.card (Point P.count) with hn
  set K₀ := (5 * B + 5) * (2 * n + 1) + Φ (B * (2 * n + 1)) + 6 * B + 8 +
    2 * ((2 * n + 1) * A) with hK₀
  obtain ⟨b₁, b₂, b₃⟩ := le_dropBound Φ hmono (n := n) (z := C.size) (L := L) (A := A) (B := B)
    (E := n + C.size + L + A + B + 8) le_rfl
  obtain ⟨b₃, b₄⟩ := b₃ (K₀ + 6 * A) rfl
  have hsurf : ∀ (l l' : List (Point P.count)) (p q : Point P.count), P.IsDropped In p →
      l.head? = some p → l.getLast? = some q → l.IsChain P.SurfaceStep →
      l'.head? = some p → l'.getLast? = some q → l'.IsChain P.SurfaceStep →
      l.length + l'.length ≤ 2 * n + 1 →
      IsNear F f π K₀ (l.map pointVertex) (l'.map pointVertex) := by
    intro l l' p q hp h₀ h₁ h₂ h₀' h₁' h₂' hlen
    refine (h.near_surface hIn hπ hX hedge hmono hfill hp h₀ h₁ h₂ h₀' h₁' h₂').mono ?_
    have := Nat.mul_le_mul_left (5 * B + 5) hlen
    have := hmono (Nat.mul_le_mul_left B hlen)
    have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right A (show l'.length ≤ 2 * n + 1 by omega))
    omega
  have hsq : ∀ p q b, P.SurfaceStep p q →
      IsNear F f π (K₀ + 6 * A)
        ((jump P s In p b).map P.nodeVertex ++ [retract P s In (.inl (q, !b))])
        ([retract P s In (.inl (p, b))] ++ (jump P s In q b).map P.nodeVertex) :=
    fun p q b e => hIn.near_square hπ hrev hX.face_rev hsurf e b
  refine ⟨hIn.isPartition, retractValue P f s r In, retractWalk P f π s r τ In,
    retractTrack P f π s r τ In, fun q =>
      dropTrack P f π s r τ In (oldPoint (fun p => ¬ P.IsDropped In p) q),
    { toIsSplitMap := (h.retract_part hIn hπ hrev hX hedge hrefl hC hs hne hsq).mono b₄
      walkMap := ?_
      reverse := retractWalk_swap hπ hrev
      track_base := fun a => (h.isTrack_retractTrack hIn hπ hX hedge hrefl a).mono b₂
      homotopic := fun a b e => h.moves_homotopic hIn hπ hrev hX hedge hC e
      boundary := fun d hd => hIn.retract_boundary hπ hrev hC hd }⟩
  have hw := h.isWalkMap_retract hIn hπ hX hedge hrefl hC (fun a b c e =>
    hIn.near_face hπ hrev hX.face_rev hsq hs hC hne (N := n + 2) le_rfl e)
  exact ⟨hw.self, hw.ends, fun a b e => ⟨(hw.walk a b e).1, (hw.walk a b e).2.trans
      (Nat.succ_le_succ b₁)⟩,
    fun a b c e => (hw.face a b c e).mono b₃⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
