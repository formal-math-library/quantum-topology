import Canon.Models.TangleStacking.StraightZone

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The piece of a flag over `[a, b]`, run through at constant speed. -/
def flagPiece (q : (I → ℝ × ℝ × ℝ) × Lab) (a b : I) : (I → ℝ × ℝ × ℝ) × Lab :=
  (fun v : I => q.1 (projIcc 0 1 zero_le_one ((1 - v) * a + v * b)), q.2)

/-- The flag `q` is, over `[a, b]`, a finite concatenation of pieces in `F`: a nondecreasing
sequence from `a`, constant `b` from the index `N` on, whose first `N` pieces lie in `F`. -/
def PiecesIn (F : Set ((I → ℝ × ℝ × ℝ) × Lab)) (q : (I → ℝ × ℝ × ℝ) × Lab) (a b : I) : Prop :=
  ∃ (N : ℕ) (u : ℕ → I), Monotone u ∧ u 0 = a ∧ (∀ k, N ≤ k → u k = b) ∧
    ∀ k < N, flagPiece q (u k) (u (k + 1)) ∈ F

/-- No piece is needed over a point. -/
theorem piecesIn_refl (F : Set ((I → ℝ × ℝ × ℝ) × Lab)) (q : (I → ℝ × ℝ × ℝ) × Lab) (a : I) :
    PiecesIn F q a a :=
  ⟨0, fun _ => a, fun _ _ _ => le_rfl, rfl, fun _ _ => rfl, fun _ hk => absurd hk (by omega)⟩

/-- More pieces allowed. -/
theorem PiecesIn.mono {F F' : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab}
    {a b : I} (h : PiecesIn F q a b) (hF : F ⊆ F') : PiecesIn F' q a b := by
  obtain ⟨N, u, hu, h0, h1, hp⟩ := h
  exact ⟨N, u, hu, h0, h1, fun k hk => hF (hp k hk)⟩

/-- Two concatenations join. -/
theorem PiecesIn.trans {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab}
    {a b c : I} (h₁ : PiecesIn F q a b) (h₂ : PiecesIn F q b c) : PiecesIn F q a c := by
  obtain ⟨N₁, u₁, hu₁, h₁0, h₁1, hp₁⟩ := h₁
  obtain ⟨N₂, u₂, hu₂, h₂0, h₂1, hp₂⟩ := h₂
  set u : ℕ → I := fun k => if k ≤ N₁ then u₁ k else u₂ (k - N₁) with hudef
  have hr : ∀ k, N₁ ≤ k → u k = u₂ (k - N₁) := fun k hk => by
    simp only [hudef]
    split_ifs with h
    · have : k = N₁ := le_antisymm h hk
      subst this
      rw [h₁1 _ le_rfl, Nat.sub_self, h₂0]
    · rfl
  have hl : ∀ k, k ≤ N₁ → u k = u₁ k := fun k hk => by simp only [hudef, if_pos hk]
  refine ⟨N₁ + N₂, u, fun i j hij => ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rcases le_total j N₁ with hj | hj
    · rw [hl i (hij.trans hj), hl j hj]
      exact hu₁ hij
    · rw [hr j hj]
      rcases le_total i N₁ with hi | hi
      · rw [hl i hi]
        calc u₁ i ≤ u₁ N₁ := hu₁ hi
          _ = u₂ 0 := by rw [h₁1 _ le_rfl, h₂0]
          _ ≤ u₂ (j - N₁) := hu₂ (Nat.zero_le _)
      · rw [hr i hi]
        exact hu₂ (by omega)
  · rw [hl 0 (Nat.zero_le _), h₁0]
  · rw [hr k (by omega)]
    exact h₂1 _ (by omega)
  · rcases lt_or_ge k N₁ with hk₁ | hk₁
    · rw [hl k hk₁.le, hl (k + 1) hk₁]
      exact hp₁ k hk₁
    · rw [hr k hk₁, hr (k + 1) (by omega), show k + 1 - N₁ = k - N₁ + 1 by omega]
      exact hp₂ _ (by omega)

/-- One piece. -/
theorem piecesIn_single {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab} {a b : I}
    (hab : a ≤ b) (h : flagPiece q a b ∈ F) : PiecesIn F q a b := by
  refine ⟨1, fun k => if k = 0 then a else b, fun i j hij => ?_, rfl, fun k hk => ?_,
    fun k hk => ?_⟩
  · simp only
    split_ifs <;> first | exact le_rfl | exact hab | omega
  · simp only
    rw [if_neg (by omega)]
  · have : k = 0 := by omega
    subst this
    simpa using h

/-- A point of `[a, b]` at the fraction `c`. -/
def affineI (a b c : I) (hab : a ≤ b) : I :=
  ⟨a + (b - a) * c, by
    have ha := a.2.1; have hb := b.2.2; have hc0 := c.2.1; have hc1 := c.2.2
    have hab' : (a : ℝ) ≤ b := hab
    constructor
    · nlinarith
    · nlinarith⟩

/-- A value of a convex combination of points of `[0, 1]` lies in `[0, 1]`. -/
theorem projIcc_combo (c d v : I) :
    ((projIcc 0 1 zero_le_one ((1 - v) * c + v * d) : I) : ℝ) = (1 - v) * c + v * d := by
  have hc0 := c.2.1; have hc1 := c.2.2; have hd0 := d.2.1; have hd1 := d.2.2
  have hv0 := v.2.1; have hv1 := v.2.2
  rw [projIcc_of_mem]
  constructor <;> nlinarith

/-- The pieces of a piece are pieces. -/
theorem flagPiece_flagPiece (q : (I → ℝ × ℝ × ℝ) × Lab) {a b : I} (hab : a ≤ b) (c d : I) :
    flagPiece (flagPiece q a b) c d = flagPiece q (affineI a b c hab) (affineI a b d hab) := by
  refine Prod.ext (funext fun v => ?_) rfl
  refine congrArg (fun z : ℝ => q.1 (projIcc 0 1 zero_le_one z)) ?_
  rw [projIcc_combo]
  show _ = (1 - (v : ℝ)) * ((a : ℝ) + (b - a) * c) + v * ((a : ℝ) + (b - a) * d)
  ring

/-- A piece that is a moved flag cut into pieces of `G` is cut into moved pieces of `G`. -/
theorem piecesIn_of_piece {G : Set ((I → ℝ × ℝ × ℝ) × Lab)} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {q q₀ : (I → ℝ × ℝ × ℝ) × Lab} {a b : I} (hab : a ≤ b)
    (hq : flagMap m q₀ = flagPiece q a b) (h₀ : PiecesIn G q₀ 0 1) :
    PiecesIn (flagMap m '' G) q a b := by
  obtain ⟨N, u, hu, h0, h1, hp⟩ := h₀
  refine ⟨N, fun k => affineI a b (u k) hab, fun i j hij => ?_, ?_, fun k hk => ?_,
    fun k hk => ⟨_, hp k hk, ?_⟩⟩
  · show (a : ℝ) + (b - a) * u i ≤ a + (b - a) * u j
    have : (u i : ℝ) ≤ u j := hu hij
    have hab' : (a : ℝ) ≤ b := hab
    nlinarith
  · apply Subtype.ext
    show (a : ℝ) + (b - a) * u 0 = a
    rw [h0]
    simp
  · apply Subtype.ext
    show (a : ℝ) + (b - a) * u k = b
    rw [h1 k hk]
    simp
  · rw [← flagPiece_flagPiece q hab, ← hq]
    rfl

/-- The clause of `IsAssembledFrom` gives a concatenation over `[0, 1]`. -/
theorem piecesIn_of_fin {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab} {n : ℕ}
    {u : Fin (n + 2) → I} (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last _) = 1)
    (hp : ∀ i : Fin (n + 1), flagPiece q (u i.castSucc) (u i.succ) ∈ F) : PiecesIn F q 0 1 := by
  refine ⟨n + 1, fun k => u ⟨min k (n + 1), by omega⟩, fun i j hij => hu ?_, ?_, fun k hk => ?_,
    fun k hk => ?_⟩
  · show min i (n + 1) ≤ min j (n + 1)
    omega
  · simp only [Nat.zero_min]
    exact h0
  · rw [← h1]
    exact congrArg u (Fin.ext (show min k (n + 1) = n + 1 by omega))
  · have e1 : (⟨min k (n + 1), by omega⟩ : Fin (n + 2)) = (⟨k, hk⟩ : Fin (n + 1)).castSucc := by
      ext
      simp only [Fin.val_castSucc]
      omega
    have e2 : (⟨min (k + 1) (n + 1), by omega⟩ : Fin (n + 2)) = (⟨k, hk⟩ : Fin (n + 1)).succ := by
      ext
      simp only [Fin.val_succ]
      omega
    simp only
    rw [e1, e2]
    exact hp _

/-- A concatenation over `[0, 1]` gives the clause of `IsAssembledFrom`. -/
theorem fin_of_piecesIn {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab}
    (h : PiecesIn F q 0 1) : ∃ (n : ℕ) (u : Fin (n + 2) → I), Monotone u ∧
      u 0 = 0 ∧ u (Fin.last _) = 1 ∧ ∀ i : Fin (n + 1),
        (fun v : I => q.1 (projIcc 0 1 zero_le_one ((1 - v) * u i.castSucc + v * u i.succ)),
          q.2) ∈ F := by
  obtain ⟨N, u, hu, h0, h1, hp⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    rcases N with _ | n
    · exfalso
      have := h1 0 le_rfl
      rw [h0] at this
      exact zero_ne_one (congrArg Subtype.val this)
    · exact ⟨n, rfl⟩
  refine ⟨n, fun i => u i, fun i j hij => hu hij, h0, h1 _ (by simp), fun i => ?_⟩
  exact hp i (by omega)

/-- Assembling is transitive: if `T` is assembled from the flags of `T₀` moved by `m` together
with `F`, and `T₀` is assembled from `G`, then `T` is assembled from `G` moved by `m` together
with `F`. -/
theorem IsAssembledFrom.trans_union {T T₀ : RibbonTangle Lab}
    {F G : Set ((I → ℝ × ℝ × ℝ) × Lab)} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT₀ : T₀.IsAssembledFrom G) (hT : T.IsAssembledFrom ((flagMap m '' ⋃ c, T₀.flagsOf c) ∪ F)) :
    T.IsAssembledFrom ((flagMap m '' G) ∪ F) := by
  refine ⟨fun q hq => hT.1 ?_, fun q hq => ?_⟩
  · rcases hq with ⟨q₀, hq₀, rfl⟩ | hq
    · exact Or.inl ⟨q₀, hT₀.1 hq₀, rfl⟩
    · exact Or.inr hq
  · obtain ⟨n, u, hu, h0, h1, hp⟩ := hT.2 q hq
    apply fin_of_piecesIn
    have key : ∀ k (hk : k ≤ n + 1), PiecesIn (flagMap m '' G ∪ F) q 0 (u ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from rfl, h0]
        exact piecesIn_refl _ _ _
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans ?_
        have hi := hp ⟨k, by omega⟩
        have hle : u ⟨k, by omega⟩ ≤ u ⟨k + 1, by omega⟩ := hu (by simp)
        rcases hi with ⟨q₀, hq₀, hq₀e⟩ | hiF
        · obtain ⟨n₀, u₀, hu₀, h₀0, h₀1, hp₀⟩ := hT₀.2 q₀ hq₀
          exact (piecesIn_of_piece hle hq₀e
            (piecesIn_of_fin hu₀ h₀0 h₀1 hp₀)).mono subset_union_left
        · exact piecesIn_single hle (Or.inr hiF)
    have := key (n + 1) le_rfl
    rwa [show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last _ from rfl, h1] at this

end TangleStacking
