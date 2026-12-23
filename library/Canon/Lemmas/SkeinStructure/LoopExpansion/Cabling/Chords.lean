import Canon.Lemmas.Jacobi.Cabling.ChordBridge
import Canon.Lemmas.StrandChord.RawFourTerm
import Canon.Lemmas.StrandChord.Lifts
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.StrandTangle

/-!
# Chord diagrams on strands as Jacobi diagrams on strands

A chord diagram on strands is a Jacobi diagram without vertices, its end points listed from the
top of each strand. Four-term relations follow from STU, so this gives a linear map out of the
algebra of chord diagrams.

## Main definitions and results

* `SkeinStructure.LoopExpansion.chordTangleClass`: the class of a raw set of chords.
* `SkeinStructure.LoopExpansion.chordTangleClass_eq`: it may be computed with any labels.
* `SkeinStructure.LoopExpansion.strandClass`: the linear map on the algebra of chord diagrams.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi StrandChord

variable (k : Type*) [CommRing k] {ι : Type} [DecidableEq ι] (κ : ι → SiteKind)

/-- A valid raw set of chords is a chord set. -/
theorem isChordSet_of_isValid {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    ChordDiagram.IsChordSet T :=
  ⟨hT.1, fun _ hc _ hc' _ hx hx' => hT.eq_of_mem hc hc' hx hx'⟩

/-- The class of the diagram of a raw set of chords, read from the top of each strand; zero for a
set that is not valid. -/
def chordTangleClass (T : Finset (Sym2 (ι × ℕ))) : TangleSpace k κ :=
  if hT : Raw.IsValid T then
    TangleSpace.of k κ (strandTangle (ChordDiagram.partner T)
      (isChordSet_of_isValid hT).partner_involutive (isChordSet_of_isValid hT).partner_ne
      Subtype.val Subtype.val_injective)
  else 0

variable {k κ}

/-- In a chord set the other end is the only one. -/
theorem partner_eq_of_mk_mem {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    {z z' : {z // z ∈ ChordDiagram.chordPoints T}} (h : s(z.1, z'.1) ∈ T) :
    ChordDiagram.partner T z = z' := by
  have hz := ChordDiagram.mk_partner_mem T z
  have e := hT.eq_of_mem hz h (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  exact Subtype.ext (Sym2.congr_right.1 e)

/-- The class of a raw set of chords computed with any labels of its end points. -/
theorem chordTangleClass_eq {L : Type} [Fintype L] [DecidableEq L] {τ : L → L}
    {hτ : Function.Involutive τ} {hτ' : ∀ x, τ x ≠ x} {pos : L → ι × ℕ}
    {hpos : Function.Injective pos} {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T)
    (hchord : ∀ a, s(pos a, pos (τ a)) ∈ T) (hsurj : ∀ z ∈ Raw.points T, ∃ a, pos a = z) :
    chordTangleClass k κ T = TangleSpace.of k κ (strandTangle τ hτ hτ' pos hpos) := by
  have hmem : ∀ a, pos a ∈ ChordDiagram.chordPoints T := fun a =>
    ChordDiagram.mem_chordPoints.2 ⟨_, hchord a, Sym2.mem_mk_left _ _⟩
  let g : L ≃ {z // z ∈ ChordDiagram.chordPoints T} :=
    Equiv.ofBijective (fun a => ⟨pos a, hmem a⟩)
      ⟨fun a b h => hpos (congrArg Subtype.val h), fun z => by
        obtain ⟨a, ha⟩ := hsurj z.1 z.2
        exact ⟨a, Subtype.ext ha⟩⟩
  rw [chordTangleClass, dif_pos hT]
  exact (of_strandTangle_congr k κ g (fun a => partner_eq_of_mk_mem hT (hchord a))
    (fun _ => rfl) fun _ _ _ h => h).symm

/-- Renumbering the heights of a raw set of chords does not change its class. -/
theorem chordTangleClass_ofRaw {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) :
    chordTangleClass k κ (Diagram.ofRaw T).chords = chordTangleClass k κ T := by
  set P := Raw.points T with hP
  have hinj : Function.Injective
      fun z : {z // z ∈ ChordDiagram.chordPoints T} => Raw.rank P z.1 := fun a b h =>
    Subtype.ext (Raw.rank_injOn P a.2 b.2 h)
  have hT' : (Diagram.ofRaw T).chords = T.image (Sym2.map (Raw.rank P)) :=
    Diagram.chords_ofRaw_of_isValid hT
  rw [chordTangleClass_eq (Diagram.isValid_chords _)
    (L := {z // z ∈ ChordDiagram.chordPoints T}) (τ := ChordDiagram.partner T)
    (pos := fun z => Raw.rank P z.1) (hpos := hinj)
    (hτ := (isChordSet_of_isValid hT).partner_involutive)
    (hτ' := (isChordSet_of_isValid hT).partner_ne) (fun a => ?_) (fun z hz => ?_),
    chordTangleClass, dif_pos hT]
  · refine Eq.symm (of_strandTangle_congr k κ (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) ?_)
    intro a b h1 h2
    exact Raw.rank_lt_rank b.2 h1.symm h2
  · rw [hT']
    exact Finset.mem_image.2 ⟨_, ChordDiagram.mk_partner_mem T a, Sym2.map_mk _ _ _⟩
  · rw [hT', Raw.points_image] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨⟨y, hy⟩, rfl⟩

variable (k κ)

/-- The class of a chord diagram on strands. -/
def diagramClass (D : Diagram ι) : TangleSpace k κ :=
  chordTangleClass k κ D.chords

variable {k κ}

/-- The classes of the four diagrams of a four-term quadruple. -/
theorem diagramClass_fourTerm (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (T : Fin 4 → Diagram ι) (hT : Diagram.IsFourTermQuad T) :
    diagramClass k κ (T 0) + diagramClass k κ (T 2) =
      diagramClass k κ (T 1) + diagramClass k κ (T 3) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ ChordDiagram.chordPoints S :=
    ChordDiagram.mem_chordPoints.2 ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ ChordDiagram.chordPoints S :=
    ChordDiagram.mem_chordPoints.2 ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  let L := Bool ⊕ {z // z ∈ ChordDiagram.chordPoints S}
  let τ : L → L := Sum.map (fun b => !b) (ChordDiagram.partner S)
  let base : L → ι × ℕ := Sum.elim (fun _ => X) Subtype.val
  have hτ : Function.Involutive τ := by
    rintro (b | z)
    · simp [τ]
    · exact congrArg Sum.inr ((isChordSet_of_isValid hS).partner_involutive z)
  have hτ' : ∀ a, τ a ≠ a := by
    rintro (b | z)
    · exact fun h => Bool.not_ne_self b (Sum.inl_injective h)
    · exact fun h => (isChordSet_of_isValid hS).partner_ne z (Sum.inr_injective h)
  have hbase : ∀ a b : L, a ≠ Sum.inl true → b ≠ Sum.inl true → base a = base b → a = b := by
    rintro ((_ | _) | a) ((_ | _) | b) ha hb h
    all_goals first
      | rfl
      | exact absurd rfl ha
      | exact absurd rfl hb
      | exact congrArg Sum.inr (Subtype.ext h)
      | (have := hmod _ b.2; rw [show b.1 = X from h.symm] at this; omega)
      | (have := hmod _ a.2; rw [show a.1 = X from h] at this; omega)
  have heven : ∀ a : L, a ≠ Sum.inl true → (base a).2 % 2 = 0 := by
    rintro ((_ | _) | a) ha
    · show X.2 % 2 = 0
      omega
    · exact absurd rfl ha
    · have := hmod _ a.2
      show a.1.2 % 2 = 0
      omega
  have key : ∀ (Y : ι × ℕ) (hY : Y.2 % 4 = 1 ∨ Y.2 % 4 = 3)
      (hp : Function.Injective (Function.update base (Sum.inl true) Y)),
      diagramClass k κ (Diagram.ofRaw (insert s(X, Y) S)) =
        TangleSpace.of k κ (strandTangle τ hτ hτ' _ hp) := by
    intro Y hY hp
    have hv := Diagram.isValid_insert_of_mod hS hmod hX hY
    have u : ∀ z, Function.update base (Sum.inl true) Y (Sum.inr z) = z.1 := fun z =>
      Function.update_of_ne Sum.inr_ne_inl _ _
    have u₀ : Function.update base (Sum.inl true) Y (Sum.inl false) = X :=
      Function.update_of_ne (fun h => Bool.false_ne_true (Sum.inl_injective h)) _ _
    rw [diagramClass, chordTangleClass_ofRaw hv]
    refine chordTangleClass_eq hv ?_ fun z hz => ?_
    · rintro ((_ | _) | z) <;> rw [Finset.mem_insert]
      · exact Or.inl (by simp [τ, u₀])
      · exact Or.inl (by simp [τ, u₀, Sym2.eq_swap])
      · exact Or.inr (by
          show s(_, Function.update base (Sum.inl true) Y (Sum.inr _)) ∈ S
          rw [u, u]
          exact ChordDiagram.mk_partner_mem S z)
    · rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rcases hz with (rfl | rfl) | hz
      · exact ⟨_, u₀⟩
      · exact ⟨_, Function.update_self _ _ _⟩
      · exact ⟨_, u ⟨z, hz⟩⟩
  have hinj : ∀ {Y : ι × ℕ}, Y.2 % 2 = 1 →
      Function.Injective (Function.update base (Sum.inl true) Y) := injective_update hbase heven
  have hFT := of_strandTangle_fourTerm (k := k) (τ := τ) (hτ := hτ) (hτ' := hτ') hκ hbase heven
    (x₁ := Sum.inr ⟨P, hP⟩) (x₂ := Sum.inr ⟨Q, hQ⟩) Sum.inl_ne_inr Sum.inl_ne_inr
    (congrArg Sum.inr (partner_eq_of_mk_mem hS hPQ)) (show 1 ≤ P.2 by omega)
    (show 1 ≤ Q.2 by omega) (hp₁ := hinj (show (P.2 + 1) % 2 = 1 by omega))
    (hn₁ := hinj (show (P.2 - 1) % 2 = 1 by omega))
    (hp₂ := hinj (show (Q.2 + 1) % 2 = 1 by omega))
    (hn₂ := hinj (show (Q.2 - 1) % 2 = 1 by omega))
  have e : ∀ (R : ι × ℕ), R.2 % 4 = 2 →
      (R.2 + 1) % 4 = 3 ∧ (R.2 - 1) % 4 = 1 := fun R hR => by omega
  exact (congrArg₂ (· + ·) (key (P.1, P.2 - 1) (Or.inl (e P hPm).2) _)
    (key (Q.1, Q.2 - 1) (Or.inl (e Q hQm).2) _)).trans (hFT.trans
      (congrArg₂ (· + ·) (key (P.1, P.2 + 1) (Or.inr (e P hPm).1) _)
        (key (Q.1, Q.2 + 1) (Or.inr (e Q hQm).1) _)).symm)

variable (k κ)

/-- The linear map from chord diagrams on strands to Jacobi diagrams on them. -/
def strandClass (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle) :
    ChordAlgebra k ι →ₗ[k] TangleSpace k κ :=
  ChordAlgebra.liftLinear k (diagramClass k κ) (diagramClass_fourTerm hκ)

/-- The value of the class on a chord diagram. -/
@[simp]
theorem strandClass_of (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (D : Diagram ι) : strandClass k κ hκ (ChordAlgebra.of k ι D) = diagramClass k κ D :=
  ChordAlgebra.liftLinear_of k _ _ D

end SkeinStructure.LoopExpansion
