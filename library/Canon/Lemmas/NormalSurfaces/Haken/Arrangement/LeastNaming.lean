/-
Namings of least defect among those with a given number of named points.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Canonical
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Exchange
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandFlags
import Canon.Lemmas.NormalSurfaces.Haken.PartFlags

/-!
# Namings of least defect

The named pieces of any naming are those of a summand, with as many flags as the naming names
pieces, arcs or points.  An exchange may change the summand, so the least defect is taken among
the namings whose summands have as many flags as a given one.

## Main results

* `NormalSurfaces.Haken.Naming.IsSummand.card_names`: the flags of a summand are as many as the
  named ones.
* `NormalSurfaces.Haken.Naming.exists_isSummand`: every naming names a summand.
* `NormalSurfaces.Haken.exists_leastNaming`: a naming of least defect for a size of summands.
-/

open NormalSurface TetrahedralGluing StateCircles

namespace NormalSurfaces.Haken

variable {τ : Type}

/-- A tetrahedron with a face, a corner and a far corner in it. -/
abbrev FlagPlace (τ : Type) : Type :=
  {s : τ × FlagSeat // s.2.1 ≠ s.2.2.1 ∧ s.2.1 ≠ s.2.2.2 ∧ s.2.2.1 ≠ s.2.2.2}

variable {x y : τ × Fin 10 → ℕ}

/-- The place of a flag. -/
abbrev flagPlace (φ : CellFlag x) : FlagPlace τ :=
  ⟨(φ.tetrahedron, φ.seat), φ.face_ne_corner, φ.face_ne_far, φ.corner_ne_far⟩

/-- The named flags at one place are the named numbers of its stack. -/
theorem card_flagPlace_eq (m : CellFlag x → Bool) (s : FlagPlace τ) :
    Nat.card {φ : CellFlag x // flagPlace φ = s ∧ m φ = true} =
      Nat.count (fun i => cornerStack m s.1.1 s.2.1 s.2.2.1 s.2.2.2 i = true)
        (arcSum x (s.1.1, s.1.2.1) s.1.2.2.1) := by
  classical
  obtain ⟨⟨t, a, b, e⟩, hab, hae, hbe⟩ := s
  dsimp only
  rw [Nat.count_eq_card_filter_range, ← Nat.card_eq_finsetCard]
  let F : {i // i ∈ (Finset.range (arcSum x (t, a) b)).filter
      fun i => cornerStack m t hab hae hbe i = true} →
      {φ : CellFlag x // flagPlace φ = ⟨(t, a, b, e), hab, hae, hbe⟩ ∧ m φ = true} := fun i =>
    ⟨⟨t, a, b, e, i.1, hab, hae, hbe, Finset.mem_range.1 (Finset.mem_filter.1 i.2).1⟩, rfl,
      (cornerStack_eq m hab hae hbe _).symm.trans (Finset.mem_filter.1 i.2).2⟩
  refine (Nat.card_eq_of_bijective F
    ⟨fun i j h => Subtype.ext (congrArg (fun φ => φ.1.index) h), ?_⟩).symm
  rintro ⟨φ, hs, hm⟩
  obtain ⟨t', a', b', e', i, h₁, h₂, h₃, hi⟩ := φ
  simp only [flagPlace, CellFlag.seat, Subtype.mk.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, (cornerStack_eq m _ _ _ hi).trans hm⟩⟩,
    rfl⟩

/-- The named flags are counted place by place. -/
theorem card_named_eq_sum [Fintype τ] (m : CellFlag x → Bool) :
    Nat.card {φ : CellFlag x // m φ = true} = ∑ s : FlagPlace τ,
      Nat.count (fun i => cornerStack m s.1.1 s.2.1 s.2.2.1 s.2.2.2 i = true)
        (arcSum x (s.1.1, s.1.2.1) s.1.2.2.1) := by
  simp_rw [← card_flagPlace_eq]
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun φ => ⟨flagPlace φ.1, φ.1, rfl, φ.2⟩
      invFun := fun q => ⟨q.2.1, q.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨s, φ, rfl, h⟩
        rfl }

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- **A summand has as many flags as a naming of it names.** -/
theorem IsSummand.card_names [Finite τ] (hy : N.IsSummand y) (s : Fin 3) :
    Nat.card {φ : CellFlag x // N.names s φ = true} = Nat.card (CellFlag y) := by
  classical
  have := Fintype.ofFinite τ
  have hall : Nat.card (CellFlag y) = Nat.card {φ : CellFlag x // N.piece φ = true} := by
    rw [card_named_eq_sum,
      ← Nat.card_congr
        (Equiv.subtypeUnivEquiv (p := fun _ : CellFlag y => true = true) fun _ => rfl),
      card_named_eq_sum fun _ => true]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hy, Nat.count_iff_forall.2 fun i hi => cornerStack_eq _ p.2.1 p.2.2.1 p.2.2.2 hi]
  have harc : Nat.card {φ : CellFlag x // N.piece φ = true} =
      Nat.card {φ : CellFlag x // N.arc φ = true} := by
    rw [card_named_eq_sum, card_named_eq_sum]
    exact Finset.sum_congr rfl fun p _ => N.balance_corner ..
  have hpoint : Nat.card {φ : CellFlag x // N.arc φ = true} =
      Nat.card {φ : CellFlag x // N.point φ = true} := by
    let e : Equiv.Perm (FlagPlace τ) := Function.Involutive.toPerm
      (fun p => ⟨(p.1.1, p.1.2.1, p.1.2.2.2, p.1.2.2.1), p.2.2.1, p.2.1, p.2.2.2.symm⟩)
      fun _ => rfl
    let k : (CellFlag x → Bool) → FlagPlace τ → ℕ := fun m p =>
      Nat.count (fun i => cornerStack m p.1.1 p.2.1 p.2.2.1 p.2.2.2 i = true)
        (arcSum x (p.1.1, p.1.2.1) p.1.2.2.1)
    have hpair : ∀ p, k N.arc p + k N.arc (e p) = k N.point p + k N.point (e p) := fun p => by
      let o : OrientedEdge τ := ⟨(p.1.1, p.1.2.2), p.2.2.2⟩
      exact (count_edgeStack N.arc o p.1.2.1 p.2.1 p.2.2.1).symm.trans
        ((N.balance_edge o p.1.2.1 p.2.1 p.2.2.1).trans
          (count_edgeStack N.point o p.1.2.1 p.2.1 p.2.2.1))
    have h := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => hpair p
    simp only [Finset.sum_add_distrib, Equiv.sum_comp e (k N.arc), Equiv.sum_comp e (k N.point),
      k] at h
    rw [card_named_eq_sum, card_named_eq_sum]
    omega
  fin_cases s
  exacts [hall.symm, harc.symm.trans hall.symm, (hpoint.symm.trans harc.symm).trans hall.symm]

variable (N) in
/-- **Every naming names a summand**, that of its named pieces. -/
theorem exists_isSummand (hc : IsCompatible x) (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) :
    ∃ y ≤ x, N.IsSummand y ∧
      ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b) := by
  classical
  let R : Set (τ × Fin 10 × ℕ) := {p | ∃ φ : CellFlag x, φ.pieceOf hc = p ∧ N.piece φ = true}
  have hR : ∀ φ : CellFlag x, φ.pieceOf hc ∈ R ↔ N.piece φ = true := fun φ => by
    refine ⟨fun ⟨ψ, e, hψ⟩ => ?_, fun h => ⟨φ, rfl, h⟩⟩
    exact (circleSetoid_le (r := Setoid.ker N.piece) (fun χ => (N.piece_endFlip χ).symm)
      (fun χ => (N.piece_sideFlip χ).symm) (CellFlag.circle_of_pieceOf_eq hc hoct e)).symm.trans hψ
  have hy : N.IsSummand (piecePart x R) := fun t a b e hab hae hbe => by
    let s : FlagPlace τ := ⟨(t, a, b, e), hab, hae, hbe⟩
    refine (card_flagPlace_eq N.piece s).symm.trans (Eq.trans ?_
      ((card_flagPlace_eq (fun _ : CellFlag (piecePart x R) => true) s).trans
        (Nat.count_iff_forall.2 fun i hi => cornerStack_eq _ hab hae hbe hi)))
    refine Nat.card_congr (Equiv.trans
      { toFun := fun φ => ⟨⟨φ.1, (hR φ.1).2 φ.2.2⟩, φ.2.1⟩
        invFun := fun φ => ⟨φ.1.1, φ.2, (hR φ.1.1).1 φ.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      ((IsPieceSet.flagEquiv hc R).subtypeEquiv (p := fun φ => flagPlace φ.1 = s)
        (q := fun ψ => flagPlace ψ = s ∧ (fun _ => true) ψ = true) fun φ => ?_))
    rw [IsPieceSet.flagEquiv_apply]
    obtain ⟨h₁, h₂⟩ := partFlag_spec hc φ.1 φ.2
    have hplace : flagPlace (partFlag hc φ.1 φ.2) = flagPlace φ.1 := Subtype.ext (Prod.ext
      ((((partFlag hc φ.1 φ.2).pieceOf_spec (hc.mono piecePart_le)).1.symm.trans
        (congrArg Prod.fst h₁)).trans (φ.1.pieceOf_spec hc).1) h₂)
    rw [hplace]
    exact ⟨fun h => ⟨h, rfl⟩, And.left⟩
  refine ⟨piecePart x R, piecePart_le, hy, fun ⟨t, a⟩ b => ?_⟩
  by_cases hab : a = b
  · subst hab
    rw [g.vertexMap_self]
    have h0 : ∀ (u : τ) (c : Fin 4), arcSum (piecePart x R) (u, c) c = 0 := fun u c =>
      Finset.sum_eq_zero fun k _ => by
        rw [show arcNumber k c c = 0 from (by decide +kernel :
          ∀ (k : Fin 10) (c : Fin 4), arcNumber k c c = 0) k c, zero_mul]
    exact (h0 t a).trans (h0 _ _).symm
  obtain ⟨he₁, he₂⟩ := thirdCorner_ne a b
  set e := thirdCorner a b
  have hab' : (g.partner (t, a)).2 ≠ g.vertexMap (t, a) b :=
    g.vertexMap_self (t, a) ▸ (g.vertexMap (t, a)).injective.ne hab
  have hae' : (g.partner (t, a)).2 ≠ g.vertexMap (t, a) e :=
    g.vertexMap_self (t, a) ▸ (g.vertexMap (t, a)).injective.ne he₁.symm
  have hbe' : g.vertexMap (t, a) b ≠ g.vertexMap (t, a) e :=
    (g.vertexMap (t, a)).injective.ne he₂.symm
  rw [← hy t a b e hab he₁.symm he₂.symm,
    ← hy (g.partner (t, a)).1 (g.partner (t, a)).2 _ _ hab' hae' hbe', N.balance_corner,
    N.balance_corner, ← hx]
  refine count_congr fun i hi => ?_
  rw [cornerStack_eq _ _ _ _ hi, cornerStack_eq _ _ _ _ (hi.trans_eq (hx (t, a) b)),
    ← N.arc_sheetFlip]
  rfl

end Naming

/-- **A naming of least defect among those whose summands have as many flags as `y`.** -/
theorem exists_leastNaming [Finite τ] {g : TetrahedralGluing τ} (hrev : g.HasNoReversedEdge)
    (hc : IsCompatible x) (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
    (hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b)) (hle : y ≤ x) :
    ∃ (N : Naming g hx) (y' : τ × Fin 10 → ℕ), y' ≤ x ∧ N.IsSummand y' ∧
      (∀ f b, arcSum y' f b = arcSum y' (g.partner f) (g.vertexMap f b)) ∧
      Nat.card (CellFlag y') = Nat.card (CellFlag y) ∧
      ∀ (M : Naming g hx) (z : τ × Fin 10 → ℕ), M.IsSummand z →
        Nat.card (CellFlag z) = Nat.card (CellFlag y) → N.defect ≤ M.defect := by
  classical
  obtain ⟨N₀, h₀⟩ := exists_naming g hrev hc hoct hx hgy hle
  have hy₀ : N₀.IsSummand y := fun t a b e hab hae hbe => by
    rw [h₀]
    exact count_cornerStack_pieceName hc hle t hab hae hbe
  let P : ℕ → Prop := fun d => ∃ (M : Naming g hx) (z : τ × Fin 10 → ℕ),
    M.IsSummand z ∧ Nat.card (CellFlag z) = Nat.card (CellFlag y) ∧ M.defect = d
  have hP : ∃ d, P d := ⟨_, N₀, y, hy₀, rfl, rfl⟩
  obtain ⟨N, z, hz, hcard, hd⟩ := Nat.find_spec hP
  obtain ⟨y', hle', hy', hgy'⟩ := N.exists_isSummand hc hoct
  exact ⟨N, y', hle', hy', hgy', ((hy'.card_names 0).symm.trans (hz.card_names 0)).trans hcard,
    fun M w hw hwc => hd.trans_le (Nat.find_min' hP ⟨M, w, hw, hwc, rfl⟩)⟩

end NormalSurfaces.Haken
