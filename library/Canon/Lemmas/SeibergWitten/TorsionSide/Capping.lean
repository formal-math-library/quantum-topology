/-
Cappings of pieces by fillings up to closed manifolds.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Expansion
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem

/-!
# Cappings

A capping of a piece fills its ends one after another up to a closed piece.  It has a map on
homology to the closed piece and a factor, the product of the signed shifted cores less one of
its fillings.  Only closed manifolds have to be stretched: a rule for all pieces follows from the
rules for their cappings.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison.Capping`: the cappings, with `closed`, `incl` and
  `factor`.

## Main results

* `SeibergWitten.TorsionSide.Comparison.exists_capping`: cappings along admissible classes.
* `SeibergWitten.TorsionSide.TorusManifold.IsAdmissible.exists_isOpenCone`: the admissible
  segments from an admissible class fill an open cone.
-/

open GroupRing AddMonoidAlgebra SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A filling removes one end. -/
theorem numEnds_succ_of_fill {E M : TorusManifold} (f : TorusFilling E M) :
    M.numEnds + 1 = E.numEnds := by
  classical
  have h : Fintype.card {i // i ≠ f.slot} = M.numEnds := by
    simpa using Fintype.card_congr f.endEquiv
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at h
  have := f.slot.isLt
  omega

/-- An admissible class is joined by admissible segments to the classes of an open cone. -/
theorem TorusManifold.IsAdmissible.exists_isOpenCone {P : TorusManifold} {α : P.H →+ ℤ}
    (h : P.IsAdmissible α) :
    ∃ U : Set (P.H →+ ℤ), IsOpenCone U ∧ α ∈ U ∧
      ∀ φ ∈ U, ∀ m n : ℕ, m ≠ 0 ∨ n ≠ 0 → P.IsAdmissible (m • α + n • φ) := by
  have hsign : ∀ {g : P.H}, α g ≠ 0 → 0 < α g ∨ 0 < α (-g) := fun {g} hg => by
    rcases hg.lt_or_gt with hlt | hgt
    · exact Or.inr (by rw [map_neg]; linarith)
    · exact Or.inl hgt
  obtain ⟨g₀, hg₀⟩ : ∃ g, 0 < α g := by
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 h.1
    exact (hsign hg).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hc : ∀ i, ∃ c : integralH1 Torus, 0 < α (P.classMap (integralH1.map (P.torus i) c)) :=
    fun i => by
      obtain ⟨c, hc⟩ := h.2 i
      rcases hsign hc with h | h
      · exact ⟨c, h⟩
      · exact ⟨-c, by simpa only [map_neg] using h⟩
  choose c hc using hc
  let g : Option (Fin P.numEnds) → P.H := fun i =>
    i.elim g₀ fun i => P.classMap (integralH1.map (P.torus i) (c i))
  have hα : ∀ i, 0 < α (g i) := fun i => by
    cases i
    · exact hg₀
    · exact hc _
  refine ⟨{φ | ∀ i, 0 < φ (g i)}, isOpenCone_setOf_forall_pos g, hα, fun φ hφ m n hmn => ?_⟩
  have hpos : ∀ i, 0 < (m • α + n • φ) (g i) := fun i => by
    have h1 : (0 : ℤ) < m ∨ (0 : ℤ) < n := by
      rcases hmn with h | h
      · exact Or.inl (by exact_mod_cast Nat.pos_of_ne_zero h)
      · exact Or.inr (by exact_mod_cast Nat.pos_of_ne_zero h)
    simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    rcases h1 with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 (hα i))
        (mul_nonneg (Int.natCast_nonneg n) (hφ i).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (Int.natCast_nonneg m) (hα i).le)
        (mul_pos h1 (hφ i))
  exact ⟨fun h0 => absurd (hpos none) (by simp [h0]), fun i => ⟨c i, (hpos (some i)).ne'⟩⟩

namespace Comparison

variable {K : Comparison}

/-- **A capping** of a piece: fillings of its ends, one after another, up to a closed piece. -/
inductive Capping : K.Piece → Type 1
  /-- A closed piece is capped. -/
  | nil {M : K.Piece} (h : M.manifold.numEnds = 0) : Capping M
  /-- A filling followed by a capping of the filled piece. -/
  | cons {E M : K.Piece} (f : K.Fill E M) (c : Capping M) : Capping E

namespace Capping

/-- The closed piece of a capping. -/
def closed : ∀ {E : K.Piece}, Capping E → K.Piece
  | E, nil _ => E
  | _, cons _ c => closed c

/-- The map on homology of a capping. -/
def incl : ∀ {E : K.Piece} (c : Capping E), E.manifold.H →+ (closed c).manifold.H
  | E, nil _ => AddMonoidHom.id E.manifold.H
  | _, cons f c => (incl c).comp f.filling.inclH

/-- The factor of a capping: the product of those of its fillings. -/
def factor : ∀ {E : K.Piece} (c : Capping E), AddMonoidAlgebra ℤ (closed c).manifold.H
  | _, nil _ => 1
  | _, cons f c => mapDomain (incl c)
      (single f.shift (f.sign : ℤ) * (single f.filling.core 1 - 1)) * factor c

/-- Its piece has no ends. -/
theorem numEnds_closed : ∀ {E : K.Piece} (c : Capping E), (closed c).manifold.numEnds = 0
  | _, nil h => h
  | _, cons _ c => numEnds_closed c

/-- A class which is admissible on the capped piece is admissible on the closed one. -/
theorem isAdmissible_closed {E : K.Piece} (c : Capping E) {β : c.closed.manifold.H →+ ℤ}
    (h : E.manifold.IsAdmissible (β.comp c.incl)) : c.closed.manifold.IsAdmissible β :=
  TorusManifold.isAdmissible_of_numEnds_eq_zero _ c.numEnds_closed fun h0 =>
    h.1 (by rw [h0, AddMonoidHom.zero_comp])

end Capping

/-- **Cappings exist along every admissible class** when admissible classes of pieces with ends
extend over fillings with cores of non-zero level. -/
theorem exists_capping
    (hfill : ∀ (P : K.Piece) (α : P.manifold.H →+ ℤ), P.manifold.IsAdmissible α →
      0 < P.manifold.numEnds → ∃ (M : K.Piece) (f : K.Fill P M) (β : M.manifold.H →+ ℤ),
        β.comp f.filling.inclH = α ∧ β f.filling.core ≠ 0)
    (P : K.Piece) (α : P.manifold.H →+ ℤ) (hα : P.manifold.IsAdmissible α) :
    ∃ (c : Capping P) (β : c.closed.manifold.H →+ ℤ), β.comp c.incl = α := by
  suffices key : ∀ (m : ℕ) (Q : K.Piece), Q.manifold.numEnds = m →
      ∀ α : Q.manifold.H →+ ℤ, Q.manifold.IsAdmissible α →
        ∃ (c : Capping Q) (β : c.closed.manifold.H →+ ℤ), β.comp c.incl = α from
    key _ P rfl α hα
  intro m
  induction m with
  | zero => exact fun Q hQ α _ => ⟨.nil hQ, α, AddMonoidHom.comp_id α⟩
  | succ m ih =>
    intro Q hQ α hα
    obtain ⟨M, f, β, rfl, -⟩ := hfill Q α hα (by omega)
    have := numEnds_succ_of_fill f.filling
    obtain ⟨c, γ, hγ⟩ := ih M (by omega) β ((f.filling.isAdmissible_comp_iff β).1 hα).1
    exact ⟨.cons f c, γ, by rw [← hγ]; rfl⟩

end Comparison

end SeibergWitten.TorsionSide

end
