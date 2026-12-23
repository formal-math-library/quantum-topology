import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RegularColumnMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.InvertibleMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ValueEuler

/-!
# The kinds of elementary columns

The critical points during a column lie over its disc. So an elementary column is of degree zero
exactly when none takes place during its time, and then a map over its disc generating the degree
of the change of the signs is invertible; otherwise there is one, which decides the degree.

## Main results

* `BarNatan.Cut.signSum_eq`, `VirtualTangleDiagram.IsRenumberingMap.signSum_eq`;
* `LinkCobordism.IsElementaryColumn.degree_eq_zero`,
  `LinkCobordism.IsElementaryColumn.critical_unique`, `LinkCobordism.IsElementaryColumn.degree_eq`;
* `LinkCobordism.ColumnCut.isInvertibleMap_of_regular`.
-/

noncomputable section

open Set

namespace Canon

open BarNatan CategoryTheory

/-- The sum of the signs of a cut diagram is that of the pieces. -/
theorem BarNatan.Cut.signSum_eq {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
    {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l} (c : Cut A T D) :
    D.signSum = ∑ i, (T i).signSum := by
  have hcard : ∀ p, (Finset.univ.filter fun x => D.isPositive x = p).card =
      ∑ i, (Finset.univ.filter fun x => (T i).isPositive x = p).card := fun p => by
    rw [← Finset.card_sigma]
    refine (Finset.card_equiv c.crossing fun ⟨i, x⟩ => ?_).symm
    simp [c.isPositive_eq]
  simp only [VirtualTangleDiagram.signSum, VirtualTangleDiagram.numPositive,
    VirtualTangleDiagram.numNegative, hcard, Nat.cast_sum, Finset.sum_sub_distrib]

/-- Cuts that differ in one piece differ in the sum of the signs as that piece does. -/
theorem BarNatan.Cut.signSum_sub_eq {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
    {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram l} (c : Cut A T D)
    (c' : Cut A T' D') {i₀ : Fin d} (hsame : ∀ i, i ≠ i₀ → T i = T' i) :
    D.signSum - D'.signSum = (T i₀).signSum - (T' i₀).signSum := by
  rw [c.signSum_eq, c'.signSum_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _) fun i _ hi => by simp [hsame i hi]

/-- A renumbering map keeps the sum of the signs. -/
theorem VirtualTangleDiagram.IsRenumberingMap.signSum_eq {n : ℕ} {P Q : VirtualTangleDiagram n}
    {R : Type} [CommRing R] {hP : P.IsPlanar} {hQ : Q.IsPlanar}
    {f : P.bracket R hP ⟶ Q.bracket R hQ} (hf : IsRenumberingMap f) : Q.signSum = P.signSum := by
  obtain ⟨σ, -, -, hsign, -⟩ := hf
  have hcard : ∀ p, (Finset.univ.filter fun x => Q.isPositive x = p).card =
      (Finset.univ.filter fun x => P.isPositive x = p).card := fun p =>
    (Finset.card_equiv σ fun x => by simp [hsign]).symm
  simp only [signSum, numPositive, numNegative, hcard]

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b s t : ℝ} {d d' : ℤ}
  {p q : SpaceTime}

/-- An elementary column without critical points has degree zero. -/
theorem IsElementaryColumn.degree_eq_zero (h : T.IsElementaryColumn c r a b d)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p) : d = 0 := by
  rcases h.kind with ⟨hd, -⟩ | ⟨hM, -⟩
  · exact hd
  · obtain ⟨p, hp, hnd, -⟩ := hM.exists_critical
    exact absurd hnd.1 (hreg p hp.1 hp.2.2)

/-- With a critical point an elementary column is a Morse window. -/
theorem IsElementaryColumn.isMorseWindow (h : T.IsElementaryColumn c r a b d)
    (hp : T.IsCriticalPoint p) (ht : p.2 ∈ Icc a b) : T.IsMorseWindow c r a b := by
  rcases h.kind with ⟨-, hI⟩ | ⟨hM, -⟩
  · exact absurd hp (hI.regular p (h.toIsColumn.mem_columnPiece hp ht))
  · exact hM

/-- An elementary column has at most one critical point in its time. -/
theorem IsElementaryColumn.critical_unique (h : T.IsElementaryColumn c r a b d)
    (hp : T.IsCriticalPoint p) (hpt : p.2 ∈ Icc a b) (hq : T.IsCriticalPoint q)
    (hqt : q.2 ∈ Icc a b) : p = q := by
  obtain ⟨_, -, -, huniq, -⟩ := (h.isMorseWindow hp hpt).exists_critical
  exact (huniq p (h.toIsColumn.mem_columnPiece hp hpt) hp).trans
    (huniq q (h.toIsColumn.mem_columnPiece hq hqt) hq).symm

/-- Elementary columns with one critical point in both their times have one degree. -/
theorem IsElementaryColumn.degree_eq (h : T.IsElementaryColumn c r a b d)
    (h' : T.IsElementaryColumn c' r' s t d') (hp : T.IsCriticalPoint p) (hpt : p.2 ∈ Icc a b)
    (hpt' : p.2 ∈ Icc s t) : d = d' := by
  have key : ∀ {c r a b d}, T.IsElementaryColumn c r a b d → p.2 ∈ Icc a b →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := fun h hpt => by
    rcases h.kind with ⟨-, hI⟩ | ⟨-, hkind⟩
    · exact absurd hp (hI.regular p (h.toIsColumn.mem_columnPiece hp hpt))
    · exact hkind p (h.toIsColumn.mem_columnPiece hp hpt) hp
  rcases key h hpt with ⟨rfl, h₁⟩ | ⟨rfl, h₁, h₁'⟩ <;>
    rcases key h' hpt' with ⟨rfl, h₂⟩ | ⟨rfl, h₂, h₂'⟩
  exacts [rfl, (h₁.elim h₂ h₂').elim, (h₂.elim h₁ h₁').elim, rfl]

/-- Over the disc of a column without critical points a generator of the degree of the change of
the signs is invertible. -/
theorem ColumnCut.isInvertibleMap_of_regular {X Y : DrawnDiagram}
    (K : T.ColumnCut c r a b X.drawing Y.drawing) (hT : T.IsFine) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hreg : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → ¬ T.IsCriticalPoint p)
    {g : K.discBracket ⟶ K.discBracket'} (hg : IsDegreeGenerator K.signShift g) :
    IsInvertibleMap K.signShift g :=
  (K.moveEquiv_of_regular hT hcol hX hY hreg).isInvertibleMap_of_isDegreeGenerator hg

variable {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- The pieces at one hole have the same directions at their ends. -/
theorem ColumnCut.isInward_tangle' (i : Fin (1 + K.numOutside)) :
    (K.tangle' i).isInward = (K.tangle i).isInward :=
  funext fun o => ((K.isFilling' i).isInward_eq o).trans ((K.isFilling i).isInward_eq o).symm

end LinkCobordism

end Canon

end
