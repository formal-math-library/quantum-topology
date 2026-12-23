import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MorseTangles
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSurface

/-!
# Generators over the discs of Morse events

Over the disc of a small column about a non-degenerate critical point the codes are crossingless,
with one circle in all at an extremum and four ends joined in two ways at a saddle. So discs
between them have the degree of the column and give a generator.

## Main results

* `LinkCobordism.exists_morseColumn_discs`;
* `LinkCobordism.IsFine.exists_morseEventColumn`.
-/

noncomputable section

open Set

namespace Canon

open BarNatan UnorientedVirtualTangleDiagram

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime}

/-- Over the disc of a small column about a non-degenerate critical point alone over its place,
without vertical tangent vector, the tangles have no crossings and the same directions, and discs
between their smoothings have the degree of the column. -/
theorem exists_morseColumn_discs (hp : T.IsNondegenerateCriticalPoint p)
    (hv : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p) :
    ∃ δ > 0, ∀ {r a b : ℝ} {d : ℤ}, T.IsElementaryColumn (shadowPoint p) r a b d → r < δ →
      b - a < δ → p.2 ∈ Ioo a b → ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link →
        T.IsSliceAt b Y.link →
          ∀ K : T.ColumnCut (shadowPoint p) r a b X.drawing Y.drawing,
            IsEmpty (Fin (K.tangle K.discHole).numCrossings) ∧
            IsEmpty (Fin (K.tangle' K.discHole).numCrossings) ∧
            (K.tangle K.discHole).isInward = (K.tangle' K.discHole).isInward ∧
            ∃ φ : Cobordism (stateSmoothing (K.isPlanar K.discHole) ∅)
              (stateSmoothing (K.isPlanar' K.discHole) ∅), φ.IsDiscs ∧ φ.degree = d := by
  obtain ⟨δ, hδ, htangles⟩ := exists_morseColumn_tangles hp hv halone
  refine ⟨δ, hδ, fun {r a b d} hel hr hab hpt {X Y} hX hY K => ?_⟩
  obtain ⟨hA, hA', hin, hkind⟩ := htangles hel hr hab hpt hX hY K
  refine ⟨hA, hA', hin, ?_⟩
  rcases hkind with ⟨rfl, hk, hc⟩ | ⟨rfl, hc, hc', i, hne, hcover⟩
  · obtain ⟨φ, hφ, hd⟩ := VirtualTangleDiagram.exists_isDiscs_of_matching_eq
      (K.isPlanar K.discHole) (K.isPlanar' K.discHole)
      (PlanarMatching.ext (funext fun z => by rcases z with z | z <;> exact isEmptyElim z))
    refine ⟨φ, hφ, hd.trans ?_⟩
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']
  · obtain ⟨φ, hφ, hd⟩ := VirtualTangleDiagram.exists_isDiscs_of_saddle (K.isPlanar K.discHole)
      (K.isPlanar' K.discHole) ((K.tangle' K.discHole).stateOtherEnd_ne ∅ i)
      (by rwa [stateSmoothing_arc]) (stateSmoothing_arc _ _ _) fun x h₁ h₂ h₃ h₄ => by
        rw [stateSmoothing_arc] at h₂ h₄
        rcases hcover x with h | h | h | h
        exacts [(h₁ h).elim, (h₂ h).elim, (h₃ h).elim, (h₄ h).elim]
    exact ⟨φ, hφ, hd.trans (by simp [hc, hc'])⟩

/-- About a non-degenerate critical point of a fine surface alone over its place there are small
elementary columns with generators of their degree over their discs. -/
theorem IsFine.exists_morseEventColumn (hT : T.IsFine) (hp : T.IsNondegenerateCriticalPoint p)
    (hv : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p)
    (hgen : T.IsGenericOver p.2 {shadowPoint p}ᶜ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r a b : ℝ) (d : ℤ), r < δ ∧ p.2 - δ < a ∧ a < p.2 ∧ p.2 < b ∧ b < p.2 + δ ∧
      T.IsElementaryColumn (shadowPoint p) r a b d ∧
        ∀ {X Y : DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
          ∀ K : T.ColumnCut (shadowPoint p) r a b X.drawing Y.drawing,
            ∃ g : K.discBracket ⟶ K.discBracket', IsDegreeGenerator (d + K.signShift) g := by
  obtain ⟨δ₀, hδ₀, hdiscs⟩ := exists_morseColumn_discs hp hv halone
  obtain ⟨r, a, b, d, hr, h₁, h₂, h₃, h₄, hel⟩ :=
    hT.exists_morseTangleColumn hp hgen (lt_min hδ (half_pos hδ₀))
  have hle₁ := min_le_left δ (δ₀ / 2)
  have hle₂ := min_le_right δ (δ₀ / 2)
  refine ⟨r, a, b, d, by linarith, by linarith, h₂, h₃, by linarith, hel, fun {X Y} hX hY K => ?_⟩
  obtain ⟨_, _, -, φ, hφ, hd⟩ := hdiscs hel (by linarith) (by linarith) ⟨h₂, h₃⟩ hX hY K
  obtain ⟨_, _, g, hg⟩ := VirtualTangleDiagram.hasGenerator_of_isDiscs (K.isPlanar K.discHole)
    (K.isPlanar' K.discHole) φ hφ
  subst hd
  exact ⟨g, hg⟩

end LinkCobordism

end Canon

end
