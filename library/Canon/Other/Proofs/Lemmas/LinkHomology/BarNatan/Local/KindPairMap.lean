import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DescendingGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.StretchKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowPairEuler

/-!
# The maps over the disc of two isotopy or Morse windows

During a part of the time of a pair of windows with at most one critical point each, the maps of
the two surfaces over the disc are of the kinds of their critical points there, and the degrees
of these points differ from the changes of the Euler characteristics below by one number common
to both. Such pairs compose, and over the whole time they are one map up to sign, where maps of
that degree have a generator.

## Main definitions

* `LinkCobordism.HasLocalDegree`;
* `LinkCobordism.IsKindPairMap`.

## Main results

* `LinkCobordism.IsColumn.exists_hasLocalDegree`;
* `LinkCobordism.IsKindPairMap.comp`, `LinkCobordism.isKindPairMap_of_columns`,
  `LinkCobordism.isKindPairMap_of_renumber`;
* `LinkCobordism.IsKindPairMap.homotopic_or_homotopic_neg`,
  `LinkCobordism.IsKindPairMap.homotopic_or_homotopic_neg_of_isotopy`;
* `LinkCobordism.IsMorseWindow.exists_degree`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link}

/-- The number `e` is zero if no critical point over the disc takes place during the time, and
`d` if one does. -/
def HasLocalDegree (T : LinkCobordism L₀ L₁) (d : ℤ) (c : ℝ × ℝ) (r u v : ℝ) (e : ℤ) : Prop :=
  (∀ p ∈ T.columnPiece c r u v, ¬ T.IsCriticalPoint p) ∧ e = 0 ∨
    (∃ p ∈ T.columnPiece c r u v, T.IsCriticalPoint p) ∧ e = d

variable {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b u v w : ℝ} {d e e' : ℤ}

/-- These numbers add where at most one critical point is passed and none at the middle time. -/
theorem HasLocalDegree.add (h : T.HasLocalDegree d c r u v e)
    (h' : T.HasLocalDegree d c r v w e')
    (hone : ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hmid : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p → p.2 ≠ v)
    (hau : a ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwb : w ≤ b) :
    T.HasLocalDegree d c r u w (e + e') := by
  rcases h with ⟨h, rfl⟩ | ⟨⟨p, hp, hpc⟩, he⟩ <;>
    rcases h' with ⟨h', rfl⟩ | ⟨⟨q, hq, hqc⟩, he'⟩
  · refine .inl ⟨fun p hp hpc => ?_, add_zero 0⟩
    rcases le_total p.2 v with hle | hle
    exacts [h p ⟨hp.1, hp.2.1, hp.2.2.1, hle⟩ hpc, h' p ⟨hp.1, hp.2.1, hle, hp.2.2.2⟩ hpc]
  · exact .inr ⟨⟨q, ⟨hq.1, hq.2.1, huv.trans hq.2.2.1, hq.2.2.2⟩, hqc⟩, by rw [he', zero_add]⟩
  · exact .inr ⟨⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hvw⟩, hpc⟩, by rw [he, add_zero]⟩
  · have hpI : p ∈ T.columnPiece c r a b :=
      ⟨hp.1, hp.2.1, hau.trans hp.2.2.1, hp.2.2.2.trans (hvw.trans hwb)⟩
    obtain rfl := hone p hpI q
      ⟨hq.1, hq.2.1, (hau.trans huv).trans hq.2.2.1, hq.2.2.2.trans hwb⟩ hpc hqc
    exact absurd (le_antisymm hp.2.2.2 hq.2.2.1) (hmid p hpI hpc)

/-- A column with at most one critical point changes the Euler characteristic below by such a
number. -/
theorem IsColumn.exists_hasLocalDegree (h : T.IsColumn c r u v) (hT : T.IsFine)
    (hone : ∀ p ∈ T.columnPiece c r u v, ∀ q ∈ T.columnPiece c r u v, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hdeg : ∀ p ∈ T.columnPiece c r u v, T.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) :
    ∃ e, T.HasLocalDegree d c r u v e ∧
      ∀ χ, HasEulerChar (T.below u) χ → HasEulerChar (T.below v) (χ + e) := by
  by_cases hc : ∃ p ∈ T.columnPiece c r u v, T.IsCriticalPoint p
  · refine ⟨d, .inr ⟨hc, rfl⟩, fun χ hχ => ?_⟩
    obtain ⟨p, hp, hpc⟩ := hc
    refine hT.hasEulerChar_below_of_critical h.subset hpc ⟨?_, ?_⟩
      (fun q hq hqt => hone q (h.mem_columnPiece hq hqt) p hp hq hpc) (hdeg p hp hpc) hχ
    · exact hp.2.2.1.lt_of_ne fun he =>
        (h.generic_start.1 p ⟨hp.1, he.symm, mem_univ _⟩).1 hpc
    · exact hp.2.2.2.lt_of_ne fun he =>
        (h.generic_end.1 p ⟨hp.1, he, mem_univ _⟩).1 hpc
  · push Not at hc
    refine ⟨0, .inl ⟨hc, rfl⟩, fun χ hχ => ?_⟩
    rw [add_zero]
    exact hasEulerChar_below_of_regular h.lt.le h.subset
      (fun p _ hpt hpc => hc p (h.mem_columnPiece hpc hpt) hpc) hχ

variable {n : ℕ} {U V W U' V' W' : VirtualTangleDiagram n} {hU : U.IsPlanar} {hV : V.IsPlanar}
  {hW : W.IsPlanar} {hU' : U'.IsPlanar} {hV' : V'.IsPlanar} {hW' : W'.IsPlanar}
  {G G' : LinkCobordism L₀ L₁} {d' k : ℤ}

/-- Maps for two surfaces of the kinds of their critical points over the disc, the degrees of
these falling short of the changes of the Euler characteristics below by the same number. -/
def IsKindPairMap (G G' : LinkCobordism L₀ L₁) (d d' : ℤ) (c : ℝ × ℝ) (r u v : ℝ)
    (f : U.bracket ℤ hU ⟶ V.bracket ℤ hV) (f' : U'.bracket ℤ hU' ⟶ V'.bracket ℤ hV') : Prop :=
  G.IsWindowKindMap d c r u v f ∧ G'.IsWindowKindMap d' c r u v f' ∧
    ∃ e e' k, G.HasLocalDegree d c r u v e ∧ G'.HasLocalDegree d' c r u v e' ∧
      (∀ χ, HasEulerChar (G.below u) χ → HasEulerChar (G.below v) (χ + (e + k))) ∧
      ∀ χ, HasEulerChar (G'.below u) χ → HasEulerChar (G'.below v) (χ + (e' + k))

variable {f : U.bracket ℤ hU ⟶ V.bracket ℤ hV} {f' : U'.bracket ℤ hU' ⟶ V'.bracket ℤ hV'}

/-- During a stretch inside the two windows: the maps of the columns. -/
theorem isKindPairMap_of_columns (hf : G.IsWindowKindMap d c r u v f)
    (hf' : G'.IsWindowKindMap d' c r u v f')
    (he : ∃ e, G.HasLocalDegree d c r u v e ∧
      ∀ χ, HasEulerChar (G.below u) χ → HasEulerChar (G.below v) (χ + e))
    (he' : ∃ e, G'.HasLocalDegree d' c r u v e ∧
      ∀ χ, HasEulerChar (G'.below u) χ → HasEulerChar (G'.below v) (χ + e)) :
    IsKindPairMap G G' d d' c r u v f f' := by
  obtain ⟨e, he, hχ⟩ := he
  obtain ⟨e', he', hχ'⟩ := he'
  exact ⟨hf, hf', e, e', 0, he, he', by simpa using hχ, by simpa using hχ'⟩

/-- During a stretch with the same change of the Euler characteristics and nothing critical over
the disc: renumbering maps. -/
theorem isKindPairMap_of_renumber (hreg : ∀ p ∈ G.columnPiece c r u v, ¬ G.IsCriticalPoint p)
    (hreg' : ∀ p ∈ G'.columnPiece c r u v, ¬ G'.IsCriticalPoint p)
    (hf : VirtualTangleDiagram.IsRenumberingMap f) (hf' : VirtualTangleDiagram.IsRenumberingMap f')
    (hG : ∀ χ, HasEulerChar (G.below u) χ → HasEulerChar (G.below v) (χ + k))
    (hG' : ∀ χ, HasEulerChar (G'.below u) χ → HasEulerChar (G'.below v) (χ + k)) :
    IsKindPairMap G G' d d' c r u v f f' :=
  ⟨isWindowKindMap_renumber hreg hf, isWindowKindMap_renumber hreg' hf', 0, 0, k,
    .inl ⟨hreg, rfl⟩, .inl ⟨hreg', rfl⟩, by simpa using hG, by simpa using hG'⟩

/-- Such pairs compose. -/
theorem IsKindPairMap.comp {g : V.bracket ℤ hV ⟶ W.bracket ℤ hW}
    {g' : V'.bracket ℤ hV' ⟶ W'.bracket ℤ hW'} (hf : IsKindPairMap G G' d d' c r u v f f')
    (hg : IsKindPairMap G G' d d' c r v w g g')
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (hmid : ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p → p.2 ≠ v)
    (hmid' : ∀ p ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p → p.2 ≠ v)
    (hau : a ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwb : w ≤ b) :
    IsKindPairMap G G' d d' c r u w (f ≫ g) (f' ≫ g') := by
  obtain ⟨hf, hf', e₁, e₁', k₁, he₁, he₁', hχ₁, hχ₁'⟩ := hf
  obtain ⟨hg, hg', e₂, e₂', k₂, he₂, he₂', hχ₂, hχ₂'⟩ := hg
  refine ⟨hf.comp hg hone hmid hau huv hvw hwb, hf'.comp hg' hone' hmid' hau huv hvw hwb,
    e₁ + e₂, e₁' + e₂', k₁ + k₂, he₁.add he₂ hone hmid hau huv hvw hwb,
    he₁'.add he₂' hone' hmid' hau huv hvw hwb, fun χ hχ => ?_, fun χ hχ => ?_⟩
  · simpa [add_assoc, add_left_comm k₁] using hχ₂ _ (hχ₁ χ hχ)
  · simpa [add_assoc, add_left_comm k₁] using hχ₂' _ (hχ₁' χ hχ)

/-- **A pair of windows has one map over the disc.** Over the whole time of the windows the two
maps of such a pair agree up to homotopy and sign after a renumbering at the end, the maps of
the degree of either having a generator. -/
theorem IsKindPairMap.homotopic_or_homotopic_neg {f : U.bracket ℤ hU ⟶ V.bracket ℤ hV}
    {f' : U.bracket ℤ hU ⟶ V'.bracket ℤ hV'} (hf : IsKindPairMap G G' d d' c r a b f f')
    (hp : IsWindowPair G G' c r a b) {χ : ℤ} (hχ : HasEulerChar (G.below a) χ)
    {σ : V.bracket ℤ hV ⟶ V'.bracket ℤ hV'} (hσ : VirtualTangleDiagram.IsRenumberingMap σ)
    (hgen : ∀ e, G'.HasLocalDegree d' c r a b e →
      ∃ g : U.bracket ℤ hU ⟶ V'.bracket ℤ hV',
        IsDegreeGenerator (e + (U.signSum - V'.signSum)) g) :
    Nonempty (Homotopy (f ≫ σ) f') ∨ Nonempty (Homotopy (f ≫ σ) (-f')) := by
  obtain ⟨hf, hf', e, e', k, he, he', hG, hG'⟩ := hf
  obtain rfl : e = e' := add_right_cancel (hp.eq_of_hasEulerChar_below hχ (hG χ hχ) hG')
  obtain ⟨g, hg⟩ := hgen e he'
  have hsign : V'.signSum = V.signSum := hσ.signSum_eq
  have hfσ : IsWindowKindMap G d c r a b (f ≫ σ) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hsign, ← add_zero (U.signSum - V.signSum)]
      exact (hf.1 h).comp hσ.isInvertibleMap
    · rw [hsign, ← add_zero (d + _)]
      exact (hf.2 h).comp_isInvertibleMap hσ.isInvertibleMap
  exact (hfσ.isDegreeGenerator he hg).homotopic_or_homotopic_neg
    (hf'.isDegreeGenerator he' hg)

/-- A Morse window has one critical point over its disc, whose degree is one at an extremum and
minus one at a saddle. -/
theorem IsMorseWindow.exists_degree (h : T.IsMorseWindow c r a b) : ∃ d : ℤ,
    (∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q) ∧
    ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p := by
  obtain ⟨p, -, -, huniq, hcase⟩ := h.exists_critical
  have hone : ∀ q ∈ T.columnPiece c r a b, ∀ q' ∈ T.columnPiece c r a b, T.IsCriticalPoint q →
      T.IsCriticalPoint q' → q = q' :=
    fun q hq q' hq' hc hc' => (huniq q hq hc).trans (huniq q' hq' hc').symm
  rcases hcase with ⟨hm, -⟩ | ⟨hm, -⟩ | ⟨hm, hm', -⟩
  exacts [⟨1, hone, fun q hq hc => (huniq q hq hc).symm ▸ .inl ⟨rfl, .inl hm⟩⟩,
    ⟨1, hone, fun q hq hc => (huniq q hq hc).symm ▸ .inl ⟨rfl, .inr hm⟩⟩,
    ⟨-1, hone, fun q hq hc => (huniq q hq hc).symm ▸ .inr ⟨rfl, hm, hm'⟩⟩]

/-- Over the disc of an isotopy window at its first time the identity of the bracket of any
filling generates the maps of degree zero. -/
theorem IsIsotopyWindow.isDegreeGenerator_id {L : Link} {e : Fin n → PictureEnd}
    (h : T.IsIsotopyWindow c r a b) (hL : T.IsSliceAt a L) (hgen : T.IsGenericOver a univ)
    (F : L.HoleFilling (.disc c r) e) : IsDegreeGenerator 0 (𝟙 (F.code.bracket ℤ F.isPlanar)) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.lt.le
  obtain ⟨m, ⟨A⟩⟩ := IsSteadilyDescendingOver.exists_descendingArcs
    h.descending_start hL h.radius_pos
    (fun p hp hpt => h.rim_transverse p hp (hpt.symm ▸ ha))
    (fun p hp q hq hpt => h.rim_injective p hp q hq (hpt.symm ▸ ha))
  obtain ⟨_, _, f, hf⟩ := A.hasGenerator (hL.isGeneric hgen) F.isTangleIn
  exact IsDegreeGenerator.id_of_endo (by simpa using hf)

/-- **A pair of isotopy windows has one map over the disc**, up to homotopy and sign. -/
theorem IsKindPairMap.homotopic_or_homotopic_neg_of_isotopy {L : Link} {e₀ : Fin n → PictureEnd}
    {F : L.HoleFilling (.disc c r) e₀} {f : F.code.bracket ℤ F.isPlanar ⟶ V.bracket ℤ hV}
    {f' : F.code.bracket ℤ F.isPlanar ⟶ V'.bracket ℤ hV'}
    (hf : IsKindPairMap G G' d d' c r a b f f') (hp : IsWindowPair G G' c r a b)
    (h : G'.IsIsotopyWindow c r a b) (hL : G'.IsSliceAt a L) {χ : ℤ}
    (hχ : HasEulerChar (G.below a) χ) {σ : V.bracket ℤ hV ⟶ V'.bracket ℤ hV'}
    (hσ : VirtualTangleDiagram.IsRenumberingMap σ) :
    Nonempty (Homotopy (f ≫ σ) f') ∨ Nonempty (Homotopy (f ≫ σ) (-f')) := by
  refine hf.homotopic_or_homotopic_neg hp hχ hσ fun e he => ?_
  obtain rfl : e = 0 := by
    rcases he with ⟨-, rfl⟩ | ⟨⟨p, hp', hpc⟩, -⟩
    exacts [rfl, absurd hpc (h.regular p hp')]
  refine ⟨f', ?_⟩
  obtain ⟨u, rfl, hu⟩ := (hf.2.1.1 h.regular).exists_homotopyEquiv
  rw [zero_add]
  exact (h.isDegreeGenerator_id hL hp.generic_start.2 F).homotopyEquiv u
    (hf.2.1.1 h.regular).isHomogeneous hu

end Canon.LinkCobordism

end
