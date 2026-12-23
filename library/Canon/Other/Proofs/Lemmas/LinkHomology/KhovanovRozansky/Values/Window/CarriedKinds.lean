import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ValueEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Carried
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatHeld

/-!
# Held pairs carried over a column apart

Over an elementary column apart from the disc of a pair of windows nothing happens over the disc
and the characteristics below of the two surfaces change alike. So carried maps of a held pair are
held at the last time of the column.

## Main results

* `LinkHomology.KhovanovRozansky.IsKindHeld.carried`,
  `LinkHomology.KhovanovRozansky.IsFlatHeld.carried`.
-/

noncomputable section

open Set

namespace Canon

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a s t : ℝ} {d e : ℤ}

/-- Over a time of general position over the disc nothing critical is passed there. -/
theorem not_isCriticalPoint_of_forall_isGenericOver
    (hgen : ∀ τ ∈ Icc s t, T.IsGenericOver τ (roundDisc c r)) :
    ∀ p ∈ T.columnPiece c r s t, ¬ T.IsCriticalPoint p :=
  fun p hp => ((hgen p.2 hp.2.2).1 p ⟨hp.1, rfl, hp.2.1⟩).1

/-- The critical points over a disc stay those before a stretch without any. -/
theorem exists_isCriticalPoint_columnPiece_iff (hst : s ≤ t)
    (hreg : ∀ p ∈ T.columnPiece c r s t, ¬ T.IsCriticalPoint p) :
    (∃ p ∈ T.columnPiece c r a t, T.IsCriticalPoint p) ↔
      ∃ p ∈ T.columnPiece c r a s, T.IsCriticalPoint p :=
  ⟨fun ⟨p, hp, hc⟩ => ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, not_lt.1 fun h =>
      hreg p ⟨hp.1, hp.2.1, h.le, hp.2.2.2⟩ hc⟩, hc⟩,
    fun ⟨p, hp, hc⟩ => ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hst⟩, hc⟩⟩

/-- The local degree stays over a stretch without critical points over the disc. -/
theorem HasLocalDegree.extend (h : T.HasLocalDegree d c r a s e) (hst : s ≤ t)
    (hreg : ∀ p ∈ T.columnPiece c r s t, ¬ T.IsCriticalPoint p) :
    T.HasLocalDegree d c r a t e := by
  have hiff := exists_isCriticalPoint_columnPiece_iff (a := a) hst hreg
  rcases h with ⟨hno, he⟩ | ⟨hex, he⟩
  · refine .inl ⟨fun p hp hc => ?_, he⟩
    obtain ⟨q, hq, hqc⟩ := hiff.1 ⟨p, hp, hc⟩
    exact hno q hq hqc
  · exact .inr ⟨hiff.2 hex, he⟩

end LinkCobordism

namespace LinkHomology.KhovanovRozansky

open LinkCobordism

/-- Equal pieces have equally many crossings. -/
private lemma numCrossings_eq_of_sigma_eq {b b' : ℕ} {T : VirtualTangleDiagram b}
    {T' : VirtualTangleDiagram b'} (h : (⟨b, T⟩ : Σ b, VirtualTangleDiagram b) = ⟨b', T'⟩) :
    T.numCrossings = T'.numCrossings :=
  congrArg (fun p : Σ b, VirtualTangleDiagram b => p.2.numCrossings) h

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {n m : ℕ} {d d' : ℤ} {c x : ℝ × ℝ}
  {r r' a s t : ℝ} {j : ℤ} {e eτ eτ' : Fin m → PictureEnd} {T₀ : VirtualTangleDiagram m}
  {N N' : ℕ} {k : Fin (1 + N) → ℕ} {k' : Fin (1 + N') → ℕ} {A : ArcCode k 0}
  {A' : ArcCode k' 0} {D D' D'' E E' E'' : LinkDiagram} {C : DiscCut A D} {C₁ : DiscCut A D'}
  {C₂ : DiscCut A D''} {B : DiscCut A' E} {B₁ : DiscCut A' E'} {B₂ : DiscCut A' E''}
  {h : C.SharesPieces C₁} {h' : C.SharesPieces C₂} {hB : B.SharesPieces B₁}
  {hB' : B.SharesPieces B₂}
  {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain}
  {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
  {g : (DiscCut.replacement hB).marking.Chain →ₗ[ℚ] (DiscCut.replacement hB).marking'.Chain}
  {g' : (DiscCut.replacement hB').marking.Chain →ₗ[ℚ] (DiscCut.replacement hB').marking'.Chain}
  {q q' : ℤ}

/-- A map carried from a pure map of a kind over the disc is of this kind over a longer time
without further critical points there. -/
theorem IsKindMap.carried {T : LinkCobordism L₀ L₁}
    (hf : IsKindMap T n d c r a s (DiscCut.replacement h) f) (hp : DiscCut.IsPureMap n q h f)
    (hg : DiscCut.CarriesMap n h f hB g) (hst : s ≤ t)
    (hreg : ∀ p ∈ T.columnPiece c r s t, ¬ T.IsCriticalPoint p) :
    IsKindMap T n d c r a t (DiscCut.replacement hB) g := by
  refine ⟨fun hno => ?_, fun hex => ?_⟩
  · have he := hf.1 fun p hp => hno p ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hst⟩
    exact hg.isHomotopyEquivalence ⟨he.1, hp.2⟩ he
  · obtain ⟨hc, hnull⟩ := hf.2 ((exists_isCriticalPoint_columnPiece_iff hst hreg).1 hex)
    have hq : DiscCut.IsPureMap n ((1 - n) * d) h f := ⟨hc, hp.2⟩
    exact ⟨(hg.isPureMap _ hq).1, fun e => hnull ((hg.isNullHomotopic_iff _ hq).1 e)⟩

/-- **Carried held pairs are held** at the last time of an elementary column apart from the
disc. -/
theorem IsKindHeld.carried
    (hf : IsKindHeld G G' n d d' c r a e T₀ s eτ h h' f f')
    (hp : DiscCut.IsPureMap n q h f) (hp' : DiscCut.IsPureMap n q' h' f')
    (hg : DiscCut.CarriesMap n h f hB g) (hg' : DiscCut.CarriesMap n h' f' hB' g')
    (has : a ≤ s) (hG : G.IsFine) (hG' : G'.IsFine) (hx : G.IsElementaryColumn x r' s t j)
    (hx' : G'.IsElementaryColumn x r' s t j)
    (hgen : ∀ τ ∈ Icc s t,
      G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r))
    (hrim : G'.IsRimMotion c r s t eτ eτ') :
    IsKindHeld G G' n d d' c r a e T₀ t eτ' hB hB' g g' := by
  have hst := hx.lt.le
  have hreg := not_isCriticalPoint_of_forall_isGenericOver fun τ hτ => (hgen τ hτ).1
  have hreg' := not_isCriticalPoint_of_forall_isGenericOver fun τ hτ => (hgen τ hτ).2
  obtain ⟨⟨hk, hk', e₁, e₁', k₀, he, he', hχ, hχ'⟩, hr, hC, e₂, he₂, hpar⟩ := hf
  refine ⟨⟨hk.carried hp hg hst hreg, hk'.carried hp' hg' hst hreg', e₁, e₁', k₀ + j,
    he.extend hst hreg, he'.extend hst hreg', fun χ h => ?_, fun χ h => ?_⟩,
    hr.trans hrim has hst, hg.disc_eq.trans hC, e₂, he₂.extend hst hreg', ?_⟩
  · simpa only [add_assoc] using hx.hasEulerChar_below hG (hχ χ h)
  · simpa only [add_assoc] using hx'.hasEulerChar_below hG' (hχ' χ h)
  · rw [hg'.parity_eq, hpar, numCrossings_eq_of_sigma_eq hg.disc_eq,
      numCrossings_eq_of_sigma_eq hg'.disc_eq']

/-- **Carried held pairs of the flat kinds are held** at the last time of an elementary column
apart from the disc. -/
theorem IsFlatHeld.carried {hn : 1 ≤ n} {side side' : Bool}
    (hf : IsFlatHeld G G' hn side side' a T₀ s eτ h h' f f')
    (hg : DiscCut.CarriesMap n h f hB g) (hg' : DiscCut.CarriesMap n h' f' hB' g')
    (hG : G.IsFine) (hG' : G'.IsFine) (hx : G.IsElementaryColumn x r' s t j)
    (hx' : G'.IsElementaryColumn x r' s t j) :
    IsFlatHeld G G' hn side side' a T₀ t eτ' hB hB' g g' := by
  obtain ⟨⟨e₁, e₁', k₀, hd, hd', hχ, hχ'⟩, hC⟩ := hf
  refine ⟨⟨e₁, e₁', k₀ + j, hg.isFlatMap hn side _ hd, hg'.isFlatMap hn side' _ hd',
    fun χ h => ?_, fun χ h => ?_⟩, hg.disc_eq.trans hC⟩
  · simpa only [add_assoc] using hx.hasEulerChar_below hG (hχ χ h)
  · simpa only [add_assoc] using hx'.hasEulerChar_below hG' (hχ' χ h)

end LinkHomology.KhovanovRozansky

end Canon

end
