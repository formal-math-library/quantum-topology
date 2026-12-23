import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Invariance.Relation
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LinkRenormalized
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Relabel
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.Rename

/-!
# The renormalised integral of links is an invariant

Renaming the components of curves renames the circles of their integral and of their normalised
integrals. So, if the integral is kept by deformations and a zigzag multiplies it by the hump, the
renormalised integrals of isotopic Morse links differ only by the names of the components.

## Main results

* `Canon.Kontsevich.HasIntegral.mapCircles`: renaming the components.
* `Canon.Kontsevich.exists_equiv_isRenormalizedKontsevichIntegral`: invariance.
* `Canon.Link.exists_isRenormalizedKontsevichIntegral`: existence.
-/

noncomputable section

open scoped ContDiff
open Set Function MeasureTheory

namespace Canon.Kontsevich

open FiniteType
open UnframedCircleSeries (mk connectSumAt)

variable {n n' m : ℕ} {δ : Fin n' → ℝ → EuclideanSpace ℝ (Fin 3)} (e : Fin n ≃ Fin n')

/-- The chords at a level correspond one to one. -/
lemma bijOn_relabelChord (t : ℝ) :
    BijOn (relabelChord e) (chordsAt (fun i => δ (e i)) t) (chordsAt δ t) :=
  ⟨fun _ hc => relabelChord_mem e.injective hc,
    (injOn_relabelChord e.injective).mono fun _ hc => hc.2.2.2.2,
    fun _ hd => exists_relabelChord_eq hd (e.apply_symm_apply _) (e.apply_symm_apply _)⟩

/-- The diagram of a renamed pairing is the renamed diagram. -/
lemma pairingDiagram_relabel {t : Fin m → ℝ} (ht : Injective t)
    {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)} (hP : P ∈ pairings (fun i => δ (e i)) t) :
    pairingDiagram (relabelChord e ∘ P) = (pairingDiagram P).mapCircles e := by
  classical
  have hQ : relabelChord e ∘ P ∈ pairings δ t := fun j => relabelChord_mem e.injective (hP j)
  refine congrArg ChordDiagram.mk (ChordWord.ext (funext fun x => ?_))
  obtain ⟨x, rfl⟩ := (circlesCongr e).surjective x
  rw [ChordWord.mapCircles_word, Equiv.symm_apply_apply, pairingWord_word, pairingWord_word]
  obtain ⟨i, rfl⟩ : ∃ i, Sum.inl i = x := by
    rcases x with i | i
    exacts [⟨i, rfl⟩, i.elim0]
  rw [show circlesCongr e (.inl i) = .inl (e i) from rfl, sortedEnds_relabel e.injective
    (endpoints_injective _ ht hP) (endpoints_injective _ ht hQ) (endpoints_relabelSide (ι := e) P) i
    fun b _ => ⟨_, relabelSide_involutive (ι := e) P b⟩, List.map_map]
  rfl

/-- The integrand of renamed curves is the integrand with the circles renamed. -/
lemma mapCircles_integrand {t : Fin m → ℝ} (ht : Injective t) :
    ChordSpace.mapCircles e (integrand (fun i => δ (e i)) m t) = integrand δ m t := by
  rw [integrand]
  refine ((ChordSpace.mapCircles e).toAddEquiv.map_finsum _).trans ?_
  refine (finsum_congr fun P => (ChordSpace.mapCircles e).toAddEquiv.map_finsum _).trans ?_
  refine finsum_mem_eq_of_bijOn (relabelChord e ∘ ·) ⟨fun P hP j => relabelChord_mem e.injective
      (hP j),
    fun P hP Q hQ h => funext fun j => (bijOn_relabelChord e (t j)).injOn (hP j) (hQ j)
      (congrFun h j), fun Q hQ => ?_⟩ fun P hP => ?_
  · choose P hP hPQ using fun j => (bijOn_relabelChord e (t j)).surjOn (hQ j)
    exact ⟨P, hP, funext hPQ⟩
  · show ChordSpace.mapCircles e (pairingWeight (fun i => δ (e i)) P •
      ChordSpace.ofDiagram ℂ (pairingDiagram P)) = _
    rw [map_smul, ChordSpace.mapCircles_ofDiagram, pairingWeight_relabel,
      pairingDiagram_relabel e ht hP]

/-- The levels do not depend on the names of the components. -/
lemma levels_comp_equiv : levels (fun i => δ (e i)) = levels δ := by
  ext t
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    refine ⟨⟨relabelEnd e a, ha⟩, fun b hb => ?_⟩
    have := h (e.symm b.1, b.2) (by simpa [heightAt] using hb)
    simpa [heightSpeed] using this
  · rintro ⟨⟨b, hb⟩, h⟩
    exact ⟨⟨(e.symm b.1, b.2), by simpa [heightAt] using hb⟩, fun a ha => h (relabelEnd e a) ha⟩

/-- Renaming the components renames the circles of the integral. -/
theorem HasIntegral.mapCircles {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hZ : HasIntegral (fun i => δ (e i)) Z) (hδ : IsLinkCurves δ) :
    HasIntegral δ fun m => ChordSpace.mapCircles e (Z m) := by
  intro m φ
  obtain ⟨hint, hval⟩ := hZ m (φ ∘ₗ (ChordSpace.mapCircles e).toLinearMap)
  have hS : simplex (fun i => δ (e i)) m = simplex δ m := by
    simp [simplex, levels_comp_equiv]
  have hm := measurableSet_simplex hδ.smooth hδ.periodic m
  have heq : EqOn (fun t => (φ ∘ₗ (ChordSpace.mapCircles e).toLinearMap)
      (integrand (fun i => δ (e i)) m t)) (fun t => φ (integrand δ m t)) (simplex δ m) :=
    fun t ht => by simp [mapCircles_integrand e ht.1.injective]
  rw [hS] at hint hval
  refine ⟨hint.congr_fun heq hm, ?_⟩
  rw [← setIntegral_congr_fun hm heq]
  exact hval

/-- Renaming the components renames the circles of a series acting at one of them. -/
lemma mapCircles_connectSumAt_series (i : Fin n) (z : UnframedCircleSeries ℂ)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m) :
    (fun m => ChordSpace.mapCircles e (connectSumAt (.inl i) z Y m)) =
      connectSumAt (.inl (e i)) z fun m => ChordSpace.mapCircles e (Y m) := by
  funext m
  simp only [connectSumAt, map_sum, ChordSpace.mapCircles_connectSumAt]
  rfl

/-- Renaming the components renames the circles of the correction. -/
lemma mapCircles_curveCorrection (z : UnframedCircleSeries ℂ)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m) :
    (fun m => ChordSpace.mapCircles e (curveCorrection (fun i => δ (e i)) z Y m)) =
      curveCorrection δ z fun m => ChordSpace.mapCircles e (Y m) := by
  have hperm : List.Perm ((List.finRange n).map e) (List.finRange n') :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.injective)
      (List.nodup_finRange n')).2 fun j => by simpa using e.surjective j
  have hfold : curveCorrection δ z (fun m => ChordSpace.mapCircles e (Y m)) =
      ((List.finRange n).map e).foldr
        (fun j => connectSumAt (.inl j) (z ^ (criticalCount δ j / 2 - 1)))
        (fun m => ChordSpace.mapCircles e (Y m)) :=
    (hperm.foldr_eq' (fun a _ b _ W => by
      rcases eq_or_ne a b with rfl | hab
      · rfl
      · exact UnframedCircleSeries.connectSumAt_comm (by simpa using hab) _ _ W) _).symm
  rw [hfold, List.foldr_map, curveCorrection]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, mapCircles_connectSumAt_series, ← ih]
    rfl

/-- Renaming the components renames the circles of the normalised integrals. -/
theorem mapCircles_mem_normalizedIntegrals (hδ : IsMorseCurves δ)
    {Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hY : Y ∈ normalizedIntegrals fun i => δ (e i)) :
    (fun m => ChordSpace.mapCircles e (Y m)) ∈ normalizedIntegrals δ := by
  obtain ⟨Z, H, -, hH, hZ, rfl⟩ := hY
  exact ⟨_, H, hδ, hH, hZ.mapCircles e hδ.toIsLinkCurves,
    (mapCircles_curveCorrection e _ _).symm⟩

/-- The renormalised integrals of a link are the normalised integrals of its curves. -/
theorem mem_normalizedIntegrals_link {L : Link} (hL : L.IsMorse)
    {Y : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m} :
    Y ∈ normalizedIntegrals L.curve ↔ L.IsRenormalizedKontsevichIntegral Y := by
  constructor
  · rintro ⟨Z, H, -, hH, hZ, rfl⟩
    exact ⟨_, H, ⟨hL, hZ⟩, hH, rfl⟩
  · rintro ⟨Z, H, hZ, hH, he⟩
    exact ⟨Z, H, isMorseCurves_curve hL, hH, hZ.2, he⟩

/-- Given existence, deformation invariance and the factor of one zigzag, the renormalised
integrals of isotopic Morse links agree up to the names of the components. -/
theorem exists_equiv_isRenormalizedKontsevichIntegral {L L' : Link} (hL : L.IsMorse)
    (hL' : L'.IsMorse) (hiso : L.IsIsotopic L')
    (hB : ∀ γ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3),
      IsMorseCurves γ → ∃ Z, HasIntegral γ Z)
    (hD : ∀ γ γ', MorseDeformation γ γ' →
      ∀ Z : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m,
        HasIntegral γ Z → HasIntegral γ' Z)
    (hZ : ∀ (γ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)) i a b J, IsMorseCurves γ →
      IsWindow γ i a b J → (∀ s ∈ Icc a b, deriv (height ∘ γ i) s ≠ 0) →
      ∃ G, IsWindowHeight γ i a b J G ∧ IsMorseCurves (replaceHeight γ i G) ∧
        {s ∈ Icc a b | deriv G s = 0}.ncard = 2 ∧
        ∀ Z H, hump.IsKontsevichIntegral H → HasIntegral γ Z →
          HasIntegral (replaceHeight γ i G) (connectSumAt (.inl i) (mk H) Z)) :
    ∃ e : Fin L.numComponents ≃ Fin L'.numComponents, ∀ Zt,
      L.IsRenormalizedKontsevichIntegral Zt →
        L'.IsRenormalizedKontsevichIntegral fun m => ChordSpace.mapCircles e (Zt m) := by
  obtain ⟨e, he⟩ :=
    exists_equiv_rel_of_isIsotopic hL hL' (isMoveInvariant_normalizedIntegrals hB hD hZ) hiso
  refine ⟨e, fun Zt hZt => (mem_normalizedIntegrals_link hL').1 ?_⟩
  refine mapCircles_mem_normalizedIntegrals e (isMorseCurves_curve hL') ?_
  rw [← he]
  exact (mem_normalizedIntegrals_link hL).2 hZt

end Canon.Kontsevich

namespace Canon

open FiniteType Kontsevich

/-- Every Morse link has a renormalised Kontsevich integral. -/
theorem Link.exists_isRenormalizedKontsevichIntegral {L : Link} (hL : L.IsMorse) :
    ∃ Zt, L.IsRenormalizedKontsevichIntegral Zt := by
  obtain ⟨Z, hZ⟩ := Link.exists_isKontsevichIntegral hL
  obtain ⟨H, hH⟩ := exists_hasIntegral_hump
  have hH : hump.IsKontsevichIntegral H := ⟨isMorse_hump, hH⟩
  obtain ⟨Zt, hZt⟩ := (L.humpCorrection_bijective (Link.mk_zero_of_isKontsevichIntegral hH)).2 Z
  exact ⟨Zt, Z, H, hZ, hH, hZt⟩

end Canon
