import Canon.Other.Proofs.Lemmas.FiniteType.ConnectSum.AtAssoc
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Invariance
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Invariance.Links
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.SplitUnion.Links
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.RenameFramed
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# The framed and the modified integral are invariants of framed links

One `ν` on each component turns the renormalised integral into the corrected preliminary one. So
for Morse framed links carried onto one another by an isotopy, the framed and the modified
integral differ only by the names that the isotopy gives to the components.

## Main results

* `Canon.SpatialFramedLink.IsFramedKontsevichIntegral.of_isIsotopicVia`: the framed integral.
* `Canon.SpatialFramedLink.IsModifiedKontsevichIntegral.of_isIsotopicVia`: the modified integral.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType

variable {n n' : ℕ} (e : Fin n ≃ Fin n')

/-- Renaming the circles renames those of a series of framed diagrams acting at one of them. -/
lemma CircleChordSeries.mapCircles_connectSumAt (i : Fin n) (z : CircleChordSeries ℂ)
    (Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles n) m) :
    (fun m => FramedChordSpace.mapCircles e (connectSumAt (.inl i) z Y m)) =
      connectSumAt (.inl (e i)) z fun m => FramedChordSpace.mapCircles e (Y m) := by
  funext m
  simp only [connectSumAt, map_sum, FramedChordSpace.mapCircles_connectSumAt]
  rfl

/-- Actions on all circles, commuting on different ones, do not depend on the names. -/
lemma foldr_finRange_rename {A B : Type*} (φ : A → B) (f : Fin n → A → A) (g : Fin n' → B → B)
    (hfg : ∀ i Y, φ (f i Y) = g (e i) (φ Y))
    (hg : ∀ a b, a ≠ b → ∀ W, g a (g b W) = g b (g a W)) (Y : A) :
    φ ((List.finRange n).foldr f Y) = (List.finRange n').foldr g (φ Y) := by
  have hperm : List.Perm ((List.finRange n).map e) (List.finRange n') :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.injective)
      (List.nodup_finRange n')).2 fun j => by simpa using e.surjective j
  rw [← hperm.foldr_eq' (fun a _ b _ W => by
    rcases eq_or_ne a b with rfl | hab
    · rfl
    · exact (hg a b hab W).symm) _, List.foldr_map]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, hfg, ih]

/-- Two rounds of commuting actions on distinct circles are one round of the composites. -/
lemma foldr_foldr_of_comm {ι A : Type*} (f g : ι → A → A)
    (h : ∀ a b, a ≠ b → ∀ W, f a (g b W) = g b (f a W)) {l : List ι} (hl : l.Nodup) (Y : A) :
    l.foldr f (l.foldr g Y) = l.foldr (fun i W => f i (g i W)) Y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have hmove : ∀ (l' : List ι), a ∉ l' → ∀ W, l'.foldr f (g a W) = g a (l'.foldr f W) := by
      intro l' hl' W
      induction l' with
      | nil => rfl
      | cons b l' ih' =>
        rw [List.mem_cons, not_or] at hl'
        rw [List.foldr_cons, List.foldr_cons, ih' hl'.2, h b a (Ne.symm hl'.1)]
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, hmove l ha, ih hl]

end FiniteType

namespace Link

/-- One `ν` for each maximum on the preliminary integral is one `ν` on each component of the
renormalised one. -/
theorem maximaCorrection_humpCorrection {L : Link} (hL : L.IsMorse) {ν h : UnframedCircleSeries ℂ}
    (hν : ν * h = 1) (Zt : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m) :
    L.maximaCorrection ν (L.humpCorrection h Zt) =
      (List.finRange L.numComponents).foldr
        (fun i => UnframedCircleSeries.connectSumAt (.inl i) ν) Zt := by
  rw [maximaCorrection, humpCorrection, foldr_foldr_of_comm
    (fun i : Fin L.numComponents => UnframedCircleSeries.connectSumAt
      (X := Skeleton.circles L.numComponents) (.inl i) (ν ^ (L.numCriticalPoints i / 2)))
    (fun i => UnframedCircleSeries.connectSumAt
      (X := Skeleton.circles L.numComponents) (.inl i) (h ^ (L.numCriticalPoints i / 2 - 1)))
    (fun a b hab W => UnframedCircleSeries.connectSumAt_comm
      (by simpa using Ne.symm hab) _ _ W) (List.nodup_finRange _)]
  congr 1
  funext i W
  have h2 : 2 ≤ L.numCriticalPoints i := (isMorseCurves_curve hL).two_le_criticalCount i
  obtain ⟨k, hk⟩ : ∃ k, L.numCriticalPoints i / 2 = k + 1 :=
    ⟨L.numCriticalPoints i / 2 - 1, by omega⟩
  rw [← UnframedCircleSeries.connectSumAt_mul, hk, Nat.add_sub_cancel, pow_succ, ← mul_assoc,
    ← mul_pow, mul_comm h ν, hν, one_pow, one_mul]

/-- Isotopic Morse links have renormalised integrals that differ by the names that the isotopy
gives to the components. -/
theorem IsRenormalizedKontsevichIntegral.of_ambientIsotopy {L L' : Link} (hL' : L'.IsMorse)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
    (g : Fin L.numComponents → CircleReparam)
    (hψ : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((g i).toFun t))
    {Zt : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m}
    (hZt : L.IsRenormalizedKontsevichIntegral Zt) :
    L'.IsRenormalizedKontsevichIntegral fun m => ChordSpace.mapCircles e (Zt m) := by
  have hL : L.IsMorse := let ⟨_, _, hZ, _⟩ := hZt; hZ.1
  have hR := isMoveInvariant_normalizedIntegrals (n := L.numComponents)
    (fun _ => IsMorseCurves.exists_hasIntegral) (fun _ _ h _ hZ => h.hasIntegral hZ)
    (exists_zigzag_factor (fun _ _ h _ hZ => h.hasIntegral hZ) fun _ _ h _ hZ => h.hasIntegral hZ)
  refine (mem_normalizedIntegrals_link hL').1
    (mapCircles_mem_normalizedIntegrals e (isMorseCurves_curve hL') ?_)
  rw [← rel_of_ambientIsotopy hL hL' hR e ψ g hψ]
  exact (mem_normalizedIntegrals_link hL).2 hZt

end Link

namespace SpatialFramedLink

variable {F G : SpatialFramedLink} {e : Fin F.numComponents ≃ Fin G.numComponents}
  {J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}

/-- The framed integrals of Morse framed links carried onto one another by an isotopy differ only
by the names of the components. -/
theorem IsFramedKontsevichIntegral.of_isIsotopicVia (h : F.IsIsotopicVia G e)
    (hG : G.toLink.IsMorse) (hJ : F.IsFramedKontsevichIntegral J) :
    G.IsFramedKontsevichIntegral fun m => FramedChordSpace.mapCircles e (J m) := by
  obtain ⟨Z, H, ν, hZ, hH, hν, rfl⟩ := hJ
  obtain ⟨Zt, hZt⟩ :=
    (F.toLink.humpCorrection_bijective (Link.mk_zero_of_isKontsevichIntegral hH)).2 Z
  obtain ⟨ψ, g, hψ, -⟩ := id h
  obtain ⟨Z', H', hZ', hH', e'⟩ := Link.IsRenormalizedKontsevichIntegral.of_ambientIsotopy hG e ψ g
    hψ (Zt := Zt) ⟨Z, H, hZ, hH, hZt⟩
  obtain rfl := Kontsevich.isKontsevichIntegral_unique hH hH'
  refine ⟨Z', H, ν, hZ', hH, hν, ?_⟩
  rw [← hZt, ← e', Link.maximaCorrection_humpCorrection hZ.1 hν,
    Link.maximaCorrection_humpCorrection hG hν]
  have h1 : (fun m => ChordSpace.mapCircles e ((List.finRange F.numComponents).foldr
      (fun i => UnframedCircleSeries.connectSumAt (.inl i) ν) Zt m)) =
      (List.finRange G.numComponents).foldr
        (fun i => UnframedCircleSeries.connectSumAt (.inl i) ν)
        fun m => ChordSpace.mapCircles e (Zt m) :=
    foldr_finRange_rename e
      (fun Y m => ChordSpace.mapCircles (R := ℂ) e (Y m))
      (fun i => UnframedCircleSeries.connectSumAt (.inl i) ν)
      (fun i => UnframedCircleSeries.connectSumAt (.inl i) ν)
      (fun i Y => mapCircles_connectSumAt_series e i ν Y)
      (fun a b hab W => UnframedCircleSeries.connectSumAt_comm (by simpa using Ne.symm hab) _ _ W)
          Zt
  refine (foldr_finRange_rename e
    (fun Y m => FramedChordSpace.mapCircles (R := ℂ) e (Y m))
    (fun i => CircleChordSeries.connectSumAt (.inl i) (framingFactor (F.framingNumber i)))
    (fun i => CircleChordSeries.connectSumAt (.inl i) (framingFactor (G.framingNumber i)))
    (fun i Y => (CircleChordSeries.mapCircles_connectSumAt e i _ Y).trans (by
      rw [h.framingNumber_eq i]))
    (fun a b hab W => CircleChordSeries.connectSumAt_comm (by simpa using Ne.symm hab) _ _ W)
    _).trans (congrArg (fun Y => List.foldr _ Y (List.finRange G.numComponents))
      (funext fun m => ?_))
  show FramedChordSpace.mapCircles e (ChordSpace.deframeOnComponents _) = _
  rw [← ChordSpace.deframeOnComponents_mapCircles, ← h1]

/-- The modified integrals of Morse framed links carried onto one another by an isotopy differ
only by the names of the components. -/
theorem IsModifiedKontsevichIntegral.of_isIsotopicVia (h : F.IsIsotopicVia G e)
    (hG : G.toLink.IsMorse) (hJ : F.IsModifiedKontsevichIntegral J) :
    G.IsModifiedKontsevichIntegral fun m => FramedChordSpace.mapCircles e (J m) := by
  obtain ⟨J', H, ν, hJ', hH, hν, rfl⟩ := hJ
  exact ⟨_, H, ν, hJ'.of_isIsotopicVia h hG, hH, hν, foldr_finRange_rename e
    (fun Y m => FramedChordSpace.mapCircles (R := ℂ) e (Y m))
    (fun i => CircleChordSeries.connectSumAt (.inl i) ν.deframe)
    (fun i => CircleChordSeries.connectSumAt (.inl i) ν.deframe)
    (fun i Y => CircleChordSeries.mapCircles_connectSumAt e i _ Y)
    (fun a b hab W => CircleChordSeries.connectSumAt_comm (by simpa using Ne.symm hab) _ _ W) J'⟩

/-- Isotopic Morse framed links have equal modified integrals up to the names of the components. -/
theorem exists_equiv_modifiedKontsevichIntegral (h : F.IsIsotopic G) (hG : G.toLink.IsMorse)
    (hJ : F.IsModifiedKontsevichIntegral J)
    {J' : ∀ m, FramedChordSpace ℂ (Skeleton.circles G.numComponents) m}
    (hJ' : G.IsModifiedKontsevichIntegral J') :
    ∃ e : Fin F.numComponents ≃ Fin G.numComponents,
      J' = fun m => FramedChordSpace.mapCircles e (J m) :=
  let ⟨e, he⟩ := h
  ⟨e, G.isModifiedKontsevichIntegral_unique hJ' (hJ.of_isIsotopicVia he hG)⟩

end SpatialFramedLink

end Canon
