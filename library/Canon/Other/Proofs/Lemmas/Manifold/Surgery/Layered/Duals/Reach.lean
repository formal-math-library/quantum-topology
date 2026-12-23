import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CurveWord

/-!
# Curves carried to one another keeping a given curve

Inside an open set, a curve is carried to another, relative to a curve `y`, by a word of positive
twists along non-separating curves equal to `y` or off it, followed by an isotopy inside the set;
both keep the points of `y`.

## Main definitions

* `IsDualLetter o U y b`: a letter which may be used;
* `CarriedKeeping o U y a c`: the relation, an equivalence.

## Main results

* `CarriedKeeping.trans`, `CarriedKeeping.symm`
* `CarriedKeeping.of_twist`: one twist and one isotopy.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A positive band with non-separating core in `U`, equal to `y` or off it, whose twist moves no
point outside `U` and keeps the points of `y`. -/
def IsDualLetter (o : ManifoldOrientation (𝓡 2) F) (U : Set F) (y : SimpleClosedCurve (𝓡 2) F)
    (b : SignedBand F) : Prop :=
  b.IsPositive o ∧ IsPreconnected b.core.rangeᶜ ∧ EqOn b.twist id Uᶜ ∧
    b.twist '' y.range = y.range ∧ b.core.range ⊆ U ∧
      (b.core.range = y.range ∨ Disjoint b.core.range y.range)

/-- A word of such letters and an isotopy inside `U` keeping the points of `y` carry the points of
`a` to those of `c`. -/
def CarriedKeeping (o : ManifoldOrientation (𝓡 2) F) (U : Set F)
    (y a c : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ u : List (SignedBand F), (∀ l ∈ u, IsDualLetter o U y l) ∧
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' y.range = y.range ∧
      h '' (TwistWord.toDiffeomorph u '' a.range) = c.range

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A conjugate of an isotopy inside a set by a diffeomorphism keeping the set is one. -/
theorem IsIsotopicToIdIn.conj {U : Set F} {h : F → F} (hh : IsIsotopicToIdIn (𝓡 2) U h)
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (hφ : φ '' U = U) :
    IsIsotopicToIdIn (𝓡 2) U (φ ∘ h ∘ φ.symm) := by
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, K, hK, hKU, hfix⟩ := hh
  refine ⟨fun t => φ.symm.trans ((Φ t).trans φ),
    φ.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd))),
    φ.contMDiff.comp (hΦ'.comp (contMDiff_fst.prodMk (φ.symm.contMDiff.comp contMDiff_snd))),
    fun x => ?_, rfl, φ '' K, hK.image φ.contMDiff.continuous, hφ ▸ image_mono hKU,
    fun t x hx => ?_⟩
  · change φ (Φ 0 (φ.symm x)) = x
    rw [h0, φ.apply_symm_apply]
  · change φ (Φ t (φ.symm x)) = x
    rw [hfix t _ fun hm => hx ⟨_, hm, φ.apply_symm_apply x⟩, φ.apply_symm_apply]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The inverse of a diffeomorphism which keeps a set keeps it. -/
theorem image_symm_eq_of_image_eq (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) {S : Set F} (h : φ '' S = S) :
    φ.symm '' S = S := by
  conv_lhs => rw [← h, image_image]
  simp only [φ.symm_apply_apply, image_id']

variable {o : ManifoldOrientation (𝓡 2) F} {U : Set F} {y : SimpleClosedCurve (𝓡 2) F}

namespace IsDualLetter

/-- The inverse letter may be used as well. -/
theorem inverse {b : SignedBand F} (hb : IsDualLetter o U y b) :
    IsDualLetter o U y b.inverse := by
  obtain ⟨hp, hns, hfix, hy, hU, hcore⟩ := hb
  have hinv : ∀ p, b.inverse.twist p = b.twist.symm p := fun p => by
    simpa [TwistWord.toDiffeomorph] using TwistWord.toDiffeomorph_reverse [b] p
  refine ⟨hp, hns, fun p hp => ?_, ?_, hU, hcore⟩
  · exact (hinv p).trans (b.twist.symm_apply_eq.2 (hfix hp).symm)
  · conv_lhs => rw [← hy, image_image]
    simp only [hinv, b.twist.symm_apply_apply, image_id']

/-- A twist along a band in `U` about `y`, or about a curve off `y` with the band off `y`, is the
twist of such a letter when its core crosses some curve once. -/
theorem exists_twist_eq [ConnectedSpace F] {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (heU : range e ⊆ U)
    (hcore : range (fun x => e (x, 0)) = y.range ∨ Disjoint (range e) y.range)
    {c g : SimpleClosedCurve (𝓡 2) F} (hc : ∀ x, e (x, 0) = c x) (ht : c.IsTransverse g)
    (h1 : (c.range ∩ g.range).ncard = 1) (ε : ℤˣ) :
    ∃ b : SignedBand F, IsDualLetter o U y b ∧ ∀ p, b.twist p = Band.twist e ε p := by
  obtain ⟨b, hb, -, hbc, hbt, -⟩ := SignedBand.exists_isPositive o he ε
  have hbc' : b.core.range = c.range := hbc.trans (congrArg range (funext hc))
  refine ⟨b, ⟨hb, ?_, fun p hp => (hbt p).trans (Band.twist_of_notMem (fun h => hp (heU h)) _),
    ?_, ?_, ?_⟩, hbt⟩
  · rw [hbc', compl_eq_univ_sdiff]
    exact isPreconnected_diff_of_odd o isOpen_univ isPreconnected_univ (subset_univ _)
      (subset_univ g.range) ht (h1 ▸ odd_one)
  · rw [show (b.twist : F → F) = Band.twist e ε from funext hbt]
    rcases hcore with hy | hy
    · have key : ∀ x : ℝ, Band.twist e ε (e (x, 0)) = e (x + (ε : ℤ) * Band.step 0, 0) :=
        fun x => Band.twist_apply he _ (x, 0)
      rw [← hy]
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨_, (key x).symm⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, ⟨x - (ε : ℤ) * Band.step 0, rfl⟩, by rw [key, sub_add_cancel]⟩
    · exact (image_congr fun p hp => Band.twist_of_notMem (disjoint_right.1 hy hp) _).trans
        (image_id' _)
  · rw [hbc]
    exact (range_comp_subset_range (fun x : ℝ => (x, (0 : ℝ))) e).trans heU
  · rw [hbc]
    exact hcore.imp id fun h => h.mono_left (range_comp_subset_range (fun x : ℝ => (x, (0 : ℝ))) e)

end IsDualLetter

/-- The composite of letters which may be used moves no point outside the set and keeps the points
of `y`. -/
theorem toDiffeomorph_keeps {u : List (SignedBand F)} (hu : ∀ l ∈ u, IsDualLetter o U y l) :
    EqOn (TwistWord.toDiffeomorph u) id Uᶜ ∧
      TwistWord.toDiffeomorph u '' y.range = y.range := by
  induction u with
  | nil => exact ⟨fun _ _ => rfl, image_id _⟩
  | cons b u ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    obtain ⟨-, -, hfix, hy, -⟩ := hu b List.mem_cons_self
    refine ⟨fun p hp => ?_, ?_⟩
    · change TwistWord.toDiffeomorph u (b.twist p) = p
      rw [hfix hp]
      exact ih₁ hp
    · change (TwistWord.toDiffeomorph u ∘ b.twist) '' y.range = y.range
      rw [image_comp, hy, ih₂]

namespace CarriedKeeping

variable {a b c : SimpleClosedCurve (𝓡 2) F}

/-- An isotopy inside the set keeping `y` carries as much. -/
theorem of_isotopy {h : F → F} (hh : IsIsotopicToIdIn (𝓡 2) U h) (hy : h '' y.range = y.range)
    (him : h '' a.range = c.range) : CarriedKeeping o U y a c :=
  ⟨[], by simp, h, hh, hy, by
    rw [show ⇑(TwistWord.toDiffeomorph ([] : List (SignedBand F))) = id from rfl, image_id, him]⟩

/-- Curves with the same points. -/
theorem of_range_eq (h : a.range = c.range) : CarriedKeeping o U y a c :=
  of_isotopy IsIsotopicToIdIn.id (image_id _) (by rw [image_id, h])

/-- The relation depends on the points of the three curves only. -/
theorem congr_range {a' c' y' : SimpleClosedCurve (𝓡 2) F} (h : CarriedKeeping o U y a c)
    (ha : a.range = a'.range) (hc : c.range = c'.range) (hy : y.range = y'.range) :
    CarriedKeeping o U y' a' c' := by
  obtain ⟨u, hu, k, hk, hky, him⟩ := h
  exact ⟨u, fun l hl => by simpa only [IsDualLetter, hy] using hu l hl, k, hk, hy ▸ hky,
    by rw [← ha, ← hc, him]⟩

/-- One letter, followed by an isotopy inside the set keeping `y`. -/
theorem of_twist {l : SignedBand F} (hl : IsDualLetter o U y l) {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) U h) (hy : h '' y.range = y.range)
    (him : h '' (l.twist '' a.range) = c.range) : CarriedKeeping o U y a c :=
  ⟨[l], by simpa using hl, h, hh, hy, him⟩

/-- The relation is transitive. -/
theorem trans (h₁ : CarriedKeeping o U y a b) (h₂ : CarriedKeeping o U y b c) :
    CarriedKeeping o U y a c := by
  obtain ⟨u, hu, h, hh, hhy, hab⟩ := h₁
  obtain ⟨v, hv, k, hk, hky, hbc⟩ := h₂
  set T := TwistWord.toDiffeomorph v
  obtain ⟨hT, hTy⟩ : EqOn T id Uᶜ ∧ T '' y.range = y.range := toDiffeomorph_keeps hv
  refine ⟨u ++ v, fun l hl => (List.mem_append.1 hl).elim (hu l) (hv l), k ∘ (T ∘ h ∘ T.symm),
    hk.comp (hh.conj T (image_eq_of_eqOn_compl T.bijective hT)), ?_, ?_⟩
  · rw [image_comp, image_comp, image_comp,
      image_symm_eq_of_image_eq T hTy,
      hhy, hTy, hky]
  · rw [← hbc, ← hab, image_comp k]
    congr 1
    rw [image_image, image_image, image_image]
    exact image_congr fun p _ => by
      simp only [comp_apply, TwistWord.toDiffeomorph_append, T, T.symm_apply_apply]

/-- The relation is symmetric. -/
theorem symm (h₁ : CarriedKeeping o U y a c) : CarriedKeeping o U y c a := by
  obtain ⟨u, hu, h, hh, hhy, hac⟩ := h₁
  set T := TwistWord.toDiffeomorph u
  obtain ⟨hT, hTy⟩ : EqOn T id Uᶜ ∧ T '' y.range = y.range := toDiffeomorph_keeps hu
  obtain ⟨g, hg, hl, -⟩ := hh.exists_inverse
  have hgy : g '' y.range = y.range := by
    conv_lhs => rw [← hhy]
    exact hl.image_image _
  have hTU : T.symm '' U = U := image_symm_eq_of_image_eq T (image_eq_of_eqOn_compl T.bijective hT)
  refine ⟨u.reverse.map SignedBand.inverse, fun l hl' => ?_, T.symm ∘ g ∘ T.symm.symm,
    hg.conj T.symm hTU, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl'
    exact (hu b (List.mem_reverse.1 hb)).inverse
  · change (T.symm ∘ g ∘ T) '' y.range = y.range
    rw [image_comp, image_comp, hTy, hgy]
    exact image_symm_eq_of_image_eq T hTy
  · rw [← hac, image_image, image_image, image_image]
    refine (image_congr fun p _ => ?_).trans (image_id' _)
    change T.symm (g (T (TwistWord.toDiffeomorph (u.reverse.map SignedBand.inverse) (h (T p))))) = p
    rw [TwistWord.toDiffeomorph_reverse]
    rw [T.apply_symm_apply, hl, T.symm_apply_apply]

end CarriedKeeping

end Canon
