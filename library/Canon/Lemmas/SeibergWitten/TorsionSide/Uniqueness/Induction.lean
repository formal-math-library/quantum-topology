import Canon.Lemmas.SeibergWitten.TorsionSide.Uniqueness.Crossing

/-!
# The skein induction

A family of pieces, such as the exteriors of the links of diagrams, each with the class which is
one on every meridian, on which crossing changes are given by slope fillings and smoothings by
gluing a band piece: two valuations which agree on the bands and where no crossing is to be
changed agree on the whole family.
-/

open GroupRing

namespace SeibergWitten.TorsionSide.Valuation

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}} {D : Type*} (J τ : Valuation 𝒯) (piece : D → 𝒯.Piece)
  (cls : ∀ d, 𝒯.H (piece d) →+ ℤ)

/-- The geometry of a crossing: `d'` is `d` with the crossing changed and `d₀` is the smoothing.
The auxiliary knot is filled to give the exteriors of `d` and `d'` and, for the longitude, the
exterior of `d₀` glued to a band piece. -/
structure Crossing (d d' d₀ : D) where
  /-- The exterior of the link with the circle and the auxiliary knot. -/
  Z : 𝒯.Piece
  /-- Its classes. -/
  proj : 𝒯.H Z →+ ℤ × (ℤ × ℤ)
  nearlyAdmissible : SlopeFilling.NearlyAdmissible proj
  /-- The twist. -/
  q : ℤ
  q_ne_zero : q ≠ 0
  /-- The meridian filling of the circle. -/
  meridional : SlopeFilling Z proj (AddMonoidHom.snd ℤ ℤ)
  /-- The twisted filling of the circle. -/
  twisted : SlopeFilling Z proj (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ)
  /-- The longitudinal filling of the circle. -/
  longitudinal : SlopeFilling Z proj (AddMonoidHom.fst ℤ ℤ)
  /-- Filling the auxiliary knot gives `d`. -/
  fillOld : 𝒯.Filling meridional.piece (piece d)
  cls_fillOld : (cls d).comp (𝒯.fillIncl fillOld) = meridional.meridianHom
  /-- Filling the auxiliary knot gives `d'`. -/
  fillNew : 𝒯.Filling twisted.piece (piece d')
  cls_fillNew : (cls d').comp (𝒯.fillIncl fillNew) = twisted.meridianHom
  /-- The link in the manifold of the longitudinal filling. -/
  summed : 𝒯.Piece
  /-- Its class. -/
  summedCls : 𝒯.H summed →+ ℤ
  /-- Filling the auxiliary knot gives it. -/
  fillSmooth : 𝒯.Filling longitudinal.piece summed
  cls_fillSmooth : summedCls.comp (𝒯.fillIncl fillSmooth) = longitudinal.meridianHom
  /-- The band piece. -/
  band : 𝒯.Piece
  /-- It is glued to the exterior of the smoothing. -/
  gluing : 𝒯.Gluing (piece d₀) band summed
  cls_gluing : summedCls.comp (𝒯.incl₁ gluing) = cls d₀
  isAdmissible_smoothed : 𝒯.IsAdmissible (piece d₀) (cls d₀)
  isAdmissible_band : 𝒯.IsAdmissible band (summedCls.comp (𝒯.incl₂ gluing))

/-- A crossing on whose band piece the two valuations agree, with a series which is not zero. -/
structure CrossingData (d d' d₀ : D) extends Crossing piece cls d d' d₀ where
  band_agree : J.AgreeAlong τ band (summedCls.comp (𝒯.incl₂ gluing)) (AddMonoidHom.id ℤ)
  band_ne_zero : mapSeries (summedCls.comp (𝒯.incl₂ gluing))
    (τ.series band (summedCls.comp (𝒯.incl₂ gluing))) ≠ 0

variable {J τ piece cls}

/-- A slope filling filled once more to a piece with the class of the meridians. -/
private theorem agreeAlong_iff_of_fill {Z M : 𝒯.Piece} {π : 𝒯.H Z →+ ℤ × (ℤ × ℤ)}
    {slope : ℤ × ℤ →+ ℤ} (S : SlopeFilling Z π slope) (f : 𝒯.Filling S.piece M)
    {c : 𝒯.H M →+ ℤ} (hc : c.comp (𝒯.fillIncl f) = S.meridianHom) :
    J.AgreeAlong τ M c (AddMonoidHom.id ℤ) ↔
      J.AgreeAlong τ S.piece S.meridianHom (AddMonoidHom.id ℤ) := by
  rw [← agreeAlong_fill_iff f c, hc]
  rw [hc, AddMonoidHom.id_comp]
  have h : S.meridianHom = (sliceLevel 1 (0 : ℤ →+ ℤ)).comp S.proj := by
    refine AddMonoidHom.ext fun x => ?_
    simp [SlopeFilling.meridianHom]
  rw [h]
  exact S.isAdmissible 1 0 (by simp)

variable {d d' d₀ : D}

/-- If the valuations agree on the smoothing they agree on one side of the crossing if and only
if they agree on the other. -/
theorem CrossingData.agreeAlong_iff (C : CrossingData J τ piece cls d d' d₀)
    (h₀ : J.AgreeAlong τ (piece d₀) (cls d₀) (AddMonoidHom.id ℤ)) :
    J.AgreeAlong τ (piece d) (cls d) (AddMonoidHom.id ℤ) ↔
      J.AgreeAlong τ (piece d') (cls d') (AddMonoidHom.id ℤ) := by
  rw [agreeAlong_iff_of_fill _ _ C.cls_fillOld, agreeAlong_iff_of_fill _ _ C.cls_fillNew]
  refine (agreeAlong_crossing_iff C.nearlyAdmissible C.meridional C.twisted C.longitudinal ?_).symm
  rw [← agreeAlong_iff_of_fill _ _ C.cls_fillSmooth]
  refine agreeAlong_glue C.gluing C.summedCls ?_ C.isAdmissible_band ?_ C.band_agree
  · rw [C.cls_gluing]
    exact C.isAdmissible_smoothed
  · rwa [C.cls_gluing]

/-- If the valuations agree on both sides of a crossing they agree on the smoothing. -/
theorem CrossingData.agreeAlong_smoothed (C : CrossingData J τ piece cls d d' d₀)
    (h : J.AgreeAlong τ (piece d) (cls d) (AddMonoidHom.id ℤ))
    (h' : J.AgreeAlong τ (piece d') (cls d') (AddMonoidHom.id ℤ)) :
    J.AgreeAlong τ (piece d₀) (cls d₀) (AddMonoidHom.id ℤ) := by
  rw [← C.cls_gluing]
  refine agreeAlong_of_glue C.gluing C.summedCls ?_ C.isAdmissible_band C.band_ne_zero
    C.band_agree ?_
  · rw [C.cls_gluing]
    exact C.isAdmissible_smoothed
  rw [agreeAlong_iff_of_fill _ _ C.cls_fillSmooth]
  exact agreeAlong_smoothing C.nearlyAdmissible C.meridional C.twisted C.longitudinal
    C.q_ne_zero ((agreeAlong_iff_of_fill _ _ C.cls_fillOld).1 h)
    ((agreeAlong_iff_of_fill _ _ C.cls_fillNew).1 h')

/-- The split unlinks: each is the smoothing of a crossing both of whose sides are the unlink
with one component less, so agreement on the unknot gives agreement on all. -/
theorem agreeAlong_unlink (unlink : ℕ → D)
    (base : J.AgreeAlong τ (piece (unlink 0)) (cls (unlink 0)) (AddMonoidHom.id ℤ))
    (split : ∀ n, Nonempty (CrossingData J τ piece cls (unlink n) (unlink n) (unlink (n + 1)))) :
    ∀ n, J.AgreeAlong τ (piece (unlink n)) (cls (unlink n)) (AddMonoidHom.id ℤ)
  | 0 => base
  | n + 1 => (split n).some.agreeAlong_smoothed (agreeAlong_unlink unlink base split n)
      (agreeAlong_unlink unlink base split n)

/-- **The skein induction**: if every diagram with a crossing to change has a crossing whose
change lowers the number `bad` and keeps the number of crossings, and whose smoothing has fewer
crossings, and the valuations agree on the diagrams with none to change, they agree on all. -/
theorem agreeAlong_of_crossingData (crossings bad : D → ℕ)
    (base : ∀ d, bad d = 0 → J.AgreeAlong τ (piece d) (cls d) (AddMonoidHom.id ℤ))
    (step : ∀ d, bad d ≠ 0 → ∃ d' d₀, bad d' < bad d ∧ crossings d' = crossings d ∧
      crossings d₀ < crossings d ∧ Nonempty (CrossingData J τ piece cls d d' d₀)) (d : D) :
    J.AgreeAlong τ (piece d) (cls d) (AddMonoidHom.id ℤ) := by
  by_cases hd : bad d = 0
  · exact base d hd
  · obtain ⟨d', d₀, hbad, hcross, hsmall, ⟨C⟩⟩ := step d hd
    exact (C.agreeAlong_iff (agreeAlong_of_crossingData crossings bad base step d₀)).2
      (agreeAlong_of_crossingData crossings bad base step d')
  termination_by (crossings d, bad d)
  decreasing_by
  · exact Prod.Lex.left _ _ hsmall
  · rw [hcross]
    exact Prod.Lex.right _ hbad

end SeibergWitten.TorsionSide.Valuation
