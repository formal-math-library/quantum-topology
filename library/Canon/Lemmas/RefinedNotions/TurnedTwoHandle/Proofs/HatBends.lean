/-
Bends of pairs of handlebodies and exchanges in the hat flavour.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.DiscRegions
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatNecks
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SewnSurgeries

/-!
# Bends and exchanges in the hat flavour

Circles of the three handlebodies of an exchange are pushed off a disc that falls into the region of
the basepoint.  The triangle maps of the circles commute with those on the surface with a torus in
the place of the disc.  So the morphisms of exchanges in the hat flavour commute with the bends that
give both handlebodies one more handle.

## Main results

* `RefinedNotions.haveUpperNecks_hat`: short necks with commuting squares.
* `RefinedNotions.IsHatFamily.exists_motion`: circles off a disc.
* `RefinedNotions.IsHatFamily.addCircle`: circles on the surface with a torus in the place of a disc.
* `RefinedNotions.comp_hatHom`: bends commute with exchanges.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open BasedSurface FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

/-- A shrunk disc has the same centre. -/
theorem point_eq_of_isShrunkCoordinate {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {c c₀ : BoundaryCoordinates X 1} {l : ℝ} (h : IsShrunkCoordinate c c₀ l) :
    c.point 0 = c₀.point 0 :=
  (c₀.coord 0).injOn ((h.mem_source _).1 (c.point_mem 0)).1 (c₀.point_mem 0) <| by
    rw [h.coord_eq _ (c.point_mem 0), c.coord_point 0, mul_zero, c₀.coord_point 0]

/-- **Short necks with commuting squares** of hat complexes. -/
theorem haveUpperNecks_hat [Fact (1 ≤ (3 : ℝ≥0∞))] {E : PointedDiagram} {N : NeckPlace E}
    {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
    {a : Fin 3 → CircleFamily E} {H : AreFamilies E a} {m : Fin E.k}
    {V : ∀ i j, Set (H.multi.Generator i j)} (hk : E.k = 1) (hD : H.multi.IsAdmissible)
    (hw : ∀ m, E.w m ∈ connectedComponentIn (⋃ i, Manifold3.circleSet (a i))ᶜ (N.coord.point 0))
    (hV : ∀ i j (hij : i < j), IsClassClosed (H.multi.pair i j hij.ne) (V i j))
    (htop : ∀ Z (Δ : MultiAnalyticData H.multi) R,
      (markedMultiData Z Δ).IsRegularPath 3 1 2 (by decide) R → ∃ θ,
        IsTopGenerator (range ∘ (markedMulti H.multi Z).curve 1)
          (range ∘ (markedMulti H.multi Z).curve 2) ((markedMulti H.multi Z).w m) R θ) :
    HaveUpperNecks N hc H m .hat V :=
  fun ha _ haM hM _ hΔ _ hZ _ _ hP hQ =>
    frequently_exists_upperNecks_hat (N.ofFamilies H ha) hc hk hD hw hV
      (M := NeckPlace.ofFamilies _ H haM) hM hΔ hZ (htop _ _) hP hQ

section Families

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {P Q : BodyPair F} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
include hk hd

/-- **Circles of the three handlebodies are pushed off a closed disc** that falls into the region of
the basepoint. -/
theorem IsHatFamily.exists_motion {n : ℕ} {a : Fin n → CircleFamily E} {σ : Fin n → Fin 3}
    (ha : IsHatFamily d m P Q a σ) (L : NeckPlace E) : ∃ X : SurfaceMotion E, X.IsTrivial ∧
      IsHatFamily d m P Q (fun i => X.family (a i)) σ ∧
        (∀ i j t, X.family (a i) j t ∉ L.closedDisc) ∧ ∀ m, E.w m ∈
          connectedComponentIn (⋃ i, Manifold3.circleSet (X.family (a i)))ᶜ (L.coord.point 0) := by
  obtain ⟨X, hX, hoff, hw⟩ := exists_motion_closedDisc hk L ha.admissible.choose.isDiagramFamily
  have c₁ := carries_pair_of_isTrivial hk hd hX (P := P)
  have c₂ := carries_pair_of_isTrivial hk hd hX (P := Q)
  refine ⟨X, hX, ⟨(isAdmissibleFamily_iff hk 0).2 (((isAdmissibleFamily_iff hk 0).1
    ha.admissible).map X fun i => ?_), c₁.setting ha.fst, c₂.setting ha.snd⟩, hoff, hw⟩
  fin_cases i
  exacts [c₁.lower .refl, c₁.upper .refl, c₂.upper .refl]

variable {F' : BasedSurface} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base} (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) {P' Q' : BodyPair F'}
  (hP : BodyPair.bend K e (BodyPair.move β P) = P')
  (hQ : BodyPair.bend K e (BodyPair.move β Q) = Q')
include hd' hK he hβ hP hQ

/-- **One more circle on a torus** for each of the families. -/
theorem IsHatFamily.addCircle (h : Q.lower = P.lower) {a : Fin 3 → CircleFamily E}
    (ha : IsHatFamily d m P Q a ![0, 1, 2]) (hm : ∀ i, N.Misses (a i))
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} {δ : Fin 3 → Circle → AngleTorus}
    (hσ : IsTorusMotion σ) (hδ : IsTorusSystem δ)
    (hr : range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper])
    (hδ' : AreTorusGuarded δ) : IsHatFamily (E := N.model hc) d' m P' Q'
      (fun i => N.addCircle hc (a i) (δ i)) ![0, 1, 2] := by
  have h' : Q'.lower = P'.lower := by
    rw [← hP, ← hQ]
    exact congrArg K.addCut (congrArg (Subgroup.map β.loops) h)
  have hs : ∀ j, ∀ i ∈ ![0, 1, 2] ⁻¹' {j}, AreEquivalentFamilies (E.w m) (exchangeSides d m P Q j)
      (a i) → AreEquivalentFamilies ((N.model hc).w m)
        (exchangeSides (E := N.model hc) d' m P' Q' j) (N.addCircle hc (a i) (δ i)) := by
    rintro _ i rfl
    exact fun h => N.areEquivalentFamilies_of_range_eq (areEquivalentFamilies_exchangeSides hk hd
      hd' hK he hβ hP hQ hm hσ i (ha.admissible.choose.isDiagramFamily i) h)
        ((ha.admissible.choose.addCircle N hc hm hδ).isDiagramFamily i) (congrFun hr i)
  obtain ⟨χ, hχ, h₁⟩ := ha.fst
  obtain ⟨χ', hχ', h₂⟩ := ha.snd
  obtain ⟨κ, ho, -, hκ⟩ := exists_isPairingOver hc hk hK hβ hχ
  obtain ⟨κ', ho', -, hκ'⟩ := exists_isPairingOver hc hk hK hβ hχ'
  exact ⟨ha.admissible.addCircle hk N hc hm hδ hδ' fun i _ => hs _ i rfl,
    ⟨κ, hP ▸ hκ e, h₁.addCircle N hc hm ho hδ hδ' (hs 0) (hs 1)⟩,
    ⟨κ', hQ ▸ hκ' e, h₂.addCircle N hc hm ho' hδ hδ' (by rw [h, h']; exact hs 0) (hs 2)⟩⟩

end Families

/-- **Bends of pairs commute with exchanges** of the second handlebody, in the hat flavour. -/
theorem comp_hatHom {F F' : BasedSurface} {E : PointedDiagram}
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {L₀ L N : NeckPlace E}
    {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
    {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base}
    [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
    (hK : K.curve.range = d' '' (newMap c '' range torusLower))
    (he : e.curve.range = d' '' (newMap c '' range torusUpper))
    (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
    (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) {P Q : BodyPair F} {P' Q' : BodyPair F'}
    {hP : BodyPair.bend K e (BodyPair.move β P) = P'}
    {hQ : BodyPair.bend K e (BodyPair.move β Q) = Q'} (h : IsUpperExchange P Q)
    (h' : IsUpperExchange P' Q') {v : PairVertex d m .hat P}
    {v' : PairVertex (E := N.model hc) d' m .hat P'} {w : PairVertex d m .hat Q}
    {w' : PairVertex (E := N.model hc) d' m .hat Q'} {b b₁}
    (hb : IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ hatHom (E := N.model hc) hk hd' h' v' w' = hatHom hk hd h v w ≫ b₁ := by
  obtain ⟨a, ha⟩ := exists_isHatFamily hk hd h
  obtain ⟨X, -, ha, hoff, hw⟩ := ha.exists_motion hk hd L₀
  have H := isHatExchange_of_isAdmissibleFamily hk hd h ha.admissible
  have hF := ha.admissible.choose
  have hX := isExchangeClass_isHatFamily hk hd h
  refine IsPairBend.comp_exchangeHom hk hd hd' hK he hβ hL₀ hL hX
    (isExchangeClass_isHatFamily (E := N.model hc) hk hd' h') _ _ hF ha hoff
    (fun hm {σ} hσ hδ hδ' => ha.addCircle hk hd hd' hK he hβ hP hQ h.lower_eq hm hσ hδ rfl hδ')
    (haveUpperNecks_hat hk H.admissible ?_ (fun i j hij => ?_)
      ((hX.isExchanged ha).isTopCorner hF).top) hb hb₁
  · rwa [point_eq_of_isShrunkCoordinate hL, point_eq_of_isShrunkCoordinate hL₀]
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    exacts [H.fst.closed 0 rfl 1 rfl (by decide), H.snd.closed 0 rfl 2 rfl (by decide),
      isClassClosed_torsionGenerators (D := hF.multi) (a := 1) (b := 2) m (by decide)]

end RefinedNotions

end
