/-
The signs with which a diffeomorphism carries the discs over curves of marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.CarriedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.DiscCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.NearbyDiscs

/-!
# Carried signs over curves of marked surfaces

A diffeomorphism carries the signed discs of one diagram to those of another one, up to signs of the
generators.  Along a curve of marked surfaces these signs are constant, up to signs of the classes.

## Main result

* `RefinedNotions.SignedNaturality.IsCarrySign.eventually_mul_eq`: the signs are constant.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation FurtherTheory.FloerNaturality
open FloerAnalysis.SymFamily FloerAnalysis.Orientation FurtherProofs.FloerNaturality
open FarFloer.Signs FarFloer.Sutured
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Image

variable {N : ℕ} {M : MultiDiagram N} {i j : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface} (T : NearbyMulti Δ c) (a : ℝ)
  {A : Set (Fin M.d → Circle → (c 0).Carrier)}
  {A' : Set (Fin M.d → Circle → (c (T.time a)).Carrier)}

/-- The character of the image of a class of discs between any common points. -/
theorem disc_classTwist_classImage (V : C(M.Surface, Circle))
    (hi : (markedMulti M (c 0)).curve i ∈ A ↔ (markedMulti M (c (T.time a))).curve i ∈ A')
    (hj : (markedMulti M (c 0)).curve j ∈ A ↔ (markedMulti M (c (T.time a))).curve j ∈ A')
    {x y : (markedMulti M (c 0)).Generator i j}
    (φ : Cls ((markedMulti M (c 0)).curve i) ((markedMulti M (c 0)).curve j) x y) :
    (classTwist (V.comp ((c (T.time a)).map.toHomeomorph.symm :
        C((c (T.time a)).Carrier, M.Surface))) A').disc
        (x := intersectionImage (T.image_torus a i) (T.image_torus a j) x)
        (x' := intersectionImage (T.image_torus a i) (T.image_torus a j) y)
        (classImage (T.image_torus a i) (T.image_torus a j) rfl rfl φ) =
      (classTwist (V.comp ((c 0).map.toHomeomorph.symm : C((c 0).Carrier, M.Surface))) A).disc
        φ := by
  obtain ⟨x, rfl⟩ := (markedPoint M (c 0) i j).surjective x
  obtain ⟨y, rfl⟩ := (markedPoint M (c 0) i j).surjective y
  refine Eq.trans ?_ (disc_classTwist_imageClass T a V hi hj φ)
  have key : ∀ {x' y' : (markedMulti M (c (T.time a))).Generator i j}
      (hx : T.map a (markedPoint M (c 0) i j x).1 = x'.1)
      (hy : T.map a (markedPoint M (c 0) i j y).1 = y'.1) (χ : ClassCharacter _ _),
      χ.disc (x := intersectionImage (T.image_torus a i) (T.image_torus a j) _)
        (x' := intersectionImage (T.image_torus a i) (T.image_torus a j) _)
        (classImage (T.image_torus a i) (T.image_torus a j) rfl rfl φ) =
      χ.disc (x := x') (x' := y') (classImage (T.image_torus a i) (T.image_torus a j) hx hy φ) := by
    intro x' y' hx hy χ
    obtain rfl : x' = intersectionImage (T.image_torus a i) (T.image_torus a j) _ :=
      Subtype.ext hx.symm
    obtain rfl : y' = intersectionImage (T.image_torus a i) (T.image_torus a j) _ :=
      Subtype.ext hy.symm
    rfl
  exact key (T.map_markedPoint a i j x) (T.map_markedPoint a i j y) _

end Image

variable {D D' : PointedDiagram} {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
  {W : C(D.Surface, Circle)} {W' : C(D'.Surface, Circle)}

/-- **Carried signs are constant** along curves of marked surfaces. -/
theorem IsCarrySign.eventually_mul_eq (hd : IsCarriedDiagram D D' Φ) (A' : AnalyticData D')
    {c : ℝ → MarkedSurface D'.Surface} (hc : IsSurfaceFamily univ fun t => (c t).map)
    {ε : D.Generator → ℤˣ}
    (hε : IsCarrySign D D' Φ (markedThrough hd.surface (c 0)) (c 0) W W' ε) :
    ∀ᶠ t in 𝓝 0, ∀ ε', IsCarrySign D D' Φ (markedThrough hd.surface (c t)) (c t) W W' ε' →
      ∀ x y : D.Generator, joinedPoints _ _ (markedGenerator D (markedThrough hd.surface (c 0)) x)
        (markedGenerator D (markedThrough hd.surface (c 0)) y) → ε x * ε' x = ε y * ε' y := by
  have e := hd.d_eq
  obtain ⟨π, ρ, hπ, hρ⟩ := hd.exists_equiv_circles
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  obtain rfl : d' = D.d := e
  obtain ⟨T⟩ := nonempty_nearbyMulti (Δ := twoFamiliesData A') hc
  refine T.eventually_of ?_
  have H₂ := T.areMovingFamilies injective_id
  let E : PointedDiagram := ⟨g', k', D.d, hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud',
    htr', hwi', hwn', hlc', huc'⟩
  let C : ∀ t, Fin 2 → Fin D.d → Circle → (c t).Carrier := fun t =>
    (markedMulti (twoFamilies D) (markedThrough hd.surface (c t))).curve
  let C₂ : ∀ t, Fin 2 → Fin D.d → Circle → (c t).Carrier := fun t =>
    (markedMulti (twoFamilies E) (c t)).curve
  have hα : ∀ t k, CarriesCircles (Diffeomorph.refl 𝓘(ℂ) (c t).Carrier ∞) (C t k) (C₂ t k) := by
    have key : ∀ t {u : Fin D.d → Circle → D.Surface} {v : Fin D.d → Circle → S'}
        {π : Fin D.d ≃ Fin D.d}, (∀ i, range (v i) = range (Φ ∘ u (π i))) →
        CarriesCircles (Diffeomorph.refl 𝓘(ℂ) (c t).Carrier ∞) (fun i => (c t).map ∘ Φ ∘ u i)
          fun i => (c t).map ∘ v i := fun t u v π h => ⟨π, fun k => by
      rw [range_comp, h, ← range_comp]
      exact (image_id _).symm⟩
    exact fun t => Fin.forall_fin_two.2 ⟨key t hπ, key t hρ⟩
  have hcr : ∀ t, AreCrossing (C t) := fun t =>
    ⟨isSmoothFamily_curve (markedMulti (twoFamilies D) (markedThrough hd.surface (c t))),
      fun i j hij => (markedMulti (twoFamilies D) (markedThrough hd.surface (c t))).transverse i j
        hij.ne, fun i j l hij hjl => by omega⟩
  have H : AreMovingFamilies (fun a => (c 0).map.symm.trans (c (T.time a)).map) T.map (C 0)
      (fun a => C (T.time a)) 0 := by
    refine ⟨hcr 0, fun a => hcr _, fun a i k => ?_, fun a i x hx => ?_, H₂.pullback_eq,
      H₂.contDiffOn⟩
    · exact funext fun s => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply _).symm
    · exact H₂.map_eq a i x ((hα 0 i).torus_eq ▸ hx)
  have h01 : (0 : Fin 2) < 1 := by decide
  have hpath := fun t => ((markedMultiData (c t) (twoFamiliesData A')).pairData 0 1
    h01.ne).toNearlySymmetricData.isPath_complexStructurePath
  have ht : ∀ᶠ a in 𝓝 0, IsTamedPath (torus (range ∘ C 0 0)) (torus (range ∘ C 0 1))
      (pullbackPath (T.map a) (complexPath _ _)) :=
    (T.eventually_isTamedPath h01.ne).mono fun a ha => by
      rw [← (hα 0 0).torus_eq, ← (hα 0 1).torus_eq]
      exact ha _ (hpath _)
  have ht' : ∀ a, IsTamedPath (torus (range ∘ C (T.time a) 0)) (torus (range ∘ C (T.time a) 1))
      (complexPath _ _) := fun a => by
    rw [← (hα _ 0).torus_eq, ← (hα _ 1).torus_eq]
    exact isTamedPath_of_isPath (hpath _)
  let V : ∀ t, C((c t).Carrier, Circle) := fun t => W.comp
    ((markedThrough hd.surface (c t)).map.symm.toHomeomorph :
      C((markedThrough hd.surface (c t)).Carrier, D.Surface))
  let V' : ∀ t, C((c t).Carrier, Circle) := fun t => W'.comp
    ((c t).map.symm.toHomeomorph : C((c t).Carrier, S'))
  have hid : ∀ {t ε}, IsCarrySign D E Φ (markedThrough hd.surface (c t)) (c t) W W' ε →
      HasCarriedSigns (id : (c t).Carrier → (c t).Carrier) (C t 0) (C t 1)
        (classTwist (V t) {C t 0})
        (ε ∘ (markedGenerator D (markedThrough hd.surface (c t))).symm) (C₂ t 0) (C₂ t 1)
        (classTwist (V' t) {C₂ t 0}) := by
    rintro t ε ⟨κ, hκ, h⟩
    obtain rfl : κ = id := funext_map (D := D) hκ fun _ => rfl
    exact h
  have hg : ∀ a (x : D.Generator),
      intersectionImage (H.image_torus a 0) (H.image_torus a 1)
        (markedGenerator D (markedThrough hd.surface (c 0)) x) =
      markedGenerator D (markedThrough hd.surface (c (T.time a))) x := fun a x => by
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
    have e : ∀ t, (markedGenerator D (markedThrough hd.surface (c t)) x).1 =
        SymmetricProductSpace.mk fun k => (c t).map (Φ (q k)) := fun t =>
      (congrArg (symmetricHomeomorph (markedThrough hd.surface (c t)).map) hq.symm).trans
        (symmetricMap_mk _ q)
    refine Subtype.ext ((H.map_eq a 0 _ (markedGenerator D (markedThrough hd.surface (c 0))
      x).2.1).trans ((congrArg _ (e 0)).trans (((symmetricMap_mk _ _).trans ?_).trans (e _).symm)))
    exact congrArg _ (funext fun k => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply _))
  have := D.finite_generator
  have key : ∀ x y : D.Generator, ∀ᶠ a in 𝓝 0, ∀ ε',
      IsCarrySign D E Φ (markedThrough hd.surface (c (T.time a))) (c (T.time a)) W W' ε' →
      joinedPoints _ _ (markedGenerator D (markedThrough hd.surface (c 0)) x)
        (markedGenerator D (markedThrough hd.surface (c 0)) y) → ε x * ε' x = ε y * ε' y := by
    intro x y
    by_cases hxy : joinedPoints _ _ (markedGenerator D (markedThrough hd.surface (c 0)) x)
        (markedGenerator D (markedThrough hd.surface (c 0)) y)
    · obtain ⟨φ⟩ := id hxy
      have hf := (hcr 0).isSmoothFamily
      obtain ⟨F, hF⟩ := exists_framedTori (hf 0).1 (hf 1).1 ((hcr 0).crosses 0 1 h01) (hf 0).2
        (hf 1).2
      obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts_tori (hf 0).1 (hf 1).1
        ((hcr 0).crosses 0 1 h01) (hf 0).2 (hf 1).2) hF (markedGenerator D _ x).2
          (markedGenerator D _ y).2 φ 0
      let φ₂ := (hα 0 0).cls (hα 0 1) _ _ φ
      have hr₂ : r.IsOver φ₂ := by
        have := isOver_pushRep (hα 0 0).image_torus (hα 0 1).image_torus rfl rfl hr
        rwa [pushRep_symMap_refl] at this
      filter_upwards [eventually_mul_eq_mul H H₂ h01 (hα 0 0).torus_eq (hα 0 1).torus_eq ht ht'
        (hid hε) hr hr₂]
        with a ha ε' hε' _
      have h₂ : ∀ V : C(S', Circle), _ := fun V => disc_classTwist_classImage T a V
        (A := {C₂ 0 0}) (A' := {C₂ (T.time a) 0}) (i := 0) (j := 1) (iff_of_true rfl rfl)
        (iff_of_false (upper_ne_lower (markedDiagram E (c 0)))
          (upper_ne_lower (markedDiagram E (c (T.time a))))) φ₂
      have key := ha (hid hε') ?_ (h₂ W')
      · rw [hg, hg] at key
        have alg : ∀ p q r s : ℤˣ, r * s = p * q → p * r = q * s := by decide
        refine alg _ _ _ _ ?_
        convert key using 2 <;> exact (congrArg _ (Equiv.symm_apply_apply _ _)).symm
      · have e₀ := disc_classTwist_eq_of_isOver (A := {C 0 0}) (A' := {C₂ 0 0}) (V 0) (hα 0 0)
          (hα 0 1) (iff_of_true rfl rfl) (iff_of_false (upper_ne_lower (markedDiagram D
            (markedThrough hd.surface (c 0)))) (upper_ne_lower (markedDiagram E (c 0)))) hr hr₂
        have e₁ := disc_classTwist_eq_of_isOver (A := {C (T.time a) 0}) (A' := {C₂ (T.time a) 0})
          (V (T.time a)) (hα _ 0) (hα _ 1) (iff_of_true rfl rfl) (iff_of_false
            (upper_ne_lower (markedDiagram D (markedThrough hd.surface (c (T.time a)))))
            (upper_ne_lower (markedDiagram E (c (T.time a)))))
          (x := intersectionImage (H.image_torus a 0) (H.image_torus a 1) _)
          (y := intersectionImage (H.image_torus a 0) (H.image_torus a 1) _)
          (x' := intersectionImage (H₂.image_torus a 0) (H₂.image_torus a 1) _)
          (y' := intersectionImage (H₂.image_torus a 0) (H₂.image_torus a 1) _)
          (isOver_pushRep (H.image_torus a 0) (H.image_torus a 1) rfl rfl hr)
          (isOver_pushRep (H₂.image_torus a 0) (H₂.image_torus a 1) rfl rfl hr₂)
        exact e₁.symm.trans ((h₂ (W.comp (Φ.symm.toHomeomorph : C(S', D.Surface)))).trans e₀)
    · exact Eventually.of_forall fun a ε' _ h => (hxy h).elim
  filter_upwards [eventually_all.2 fun x => eventually_all.2 (key x)] with a ha ε' hε' x y hxy
  exact ha x y ε' hε' hxy

end RefinedNotions.SignedNaturality
