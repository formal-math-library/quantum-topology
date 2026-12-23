import Canon.Lemmas.Supergeometry.Line.CircleMaps
import Canon.Lemmas.Supergeometry.Line.Partition
import Canon.Lemmas.Supergeometry.Line.ClosedValue
import Canon.Lemmas.Supergeometry.Line.Spin
import Canon.Lemmas.Supergeometry.SuperLine

/-!
# Values of field theories at periodic circles

Concordant field theories twisted by the constant twist have the same value at a circle with
periodic spin structure and a constant map to the target.  The reason is that the circle has odd
translations: over `ℝ^{1|1}` with the coordinates `x` and `ξ`, the value at the circle with the map
`x + ξθ` to the line does not change when `θ` is translated.

## Main results

* `Supermanifold.PeriodicCircle.eq_of_isConcordant`: concordant theories have the same value.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)
open LineFamily LineFamily.GlobalCoords

theorem LineFamily.Isometry.onGlobal_proj {S' S : Supermanifold} {f : Hom S' S} {Y' : LineFamily S'}
    {Y : LineFamily S} (φ : LineFamily.Isometry f Y' Y) (b : S.functions ⊤) :
    φ.map.onGlobal (Y.proj.onGlobal b) = Y'.proj.onGlobal (f.onGlobal b) := by
  rw [← onGlobal_comp, φ.proj_comp, onGlobal_comp]

/-- Smooth maps to the line are determined by the pullback of the coordinate. -/
theorem MapToManifold.ext_lineCoord {M : Supermanifold.{0}} {u v : MapToManifold 𝓘(ℝ) ℝ M}
    (h : u.pullback lineCoord = v.pullback lineCoord) : u = v :=
  MapToManifold.ext ((eq_smoothEval u.pullback).trans
    ((congrArg smoothEval h).trans (eq_smoothEval v.pullback).symm))

namespace PeriodicCircle

variable {ℓ : ℝ} (hℓ : 0 < ℓ) {p q p' q' : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {V' : Opens (EuclideanSpace ℝ (Fin p'))}

variable (q V) in
/-- The translations of the line with the circle of length `ℓ` as quotient. -/
abbrev covering : Covering (productLine q V).total (Multiplicative ℤ) (V × AddCircle (1 : ℝ)) :=
  (productCoords q V).circleCovering _ (length_constantIsometry_pos hℓ 1)

variable (q V) in
/-- The circles of length `ℓ` with periodic spin structure. -/
abbrev periodicCircle : LineFamily (superDomain p q V) :=
  (productCoords q V).spinCircle hℓ 1

variable (q V) in
/-- The odd coordinate of the circles. -/
def theta : (periodicCircle hℓ q V).total.functions ⊤ :=
  ((covering hℓ q V).exists_onGlobal_eq ((productCoords q V).onGlobal_act_odd hℓ)).choose

theorem toQuotient_onGlobal_theta :
    (covering hℓ q V).toQuotient.onGlobal (theta hℓ q V) = (productCoords q V).coords.odd :=
  ((covering hℓ q V).exists_onGlobal_eq ((productCoords q V).onGlobal_act_odd hℓ)).choose_spec

theorem parity_theta :
    ((periodicCircle hℓ q V).total.functions ⊤).parity (theta hℓ q V) = -theta hℓ q V := by
  have h := toQuotient_onGlobal_theta hℓ (q := q) (V := V)
  refine (covering hℓ q V).onGlobal_injective ?_
  refine ((covering hℓ q V).toQuotient.onGlobal.map_parity (theta hℓ q V)).trans ?_
  refine (congrArg _ h).trans ((productCoords q V).coords.parity_odd.trans ?_)
  exact (congrArg Neg.neg h).symm.trans (map_neg _ _).symm

/-- The translation of the odd coordinate by `η`. -/
def oddShift {A : SuperCommAlgebra.{0}} {η : A} (hη : A.parity η = -η) : LineIsometry A :=
  ⟨0, .ofParts 1 η (map_one _) (one_mul _) hη, map_zero _⟩

theorem map_constantIsometry_mul {A B : SuperCommAlgebra.{0}} (f : SuperCommAlgebra.Hom A B) {η : B}
    (hη : B.parity η = -η) (x : Multiplicative ℝ) :
    (constantIsometry A (x, 1)).map f * oddShift hη = oddShift hη * constantIsometry B (x, 1) := by
  rw [constantIsometry_map]
  refine LineIsometry.ext ?_ (SuperCommAlgebra.OddIsometry.ext ?_ ?_) <;>
    simp [constantIsometry, oddShift, LineIsometry.translation]

/-- The function `b + ξ θ` on the circles. -/
def linear (b ξ : (superDomain p q V).functions ⊤) : (periodicCircle hℓ q V).total.functions ⊤ :=
  (periodicCircle hℓ q V).proj.onGlobal b + (periodicCircle hℓ q V).proj.onGlobal ξ * theta hℓ q V

section

variable (f : Hom (superDomain p' q' V') (superDomain p q V))
  {η : (superDomain p' q' V').functions ⊤}
  (hη : ((superDomain p' q' V').functions ⊤).parity η = -η)

/-- The translation of `θ` by an odd function. -/
def oddTranslation : LineFamily.Isometry f (periodicCircle hℓ q' V') (periodicCircle hℓ q V) :=
  (productCoords q V).circleIsometry (productCoords q' V') _ _ f (oddShift hη)
    (map_constantIsometry_mul _ _ _)

theorem onGlobal_theta : (oddTranslation hℓ f hη).map.onGlobal (theta hℓ q V) =
    (periodicCircle hℓ q' V').proj.onGlobal η + theta hℓ q' V' := by
  refine (covering hℓ q' V').onGlobal_injective ?_
  have h₁ := congrArg (fun k : Hom _ _ => k.onGlobal (theta hℓ q V))
    ((productCoords q V).circleIsometry_comp (productCoords q' V')
      (length_constantIsometry_pos hℓ 1) (length_constantIsometry_pos hℓ 1) f (oddShift hη)
        (map_constantIsometry_mul _ _ _))
  have h₂ := congrArg LinePoint.odd
    ((productCoords q V).coords_move (productCoords q' V') f (oddShift hη))
  have h₃ := congrArg (fun k : Hom _ _ => k.onGlobal η)
    ((productCoords q' V').proj_circle_comp (length_constantIsometry_pos hℓ 1))
  refine (onGlobal_comp _ _ _).symm.trans (h₁.trans ((onGlobal_comp _ _ _).trans ?_))
  refine (congrArg _ (toQuotient_onGlobal_theta hℓ)).trans (h₂.trans ?_)
  refine Eq.trans ?_ (map_add _ _ _).symm
  refine congrArg₂ (· + ·) (h₃.symm.trans (onGlobal_comp _ _ _)) ?_
  refine Eq.trans ?_ (toQuotient_onGlobal_theta hℓ).symm
  exact (congrArg (· * _) (map_one _)).trans (one_mul _)

theorem onGlobal_linear (b ξ : (superDomain p q V).functions ⊤) :
    (oddTranslation hℓ f hη).map.onGlobal (linear hℓ b ξ) =
      linear hℓ (f.onGlobal b + f.onGlobal ξ * η) (f.onGlobal ξ) := by
  have h := (oddTranslation hℓ f hη).onGlobal_proj
  refine (map_add _ _ _).trans ?_
  refine (congrArg₂ (· + ·) (h b) ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (h ξ) (onGlobal_theta hℓ f hη)))).trans ?_
  refine Eq.trans ?_ (congrArg (· + _) ((map_add _ _ _).trans (congrArg _ (map_mul _ _ _))).symm)
  rw [mul_add, add_assoc]

end

theorem parity_linear {b ξ : (superDomain p q V).functions ⊤}
    (hb : ((superDomain p q V).functions ⊤).parity b = b)
    (hξ : ((superDomain p q V).functions ⊤).parity ξ = -ξ) :
    ((periodicCircle hℓ q V).total.functions ⊤).parity (linear hℓ b ξ) = linear hℓ b ξ := by
  have hb' := (periodicCircle hℓ q V).proj.onGlobal.map_parity b
  have hξ' := (periodicCircle hℓ q V).proj.onGlobal.map_parity ξ
  rw [hb] at hb'
  rw [hξ, map_neg] at hξ'
  rw [linear, map_add, map_mul, ← hb', ← hξ', parity_theta, neg_mul_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

/-- The circles are compact. -/
theorem isProperMap_proj : IsProperMap (periodicCircle hℓ q V).proj :=
  (productCoords q V).isProperMap_circle _

/-- A field theory over the line has the same value at a circle for all constant maps to the
line. -/
theorem exists_value {g : C^∞⟮𝓘(ℝ), ℝ; K, Z⟯} (Φ : LineFieldTheory (constantTwist.{0} K Z) 𝓘(ℝ) ℝ g)
    (q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    ∃ c : ℝ, ∀ t, Φ.IsClosedValue (periodicCircle hℓ q W) (isProperMap_proj hℓ)
      (LineWitness.constant 𝓘(ℝ) _ t) (algebraMap ℝ _ c) := by
  let a := linear hℓ (V := ⊤) (evenCoordinate (p := 1) (q := 1) 0) (oddCoordinate 0)
  let u := LineWitness.toLine a (parity_linear hℓ (V := ⊤)
    (parity_evenCoordinate (p := 1) (q := 1) 0) (parity_oddCoordinate 0))
  have hu : u.pullback lineCoord = a := smoothEval_lineCoord a
  obtain ⟨r, hr, -⟩ := Φ.existsUnique_closedValue (periodicCircle hℓ 1 ⊤) (isProperMap_proj hℓ) u
  have h0 {S : Supermanifold.{0}} : (S.functions ⊤).parity 0 = -0 :=
    (map_zero _).trans neg_zero.symm
  obtain ⟨c, rfl⟩ := exists_eq_algebraMap_of_oddShift (r := r)
    ((Φ.existsUnique_closedValue _ _ _).unique hr.parity hr) fun f g hf hg hfg => by
      let φ := oddTranslation hℓ f h0
      let ψ := oddTranslation hℓ g (η := -oddCoordinate 1) (by rw [map_neg, parity_oddCoordinate])
      have h : u.comp ψ.map = u.comp φ.map := MapToManifold.ext_lineCoord <| by
        refine (congrArg ψ.map.onGlobal hu).trans ((onGlobal_linear hℓ g _ _ _).trans (Eq.trans ?_
          ((congrArg φ.map.onGlobal hu).trans (onGlobal_linear hℓ f _ _ _)).symm))
        rw [hf, hg, hfg, mul_zero, add_zero, mul_neg, add_neg_cancel_right]
      exact (Φ.existsUnique_closedValue (periodicCircle hℓ 2 ⊤) (isProperMap_proj hℓ)
        (u.comp φ.map)).unique (hr.map φ (bijOn_circleIsometry _ _ _ _ _ _ _) rfl)
          (hr.map ψ (bijOn_circleIsometry _ _ _ _ _ _ _) h)
  refine ⟨c, fun t => ?_⟩
  let i : Hom (superDomain p q W) (superLine 1) := toDomain (fun _ => algebraMap ℝ _ t) (fun _ => 0)
    (fun _ => AlgEquiv.commutes _ _) (fun _ => h0) fun _ => ⟨EuclideanSpace.single 0 t, trivial,
      fun j => by
        rw [AlgHom.commutes, Subsingleton.elim j 0]
        simp⟩
  let χ := oddTranslation hℓ i h0
  have h : u.comp χ.map = LineWitness.constant 𝓘(ℝ) _ t := MapToManifold.ext_lineCoord <| by
    refine (congrArg χ.map.onGlobal hu).trans ((onGlobal_linear hℓ i _ _ _).trans ?_)
    rw [toDomain_evenCoordinate, toDomain_oddCoordinate, mul_zero, add_zero, linear, map_zero,
      zero_mul, add_zero]
    exact AlgHom.commutes _ _
  have := hr.map (hM' := isProperMap_proj hℓ) χ (bijOn_circleIsometry _ _ _ _ _ _ _) h
  rwa [AlgHom.commutes] at this

/-- **Invariance under concordance**: concordant field theories twisted by the constant twist have
the same value at a circle with periodic spin structure and a constant map to the target. -/
theorem eq_of_isConcordant
    {Φ Ψ : LineFieldTheory (constantTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}) I X}
    (h : Φ.IsConcordant Ψ) (x : X) {W : Opens (EuclideanSpace ℝ (Fin p))}
    {r r' : (superDomain p q W).functions ⊤}
    (hr : Φ.IsClosedValue (periodicCircle hℓ q W) (isProperMap_proj hℓ)
      (LineWitness.constant I _ x) r)
    (hr' : Ψ.IsClosedValue (periodicCircle hℓ q W) (isProperMap_proj hℓ)
      (LineWitness.constant I _ x) r') : r = r' := by
  obtain ⟨Θ, ⟨e⟩, ⟨e'⟩⟩ := h
  let path : C^∞⟮𝓘(ℝ), ℝ; I.prod 𝓘(ℝ), X × ℝ⟯ :=
    ⟨fun t => (x, t), contMDiff_const.prodMk contMDiff_id⟩
  obtain ⟨c, hc⟩ := exists_value hℓ (Θ.pullback path) q W
  have h₀ : (Θ.pullback (EuclideanFieldTheory.slice I X 0)).IsClosedValue (periodicCircle hℓ q W)
    (isProperMap_proj hℓ) (LineWitness.constant I _ x) (algebraMap ℝ _ c) := hc 0
  have h₁ : (Θ.pullback (EuclideanFieldTheory.slice I X 1)).IsClosedValue (periodicCircle hℓ q W)
    (isProperMap_proj hℓ) (LineWitness.constant I _ x) (algebraMap ℝ _ c) := hc 1
  exact ((Φ.existsUnique_closedValue _ _ _).unique hr (h₀.iso e)).trans
    ((Ψ.existsUnique_closedValue _ _ _).unique hr' (h₁.iso e')).symm

end PeriodicCircle

end Supermanifold

end
