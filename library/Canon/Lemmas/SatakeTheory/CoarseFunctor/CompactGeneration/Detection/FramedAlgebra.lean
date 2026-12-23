import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Point
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.FramedFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.FunctionalAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.Functionals
import Mathlib.Algebra.CharZero.Infinite

/-!
# The algebra of frames of a family of torsors

Over a family of torsors with a frame at a large twist there is an algebra over which the base
change of the family has a frame at a smaller twist, on which the Atiyah algebra of the family acts
by derivations that kill this frame.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.exists_framedAlgebra`
-/

noncomputable section

universe u

open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands (IsFlatConnection)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.BunG.TwoChartTorsor (surjective_cech_mono)
open ClassicalLanglands.Picard (TwoChartCurve finite_quotient_span_of_finite_aeval)
open SatakeTheory.CoarseFunctor.Detect

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Detection

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {R : Type u} [CommRing R] [Algebra k R]
  {T : TwoChartTorsor H C R} {a a' a₁ j : ℕ} {m m' : ℤ}

/-- **Functionals on a family dual to a frame of a base change** have an invertible determinant. -/
theorem exists_dualFunctionals (hc : FDComod.IsComatrix (k := k) c) (hσ : IsSelfPairing c σ)
    {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    {E : TwoChartTorsor H C S} (g : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R S) T E)
    {τ : C.A₁ →ₗ[k] k} (hτ : IsDualising (C.s ^ j) τ)
    (hT : Function.Surjective (T.cech c (m' + j))) {v : Fin a' → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c (m' + j) v) (hE : Function.Surjective (E.cech c (m - 1)))
    {w₀ : Fin a → E.P₀.rows c × E.P₁.rows c} (hw₀ : E.IsFrame c m w₀)
    {w : Fin a₁ → E.P₀.rows c × E.P₁.rows c} (hw : E.IsFrame c m' w) (hm : m' ≤ m)
    (hm' : m - 1 ≤ m') {d : ℕ} (hd : 2 * m < d) :
    ∃ (r : Fin a₁ → EvalModule T.P₀ c (Ideal.span {C.t ^ d}) →ₗ[R] S)
      (ρ : Fin a₁ → EvalModule E.P₀ c (Ideal.span {C.t ^ d}) →ₗ[S] S),
      (∀ l e, ρ l (EvalModule.map g.hom₀ e) = r l e) ∧
        (∀ l i, functionalOnRows E _ (ρ l) (w i).1 = if l = i then 1 else 0) ∧
        IsUnit (functionalDet hσ τ v r) := by
  obtain ⟨ρ, hρ⟩ := exists_functionals hc hσ hE hw₀ hw hm hm' hd
  let r (l : Fin a₁) : EvalModule T.P₀ c (Ideal.span {C.t ^ d}) →ₗ[R] S :=
    { toFun := fun e ↦ ρ l (EvalModule.map g.hom₀ e)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun t x ↦ by
        rw [LinearMap.map_smulₛₗ, map_smul]
        exact (Algebra.smul_def t _).symm }
  exact ⟨r, ρ, fun l e ↦ rfl, hρ,
    isUnit_functionalDet hc hσ hτ hT hv (surjective_cech_mono hE hm') hw hρ fun l e ↦ rfl⟩

section Universal

variable {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S]
  {T' : TwoChartTorsor H C B} {E : TwoChartTorsor H C S}

/-- The maps of sections on a divisor along maps of families with the given composite. -/
theorem evalModule_map_eq {f : R →ₐ[k] B} {φ : B →ₐ[k] S} {χ : R →ₐ[k] S}
    {h : TwoChartTorsor.Hom f T T'} {e : TwoChartTorsor.Hom φ T' E} {g : TwoChartTorsor.Hom χ T E}
    (he : (e.comp h).maps = g.maps) {I : Ideal C.A₀} (x : EvalModule T.P₀ c I) :
    EvalModule.map e.hom₀ (EvalModule.map h.hom₀ x) = EvalModule.map g.hom₀ x := by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective T.P₀ c I x
  exact congrArg (EvalModule.mk E.P₀ c I)
    (Subtype.ext (funext fun j ↦ DFunLike.congr_fun (congrArg Prod.fst he) _))

variable [Algebra R B] [IsScalarTower k R B] [Algebra R S] [IsScalarTower k R S]

/-- The map to a base change that carries frames dual to functionals to each other. -/
theorem exists_hom_of_functionals (hc : FDComod.IsComatrix (k := k) c)
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R B) T T')
    (g : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R S) T E) (φ : B →ₐ[R] S) {I : Ideal C.A₀}
    {r : Fin a → EvalModule T.P₀ c I →ₗ[R] B} {ρ : Fin a → EvalModule T'.P₀ c I →ₗ[B] B}
    (hρ : ∀ l e, ρ l (EvalModule.map h.hom₀ e) = r l e) (hT' : Function.Surjective (T'.cech c m))
    {w : Fin a → T'.P₀.rows c × T'.P₁.rows c} (hw : T'.IsFrame c m w)
    (hd : ∀ l i, functionalOnRows T' I (ρ l) (w i).1 = if l = i then 1 else 0)
    {ρ' : Fin a → EvalModule E.P₀ c I →ₗ[S] S}
    (hρ' : ∀ l e, ρ' l (EvalModule.map g.hom₀ e) = φ (r l e))
    {w' : Fin a → E.P₀.rows c × E.P₁.rows c} (hw' : E.IsFrame c m w')
    (hd' : ∀ l i, functionalOnRows E I (ρ' l) (w' i).1 = if l = i then 1 else 0) :
    ∃ e : TwoChartTorsor.Hom (φ.restrictScalars k) T' E, (e.comp h).maps = g.maps ∧
      e.mapPair ∘ w = w' := by
  have h₁ : IsScalarTower.toAlgHom k R S =
      (φ.restrictScalars k).comp (IsScalarTower.toAlgHom k R B) :=
    AlgHom.ext fun r ↦ (φ.commutes r).symm
  obtain ⟨e, he⟩ := h.exists_factor h₁ g
  refine ⟨e, he, eq_of_dual hw' hd' (e.isFrame hc hT' hw).mem fun l i ↦ ?_⟩
  refine (extendFunctional_map hc e (hρ l) (ρ' := ρ' l) (fun x ↦ ?_)
    (EvalModule.mk T'.P₀ c I (w i).1)).trans ((congrArg φ (hd l i)).trans ?_)
  · rw [evalModule_map_eq he, hρ']
    rfl
  · split_ifs <;> simp

end Universal

/-- **The algebra of frames of a family.**  Its maps over the parameters are the frames of the base
changes of the family that have frames at the next smaller twist, with a unit and coordinates; the
derivations of the family extend to derivations of its base change that kill the frame. -/
theorem exists_framedAlgebra [CharZero k] [Algebra.Smooth k R] [Module.Finite R (Atiyah T)]
    [Module.Projective R (Atiyah T)] (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) (hT : Function.Surjective (T.cech c (m + j)))
    {v : Fin a' → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c (m + j) v)
    (χ : closedForms R (Atiyah T)) {d : ℕ} (hd : 2 * m < d)
    (ha : a' = a + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s ^ j}))
    (ha₁ : a' = a₁ + n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s ^ (j + 1)})) (J : Type)
    [Finite J] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra R B) (_ : IsScalarTower k R B)
      (_ : LieRingModule (Atiyah T) B) (_ : IsFlatConnection R (Atiyah T) B)
      (T' : TwoChartTorsor H C B) (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R B) T T')
      (w : Fin a → T'.P₀.rows c × T'.P₁.rows c) (u : Bˣ) (y : J → B),
      Algebra.Smooth k B ∧ Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m w ∧
        (∀ (x : Atiyah T) (f g : B), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) ∧
        (∀ x : Atiyah T, ∃ x' : Atiyah T', (∀ f, x'.base f = ⁅x, f⁆) ∧
          FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h x' ∧
            ∀ i, x'.mapPair (w i) = 0) ∧
        (∀ x : Atiyah T, ⁅x, (u : B)⁆ = χ.1 x • (u : B)) ∧ (∀ (x : Atiyah T) i, ⁅x, y i⁆ = 0) ∧
        (∀ {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
          {E : TwoChartTorsor H C S} (g : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R S) T E),
          Function.Surjective (E.cech c (m - 1)) → ∀ {v₁ : Fin a₁ → E.P₀.rows c × E.P₁.rows c},
            E.IsFrame c (m - 1) v₁ → ∀ {w' : Fin a → E.P₀.rows c × E.P₁.rows c},
              E.IsFrame c m w' → ∀ (u' : Sˣ) (y' : J → S), ∃ (φ : B →ₐ[R] S)
                (e : TwoChartTorsor.Hom (φ.restrictScalars k) T' E), (e.comp h).maps = g.maps ∧
                  e.mapPair ∘ w = w' ∧ φ u = u' ∧ ∀ i, φ (y i) = y' i) ∧
        ∀ (K : Type u) [AddCommGroup K] [Module R K] [LieRingModule (Atiyah T) K]
          [IsFlatConnection R (Atiyah T) K] (δ : Module.End R K) (l₀ : ℤ → ℤ → ℕ),
          (∀ (i e : ℤ) (l j : ℕ), l₀ i e ≤ l → (j : ℤ) = e + l * (a₁ + a) →
            IsFormExact (Atiyah T) (δ.lTensor (GoodBundle hv χ (Ideal.span {C.t ^ d}) i l j))) →
              IsFormExact (Atiyah T) (δ.lTensor B) := by
  have : Infinite k := CharZero.infinite k
  obtain ⟨τ₁, hτ₁⟩ := exists_isDualising (k := k) (C.s_pow_ne_zero (j + 1))
  obtain ⟨τ₂, hτ₂⟩ := exists_isDualising (k := k) (C.s_pow_ne_zero j)
  have h := exists_functionalAlgebra hσ τ₁ τ₂ hv χ (Ideal.span {C.t ^ d}) a₁ a J
  obtain ⟨B, _, _, _, _, r₁, r₂, u, y, hB, hr₁, hr₂, hu, hy, hd₁, hd₂, huniv, hex, hsm⟩ := h
  let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R B)
  choose ρ₁ hρ₁ using fun l ↦ (existsUnique_extendFunctional hc h (r₁ l)).exists
  choose ρ₂ hρ₂ using fun l ↦ (existsUnique_extendFunctional hc h (r₂ l)).exists
  have hm : m + j = m - 1 + ((j + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have hT₁ := (exists_dualFrame hc hσ hτ₁ (hm ▸ hT) (hm ▸ hv) ha₁ hd₁ hρ₁).1
  obtain ⟨hT₂, w, hw, hdual⟩ := exists_dualFrame hc hσ hτ₂ hT hv ha hd₂ hρ₂
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, T', h, w, u, y, ?_, hT₁, hw, hB, exists_mapPair_eq_zero hc h hB hr₂ hρ₂ hw hdual,
    hu, hy, fun {S} _ _ _ _ E g hE v₁ hv₁ w' hw' u' y' ↦ ?_, hex⟩
  · have := finite_quotient_span_of_finite_aeval C.finite₀
      (pow_ne_zero d fun h : C.t = 0 ↦ C.transcendental₀ (h ▸ isAlgebraic_zero))
    have := Algebra.FiniteType.isNoetherianRing k R
    have := hsm hc
    exact .comp k R B
  · obtain ⟨s₁, -, -, -, hs₁⟩ := exists_dualFunctionals hc hσ g hτ₁ (hm ▸ hT) (hm ▸ hv) hE hw' hv₁
      (by omega) le_rfl hd
    obtain ⟨s₂, ρ, hρ, hρd, hs₂⟩ := exists_dualFunctionals hc hσ g hτ₂ hT hv hE hw' hw'
      le_rfl (by omega) hd
    obtain ⟨φ, -, hφ, hφu, hφy⟩ := huniv S s₁ s₂ u' y' hs₁ hs₂
    obtain ⟨e, he, hew⟩ := exists_hom_of_functionals hc h g φ hρ₂ hT₂ hw hdual
      (fun l x ↦ (hρ l x).trans (hφ l x).symm) hw' hρd
    exact ⟨φ, e, he, hew, hφu, hφy⟩

end SatakeTheory.CoarseFunctor.Detection
