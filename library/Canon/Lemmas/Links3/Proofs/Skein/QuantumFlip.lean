import Canon.Bridge.Proofs.Export.Skein.TraceTorus
import Canon.Lemmas.Checks.HiattFlipCases
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionHom
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.InnerQuantumFlip
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.QuantumFlipExchange
import Canon.QuantumTrace.ExchangeChange

/-!
# The quantum flip is the coordinate change on the squares of the generators

The skew field of the Chekhov–Fock algebra with parameter `q = ω ^ 4` lies in the square root
fraction algebra with parameter `ω`, its generators being the squares of the generators there. For
a diagonal exchange, a map between the two skew fields is the quantum flip exactly when it is the
restriction of the official coordinate change.

## Main results

* `Published3.Links.squareFraction`: the squares of the generators.
* `Published3.Links.isQuantumFlipMap_iff`
* `Published3.Links.existsUnique_isQuantumFlipMap`
-/

open Skein Skein.QuantumTorus Skein.ChekhovFock Canon.TriangleGluing

noncomputable section

namespace Published3.Links

section Factor

variable {R : Type*} [CommRing R] {D : Type*} [DivisionRing D] [Algebra R D] (q : Rˣ) {x : D}

/-- For an index `n ≥ 0` the factors of the two coordinate changes are equal. -/
theorem dilogRatio_natCast_eq (n : ℕ) : dilogRatio q x n = quantumFlipFactor q n x := by
  rw [dilogRatio_natCast, dilogPoly_eq_prod_range, quantumFlipFactor,
    if_pos (Int.natCast_nonneg n)]
  rfl

/-- For the index `-1` the factors differ by a monomial. -/
theorem dilogRatio_neg_one_mul (hx : x ≠ 0) :
    dilogRatio q x (-1) * (((q ^ (-1 : ℤ) : Rˣ) : R) • x) = quantumFlipFactor q (-1) x := by
  have hu : ((q⁻¹ : Rˣ) : R) • x ≠ 0 := fun e => hx (q⁻¹.isUnit.smul_eq_zero.1 e)
  rw [dilogRatio_neg_one, zpow_neg_one, inv_one_add_mul_self hu, ChekhovFock.inv_units_smul,
    inv_inv, quantumFlipFactor_neg_one]

/-- For the index `-2` the factors differ by a monomial. -/
theorem dilogRatio_neg_two_mul (hx : x ≠ 0) :
    dilogRatio q x (-2) * (((q ^ (-4 : ℤ) : Rˣ) : R) • (x * x)) = quantumFlipFactor q (-2) x := by
  have hu : ∀ u : Rˣ, (u : R) • x ≠ 0 := fun u e => hx (u.isUnit.smul_eq_zero.1 e)
  have h4 : dilogRatio q x (-2) =
      ((1 + ((q⁻¹ : Rˣ) : R) • x) * (1 + (((q ^ 3)⁻¹ : Rˣ) : R) • x))⁻¹ := by
    rw [dilogRatio_eq_prod, if_neg (by decide), show (-(-2 : ℤ)).toNat = 2 from rfl]
    simp [List.range_succ, zpow_neg]
  have h5 : ((q ^ (-4 : ℤ) : Rˣ) : R) • (x * x) =
      ((q⁻¹ : Rˣ) : R) • x * ((((q ^ 3)⁻¹ : Rˣ) : R) • x) := by
    rw [smul_mul_smul_comm, ← Units.val_mul]
    congr 2
    group
  rw [h4, h5, Checks.inv_one_add_mul_inv_one_add_mul (hu _) (hu _)
    (((Commute.refl _).smul_left _).smul_right _), ChekhovFock.inv_units_smul,
    ChekhovFock.inv_units_smul, inv_inv, inv_inv, quantumFlipFactor_neg_two,
    Units.val_pow_eq_pow_val]

end Factor

variable {F E : Type*} [Fintype F] [Fintype E] {R : Type*} [CommRing R] [IsDomain R]

/-- The Chekhov–Fock algebra of gluing data with parameter `ω ^ 4` in the skew field of the one with
parameter `ω`: each generator goes to the square of the generator of the same edge. -/
theorem exists_squareHom (G : Canon.TriangleGluing E F) {side : F → Fin 3 → E} (h : G.side = side)
    (ω : Rˣ) : ∃ f : G.ChekhovFockAlgebra (ω ^ 4) →ₐ[R] FractionField R ω (Surface.edgeForm side),
      Function.Injective f ∧ ∀ a, f (Canon.BasedQuantumTorus.monomial (ω ^ 4) G.skewAdjacency a) =
        toFractionField ω _ (ChekhovFock.monomial ω side (2 • a)) := by
  obtain ⟨θ, hθ, hθ'⟩ := Export.exists_chekhovFockMap (R := R) G (Equiv.refl E) (Equiv.refl F)
    (side := side) (fun f k => by rw [h]; rfl) (ω ^ 4)
  refine ⟨((toFractionField ω _).comp (squareHom ω side)).comp θ, ?_, fun a => ?_⟩
  · refine (toFractionField_injective.comp (squareHom_injective ω side)).comp fun x y hxy => ?_
    have hxy' : θ x = θ y := hxy
    refine (Canon.BasedQuantumTorus.basis (ω ^ 4) G.skewAdjacency).repr.injective
      (Finsupp.ext fun a => ?_)
    exact (hθ' x a).symm.trans ((congrArg (fun z => (QuantumTorus.basis _ _).repr z a) hxy').trans
      (hθ' y a))
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hθ]
    exact congrArg _ (squareHom_monomial ω side a)

/-- The skew field of the Chekhov–Fock algebra of gluing data with parameter `ω ^ 4` in that of the
labelling of the sides with parameter `ω`, by squares of generators. -/
def squareField (G : Canon.TriangleGluing E F) {side : F → Fin 3 → E} (h : G.side = side) (ω : Rˣ) :
    Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G.skewAdjacency →ₐ[R]
      FractionField R ω (Surface.edgeForm side) :=
  Canon.BasedQuantumTorus.liftFraction (exists_squareHom G h ω).choose
    (exists_squareHom G h ω).choose_spec.1

/-- The value on a monomial. -/
theorem squareField_monomial (G : Canon.TriangleGluing E F) {side : F → Fin 3 → E}
    (h : G.side = side) (ω : Rˣ) (a : E → ℤ) :
    squareField G h ω (Canon.BasedQuantumTorus.toFractionRing _ _
        (Canon.BasedQuantumTorus.monomial _ _ a)) =
      toFractionField ω _ (ChekhovFock.monomial ω side (2 • a)) :=
  (Canon.BasedQuantumTorus.liftFraction_toFractionRing _ _ _).trans
    ((exists_squareHom G h ω).choose_spec.2 a)

/-- The values lie in the square root fraction algebra. -/
theorem squareField_mem (G : Canon.TriangleGluing E F) {side : F → Fin 3 → E} (h : G.side = side)
    (ω : Rˣ) (x : Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G.skewAdjacency) :
    squareField G h ω x ∈ balancedFraction ω side := by
  have key : ∀ y : Canon.BasedQuantumTorus (ω ^ 4) G.skewAdjacency,
      squareField G h ω (Canon.BasedQuantumTorus.toFractionRing _ _ y) ∈
        balancedFraction ω side := by
    intro y
    have hy := Canon.BasedQuantumTorus.mem_span_monomial _ _ y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      rw [squareField_monomial]
      exact toFractionField_mem_balancedFraction ω side
        (monomial_mem_balanced ω side (Surface.two_nsmul_mem_balancedExponents side a))
    | zero => simp
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul r y _ hy => simpa using Subalgebra.smul_mem _ hy r
  obtain ⟨r, s, -, rfl⟩ := Canon.BasedQuantumTorus.exists_inv_mul_eq _ _ x
  rw [map_mul, map_inv₀]
  exact mul_mem (inv_mem_balancedFraction ω side (key s)) (key r)

/-- The skew field of the Chekhov–Fock algebra of gluing data with parameter `ω ^ 4` in the square
root fraction algebra of the labelling of the sides with parameter `ω`. -/
def squareFraction (G : Canon.TriangleGluing E F) {side : F → Fin 3 → E} (h : G.side = side)
    (ω : Rˣ) : Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G.skewAdjacency →ₐ[R]
      balancedFraction ω side :=
  (squareField G h ω).codRestrict _ (squareField_mem G h ω)

variable [DecidableEq F] [DecidableEq E] {ω : Rˣ} {side side' : F → Fin 3 → E} {f₁ f₂ : F}
  {k₁ k₂ : Fin 3} {θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side}
  {G G' : Canon.TriangleGluing E F}

omit [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] in
/-- The sides of a face, in order, end with any one of them. -/
theorem isRotation_cycle (s : Fin 3 → E) (k : Fin 3) :
    Canon.IsRotation s ![s (k + 1), s (k + 2), s k] :=
  ⟨2 - k, fun n => by fin_cases k <;> fin_cases n <;> rfl⟩

omit [Fintype E] in
/-- The square of the exchanged edge. -/
theorem isSquare_of_isHiattFlip (h : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) (hG : G.side = side) :
    G.IsSquare (side f₁ k₁) (side f₁ (k₁ + 1)) (side f₂ (k₂ + 2)) (side f₂ (k₂ + 1))
      (side f₁ (k₁ + 2)) :=
  ⟨f₂, f₁, h.1.symm, by rw [hG, h.2.1]; exact isRotation_cycle _ _,
    by rw [hG]; exact isRotation_cycle _ _⟩

omit [Fintype E] in
/-- The new triangulation is a flip of the old one. -/
theorem isFlip_of_isHiattFlip (h : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) (hG : G.side = side)
    (hG' : G'.side = side') : G.IsFlip (G'.relabel (Equiv.refl E)) (side f₁ k₁) := by
  obtain ⟨hf, hi, rfl, -⟩ := id h
  refine ⟨side f₁ (k₁ + 1), side f₂ (k₂ + 2), side f₂ (k₂ + 1), side f₁ (k₁ + 2), f₂, f₁,
    Equiv.swap f₁ f₂, hf.symm, ?_, ?_, ?_, ?_, fun f hf₂ hf₁ => ?_⟩
  · rw [hG, hi]
    exact isRotation_cycle _ _
  · rw [hG]
    exact isRotation_cycle _ _
  · have := isRotation_cycle (Surface.flipSide side f₁ k₁ f₂ k₂ f₁) k₁
    rw [Surface.flipSide_fst_add_one _ _ _ _ _ hf, Surface.flipSide_fst_add_two _ _ _ _ _ hf,
      Surface.flipSide_fst _ _ _ _ _ hf, ← hG'] at this
    rwa [Equiv.swap_apply_right]
  · have := isRotation_cycle (Surface.flipSide side f₁ k₁ f₂ k₂ f₂) k₂
    rw [Surface.flipSide_snd_add_one _ _ _ _ _ hf, Surface.flipSide_snd_add_two _ _ _ _ _ hf,
      Surface.flipSide_snd _ _ _ _ _ hf, ← hG', ← hi] at this
    rwa [Equiv.swap_apply_left]
  · rw [Equiv.swap_apply_of_ne_of_ne hf₁ hf₂]
    refine ⟨0, fun n => ?_⟩
    rw [add_zero, hG, ← Surface.flipSide_of_ne side f₁ k₁ f₂ k₂ hf₁ hf₂ n, ← hG']
    rfl

omit [DecidableEq F] in
/-- The edge form of a labelling on two edges is their adjacency number. -/
theorem edgeForm_single (hG : G.side = side) (a b : E) :
    Surface.edgeForm side (Pi.single a 1) (Pi.single b 1) = G.skewAdjacency a b := by
  have := Export.edgeForm_eq_dotProduct_skewAdjacency G (Equiv.refl E) (Equiv.refl F)
    (side := side) (fun f k => by rw [hG]; rfl) (Pi.single a 1) (Pi.single b 1)
  simpa using this

omit [Fintype E] [DecidableEq F] in
/-- The places at which an edge is a side of a square, and its adjacency number with the diagonal:
`n` counts the sides `k`, `m` and `p` the sides `j`, `l`. -/
theorem places_of_isSquare {i j k l m : E} (hsq : G.IsSquare i j k l m) (e : E) {n p : ℤ}
    (hn : (if m = e then 1 else 0) + (if k = e then 1 else 0) = n)
    (hp : (if j = e then 1 else 0) + (if l = e then 1 else 0) = p) :
    G.skewAdjacency e i = p - n ∧ (G.IsFoldedSide i e ∧ n = 1 ∧ p = 1 ∨ ¬ G.IsFoldedSide i e ∧
      ((n = 0 ∧ ∃ a : ℕ, p = a) ∨ (n = 1 ∧ p = 0) ∨ (n = 2 ∧ p = 0))) := by
  have hfold : G.IsFoldedSide i e ↔ (m = e ∨ k = e) ∧ (j = e ∨ l = e) := by
    constructor
    · rintro ⟨k', l', hs | hs⟩ <;>
        rcases isSquare_unique hsq hs with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
        grind
    · rintro ⟨hm | hk, hj | hl⟩
      · exact ⟨k, l, .inr (by simpa only [hm, hj] using hsq)⟩
      · exact ⟨j, k, .inl (by simpa only [hm, hl] using hsq.rotate)⟩
      · exact ⟨l, m, .inl (by simpa only [hk, hj] using hsq)⟩
      · exact ⟨m, j, .inr (by simpa only [hk, hl] using hsq.rotate)⟩
  have hp' : ∃ a : ℕ, p = a :=
    ⟨(if j = e then 1 else 0) + (if l = e then 1 else 0), by rw [← hp]; push_cast; rfl⟩
  obtain ⟨t₁, t₂, t₃, t₄⟩ := not_three_sides_of_square hsq
  refine ⟨by rw [skewAdjacency_col_of_square hsq, ← hn, ← hp]; ring, ?_⟩
  rw [hfold]
  clear hfold hsq
  subst hn
  by_cases hm : m = e <;> by_cases hk : k = e <;> by_cases hj : j = e <;> by_cases hl : l = e <;>
    grind

/-- The value of the official coordinate change on the square of the generator of an edge that is
not the diagonal. -/
theorem coe_map_square (h : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) (hG : G.side = side)
    {X' : E → balancedFraction ω side'}
    (hX' : ∀ e, (X' e : FractionField R ω (Surface.edgeForm side')) =
      toFractionField ω (Surface.edgeForm side') (ChekhovFock.monomial ω side' (2 • Pi.single e 1)))
    {X : E → FractionField R ω (Surface.edgeForm side)}
    (hX : ∀ e, X e =
      toFractionField ω (Surface.edgeForm side) (ChekhovFock.monomial ω side (2 • Pi.single e 1)))
    {e : E} (he : e ≠ side f₁ k₁) :
    (G.IsFoldedSide (side f₁ k₁) e →
      (θ (X' e) : FractionField R ω (Surface.edgeForm side)) = X (side f₁ k₁) * X e) ∧
    (¬ G.IsFoldedSide (side f₁ k₁) e →
      (θ (X' e) : FractionField R ω (Surface.edgeForm side)) =
        quantumFlipFactor (ω ^ 4) (G.skewAdjacency e (side f₁ k₁)) (X (side f₁ k₁)) * X e) := by
  have h₁ : (fun n => side f₁ (k₁ + n)) = ![side f₁ k₁, side f₁ (k₁ + 1), side f₁ (k₁ + 2)] := by
    ext n; fin_cases n <;> simp
  have h₂ : (fun n => side f₂ (k₂ + n)) = ![side f₁ k₁, side f₂ (k₂ + 1), side f₂ (k₂ + 2)] := by
    ext n; fin_cases n <;> simp [h.2.1]
  have key := Checks.isHiattFlip_sq h h₁ h₂ hX' he rfl rfl
  obtain ⟨hσ, hplaces⟩ := places_of_isSquare (isSquare_of_isHiattFlip h hG) e rfl rfl
  have hsum := Checks.toFractionField_monomial_add_sq ω side (i := side f₁ k₁) (e := e)
    ((edgeForm_single hG _ _).trans hσ) hX
  have hX0 : X (side f₁ k₁) ≠ 0 := by
    rw [hX]
    exact toFractionField_monomial_ne_zero ω side _
  rw [← hX] at key
  rw [key, hσ]
  clear key hσ
  generalize (if side f₁ (k₁ + 2) = e then (1 : ℤ) else 0) +
    (if side f₂ (k₂ + 2) = e then 1 else 0) = n at *
  generalize (if side f₁ (k₁ + 1) = e then (1 : ℤ) else 0) +
    (if side f₂ (k₂ + 1) = e then 1 else 0) = p at *
  rcases hplaces with ⟨hf, rfl, rfl⟩ | ⟨hf, ⟨rfl, a, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨fun _ => ?_, fun hf' => absurd hf hf'⟩
    rw [hsum.1, sub_self, dilogRatio_zero, zpow_zero, Units.val_one, one_smul, one_mul]
  · refine ⟨fun hf' => absurd hf' hf, fun _ => ?_⟩
    rw [sub_zero, dilogRatio_natCast_eq, zero_smul, zero_add, ← hX e]
  · refine ⟨fun hf' => absurd hf' hf, fun _ => ?_⟩
    rw [hsum.1, ← smul_mul_assoc, ← mul_assoc]
    exact congrArg (· * X e) (dilogRatio_neg_one_mul _ hX0)
  · refine ⟨fun hf' => absurd hf' hf, fun _ => ?_⟩
    rw [hsum.2, ← smul_mul_assoc, ← mul_assoc]
    exact congrArg (· * X e) (dilogRatio_neg_two_mul _ hX0)

/-- The official coordinate change sends the square of each generator to the element by which the
quantum flip replaces the generator. -/
theorem exists_map_generator (h : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) (hG : G.side = side)
    (hG' : G'.side = side') (e : E) :
    ∃ y : Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G.skewAdjacency,
      θ (squareFraction G' hG' ω (G'.fractionGen (ω ^ 4) e)) = squareFraction G hG ω y ∧
      (e = side f₁ k₁ → y = (G.fractionGen (ω ^ 4) (side f₁ k₁))⁻¹) ∧
      (G.IsFoldedSide (side f₁ k₁) e →
        y = G.fractionGen (ω ^ 4) (side f₁ k₁) * G.fractionGen (ω ^ 4) e) ∧
      (e ≠ side f₁ k₁ → ¬ G.IsFoldedSide (side f₁ k₁) e →
        y = quantumFlipFactor (ω ^ 4) (G.skewAdjacency e (side f₁ k₁))
          (G.fractionGen (ω ^ 4) (side f₁ k₁)) * G.fractionGen (ω ^ 4) e) := by
  have hne : G.IsFoldedSide (side f₁ k₁) e → e ≠ side f₁ k₁ := by
    rintro ⟨k, l, hs | hs⟩
    exacts [(side_ne_of_square hs).1, (side_ne_of_square hs).1]
  let S := squareField (R := R) G hG ω
  have hX : ∀ e, S (G.fractionGen (ω ^ 4) e) = _ := fun e =>
    squareField_monomial G hG ω (Pi.single e 1)
  have hX' : ∀ e, (squareFraction (R := R) G' hG' ω (G'.fractionGen (ω ^ 4) e) :
      FractionField R ω (Surface.edgeForm side')) = _ := fun e =>
    squareField_monomial G' hG' ω (Pi.single e 1)
  by_cases hei : e = side f₁ k₁
  · refine ⟨_, Subtype.ext ?_, fun _ => rfl, fun hf => absurd hei (hne hf), fun hn => absurd hei hn⟩
    rw [hei]
    have hs : Surface.SideLeTwo side := fun p q r hpq hqr => by
      rw [← hG] at hpq hqr
      have := incidences_eq_or_eq_or_eq (G := G) hpq rfl hqr.symm
      tauto
    refine (Checks.isHiattFlip_cases hs h (j := side f₁ (k₁ + 1)) (m := side f₁ (k₁ + 2))
      (l := side f₂ (k₂ + 1)) (k := side f₂ (k₂ + 2)) ?_ ?_ hX hX' rfl).1.trans (map_inv₀ S _).symm
    · ext n
      fin_cases n <;> simp
    · ext n
      fin_cases n <;> simp [h.2.1]
  have he := coe_map_square h hG hX' hX hei
  by_cases hf : G.IsFoldedSide (side f₁ k₁) e
  · exact ⟨_, Subtype.ext ((he.1 hf).trans (map_mul S _ _).symm), fun hi => absurd hi hei,
      fun _ => rfl, fun _ hf' => absurd hf hf'⟩
  · refine ⟨_, Subtype.ext ((he.2 hf).trans ?_), fun hi => absurd hi hei, fun hf' => absurd hf' hf,
      fun _ _ => rfl⟩
    refine Eq.trans ?_ (map_mul S _ _).symm
    rw [map_quantumFlipFactor]

/-- **The quantum flip is the official coordinate change on the squares of the generators.** For
gluing data of two triangulations that differ by a diagonal exchange, a map between the skew fields
with parameter `ω ^ 4` is the quantum flip exactly when it is the restriction of the coordinate
change between the square root fraction algebras. -/
theorem isQuantumFlipMap_iff_of_isHiattFlip (h : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ)
    (hG : G.side = side) (hG' : G'.side = side')
    (Φ : Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G'.skewAdjacency →ₐ[R]
      Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G.skewAdjacency) :
    G.IsQuantumFlipMap G' (ω ^ 4) (Equiv.refl E) (side f₁ k₁) Φ ↔
      ∀ x, squareFraction G hG ω (Φ x) = θ (squareFraction G' hG' ω x) := by
  have hinj : Function.Injective (squareFraction (R := R) G hG ω) :=
    (squareFraction G hG ω).toRingHom.injective
  choose y hy hi hf hn using exists_map_generator h hG hG'
  have key : (∀ x, squareFraction G hG ω (Φ x) = θ (squareFraction G' hG' ω x)) ↔
      ∀ e, Φ (G'.fractionGen (ω ^ 4) e) = y e := by
    refine ⟨fun H e => hinj ((H _).trans (hy e)), fun H x => Subtype.ext ?_⟩
    have : (squareField G hG ω).comp Φ = (balancedFraction ω side).val.comp
        ((θ : balancedFraction ω side' →ₐ[R] balancedFraction ω side).comp
          (squareFraction G' hG' ω)) :=
      Canon.BasedQuantumTorus.fractionAlgHom_ext_gen fun e =>
        (congrArg (squareField G hG ω) (H e)).trans (congrArg Subtype.val (hy e)).symm
    exact AlgHom.congr_fun this x
  rw [key]
  constructor
  · intro hΦ e
    by_cases hei : e = side f₁ k₁
    · exact (hi e hei).symm ▸ hei ▸ hΦ.map_diagonal
    · by_cases hfe : G.IsFoldedSide (side f₁ k₁) e
      · exact (hΦ.map_folded e hfe).trans (hf e hfe).symm
      · exact (hΦ.map_of_ne e hei hfe).trans (hn e hei hfe).symm
  · exact fun H => ⟨isFlip_of_isHiattFlip h hG hG', (H _).trans (hi _ rfl),
      fun e hfe => (H e).trans (hf e hfe), fun e hei hfe => (H e).trans (hn e hei hfe)⟩

omit [Fintype F] [DecidableEq F] in
/-- An algebra map from the skew field of a based quantum torus to a division ring takes its values
in a given subalgebra closed under inverses if it does so on the generators. -/
theorem apply_mem_of_apply_gen_mem {u : Rˣ} {L : Matrix E E ℤ} {D : Type*} [DivisionRing D]
    [Algebra R D] (f : Canon.BasedQuantumTorus.FractionRing u L →ₐ[R] D) (P : Subalgebra R D)
    (hP : ∀ x ∈ P, x⁻¹ ∈ P)
    (h : ∀ e,
      f (Canon.BasedQuantumTorus.toFractionRing u L (Canon.BasedQuantumTorus.gen u L e)) ∈ P)
    (x : Canon.BasedQuantumTorus.FractionRing u L) : f x ∈ P := by
  have hu : ∀ (v : Rˣ) (z : D), (v : R) • z ∈ P → z ∈ P := fun v z hz => by
    simpa [smul_smul] using P.smul_mem hz ((v⁻¹ : Rˣ) : R)
  have hmul := fun a b => congrArg f
    (Canon.BasedQuantumTorus.toFractionRing_monomial_mul (u := u) (L := L) a b)
  simp only [map_mul, map_smul] at hmul
  let T : AddSubgroup (E → ℤ) :=
    { carrier := {a | f (Canon.BasedQuantumTorus.toFractionRing u L
        (Canon.BasedQuantumTorus.monomial u L a)) ∈ P}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => hu _ _ (hmul a b ▸ mul_mem ha hb)
      neg_mem' := fun {a} ha => by
        have h0 := (map_ne_zero f).2
          (Canon.BasedQuantumTorus.toFractionRing_monomial_ne_zero (u := u) (L := L) a)
        have h1 := hmul a (-a)
        rw [← eq_inv_mul_iff_mul_eq₀ h0] at h1
        exact h1.symm.subst (motive := (· ∈ P)) (mul_mem (hP _ ha) (P.smul_mem (by simp) _)) }
  have hT : ∀ a, a ∈ T := fun a => by
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    rw [show (Pi.single i (a i) : E → ℤ) = a i • Pi.single i (1 : ℤ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]]
    exact zsmul_mem (show Pi.single i 1 ∈ T from h i) _
  have key : ∀ y, f (Canon.BasedQuantumTorus.toFractionRing u L y) ∈ P := fun y => by
    have hy := Canon.BasedQuantumTorus.mem_span_monomial _ _ y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact hT a
    | zero => simp
    | add y z _ _ hy hz => simpa using add_mem hy hz
    | smul r y _ hy => simpa using Subalgebra.smul_mem _ hy r
  obtain ⟨r, s, -, rfl⟩ := Canon.BasedQuantumTorus.exists_inv_mul_eq _ _ x
  rw [map_mul, map_inv₀]
  exact mul_mem (hP _ (key s)) (key r)

/-- The restriction of the official coordinate change to the squares of the generators is a quantum
flip, and the only one. -/
theorem existsUnique_isQuantumFlipMap (h : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ)
    (hG : G.side = side) (hG' : G'.side = side') :
    ∃! Φ : Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G'.skewAdjacency →ₐ[R]
        Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G.skewAdjacency,
      G.IsQuantumFlipMap G' (ω ^ 4) (Equiv.refl E) (side f₁ k₁) Φ := by
  have hinj : Function.Injective (squareField (R := R) G hG ω) :=
    (squareField G hG ω).toRingHom.injective
  let B := (balancedFraction ω side).val.comp
    ((θ : balancedFraction ω side' →ₐ[R] balancedFraction ω side).comp (squareFraction G' hG' ω))
  have hB : ∀ x, B x ∈ (squareField G hG ω).range :=
    apply_mem_of_apply_gen_mem B _ (fun _ ⟨y, hy⟩ => ⟨y⁻¹, by rw [← hy]; exact map_inv₀ _ _⟩)
      fun e => (exists_map_generator h hG hG' e).imp fun y hy => (congrArg Subtype.val hy.1).symm
  let Φ := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp (B.codRestrict _ hB)
  have hΦ : ∀ x, squareFraction G hG ω (Φ x) = θ (squareFraction G' hG' ω x) := fun x => by
    have := congrArg Subtype.val
      ((AlgEquiv.ofInjective _ hinj).apply_symm_apply (B.codRestrict _ hB x))
    exact Subtype.ext this
  refine ⟨Φ, (isQuantumFlipMap_iff_of_isHiattFlip h hG hG' Φ).2 hΦ, fun Ψ hΨ => ?_⟩
  have hΨ' := (isQuantumFlipMap_iff_of_isHiattFlip h hG hG' Ψ).1 hΨ
  exact AlgHom.ext fun x => (squareFraction G hG ω).toRingHom.injective
    ((hΨ' x).trans (hΦ x).symm)

/-- **The quantum flip and the official coordinate change.** Let `θ` be the coordinate change of a
diagonal exchange of ideal triangulations. For gluing data with the same sides, a map between the
skew fields of the Chekhov–Fock algebras with parameter `ω ^ 4` is the quantum flip exactly when it
is the restriction of `θ` to the squares of the generators. -/
theorem isQuantumFlipMap_iff {S : Type*} [TopologicalSpace S] {ω : ℂˣ}
    {T T' : Surface.IdealTriangulation S F E}
    {θ : balancedFraction ω T'.side ≃ₐ[ℂ] balancedFraction ω T.side}
    (h : IsDiagonalExchangeCoordinateChange ω T T' f₁ k₁ f₂ k₂ θ) (hG : G.side = T.side)
    (hG' : G'.side = T'.side)
    (Φ : Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G'.skewAdjacency →ₐ[ℂ]
      Canon.BasedQuantumTorus.FractionRing (ω ^ 4) G.skewAdjacency) :
    G.IsQuantumFlipMap G' (ω ^ 4) (Equiv.refl E) (T.side f₁ k₁) Φ ↔
      ∀ x, squareFraction G hG ω (Φ x) = θ (squareFraction G' hG' ω x) :=
  isQuantumFlipMap_iff_of_isHiattFlip h.2 hG hG' Φ

end Published3.Links
