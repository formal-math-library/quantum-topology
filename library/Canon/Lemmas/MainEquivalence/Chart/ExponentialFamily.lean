import Canon.Lemmas.MainEquivalence.Chart.Grading
import Canon.Lemmas.MainEquivalence.Chart.Scaling
import Canon.Lemmas.MainEquivalence.Chart.TwistedFamily

/-!
# Families of torsors along exponentials

Let `η i` be locally nilpotent vertical derivations over the overlap of a family of torsors over
`R`. Over the polynomials in variables `x i` the restriction of the family from the second chart may
be followed by the product of the exponentials of the `x i • η i`. If the multiplicative group acts
on the family and the `η i` have weights `w i`, the new family does not change when the `x i` are
scaled with these weights. If the values at a point of the Kodaira–Spencer map of the family and of
the `η i` span, it is submersive near the point with `x i = 0`, off the zeros of a function of
weight zero.

## Main definitions

* `SatakeTheory.CoarseFunctor.paramExp`: the product of exponentials, for any coefficients.

## Main results

* `SatakeTheory.CoarseFunctor.exists_scale_paramExp`: scaling.
* `SatakeTheory.CoarseFunctor.exists_isSubmersiveAt_paramExp`: the Kodaira–Spencer map at the point.
* `SatakeTheory.CoarseFunctor.exists_isWeightedHomogeneous_mem_smoothIdeal`: the submersive locus.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R'']

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {ψ : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- A map of families that commutes with automorphisms over the overlap is a map of the twisted
families. -/
def Hom.twist (q : Hom ψ T T') {θ : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) T.P T.P}
    {θ' : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] C.A)) T'.P T'.P}
    (h : ∀ a, q.map (θ.toAlgHom a) = θ'.toAlgHom (q.map a)) : Hom ψ (T.twist θ) (T'.twist θ') :=
  { q with
    comm₁ := AlgHom.ext fun a ↦ (h _).trans
      (congrArg θ'.toAlgHom (DFunLike.congr_fun q.comm₁ a)) }

end ClassicalLanglands.BunG.TwoChartTorsor

namespace SatakeTheory.CoarseFunctor

variable [CharZero k]

section Word

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- Maps of torsors carry words of exponentials to words of exponentials. -/
theorem apply_expWord_of_forall₂ (f : AffineTorsor.Hom ψ P P')
    {L : List (B × nilpotentDerivations P)} {L' : List (B' × nilpotentDerivations P')}
    (h : List.Forall₂ (fun p p' ↦ ∀ a, algebraMap B' P' (ψ p.1) * f.toAlgHom (p.2.1 a) =
      algebraMap B' P' p'.1 * p'.2.1 (f.toAlgHom a)) L L') (a : P) :
    f.toAlgHom ((expWord L).toAlgHom a) = (expWord L').toAlgHom (f.toAlgHom a) := by
  induction h generalizing a with
  | nil => rfl
  | @cons p p' L L' hp _ ih =>
    refine (apply_expHom f (η := scale p.1 p.2) (η' := scale p'.1 p'.2) (fun a ↦ ?_)
      ((expWord L).toAlgHom a)).trans (congrArg _ (ih a))
    show f.toAlgHom (algebraMap B P p.1 * p.2.1 a) = algebraMap B' P' p'.1 * p'.2.1 (f.toAlgHom a)
    rw [map_mul, f.map_algebraMap, hp]


omit [CharZero k] in
/-- The extension of a locally nilpotent vertical derivation along a map of torsors. -/
def pushNilpotent (f : AffineTorsor.Hom ψ P P') (η : nilpotentDerivations P) :
    nilpotentDerivations P' :=
  (exists_nilpotentDerivation f η).choose

omit [CharZero k] in
theorem pushNilpotent_apply (f : AffineTorsor.Hom ψ P P') (η : nilpotentDerivations P) (a : P) :
    (pushNilpotent f η).1 (f.toAlgHom a) = f.toAlgHom (η.1 a) :=
  (exists_nilpotentDerivation f η).choose_spec a

omit [CharZero k] in
/-- Vertical derivations are linear over the base. -/
theorem apply_algebraMap_mul {η : Module.End k P} (h : η ∈ verticalDerivations P) (b : B) (a : P) :
    η (algebraMap B P b * a) = algebraMap B P b * η a := by
  rw [h.leibniz, h.apply_algebraMap]
  simp

end Word

variable {ψ : R →ₐ[k] R'} {χ : R' →ₐ[k] R''} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {T'' : TwoChartTorsor H C R''} {n : ℕ}

/-- The product of the exponentials of multiples of vertical derivations of a family, on a family
over it. -/
def paramExp (q : TwoChartTorsor.Hom ψ T T') (η : Fin n → nilpotentDerivations T.P)
    (c : Fin n → R') : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] C.A)) T'.P T'.P :=
  paramWord (List.ofFn fun i ↦ (c i, pushNilpotent q.homOverlap (η i)))

/-- Maps of families that multiply the derivations commute with the exponentials. -/
theorem apply_paramExp {ψ' : R →ₐ[k] R''} {q : TwoChartTorsor.Hom ψ T T'}
    {η : Fin n → nilpotentDerivations T.P} {c : Fin n → R'} {q' : TwoChartTorsor.Hom ψ' T T''}
    {c' : Fin n → R''} (g : TwoChartTorsor.Hom χ T' T'')
    (h : ∀ i a, paramHom T''.P (χ (c i)) * g.map (q.map ((η i).1 a)) =
      paramHom T''.P (c' i) * (pushNilpotent q'.homOverlap (η i)).1 (g.map (q.map a))) (a : T'.P) :
    g.map ((paramExp q η c).toAlgHom a) = (paramExp q' η c').toAlgHom (g.map a) := by
  refine apply_expWord_of_forall₂ g.homOverlap ?_ a
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
  refine ⟨by simp, fun j hj hj' ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  intro a
  have hc (x : R') : Algebra.TensorProduct.map χ (AlgHom.id k C.A) (x ⊗ₜ 1) = χ x ⊗ₜ 1 := by simp
  rw [hc]
  let η' := pushNilpotent q.homOverlap (η ⟨j, by simpa using hj⟩)
  let η'' := pushNilpotent q'.homOverlap (η ⟨j, by simpa using hj⟩)
  show paramHom T''.P (χ (c ⟨j, _⟩)) * g.map (η'.1 a) = paramHom T''.P (c' ⟨j, _⟩) * η''.1 (g.map a)
  induction a using q.homOverlap.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | mul x a =>
    have h₁ : η'.1 (algebraMap _ T'.P x * q.map a) =
        algebraMap _ T'.P x * q.map ((η ⟨j, by simpa using hj⟩).1 a) :=
      (apply_algebraMap_mul η'.2.1 x _).trans (congrArg _ (pushNilpotent_apply q.homOverlap _ a))
    show _ * g.map (η'.1 (algebraMap _ T'.P x * q.map a)) =
      _ * η''.1 (g.map (algebraMap _ T'.P x * q.map a))
    rw [h₁, map_mul, map_mul, g.map_algebraMap, apply_algebraMap_mul η''.2.1, mul_left_comm, h,
      mul_left_comm]

/-- **Scaling the coefficients of the exponentials** by the weights of the derivations does not
change the twisted family. -/
theorem exists_scale_paramExp {e₀ : Module.End k T.P₀} {e₁ : Module.End k T.P₁}
    {e : Module.End k T.P} (he : IsFamilyGrading T e₀ e₁ e) {η : Fin n → nilpotentDerivations T.P}
    {w : Fin n → ℤ} (hη : ∀ i, (η i).1 ∈ weightDerivations T.P e (w i))
    (q : TwoChartTorsor.Hom ψ T T') (c : Fin n → R') (g : TwoChartTorsor.Hom χ T' T'')
    {χ' : R' →ₐ[k] R''} (hψ : χ'.comp ψ = χ.comp ψ) (u : R''ˣ)
    (hc : ∀ i, χ' (c i) * ↑(u ^ w i) = χ (c i)) :
    Nonempty (TwoChartTorsor.Hom χ' (T'.twist (paramExp q η c))
      (T''.twist (paramExp (g.comp q) η fun i ↦ χ (c i)))) := by
  obtain ⟨s, -, -, hs⟩ := he.exists_scale (g.comp q) u
  obtain ⟨g', hg'⟩ := q.exists_factor (χ := χ') hψ.symm s
  have hg' (a : T.P) : g'.map (q.map a) = s.map a :=
    DFunLike.congr_fun (congrArg (fun z ↦ z.2.2) hg') a
  refine ⟨g'.twist fun a ↦ apply_paramExp g' (fun i a ↦ ?_) a⟩
  have ha : a ∈ ⨆ m : ℤ, e.eigenspace (m : k) := he.isGrading.iSup_eigenspace ▸ trivial
  rw [hg', hg']
  refine Submodule.iSup_induction _ (motive := fun a ↦ _ * s.map ((η i).1 a) =
    _ * (pushNilpotent (g.comp q).homOverlap (η i)).1 (s.map a)) ha (fun m a ha ↦ ?_) (by simp)
    fun x y hx hy ↦ by simp only [map_add, mul_add, hx, hy]
  have hη' : (η i).1 a ∈ e.eigenspace ((m + w i : ℤ) : k) := Module.End.mem_eigenspace_iff.2 <| by
    have := (hη i).2 a
    rw [Module.End.mem_eigenspace_iff.1 ha, map_smul, sub_eq_iff_eq_add] at this
    rw [this, ← add_smul, add_comm, Int.cast_add]
  have h₁ : (pushNilpotent (g.comp q).homOverlap (η i)).1
      (paramHom T''.P ↑(u ^ m) * (g.comp q).map a) =
        paramHom T''.P ↑(u ^ m) * (g.comp q).map ((η i).1 a) :=
    (apply_algebraMap_mul (pushNilpotent (g.comp q).homOverlap (η i)).2.1 _ _).trans
      (congrArg _ (pushNilpotent_apply (g.comp q).homOverlap _ a))
  rw [hs _ _ hη', hs _ _ ha, h₁, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← hc i, zpow_add,
    Units.val_mul]
  congr 2
  ring

omit [CharZero k] in
/-- A derivation of the coefficients extends to polynomials, with given values on the variables. -/
theorem exists_derivation_mvPolynomial (D : Derivation k R R) (c : Fin n → R) :
    ∃ D' : Derivation k (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R),
      (∀ r, D' (.C r) = .C (D r)) ∧ ∀ i, D' (.X i) = .C (c i) := by
  obtain ⟨D₁, h₁⟩ := exists_derivation_algebraMap (B := MvPolynomial (Fin n) R) D
  let D₂ := MvPolynomial.mkDerivation R fun i : Fin n ↦ .C (c i) - D₁ (.X i)
  refine ⟨D₁ + D₂.restrictScalars k, fun r ↦ ?_, fun i ↦ ?_⟩
  · exact (congrArg₂ (· + ·) (h₁ r) (D₂.map_algebraMap r)).trans (add_zero _)
  · simp [D₂]

/-- **A family along exponentials is submersive at a point** if the values there of the
Kodaira–Spencer map of the family and of the derivations span. -/
theorem exists_isSubmersiveAt_paramExp {R₀ : Type u} [CommRing R₀] [Algebra k R₀] {φ : R →ₐ[k] R₀}
    (hφ : Function.Surjective φ) {T₀ : TwoChartTorsor H C R₀} (p : TwoChartTorsor.Hom φ T T₀)
    {η : Fin n → nilpotentDerivations T.P}
    (hp : ∀ η' ∈ verticalDerivations T₀.P, ∃ D e₀ e₁, ∃ c : Fin n → R₀, ExtendChartLifts T D e₀ e₁ ∧
      ∀ a, p.map (e₀ a - e₁ a) + ∑ i, paramHom T₀.P (c i) * p.map ((η i).1 a) = η' (p.map a))
    {T₁ : TwoChartTorsor H C (MvPolynomial (Fin n) R)}
    (q : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R (MvPolynomial (Fin n) R)) T T₁) :
    ∃ g : TwoChartTorsor.Hom (φ.comp ((MvPolynomial.aeval (0 : Fin n → R)).restrictScalars k))
      (T₁.twist (paramExp q η .X)) T₀, IsSubmersiveAt g := by
  obtain ⟨p', hp'⟩ := q.exists_factor
    (χ := φ.comp ((MvPolynomial.aeval (0 : Fin n → R)).restrictScalars k))
    (AlgHom.ext fun r ↦ by simp) p
  have hp' (a : T.P) : p'.map (q.map a) = p.map a :=
    DFunLike.congr_fun (congrArg (fun z ↦ z.2.2) hp') a
  refine ⟨_, isSubmersiveAt_ofTwist (q := p') (fun x hx ↦ ?_) fun η' hη' ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp
  obtain ⟨D, e₀, e₁, c, h, he⟩ := hp η' hη'
  choose b hb using fun i ↦ hφ (c i)
  obtain ⟨D', hD, hX⟩ := exists_derivation_mvPolynomial D b
  obtain ⟨e₀', e₁', h', h₀, h₁⟩ := h.exists_extend q hD
  refine ⟨D', e₀', e₁', h', fun a ↦ ?_⟩
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, hX]
  have hε (r : R) : φ.comp ((MvPolynomial.aeval (0 : Fin n → R)).restrictScalars k) (.C r) = φ r := by
    simp
  simp only [hε, hb]
  induction a using q.homOverlap.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_sub_add_comm, mul_add, Finset.sum_add_distrib, ← hx, ← hy]
    ring
  | mul x a =>
    have h₂ := apply_algebraMap_mul h'.sub_mem x (q.map a)
    have h₃ (i : Fin n) : (pushNilpotent q.homOverlap (η i)).1 (algebraMap _ T₁.P x * q.map a) =
        algebraMap _ T₁.P x * q.map ((η i).1 a) :=
      (apply_algebraMap_mul (pushNilpotent q.homOverlap (η i)).2.1 _ _).trans
        (congrArg _ (pushNilpotent_apply q.homOverlap _ a))
    show p'.map ((e₀' - e₁') (algebraMap _ T₁.P x * q.map a)) + ∑ i, _ * p'.map
      ((pushNilpotent q.homOverlap (η i)).1 (algebraMap _ T₁.P x * q.map a)) =
        η' (p'.map (algebraMap _ T₁.P x * q.map a))
    simp only [h₂, h₃, map_mul, p'.map_algebraMap, hp', apply_algebraMap_mul hη', ← he a]
    rw [LinearMap.sub_apply, h₀, h₁, ← map_sub, hp', mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _)

/-- **The submersive locus of a family along exponentials is stable under scaling.** If the family
is submersive at a point where the variables vanish, it is so where a function of weight zero does
not vanish that is one at the point. -/
theorem exists_isWeightedHomogeneous_mem_smoothIdeal [Algebra.FiniteType k H]
    {e₀ : Module.End k T.P₀} {e₁ : Module.End k T.P₁} {e : Module.End k T.P}
    (he : IsFamilyGrading T e₀ e₁ e) {η : Fin n → nilpotentDerivations T.P} {w : Fin n → ℤ}
    (hη : ∀ i, (η i).1 ∈ weightDerivations T.P e (w i)) {R₀ : Type u} [CommRing R₀] [Algebra k R₀]
    {φ : R →ₐ[k] R₀} (hφ : Function.Surjective φ) {T₀ : TwoChartTorsor H C R₀}
    {T₁ : TwoChartTorsor H C (MvPolynomial (Fin n) R)}
    {q : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R (MvPolynomial (Fin n) R)) T T₁}
    {g : TwoChartTorsor.Hom (φ.comp ((MvPolynomial.aeval (0 : Fin n → R)).restrictScalars k))
      (T₁.twist (paramExp q η .X)) T₀} (hg : IsSubmersiveAt g) :
    ∃ f ∈ smoothIdeal (T₁.twist (paramExp q η .X)), MvPolynomial.IsWeightedHomogeneous w f 0 ∧
      φ (MvPolynomial.aeval 0 f) = 1 := by
  obtain ⟨x, hx, hx₁⟩ := hg.exists_mem_smoothIdeal fun y ↦ by
    obtain ⟨r, rfl⟩ := hφ y
    exact ⟨MvPolynomial.C r, by simp⟩
  let I := (smoothIdeal (T₁.twist (paramExp q η .X))).restrictScalars k
  refine ⟨MvPolynomial.weightedHomogeneousComponent w 0 x,
    MvPolynomial.weightedHomogeneousComponent_mem_of_forall_scaleHom (I := I) (fun u ↦ ?_) 0,
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  · obtain ⟨m⟩ := exists_scale_paramExp he hη q .X (.id T₁)
      (χ' := (MvPolynomial.scaleHom w u).restrictScalars k) (AlgHom.ext fun r ↦ by simp)
      (Units.map (algebraMap k _).toMonoidHom u⁻¹) (fun i ↦ by
        rw [AlgHom.restrictScalars_apply, MvPolynomial.scaleHom_X, AlgHom.id_apply, ← map_zpow,
          Units.coe_map]
        show _ * algebraMap k _ _ = _
        rw [smul_mul_assoc, mul_comm, ← Algebra.smul_def, smul_smul, ← Units.val_mul, ← mul_zpow,
          mul_inv_cancel, one_zpow, Units.val_one, one_smul])
    exact map_mem_smoothIdeal (φ := (MvPolynomial.scaleHom (R := R) w u).restrictScalars k)
      (.of_bijective (MvPolynomial.bijective_scaleHom w u)) m hx
  · rw [← hx₁]
    simp [MvPolynomial.aeval_zero, MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_weightedHomogeneousComponent]

end SatakeTheory.CoarseFunctor
