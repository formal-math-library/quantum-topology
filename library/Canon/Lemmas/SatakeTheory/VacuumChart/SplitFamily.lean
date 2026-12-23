import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Representation
import Canon.Lemmas.SatakeTheory.VacuumChart.ReducedLifts
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusAction
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusDerivations
import Canon.Lemmas.SatakeTheory.VacuumChart.VerticalFields

/-!
# The family twisted by exponentials is submersive at the split torsor

A family of torsors of a reductive group induced from a submersive family of torsors of a split
torus is twisted by exponentials of derivations of weights not zero, with parameters as
coefficients. If these derivations span the first cohomology of the adjoint bundle in the weights
not zero, the twisted family is submersive.

## Main results

* `SatakeTheory.CoarseFunctor.isSubmersiveAt_split`
-/

noncomputable section

open TensorProduct CategoryTheory RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsSelfPairing IsReductive
  BorelTorus)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Vertical

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {T : AffineTorsor k H B} {η η' : Module.End k T}

/-- Vertical derivations agree if they do so on a reduction. -/
theorem eq_of_apply_homAlong {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
    {U : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T U) (h : η ∈ verticalDerivations T)
    (h' : η' ∈ verticalDerivations T) (hr : ∀ a, r.toAlgHom (η a) = r.toAlgHom (η' a)) :
    η = η' := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨n, c, w, hc, hw, -, ha⟩ := T.coaction.exists_equivariant_row (S := ⊤)
    (fun x _ ↦ LinearMap.rTensor_surjective H (fun x ↦ ⟨⟨x, trivial⟩, rfl⟩) _) (x := a) trivial
  let v : T.rows c := ⟨w, (mem_equivariantRows _ _).2 hw⟩
  have hv : h.mapRows v = h'.mapRows v := (r.bijective_mapRows hc).1 <|
    Subtype.ext <| funext fun j ↦ hr (w j)
  refine (Submodule.span_le (p := LinearMap.eqLocus η η')).2 ?_ ha
  rintro _ ⟨j, rfl⟩
  exact congrFun (congrArg Subtype.val hv) j

/-- Vertical derivations are linear over the base. -/
theorem apply_algebraMap_mul (h : η ∈ verticalDerivations T) (b : B) (a : T) :
    η (algebraMap B T b * a) = algebraMap B T b * η a := by
  rw [h.leibniz, h.apply_algebraMap]
  simp

end Vertical

section Extend

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {T : TwoChartTorsor H C R}

/-- Čech coboundaries at a point are differences of vertical lifts. -/
theorem exists_extendChartLifts_cech [Algebra.FiniteType k H] {n : ℕ}
    {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {R' : Type u} [CommRing R']
    [Algebra k R'] {φ : R →ₐ[k] R'} (hφ : Function.Surjective φ) {T' : TwoChartTorsor H C R'}
    (p : TwoChartTorsor.Hom φ T T')
    (y : (T'.P₀.rows fun i j ↦ antipode k (d j i)) × T'.P₁.rows fun i j ↦ antipode k (d j i)) :
    ∃ e₀ e₁, ExtendChartLifts T 0 e₀ e₁ ∧ ∀ x, p.map (e₀ x - e₁ x) =
      (adjointDerivation T'.P hd (T'.cech _ 0 y)).1 (p.map x) := by
  have hc := isComatrix_antipode_adjoint hd
  obtain ⟨y₀, hy₀⟩ := surjective_mapRows (TensorProduct.map_surjective hφ Function.surjective_id)
    hc p.hom₀ y.1
  obtain ⟨y₁, hy₁⟩ := surjective_mapRows (TensorProduct.map_surjective hφ Function.surjective_id)
    hc p.hom₁ y.2
  refine ⟨_, _, extendChartLifts_adjointDerivation hd T y₀ y₁, fun x ↦ ?_⟩
  have h₁ : T'.cech _ 0 y = p.homOverlap.mapRows (T.ι₀.mapRows y₀ - T.ι₁.mapRows y₁) := by
    rw [show y = p.mapPair (y₀, y₁) from (Prod.ext hy₀ hy₁).symm, TwoChartTorsor.Hom.cech_mapPair]
    congr 1
    show T.ι₀.mapRows y₀ - (↑(C.coord R ^ (0 : ℤ)) : R ⊗[k] C.A) • T.ι₁.mapRows y₁ = _
    rw [zpow_zero, Units.val_one, one_smul]
  rw [h₁]
  refine Eq.trans ?_ (apply_adjointDerivation hd p.homOverlap _ x)
  rw [map_sub (adjointDerivation T.P hd)]
  rfl

/-- A derivation of the coefficients of polynomials with given values of the variables. -/
theorem exists_derivation_mvPolynomial {m : ℕ} (D : Derivation k R R)
    (f : Fin m → MvPolynomial (Fin m) R) :
    ∃ D' : Derivation k (MvPolynomial (Fin m) R) (MvPolynomial (Fin m) R),
      (∀ r, D' (.C r) = .C (D r)) ∧ ∀ i, D' (.X i) = f i := by
  obtain ⟨D', hD⟩ := exists_derivation_algebraMap (B := MvPolynomial (Fin m) R) D
  refine ⟨D' + (MvPolynomial.mkDerivation R fun i ↦ f i - D' (.X i)).restrictScalars k,
    fun r ↦ ?_, fun i ↦ ?_⟩
  · have h : D' (.C r) = .C (D r) := hD r
    simp [h]
  · simp

end Extend

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing B] [Algebra k B] (hG : IsReductive k H)
  {P : BorelTorus k H Λ} {C : TwoChartCurve k}
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG in
/-- The Kodaira–Spencer map of an induced family with rows of weights not zero added. -/
theorem exists_extendChartLifts_split {z : B →ₐ[k] k} {T : TwoChartTorsor H C B}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong P.torus T U)
    {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    (r₀ : FamilyAlong P.torus T₀ U₀) {p : TwoChartTorsor.Hom z T T₀} {u : TwoChartTorsor.Hom z U U₀}
    (hpu : r.Commutes r₀ p u) (hu : IsSubmersiveAt u) {m : ℕ}
    {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)}
    (hspan : ∀ ψ : Λ, ψ ≠ 0 → ∀ w ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ,
      ∃ a : Fin m → k, w - ∑ i, a i • p.homOverlap.mapRows (v i) ∈ LinearMap.range (T₀.cech _ 0))
    (w : T₀.P.rows fun i j ↦ antipode k (d j i)) :
    ∃ D e₀ e₁, ExtendChartLifts T D e₀ e₁ ∧ ∃ a : Fin m → k, ∀ x,
      p.map (e₀ x - e₁ x) + ∑ i, a i • p.map ((adjointDerivation T.P hd (v i)).1 x) =
        (adjointDerivation T₀.P hd w).1 (p.map x) := by
  have hz : Function.Surjective z := fun x ↦ ⟨algebraMap k B x, z.commutes x⟩
  have hc := isComatrix_antipode_adjoint hd
  have hw : w ∈ ⨆ χ, weightRows r₀.hom (fun i j ↦ antipode k (d j i)) χ := by
    rw [iSup_weightRows r₀.hom hc]; trivial
  induction hw using Submodule.iSup_induction' with
  | zero => exact ⟨0, 0, 0, .zero T, 0, fun x ↦ by simp⟩
  | add w w' _ _ hw hw' =>
    obtain ⟨D, e₀, e₁, h, a, ha⟩ := hw
    obtain ⟨D', e₀', e₁', h', a', ha'⟩ := hw'
    refine ⟨_, _, _, h.add h', a + a', fun x ↦ ?_⟩
    have h₁ : (adjointDerivation T₀.P hd (w + w')).1 (p.map x) =
        (adjointDerivation T₀.P hd w).1 (p.map x) + (adjointDerivation T₀.P hd w').1 (p.map x) := by
      rw [map_add]; rfl
    rw [h₁, ← ha, ← ha']
    simp only [LinearMap.add_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_sub,
      map_add]
    abel
  | mem ψ w hw =>
    by_cases hψ : ψ = 0
    · subst hψ
      obtain ⟨ε, hε, hr⟩ := exists_verticalDerivation_of_weight_zero hG hd r₀.hom hw
      obtain ⟨D, e₀, e₁, h, he⟩ := hu ε hε
      obtain ⟨⟨N, c, σ, hc, hσ, -, htop⟩, -, ⟨μ, hμ⟩, -⟩ := hG.exists_representation
      obtain ⟨e₀', e₁', h', h₀, h₁⟩ := h.exists_along hσ hc hμ htop r
      obtain ⟨w', hw'⟩ := (adjointDerivation T.P hd).surjective ⟨_, h'.sub_mem⟩
      have hw' (x) : (adjointDerivation T.P hd w').1 x = e₀' x - e₁' x := by rw [hw']; rfl
      refine ⟨D, e₀', e₁', h', 0, fun x ↦ ?_⟩
      have hx (x) : p.map (e₀' x - e₁' x) =
          (adjointDerivation T₀.P hd (p.homOverlap.mapRows w')).1 (p.map x) := by
        rw [← hw']
        exact apply_adjointDerivation hd p.homOverlap w' x
      have key := eq_of_apply_homAlong r₀.hom
        (adjointDerivation T₀.P hd (p.homOverlap.mapRows w')).2 (adjointDerivation T₀.P hd w).2
        fun a ↦ by
          obtain ⟨x, rfl⟩ := p.homOverlap.surjective (TwoChartTorsor.surjective_map_id hz _) a
          have hp (x) : r₀.hom.toAlgHom (p.map x) = u.map (r.hom.toAlgHom x) :=
            DFunLike.congr_fun hpu.comp x
          refine (congrArg r₀.hom.toAlgHom (hx x).symm).trans ?_
          rw [hp, map_sub, h₀, h₁, he, ← hp]
          exact (hr _).symm
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rw [hx, key]
    · obtain ⟨a, y, hy⟩ := hspan ψ hψ w hw
      obtain ⟨e₀, e₁, h, he⟩ := exists_extendChartLifts_cech hd hz p y
      refine ⟨_, _, _, h, a, fun x ↦ ?_⟩
      let L : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] T₀.P := LinearMap.applyₗ (p.map x) ∘ₗ
        (verticalDerivations T₀.P).subtype ∘ₗ (adjointDerivation T₀.P hd).toLinearMap
      have h₁ : p.map (e₀ x - e₁ x) = L w - ∑ i, a i • L (p.homOverlap.mapRows (v i)) := by
        refine (he x).trans ((congrArg L hy).trans ?_)
        simp only [map_sub, map_sum, map_smul]
      have h₂ (i) : p.map ((adjointDerivation T.P hd (v i)).1 x) = L (p.homOverlap.mapRows (v i)) :=
        apply_adjointDerivation hd p.homOverlap _ x
      simp only [h₁, h₂, sub_add_cancel]
      rfl

variable [IsAddTorsionFree Λ]

include hG in
/-- **The family twisted by exponentials is submersive at the split torsor**, if the torus torsors
are a submersive family and the rows of weights not zero span the first cohomology. -/
theorem isSubmersiveAt_split {z : B →ₐ[k] k} {T : TwoChartTorsor H C B}
    {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B} (r : FamilyAlong P.torus T U)
    {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    (r₀ : FamilyAlong P.torus T₀ U₀) {p : TwoChartTorsor.Hom z T T₀} {u : TwoChartTorsor.Hom z U U₀}
    (hpu : r.Commutes r₀ p u) (hu : IsSubmersiveAt u) {m : ℕ} {χ : Fin m → Λ} (hχ : ∀ i, χ i ≠ 0)
    {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
    (hspan : ∀ ψ : Λ, ψ ≠ 0 → ∀ w ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ,
      ∃ a : Fin m → k, w - ∑ i, a i • p.homOverlap.mapRows (v i) ∈ LinearMap.range (T₀.cech _ 0))
    {T' : TwoChartTorsor H C (MvPolynomial (Fin m) B)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B (MvPolynomial (Fin m) B)) T T')
    {η : Fin m → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r hd (hχ i) (hv i)).1 a))
    {ψ : MvPolynomial (Fin m) B →ₐ[k] k} (hψ : ∀ i, ψ (.X i) = 0) (q : TwoChartTorsor.Hom ψ T' T₀)
    (hq : ∀ a, q.map (j.map a) = p.map a)
    (h : ∀ a, q.map ((paramWord (List.ofFn fun i ↦ (.X i, η i))).toAlgHom a) = q.map a) :
    IsSubmersiveAt (q.ofTwist h) := by
  refine isSubmersiveAt_ofTwist (fun p hp ↦ ?_) fun ε hε ↦ ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hψ i
  obtain ⟨w, hw⟩ := (adjointDerivation T₀.P hd).surjective ⟨ε, hε⟩
  obtain ⟨D, e₀, e₁, h', a, ha⟩ := exists_extendChartLifts_split hG hd r r₀ hpu hu hspan w
  obtain ⟨D', hD, hX⟩ := exists_derivation_mvPolynomial D fun i ↦ algebraMap k _ (a i)
  obtain ⟨e₀', e₁', h'', h₀, h₁⟩ := h'.exists_extend j hD
  refine ⟨D', e₀', e₁', h'', fun x ↦ ?_⟩
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, hX, AlgHom.commutes]
  have hε' (a) : ε a = (adjointDerivation T₀.P hd w).1 a := by rw [hw]
  have key (y : T.P) : q.map (e₀' (j.map y) - e₁' (j.map y)) +
      ∑ i, paramHom T₀.P (algebraMap k k (a i)) * q.map ((η i).1 (j.map y)) =
        ε (q.map (j.map y)) := by
    rw [h₀, h₁, ← map_sub, hq, hq, hε', ← ha]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hη, hq, paramHom_algebraMap, Algebra.smul_def]
    rfl
  induction x using j.homOverlap.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add q.map, map_add ε, ← hx, ← hy]
    simp only [map_add, mul_add, Finset.sum_add_distrib, map_sub]
    abel
  | mul x y =>
    have h₂ : e₀' (algebraMap _ T'.P x * j.map y) - e₁' (algebraMap _ T'.P x * j.map y) =
        algebraMap _ T'.P x * (e₀' (j.map y) - e₁' (j.map y)) :=
      apply_algebraMap_mul h''.sub_mem x (j.map y)
    have h₃ (i) : (η i).1 (algebraMap _ T'.P x * j.map y) =
        algebraMap _ T'.P x * (η i).1 (j.map y) :=
      apply_algebraMap_mul (η i).2.1 x (j.map y)
    have h₄ : ε (q.map (algebraMap _ T'.P x) * q.map (j.map y)) =
        q.map (algebraMap _ T'.P x) * ε (q.map (j.map y)) := by
      rw [q.map_algebraMap]
      exact apply_algebraMap_mul hε _ _
    show q.map (e₀' (algebraMap _ T'.P x * j.map y) - e₁' (algebraMap _ T'.P x * j.map y)) +
      ∑ i, paramHom T₀.P (algebraMap k k (a i)) *
        q.map ((η i).1 (algebraMap _ T'.P x * j.map y)) = ε (q.map (algebraMap _ T'.P x * j.map y))
    rw [h₂, map_mul, map_mul, h₄, ← key, mul_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [h₃, map_mul, mul_left_comm]

end SatakeTheory.CoarseFunctor
