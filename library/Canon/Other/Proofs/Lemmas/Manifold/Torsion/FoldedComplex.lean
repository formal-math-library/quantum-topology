import Canon.Other.Proofs.Lemmas.KnotPolynomial.FittingCharpoly
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyOrders
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Specialisation
import Canon.Other.Proofs.KnotPolynomial.ElementaryIdeal
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Complexes of length three folded into a square matrix

Let the last differential of a based complex of length three have a left inverse `r` and let the
first one reach the multiples of a non-zero element `c` by a map `s`. Then `(x, y) ↦ (d₂ x + s y,
r x)` is given by a square matrix when the Euler characteristic vanishes. Its determinant kills
the first homology, and where neither it nor `c` vanishes the complex is acyclic. Every prime
factor of the determinant divides `c` or an order of the first homology.

## Main results

* `Canon.BasedChainComplex.det_foldedMatrix_map_ne_zero`
* `Canon.BasedChainComplex.isAcyclic_baseChange_of_isModuleOrder`
* `Canon.BasedChainComplex.exists_unit_isAcyclic_iff_and_torsion_eq`
-/

noncomputable section

open Matrix

namespace Canon.BasedChainComplex

universe v

variable {R : Type*} [CommRing R] (C : BasedChainComplex R)
  (e : Fin (C.rank 1) ⊕ Fin (C.rank 3) ≃ Fin (C.rank 2) ⊕ Fin (C.rank 0))
  (s : Matrix (Fin (C.rank 1)) (Fin (C.rank 0)) R) (r : Matrix (Fin (C.rank 3)) (Fin (C.rank 2)) R)

/-- The square matrix of `(x, y) ↦ (d₂ x + s y, r x)`. -/
def foldedMatrix : Matrix (Fin (C.rank 1) ⊕ Fin (C.rank 3)) (Fin (C.rank 1) ⊕ Fin (C.rank 3)) R :=
  (fromBlocks (C.differential 1) s r 0).submatrix id e

variable {C e s r}

/-- The folded matrix on a vector. -/
theorem foldedMatrix_mulVec (v : Fin (C.rank 1) ⊕ Fin (C.rank 3) → R) :
    C.foldedMatrix e s r *ᵥ v =
      Sum.elim (C.differential 1 *ᵥ ((v ∘ e.symm) ∘ Sum.inl) + s *ᵥ ((v ∘ e.symm) ∘ Sum.inr))
        (r *ᵥ ((v ∘ e.symm) ∘ Sum.inl)) := by
  rw [foldedMatrix, submatrix_mulVec_equiv, fromBlocks_mulVec, zero_mulVec, add_zero]
  rfl

/-- Every pair is the image of a multiple by the determinant. -/
theorem det_smul_eq_mulVec (v : Fin (C.rank 1) ⊕ Fin (C.rank 3) → R) :
    (C.foldedMatrix e s r).det • v =
      C.foldedMatrix e s r *ᵥ ((C.foldedMatrix e s r).adjugate *ᵥ v) := by
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

variable {c : R} (hs : C.differential 0 * s = c • 1) (hr : r * C.differential 2 = 1)

include hs in
/-- Zero chains times `c` are boundaries. -/
theorem smul_mem_boundaries_zero (z : C.Chains 0) : c • z ∈ C.boundaries 0 :=
  ⟨s *ᵥ z, by
    show C.differential 0 *ᵥ (s *ᵥ z) = c • z
    rw [mulVec_mulVec, hs, smul_mulVec, one_mulVec]⟩

include hs in
/-- The determinant kills the first homology. -/
theorem det_smul_mem_boundaries_one [IsDomain R] (hc : c ≠ 0) {z : C.Chains 1}
    (hz : z ∈ C.cycles 1) : (C.foldedMatrix e s r).det • z ∈ C.boundaries 1 := by
  set D := (C.foldedMatrix e s r).det
  have h := det_smul_eq_mulVec (C := C) (e := e) (s := s) (r := r) (Sum.elim z 0)
  rw [foldedMatrix_mulVec] at h
  set u := ((C.foldedMatrix e s r).adjugate *ᵥ Sum.elim z 0) ∘ e.symm
  have h1 : C.differential 1 *ᵥ (u ∘ Sum.inl) + s *ᵥ (u ∘ Sum.inr) = D • z :=
    funext fun i => (congrFun h (Sum.inl i)).symm
  have hy : c • (u ∘ Sum.inr) = 0 := by
    have := congrArg (C.differential 0 *ᵥ ·) h1
    simp only [mulVec_add, mulVec_mulVec, hs, C.differential_mul 0, zero_mulVec, zero_add,
      smul_mulVec, one_mulVec, mulVec_smul] at this
    rw [this, show C.differential 0 *ᵥ z = 0 from LinearMap.mem_ker.1 hz, smul_zero]
  have hy' : u ∘ Sum.inr = 0 := funext fun i =>
    (mul_eq_zero.1 (congrFun hy i)).resolve_left hc
  rw [hy', mulVec_zero, add_zero] at h1
  exact ⟨u ∘ Sum.inl, h1⟩

include hr in
/-- If the determinant is not zero, every two-cycle bounds. -/
theorem mem_boundaries_two [IsDomain R] (hD : (C.foldedMatrix e s r).det ≠ 0) {z : C.Chains 2}
    (hz : z ∈ C.cycles 2) : z ∈ C.boundaries 2 := by
  classical
  set x := z - C.differential 2 *ᵥ (r *ᵥ z) with hx
  have hd : C.differential 1 *ᵥ x = 0 := by
    rw [hx, mulVec_sub, mulVec_mulVec (v := r *ᵥ z), C.differential_mul 1, zero_mulVec, sub_zero]
    exact LinearMap.mem_ker.1 hz
  have hrx : r *ᵥ x = 0 := by
    rw [hx, mulVec_sub, mulVec_mulVec (v := r *ᵥ z), hr, one_mulVec, sub_self]
  have h0 : C.foldedMatrix e s r *ᵥ (Sum.elim x 0 ∘ e) = 0 := by
    rw [foldedMatrix_mulVec]
    have : (Sum.elim x (0 : Fin (C.rank 0) → R) ∘ e) ∘ e.symm = Sum.elim x 0 := by
      funext i; simp
    rw [this, Sum.elim_comp_inl, Sum.elim_comp_inr, hd, hrx, mulVec_zero, add_zero]
    funext i; cases i <;> rfl
  have := eq_zero_of_mulVec_eq_zero hD h0
  have hx0 : x = 0 := funext fun i => by
    simpa using congrFun this (e.symm (Sum.inl i))
  exact ⟨r *ᵥ z, (sub_eq_zero.1 hx0).symm⟩

include hr in
/-- There are no three-cycles. -/
theorem eq_zero_of_mem_cycles_three {z : C.Chains 3} (hz : z ∈ C.cycles 3) : z = 0 := by
  rw [← one_mulVec z, ← hr, ← mulVec_mulVec,
    show C.differential 2 *ᵥ z = 0 from LinearMap.mem_ker.1 hz, mulVec_zero]

include hs hr in
/-- If an element kills the first homology then its product with `c` kills the cokernel of the
folded matrix, so the determinant divides a power of this product. -/
theorem det_dvd_pow_of_smul_mem_boundaries {x : R}
    (hx : ∀ z ∈ C.cycles 1, x • z ∈ C.boundaries 1) :
    (C.foldedMatrix e s r).det ∣ (c * x) ^ (C.rank 1 + C.rank 3) := by
  classical
  have key : ∀ w : Fin (C.rank 1) ⊕ Fin (C.rank 3) → R,
      ∃ v, C.foldedMatrix e s r *ᵥ v = (c * x) • w := fun w => by
    set a := w ∘ Sum.inl
    set b := w ∘ Sum.inr
    -- `c • w` is a cycle of degree one up to the image
    set z := c • a - s *ᵥ (C.differential 0 *ᵥ a)
    have hz : z ∈ C.cycles 1 := by
      show C.differential 0 *ᵥ z = 0
      rw [mulVec_sub, mulVec_smul, mulVec_mulVec (v := C.differential 0 *ᵥ a), hs, smul_mulVec,
        one_mulVec, sub_self]
    obtain ⟨v, hv⟩ := hx z hz
    replace hv : C.differential 1 *ᵥ v = x • z := hv
    set X := v - C.differential 2 *ᵥ (r *ᵥ v) + (c * x) • (C.differential 2 *ᵥ b)
    refine ⟨Sum.elim X (x • (C.differential 0 *ᵥ a)) ∘ e, ?_⟩
    have : (Sum.elim X (x • (C.differential 0 *ᵥ a)) ∘ e) ∘ e.symm =
        Sum.elim X (x • (C.differential 0 *ᵥ a)) := by
      funext i; simp
    rw [foldedMatrix_mulVec, this, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have h1 : C.differential 1 *ᵥ X = x • z := by
      simp only [X, mulVec_add, mulVec_sub, mulVec_smul, mulVec_mulVec, C.differential_mul 1,
        ← Matrix.mul_assoc, Matrix.zero_mul, zero_mulVec, smul_zero, sub_zero, add_zero, hv]
    have h3 : r *ᵥ X = (c * x) • b := by
      simp only [X, mulVec_add, mulVec_sub, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hr,
        Matrix.one_mul, one_mulVec, sub_self, zero_add]
    rw [h1, h3, mulVec_smul]
    funext i
    rcases i with i | i
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, Pi.sub_apply, a,
        Function.comp_apply]
      ring
    · simp [b, mul_assoc]
  choose v hv using key
  set Q : Matrix (Fin (C.rank 1) ⊕ Fin (C.rank 3)) (Fin (C.rank 1) ⊕ Fin (C.rank 3)) R :=
    Matrix.of fun i j => v (Pi.single j 1) i
  have hQ : C.foldedMatrix e s r * Q = (c * x) • 1 := by
    ext i j
    have := congrFun (hv (Pi.single j 1)) i
    simpa [Matrix.mul_apply, mulVec, dotProduct, Q, Pi.single_apply, Matrix.one_apply] using this
  refine ⟨Q.det, ?_⟩
  rw [← det_mul, hQ, det_smul, det_one, mul_one, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

include hs hr in
/-- The determinant does not vanish under a homomorphism to a field that keeps `c` and an order of
the first homology. -/
theorem det_foldedMatrix_map_ne_zero [IsDomain R] [UniqueFactorizationMonoid R] {d : R}
    (hd : IsModuleOrder R (C.Homology 1) d) {F : Type*}
    [Field F] (f : R →+* F) (hfc : f c ≠ 0) (hfd : f d ≠ 0) :
    f (C.foldedMatrix e s r).det ≠ 0 := by
  set D := (C.foldedMatrix e s r).det with hDdef
  have hkill : ∀ x ∈ fittingIdeal R (C.Homology 1), ∀ z ∈ C.cycles 1,
      x • z ∈ C.boundaries 1 := fun x hx z hz => by
    have := smul_eq_zero_of_mem_fittingIdeal hx (C.homologyMk 1 ⟨z, hz⟩)
    rw [← map_smul] at this
    exact (Submodule.Quotient.mk_eq_zero ((C.boundaries 1).comap (C.cycles 1).subtype)
      (x := x • (⟨z, hz⟩ : C.cycles 1))).1 this
  have hD : D ≠ 0 := fun h0 => by
    have hle : fittingIdeal R (C.Homology 1) ≤ Ideal.span {0} := fun x hx => by
      have := det_dvd_pow_of_smul_mem_boundaries (e := e) hs hr (hkill x hx)
      rw [← hDdef, h0, zero_dvd_iff] at this
      exact Ideal.mem_span_singleton.2 (zero_dvd_iff.2 ((mul_eq_zero.1
        (eq_zero_of_pow_eq_zero this)).resolve_left fun hc => hfc (by rw [hc, map_zero])))
    exact hfd (by rw [zero_dvd_iff.1 (Ideal.span_singleton_le_span_singleton.1 (hd.2 0 hle)),
      map_zero])
  suffices ∀ a, a ∣ D → f a ≠ 0 from this D dvd_rfl
  intro a ha
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd (zero_dvd_iff.1 ha) hD
  | h₂ a hu => exact (hu.map f).ne_zero
  | h₃ a p _ hp ih =>
    rw [map_mul]
    refine mul_ne_zero (fun hfp => hfd ?_) (ih (dvd_of_mul_left_dvd ha))
    have hpD : p ∣ D := dvd_of_mul_right_dvd ha
    have hle : fittingIdeal R (C.Homology 1) ≤ Ideal.span {p} := fun x hx => by
      refine Ideal.mem_span_singleton.2 ?_
      refine (hp.dvd_or_dvd (hp.dvd_of_dvd_pow
        (hpD.trans (det_dvd_pow_of_smul_mem_boundaries hs hr (hkill x hx))))).resolve_left
          fun hpc => ?_
      obtain ⟨k, rfl⟩ := hpc
      exact hfc (by rw [map_mul, hfp, zero_mul])
    obtain ⟨k, hk⟩ := Ideal.span_singleton_le_span_singleton.1 (hd.2 p hle)
    rw [hk, map_mul, hfp, zero_mul]

include hs hr in
/-- A homomorphism to a field that keeps `c` and an order of the first homology makes the complex
acyclic. -/
theorem isAcyclic_baseChange_of_isModuleOrder [IsDomain R] [UniqueFactorizationMonoid R]
    (hlen : ∀ i, 3 < i → C.rank i = 0)
    (e : Fin (C.rank 1) ⊕ Fin (C.rank 3) ≃ Fin (C.rank 2) ⊕ Fin (C.rank 0))
    {d : R} (hd : IsModuleOrder R (C.Homology 1) d) {F : Type*} [Field F] (f : R →+* F)
    (hfc : f c ≠ 0) (hfd : f d ≠ 0) : (C.baseChange f).IsAcyclic := by
  have hc : c ≠ 0 := fun h => hfc (by rw [h, map_zero])
  have hD : (C.foldedMatrix e s r).det ≠ 0 := fun h => by
    exact det_foldedMatrix_map_ne_zero (e := e) hs hr hd f hfc hfd (by rw [h, map_zero])
  refine C.isAcyclic_baseChange_of_smul_mem_boundaries f fun i => ?_
  match i with
  | 0 => exact ⟨c, hfc, fun z _ => smul_mem_boundaries_zero hs z⟩
  | 1 => exact ⟨_, det_foldedMatrix_map_ne_zero (e := e) hs hr hd f hfc hfd,
      fun z hz => det_smul_mem_boundaries_one hs hc hz⟩
  | 2 => exact ⟨1, by simp, fun z hz => by simpa using mem_boundaries_two hr hD hz⟩
  | 3 => exact ⟨1, by simp, fun z hz => by simp [eq_zero_of_mem_cycles_three hr hz]⟩
  | i + 4 =>
    have : IsEmpty (Fin (C.rank (i + 4))) := by
      rw [hlen _ (by omega)]; infer_instance
    exact ⟨1, by simp, fun z _ => by simp [Subsingleton.elim z 0]⟩

include hr in
/-- If the complex becomes acyclic in a field into which the ring embeds, every two-cycle
bounds. -/
theorem mem_boundaries_two_of_isAcyclic {K : Type*} [Field K] (g : R →+* K)
    (hg : Function.Injective g) (h : (C.baseChange g).IsAcyclic) {z : C.Chains 2}
    (hz : z ∈ C.cycles 2) : z ∈ C.boundaries 2 := by
  set x := z - C.differential 2 *ᵥ (r *ᵥ z) with hx
  have hd : x ∈ C.cycles 2 := Submodule.sub_mem _ hz (C.boundaries_le_cycles 2 ⟨r *ᵥ z, rfl⟩)
  have hrx : r *ᵥ x = 0 := by
    rw [hx, mulVec_sub, mulVec_mulVec (v := r *ᵥ z), hr, one_mulVec, sub_self]
  obtain ⟨w, hw⟩ : ∃ w : Fin (C.rank 3) → K, (C.differential 2).map g *ᵥ w = g ∘ x := by
    have := h 2
    exact (Submodule.Quotient.mk_eq_zero (((C.baseChange g).boundaries 2).comap
      ((C.baseChange g).cycles 2).subtype) (x := ⟨g ∘ x, C.comp_mem_cycles g hd⟩)).1
      (Subsingleton.elim _ _)
  have hw0 : w = 0 := by
    have h1 := congrArg ((r.map g) *ᵥ ·) hw
    beta_reduce at h1
    rw [mulVec_mulVec, ← Matrix.map_mul, hr, Matrix.map_one _ (map_zero g) (map_one g)] at h1
    rw [one_mulVec] at h1
    refine h1.trans (funext fun i => ?_)
    rw [← g.map_mulVec, hrx]
    exact map_zero g
  have hgx : g ∘ x = 0 := by
    rw [← hw, hw0]
    exact mulVec_zero _
  have hx0 : x = 0 := funext fun i => hg ((congrFun hgx i).trans (map_zero g).symm)
  exact ⟨r *ᵥ z, (sub_eq_zero.1 hx0).symm⟩

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]

include hs hr in
/-- For a complex with no chains above degree three one unit serves at all homomorphisms `f` to a
field that keep `c` and an order of the zeroth homology: the complex is acyclic under `f` exactly
when `f` keeps an order of the first homology, and then the torsion is the quotient of the two
orders times the image of that unit. -/
theorem exists_unit_isAcyclic_iff_and_torsion_eq (hlen : ∀ i, 3 < i → C.rank i = 0)
    (e : Fin (C.rank 1) ⊕ Fin (C.rank 3) ≃ Fin (C.rank 2) ⊕ Fin (C.rank 0))
    {d₀ d₁ : R} (hd₀ : IsModuleOrder R (C.Homology 0) d₀)
    (hd₁ : IsModuleOrder R (C.Homology 1) d₁) :
    ∃ u : Rˣ, ∀ {F : Type v} [Field F] (f : R →+* F), f c ≠ 0 → f d₀ ≠ 0 →
      ((C.baseChange f).IsAcyclic ↔ f d₁ ≠ 0) ∧
        ∀ h : (C.baseChange f).IsAcyclic, h.torsion * f d₀ = f u * f d₁ := by
  let K := FractionRing R
  let g := algebraMap R K
  have hg : Function.Injective g := IsFractionRing.injective R K
  -- the unit is that of the torsion over the fraction field
  obtain ⟨u, hu⟩ : ∃ u : Rˣ, d₀ ≠ 0 → ∀ hK : (C.baseChange g).IsAcyclic,
      hK.torsion * g d₀ = g u * g d₁ := by
    by_cases h : d₀ ≠ 0 ∧ (C.baseChange g).IsAcyclic
    swap; · exact ⟨1, fun h0 hK => absurd ⟨h0, hK⟩ h⟩
    obtain ⟨h0, hK⟩ := h
    let δ : ℕ → R := fun i => if i = 0 then d₀ else if i = 1 then d₁ else 1
    have hone : ∀ i, Subsingleton (C.Homology i) → IsModuleOrder R (C.Homology i) 1 :=
      fun i hi => by
        refine ⟨by simp, fun x hx => ?_⟩
        rw [Ideal.span_singleton_one]
        rwa [fittingIdeal_of_subsingleton] at hx
    have hδ : ∀ i ≤ C.length, IsModuleOrder R (C.Homology i) (δ i) := fun i hi => by
      match i with
      | 0 => exact hd₀
      | 1 => exact hd₁
      | 2 =>
        refine hone 2 (subsingleton_of_forall_eq 0 fun y => ?_)
        obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact (Submodule.Quotient.mk_eq_zero _).2 (mem_boundaries_two_of_isAcyclic hr g hg hK hz)
      | 3 =>
        refine hone 3 (subsingleton_of_forall_eq 0 fun y => ?_)
        obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact (Submodule.Quotient.mk_eq_zero _).2
          (show z ∈ C.boundaries 3 by rw [eq_zero_of_mem_cycles_three hr hz]; exact zero_mem _)
      | i + 4 =>
        have : IsEmpty (Fin (C.rank (i + 4))) := by rw [hlen _ (by omega)]; infer_instance
        exact hone _ (subsingleton_of_forall_eq 0 fun y => by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          rw [Subsingleton.elim z 0]; rfl)
    obtain ⟨u, hu⟩ := exists_unit_torsion_eq_prod_orders C hK δ hδ
    obtain ⟨v, hv⟩ : ∃ v : Rˣ, hK.torsion * g d₀ = g v * g d₁ := by
      -- an order of a module above the length is a unit
      have hg0 : g d₀ ≠ 0 := fun h1 => h0 (hg (h1.trans (map_zero g).symm))
      match hn : C.length with
      | 0 =>
        have : IsEmpty (Fin (C.rank 1)) := by rw [C.rank_eq_zero 1 (by omega)]; infer_instance
        have : Subsingleton (C.Homology 1) := subsingleton_of_forall_eq 0 fun y => by
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          rw [Subsingleton.elim z 0]; rfl
        obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.1 (le_antisymm
          (le_top.trans_eq Ideal.span_singleton_one.symm)
          ((hone 1 this).2 d₁ hd₁.1) : Ideal.span {d₁} = Ideal.span {(1 : R)})
        refine ⟨u * w, ?_⟩
        rw [hu, hn, zero_add, Finset.prod_range_one, show δ 0 = d₀ from rfl, zero_add, pow_one,
          _root_.zpow_neg_one, Units.val_mul, map_mul, inv_mul_cancel_right₀ hg0, mul_assoc,
          ← map_mul, mul_comm (w : R), hw, map_one, mul_one]
      | l + 1 =>
        refine ⟨u, ?_⟩
        rw [hu, hn, Finset.prod_range_succ', Finset.prod_range_succ', Finset.prod_eq_one
          (fun i _ => by simp [δ])]
        simp only [δ, zero_add, one_mul, if_true, if_neg one_ne_zero, pow_one]
        rw [show ((-1 : ℤ) ^ (1 + 1)) = 1 from rfl, zpow_one, _root_.zpow_neg_one]
        rw [mul_assoc, inv_mul_cancel_right₀ hg0]
    exact ⟨v, fun _ _ => hv⟩
  refine ⟨u, fun {F} _ f hfc hf₀ => ?_⟩
  have key : ∀ h : (C.baseChange f).IsAcyclic,
      f d₁ ≠ 0 ∧ h.torsion * f d₀ = f u * f d₁ := fun h => by
    obtain ⟨hK, a, b, ha, hb, hab, hgab⟩ := C.exists_torsion_baseChange_eq_div f g hg h
    have hR : a * d₀ = u * d₁ * b := hg (by
      rw [map_mul, map_mul, map_mul, ← hgab,
        ← hu (fun h1 => hf₀ (by rw [h1, map_zero])) hK]
      ring)
    have hF : f a * f d₀ = f u * f d₁ * f b := by rw [← map_mul, hR, map_mul, map_mul]
    refine ⟨fun h1 => mul_ne_zero ha hf₀ (by rw [hF, h1, mul_zero, zero_mul]),
      mul_right_cancel₀ hb ?_⟩
    rw [← hF, ← hab]; ring
  exact ⟨⟨fun h => (key h).1, fun h1 => isAcyclic_baseChange_of_isModuleOrder hs hr hlen e hd₁ f
    hfc h1⟩, fun h => (key h).2⟩

end Canon.BasedChainComplex

end
