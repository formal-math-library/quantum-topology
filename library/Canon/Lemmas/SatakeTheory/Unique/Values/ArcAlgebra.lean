import Canon.Lemmas.SatakeTheory.Existence.Rigidity.CompletePoints
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Connected.Clopen

/-!
# The algebra of arcs

The points of a smooth connected algebra `H` in power series over `R` are the points in `R` of an
algebra, in general not of finite type, that contracts to a smooth one.  Rescaling an arc contracts
it to the constant one, so this algebra is connected.

## Main results

* `SatakeTheory.exists_arcAlgebra`
-/

universe u

open scoped PowerSeries Polynomial TensorProduct

noncomputable section

namespace SatakeTheory

/-- Power series are complete along the variable. -/
theorem isAdicComplete_span_X (R : Type*) [CommRing R] :
    IsAdicComplete (Ideal.span {(PowerSeries.X : R⟦X⟧)}) R⟦X⟧ where
  haus' x hx := by
    ext n
    have h := hx (n + 1)
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h
    exact PowerSeries.X_pow_dvd_iff.1 h n n.lt_succ_self
  prec' f hf := by
    refine ⟨PowerSeries.mk fun n => PowerSeries.coeff n (f (n + 1)), fun n => ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro m hm
    have h := hf (Nat.succ_le_of_lt hm)
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h
    have h' := PowerSeries.X_pow_dvd_iff.1 h m m.lt_succ_self
    rw [map_sub, sub_eq_zero] at h' ⊢
    rw [PowerSeries.coeff_mk, h']

/-- Idempotent polynomials are constant. -/
theorem eq_C_of_isIdempotentElem {B : Type*} [CommRing B] {p : B[X]} (hp : IsIdempotentElem p) :
    p = .C (p.coeff 0) := by
  have key {q : B[X]} (hq : IsIdempotentElem q) (h : q.coeff 0 = 0) : q = 0 := by
    ext n
    have := pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.2 h) (n + 1)
    rw [hq.pow_succ_eq] at this
    exact Polynomial.X_pow_dvd_iff.1 this n n.lt_succ_self
  have h₀ : IsIdempotentElem (p.coeff 0) := by
    rw [IsIdempotentElem, ← Polynomial.mul_coeff_zero, hp]
  have h₁ : IsIdempotentElem (Polynomial.C (p.coeff 0)) := h₀.map Polynomial.C
  have h₂ := key (hp.mul h₁.one_sub) (by simp [mul_sub, h₀.eq])
  have h₃ := key (hp.one_sub.mul h₁) (by simp [sub_mul, h₀.eq])
  linear_combination h₂ - h₃

section PowerSeries

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- Polynomials as power series with coefficients in an algebra. -/
@[reducible] def toSeries : k[X] →+* R⟦X⟧ :=
  (Polynomial.aeval (PowerSeries.X : R⟦X⟧)).toRingHom

/-- Constants are constant series. -/
theorem C_algebraMap (c : k) :
    PowerSeries.C (algebraMap k R c) = toSeries k R (algebraMap k k[X] c) := by
  simp [PowerSeries.algebraMap_apply]

/-- The variable generates the ideal of the variable. -/
theorem map_toSeries : (Ideal.span {(.X : k[X])}).map (toSeries k R) =
    Ideal.span {(PowerSeries.X : R⟦X⟧)} := by
  simp [Ideal.map_span]

/-- Power series modulo a power of the variable are polynomials with other coefficients. -/
theorem bijective_quotientLift_toSeries (n : ℕ) : Function.Bijective (quotientLift
    (Ideal.span {(.X : k[X])}) PowerSeries.C (toSeries k R) (C_algebraMap k R) n) := by
  have hmem {f : R⟦X⟧} : f ∈ (Ideal.span {(.X : k[X])}).map (toSeries k R) ^ n ↔
      ∀ m < n, PowerSeries.coeff m f = 0 := by
    rw [map_toSeries, Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  let s (a : ℕ → R) : R ⊗[k] (k[X] ⧸ Ideal.span {(.X : k[X])} ^ n) :=
    ∑ i ∈ Finset.range n, a i ⊗ₜ Ideal.Quotient.mk _ (.X ^ i)
  have hs (a : ℕ → R) : quotientLift _ PowerSeries.C (toSeries k R) (C_algebraMap k R) n (s a) =
      Ideal.Quotient.mk _ (∑ i ∈ Finset.range n, PowerSeries.C (a i) * PowerSeries.X ^ i) := by
    simp only [s, map_sum, quotientLift_tmul]
    simp
  have hc (a : ℕ → R) {m : ℕ} (hm : m < n) : PowerSeries.coeff m
      (∑ i ∈ Finset.range n, PowerSeries.C (a i) * PowerSeries.X ^ i) = a m := by
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hm]
  have hsurj (z) : ∃ a, s a = z := by
    induction z with
    | zero => exact ⟨0, by simp [s]⟩
    | tmul b q =>
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨fun i => q.coeff i • b, ?_⟩
      have hq : Ideal.Quotient.mk (Ideal.span {(.X : k[X])} ^ n) q =
          ∑ i ∈ Finset.range n, q.coeff i • Ideal.Quotient.mk _ (.X ^ i) := by
        have h : q - ∑ i ∈ Finset.range n, q.coeff i • (.X : k[X]) ^ i ∈
            Ideal.span {(.X : k[X])} ^ n := by
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
          intro m hm
          simp [Polynomial.coeff_X_pow, hm]
        exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h).trans
          ((map_sum (Ideal.Quotient.mkₐ k _) _ _).trans
            (Finset.sum_congr rfl fun i _ => map_smul (Ideal.Quotient.mkₐ k _) _ _))
      simp only [s, hq, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
    | add z w hz hw =>
      obtain ⟨a, rfl⟩ := hz
      obtain ⟨b, rfl⟩ := hw
      exact ⟨a + b, by simp [s, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj z
    rw [hs, Ideal.Quotient.eq_zero_iff_mem, hmem] at hz
    exact Finset.sum_eq_zero fun i hi => by
      rw [← hc a (Finset.mem_range.1 hi), hz i (Finset.mem_range.1 hi), TensorProduct.zero_tmul]
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    refine ⟨s fun i => PowerSeries.coeff i f, ?_⟩
    rw [hs, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hmem]
    intro m hm
    rw [map_sub, hc _ hm, sub_self]

end PowerSeries

/-- An algebra whose points are the arcs of a connected one is connected: rescaling contracts an arc
to a constant one. -/
theorem connectedSpace_of_arcs {k B H : Type u} [CommRing k] [CommRing B] [Algebra k B] [CommRing H]
    [Algebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (e : ∀ (R : Type u) [CommRing R] [Algebra k R], (B →ₐ[k] R) ≃ (H →ₐ[k] R⟦X⟧))
    (he : ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
      (g : B →ₐ[k] R), e S (f.comp g) = (PowerSeries.mapAlgHom f).comp (e R g)) :
    ConnectedSpace (PrimeSpectrum B) := by
  let υ := e B (AlgHom.id k B)
  let ρ : B⟦X⟧ →ₐ[k] B[X]⟦X⟧ :=
    { (PowerSeries.rescale (.X : B[X])).comp (PowerSeries.map Polynomial.C) with
      commutes' := fun c => PowerSeries.ext fun n => by
        rcases n with _ | n <;>
          simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, Polynomial.algebraMap_apply] }
  let h := (e B[X]).symm (ρ.comp υ)
  have hh (b : B) (x : H) : e B (((Polynomial.aeval b).restrictScalars k).comp h) x =
      PowerSeries.rescale b (υ x) := by
    rw [he, Equiv.apply_symm_apply]
    refine PowerSeries.ext fun n => Eq.trans ?_ (mul_comm _ _)
    simp [ρ, PowerSeries.mapAlgHom_apply]
  let π : H →ₐ[k] B := { (PowerSeries.constantCoeff (R := B)).comp υ.toRingHom with
    commutes' := fun c => by simp [PowerSeries.algebraMap_apply] }
  let r := (e H).symm (IsScalarTower.toAlgHom k H H⟦X⟧)
  have h₁ : ((Polynomial.aeval (1 : B)).restrictScalars k).comp h = AlgHom.id k B :=
    (e B).injective (AlgHom.ext fun x => (hh 1 x).trans (by simp [υ]))
  have h₀ : ((Polynomial.aeval (0 : B)).restrictScalars k).comp h = π.comp r := by
    refine (e B).injective (AlgHom.ext fun x => (hh 0 x).trans ?_)
    rw [he, Equiv.apply_symm_apply]
    simp [π, PowerSeries.mapAlgHom_apply]
  have : Nontrivial H := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
  have : Nontrivial B := r.toRingHom.domain_nontrivial
  have hH {x : H} (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
    refine (isClopen_iff.1 (PrimeSpectrum.isClopen_iff.2 ⟨x, hx, rfl⟩)).imp (fun h => ?_)
      fun h => ?_
    · exact PrimeSpectrum.basicOpen_injOn_isIdempotentElem hx .zero
        (SetLike.coe_injective (h.trans (by simp)))
    · exact PrimeSpectrum.basicOpen_injOn_isIdempotentElem hx .one
        (SetLike.coe_injective (h.trans (by simp)))
  have hB {b : B} (hb : IsIdempotentElem b) : b = 0 ∨ b = 1 := by
    have hc := eq_C_of_isIdempotentElem (hb.map h)
    have hb' : b = π (r b) := by
      refine (AlgHom.congr_fun h₁ b).symm.trans (Eq.trans ?_ (AlgHom.congr_fun h₀ b))
      simp only [AlgHom.comp_apply]
      rw [hc]
      simp
    exact (hH (hb.map r)).imp (fun h => by rw [hb', h, map_zero]) fun h => by rw [hb', h, map_one]
  refine { toPreconnectedSpace := preconnectedSpace_iff_clopen.2 fun s hs => ?_,
           toNonempty := inferInstance }
  obtain ⟨b, hb, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
  exact (hB hb).imp (fun h => by simp [h]) fun h => by simp [h]

/-- **The algebra of arcs.** The points of a smooth connected algebra in power series are the points
of a connected algebra that contracts to a smooth one. -/
theorem exists_arcAlgebra (k : Type u) [Field k] (H : Type u) [CommRing H] [Algebra k H]
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B), ContractsToSmooth k B ∧
      ConnectedSpace (PrimeSpectrum B) ∧
      ∃ e : ∀ (R : Type u) [CommRing R] [Algebra k R], (B →ₐ[k] R) ≃ (H →ₐ[k] R⟦X⟧),
        ∀ {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
          (g : B →ₐ[k] R), e S (f.comp g) = (PowerSeries.mapAlgHom f).comp (e R g) := by
  let I := Ideal.span {(.X : k[X])}
  have hf (n : ℕ) : Module.Finite k (k[X] ⧸ I ^ n) := by
    rw [Ideal.span_singleton_pow]
    exact (Polynomial.monic_X_pow n).finite_adjoinRoot
  obtain ⟨B, _, _, hc, υ, hυ⟩ := exists_completePoints (k := k) (A := k) I H hf
    fun _ => inferInstance
  have hq {R : Type u} [CommRing R] [Algebra k R] (β : B →ₐ[k] R) (c : k) :
      (PowerSeries.C.comp β.toRingHom) (algebraMap k B c) =
        toSeries k R (algebraMap k k[X] c) :=
    (congrArg PowerSeries.C (β.commutes c)).trans (C_algebraMap k R c)
  have key (R : Type u) [CommRing R] [Algebra k R] : ∃ e : (B →ₐ[k] R) ≃ (H →ₐ[k] R⟦X⟧),
      ∀ β ψ, (∀ m x, Ideal.Quotient.mk _ (ψ x) =
        quotientLift I _ (toSeries k R) (hq β) (2 ^ m) (υ m x)) ↔ e β = ψ := by
    have : IsAdicComplete (I.map (toSeries k R)) R⟦X⟧ := by
      rw [map_toSeries]
      exact isAdicComplete_span_X R
    obtain ⟨h₁, h₂⟩ := hυ (φ := toSeries k R) (fun c => AlgHom.commutes _ c) this
    choose e he hu using fun β : B →ₐ[k] R => h₁ (hq β)
    have h (ψ) := h₂ (C_algebraMap k R) (bijective_quotientLift_toSeries k R) ψ
    have hb : Function.Bijective e := ⟨fun β β' hβ => (h (e β')).unique (hβ ▸ he β) (he β'),
      fun ψ => (h ψ).exists.imp fun β hβ => (hu β ψ hβ).symm⟩
    exact ⟨.ofBijective e hb, fun β ψ => ⟨fun hβ => (hu β ψ hβ).symm, fun hβ => hβ ▸ he β⟩⟩
  choose e he using key
  have hnat {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
      (g : B →ₐ[k] R) : e S (f.comp g) = (PowerSeries.mapAlgHom f).comp (e R g) :=
    (he S _ _).1 fun m x => by
      have hφ (s : k[X]) : PowerSeries.mapAlgHom f (toSeries k R s) = toSeries k S s :=
        AlgHom.congr_fun (Polynomial.algHom_ext
          (f := (PowerSeries.mapAlgHom f).comp (Polynomial.aeval .X)) (g := Polynomial.aeval .X)
          (by simp [PowerSeries.mapAlgHom_apply])) s
      have h := (congrArg (Ideal.quotientMap _ (PowerSeries.mapAlgHom f).toRingHom
        (map_pow_le_comap I hφ (2 ^ m))) ((he R g _).2 rfl m x)).trans
          (quotientMap_quotientLift I (hq g) (hq (f.comp g))
            (fun b => by simp [PowerSeries.mapAlgHom_apply]) hφ (2 ^ m) (υ m x))
      rwa [Ideal.quotientMap_mk] at h
  exact ⟨B, _, _, hc, connectedSpace_of_arcs e hnat, e, hnat⟩

end SatakeTheory

end
