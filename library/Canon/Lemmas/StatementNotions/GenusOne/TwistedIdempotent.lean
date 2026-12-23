/-
An idempotent of an order is equivalent to its twist.
-/
import Canon.Lemmas.RingTheory.RegularLocal.Localization
import Canon.Lemmas.StatementNotions.GenusOne.BundleFibre
import Canon.Lemmas.StatementNotions.GenusOne.ChartPoint
import Canon.Lemmas.StatementNotions.GenusOne.EquivalentIdempotents
import Canon.Lemmas.StatementNotions.GenusOne.MaximalOrders
import Canon.Lemmas.StatementNotions.GenusOne.SemilinearRange
import Canon.Lemmas.StatementNotions.GenusOne.SliceTorsion
import Canon.Lemmas.StatementNotions.GenusOne.SmallFibres

/-!
# An idempotent and its twist

Let `D` be an order over a normal finite extension `H` of a regular local ring `R`, and let `e` be
an idempotent of rank one in `D`.  An automorphism of a flat extension of `D` maps `e` to an
idempotent that is equivalent to `e` up to torsion, if `e` generates a vector bundle on a projective
scheme over `R` with small fibres and the automorphism extends to the coordinates of the scheme.

The vector bundle and its twist have fibres at a common point of the scheme.  The two idempotents
are equivalent in codimension one, where `D e D` is all of `D`.

## Main result

* `StatementNotions.GenusOne.exists_mul_eq_twist`
-/

universe u

open IsLocalRing Module TensorProduct

namespace StatementNotions.GenusOne

/-- One element of a noetherian domain kills the torsion of a finite module. -/
private theorem exists_smul_torsion (R D : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup D] [Module R D] [Module.Finite R D] :
    ∃ r : R, r ≠ 0 ∧ ∀ d ∈ Submodule.torsion R D, r • d = 0 := by
  obtain ⟨s, hs⟩ := (inferInstance : IsNoetherian R D).noetherian (Submodule.torsion R D)
  have h (d : s) : ∃ r : R, r ≠ 0 ∧ r • (d : D) = 0 := by
    obtain ⟨r, hr⟩ := Submodule.mem_torsion_iff d.1 |>.1 (hs ▸ Submodule.subset_span d.2)
    exact ⟨r, nonZeroDivisors.ne_zero r.2, hr⟩
  choose r hr hrs using h
  refine ⟨∏ d, r d, Finset.prod_ne_zero_iff.2 fun d _ => hr d, fun d hd => ?_⟩
  rw [← hs] at hd
  have hle : Submodule.span R (s : Set D) ≤ (LinearMap.lsmul R D (∏ d, r d)).ker :=
    Submodule.span_le.2 fun d hd => by
      have h := Finset.dvd_prod_of_mem r (Finset.mem_univ ⟨d, hd⟩)
      obtain ⟨a, ha⟩ := h
      change (∏ d, r d) • d = 0
      rw [ha, mul_comm, mul_smul, hrs ⟨d, hd⟩, smul_zero]
  exact hle hd

/-- Elements of a flat extension that are killed by the twist of an element of a domain are killed
by such an element. -/
private theorem exists_smul_eq_zero_of_twist {R S D : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [AddCommGroup D] [Module R D]
    [Module.Finite R D] (ψ : S ≃+* S) {r : R} (hr : r ≠ 0) {t : S ⊗[R] D}
    (h : ψ (algebraMap R S r) • t = 0) : ∃ r : R, r ≠ 0 ∧ r • t = 0 := by
  obtain ⟨r', hr', hD⟩ := exists_smul_torsion R D
  have h₁ : (Submodule.torsion R D).mkQ.baseChange S t = 0 :=
    eq_zero_of_map_smul_eq_zero ψ hr (by rw [← map_smul, h, map_zero])
  obtain ⟨y, rfl⟩ :=
    (lTensor_exact S (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) t).1 h₁
  refine ⟨r', hr', ?_⟩
  clear h h₁
  induction y with
  | zero => simp
  | add y y' h h' => rw [map_add, smul_add, h, h', add_zero]
  | tmul s d =>
    rw [LinearMap.lTensor_tmul, ← tmul_smul, Submodule.subtype_apply, hD d d.2, tmul_zero]

/-- The corner of an order at an idempotent of rank one consists of functions, up to torsion. -/
private theorem exists_mul_mul_eq {R L H D V : Type*} [CommRing R] [Field L] [Algebra R L]
    [CommRing H] [IsIntegrallyClosed H] [Algebra R H] [Algebra H L] [IsScalarTower R H L]
    [IsFractionRing H L] [Ring D] [Algebra R D] [Module.Finite R D] [Algebra H D]
    [AddCommGroup V] [Module R V] [Module H V] [Module L V] [IsScalarTower R L V]
    [IsScalarTower H L V] [Module D V] [IsScalarTower H D V] [IsScalarTower R D V]
    [SMulCommClass L D V] {e : D} {v : V} (hv0 : v ≠ 0) (hev : e • v = v)
    (hv : ∀ w : V, ∃ a : L, e • w = a • v) (d : D) :
    ∃ a : H, e • d • v = a • v ∧ ∀ w : V, (e * d * e - a • e) • w = 0 := by
  have := SMulCommClass.symm L D V
  obtain ⟨l, hl⟩ := hv (d • v)
  have hpow (n : ℕ) : (e * d * e) ^ n • v = l ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_smul, mul_smul, hev, mul_smul, hl, smul_comm, ih, smul_smul, pow_succ']
  have hint : IsIntegral R l := by
    obtain ⟨p, hp, hpx⟩ := Algebra.IsIntegral.isIntegral (R := R) (e * d * e)
    refine ⟨p, hp, ?_⟩
    suffices h : Polynomial.eval₂ (algebraMap R L) l p • v = 0 from
      (smul_eq_zero.1 h).resolve_right hv0
    rw [← zero_smul D v, ← hpx, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
      Finset.sum_smul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_smul, mul_smul, hpow, algebraMap_smul, algebraMap_smul]
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hint.tower_top (A := H))
  refine ⟨a, ?_, fun w => ?_⟩
  · rw [hl, algebraMap_smul]
  · obtain ⟨b, hb⟩ := hv w
    rw [sub_smul, mul_smul, hb, smul_comm, mul_smul, hl, smul_assoc, hb, ← algebraMap_smul L a,
      smul_comm, sub_self]

/-- Integral functions are functions on the charts. -/
private theorem algebraMap_mem_chartRing {R L H ι : Type*} [CommRing R] [Field L] [Algebra R L]
    [CommRing H] [Algebra R H] [Module.Finite R H] [Algebra H L] [IsScalarTower R H L] {x : ι → L}
    {l : ι} [h : IsIntegrallyClosedIn (chartRing R x l) L] (a : H) :
    algebraMap H L a ∈ chartRing R x l := by
  have h₁ : IsIntegral (chartRing R x l) (algebraMap H L a) :=
    ((Algebra.IsIntegral.isIntegral (R := R) a).map (IsScalarTower.toAlgHom R H L)).tower_top
  obtain ⟨y, hy⟩ := h.isIntegral_iff.1 h₁
  exact hy ▸ y.2

section Twist

variable {R L H D V S : Type u} [CommRing R] [Field L] [Algebra R L] [CommRing H]
  [IsIntegrallyClosed H] [Algebra R H] [Module.Finite R H] [Algebra H L] [IsScalarTower R H L]
  [IsFractionRing H L] {ι : Type} {x : ι → L} [Ring D] [Algebra R D] [Module.Finite R D]
  [Algebra H D] [IsScalarTower R H D] [AddCommGroup V] [Module R V] [Module H V] [Module L V]
  [IsScalarTower R L V] [IsScalarTower H L V] [Module D V] [IsScalarTower H D V]
  [IsScalarTower R D V] [SMulCommClass L D V] {e : D} {v : V} [CommRing S] [Algebra R S]

/-- The fibre of the bundle at a point of a chart, as a representation. -/
private theorem exists_ringHom_end_chart (hv0 : v ≠ 0) (hev : e • v = v)
    (hv : ∀ w : V, ∃ a : L, e • w = a • v) {l : ι} [IsIntegrallyClosedIn (chartRing R x l) L]
    [Module.Projective (chartRing R x l)
      (Submodule.span (chartRing R x l) (Set.range fun d : D => d • v))]
    {T : Type u} [CommRing T] [Nontrivial T] (β : chartRing R x l →+* T) (g : S ⊗[R] H →+* T)
    (hβ : ∀ (y : chartRing R x l) (a : H), algebraMap H L a = y → β y = g (1 ⊗ₜ a)) :
    ∃ (Z : Type u) (_ : AddCommGroup Z) (_ : Module T Z) (_ : Module.Finite T Z)
      (_ : Module.Projective T Z) (ρ : S ⊗[R] D →+* End T Z) (z : Z),
      (∀ c d, ρ (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c * d) =
        g c • ρ d) ∧
      Submodule.span T (Set.range fun d => ρ d z) = ⊤ ∧ ρ (1 ⊗ₜ e) z = z ∧
      ∀ t : T, t • z = 0 → t = 0 := by
  have hr (r : R) : g (algebraMap R S r ⊗ₜ 1) = β (algebraMap R (chartRing R x l) r) := by
    rw [hβ _ (algebraMap R H r) (IsScalarTower.algebraMap_apply R H L r).symm,
      Algebra.algebraMap_eq_smul_one, smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  have he (d : D) : ∃ a ∈ chartRing R x l, e • d • v = a • v := by
    obtain ⟨a, ha, -⟩ := exists_mul_mul_eq (R := R) (H := H) hv0 hev hv d
    exact ⟨algebraMap H L a, algebraMap_mem_chartRing a, by rw [ha, algebraMap_smul]⟩
  obtain ⟨Z, _, _, _, _, ρ, z, h₁, h₂, h₃, h₄, h₅⟩ := exists_ringHom_end (S := S) hv0 hev he β
    (g.comp Algebra.TensorProduct.includeLeftRingHom) hr
  refine ⟨Z, _, _, ‹_›, ‹_›, ρ, z, fun c d => ?_, h₃, h₄, h₅⟩
  induction c with
  | zero => simp
  | add c c' h h' => rw [map_add, add_mul, map_add, h, h', map_add, add_smul]
  | tmul s a =>
    induction d with
    | zero => simp
    | add d d' h h' => rw [mul_add, map_add, h, h', map_add, smul_add]
    | tmul s' d =>
      have h₆ := h₂ ⟨algebraMap H L a, algebraMap_mem_chartRing a⟩ (algebraMap H D a * d) d
        fun w => by rw [mul_smul, algebraMap_smul, algebraMap_smul]
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, AlgHom.id_apply, h₁,
        IsScalarTower.coe_toAlgHom', h₆, hβ _ a rfl, h₁ s', smul_smul, smul_smul]
      congr 1
      change g ((s * s') ⊗ₜ 1) * g (1 ⊗ₜ a) = g (s ⊗ₜ a) * g (s' ⊗ₜ 1)
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul]

end Twist

/-- The torsion of an algebra over a domain is an ideal on both sides. -/
private theorem exists_torsionIdeal (R A : Type*) [CommRing R] [IsDomain R] [Ring A] [Algebra R A] :
    ∃ J : Ideal A, J.IsTwoSided ∧ ∀ a, a ∈ J ↔ ∃ r : R, r ≠ 0 ∧ r • a = 0 := by
  refine ⟨⟨⟨⟨{a | ∃ r : R, r ≠ 0 ∧ r • a = 0}, ?_⟩, ?_⟩, ?_⟩, ⟨?_⟩, fun a => Iff.rfl⟩
  · rintro a b ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    rw [smul_add, mul_smul, smul_comm, ha, mul_smul, hb, smul_zero, smul_zero, add_zero]
  · exact ⟨1, one_ne_zero, smul_zero _⟩
  · rintro c a ⟨r, hr, ha⟩
    exact ⟨r, hr, by rw [smul_eq_mul, ← mul_smul_comm, ha, mul_zero]⟩
  · rintro a c ⟨r, hr, ha⟩
    exact ⟨r, hr, by rw [← smul_mul_assoc, ha, zero_mul]⟩

/-- **An idempotent of rank one is equivalent to its twist** if it generates a vector bundle on the
charts of a projective scheme with small fibres, and the twist extends to the coordinates. -/
theorem exists_mul_eq_twist {R L H D V : Type u} [CommRing R] [IsRegularLocalRing R] [Field L]
    [Algebra R L] [FaithfulSMul R L] [CommRing H] [IsIntegrallyClosed H] [Algebra R H]
    [Module.Finite R H] [Algebra H L] [IsScalarTower R H L] [IsFractionRing H L]
    -- the projective scheme, and a point over the closed point
    {ι : Type} [Finite ι] {x : ι → L} (hx : ∀ l, x l ≠ 0) (hsmall : HasSmallFibres R x)
    (hO' : ∀ l, IsIntegrallyClosedIn (chartRing R x l) L) {c : L} (hc : c ≠ 0) {h : ι → H}
    (hh : ∀ l, algebraMap H L (h l) = c * x l) {l₀ : ι} {P : Ideal (chartRing R x l₀)} [P.IsPrime]
    (hP : P.comap (algebraMap R (chartRing R x l₀)) = maximalIdeal R)
    -- an order, and an idempotent that generates a bundle
    [Ring D] [Algebra R D] [Module.Finite R D] [Algebra H D] [IsScalarTower R H D]
    [AddCommGroup V] [Module R V] [Module H V] [Module L V] [IsScalarTower R L V]
    [IsScalarTower H L V] [FiniteDimensional L V] [Module D V] [IsScalarTower H D V]
    [IsScalarTower R D V] [SMulCommClass L D V] {e : D} (he : IsIdempotentElem e) {v : V}
    (hv0 : v ≠ 0) (hev : e • v = v) (hv : ∀ w : V, ∃ a : L, e • w = a • v)
    (hVv : Submodule.span L (Set.range fun d : D => d • v) = ⊤)
    (hD : ∀ d : D, (∀ w : V, d • w = 0) → ∃ r : R, r ≠ 0 ∧ r • d = 0)
    (hQ : ∀ l, Module.Projective (chartRing R x l)
      (Submodule.span (chartRing R x l) (Set.range fun d : D => d • v)))
    (hDV : ∀ g : End L V, (∀ d : D, ∃ d' : D, g (d • v) = d' • v) → ∃ d : D, ∀ w, g w = d • w)
    -- the flat extension and its automorphisms
    {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S] [IsLocalRing (S ⊗[R] H)] {ψ : S ≃+* S}
    {θ : S ⊗[R] D ≃+* S ⊗[R] D} {κ : S ⊗[R] H ≃+* S ⊗[R] H} (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hκ : ∀ c, θ (Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) c) =
      Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D) (κ c))
    {h' : ι → S ⊗[R] H}
    (hs : Ideal.span (Set.range h') = Ideal.span (Set.range fun l => (1 : S) ⊗ₜ[R] h l))
    (hκh : ∀ l l', κ (1 ⊗ₜ h l) * h' l' = κ (1 ⊗ₜ h l') * h' l) :
    ∃ a b : S ⊗[R] D, θ (1 ⊗ₜ e) * a = a * (1 ⊗ₜ e) ∧ (1 ⊗ₜ e) * b = b * θ (1 ⊗ₜ e) ∧
      ∃ r : R, r ≠ 0 ∧ r • (a * b - θ (1 ⊗ₜ e)) = 0 ∧ r • (b * a - 1 ⊗ₜ e) = 0 := by
  have := (FaithfulSMul.algebraMap_injective R L).isDomain
  have := (IsFractionRing.injective H L).isDomain
  have : IsNoetherianRing H := IsNoetherianRing.of_finite R H
  have : Module.Finite H D := .of_restrictScalars_finite R H D
  have : IsRegularRing R := IsRegularLocalRing.isRegularRing R
  let m := Algebra.TensorProduct.map (.id R S) (IsScalarTower.toAlgHom R H D)
  have hm (c b) : Commute (m c) b := commute_map_toAlgHom c b
  have hmr (r : R) (t : S ⊗[R] D) : m (1 ⊗ₜ algebraMap R H r) * t = r • t := by
    have h : m (1 ⊗ₜ algebraMap R H r) = algebraMap R _ r := by
      rw [Algebra.TensorProduct.map_tmul, map_one, IsScalarTower.coe_toAlgHom',
        ← IsScalarTower.algebraMap_apply, Algebra.algebraMap_eq_smul_one, tmul_smul,
        Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    rw [h, Algebra.smul_def]
  let _ : Algebra (S ⊗[R] H) (S ⊗[R] D) := m.toRingHom.toAlgebra' hm
  obtain ⟨J, _, hJ⟩ := exists_torsionIdeal R (S ⊗[R] D)
  -- the twist keeps the torsion
  have hJθ {t} (ht : t ∈ J) : θ t ∈ J := by
    obtain ⟨r, hr, ht⟩ := (hJ t).1 ht
    refine (hJ _).2 (exists_smul_eq_zero_of_twist ψ hr ?_)
    have h : algebraMap R S r ⊗ₜ[R] (1 : D) * t = 0 := by
      rw [← ht, Algebra.smul_def r t]
      rfl
    replace h := congrArg θ h
    rw [map_mul, hθ, map_zero] at h
    rw [← h, Algebra.smul_def (ψ _)]
    rfl
  have h₁ : IsIdempotentElem ((1 : S) ⊗ₜ[R] e) := by
    rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, he, one_mul]
  have h₂ := h₁.map θ
  -- the corners
  have hcorner (t : S ⊗[R] D) : ∃ c, (1 ⊗ₜ e) * t * (1 ⊗ₜ e) - m c * (1 ⊗ₜ e) ∈ J := by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | add t t' h h' =>
      obtain ⟨⟨c, hc⟩, c', hc'⟩ := And.intro h h'
      refine ⟨c + c', ?_⟩
      convert J.add_mem hc hc' using 1
      rw [map_add, mul_add, add_mul, add_mul]
      abel
    | tmul s d =>
      obtain ⟨a, -, ha⟩ := exists_mul_mul_eq (R := R) (H := H) hv0 hev hv d
      obtain ⟨r, hr, h⟩ := hD _ ha
      refine ⟨s ⊗ₜ a, (hJ _).2 ⟨r, hr, ?_⟩⟩
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        AlgHom.id_apply, mul_one, ← tmul_sub, ← tmul_smul, IsScalarTower.coe_toAlgHom',
        ← Algebra.smul_def, h, tmul_zero]
  have hcorner' (t : S ⊗[R] D) : ∃ c, θ (1 ⊗ₜ e) * t * θ (1 ⊗ₜ e) - m c * θ (1 ⊗ₜ e) ∈ J := by
    obtain ⟨c, hc⟩ := hcorner (θ.symm t)
    refine ⟨κ c, ?_⟩
    have h := hJθ hc
    rwa [map_sub, map_mul, map_mul, map_mul, θ.apply_symm_apply, hκ] at h
  -- the point
  obtain ⟨T, _, _, _, f, β, l, β', hf, hβ, hβf, hβf'⟩ := exists_chartPoint hx hO' hc hh hP hs hκh
  have := hO' l₀
  have := hO' l
  have := hQ l₀
  have := hQ l
  obtain ⟨Z, _, _, _, _, ρ, z, hρ, hz, hez, hz0⟩ := exists_ringHom_end_chart hv0 hev hv β f hβf
  obtain ⟨Z', _, _, _, _, ρ₂, z', hρ₂, hz', hez', hz0'⟩ :=
    exists_ringHom_end_chart hv0 hev hv β' (f.comp (κ : S ⊗[R] H →+* S ⊗[R] H)) hβf'
  let ρ' : S ⊗[R] D →+* End T Z' := ρ₂.comp (θ.symm : S ⊗[R] D →+* S ⊗[R] D)
  have hρ' (c d) : ρ' (m c * d) = f c • ρ' d := by
    have h : θ.symm (m c) = m (κ.symm c) := by
      rw [RingEquiv.symm_apply_eq, hκ, κ.apply_symm_apply]
    change ρ₂ (θ.symm (m c * d)) = f c • ρ₂ (θ.symm d)
    rw [map_mul, h, hρ₂]
    exact congrArg (fun c => f c • ρ₂ (θ.symm d)) (κ.apply_symm_apply c)
  let _ := β.toAlgebra
  have : Module.Flat (chartRing R x l₀) T := hβ
  have hreg {r : R} (hr : r ≠ 0) : f (1 ⊗ₜ algebraMap R H r) ∈ nonZeroDivisors T := by
    have hr' : algebraMap R (chartRing R x l₀) r ∈ nonZeroDivisors (chartRing R x l₀) :=
      mem_nonZeroDivisors_of_ne_zero fun h => hr <| FaithfulSMul.algebraMap_injective R L <| by
        rw [map_zero]
        exact congrArg Subtype.val h
    rw [← hβf (algebraMap R _ r) _ (IsScalarTower.algebraMap_apply R H L r).symm,
      mem_nonZeroDivisors_iff_right]
    refine fun t ht => Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T) hr' ?_
    change algebraMap R (chartRing R x l₀) r • t = algebraMap R (chartRing R x l₀) r • (0 : T)
    rw [smul_zero, Algebra.smul_def, mul_comm]
    exact ht
  have hkill {Z : Type u} [AddCommGroup Z] [Module T Z] [Module.Projective T Z]
      {ρ : S ⊗[R] D →+* End T Z} (hρ : ∀ c d, ρ (m c * d) = f c • ρ d) {t} (ht : t ∈ J) :
      ρ t = 0 := by
    obtain ⟨r, hr, ht⟩ := (hJ t).1 ht
    rw [← hmr] at ht
    have h := hρ (1 ⊗ₜ algebraMap R H r) t
    rw [ht, map_zero] at h
    refine LinearMap.ext fun w => Module.Flat.isSMulRegular_of_nonZeroDivisors (hreg hr) ?_
    simpa using (LinearMap.congr_fun h w).symm
  have hlift {Z : Type u} [AddCommGroup Z] [Module T Z] [Module.Projective T Z]
      {ρ : S ⊗[R] D →+* End T Z} (hρ : ∀ c d, ρ (m c * d) = f c • ρ d) (c : S ⊗[R] H)
      (d : (S ⊗[R] D) ⧸ J) :
      Ideal.Quotient.lift J ρ (fun t => hkill hρ) (c • d) =
        f c • Ideal.Quotient.lift J ρ (fun t => hkill hρ) d := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact hρ c t
  have hspan {Z : Type u} [AddCommGroup Z] [Module T Z] [Module.Projective T Z]
      {ρ : S ⊗[R] D →+* End T Z} (hρ : ∀ c d, ρ (m c * d) = f c • ρ d) {z : Z}
      (hz : Submodule.span T (Set.range fun d => ρ d z) = ⊤) :
      Submodule.span T (Set.range fun d => Ideal.Quotient.lift J ρ (fun t => hkill hρ) d z) =
        ⊤ := by
    rw [← hz]
    congr 1
    exact ((Ideal.Quotient.mk_surjective (I := J)).range_comp
      fun d => Ideal.Quotient.lift J ρ (fun t => hkill hρ) d z).symm
  have hne {Z : Type u} [AddCommGroup Z] [Module T Z] {z : Z} (hz : ∀ t : T, t • z = 0 → t = 0) :
      z ≠ 0 := fun h => one_ne_zero (hz 1 (by rw [h, smul_zero]))
  have hz'' : Submodule.span T (Set.range fun d => ρ' d z') = ⊤ := by
    rw [← hz']
    congr 1
    exact θ.symm.surjective.range_comp fun d => ρ₂ d z'
  have hez'' : ρ' (θ (1 ⊗ₜ e)) z' = z' :=
    (LinearMap.congr_fun (congrArg ρ₂ (θ.symm_apply_apply _)) z').trans hez'
  -- the idempotents are equivalent in codimension one
  have hone (q : Ideal T) [q.IsPrime] (hq : q.height ≤ 1) : ∃ (c : S ⊗[R] H) (x y : S ⊗[R] D),
      f c ∉ q ∧ θ (1 ⊗ₜ e) * (x * (1 ⊗ₜ e) * y) * θ (1 ⊗ₜ e) - m c * θ (1 ⊗ₜ e) ∈ J := by
    have : Algebra.FiniteType R (chartRing R x l₀) :=
      (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    have : IsNoetherianRing (chartRing R x l₀) := Algebra.FiniteType.isNoetherianRing R _
    have : q.LiesOver (q.comap β) := ⟨rfl⟩
    have hq' : (q.comap β).height ≤ 1 := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (q.comap β) q] at hq
      exact le_self_add.trans hq
    let i : H →ₐ[R] chartRing R x l₀ :=
      (IsScalarTower.toAlgHom R H L).codRestrict _ algebraMap_mem_chartRing
    obtain ⟨a, ha, n, x, y, hxy⟩ := exists_sum_mul_eq_of_height_le_one hev hVv hDV _
      (hsmall.height_comap_le_one hx i _ hq')
    obtain ⟨r, hr, hr'⟩ := hD (algebraMap H D a - ∑ i, x i * e * y i) fun w => by
      rw [sub_smul, ← hxy, algebraMap_smul, sub_self]
    choose c hc using fun i => hcorner' ((1 ⊗ₜ x i) * (1 ⊗ₜ e) * (1 ⊗ₜ y i))
    have h : m (1 ⊗ₜ a) * θ (1 ⊗ₜ e) - ∑ i, m (c i) * θ (1 ⊗ₜ e) ∈ J := by
      have h₃ : (1 : S) ⊗ₜ[R] (algebraMap H D a - ∑ i, x i * e * y i) ∈ J :=
        (hJ _).2 ⟨r, hr, by rw [← tmul_smul, hr', tmul_zero]⟩
      have h₄ := add_mem (J.mul_mem_left (θ (1 ⊗ₜ e)) (J.mul_mem_right (θ (1 ⊗ₜ e)) h₃))
        (sum_mem fun i (_ : i ∈ Finset.univ) => hc i)
      have h₅ : (1 : S) ⊗ₜ[R] (algebraMap H D a - ∑ i, x i * e * y i) =
          m (1 ⊗ₜ a) - ∑ i, (1 ⊗ₜ x i) * (1 ⊗ₜ e) * (1 ⊗ₜ y i) := by
        simp [m, tmul_sub, tmul_sum]
      have h₆ : θ (1 ⊗ₜ e) * (m (1 ⊗ₜ a) * θ (1 ⊗ₜ e)) = m (1 ⊗ₜ a) * θ (1 ⊗ₜ e) := by
        rw [(hm _ _).eq, ← mul_assoc, h₂.eq]
      convert h₄ using 1
      rw [h₅, sub_mul, mul_sub, h₆, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      simp only [mul_assoc]
      abel
    have h₅ : f (1 ⊗ₜ a) = ∑ i, f (c i) := by
      refine sub_eq_zero.1 (hz0' _ ?_)
      have h := LinearMap.congr_fun (hkill hρ' h) z'
      rw [map_sub, map_sum, hρ'] at h
      simp only [hρ'] at h
      simpa [hez'', Finset.sum_smul, sub_smul] using h
    have h₆ : f (1 ⊗ₜ a) ∉ q := by
      rw [← hβf (i a) a rfl]
      exact ha
    obtain ⟨i, hi⟩ : ∃ i, f (c i) ∉ q := by
      by_contra! hcq
      exact h₆ (h₅ ▸ sum_mem fun i _ => hcq i)
    exact ⟨c i, 1 ⊗ₜ x i, 1 ⊗ₜ y i, hi, hc i⟩
  obtain ⟨a, b, hab, hba⟩ := exists_mul_eq_of_height_le_one f (D := (S ⊗[R] D) ⧸ J)
    (e := Ideal.Quotient.mk J (1 ⊗ₜ e)) (e' := Ideal.Quotient.mk J (θ (1 ⊗ₜ e)))
    (h₁.map _) (h₂.map _)
    (fun d => by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
      obtain ⟨c, hc⟩ := hcorner t
      exact ⟨c, Ideal.Quotient.eq.2 hc⟩)
    (fun d => by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective d
      obtain ⟨c, hc⟩ := hcorner' t
      exact ⟨c, Ideal.Quotient.eq.2 hc⟩)
    (ρ := Ideal.Quotient.lift J ρ fun t => hkill hρ) (hlift hρ) (v := z) (hne hz0) hez (hspan hρ hz)
    (ρ' := Ideal.Quotient.lift J ρ' fun t => hkill hρ') (hlift hρ') (v' := z') (hne hz0')
    hez'' (hspan hρ' hz'') fun q _ hq => by
      obtain ⟨c, x, y, hc, h⟩ := hone q hq
      refine ⟨c, Ideal.Quotient.mk J x, Ideal.Quotient.mk J y, hc, ?_⟩
      refine Eq.trans ?_ (Ideal.Quotient.eq.2 h)
      simp only [map_mul, mul_assoc]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [← map_mul] at hab hba
  obtain ⟨r, hr, hab⟩ := (hJ _).1 (Ideal.Quotient.eq.1 hab)
  obtain ⟨s, hs, hba⟩ := (hJ _).1 (Ideal.Quotient.eq.1 hba)
  refine ⟨θ (1 ⊗ₜ e) * a * (1 ⊗ₜ e), (1 ⊗ₜ e) * b * θ (1 ⊗ₜ e), ?_, ?_, r * s, mul_ne_zero hr hs,
    ?_, ?_⟩
  · rw [mul_assoc (_ * a), h₁.eq, ← mul_assoc, ← mul_assoc, h₂.eq]
  · rw [mul_assoc (_ * b), h₂.eq, ← mul_assoc, ← mul_assoc, h₁.eq]
  · rw [mul_assoc ((1 : S) ⊗ₜ[R] e) b, ← mul_assoc (_ * a * _), mul_assoc (_ * a), h₁.eq,
      ← mul_assoc, mul_smul, hba, smul_zero]
  · rw [mul_assoc (θ (1 ⊗ₜ e)) a, ← mul_assoc (_ * b * _), mul_assoc (_ * b), h₂.eq,
      ← mul_assoc, mul_comm r, mul_smul, hab, smul_zero]

end StatementNotions.GenusOne
