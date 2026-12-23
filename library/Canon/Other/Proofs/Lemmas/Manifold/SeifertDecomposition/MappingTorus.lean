import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.PowTurn
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FibreCoordinate
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FibredTube

/-!
# The Seifert decomposition of the mapping torus of a periodic map

Let `G` be a fibre coordinate of a map `f` of order `m` and `q` a quotient of the surface by `f`.
Off the zeros of `G` the mapping torus is the product of the quotient with the circle by
`(x, t) ↦ (q x, exp (2πit/m) G x / |G x|)`. About a zero in a rotation disc `φ` the tube
`(exp (iθ), ξ) ↦ (φ (exp (irθ/p) ξ), kθ/2π)` has in this product the meridian `(p, w)` and the
longitude `(r, (1 + rw)/p)`.

## Main results

* `Canon.RotationDiscs.FibreCoordinate.exists_seifertDecomposition`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon

/-- A positive disc followed by a map which is injective and locally an orientation preserving
diffeomorphism on it is a positive disc. -/
theorem IsPositiveDiscChart.comp_left {S B : ClosedOrientedManifold 2} {φ : ℂ → S.carrier}
    (hφ : IsPositiveDiscChart S φ) {q : S.carrier → B.carrier} (hinj : Injective (q ∘ φ))
    (hq : ∀ z, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ q (φ z) ∧
      PreservesOrientationAt S.orientation B.orientation q (φ z)) :
    IsPositiveDiscChart B (q ∘ φ) := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (q ∘ φ) := fun z =>
    (hφ.isLocalDiffeomorph z).comp _ _ (hq z).1
  exact ⟨.of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj hloc.isOpenMap, hloc,
    fun v => PreservesOrientationAt.comp (f := φ ∘ Complex.orthonormalBasisOneI.repr.symm)
      (hq _).2 (hφ.isOrientationPreserving v) ((hq _).1.mdifferentiableAt (by simp))
      ((hφ.contMDiff.comp
        Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff
        ).mdifferentiableAt (by simp))⟩

section Direction

open Manifold.CollaredDisc

/-- The direction is given by the argument. -/
private theorem exp_arg_eq_direction {z : ℂ} (hz : z ≠ 0) :
    Circle.exp (Complex.arg z) = direction z := by
  refine Circle.ext ?_
  rw [coe_direction hz, Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv,
    eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem direction_mul_coe {z : ℂ} (hz : z ≠ 0) (u : Circle) :
    direction (z * u) = direction z * u := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_direction hz, coe_direction (mul_ne_zero hz (Circle.coe_ne_zero u)),
    norm_mul, Circle.norm_coe, mul_one, Complex.real_smul, Complex.real_smul, mul_assoc]

private theorem direction_real_mul {c : ℝ} (hc : 0 < c) (u : Circle) :
    direction ((c : ℂ) * u) = u := by
  refine Circle.ext ?_
  rw [coe_direction (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero u)),
    norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le,
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_mul]

/-- Near a point where it is not zero a smooth function has a smooth angle. -/
private theorem exists_angle {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) {u₀ : ℂ} (h : g u₀ ≠ 0) :
    ∃ θ : ℂ → ℝ, ∀ᶠ u in 𝓝 u₀,
      g u ≠ 0 ∧ ContDiffAt ℝ ∞ θ u ∧ Circle.exp (θ u) = direction (g u) := by
  set c := direction (g u₀)
  have hslit : g u₀ * (c⁻¹ : Circle) ∈ Complex.slitPlane := by
    have : g u₀ * (c⁻¹ : Circle) = (‖g u₀‖ : ℂ) := by
      rw [Circle.coe_inv, coe_direction h, Complex.real_smul, Complex.ofReal_inv]
      field_simp
    rw [this, Complex.ofReal_mem_slitPlane]
    exact norm_pos_iff.2 h
  refine ⟨fun u => (Complex.log (g u * (c⁻¹ : Circle))).im + Complex.arg c, ?_⟩
  filter_upwards [(hg.continuous.mul continuous_const).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds hslit)] with u hu
  have hu0 : g u ≠ 0 := fun h0 => Complex.zero_notMem_slitPlane (by simp [h0] at hu)
  refine ⟨hu0, (Complex.imCLM.contDiff.contDiffAt.comp u
    (((Complex.contDiffAt_log hu).restrict_scalars ℝ).comp u
      (hg.contDiffAt.mul contDiffAt_const))).add contDiffAt_const, ?_⟩
  rw [Circle.exp_add, Complex.log_im, exp_arg_eq_direction (mul_ne_zero hu0 (Circle.coe_ne_zero _)),
    direction_mul_coe hu0, Circle.exp_arg, inv_mul_cancel_right]

end Direction

/-- Angles multiplied by `p`, radii kept. -/
private theorem powTurn_real_mul {p : ℕ} (hp : 0 < p) {R : ℝ} (hR : 0 ≤ R) (u : Circle) :
    powTurn p (R * u) = R * (u ^ p : Circle) := by
  rw [powTurn, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR,
    mul_pow, Circle.coe_pow]
  rcases hR.eq_or_lt with rfl | h
  · simp [hp.ne']
  · have : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left, pow_add, pow_one]
    field_simp

/-- A number is a radius times a point of the circle. -/
private theorem exists_eq_real_mul (z : ℂ) : ∃ u : Circle, z = (‖z‖ : ℂ) * u :=
  ⟨Circle.exp z.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

private theorem powTurn_discSqueeze {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    powTurn p (discSqueeze ε z) = discSqueeze ε (powTurn p z) := by
  obtain ⟨u, hu⟩ := exists_eq_real_mul z
  have key : ∀ (R : ℝ) (v : Circle), 0 ≤ R →
      discSqueeze ε (R * v) = ((squeezeRadius ε R / R * R : ℝ) : ℂ) * v := fun R v hR => by
    rw [discSqueeze, rescaleRadius, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hR, Complex.real_smul]
    push_cast
    ring
  have hs : 0 ≤ squeezeRadius ε ‖z‖ / ‖z‖ * ‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonneg (div_nonneg (squeezeRadius_pos hε h).le h.le) h.le
  rw [hu, key _ _ (norm_nonneg z), powTurn_real_mul hp hs, powTurn_real_mul hp (norm_nonneg z),
    key _ _ (norm_nonneg z)]

variable {S : ClosedOrientedManifold 2} {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}
  {R : RotationDiscs f}

/-- A power of a map of finite order is one with a natural exponent. -/
private theorem exists_pow_eq_zpow {G : Type*} [Group G] {F : G} (hm : 0 < orderOf F) (n : ℤ) :
    ∃ N : ℕ, ∃ j : ℤ, n = N + orderOf F * j ∧ F ^ N = F ^ n := by
  refine ⟨(n % orderOf F).toNat, n / orderOf F, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_mul_ediv]
  · rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), zpow_mod_orderOf]

private theorem inv_orderRoot_pow (N : ℕ) : (orderRoot f)⁻¹ ^ N =
    ((Circle.exp (-(2 * π * N / orderOf (f.toEquiv : Equiv.Perm S.carrier))) : Circle) : ℂ) := by
  rw [orderRoot, inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, Circle.coe_exp]
  congr 1
  push_cast
  ring

namespace RotationDiscs.FibreCoordinate

variable (C : RotationDiscs.FibreCoordinate R)

/-- A point of a disc is a zero only when it is the centre. -/
theorem map_disc_eq_zero_iff (i : Fin C.count) (z : ℂ) : C.map (C.disc i z) = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ C.map_centre i⟩
  obtain ⟨c, hc, he⟩ := C.map_disc i z
  rw [h, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero, or_iff_right hc.ne'] at he
  by_contra hz
  have := norm_windingPower (C.w i) z
  rw [he, norm_zero] at this
  exact pow_ne_zero _ (norm_ne_zero_iff.2 hz) this.symm

/-- The zeros are the orbits of the centres. -/
theorem map_eq_zero_iff (x : S.carrier) :
    C.map x = 0 ↔ ∃ i, ∃ l : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ l) (C.disc i 0) = x := by
  refine ⟨C.exists_eq x, ?_⟩
  rintro ⟨i, l, rfl⟩
  rw [C.isEquivariantFunction.pow_apply, C.map_centre, mul_zero]

/-- The centres of the given discs are zeros. -/
theorem map_eq_zero_of_mem_centres {x : S.carrier} (hx : x ∈ R.centres) : C.map x = 0 := by
  obtain ⟨a, l, rfl⟩ := RotationDiscs.mem_centres.1 hx
  have hrd := R.isRotationDisc a
  rw [C.isEquivariantFunction.pow_apply]
  refine mul_eq_zero_of_right _ ?_
  have h := C.isEquivariantFunction.pow_apply (R.k a) (R.disc a 0)
  rw [hrd.apply_eq, mul_zero] at h
  refine by_contra fun h0 => ?_
  have h1 : orderRoot f ^ R.k a = 1 := by
    rw [inv_pow] at h
    exact inv_eq_one.1 ((mul_eq_right₀ h0).1 h.symm)
  have hm : orderOf (f.toEquiv : Equiv.Perm S.carrier) ≠ 0 :=
    hrd.mul_eq ▸ (Nat.mul_pos hrd.k_pos hrd.p_pos).ne'
  have := Nat.le_of_dvd hrd.k_pos (((Complex.isPrimitiveRoot_exp _ hm).pow_eq_one_iff_dvd _).1 h1)
  rw [← hrd.mul_eq] at this
  have := R.two_le a
  nlinarith [hrd.k_pos]

/-- A disc of a free orbit avoids the centres of the given discs. -/
theorem notMem_centres_of_p_eq_one {i : Fin C.count} (hp : C.p i = 1) (z : ℂ) :
    C.disc i z ∉ R.centres := fun hx => by
  obtain rfl := (C.map_disc_eq_zero_iff i z).1 (C.map_eq_zero_of_mem_centres hx)
  obtain ⟨a, l, hl⟩ := RotationDiscs.mem_centres.1 hx
  have hrd := R.isRotationDisc a
  have hfix : ((f.toEquiv : Equiv.Perm S.carrier) ^ R.k a) (C.disc i 0) = C.disc i 0 := by
    rw [← hl, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply,
      hrd.apply_eq, mul_zero]
  have h := C.isRotationDisc i
  have hk : C.k i = orderOf (f.toEquiv : Equiv.Perm S.carrier) := by simpa [hp] using h.mul_eq
  refine disjoint_left.1 (h.disjoint (R.k a) hrd.k_pos ?_)
    (mem_image_of_mem _ (mem_range_self 0)) ⟨0, hfix.symm⟩
  rw [hk, ← hrd.mul_eq]
  have := R.two_le a
  nlinarith [hrd.k_pos]

variable {g : ℕ} {q : S.carrier → (StandardCollar.surface g).carrier}
  (hfib : ∀ x y, q x = q y ↔ ∃ j : ℕ, ((f.toEquiv : Equiv.Perm S.carrier) ^ j) x = y)
  (hq : ∀ x ∉ R.centres, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ q x ∧
    PreservesOrientationAt S.orientation (StandardCollar.surface g).orientation q x)

include hfib hq in
/-- The charts of the quotient about the images of the zeros. -/
theorem exists_chart
    (hR : ∀ a, ∃ χ, IsPositiveDiscChart (StandardCollar.surface g) χ ∧
      ∀ z, q (R.disc a z) = χ (powTurn (R.p a) z)) (i : Fin C.count) :
    ∃ χ, IsPositiveDiscChart (StandardCollar.surface g) χ ∧
      ∀ z, q (C.disc i z) = χ (powTurn (C.p i) z) := by
  rcases C.origin i with hp | ⟨l, ε, hε, hpl, hdisc⟩
  · refine ⟨q ∘ C.disc i, (C.isRotationDisc i).isPositiveDiscChart.comp_left (fun a b e => ?_)
      (fun z => hq _ (C.notMem_centres_of_p_eq_one hp z)), fun z => by simp [hp, powTurn]⟩
    obtain ⟨j, hj⟩ := (hfib _ _).1 e
    have h := C.isRotationDisc i
    obtain ⟨t, rfl⟩ := h.dvd_of_apply_eq hj
    rw [h.apply_mul_eq] at hj
    refine Eq.trans ?_ (h.isPositiveDiscChart.injective hj)
    rw [hp, Nat.cast_one, div_one,
      show Complex.exp (2 * π * Complex.I * C.r i) = 1 from
        Complex.exp_eq_one_iff.2 ⟨C.r i, by ring⟩, one_pow, one_mul]
  · obtain ⟨χ, hχ, he⟩ := hR l
    refine ⟨χ ∘ discSqueeze ε, hχ.comp_discSqueeze hε, fun z => ?_⟩
    rw [hdisc, comp_apply, comp_apply, he, hpl,
      powTurn_discSqueeze (by have := R.two_le l; omega) hε]

open Manifold.CollaredDisc in
include hfib hq in
/-- The mapping torus of a periodic map with a fibre coordinate has a Seifert decomposition over
the quotient, with the cores over the images of the zeros. -/
theorem exists_seifertDecomposition (hm : 0 < orderOf (f.toEquiv : Equiv.Perm S.carrier))
    (hsurj : Surjective q)
    (hR : ∀ a, ∃ χ, IsPositiveDiscChart (StandardCollar.surface g) χ ∧
      ∀ z, q (R.disc a z) = χ (powTurn (R.p a) z))
    {M : ClosedOrientedManifold 3} {π₀ : S.carrier × ℝ → M.carrier}
    (hπ : IsMappingTorusProjection f π₀) :
    ∃ D : SeifertDecomposition M, D.genus = g ∧ D.count = C.count := by
  classical
  choose chart hchart hqd using C.exists_chart hfib hq hR
  set m := orderOf (f.toEquiv : Equiv.Perm S.carrier) with hmdef
  have : Nonempty S.carrier := ⟨C.disc ⟨0, by have := C.three_le_count; omega⟩ 0⟩
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hpR : ∀ i, (C.p i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.isRotationDisc i).p_pos.ne'
  have hkR : ∀ i, (C.k i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.isRotationDisc i).k_pos.ne'
  have hkp : ∀ i, (C.k i : ℝ) * C.p i = m := fun i => by
    exact_mod_cast (C.isRotationDisc i).mul_eq
  have hchart0 : ∀ i, chart i 0 = q (C.disc i 0) := fun i => by
    rw [hqd, show powTurn (C.p i) 0 = 0 by simp [powTurn, (C.isRotationDisc i).p_pos.ne']]
  have hB : ∀ x, q x ∈ (range fun i => chart i 0)ᶜ ↔ C.map x ≠ 0 := fun x => by
    refine not_congr ⟨?_, fun h => ?_⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := (hfib _ _).1 ((hchart0 i).symm.trans hi)
      exact (C.map_eq_zero_iff x).2 ⟨i, j, hj⟩
    · obtain ⟨i, l, rfl⟩ := (C.map_eq_zero_iff x).1 h
      exact ⟨i, (hchart0 i).trans ((hfib _ _).2 ⟨l, rfl⟩)⟩
  -- the product coordinates
  let Θ : S.carrier × ℝ → (StandardCollar.surface g).carrier × Circle :=
    fun a => (q a.1, Circle.exp (2 * π * a.2 / m) * direction (C.map a.1))
  have hdir : ∀ {x}, C.map x ≠ 0 → ∀ N : ℕ, C.map (((f.toEquiv : Equiv.Perm S.carrier) ^ N) x) ≠ 0 ∧
      direction (C.map (((f.toEquiv : Equiv.Perm S.carrier) ^ N) x)) =
        direction (C.map x) * Circle.exp (-(2 * π * N / m)) := by
    intro x hx N
    rw [C.isEquivariantFunction.pow_apply, inv_orderRoot_pow, mul_comm]
    exact ⟨mul_ne_zero hx (Circle.coe_ne_zero _), direction_mul_coe hx _⟩
  have hfib₂ : ∀ a b, C.map a.1 ≠ 0 → C.map b.1 ≠ 0 → (Θ a = Θ b ↔ π₀ a = π₀ b) := by
    rintro ⟨x, t⟩ ⟨y, s⟩ hx hy
    rw [hπ.2.2.2]
    constructor
    · intro e
      obtain ⟨j, rfl⟩ := (hfib _ _).1 (congrArg Prod.fst e)
      have h2 : Circle.exp (2 * π * t / m) * direction (C.map x) =
          Circle.exp (2 * π * s / m) * (direction (C.map x) * Circle.exp (-(2 * π * j / m))) := by
        rw [← (hdir hx j).2]
        exact congrArg Prod.snd e
      rw [mul_comm (direction (C.map x)), ← mul_assoc, mul_left_inj, ← Circle.exp_add,
        Circle.exp_eq_exp] at h2
      obtain ⟨a, ha⟩ := h2
      refine ⟨j - m * a, ?_, ?_⟩
      · rw [zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one,
          mul_one]
      · field_simp at ha
        push_cast
        nlinarith [ha, Real.pi_pos]
    · rintro ⟨n, rfl, rfl⟩
      obtain ⟨N, j, rfl, hN⟩ := exists_pow_eq_zpow hm n
      rw [← hN]
      refine Prod.ext ((hfib _ _).2 ⟨N, rfl⟩) ?_
      show _ = _ * _
      rw [(hdir hx N).2, mul_comm (direction (C.map x)), ← mul_assoc, ← Circle.exp_add]
      refine congrArg (· * _) (Circle.exp_eq_exp.2 ⟨-j, ?_⟩)
      push_cast
      field_simp
      ring
  let T : (StandardCollar.surface g).carrier × Circle → M.carrier :=
    fun b => π₀ (Function.invFunOn Θ {a | C.map a.1 ≠ 0} b)
  have hT : ∀ x t, C.map x ≠ 0 → T (Θ (x, t)) = π₀ (x, t) := fun x t hx => by
    obtain ⟨h1, h2⟩ := Function.invFunOn_pos (f := Θ) (s := {a | C.map a.1 ≠ 0})
      (b := Θ (x, t)) ⟨(x, t), show (x, t) ∈ {a : S.carrier × ℝ | C.map a.1 ≠ 0} from hx, rfl⟩
    exact (hfib₂ _ _ h1 hx).1 h2
  have hΘ : ∀ b ∈ (range fun i => chart i 0)ᶜ ×ˢ (univ : Set Circle),
      ∃ x t, C.map x ≠ 0 ∧ Θ (x, t) = b := by
    rintro ⟨y, z⟩ ⟨hy, -⟩
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, m * (Complex.arg z - Complex.arg (C.map x)) / (2 * π), (hB x).1 hy,
      Prod.ext rfl ?_⟩
    show Circle.exp _ * _ = z
    rw [← exp_arg_eq_direction ((hB x).1 hy), ← Circle.exp_add]
    refine (congrArg Circle.exp ?_).trans (Circle.exp_arg z)
    field_simp
    ring
  have hinjT : InjOn T ((range fun i => chart i 0)ᶜ ×ˢ univ) := fun b hb b' hb' e => by
    obtain ⟨x, t, hx, rfl⟩ := hΘ b hb
    obtain ⟨y, s, hy, rfl⟩ := hΘ b' hb'
    rw [hT x t hx, hT y s hy] at e
    exact (hfib₂ _ _ hx hy).2 e
  -- the tubes
  let rot : Fin C.count → ℝ → Circle := fun i θ => Circle.exp (C.r i / C.p i * θ)
  have hρ : ∀ i (l : ℕ), Complex.exp (2 * π * Complex.I * C.r i / C.p i) ^ l =
      (rot i (2 * π * l) : ℂ) := fun i l => by
    rw [← Complex.exp_nat_mul]
    simp only [rot, Circle.coe_exp]
    congr 1
    push_cast
    ring
  let tube₀ : Fin C.count → ℝ × ℂ → M.carrier := fun i a =>
    π₀ (C.disc i (rot i a.1 * a.2), C.k i * a.1 / (2 * π))
  have hfibTube : ∀ i a b, tube₀ i a = tube₀ i b ↔
      a.2 = b.2 ∧ Circle.exp a.1 = Circle.exp b.1 := by
    rintro i ⟨θ, ξ⟩ ⟨θ', ξ'⟩
    have h := C.isRotationDisc i
    have hturn : ∀ (l : ℕ) (j : ℤ),
        rot i (θ + 2 * π * (l + C.p i * j)) = rot i (2 * π * l) * rot i θ := by
      intro l j
      simp only [rot, ← Circle.exp_add]
      refine Circle.exp_eq_exp.2 ⟨C.r i * j, ?_⟩
      push_cast
      field_simp [hpR i]
      ring
    show π₀ _ = π₀ _ ↔ ξ = ξ' ∧ Circle.exp θ = Circle.exp θ'
    rw [hπ.2.2.2]
    constructor
    · rintro ⟨n, hn, ht⟩
      obtain ⟨N, j, rfl, hN⟩ := exists_pow_eq_zpow hm n
      rw [← hN] at hn
      obtain ⟨l, rfl⟩ := h.dvd_of_apply_eq hn
      rw [h.apply_mul_eq, hρ] at hn
      have hθ : θ' = θ + 2 * π * (l + C.p i * j) := by
        push_cast at ht
        rw [show ((orderOf (f.toEquiv : Equiv.Perm S.carrier) : ℕ) : ℝ) = C.k i * C.p i from
          (hkp i).symm] at ht
        field_simp at ht
        have : (C.k i : ℝ) * (θ' - (θ + 2 * π * (l + C.p i * j))) = 0 := by
          linear_combination -ht
        linarith [(mul_eq_zero.1 this).resolve_left (hkR i)]
      have hξ : (rot i (2 * π * l) : ℂ) * ((rot i θ : ℂ) * ξ) = (rot i θ' : ℂ) * ξ' :=
        h.isPositiveDiscChart.injective hn
      rw [hθ, hturn l j, Circle.coe_mul, mul_assoc (rot i (2 * π * l) : ℂ) _ ξ'] at hξ
      refine ⟨mul_left_cancel₀ (Circle.coe_ne_zero _) (mul_left_cancel₀ (Circle.coe_ne_zero _) hξ),
        Circle.exp_eq_exp.2 ⟨-(l + C.p i * j), ?_⟩⟩
      rw [hθ]
      push_cast
      ring
    · rintro ⟨rfl, he⟩
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he.symm
      refine ⟨C.k i * n, ?_, ?_⟩
      · have hp : (0 : ℤ) < C.p i := by exact_mod_cast h.p_pos
        obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n % C.p i :=
          ⟨(n % C.p i).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')⟩
        have hnl : n = l + C.p i * (n / C.p i) := by rw [hl, Int.emod_add_mul_ediv]
        have hkn : (f.toEquiv : Equiv.Perm S.carrier) ^ ((C.k i : ℤ) * n) =
            (f.toEquiv : Equiv.Perm S.carrier) ^ (C.k i * l) := by
          rw [hnl, mul_add, ← mul_assoc, zpow_add, zpow_mul _ ((C.k i : ℤ) * C.p i),
            show ((C.k i : ℤ) * C.p i) = ((m : ℕ) : ℤ) by exact_mod_cast h.mul_eq, zpow_natCast,
            pow_orderOf_eq_one, one_zpow, mul_one, ← zpow_natCast]
          push_cast
          rfl
        have hnR : (n : ℝ) = l + C.p i * ((n / C.p i : ℤ) : ℝ) := by exact_mod_cast hnl
        have hθ : θ' = θ + 2 * π * (l + C.p i * ((n / C.p i : ℤ) : ℝ)) := by
          rw [← hnR, hn]
          ring
        rw [hkn, h.apply_mul_eq, hρ, ← mul_assoc, ← Circle.coe_mul, ← hturn l (n / C.p i), ← hθ]
      · rw [hn]
        push_cast
        field_simp
  let tube : Fin C.count → Circle × ℂ → M.carrier := fun i a =>
    tube₀ i (Complex.arg a.1, a.2)
  have htube : ∀ i a, tube i (SolidTorus.cover a) = tube₀ i a := fun i a =>
    (hfibTube i _ _).2 ⟨rfl, Circle.exp_arg _⟩
  have htube0 : ∀ i z, tube i (z, 0) = π₀ (C.disc i 0, C.k i * Complex.arg z / (2 * π)) :=
    fun i z => by simp only [tube, tube₀, mul_zero]
  have hdvd : ∀ i, (C.p i : ℤ) * ((1 + C.r i * C.w i) / C.p i) = 1 + C.r i * C.w i :=
    fun i => Int.mul_ediv_cancel' (C.dvd i)
  refine ⟨{ genus := g, count := C.count, p := C.p, q := C.w
            a := fun i => (1 + C.r i * C.w i) / C.p i, b := C.r
            chart := chart, trivialisation := T, tube := tube
            p_pos := fun i => (C.isRotationDisc i).p_pos
            det_eq_one := fun i => by rw [hdvd]; ring
            eulerNumber_eq_zero := C.sum_eq_zero
            isPositiveDiscChart := hchart
            disjoint_chart := ?_, injOn := hinjT
            isOrientedTube_trivialisation := ?_, isOrientedTube := ?_, tube_eq := ?_
            core_notMem := ?_, disjoint_core := ?_, cover := ?_ }, rfl, rfl⟩
  · intro i l hne
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨a, rfl⟩ := surjective_powTurn (C.isRotationDisc i).p_pos u
    obtain ⟨b, rfl⟩ := surjective_powTurn (C.isRotationDisc l).p_pos v
    rw [← hqd, ← hqd] at hv
    obtain ⟨j, hj⟩ := (hfib _ _).1 hv.symm
    exact disjoint_left.1 (C.disjoint hne j) (mem_image_of_mem _ (mem_range_self a)) ⟨b, hj.symm⟩
  · intro c hc hcB
    have hcB' : ∀ ξ, c ξ ∈ (range fun i => chart i 0)ᶜ := by
      rintro ξ ⟨i, hi⟩
      exact hcB i ⟨ξ, hi.symm⟩
    refine hπ.isOrientedTube (τ := fun a => T (c a.2, a.1)) (fun a b e => ?_) fun p => ?_
    · have h := hinjT ⟨hcB' _, mem_univ _⟩ ⟨hcB' _, mem_univ _⟩ e
      exact Prod.ext (congrArg Prod.snd h) (hc.injective (congrArg Prod.fst h))
    obtain ⟨x₀, hx₀⟩ := hsurj (c p.2)
    have hx0 : C.map x₀ ≠ 0 := (hB x₀).1 (hx₀ ▸ hcB' p.2)
    have hopen : IsOpen {x | C.map x ≠ 0} :=
      isOpen_ne.preimage C.isEquivariantFunction.contMDiff.continuous
    have hoff : ∀ {x}, C.map x ≠ 0 → x ∉ R.centres := fun hx hxc =>
      hx (C.map_eq_zero_of_mem_centres hxc)
    obtain ⟨Φ, hxΦ, hΦ⟩ := (hq x₀ (hoff hx0)).1
    obtain ⟨d, hd, hd0, hdO⟩ := exists_isPositiveDiscChart S x₀
      (inter_mem (Φ.open_source.mem_nhds hxΦ) (hopen.mem_nhds hx0))
    have he : IsPositiveDiscChart (StandardCollar.surface g) (q ∘ d) :=
      hd.comp_left (fun a b e => hd.injective (Φ.toPartialEquiv.injOn (hdO (mem_range_self a)).1
        (hdO (mem_range_self b)).1
        (((hΦ (hdO (mem_range_self a)).1).symm.trans e).trans (hΦ (hdO (mem_range_self b)).1))))
        fun z => hq _ (hoff (hdO (mem_range_self z)).2)
    let v : ℂ → ℂ := Function.invFun (q ∘ d) ∘ c
    have hv0 : v p.2 = 0 := by
      show Function.invFun (q ∘ d) (c p.2) = 0
      rw [← hx₀, ← hd0]
      exact Function.leftInverse_invFun he.injective 0
    have hW : ∀ᶠ ξ in 𝓝 p.2, c ξ ∈ range (q ∘ d) :=
      hc.contMDiff.continuous.continuousAt.eventually
        (he.isOpen_range.mem_nhds ⟨0, by rw [comp_apply, hd0, hx₀]⟩)
    have hvd : ∀ {ξ}, c ξ ∈ range (q ∘ d) → ContDiffAt ℝ ∞ v ξ := fun {ξ} hξ =>
      ((((he.isLocalDiffeomorph.toPartialDiffeomorphOfInjective he.injective).contMDiffOn_invFun
        ).contMDiffAt (he.isOpen_range.mem_nhds hξ)).comp ξ (hc.contMDiff ξ)).contDiffAt
    have hqv : ∀ {ξ}, c ξ ∈ range (q ∘ d) → q (d (v ξ)) = c ξ := fun {ξ} hξ =>
      Function.invFun_eq (f := q ∘ d) hξ
    obtain ⟨θ, hθ⟩ := exists_angle ((C.isEquivariantFunction.contMDiff.comp hd.contMDiff).contDiff)
      (u₀ := 0) (by rw [comp_apply, hd0]; exact hx0)
    have hev : ∀ᶠ a in 𝓝 p, c a.2 ∈ range (q ∘ d) ∧ C.map (d (v a.2)) ≠ 0 ∧
        ContDiffAt ℝ ∞ θ (v a.2) ∧ Circle.exp (θ (v a.2)) = direction (C.map (d (v a.2))) := by
      have hv := (hvd hW.self_of_nhds).continuousAt
      rw [ContinuousAt, hv0] at hv
      exact ((continuous_snd.tendsto p).eventually (hW.and (hv.eventually hθ))).mono fun a ha => ha
    let L : ℝ × ℂ → ℝ × ℂ := fun a => (m * (a.1 - θ (v a.2)) / (2 * π), v a.2)
    refine ⟨d, L, hd, ?_, ?_, ?_⟩
    · filter_upwards [hev] with a ha
      exact (((contDiffAt_const.mul (contDiffAt_fst.sub (ha.2.2.1.comp a
        ((hvd ha.1).comp a contDiffAt_snd)))).div_const _).prodMk
          ((hvd ha.1).comp a contDiffAt_snd))
    · obtain ⟨hp1, -, hp3, -⟩ := hev.self_of_nhds
      have hvD := ((hvd hp1).differentiableAt (by simp)).hasFDerivAt
      have hL : HasFDerivAt L (((((m : ℝ) / (2 * π)) • (ContinuousLinearMap.fst ℝ ℝ ℂ -
          (fderiv ℝ θ (v p.2)).comp ((fderiv ℝ v p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))).prod
            ((fderiv ℝ v p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p := by
        have h2 := hvD.comp p hasFDerivAt_snd
        have h1 := (hasFDerivAt_fst.sub ((hp3.differentiableAt (by simp)).hasFDerivAt.comp p h2)
          ).const_mul ((m : ℝ) / (2 * π))
        refine (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
        exact Prod.ext (by simp [L]; ring) rfl
      rw [hL.fderiv]
      refine det_pos_of_apply_zero_prod (A := fderiv ℝ v p.2) (fun u => by simp)
        (hc.det_fderiv_pos he ?_ ((hvd hp1).differentiableAt (by simp))) ?_ (.inr ?_)
      · filter_upwards [hW] with ξ hξ
        exact (hqv hξ).symm
      · simp
        positivity
      · simp
    · filter_upwards [hev] with a ha
      obtain ⟨hr, hne, -, hexp⟩ := ha
      refine Eq.trans ?_ (hT _ _ hne)
      show T (c a.2, Circle.exp a.1) = T _
      refine congrArg T (Prod.ext (hqv hr).symm ?_)
      show _ = _ * _
      rw [← hexp, ← Circle.exp_add]
      simp only [L]
      field_simp
      ring_nf
  · intro i
    refine hπ.isOrientedTube (fun a b e => ?_) fun p => ?_
    · obtain ⟨h1, h2⟩ := (hfibTube i _ _).1 e
      exact Prod.ext (by rwa [Circle.exp_arg, Circle.exp_arg] at h2) h1
    let L : ℝ × ℂ → ℝ × ℂ := fun a => (C.k i * a.1 / (2 * π), (rot i a.1 : ℂ) * a.2)
    have hrot : ContDiff ℝ ∞ fun t : ℝ => (rot i t : ℂ) := by
      simp only [rot, Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp
    have hLd : ContDiff ℝ ∞ L := ((contDiff_const.mul contDiff_fst).div_const _).prodMk
      ((hrot.comp contDiff_fst).mul contDiff_snd)
    refine ⟨C.disc i, L, (C.isRotationDisc i).isPositiveDiscChart,
      Eventually.of_forall fun a => hLd.contDiffAt, ?_, Eventually.of_forall fun a => htube i a⟩
    have hL : HasFDerivAt L ((((C.k i : ℝ) / (2 * π)) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((rot i p.1 : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ + p.2 •
          (fderiv ℝ (fun t : ℝ => (rot i t : ℂ)) p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℂ))) p := by
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := p)).const_mul
        ((C.k i : ℝ) / (2 * π))
      have h2 := ((hrot.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul
        hasFDerivAt_snd
      refine (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
      exact Prod.ext (by simp [L]; ring) rfl
    rw [hL.fderiv]
    refine det_pos_of_apply_zero_prod (A := ContinuousLinearMap.mul ℝ ℂ (rot i p.1 : ℂ))
      (fun u => by simp) ?_ ?_ (.inl fun u => by simp)
    · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
      nlinarith [Circle.normSq_coe (rot i p.1), Complex.normSq_apply (rot i p.1 : ℂ)]
    · simp
      exact div_pos (Nat.cast_pos.2 (C.isRotationDisc i).k_pos) (by positivity)
  · intro i z w s hs
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    have hp := (C.isRotationDisc i).p_pos
    have hval : tube i (Circle.exp θ, (s : ℂ) * w) =
        π₀ (C.disc i ((s : ℂ) * (rot i θ * w : Circle)), C.k i * θ / (2 * π)) := by
      refine (htube i (θ, (s : ℂ) * w)).trans ?_
      show π₀ (C.disc i _, _) = _
      rw [Circle.coe_mul, mul_left_comm]
    obtain ⟨c, hc, hmap⟩ := C.map_disc i ((s : ℂ) * (rot i θ * w : Circle))
    set u : Circle := rot i θ * w with hu
    have hwind : windingPower (C.w i) ((s : ℂ) * u) =
        ((s ^ (C.w i).natAbs : ℝ) : ℂ) * (u ^ C.w i : Circle) := by
      rw [mul_comm, windingPower_mul (Circle.norm_coe u), Circle.coe_zpow, mul_comm]
      congr 1
      unfold windingPower
      split_ifs <;> simp
    rw [hwind, ← mul_assoc, ← Complex.ofReal_mul] at hmap
    have hpos : (0 : ℝ) < c * s ^ (C.w i).natAbs := mul_pos hc (pow_pos hs _)
    rw [hval, ← hT _ _ (hmap ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne')
      (Circle.coe_ne_zero _))]
    refine congrArg T (Prod.ext ?_ ?_)
    · show q _ = chart i _
      rw [hqd, powTurn_real_mul hp hs.le, hu, mul_pow, mul_comm (rot i θ ^ C.p i)]
      congr 4
      simp only [rot, ← Circle.exp_natCast_mul, ← Circle.exp_intCast_mul]
      congr 1
      field_simp [hpR i]
    · show Circle.exp _ * direction _ = _
      rw [hmap, direction_real_mul hpos, hu, mul_zpow, ← mul_assoc, mul_comm _ (w ^ C.w i)]
      congr 1
      · simp only [rot, ← Circle.exp_intCast_mul, ← Circle.exp_add]
        congr 1
        have ha : ((C.p i : ℝ)) * (((1 + C.r i * C.w i) / C.p i : ℤ) : ℝ) =
            1 + C.r i * C.w i := by exact_mod_cast hdvd i
        rw [← hkp i]
        field_simp [hpR i, hkR i]
        linear_combination -θ * ha
  · rintro i z ⟨b, hb, he⟩
    obtain ⟨x, t, hx, rfl⟩ := hΘ b hb
    rw [hT x t hx, htube0, hπ.2.2.2] at he
    obtain ⟨n, hn, -⟩ := he
    obtain ⟨N, -, -, hN⟩ := exists_pow_eq_zpow hm n
    refine (hdir hx N).1 ?_
    rw [hN, hn, C.map_centre]
  · intro i l hne
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', he⟩
    simp only at he
    rw [htube0, htube0, hπ.2.2.2] at he
    obtain ⟨n, hn, -⟩ := he
    obtain ⟨N, -, -, hN⟩ := exists_pow_eq_zpow hm n
    exact disjoint_left.1 (C.disjoint hne.symm N)
      (mem_image_of_mem _ (mem_range_self 0)) ⟨0, by rw [hN, hn]⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨⟨x, t⟩, rfl⟩ := hπ.1 y
    by_cases hx : C.map x = 0
    · obtain ⟨i, l, rfl⟩ := (C.map_eq_zero_iff x).1 hx
      refine .inr (mem_iUnion.2 ⟨i, Circle.exp (2 * π * (t - l) / C.k i), ?_⟩)
      refine ((htube i (2 * π * (t - l) / C.k i, 0)).trans ?_)
      show π₀ (C.disc i _, _) = _
      rw [mul_zero, hπ.2.2.2]
      refine ⟨l, by rw [zpow_natCast], ?_⟩
      push_cast
      field_simp [hkR i]
      ring
    · exact .inl ⟨Θ (x, t), ⟨(hB x).2 hx, mem_univ _⟩, hT x t hx⟩

end RotationDiscs.FibreCoordinate

end Canon

end
