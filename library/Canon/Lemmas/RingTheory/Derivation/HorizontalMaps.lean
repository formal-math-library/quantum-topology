import Canon.Lemmas.RingTheory.Derivation.SweepFinite

/-!
# Maps of modules with connections over the zeros of a function

Let all derivations of a smooth domain in characteristic zero act on modules by the Leibniz rule,
compatibly with maps `θ : V → W` and `φ : V → L`.  Let `L` be finite projective, and let `θ` be onto
off the zeros of a function.  Then `φ` factors through `θ` if it does so in the fibres at all
points.

## Main result

* `Module.exists_comp_eq_of_connections`
-/

noncomputable section

namespace Module

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L] [Module.Finite R L]
  [Module.Projective R L]

/-- An element of a finite projective module that is zero in the fibres at all points of a locally
principal prime ideal is locally divisible by the generator. -/
theorem exists_smul_eq_smul_of_forall_mem [IsJacobsonRing R] {p : Ideal R} [p.IsPrime] {π : R}
    (h : ∀ c ∈ p, ∃ e ∉ p, π ∣ e * c) {x : L}
    (hx : ∀ (I : Ideal R) [I.IsMaximal], p ≤ I → x ∈ I • (⊤ : Submodule R L)) :
    ∃ e ∉ p, ∃ y : L, e • x = π • y := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R L
  obtain ⟨e, he, a, ha⟩ := Ideal.exists_forall_mul_eq_mul h (a := g x) fun i => by
    rw [← IsJacobsonRing.out ‹_› ‹p.IsPrime›.isRadical, Ideal.jacobson, Ideal.mem_sInf]
    rintro I ⟨hI, _⟩
    have h1 := Submodule.smul_top_le_comap_smul_top I (LinearMap.proj i ∘ₗ g) (hx I hI)
    simpa using h1
  refine ⟨e, he, f a, ?_⟩
  have h1 : e • g x = π • a := funext ha
  rw [← map_smul f, ← h1, map_smul, ← LinearMap.comp_apply, hfg, LinearMap.id_apply]

variable {k : Type*} [Field k] [CharZero k] [IsDomain R] [Algebra k R] [Algebra.Smooth k R]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {θ : V →ₗ[R] W}
  {φ : V →ₗ[R] L}
  (h : ∀ δ : Derivation k R R, ∃ (D : V →+ V) (E : W →+ W) (F : L →+ L),
    (∀ r v, D (r • v) = δ r • v + r • D v) ∧ (∀ r w, E (r • w) = δ r • w + r • E w) ∧
      (∀ r x, F (r • x) = δ r • x + r • F x) ∧ (∀ v, θ (D v) = E (θ v)) ∧ ∀ v, φ (D v) = F (φ v))

include h

/-- What is divisible by a power of the generator of a prime ideal is so after the map. -/
theorem exists_smul_eq_pow_smul (hφ : ∀ (I : Ideal R) [I.IsMaximal] (v : V),
      θ v ∈ I • (⊤ : Submodule R W) → φ v ∈ I • (⊤ : Submodule R L)) {p : Ideal R} [p.IsPrime]
    {π : R} (hπ : π ∈ p) (hπ0 : π ≠ 0) (hp : ∀ c ∈ p, ∃ e ∉ p, π ∣ e * c) (n : ℕ) {v : V} {w : W}
    (hv : θ v = π ^ n • w) : ∃ e ∉ p, ∃ y : L, e • φ v = π ^ n • y := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  obtain ⟨m, δ, hδ⟩ := exists_fin_derivation_notMem R k
  obtain ⟨j, hj⟩ := hδ p π hπ hπ0 hp
  obtain ⟨D, E, F, -, hE, hF, hθ, hφ'⟩ := h (δ j)
  induction n generalizing v w with
  | zero => exact ⟨1, p.primeCompl.one_mem, φ v, by simp⟩
  | succ n ih =>
    obtain _ | n := n
    · obtain ⟨e, he, y, hy⟩ := exists_smul_eq_smul_of_forall_mem hp (x := φ v) fun I _ hI =>
        hφ I v (hv ▸ Submodule.smul_mem_smul (by simpa using hI hπ) trivial)
      exact ⟨e, he, y, by simpa using hy⟩
    obtain ⟨s, hs, y, hy⟩ := ih (v := v) (w := π • w) (by rw [hv, pow_succ, mul_smul])
    obtain ⟨t, ht, z, hz⟩ := ih (v := D v) (w := ((n + 2 : ℕ) : R) • δ j π • w + π • E w) (by
      rw [hθ, hv, hE, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
      module)
    have hn : ((n + 1 : ℕ) : R) ∉ p := fun h => ‹p.IsPrime›.ne_top <| p.eq_top_of_isUnit_mem h (by
      rw [← map_natCast (algebraMap k R)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 n.succ_ne_zero)).map _)
    have key : (t * s * (((n + 1 : ℕ) : R) * δ j π)) • y =
        π • ((t * δ j s) • y + (s * s) • z - (t * s) • F y) := by
      refine smul_right_injective L (pow_ne_zero n hπ0) ?_
      have h1 := congrArg F hy
      rw [hF, hF, ← hφ', Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
        Nat.add_sub_cancel] at h1
      dsimp only
      linear_combination (norm := module)
        (-(t * s)) • h1 + (t * δ j s) • hy + (s * s) • hz
    refine ⟨t * s * (((n + 1 : ℕ) : R) * δ j π) * s, ?_,
      (t * δ j s) • y + (s * s) • z - (t * s) • F y, ?_⟩
    · simp only [Ideal.IsPrime.mul_mem_iff_mem_or_mem ‹p.IsPrime›, hs, ht, hn, hj, or_self,
        not_false_eq_true]
    · rw [mul_smul, hy, smul_comm, key, ← mul_smul, ← pow_succ]

/-- **Maps of modules with connections extend over the zeros of a function**, if they respect the
fibres at all points. -/
theorem exists_comp_eq_of_connections {f : R} (hf : f ≠ 0)
    (hθ : ∀ w, ∃ n : ℕ, f ^ n • w ∈ LinearMap.range θ)
    (hφ : ∀ (I : Ideal R) [I.IsMaximal] (v : V), θ v ∈ I • (⊤ : Submodule R W) →
      φ v ∈ I • (⊤ : Submodule R L)) : ∃ g : W →ₗ[R] L, g ∘ₗ θ = φ := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsIntegrallyClosed R := Algebra.Smooth.isIntegrallyClosed k R
  have hker (v : V) (hv : θ v = 0) : φ v = 0 := by
    obtain ⟨e, he, y, hy⟩ := exists_smul_eq_smul_of_forall_mem (p := (⊥ : Ideal R)) (π := 0)
      (fun c hc => ⟨1, by simp, by simpa using hc⟩) (x := φ v) fun I _ _ =>
        hφ I v (hv ▸ zero_mem _)
    exact (smul_eq_zero.1 (hy.trans (zero_smul R y))).resolve_left (by simpa using he)
  have hdiv {n : ℕ} {v : V} {w : W} (hv : θ v = f ^ n • w) : ∃ y : L, φ v = f ^ n • y := by
    obtain ⟨m, F, G, -, -, hFG⟩ := Module.Finite.exists_comp_eq_id_of_projective R L
    have hd (i) : f ^ n ∣ G (φ v) i := by
      by_contra hn
      obtain ⟨p, hp, h1, π, hπ, hπ0, h2⟩ :=
        StatementNotions.EtaleTube.exists_prime_of_not_dvd (pow_ne_zero n hf) hn
      obtain ⟨e, a, ha, u, hu, hau⟩ := Ideal.exists_mul_eq_pow_mul h2 hπ hf
      obtain ⟨s, hs, y, hy⟩ := exists_smul_eq_pow_smul h hφ hπ hπ0 h2 (e * n) (v := a ^ n • v)
        (w := u ^ n • w) (by
          rw [map_smul, hv, ← mul_smul, ← mul_smul, ← mul_pow, hau, mul_pow, pow_mul])
      refine p.primeCompl.mul_mem (p.primeCompl.pow_mem hu n)
        (p.primeCompl.mul_mem hs (p.primeCompl.pow_mem ha n)) (h1 _ ⟨a ^ n * G y i, ?_⟩)
      have h3 := congrFun (congrArg G hy) i
      simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h3
      have h4 := congrArg (· ^ n) hau
      linear_combination u ^ n * h3 - G y i * h4
    choose b hb using hd
    refine ⟨F b, ?_⟩
    rw [← map_smul F, ← show G (φ v) = f ^ n • b from funext hb, ← LinearMap.comp_apply, hFG,
      LinearMap.id_apply]
  have hex (w : W) : ∃ y : L, ∀ (n : ℕ) (v : V), θ v = f ^ n • w → φ v = f ^ n • y := by
    obtain ⟨n, v, hv⟩ := hθ w
    obtain ⟨y, hy⟩ := hdiv hv
    refine ⟨y, fun m v' hv' => smul_right_injective L (pow_ne_zero n hf) ?_⟩
    have h1 := hker (f ^ n • v' - f ^ m • v) (by
      rw [map_sub, map_smul, map_smul, hv, hv', smul_comm, sub_self])
    rw [map_sub, map_smul, map_smul, hy, sub_eq_zero] at h1
    exact h1.trans (smul_comm _ _ _)
  choose g hg using hex
  refine ⟨{ toFun := g, map_add' := fun w w' => ?_, map_smul' := fun r w => ?_ },
    LinearMap.ext fun v => ?_⟩
  · obtain ⟨n, v, hv⟩ := hθ w
    obtain ⟨m, v', hv'⟩ := hθ w'
    refine smul_right_injective L (pow_ne_zero (n + m) hf) ?_
    have h1 := hg (w + w') (n + m) (f ^ m • v + f ^ n • v') (by
      rw [map_add, map_smul, map_smul, hv, hv']
      module)
    rw [map_add, map_smul, map_smul, hg _ _ _ hv, hg _ _ _ hv'] at h1
    refine h1.symm.trans ?_
    module
  · obtain ⟨n, v, hv⟩ := hθ w
    refine smul_right_injective L (pow_ne_zero n hf) ?_
    have h1 := hg (r • w) n (r • v) (by rw [map_smul, hv, smul_comm])
    rw [map_smul, hg _ _ _ hv] at h1
    exact h1.symm.trans (smul_comm _ _ _)
  · simpa using (hg (θ v) 0 v (by simp)).symm

end Module
