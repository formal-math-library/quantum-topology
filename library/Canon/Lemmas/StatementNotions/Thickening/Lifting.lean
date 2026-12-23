/-
The specialised De Concini–Kac form maps to extensions with trivial kernels.
-/
import Canon.Lemmas.QuantumGroup.DCK.PresentedKernel
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Lemmas.StatementNotions.Thickening.Extension

/-!
# Lifting maps of the De Concini–Kac form

Let `τ` be a two-cocycle of an algebra `H` with augmentation `ε`, with values in a trivial bimodule
`N`, and let `B = H × N` be the extension of `H` by `N` that it gives. Let `g` be a commutative
group of elements of `H` on which `τ` vanishes. A homomorphism `φ` of the De Concini–Kac form `U` to
`H` whose values at the generators have weights under this group lifts to `B` if the group sees the
weights of the relations between different generators: there the elements of `N` have the weight
zero. So `τ` becomes a coboundary on `U`.

## Main results

* `StatementNotions.Thickening.extension_mul_left`, `StatementNotions.Thickening.extension_mul_right`:
  products with lifts of the group.
* `StatementNotions.Thickening.eq_zero_of_weight`: elements of the kernel with weights are zero.
* `StatementNotions.Thickening.exists_cochain_of_lift`, `StatementNotions.Thickening.exists_lift`: a
  lift to `B` of a homomorphism to `H` is the same as a cochain whose coboundary is the cocycle.
* `StatementNotions.Thickening.exists_cochain_of_weights`: the cocycle becomes a coboundary.
-/

open QuantumGroup Uq

noncomputable section

namespace StatementNotions.Thickening

variable {k H N B : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup N] [Module k N]
  [Ring B] [Algebra k B] {ε : H →ₐ[k] k} {τ : H →ₗ[k] H →ₗ[k] N} {p : B →ₐ[k] H}
  {s : (H × N) ≃ₗ[k] B} (hp : ∀ a, p (s a) = a.1)
  (hs : ∀ a b, s a * s b = s (a.1 * b.1, ε a.1 • b.2 + ε b.1 • a.2 + τ a.1 b.1))

include hs

/-- A lift of an element on which the cocycle vanishes, times another element. -/
theorem extension_mul_left {g : H} (hε : ε g = 1) (hg : ∀ a, τ g a = 0) (m : N) (x : H × N) :
    s (g, m) * s x = s (g * x.1, x.2 + ε x.1 • m) := by
  rw [hs, hg, add_zero, hε, one_smul]

/-- An element times a lift of an element on which the cocycle vanishes. -/
theorem extension_mul_right {g : H} (hε : ε g = 1) (hg : ∀ a, τ a g = 0) (m : N) (x : H × N) :
    s x * s (g, m) = s (x.1 * g, x.2 + ε x.1 • m) := by
  rw [hs, hg, add_zero, hε, one_smul, add_comm]

/-- The unit of the extension by a normalised cocycle. -/
theorem extension_one (h1 : ∀ a, τ 1 a = 0) : s (1, 0) = 1 := by
  obtain ⟨x, hx⟩ := s.surjective 1
  have h := extension_mul_left hs (map_one ε) h1 0 x
  rwa [hx, mul_one, one_mul, smul_zero, add_zero, hx] at h

/-- Lifts have the weights of the elements. -/
theorem extension_semiconj {g a : H} (hε : ε g = 1) (hg : ∀ b, τ g b = 0 ∧ τ b g = 0) (m : N)
    (ha : ε a = 0) {c : k} (h : g * a = c • (a * g)) :
    s (g, m) * s (a, 0) = c • (s (a, 0) * s (g, m)) := by
  rw [extension_mul_left hs hε fun b => (hg b).1, extension_mul_right hs hε fun b => (hg b).2,
    ← map_smul s]
  exact congrArg _ (Prod.ext h (by simp [ha]))

include hp

/-- An element of the kernel on which the torus acts by a nontrivial weight is zero. -/
theorem eq_zero_of_weight {g : H} (hε : ε g = 1) (hg : ∀ a, τ g a = 0 ∧ τ a g = 0)
    {x : B} (hx : p x = 0) {c : k} (hc : c ≠ 1) (h : s (g, 0) * x = c • (x * s (g, 0))) :
    x = 0 := by
  obtain ⟨⟨a, n⟩, rfl⟩ := s.surjective x
  obtain rfl : a = 0 := (hp _).symm.trans hx
  rw [extension_mul_left hs hε fun a => (hg a).1, extension_mul_right hs hε fun a => (hg a).2,
    ← map_smul s, EmbeddingLike.apply_eq_iff_eq] at h
  have h1 : (1 - c) • n = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    simpa using congrArg Prod.snd h
  rw [(smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hc.symm)]
  exact map_zero s

section Lift

variable {A : Type*} [Ring A] [Algebra k A]

/-- A lift of a homomorphism to the extension gives a cochain. -/
theorem exists_cochain_of_lift {φ : A → H} (Ψ : A →ₐ[k] B) (h : ∀ a, p (Ψ a) = φ a) :
    ∃ κ : A →ₗ[k] N, ∀ a b, κ (a * b) = ε (φ a) • κ b + ε (φ b) • κ a + τ (φ a) (φ b) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : A →ₗ[k] N, ∀ a, s (φ a, κ a) = Ψ a := by
    refine ⟨LinearMap.snd k H N ∘ₗ s.symm.toLinearMap ∘ₗ Ψ.toLinearMap, fun a => ?_⟩
    have h1 := hp (s.symm (Ψ a))
    rw [s.apply_symm_apply, h] at h1
    exact (congrArg (fun x => s (x, (s.symm (Ψ a)).2)) h1).trans (s.apply_symm_apply _)
  refine ⟨κ, fun a b => ?_⟩
  have h1 := hκ (a * b)
  rw [map_mul Ψ, ← hκ a, ← hκ b, hs] at h1
  exact congrArg Prod.snd (s.injective h1)

/-- A cochain gives a lift of the homomorphism to the extension. -/
theorem exists_lift (φ : A →ₐ[k] H) {κ : A →ₗ[k] N}
    (hκ : ∀ a b, κ (a * b) = ε (φ a) • κ b + ε (φ b) • κ a + τ (φ a) (φ b)) :
    ∃ Ψ : A →ₐ[k] B, ∀ a, Ψ a = s (φ a, κ a) := by
  refine ⟨.ofLinearMap (s.toLinearMap ∘ₗ φ.toLinearMap.prod κ) ?_ fun a b => ?_, fun _ => rfl⟩
  · obtain ⟨⟨x, n⟩, hx⟩ := s.surjective 1
    obtain rfl : x = 1 := by rw [← map_one p, ← hx, hp]
    have h1 := hs (1, n) (1, n)
    have h2 := hκ 1 1
    rw [hx, mul_one, ← hx] at h1
    replace h1 := congrArg Prod.snd (s.injective h1)
    rw [mul_one, map_one φ] at h2
    simp only [map_one, one_smul] at h1 h2
    have h3 : κ 1 = n := by linear_combination (norm := module) h1 - h2
    rw [← hx, ← h3]
    exact congrArg s (Prod.ext (map_one φ) rfl)
  · refine Eq.trans ?_ (hs _ _).symm
    exact congrArg s (Prod.ext (map_mul φ a b) (hκ a b))

end Lift

omit hp hs in
/-- An element that commutes with two others up to scalars commutes with their product. -/
private theorem semiconj_mul {g x y : B} {a b : k} (hx : g * x = a • (x * g))
    (hy : g * y = b • (y * g)) : g * (x * y) = (a * b) • (x * y * g) := by
  rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul, mul_assoc]

section Spec

open Finsupp

variable {I : Type*} {C : CartanDatum I} {ζ : kˣ}

/-- The Serre relations hold for lifts with the same weights. -/
private theorem serre_eq_zero {i j : I} {a b : H}
    (h0 : (serreDatum k ζ (RootDatum.rootLattice C)).serre i j a b = 0) {g : H} (hε : ε g = 1)
    (hg : ∀ a, τ g a = 0 ∧ τ a g = 0) {m : (I →₀ ℤ) →+ ℤ}
    (hm : ζ ^ m (C.serreExp i j • single i 1 + single j 1) ≠ 1)
    (ha : s (g, 0) * s (a, 0) = ((ζ ^ m (single i 1) : kˣ) : k) • (s (a, 0) * s (g, 0)))
    (hb : s (g, 0) * s (b, 0) = ((ζ ^ m (single j 1) : kˣ) : k) • (s (b, 0) * s (g, 0))) :
    (serreDatum k ζ (RootDatum.rootLattice C)).serre i j (s (a, 0)) (s (b, 0)) = 0 := by
  refine eq_zero_of_weight hp hs hε hg ?_ (Units.val_eq_one.not.2 hm) ?_
  · refine (map_twAd p _ _ _).trans ?_
    rw [hp, hp]
    exact h0
  · refine (twAd_semiconj ha hb _).trans ?_
    rw [length_serreTwists, map_add, map_nsmul, add_comm, zpow_add, nsmul_eq_mul,
      mul_comm _ (m _), zpow_mul, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl

variable {e f : I → H} {t : (I →₀ ℤ) → H}
  (h0 : Triangular.IsRep (serreDatum k ζ (RootDatum.rootLattice C)) e f t)
  (he : ∀ i, ε (e i) = 0) (hf : ∀ i, ε (f i) = 0) {Y : Type*} {g : Y → H} (hε : ∀ y, ε (g y) = 1)
  (hg : ∀ y a, τ (g y) a = 0 ∧ τ a (g y) = 0) (ht : ∀ μ, ∃ y, g y = t μ)
  {m : Y → (I →₀ ℤ) →+ ℤ}
  (hge : ∀ y i, g y * e i = ((ζ ^ m y (single i 1) : kˣ) : k) • (e i * g y))
  (hgf : ∀ y i, g y * f i = ((ζ ^ m y (-single i 1) : kˣ) : k) • (f i * g y))

include h0 he hf hε hg ht hge hgf in
/-- **The relations between different generators hold for lifts with the same weights.** -/
private theorem exists_isRep (h2 : (2 : k) ≠ 0)
    (hζ : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (hne : ∀ i j, i ≠ j → ∃ y, ζ ^ m y (single i 1 - single j 1) ≠ 1)
    (hserre : ∀ i j, i ≠ j → ∃ y, ζ ^ m y (C.serreExp i j • single i 1 + single j 1) ≠ 1) :
    ∃ σ : (I →₀ ℤ) →+ N, Triangular.IsRep (serreDatum k ζ (RootDatum.rootLattice C))
      (fun i => s (e i, 0)) (fun i => s (f i, 0)) fun μ => s (t μ, σ μ) := by
  have htε (μ) : ε (t μ) = 1 := by
    obtain ⟨y, hy⟩ := ht μ
    rw [← hy, hε]
  have htτ (μ a) : τ (t μ) a = 0 ∧ τ a (t μ) = 0 := by
    obtain ⟨y, hy⟩ := ht μ
    exact hy ▸ hg y a
  have hge' (y i) := extension_semiconj hs (hε y) (hg y) 0 (he i) (hge y i)
  have hgf' (y i) := extension_semiconj hs (hε y) (hg y) 0 (hf i) (hgf y i)
  let n (i : I) : N := (2 : k)⁻¹ • (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
    (τ (e i) (f i) - τ (f i) (e i))
  let σ : (I →₀ ℤ) →+ N := liftAddHom fun i => zmultiplesHom N (n i)
  have hσ (i) : σ (single i 1) = n i := by simp [σ]
  refine ⟨σ, ?_⟩
  exact {
    g_zero := by
      rw [h0.g_zero, map_zero]
      exact extension_one hs fun a => h0.g_zero ▸ (htτ 0 a).1
    g_add := fun μ ν => by
      rw [extension_mul_left hs (htε μ) fun a => (htτ μ a).1, h0.g_add, map_add, htε, one_smul,
        add_comm]
    g_e := fun μ i => extension_semiconj hs (htε μ) (htτ μ) (σ μ) (he i) (h0.g_e μ i)
    g_f := fun μ i => extension_semiconj hs (htε μ) (htτ μ) (σ μ) (hf i) (h0.g_f μ i)
    e_f := fun i => by
      rw [hs, hs, ← map_sub s, ← map_smul s, ← map_add s]
      refine congrArg _ (Prod.ext (h0.e_f i) ?_)
      have h3 : (serreDatum k ζ (RootDatum.rootLattice C)).α i = single i 1 := rfl
      have h4 : (serreDatum k ζ (RootDatum.rootLattice C)).c i =
        (((ζ ^ C.d i : kˣ) : k) - ((ζ ^ C.d i)⁻¹ : kˣ))⁻¹ := rfl
      simp only [he, hf, zero_smul, add_zero, zero_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
        h3, h4, map_neg, hσ, n, sub_neg_eq_add]
      rw [← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul, inv_smul_smul₀ (hζ i),
        add_sub_cancel]
    e_f_ne := fun i j hij => by
      refine sub_eq_zero.1 ?_
      obtain ⟨y, hy⟩ := hne i j hij
      refine eq_zero_of_weight hp hs (hε y) (hg y) ?_ (Units.val_eq_one.not.2 hy) ?_
      · rw [map_sub, map_mul, map_mul, hp, hp]
        exact sub_eq_zero.2 (h0.e_f_ne i j hij)
      · rw [mul_sub, sub_mul, smul_sub, semiconj_mul (hge' y i) (hgf' y j),
          semiconj_mul (hgf' y j) (hge' y i), mul_comm (((ζ ^ m y (-single j 1) : kˣ) : k)),
          ← Units.val_mul, ← zpow_add, ← map_add, ← sub_eq_add_neg (single i (1 : ℤ))]
    serre_e := fun i j hij => by
      obtain ⟨y, hy⟩ := hserre i j hij
      exact serre_eq_zero hp hs (h0.serre_e i j hij) (hε y) (hg y) hy (hge' y i) (hge' y j)
    serre_f := fun i j hij => by
      obtain ⟨y, hy⟩ := hserre i j hij
      refine serre_eq_zero hp hs (h0.serre_f i j hij) (hε y) (hg y) (m := -m y) ?_ ?_ ?_
      · rwa [AddMonoidHom.neg_apply, zpow_neg, inv_ne_one]
      · rw [AddMonoidHom.neg_apply, ← map_neg, hgf']
      · rw [AddMonoidHom.neg_apply, ← map_neg, hgf'] }

omit hp hs in
/-- An element that commutes with the values at the generators up to their weights does so with the
values at all homogeneous elements. -/
private theorem mul_map_eq_smul {Ψ : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] B} {a : B}
    {m : (I →₀ ℤ) →+ ℤ}
    (hE : ∀ i, a * Ψ (E k ζ _ i) = ((ζ ^ m (single i 1) : kˣ) : k) • (Ψ (E k ζ _ i) * a))
    (hF : ∀ i, a * Ψ (F k ζ _ i) = ((ζ ^ m (-single i 1) : kˣ) : k) • (Ψ (F k ζ _ i) * a))
    (hK : ∀ μ, a * Ψ (K k ζ _ μ) = Ψ (K k ζ _ μ) * a) {ν : I →₀ ℤ}
    {x : Uq k ζ (RootDatum.rootLattice C)} (hx : x ∈ gradedPart k ζ (RootDatum.rootLattice C) ν) :
    a * Ψ x = ((ζ ^ m ν : kˣ) : k) • (Ψ x * a) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l with
    | nil => simp
    | cons c l ih =>
      have hc : a * Ψ (generator k ζ (RootDatum.rootLattice C) c) =
          ((ζ ^ m (symbolDegree (RootDatum.rootLattice C) c) : kˣ) : k) •
            (Ψ (generator k ζ (RootDatum.rootLattice C) c) * a) := by
        rcases c with i | i | μ
        exacts [hE i, hF i, by simpa [symbolDegree, generator] using hK μ]
      rw [List.map_cons, List.prod_cons, map_mul, semiconj_mul hc ih, ← Units.val_mul, ← zpow_add,
        ← map_add, List.map_cons, List.sum_cons]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, add_mul, smul_add]
  | smul c x _ hx => rw [map_smul, mul_smul_comm, hx, smul_comm, smul_mul_assoc]

end Spec

omit hp hs

open Finsupp in
/-- **Cocycles that vanish on a torus become coboundaries on the De Concini–Kac form**, if the torus
sees the relations between different generators. -/
theorem exists_cochain_of_weights {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {ζ : kˣ} (hζ : IsGoodValue C ζ) (h2 : (2 : k) ≠ 0)
    (hτ : ∀ a b d, ε a • τ b d + τ a (b * d) = τ (a * b) d + ε d • τ a b)
    {φ : deConciniKacSpecialization k C ζ →ₐ[k] H} (hφ : ∀ x, ε (φ x) = counitSpec k C ζ x)
    {Y : Type*} {g : Y → H} (hε : ∀ y, ε (g y) = 1) (hg : ∀ y a, τ (g y) a = 0 ∧ τ a (g y) = 0)
    (hcomm : ∀ y z, g y * g z = g z * g y)
    (ht : ∀ μ, ∃ y, g y = φ (deConciniKacSpecialization.K k C ζ μ)) {m : Y → (I →₀ ℤ) →+ ℤ}
    (hge : ∀ y i, g y * φ (deConciniKacSpecialization.E k C ζ i) =
      ((ζ ^ m y (single i 1) : kˣ) : k) • (φ (deConciniKacSpecialization.E k C ζ i) * g y))
    (hgf : ∀ y i, g y * φ (deConciniKacSpecialization.F k C ζ i) =
      ((ζ ^ m y (-single i 1) : kˣ) : k) • (φ (deConciniKacSpecialization.F k C ζ i) * g y))
    (hm : ∀ i, ∀ ν, (∃ y, ζ ^ m y ν ≠ 1) → ∃ y, ζ ^ m y (C.rootLatticeReflection i ν) ≠ 1)
    (hne : ∀ i j, i ≠ j → ∃ y, ζ ^ m y (single i 1 - single j 1) ≠ 1)
    (hserre : ∀ i j, i ≠ j → ∃ y, ζ ^ m y (C.serreExp i j • single i 1 + single j 1) ≠ 1) :
    ∃ κ : deConciniKacSpecialization k C ζ →ₗ[k] N, ∀ a b, κ (a * b) =
      counitSpec k C ζ a • κ b + counitSpec k C ζ b • κ a + τ (φ a) (φ b) := by
  obtain ⟨B, _, _, p, s, hp, hs⟩ := exists_extension hτ
  have h0 := (isRep_generators (k := k) (q := ζ) (R := RootDatum.rootLattice C)).map
    (φ.comp (specHom hζ))
  simp only [AlgHom.comp_apply, specHom_E, specHom_F, specHom_K] at h0
  have he (i) : ε (φ (deConciniKacSpecialization.E k C ζ i)) = 0 := by rw [hφ, counitSpec_E]
  have hf (i) : ε (φ (deConciniKacSpecialization.F k C ζ i)) = 0 := by rw [hφ, counitSpec_F]
  obtain ⟨σ, h⟩ := exists_isRep hp hs h0 he hf hε hg ht hge hgf h2 hζ.sub_inv_ne_zero hne hserre
  have hpΨ (x) : p (liftOfIsRep h x) = φ (specHom hζ x) := by
    refine DFunLike.congr_fun (hom_ext (f := p.comp (liftOfIsRep h)) (g := φ.comp (specHom hζ))
      (fun i => ?_) (fun i => ?_) fun μ => ?_) x
    · simp [hp, specHom_E]
    · simp [hp, specHom_F]
    · simp [hp, specHom_K]
  have hker (x) (hx : specHom hζ x = 0) : liftOfIsRep h x = 0 := by
    refine map_eq_zero_of_specHom_eq_zero_of_degrees hC hζ (S := {ν | ∃ y, ζ ^ m y ν ≠ 1}) hm
      (fun ν hν => ?_) hserre (fun ν ⟨y, hy⟩ x hx h1 => eq_zero_of_weight hp hs (hε y) (hg y)
        (by rw [hpΨ, h1, map_zero]) (Units.val_eq_one.not.2 hy) (mul_map_eq_smul (fun i => ?_)
          (fun i => ?_) (fun μ => ?_) hx)) hx
    · exact hν.imp fun y hy => by rwa [map_neg, zpow_neg, inv_ne_one]
    · rw [liftOfIsRep_E]
      exact extension_semiconj hs (hε y) (hg y) 0 (he i) (hge y i)
    · rw [liftOfIsRep_F]
      exact extension_semiconj hs (hε y) (hg y) 0 (hf i) (hgf y i)
    · obtain ⟨z, hz⟩ := ht μ
      rw [liftOfIsRep_K, extension_mul_left hs (hε y) fun b => (hg y b).1,
        extension_mul_right hs (hε y) fun b => (hg y b).2, ← hz, hcomm]
  let e := Ideal.quotientKerAlgEquivOfSurjective (specHom_surjective hζ)
  obtain ⟨κ, hκ⟩ := exists_cochain_of_lift hp hs (φ := φ)
    ((Ideal.Quotient.liftₐ _ (liftOfIsRep h) hker).comp e.symm.toAlgHom) fun a => by
      obtain ⟨a, rfl⟩ := specHom_surjective hζ a
      have h1 : e.symm (specHom hζ a) = Ideal.Quotient.mk _ a := e.symm_apply_eq.2 rfl
      rw [← hpΨ, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, h1]
      rfl
  exact ⟨κ, fun a b => by rw [hκ, hφ, hφ]⟩

end StatementNotions.Thickening
