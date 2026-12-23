/-
Tensor products of étale neighbourhoods, and the pushout of their invariants.
-/
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of étale neighbourhoods

Let `B` be a finite algebra over `A` and `k` a local ring over `A`.  A finite `k`-algebra `X` with a
map from `B` is the tensor product of `k` and `B` if the maps from `A` to `k` and from `B` to `X`
are isomorphisms on the completions and the points of `X` are those of `B` over the point of `k`
(`StatementNotions.GenusOne.bijective_lift_of_forall_exists`).  No flatness is needed: the kernel and
the cokernel vanish by the theorems of Krull and Nakayama.

If an average maps `B` onto a subring `P` and extends to `X`, the invariant part of `X` is the
pushout of `k` and `P` (`StatementNotions.GenusOne.exists_ringHom_of_average`).
-/

open IsLocalRing TensorProduct

namespace StatementNotions.GenusOne

/-- In a finite algebra over a local ring a power of the Jacobson radical lies in the ideal that the
maximal ideal generates. -/
theorem exists_jacobson_pow_le_map (k X : Type*) [CommRing k] [IsLocalRing k] [CommRing X]
    [Algebra k X] [Module.Finite k X] :
    ∃ m, (⊥ : Ideal X).jacobson ^ m ≤ (maximalIdeal k).map (algebraMap k X) := by
  have : IsArtinianRing (k ⧸ maximalIdeal k) :=
    let _ := Ideal.Quotient.field (maximalIdeal k)
    inferInstance
  have : Module.Finite (k ⧸ maximalIdeal k) (X ⧸ (maximalIdeal k).map (algebraMap k X)) :=
    .of_restrictScalars_finite k _ _
  have : IsArtinianRing (X ⧸ (maximalIdeal k).map (algebraMap k X)) :=
    isArtinian_of_tower (k ⧸ maximalIdeal k) inferInstance
  set I := (maximalIdeal k).map (algebraMap k X)
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := X ⧸ I)
  refine ⟨m, ?_⟩
  have h : (⊥ : Ideal X).jacobson.map (Ideal.Quotient.mk I) ≤ (⊥ : Ideal (X ⧸ I)).jacobson := by
    refine Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_jacobson_bot.2 fun y => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), ← map_add]
    exact (Ideal.mem_jacobson_bot.1 hx y).map _
  have h := Ideal.pow_right_mono h m
  rw [hm, ← Ideal.map_pow] at h
  rw [← Ideal.mk_ker (I := I)]
  exact Ideal.map_le_iff_le_comap.1 h

/-- The maximal ideal of a local ring lies in the Jacobson radical of every integral algebra. -/
theorem map_maximalIdeal_le_jacobson (k X : Type*) [CommRing k] [IsLocalRing k] [CommRing X]
    [Algebra k X] [Algebra.IsIntegral k X] :
    (maximalIdeal k).map (algebraMap k X) ≤ (⊥ : Ideal X).jacobson := by
  refine le_sInf fun 𝔐 h𝔐 => Ideal.map_le_iff_le_comap.2 ?_
  have := h𝔐.2
  exact (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := k) 𝔐)).ge

/-- The powers of the Jacobson radical of a finite product of copies of a local ring. -/
theorem mem_jacobson_pow_iff {C K : Type*} [Finite C] [CommRing K] [IsLocalRing K] {n : ℕ}
    {g : C → K} : g ∈ (⊥ : Ideal (C → K)).jacobson ^ n ↔ ∀ c, g c ∈ maximalIdeal K ^ n := by
  classical
  have := Fintype.ofFinite C
  have h1 {g : C → K} : g ∈ (⊥ : Ideal (C → K)).jacobson ↔ ∀ c, g c ∈ maximalIdeal K := by
    simp only [← jacobson_eq_maximalIdeal (⊥ : Ideal K) bot_ne_top, Ideal.mem_jacobson_bot,
      Pi.isUnit_iff]
    exact ⟨fun h c y => by simpa using h (fun _ => y) c, fun h y c => h c (y c)⟩
  refine ⟨fun h c => ?_, fun h => ?_⟩
  · have h2 : (⊥ : Ideal (C → K)).jacobson ≤
        (maximalIdeal K).comap (Pi.evalRingHom (fun _ => K) c) := fun g hg => h1.1 hg c
    exact Ideal.le_comap_pow _ n (Ideal.pow_right_mono h2 n h)
  · have h2 (n : ℕ) (c : C) : ∀ z ∈ maximalIdeal K ^ n,
        Pi.single c z ∈ (⊥ : Ideal (C → K)).jacobson ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro z hz
        rw [pow_succ] at hz
        induction hz using Submodule.mul_induction_on' with
        | mem_mul_mem a ha b hb =>
          rw [Pi.single_mul, pow_succ]
          refine Ideal.mul_mem_mul (ih a ha) (h1.2 fun d => ?_)
          obtain rfl | hd := eq_or_ne d c
          · simpa using hb
          · simp [hd]
        | add a _ b _ ha hb => rw [Pi.single_add]; exact add_mem ha hb
    rw [← Finset.univ_sum_single g]
    exact sum_mem fun c _ => h2 n c _ (h c)

variable {A k B X : Type*} [CommRing A] [CommRing k] [IsLocalRing k] [CommRing B] [CommRing X]
  [Algebra A k] [Algebra A B] [Algebra A X] [Algebra k X] [IsScalarTower A k X]

/-- **Tensor products of étale neighbourhoods.** Let `B` be finite over `A`, let `k` be a noetherian
local ring over `A` and `X` a finite algebra over `k` with a map from `B`. If `A → k` and `B → X`
are isomorphisms on the completions, and the points of `X` are all the points of `B` over the
point of `k`, then `X` is the tensor product of `k` and `B`. -/
theorem bijective_lift_of_forall_exists [IsNoetherianRing k] [Module.Finite A B]
    [Module.Finite k X] (i : B →ₐ[A] X)
    (hk : ∀ n (y : k), ∃ a : A, y - algebraMap A k a ∈ maximalIdeal k ^ n)
    (hi : ∀ n (x : X), ∃ f : B, x - i f ∈ (⊥ : Ideal X).jacobson ^ n)
    (hker : ∀ n f, i f ∈ (⊥ : Ideal X).jacobson ^ n → f ∈ ((⊥ : Ideal X).jacobson.comap i) ^ n)
    (hpts : ∀ P : Ideal B, P.IsPrime →
      (maximalIdeal k).comap (algebraMap A k) ≤ P.comap (algebraMap A B) →
        (⊥ : Ideal X).jacobson.comap i ≤ P) :
    Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId k X) i fun _ _ => .all _ _) := by
  set T := Algebra.TensorProduct.lift (Algebra.ofId k X) i fun _ _ => .all _ _
  have hT (y f) : T (y ⊗ₜ f) = algebraMap k X y * i f := rfl
  constructor
  · obtain ⟨m, hm⟩ := exists_jacobson_pow_le_map k (k ⊗[A] B)
    -- the radical
    have hrad : ((⊥ : Ideal X).jacobson.comap i).map
        (Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B) ≤
          (⊥ : Ideal (k ⊗[A] B)).jacobson := by
      refine le_sInf fun 𝔐 h𝔐 => Ideal.map_le_iff_le_comap.2 (hpts _ (h𝔐.2.isPrime.comap _) ?_)
      intro a ha
      have h1 := (map_maximalIdeal_le_jacobson k (k ⊗[A] B)).trans (sInf_le h𝔐)
        (Ideal.mem_map_of_mem _ ha)
      rwa [← IsScalarTower.algebraMap_apply, ← AlgHom.commutes
        (Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B)] at h1
    -- every element is congruent to a member of `B`
    have happrox (n : ℕ) (d : k ⊗[A] B) : ∃ f : B,
        d - 1 ⊗ₜ f ∈ (maximalIdeal k ^ n).map (algebraMap k (k ⊗[A] B)) := by
      induction d using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul y f =>
        obtain ⟨a, ha⟩ := hk n y
        refine ⟨a • f, ?_⟩
        rw [← TensorProduct.smul_tmul, ← TensorProduct.sub_tmul, Algebra.smul_def, mul_one]
        have h1 : (y - algebraMap A k a) ⊗ₜ[A] f =
            algebraMap k (k ⊗[A] B) (y - algebraMap A k a) * 1 ⊗ₜ f := by simp
        exact h1 ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
      | add d d' hd hd' =>
        obtain ⟨f, hf⟩ := hd
        obtain ⟨f', hf'⟩ := hd'
        exact ⟨f + f', by rw [TensorProduct.tmul_add, add_sub_add_comm]; exact add_mem hf hf'⟩
    refine (injective_iff_map_eq_zero T).2 fun d hd => ?_
    suffices d ∈ (⨅ n, maximalIdeal k ^ n • ⊤ : Submodule k (k ⊗[A] B)) by
      rwa [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal k).ne_top] at this
    refine (Submodule.mem_iInf _).2 fun n => ?_
    obtain ⟨f, hf⟩ := happrox (m * n + n) d
    have h1 : i f ∈ (⊥ : Ideal X).jacobson ^ (m * n + n) := by
      have h2 : (maximalIdeal k ^ (m * n + n)).map (algebraMap k (k ⊗[A] B)) ≤
          ((⊥ : Ideal X).jacobson ^ (m * n + n)).comap T := by
        refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
        rw [Ideal.mem_comap, Ideal.mem_comap, T.commutes]
        refine Ideal.pow_right_mono (map_maximalIdeal_le_jacobson k X) _ ?_
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hy
      have := h2 hf
      rwa [Ideal.mem_comap, map_sub, hd, hT, map_one, one_mul, zero_sub, neg_mem_iff] at this
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← sub_add_cancel d (1 ⊗ₜ f)]
    refine add_mem (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_add_left n _)) hf) ?_
    have h4 : (1 : k) ⊗ₜ[A] f ∈ (⊥ : Ideal (k ⊗[A] B)).jacobson ^ (m * n + n) :=
      Ideal.pow_right_mono hrad _ (by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight : B →ₐ[A] k ⊗[A] B)
          (hker _ f h1))
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono hm n ?_
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (Nat.le_add_right _ _) h4
  · rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson ⊥) fun x _ => ?_
    obtain ⟨n, hn⟩ := exists_jacobson_pow_le_map k X
    obtain ⟨f, hf⟩ := hi n x
    rw [← sub_add_cancel x (T (1 ⊗ₜ f)), add_comm]
    refine Submodule.add_mem_sup ⟨1 ⊗ₜ f, rfl⟩ ?_
    rw [Ideal.smul_top_eq_map]
    exact hn (by simpa [hT] using hf)

omit [IsLocalRing k] in
/-- **Pushouts of invariants.** Let `X` be the tensor product of `k` and `B` over `A`, and let `P`
be a direct summand of `B` by an averaging operator that extends to `X`. Then the part `E` of `X`
that the average fixes is the pushout of `k` and `P`. -/
theorem exists_ringHom_of_average {P Z : Type*} [CommRing P] [Algebra A P] [CommRing Z]
    {i : B →ₐ[A] X}
    (hT : Function.Bijective (Algebra.TensorProduct.lift (Algebra.ofId k X) i fun _ _ => .all _ _))
    (ι : P →ₐ[A] B) (ρ : B →ₗ[A] P) (hρ : ∀ p, ρ (ι p) = p) (R : X →ₗ[k] X)
    (hR : ∀ b, R (i b) = i (ι (ρ b))) (E : Subring X) (hE : ∀ e ∈ E, R e = e)
    (hkE : ∀ y, algebraMap k X y ∈ E) (hPE : ∀ p, i (ι p) ∈ E) (κ : k →+* Z) (h : P →+* Z)
    (hκ : ∀ a, κ (algebraMap A k a) = h (algebraMap A P a)) :
    ∃! g : E →+* Z, (∀ y, g ⟨_, hkE y⟩ = κ y) ∧ ∀ p, g ⟨_, hPE p⟩ = h p := by
  let T : k ⊗[A] P →ₐ[k] X :=
    Algebra.TensorProduct.lift (Algebra.ofId k X) (i.comp ι) fun _ _ => .all _ _
  have hT' (d : k ⊗[A] P) : T d = Algebra.TensorProduct.lift (Algebra.ofId k X) i
      (fun _ _ => .all _ _) (ι.toLinearMap.lTensor k d) := by
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul y f => rfl
    | add d d' hd hd' => rw [map_add, map_add, map_add, hd, hd']
  have hinj : Function.Injective T := by
    have h1 : Function.LeftInverse (ρ.lTensor k) (ι.toLinearMap.lTensor k) := fun d => by
      rw [← LinearMap.lTensor_comp_apply, show ρ ∘ₗ ι.toLinearMap = LinearMap.id from
        LinearMap.ext hρ, LinearMap.lTensor_id_apply]
    exact fun d d' hd => h1.injective (hT.1 (by rwa [hT', hT'] at hd))
  have hmem (d : k ⊗[A] P) : T d ∈ E := by
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul y f => exact E.mul_mem (hkE y) (hPE f)
    | add d d' hd hd' => exact map_add T d d' ▸ E.add_mem hd hd'
  have hsurj (e : E) : ∃ d, T d = e := by
    obtain ⟨d, hd⟩ := hT.2 e
    refine ⟨ρ.lTensor k d, ?_⟩
    rw [← hE e e.2, ← hd]
    clear hd
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul y b =>
      change algebraMap k X y * i (ι (ρ b)) = R (algebraMap k X y * i b)
      rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul, hR]
    | add d d' hd hd' => rw [map_add, map_add, map_add, map_add, hd, hd']
  let e : k ⊗[A] P ≃+* E := RingEquiv.ofBijective ((T : k ⊗[A] P →+* X).codRestrict E hmem)
    ⟨fun d d' hd => hinj (congrArg Subtype.val hd), fun e => (hsurj e).imp fun _ => Subtype.ext⟩
  let _ : Algebra k Z := κ.toAlgebra
  let _ : Algebra A Z := (κ.comp (algebraMap A k)).toAlgebra
  have : IsScalarTower A k Z := .of_algebraMap_eq fun _ => rfl
  let hA : P →ₐ[A] Z := { h with commutes' := fun a => (hκ a).symm }
  let L : k ⊗[A] P →ₐ[k] Z := Algebra.TensorProduct.lift (Algebra.ofId k Z) hA fun _ _ => .all _ _
  have hL (y f) : L (y ⊗ₜ f) = κ y * h f := rfl
  have he (y f) : e (y ⊗ₜ f) = ⟨_, hkE y⟩ * ⟨_, hPE f⟩ := rfl
  refine ⟨(L : k ⊗[A] P →+* Z).comp e.symm, ⟨fun y => ?_, fun f => ?_⟩, fun g hg => ?_⟩
  · have h1 : e (y ⊗ₜ 1) = ⟨_, hkE y⟩ := Subtype.ext (by simp [he])
    rw [← h1]
    simp [hL]
  · have h1 : e (1 ⊗ₜ f) = ⟨_, hPE f⟩ := Subtype.ext (by simp [he])
    rw [← h1]
    simp [hL]
  · refine RingHom.ext fun x => ?_
    obtain ⟨d, rfl⟩ := e.surjective x
    change g (e d) = L (e.symm (e d))
    rw [e.symm_apply_apply]
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul y f => rw [he, hL, ← hg.1, ← hg.2, map_mul]
    | add d d' hd hd' => rw [map_add, map_add, map_add, hd, hd']

end StatementNotions.GenusOne
