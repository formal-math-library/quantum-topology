import Canon.Lemmas.MainEquivalence.HighestParts.ExchangedVectors

/-!
# Exchanges of the factors for a monoid with a small centre

Let `A` be a bialgebra inside a commutative Hopf algebra without zero divisors, whose comodules are
semisimple and graded by integers such that the invertible central points of the monoid act by
functions of the degree. An exchange of the factors of tensor products of finite-dimensional
comodules is the flip if it is on no simple comodule the flip with a sign.

## Main results

* `SatakeTheory.IsExchange.eq_flip`
-/

open CategoryTheory MonoidalCategory FDComod WithConv
open Multiplicative (ofAdd)
open scoped TensorProduct

noncomputable section

universe u

namespace SatakeTheory

/-- Let `F` and `G` be characters of a monoid of integers. If `F a` and `G b` are trivial and `F b`
and `G a` are inverse to each other, then they are trivial as well. -/
theorem map_eq_one_of_mul_eq_one {R : Type*} [CommMonoid R] {S : AddSubmonoid ℤ}
    {F G : Multiplicative S →* R} {a b : S} (ha : F (ofAdd a) = 1) (hb : G (ofAdd b) = 1)
    (h : F (ofAdd b) * G (ofAdd a) = 1) : F (ofAdd b) = 1 := by
  obtain ⟨g, m, n, hmn, hm, hn⟩ : ∃ g m n : ℕ, m.Coprime n ∧ (a : ℤ).natAbs = m * g ∧
    (b : ℤ).natAbs = n * g := ⟨_, Nat.exists_coprime _ _⟩
  have key : ofAdd a ^ n = ofAdd b ^ m ∨ ofAdd a ^ n * ofAdd b ^ m = 1 := by
    have ha := Int.natAbs_eq (a : ℤ)
    have hb := Int.natAbs_eq (b : ℤ)
    rw [hm] at ha
    rw [hn] at hb
    have h1 : n • (a : ℤ) = m • (b : ℤ) ∨ n • (a : ℤ) + m • (b : ℤ) = 0 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · exact Or.inl (by push_cast; ring)
      · exact Or.inr (by push_cast; ring)
      · exact Or.inr (by push_cast; ring)
      · exact Or.inl (by push_cast; ring)
    exact h1.imp (fun h => congrArg ofAdd (Subtype.ext h : n • a = m • b))
      fun h => congrArg ofAdd (Subtype.ext h : n • a + m • b = 0)
  have h2 : F (ofAdd b) ^ m = 1 ∧ G (ofAdd a) ^ n = 1 := by
    rcases key with e | e
    · have e₁ := congrArg F e
      have e₂ := congrArg G e
      rw [map_pow, map_pow] at e₁ e₂
      rw [← e₁, e₂, ha, hb, one_pow, one_pow]
      exact ⟨rfl, rfl⟩
    · have e₁ := congrArg F e
      have e₂ := congrArg G e
      rw [map_mul, map_pow, map_pow, map_one] at e₁ e₂
      rw [ha, one_pow, one_mul] at e₁
      rw [hb, one_pow, mul_one] at e₂
      exact ⟨e₁, e₂⟩
  refine (pow_eq_one_iff_of_coprime hmn).1 ⟨h2.1, ?_⟩
  have h3 := congrArg (· ^ n) h
  rwa [mul_pow, h2.2, mul_one, one_pow] at h3

end SatakeTheory

namespace FDComod

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
  (ζ : A →ₐc[k] AddMonoidAlgebra k ℤ)

/-- The integers that occur as weights of comodules. -/
def weights : AddSubmonoid ℤ where
  carrier := {n | ∃ N : FDComod k A, weightSpace ζ N n ≠ ⊥}
  zero_mem' := ⟨unitObj k A, (Submodule.ne_bot_iff _).2
    ⟨(1 : k), mem_weightSpace_unitObj ζ 1, one_ne_zero⟩⟩
  add_mem' := by
    rintro m n ⟨M, hM⟩ ⟨N, hN⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hM
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hN
    exact ⟨tensorObj M N, (Submodule.ne_bot_iff _).2 ⟨x ⊗ₜ[k] y,
      tmul_mem_weightSpace_tensorObj ζ hx hy, SatakeTheory.tmul_ne_zero hx0 hy0⟩⟩

variable {ζ}

/-- A point that acts by a function of the weight acts by a character. -/
theorem exists_character {p : A →ₐ[k] k} {f : ℤ → k} (hf : ∀ (N : FDComod k A) (n : ℤ),
    ∀ v ∈ weightSpace ζ N n, act p.toLinearMap N v = f n • v) :
    ∃ F : Multiplicative (weights ζ) →* k, ∀ n, F (ofAdd n) = f n := by
  refine ⟨⟨⟨fun n => f n.toAdd, ?_⟩, ?_⟩, fun _ => rfl⟩
  · have h := hf (unitObj k A) 0 (1 : k) (mem_weightSpace_unitObj ζ 1)
    rw [act_unit] at h
    exact ((mul_one (f 0)).symm.trans h.symm)
  · rintro ⟨m, M, hM⟩ ⟨n, N, hN⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hM
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hN
    have h := hf _ _ _ (tmul_mem_weightSpace_tensorObj ζ hx hy)
    rw [act_tensor, TensorProduct.map_tmul, hf M m x hx, hf N n y hy, TensorProduct.smul_tmul_smul]
      at h
    exact (smul_left_injective k (SatakeTheory.tmul_ne_zero (k := k) hx0 hy0) h).symm

/-- A semisimple comodule is a sum of images of simple comodules. -/
theorem IsActSemisimple.exists_sum_eq_id {N : FDComod k A} (hN : IsActSemisimple N) :
    ∃ (n : ℕ) (S : Fin n → FDComod k A) (g : ∀ j, N ⟶ S j) (f : ∀ j, S j ⟶ N),
      (∀ j, Simple (S j)) ∧ ∀ v : N, ∑ j, Hom.toLinearMap (f j) (Hom.toLinearMap (g j) v) = v := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hN.isSemisimpleObject
  refine ⟨n, S, fun j => e.hom ≫ b.π j, fun j => b.ι j ≫ e.inv, hS, fun v => ?_⟩
  have h : ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = 𝟙 N := by
    have h1 := congrArg (fun x => e.hom ≫ x ≫ e.inv) (Limits.IsBilimit.total hb)
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h1
  have h2 := LinearMap.congr_fun (congrArg Hom.toLinearMap h) v
  rw [toLinearMap_sum, LinearMap.sum_apply] at h2
  exact h2

end FDComod

namespace SatakeTheory.IsExchange

variable {k A H : Type u} [Field k] [IsAlgClosed k] [CommRing A] [Bialgebra k A] [CommRing H]
  [HopfAlgebra k H] [IsDomain H] {i : A →ₐc[k] H} {c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M}
  {ζ : A →ₐc[k] AddMonoidAlgebra k ℤ}

/-- Vectors move past a simple comodule by a character of their weight. -/
theorem exists_character_of_simple (hi : Function.Injective i)
    (hζ : ∀ p : A →ₐ[k] k, (∀ N : FDComod k A, Function.Bijective (act p.toLinearMap N)) →
      (∀ θ : A →ₗ[k] k, Commute (toConv p.toLinearMap) (toConv θ)) →
        ∃ f : ℤ → k, ∀ (N : FDComod k A) (n : ℤ), ∀ v ∈ weightSpace ζ N n,
          act p.toLinearMap N v = f n • v)
    (hc : IsExchange c) (V : FDComod k A) [Simple V] :
    ∃ F : Multiplicative (weights ζ) →* k, ∀ (N : FDComod k A) (n : weights ζ) (v : V),
      ∀ w ∈ weightSpace ζ N n, lin c V N (v ⊗ₜ[k] w) = F (ofAdd n) • w ⊗ₜ[k] v := by
  have : Nontrivial V := Module.finrank_pos_iff.1 (finrank_ne_zero_of_simple V).bot_lt
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨p, hp, hcomm⟩ := exists_algHom_of_simple hi hc V
  obtain ⟨f, hf⟩ := hζ p (fun N => by
    have hinj : Function.Injective (act p.toLinearMap N) :=
      (injective_iff_map_eq_zero _).2 fun n hn => by
        have h := hc.lin_lin V N (v₀ ⊗ₜ[k] n)
        rw [hp, hn, TensorProduct.zero_tmul, map_zero] at h
        by_contra hn0
        exact tmul_ne_zero hv₀ hn0 h.symm
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩) hcomm
  obtain ⟨F, hF⟩ := exists_character hf
  exact ⟨F, fun N n v w hw => by rw [hp, hf N n w hw, hF, TensorProduct.smul_tmul']⟩

/-- **An exchange of the factors is the flip** if the invertible central points of the monoid act by
functions of the weight and the exchange is on no simple comodule the flip with a sign. -/
theorem eq_flip (hi : Function.Injective i) (hA : ∀ M : FDComod k A, IsActSemisimple M)
    (hζ : ∀ p : A →ₐ[k] k, (∀ N : FDComod k A, Function.Bijective (act p.toLinearMap N)) →
      (∀ θ : A →ₗ[k] k, Commute (toConv p.toLinearMap) (toConv θ)) →
        ∃ f : ℤ → k, ∀ (N : FDComod k A) (n : ℤ), ∀ v ∈ weightSpace ζ N n,
          act p.toLinearMap N v = f n • v)
    (hc : IsExchange c) (hs : ∀ (V : FDComod k A) [Simple V], c V V ≠ -FDComod.flip V V)
    (M N : FDComod k A) : c M N = FDComod.flip M N := by
  choose F hF using fun V : {V : FDComod k A // Simple V} =>
    have := V.2
    exists_character_of_simple hi hζ hc V.1
  have hpair (V W : {V : FDComod k A // Simple V}) {a b : weights ζ} {x : V.1} {y : W.1}
      (hx : x ∈ weightSpace ζ V.1 a) (hx0 : x ≠ 0) (hy : y ∈ weightSpace ζ W.1 b) (hy0 : y ≠ 0) :
      F V (ofAdd b) * F W (ofAdd a) = 1 := by
    have h := hc.lin_lin V.1 W.1 (x ⊗ₜ[k] y)
    rw [hF V _ b x y hy, map_smul, hF W _ a y x hx, smul_smul] at h
    exact smul_left_injective k (tmul_ne_zero hx0 hy0) (h.trans (one_smul k _).symm)
  have hself (V : {V : FDComod k A // Simple V}) {a : weights ζ} {x : V.1}
      (hx : x ∈ weightSpace ζ V.1 a) (hx0 : x ≠ 0) : F V (ofAdd a) = 1 := by
    have := V.2
    by_contra h1
    refine hs V.1 (hom_ext (ext_weightSpace ζ fun m n v hv w hw => ?_))
    rw [toLinearMap_neg]
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    let b : weights ζ := ⟨n, V.1, (Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩⟩
    have h2 := (mul_self_eq_one_iff.1 (hpair V V hx hx0 hx hx0)).resolve_left h1
    have h3 := hpair V V hx hx0 (b := b) hw hw0
    rw [h2, mul_neg_one, neg_eq_iff_eq_neg] at h3
    exact (hF V _ b v w hw).trans (by rw [h3, neg_one_smul]; rfl)
  have hone (V : {V : FDComod k A // Simple V}) (b : weights ζ) : F V (ofAdd b) = 1 := by
    have := V.2
    obtain ⟨N, hN⟩ := b.2
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hN
    obtain ⟨n, S, g, f, hS, h⟩ := (hA N).exists_sum_eq_id
    obtain ⟨j, hj⟩ : ∃ j, Hom.toLinearMap (g j) y ≠ 0 := by
      by_contra! h0
      exact hy0 (by rw [← h y]; exact Finset.sum_eq_zero fun j _ => by rw [h0 j, map_zero])
    obtain ⟨a, ha⟩ : ∃ a, weightSpace ζ V.1 a ≠ ⊥ := by
      by_contra! h0
      have h1 := iSup_weightSpace ζ V.1
      rw [iSup_congr h0, iSup_bot] at h1
      have : Nontrivial V.1 := Module.finrank_pos_iff.1 (finrank_ne_zero_of_simple V.1).bot_lt
      exact bot_ne_top h1
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 ha
    have hy' := map_mem_weightSpace ζ (g j) hy
    let a' : weights ζ := ⟨a, V.1, ha⟩
    exact map_eq_one_of_mul_eq_one (hself V (a := a') hx hx0) (hself ⟨S j, hS j⟩ hy' hj)
      (hpair V ⟨S j, hS j⟩ hx hx0 hy' hj)
  have hflip (V : {V : FDComod k A // Simple V}) :
      lin c V.1 N = (TensorProduct.comm k V.1 N).toLinearMap := by
    refine ext_weightSpace ζ fun m n v hv w hw => ?_
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    let b : weights ζ := ⟨n, N, (Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩⟩
    exact (hF V N b v w hw).trans (by rw [hone, one_smul]; rfl)
  obtain ⟨n, S, g, f, hS, h⟩ := (hA M).exists_sum_eq_id
  refine hom_ext (TensorProduct.ext' fun m w => ?_)
  rw [← h m, TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := hc.lin_map (f j) (𝟙 N) (Hom.toLinearMap (g j) m) w
  rw [hflip ⟨S j, hS j⟩] at h1
  exact h1

end SatakeTheory.IsExchange

end
