import Canon.Lemmas.Subfactor.FixedPoint.Galois
import Canon.Lemmas.Subfactor.SubfactorFactor
import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Subfactor.Extremal

/-!
# Index and irreducibility of fixed point inclusions of outer actions

For an outer action of a finite group `G` on a factor `R` of type II₁ with fixed point algebras
`P` of `G` and `Q` of a subgroup `S`, only the scalars of `R` commute with `P`, both algebras
are factors of type II₁, the inclusion `P ≤ Q` is irreducible and its index is `[G : S]`.

## Main results

* `Subfactor.IsFixedPointAlgebra.eq_smul_one_of_commutes`
* `Subfactor.IsFixedPointAlgebra.jonesIndex_eq_index`
* `Subfactor.IsFixedPointAlgebra.isIIOneFactor`
* `Subfactor.IsFixedPointAlgebra.isIrreducible`
-/

universe u v

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P Q : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- The sum over the group of the images of an element is fixed by the group. -/
theorem apply_sum_orbit [Fintype G] (α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra))
    (h : G) (x : R.toStarSubalgebra) : α h (∑ g, α g x) = ∑ g, α g x := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => (action_mul_apply α h g x).symm

/-- The sum over the group of the images of an element lies in the fixed point algebra. -/
theorem IsFixedPointAlgebra.sum_orbit_mem [Fintype G]
    (hP : IsFixedPointAlgebra R α Set.univ P) (x : R.toStarSubalgebra) :
    ((∑ g, α g x : R.toStarSubalgebra) : H →L[ℂ] H) ∈ P :=
  (hP.2 _).2 fun h _ => apply_sum_orbit α h x

/-- The fixed points of the whole group lie in those of every set of elements. -/
theorem IsFixedPointAlgebra.le_of_univ {S : Set G} (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α S Q) : P ≤ Q :=
  fun x hx => (hQ.2 ⟨x, hP.1 hx⟩).2 fun g _ => (hP.2 ⟨x, hP.1 hx⟩).1 hx g trivial

/-- **The relative commutant of the fixed points of an outer action of a finite group is
trivial.** -/
theorem IsFixedPointAlgebra.eq_smul_one_of_commutes [Finite G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P) {x : H →L[ℂ] H}
    (hx : x ∈ R) (hxP : x ∈ P.commutant) : ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨n, a, b, hab⟩ := hα.exists_galoisBasis hR
  let x' : R.toStarSubalgebra := ⟨x, hx⟩
  have hcomm : ∀ y : R.toStarSubalgebra, x' * ∑ g, α g y = (∑ g, α g y) * x' := fun y =>
    Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hxP _ (hP.sum_orbit_mem y)).symm
  let c : G → R.toStarSubalgebra := fun g => ∑ i, α g (a i) * x' * b i
  have h1 : ∀ y, x' * y = ∑ g, α g y * c g := fun y => by
    have h2 : ∑ g, α g y * c g = ∑ i, (∑ g, α g (y * a i)) * x' * b i := by
      simp only [c, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
      exact Finset.sum_comm
    have h3 : ∀ i, (∑ g, α g (y * a i)) * x' * b i =
        ∑ g, x' * (α g y * (α g (a i) * b i)) := fun i => by
      rw [← hcomm]
      simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
    rw [h2, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_comm,
      Finset.sum_eq_single (1 : G)]
    · rw [← Finset.mul_sum, ← Finset.mul_sum, hab 1, if_pos rfl, mul_one, action_one_apply]
    · intro g _ hg
      simp [← Finset.mul_sum, hab, hg]
    · simp
  have h4 : ∀ z g, α g z * c g = c g * z := fun z g => sub_eq_zero.1 <|
    hα.eq_zero_of_forall_sum_apply_mul hR (fun g => α g z * c g - c g * z) (fun y => by
      have h5 : ∑ g, α g y * (α g z * c g) = x' * (y * z) := by
        rw [h1 (y * z)]
        exact Finset.sum_congr rfl fun g _ => by rw [map_mul, mul_assoc]
      have h6 : ∑ g, α g y * (c g * z) = x' * (y * z) := by
        simp only [← mul_assoc, ← Finset.sum_mul]
        rw [← h1 y]
      simp only [mul_sub, Finset.sum_sub_distrib, h5, h6, sub_self]) g
  have hc0 : ∀ g, g ≠ 1 → c g = 0 := fun g hg =>
    hα.eq_zero_of_intertwines hR.1 (Ne.symm hg) _ fun y => by
      rw [action_one_apply]
      exact (h4 y g).symm
  obtain ⟨s, hs⟩ := hR.1 (c 1 : R.toStarSubalgebra) (c 1).2
    (VonNeumannAlgebra.mem_commutant_iff.2 fun z hz => by
      have h := h4 ⟨z, hz⟩ 1
      rw [action_one_apply] at h
      exact congrArg Subtype.val h)
  refine ⟨s, ?_⟩
  have h := h1 1
  rw [mul_one, Finset.sum_eq_single (1 : G) (fun g _ hg => by rw [hc0 g hg, mul_zero])
    (by simp), action_one_apply, one_mul] at h
  exact (congrArg Subtype.val h).trans hs

/-- The fixed points of a set of elements of a finite group acting by an outer action form a
factor. -/
theorem IsFixedPointAlgebra.isFactorB [Finite G] {S : Set G} (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α S Q) : Q.IsFactorB := fun _ hz hz' =>
  hP.eq_smul_one_of_commutes hα hR (hQ.1 hz) (VonNeumannAlgebra.mem_commutant_iff.2 fun n hn =>
    VonNeumannAlgebra.mem_commutant_iff.1 hz' n (hP.le_of_univ hQ hn))

/-- The inclusion of the fixed points of the group in those of any set of elements is
irreducible. -/
theorem IsFixedPointAlgebra.isIrreducible [Finite G] {S : Set G} (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α S Q) : IsIrreducible P Q :=
  ⟨hP.le_of_univ hQ, fun _ hx hx' => hP.eq_smul_one_of_commutes hα hR (hQ.1 hx) hx'⟩

/-- **The index of the fixed points of a group in those of a subgroup is the index of the
subgroup.** -/
theorem IsFixedPointAlgebra.jonesIndex_eq_index [Finite G] {S : Subgroup G}
    (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    VonNeumannAlgebra.jonesIndex P Q = S.index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨τ, hτ⟩ := hR.2.2
  obtain ⟨n, a, b, haS, hbS, hab⟩ := hα.exists_galoisBasis_subgroup hR S
  have hcS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let k : ℂ := (Fintype.card S : ℂ)⁻¹
  let φ : Fin n → (H →L[ℂ] H) → H →L[ℂ] H := fun i x =>
    if hx : x ∈ R then
      ((k • ∑ g, α g ((⟨x, hx⟩ : R.toStarSubalgebra) * a i) : R.toStarSubalgebra) : H →L[ℂ] H)
    else 0
  have hφ : ∀ i (x : R.toStarSubalgebra), φ i x =
      ((k • ∑ g, α g (x * a i) : R.toStarSubalgebra) : H →L[ℂ] H) := fun i x => dif_pos x.2
  have hφP : ∀ i (x : R.toStarSubalgebra), φ i x ∈ P := fun i x => by
    rw [hφ]
    exact (hP.2 _).2 fun h _ => by rw [map_smul, apply_sum_orbit]
  have hdual : VonNeumannAlgebra.IsDualBasis P Q (fun i => (b i : H →L[ℂ] H)) φ := by
    refine ⟨fun i => (hQ.2 _).2 fun s hs => hbS s hs i, fun i x hx => hφP i ⟨x, hQ.1 hx⟩,
      fun i x hx y hy => ?_, fun i p hp x hx => ?_, fun x hx => ?_⟩
    · show φ i ((⟨x, hQ.1 hx⟩ + ⟨y, hQ.1 hy⟩ : R.toStarSubalgebra) : H →L[ℂ] H) =
        φ i (⟨x, hQ.1 hx⟩ : R.toStarSubalgebra) + φ i (⟨y, hQ.1 hy⟩ : R.toStarSubalgebra)
      rw [hφ, hφ, hφ]
      simp only [add_mul, map_add, Finset.sum_add_distrib, smul_add]
      rfl
    · have hfix : ∀ g, α g ⟨p, hP.1 hp⟩ = ⟨p, hP.1 hp⟩ := fun g =>
        (hP.2 ⟨p, hP.1 hp⟩).1 hp g trivial
      show φ i ((⟨p, hP.1 hp⟩ * ⟨x, hQ.1 hx⟩ : R.toStarSubalgebra) : H →L[ℂ] H) =
        p * φ i (⟨x, hQ.1 hx⟩ : R.toStarSubalgebra)
      rw [hφ, hφ]
      simp only [mul_assoc, map_mul, hfix, ← Finset.mul_sum, ← mul_smul_comm]
      rfl
    · let x' : R.toStarSubalgebra := ⟨x, hQ.1 hx⟩
      have hxS : ∀ g ∈ S, α g x' = x' := fun g hg => (hQ.2 x').1 hx g hg
      have h2 : ∑ i, (k • ∑ g, α g (x' * a i)) * b i = x' := by
        simp only [smul_mul_assoc, Finset.sum_mul, map_mul, mul_assoc, ← Finset.smul_sum]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hab]
        have h3 : ∀ g, α g x' * (if g ∈ S then (1 : R.toStarSubalgebra) else 0) =
            if g ∈ S then x' else 0 := fun g => by
          split_ifs with hg
          · rw [mul_one, hxS g hg]
          · rw [mul_zero]
        rw [Finset.sum_congr rfl fun g _ => h3 g, ← Finset.sum_filter, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Fintype.card_subtype]
        rw [inv_mul_cancel₀ hcS, one_smul]
      have h4 : ∀ i, φ i x * (b i : H →L[ℂ] H) =
          (((k • ∑ g, α g (x' * a i)) * b i : R.toStarSubalgebra) : H →L[ℂ] H) := fun i => by
        rw [show φ i x = φ i x' from rfl, hφ]; rfl
      rw [Finset.sum_congr rfl fun i _ => h4 i, ← AddSubmonoidClass.coe_finsetSum, h2]
  have hfac : P.IsFactorB := hP.isFactorB hα hR hP
  have hτP : P.IsTrace τ := hτ.of_le hP.1
  have hrank : ∀ τ', P.IsTrace τ' →
      ∑ i, τ' (φ i (b i)) = (((S.index : ℕ) : ℝ) : ℂ) := fun τ' hτ' => by
    rw [Finset.sum_congr rfl fun i _ => hτP.eq_of_isFactor hfac hτ' (hφP i (b i))]
    have hsum : ∀ i, τ (φ i (b i)) = k * ∑ g, τ ((α g (a i * b i) : R.toStarSubalgebra)) :=
      fun i => by
        rw [hφ]
        show τ (k • ((∑ g, α g (b i * a i) : R.toStarSubalgebra) : H →L[ℂ] H)) = _
        rw [AddSubmonoidClass.coe_finsetSum,
          hτ.map_smul k (sum_mem fun g _ => (α g (b i * a i)).2),
          hτ.map_sum _ _ fun g _ => (α g (b i * a i)).2]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [map_mul]
        exact hτ.mul_comm (α g (b i)).2 (α g (a i)).2
    rw [Finset.sum_congr rfl fun i _ => hsum i, ← Finset.mul_sum, Finset.sum_comm]
    have hg : ∀ g, ∑ i, τ ((α g (a i * b i) : R.toStarSubalgebra)) = 1 := fun g => by
      rw [← hτ.map_sum _ _ fun i _ => (α g (a i * b i)).2,
        ← AddSubmonoidClass.coe_finsetSum, ← map_sum]
      have h1 := hab 1
      simp only [action_one_apply, if_pos S.one_mem] at h1
      rw [h1, map_one]
      exact hτ.map_one
    rw [Finset.sum_congr rfl fun g _ => hg g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Nat.card_eq_fintype_card, ← S.card_mul_index, Nat.card_eq_fintype_card,
      Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hcS, one_mul, Complex.ofReal_natCast]
  rw [VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis (hP.le_of_univ hQ) ⟨τ, hτP⟩ hdual
    ((S.index : ℕ) : ℝ) hrank, ENNReal.ofReal_natCast]

/-- The fixed points of a finite group acting by an outer action form a factor of type II₁. -/
theorem IsFixedPointAlgebra.isIIOneFactor_univ [Finite G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P) : P.IsIIOneFactor := by
  refine .of_jonesIndex_ne_top (hP.isFactorB hα hR hP) hR hP.1 ?_
  have hbot : IsFixedPointAlgebra R α ((⊥ : Subgroup G) : Set G) R :=
    ⟨le_rfl, fun x => ⟨fun _ g hg => by
      rw [Subgroup.mem_bot.1 hg]; exact action_one_apply α x, fun _ => x.2⟩⟩
  rw [hP.jonesIndex_eq_index hα hR hbot]
  exact ENNReal.natCast_ne_top _

/-- The fixed points of any set of elements of a finite group acting by an outer action form a
factor of type II₁. -/
theorem IsFixedPointAlgebra.isIIOneFactor [Finite G] {S : Set G} (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α S Q) : Q.IsIIOneFactor := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  refine ⟨hP.isFactorB hα hR hQ, fun hfin => (hP.isIIOneFactor_univ hα hR).2.1 ?_,
    τ, hτ.of_le hQ.1⟩
  exact Module.Finite.of_injective
    (Submodule.inclusion (p := P.toStarSubalgebra.toSubalgebra.toSubmodule)
      (p' := Q.toStarSubalgebra.toSubalgebra.toSubmodule) (fun x hx => hP.le_of_univ hQ hx))
    (Submodule.inclusion_injective _)

end Subfactor
