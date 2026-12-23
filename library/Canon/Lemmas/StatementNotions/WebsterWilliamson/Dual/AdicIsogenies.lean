import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.AdicPairings

/-!
# Isogenies of nearly adic systems

A nearly adic system of modules over a domain `O` is isogenous to a sum of copies of the system of
the quotients `O / ℓ ^ n`.

## Main results

* `WebsterWilliamson.IsNearlyAdic.exists_isogeny`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

variable {O : Type} [CommRing O] {ℓ : ℕ} {N : ℕᵒᵖ ⥤ ModuleCat.{0} O}

/-- An element of the limit of a nearly adic system gives a map from the system of the quotients of
the ring, up to a factor. -/
theorem exists_quotientsHom {c : ℕ} (hc : IsAdicUpTo (ℓ : O) c fun m ↦ (limit.π N (op m)).hom)
    (y : (limit N : ModuleCat O)) : ∃ g : adicQuotients ℓ O ⟶ N, ∀ (n : ℕᵒᵖ) (r : O),
      g.app n (adicMk ℓ n r) = r • (ℓ : O) ^ c • limit.π N n y := by
  have h (n : ℕᵒᵖ) : Ideal.span {(ℓ : O)} ^ n.unop ≤ LinearMap.ker
      (LinearMap.toSpanSingleton O (N.obj n) ((ℓ : O) ^ c • limit.π N n y)) := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    refine (smul_smul ((ℓ : O) ^ n.unop) ((ℓ : O) ^ c) (limit.π N n y)).trans ?_
    rw [← pow_add]
    exact ((hc n.unop).1 _).1
  refine ⟨{ app n := ModuleCat.ofHom (Submodule.liftQ _ _ (h n)), naturality m n i := ?_ },
    fun n r ↦ rfl⟩
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext_ring ?_))
  change (1 : O) • (ℓ : O) ^ c • limit.π N n y = N.map i ((1 : O) • (ℓ : O) ^ c • limit.π N m y)
  rw [one_smul, one_smul]
  exact (congrArg ((ℓ : O) ^ c • ·) congr($(limit.w N i) y)).symm.trans
    (map_smul (N.map i).hom _ _).symm

/-- A nearly adic system is isogenous to a sum of copies of the system of the quotients of the ring.
-/
theorem IsNearlyAdic.exists_isogeny [IsDomain O] (hℓ : (ℓ : O) ≠ 0) (hN : IsNearlyAdic (ℓ : O) N) :
    ∃ (s : Finset (limit N : ModuleCat O)) (α : s → (N ⟶ adicQuotients ℓ O))
      (β : s → (adicQuotients ℓ O ⟶ N)) (a : O), a ≠ 0 ∧ ∑ i, α i ≫ β i = a • 𝟙 N := by
  have := hN.finite_limit
  obtain ⟨c, hc⟩ := hN.exists_isAdicUpTo
  obtain ⟨s, f, d, hd, hf⟩ := exists_dualBasis O (limit N : ModuleCat O)
  choose α hα using fun i ↦ exists_systemHom hc (f i)
  choose β hβ using fun i : s ↦ exists_quotientsHom hc i.1
  refine ⟨s, α, β, (ℓ : O) ^ c * ((ℓ : O) ^ c * ((ℓ : O) ^ c * d)), by simp [hd, hℓ],
    NatTrans.ext (funext fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))⟩
  obtain ⟨y, hy⟩ := ((hc n.unop).1 x).2
  let v : (N ⟶ N) →+ N.obj n :=
    { toFun φ := φ.app n x
      map_zero' := rfl
      map_add' _ _ := rfl }
  have h₁ (i : s) : v (α i ≫ β i) = (ℓ : O) ^ c • (ℓ : O) ^ c • limit.π N n (f i y • i.1) := by
    refine (congrArg ((β i).app n) (hα i n x y hy)).trans ((hβ i n _).trans ?_)
    rw [map_smul, mul_smul, smul_comm (f i y)]
  have h₂ : ∑ i, limit.π N n (f i y • i.1) = d • (ℓ : O) ^ c • x := by
    rw [← map_sum, ← hf, map_smul, hy]
  refine (map_sum v _ _).trans ((Finset.sum_congr rfl fun i _ ↦ h₁ i).trans ?_)
  rw [← Finset.smul_sum, ← Finset.smul_sum, h₂, smul_comm d]
  simp only [← mul_smul]
  rfl

end WebsterWilliamson
