/-
The small quantum group is factorizable when the weights of the transparent objects are in `ℓ Λ`.
-/
import Canon.Lemmas.Hopf.FactorizableGenerators
import Canon.Lemmas.ShortProofs.CharacterVariety.MugerLattice
import Canon.Lemmas.StatementNotions.SmallHopf.LargeCyclic
import Canon.Lemmas.StatementNotions.SmallHopf.MultipleWeight
import Canon.Lemmas.StatementNotions.SmallHopf.TransparentWeights

/-!
# Factorizability of the small quantum group

Let the order `ℓ` of `q` be allowed.  At most one element `R` of the square of the small quantum group
acts on the objects of finite rank as their R-matrices, and there is one if `q^B` is trivial between
`ℓ Λ` and `Λ`.  It is factorizable, that is, the map `f ↦ (id ⊗ f)(R₂₁ R)` from the linear forms on
the small quantum group to the small quantum group is bijective, if and only if the lattice `X^M` of
the weights of the transparent objects is `ℓ Λ`.

If it is, then all elements `K_μ` are images of coefficients of highest weight vectors.  As `R₂₁ R`
commutes with the coproducts of `E_i` and `F_i`, the images generate these elements, too.

## Main results

* `Supplements.SmallHopf.existsUnique_forall_map_eq_rMatrix`: the element `R`.
* `Supplements.SmallHopf.isFactorizable_iff`: factorizability through `X^M`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs Checks.TwistValue StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace Supplements.SmallHopf

section

variable {k H : Type*} [CommRing k] [Ring H] [Algebra k H] (X : H ⊗[k] H) (a b : H)
  (g : Module.Dual k H)

private theorem contractSnd_mul_tmul : Hopf.contractSnd k (X * (a ⊗ₜ[k] b)) g =
    Hopf.contractSnd k X (g ∘ₗ LinearMap.mulRight k b) * a := by
  induction X with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => simp

private theorem contractSnd_tmul_mul : Hopf.contractSnd k ((a ⊗ₜ[k] b) * X) g =
    a * Hopf.contractSnd k X (g ∘ₗ LinearMap.mulLeft k b) := by
  induction X with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => simp

end

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}

section

variable [hq : Fact (G.IsFrobeniusOrder q)]
  (hX : ∀ x ∈ mugerLattice D, ∃ z : Λ, x = orderOf q • z)
  (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
include hX hR

/-- The character `q ^ μ` of the weights is the inverse of the double braiding with a dominant
weight. -/
private theorem exists_dominant_bicharacter_eq (μ : Λ →+ ℤ) : ∃ y : Λ, (∀ i, 0 ≤ G.coroot i y) ∧
    ∀ x, (D.bicharacter x y * D.bicharacter y x)⁻¹ = q ^ μ x := by
  have hr := bicharacter_nsmul_left_of_forall_map_eq hR
  have hℓ : 0 < orderOf q := Nat.zero_lt_one.trans hq.1.one_lt
  obtain ⟨y, hy⟩ := exists_doubleBraiding_eq hr hX hℓ.ne'
    (c := (zpowersHom ℂˣ q).comp (AddMonoidHom.toMultiplicative (-μ))) fun x => by
      change (q ^ (-μ) x.toAdd) ^ orderOf q = 1
      rw [← zpow_natCast, zpow_comm, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hb := isBraidingForm_bicharacter D
  obtain ⟨z, hz⟩ := exists_dominant_add_nsmul G hℓ y
  refine ⟨y + orderOf q • z, hz, fun x => ?_⟩
  rw [hb.add_left, hb.add_right, mul_mul_mul_comm, hy, mul_comm (D.bicharacter x (_ • _)),
    (mem_mugerLattice_iff_doubleBraiding _).1 (nsmul_mem_mugerLattice hr z) x, mul_one]
  exact (zpow_neg _ _).symm.trans (congrArg (q ^ ·) (neg_neg (μ x)))

/-- The `K_μ` are contractions of the monodromy. -/
private theorem exists_contractSnd_eq_K (μ : Λ →+ ℤ) : ∃ g : Module.Dual ℂ (SmallHopf G q),
    Hopf.contractSnd ℂ (TensorProduct.comm ℂ _ _ R * R) g = K G q μ ∧
      ∀ ν, ∃ c : ℂ, c ≠ 0 ∧ g ∘ₗ LinearMap.mulRight ℂ (K G q ν) = c • g ∧
        g ∘ₗ LinearMap.mulLeft ℂ (K G q ν) = c • g := by
  obtain ⟨y, hy, hyμ⟩ := exists_dominant_bicharacter_eq hX hR μ
  obtain ⟨L, w, hw0, hw, hE, -⟩ := exists_irreducible q hy
  obtain ⟨f₀, hf₀⟩ := Module.Projective.exists_dual_eq_one ℂ hw0
  let f : Module.Dual ℂ L.obj.V := f₀ ∘ₗ L.obj.proj y
  have hf (z : Λ) (hz : z ≠ y) (u : L.obj.V) (hu : u ∈ L.obj.weight z) : f u = 0 :=
    (congrArg f₀ (L.obj.proj_of_mem_of_ne hu hz)).trans (map_zero _)
  have hf1 : f w = 1 := (congrArg f₀ (L.obj.proj_of_mem hw)).trans hf₀
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  refine ⟨f ∘ₗ LinearMap.applyₗ w ∘ₗ (rep L).toLinearMap, hP (P.obj.linearMap_ext fun x v hv => ?_),
    fun ν => ⟨(q ^ ν y : ℂˣ), Units.ne_zero _, LinearMap.ext fun h => ?_,
      LinearMap.ext fun h => ?_⟩⟩
  · rw [rep_contractSnd_monodromy hR P L hv hw hE hf hf1, hyμ]
    exact (P.obj.K_apply μ x v hv).symm
  · have h1 : rep L (h * K G q ν) w = ((q ^ ν y : ℂˣ) : ℂ) • rep L h w := by
      rw [map_mul, Module.End.mul_apply, ← map_smul]
      exact congrArg _ (L.obj.K_apply ν y w hw)
    exact (congrArg f h1).trans (map_smul _ _ _)
  · have h1 : f ∘ₗ rep L (K G q ν) = ((q ^ ν y : ℂˣ) : ℂ) • f := by
      refine L.obj.linearMap_ext fun z u hu => ?_
      refine (congrArg f (L.obj.K_apply ν z u hu)).trans ((map_smul _ _ _).trans ?_)
      by_cases hz : z = y
      · rw [hz]
        rfl
      · rw [LinearMap.smul_apply, hf z hz u hu, smul_zero, smul_zero]
    have h2 : rep L (K G q ν * h) w = rep L (K G q ν) (rep L h w) := by
      rw [map_mul, Module.End.mul_apply]
    exact (congrArg f h2).trans (LinearMap.congr_fun h1 _)

/-- **The small quantum group is factorizable** when the weights of the transparent objects are
multiples of `ℓ`. -/
theorem isFactorizable_of_mugerLattice : Hopf.IsFactorizable ℂ R := by
  have hR' := isUniversalRMatrix hR
  refine hR'.isFactorizable_of_adjoin ?_
  obtain ⟨T, hT⟩ : ∃ T, T = TensorProduct.comm ℂ _ _ R * R := ⟨_, rfl⟩
  have hcomm := hR'.comm_mul_mul_comul
  have hK' := exists_contractSnd_eq_K hX hR
  rw [← hT] at hcomm hK' ⊢
  obtain ⟨A, hA⟩ : ∃ A, A = Algebra.adjoin ℂ (Set.range (Hopf.contractSnd ℂ T)) := ⟨_, rfl⟩
  have hmem (g : Module.Dual ℂ (SmallHopf G q)) : Hopf.contractSnd ℂ T g ∈ A :=
    hA ▸ Algebra.subset_adjoin ⟨g, rfl⟩
  rw [← hA]
  have hK (μ : Λ →+ ℤ) : K G q μ ∈ A := by
    obtain ⟨g, hg, -⟩ := hK' μ
    exact hg ▸ hmem g
  have hq2 : q ^ (2 : ℤ) ≠ 1 := fun h => hq.1.one_lt.ne'
    (Nat.Coprime.eq_one_of_dvd (Nat.coprime_two_right.2 hq.1.odd)
      (orderOf_dvd_of_pow_eq_one (by exact_mod_cast h)))
  have key {x : SmallHopf G q} {μ : Λ →+ ℤ} {z : ℂˣ} (hz : z ≠ 1) {c : ℂ} (hc : c ≠ 0)
      (h : K G q μ * x = (z : ℂ) • (x * K G q μ)) (h' : c • (K G q μ * x - x * K G q μ) ∈ A) :
      x ∈ A := by
    have h1 : (c * (z - 1)) • (x * K G q μ) ∈ A := by
      rwa [mul_smul, sub_smul, one_smul, ← h]
    have h2 : x * K G q μ ∈ A := (Submodule.smul_mem_iff (Subalgebra.toSubmodule A)
      (mul_ne_zero hc (sub_ne_zero.2 fun h => hz (Units.ext h)))).1 h1
    have h3 := A.mul_mem h2 (hK (-μ))
    rwa [mul_assoc, K_mul_K_neg, mul_one] at h3
  refine eq_top_of_generators (fun i => ?_) (fun i => ?_) hK
  · obtain ⟨g, hg, hg'⟩ := hK' (G.coroot i)
    obtain ⟨c, hc, h1, h2⟩ := hg' (G.latticeDatum.root i)
    have h := congrArg (Hopf.contractSnd ℂ · g) (hcomm (E G q i))
    simp only [comul_E, mul_add, add_mul, map_add, LinearMap.add_apply, contractSnd_mul_tmul,
      contractSnd_tmul_mul, h1, h2, map_smul, hg, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm] at h
    refine key hq2 hc ((K_mul_E _ i).trans (by rw [G.coroot_root, G.cartan.cartan_diag])) ?_
    rw [smul_sub, sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _))]
    exact A.sub_mem (hmem _) (hmem _)
  · obtain ⟨g, hg, -⟩ := hK' (G.coroot i)
    have h := congrArg (Hopf.contractSnd ℂ · g) (hcomm (F G q i))
    simp only [comul_F, mul_add, add_mul, map_add, LinearMap.add_apply, contractSnd_mul_tmul,
      contractSnd_tmul_mul, LinearMap.mulLeft_one, LinearMap.mulRight_one, LinearMap.comp_id,
      hg] at h
    refine key (inv_ne_one.2 hq2) one_ne_zero ((K_mul_F _ i).trans
      (by rw [G.coroot_root, G.cartan.cartan_diag, zpow_neg])) ?_
    rw [one_smul, sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _))]
    exact A.sub_mem (A.mul_mem (hK _) (hmem _)) (A.mul_mem (hmem _) (hK _))

end

/-- An element of the square of the small quantum group is determined by its actions on the objects
of finite rank. -/
theorem eq_of_forall_map_eq {R R' : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    (h : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = Module.endTensorEndAlgHom (R := ℂ) (S := ℂ)
        (A := ℂ) (Algebra.TensorProduct.map (rep V) (rep W) R')) : R = R' := by
  refine sub_eq_zero.1 (eq_zero_of_forall_tensor (rep (G := G) (q := q)) (fun a ha => ?_)
    fun V W => by rw [map_sub, map_sub, h, sub_self])
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.2 ha

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The R-matrix of the small quantum group** exists and is unique if `q^B` is trivial between
`ℓ Λ` and `Λ`. -/
theorem existsUnique_forall_map_eq_rMatrix
    (hb : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) :
    ∃! R : SmallHopf G q ⊗[ℂ] SmallHopf G q, ∀ V W : FreeLusztigRep G ℂ q,
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W := by
  obtain ⟨R, hR⟩ := exists_forall_map_eq_rMatrix hb
  exact ⟨R, hR, fun R' hR' => eq_of_forall_map_eq fun V W => (hR' V W).trans (hR V W).symm⟩

/-- **Factorizability of the small quantum group through the lattice `X^M`**: the R-matrix of the
small quantum group is factorizable if and only if all weights of transparent objects are multiples
of `ℓ`. -/
theorem isFactorizable_iff
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) :
    Hopf.IsFactorizable ℂ R ↔ ∀ x ∈ mugerLattice D, ∃ z : Λ, x = orderOf q • z :=
  ⟨fun hF _ hx => exists_eq_nsmul_of_isFactorizable hR hF
    (bicharacter_nsmul_left_of_forall_map_eq hR) ((mem_mugerLattice_iff_doubleBraiding _).1 hx),
    fun hX => isFactorizable_of_mugerLattice hX hR⟩

end Supplements.SmallHopf
