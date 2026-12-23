/-
The images of the small quantum group in the objects of finite rank of `Rep_q(G)`.
-/
import Canon.QuantumGroup.SmallInvariants
import Canon.Lemmas.QuantumGroup.FrobeniusInvariants
import Canon.Lemmas.QuantumGroup.RestrictedOfRootLattice
import Canon.Lemmas.QuantumGroup.RestrictedSmall
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SmallBasis
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.Hopf.Representation

/-!
# A largest image of the small quantum group

By the triangular decomposition and the PBW monomials with exponents below `ℓ`, the image of the
small quantum group `u_q` in the endomorphisms of an object of finite rank has dimension at most
`(ℓ ^ N) ^ 2 ℓ ^ r`, with `N` the length of the longest word and `r` the rank of the weight
lattice.  So some object of finite rank has the largest image, and an element of `u_q` that acts
by zero on it acts by zero on every object of finite rank.

* `ChainFactorization.SmallImage.exists_finrank_map_smallSubalgebra_le`: the bound.
* `ChainFactorization.SmallImage.exists_faithful_object`: the object with the largest image.
-/

open QuantumGroup

noncomputable section

namespace ChainFactorization.SmallImage

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- If a pair of linear maps has no more rank than its first member, the kernel of the first lies
in that of the second. -/
theorem apply_eq_zero_of_finrank_range_prod_le {K A B : Type*} [AddCommMonoid K] [Module ℂ K]
    [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A] [AddCommGroup B] [Module ℂ B]
    [Module.Finite ℂ B] (f₁ : K →ₗ[ℂ] A) (f₂ : K →ₗ[ℂ] B)
    (h : Module.finrank ℂ (LinearMap.range (f₁.prod f₂)) ≤
      Module.finrank ℂ (LinearMap.range f₁))
    {x : K} (hx : f₁ x = 0) : f₂ x = 0 := by
  let π := (LinearMap.fst ℂ A B).domRestrict (LinearMap.range (f₁.prod f₂))
  have hr : LinearMap.range π = LinearMap.range f₁ := by
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, LinearMap.fst_prod]
  have hk : Module.finrank ℂ (LinearMap.ker π) = 0 := by
    have := LinearMap.finrank_range_add_finrank_ker π
    rw [hr] at this
    omega
  have hz : (⟨(f₁ x, f₂ x), x, rfl⟩ : LinearMap.range (f₁.prod f₂)) ∈ LinearMap.ker π := hx
  rw [Submodule.finrank_eq_zero.1 hk, Submodule.mem_bot] at hz
  exact congrArg Prod.snd (congrArg Subtype.val hz)

/-- The direct sum of two objects of `Rep_q(G)`. -/
def prodObj (V W : LusztigRep G ℂ q) : LusztigRep G ℂ q where
  V := V.V × W.V
  ρ := Hopf.prodRep V.ρ W.ρ
  weight x := (V.weight x).prod (W.weight x)
  iSupIndep_weight := by
    intro x
    rw [Submodule.disjoint_def]
    intro v hv hv'
    have hle : (⨆ (y) (_ : y ≠ x), (V.weight y).prod (W.weight y)) ≤
        (⨆ (y) (_ : y ≠ x), V.weight y).prod (⨆ (y) (_ : y ≠ x), W.weight y) :=
      iSup₂_le fun y hy => Submodule.prod_mono
        (le_iSup₂ (f := fun (y : Λ) (_ : y ≠ x) => V.weight y) y hy)
        (le_iSup₂ (f := fun (y : Λ) (_ : y ≠ x) => W.weight y) y hy)
    exact Prod.ext (Submodule.disjoint_def.1 (V.iSupIndep_weight x) _ hv.1 (hle hv').1)
      (Submodule.disjoint_def.1 (W.iSupIndep_weight x) _ hv.2 (hle hv').2)
  iSup_weight := by
    refine eq_top_iff.2 fun v _ => ?_
    have hV : (⨆ x, V.weight x) ≤
        (⨆ x, (V.weight x).prod (W.weight x)).comap (LinearMap.inl ℂ V.V W.V : V.V →ₗ[ℂ] V.V × W.V) :=
      iSup_le fun x w hw => Submodule.mem_iSup_of_mem x ⟨hw, (W.weight x).zero_mem⟩
    have hW : (⨆ x, W.weight x) ≤
        (⨆ x, (V.weight x).prod (W.weight x)).comap (LinearMap.inr ℂ V.V W.V) :=
      iSup_le fun x w hw => Submodule.mem_iSup_of_mem x ⟨(V.weight x).zero_mem, hw⟩
    rw [V.iSup_weight] at hV
    rw [W.iSup_weight] at hW
    have hv : v = LinearMap.inl ℂ V.V W.V v.1 + LinearMap.inr ℂ V.V W.V v.2 :=
      Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hv]
    exact Submodule.add_mem _ (hV trivial) (hW trivial)
  K_apply μ x v hv := by
    rw [Hopf.prodRep_apply]
    exact Prod.ext (V.K_apply μ x _ hv.1) (W.K_apply μ x _ hv.2)
  kBinomial_apply i c t x v hv := by
    rw [Hopf.prodRep_apply]
    exact Prod.ext (V.kBinomial_apply i c t x _ hv.1) (W.kBinomial_apply i c t x _ hv.2)
  E_mem i r x v hv := by
    rw [Hopf.prodRep_apply]
    exact ⟨V.E_mem i r x _ hv.1, W.E_mem i r x _ hv.2⟩
  F_mem i r x v hv := by
    rw [Hopf.prodRep_apply]
    exact ⟨V.F_mem i r x _ hv.1, W.F_mem i r x _ hv.2⟩
  finite_E i v := ((V.finite_E i v.1).union (W.finite_E i v.2)).subset fun r hr => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    refine hr ?_
    rw [Hopf.prodRep_apply]
    exact Prod.ext h.1 h.2
  finite_F i v := ((V.finite_F i v.1).union (W.finite_F i v.2)).subset fun r hr => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    refine hr ?_
    rw [Hopf.prodRep_apply]
    exact Prod.ext h.1 h.2

/-- The direct sum of two objects of finite rank. -/
abbrev prodFree (V W : FreeLusztigRep G ℂ q) : FreeLusztigRep G ℂ q :=
  ⟨prodObj V.obj W.obj, Module.Finite.prod (R := ℂ) (M := V.obj.V) (N := W.obj.V),
    Module.Free.of_divisionRing ℂ (V.obj.V × W.obj.V)⟩

/-- The subalgebra generated by the `K_μ` is their span. -/
theorem adjoin_K_le_span :
    Subalgebra.toSubmodule
        (Algebra.adjoin ℂ (Set.range (RestrictedUq.K G.latticeDatum ℂ q))) ≤
      Submodule.span ℂ (Set.range (RestrictedUq.K G.latticeDatum ℂ q)) := by
  rw [Algebra.adjoin_eq_span]
  refine Submodule.span_mono ?_
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨0, RestrictedUq.K_zero G.latticeDatum ℂ q⟩
  | mul x y _ _ hx hy =>
    obtain ⟨μ, rfl⟩ := hx
    obtain ⟨ν, rfl⟩ := hy
    exact ⟨μ + ν, (RestrictedUq.K_mul_K G.latticeDatum ℂ q μ ν).symm⟩

/-- Coweights congruent modulo the order of `q` act alike. -/
theorem rho_K_eq_of_eq_add (V : LusztigRep G ℂ q) {μ μ' ν : Λ →+ ℤ}
    (h : μ = orderOf q • ν + μ') :
    V.ρ (RestrictedUq.K G.latticeDatum ℂ q μ) = V.ρ (RestrictedUq.K G.latticeDatum ℂ q μ') := by
  refine V.linearMap_ext fun x v hv => ?_
  rw [V.K_apply μ x v hv, V.K_apply μ' x v hv, h, AddMonoidHom.add_apply,
    AddMonoidHom.coe_smul, Pi.smul_apply, nsmul_eq_mul, zpow_add, zpow_mul, zpow_natCast,
    pow_orderOf_eq_one, one_zpow, one_mul]

variable (hq : G.IsFrobeniusOrder q)
include hq

/-- The subalgebra of the divided powers of first order of the `F_i`, and that of the `E_i`, are
spanned by finitely many elements. -/
theorem exists_finite_span :
    ∃ (N : Finset (RestrictedUq G.latticeDatum ℂ q)) (P : Finset (RestrictedUq G.latticeDatum ℂ q)),
      Subalgebra.toSubmodule (Algebra.adjoin ℂ
          (Set.range fun i => RestrictedUq.F G.latticeDatum ℂ q i 1)) ≤ Submodule.span ℂ N ∧
      Subalgebra.toSubmodule (Algebra.adjoin ℂ
          (Set.range fun i => RestrictedUq.E G.latticeDatum ℂ q i 1)) ≤ Submodule.span ℂ P := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  let f : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q →ₐ[ℂ]
      RestrictedUq G.latticeDatum ℂ q := RestrictedUq.ofRootLattice G.latticeDatum ℂ q
  refine ⟨Finset.univ.image fun a : Fin w.length → Fin (orderOf q) =>
      f (RestrictedUq.negMonomial G.isFiniteType q hw fun r => a r),
    Finset.univ.image fun a : Fin w.length → Fin (orderOf q) =>
      f (RestrictedUq.posMonomial G.isFiniteType q hw fun r => a r), ?_, ?_⟩
  · have h : (Algebra.adjoin ℂ (Set.range fun i => RestrictedUq.F G.latticeDatum ℂ q i 1)) =
        (Algebra.adjoin ℂ (Set.range fun i =>
          RestrictedUq.F (RootDatum.rootLattice G.cartan) ℂ q i 1)).map f := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]
      congr 2
      exact funext fun i =>
        (RestrictedUq.ofRootLattice_F G.latticeDatum ℂ q i 1).symm
    rw [h, Subalgebra.map_toSubmodule, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine (Submodule.map_mono (RestrictedUq.adjoin_F_le_span G.isFiniteType q hw
      hq.isPrimitiveRoot_pow_d hq.odd hq.one_lt)).trans ?_
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  · have h : (Algebra.adjoin ℂ (Set.range fun i => RestrictedUq.E G.latticeDatum ℂ q i 1)) =
        (Algebra.adjoin ℂ (Set.range fun i =>
          RestrictedUq.E (RootDatum.rootLattice G.cartan) ℂ q i 1)).map f := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]
      congr 2
      exact funext fun i =>
        (RestrictedUq.ofRootLattice_E G.latticeDatum ℂ q i 1).symm
    rw [h, Subalgebra.map_toSubmodule, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine (Submodule.map_mono (RestrictedUq.adjoin_E_le_span G.isFiniteType q hw
      hq.isPrimitiveRoot_pow_d hq.odd hq.one_lt)).trans ?_
    rw [Submodule.map_span, ← Set.range_comp]
    rfl

/-- The small quantum group lies in the product of its negative, Cartan and positive parts. -/
theorem smallSubalgebra_le_mul :
    Subalgebra.toSubmodule (G.smallSubalgebra q) ≤
      Subalgebra.toSubmodule (Algebra.adjoin ℂ
          (Set.range fun i => RestrictedUq.F G.latticeDatum ℂ q i 1)) *
        Subalgebra.toSubmodule
          (Algebra.adjoin ℂ (Set.range (RestrictedUq.K G.latticeDatum ℂ q))) *
        Subalgebra.toSubmodule (Algebra.adjoin ℂ
          (Set.range fun i => RestrictedUq.E G.latticeDatum ℂ q i 1)) := by
  have hζ := RestrictedUq.val_sub_inv_ne_zero q hq.isPrimitiveRoot_pow_d hq.odd hq.one_lt
  have h := RestrictedUq.range_ofUq_le_mul G.latticeDatum ℂ q hζ
  rwa [RestrictedUq.range_ofUq G.latticeDatum ℂ q hζ] at h

/-- The dimension of the image of the small quantum group in the endomorphisms of an object of
finite rank is bounded. -/
theorem exists_finrank_map_smallSubalgebra_le :
    ∃ C : ℕ, ∀ V : FreeLusztigRep G ℂ q,
      Module.finrank ℂ (Subalgebra.toSubmodule ((G.smallSubalgebra q).map V.obj.ρ)) ≤ C := by
  classical
  obtain ⟨N, P, hN, hP⟩ := exists_finite_span hq
  let b := Module.Free.chooseBasis ℤ Λ
  let coweight : (Module.Free.ChooseBasisIndex ℤ Λ → Fin (orderOf q)) → Λ →+ ℤ :=
    fun r => (b.constr ℤ fun j => (r j : ℤ)).toAddMonoidHom
  refine ⟨Fintype.card (↥N × (Module.Free.ChooseBasisIndex ℤ Λ → Fin (orderOf q)) × ↥P),
    fun V => ?_⟩
  let g : (↥N × (Module.Free.ChooseBasisIndex ℤ Λ → Fin (orderOf q)) × ↥P) →
      Module.End ℂ V.obj.V := fun p =>
    V.obj.ρ (p.1 : RestrictedUq G.latticeDatum ℂ q) *
      V.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q (coweight p.2.1)) *
      V.obj.ρ (p.2.2 : RestrictedUq G.latticeDatum ℂ q)
  have hK : (Submodule.span ℂ (Set.range (RestrictedUq.K G.latticeDatum ℂ q))).map
      V.obj.ρ.toLinearMap ≤ Submodule.span ℂ (Set.range fun r =>
        V.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q (coweight r))) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
    have hl : (0 : ℤ) < orderOf q := by exact_mod_cast (Nat.zero_lt_one.trans hq.one_lt)
    refine Submodule.subset_span ⟨fun j => ⟨(μ (b j) % orderOf q).toNat, ?_⟩, Eq.symm ?_⟩
    · have h₀ := Int.emod_lt_of_pos (μ (b j)) hl
      omega
    · refine rho_K_eq_of_eq_add V.obj
        (ν := (b.constr ℤ fun j => μ (b j) / orderOf q).toAddMonoidHom) ?_
      refine AddMonoidHom.toIntLinearMap_injective (b.ext fun j => ?_)
      simp [coweight, Int.toNat_of_nonneg (Int.emod_nonneg _ hl.ne'), Int.mul_ediv_add_emod]
  have hle : Subalgebra.toSubmodule ((G.smallSubalgebra q).map V.obj.ρ) ≤
      Submodule.span ℂ (Set.range g) := by
    rw [Subalgebra.map_toSubmodule]
    refine (Submodule.map_mono ((smallSubalgebra_le_mul hq).trans
      (mul_le_mul' (mul_le_mul' hN adjoin_K_le_span) hP))).trans ?_
    rw [Submodule.map_mul, Submodule.map_mul]
    refine (mul_le_mul' (mul_le_mul' le_rfl hK) le_rfl).trans ?_
    rw [Submodule.map_span, Submodule.map_span, Submodule.span_mul_span, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨_, ⟨n, hn, rfl⟩, _, ⟨r, rfl⟩, rfl⟩, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(⟨n, hn⟩, r, ⟨p, hp⟩), rfl⟩
  exact (Submodule.finrank_mono hle).trans (finrank_range_le_card g)

/-- Some object of finite rank sees the whole of the action of the small quantum group on the
objects of finite rank. -/
theorem exists_faithful_object :
    ∃ P : FreeLusztigRep G ℂ q, ∀ V : FreeLusztigRep G ℂ q, ∀ a ∈ G.smallSubalgebra q,
      P.obj.ρ a = 0 → V.obj.ρ a = 0 := by
  obtain ⟨C, hC⟩ := exists_finrank_map_smallSubalgebra_le hq
  let d : FreeLusztigRep G ℂ q → ℕ := fun V =>
    Module.finrank ℂ (Subalgebra.toSubmodule ((G.smallSubalgebra q).map V.obj.ρ))
  have hne : (Set.range d).Nonempty :=
    ⟨d ⟨LusztigRep.trivial G ℂ q, inferInstanceAs (Module.Finite ℂ ℂ),
      inferInstanceAs (Module.Free ℂ ℂ)⟩, _, rfl⟩
  obtain ⟨P, hP⟩ := Nat.sSup_mem hne ⟨C, by rintro _ ⟨V, rfl⟩; exact hC V⟩
  refine ⟨P, fun V a ha h => ?_⟩
  let K := Subalgebra.toSubmodule (G.smallSubalgebra q)
  let f₁ : K →ₗ[ℂ] Module.End ℂ P.obj.V := P.obj.ρ.toLinearMap.domRestrict K
  let f₂ : K →ₗ[ℂ] Module.End ℂ V.obj.V := V.obj.ρ.toLinearMap.domRestrict K
  refine apply_eq_zero_of_finrank_range_prod_le f₁ f₂ ?_ (x := (⟨a, ha⟩ : K)) h
  let e := LinearMap.prodMapLinear ℂ P.obj.V V.obj.V P.obj.V V.obj.V ℂ
  have he : Function.Injective e := fun u u' huv => Prod.ext
    (LinearMap.ext fun v => congrArg Prod.fst (LinearMap.congr_fun huv (v, 0)))
    (LinearMap.ext fun v => congrArg Prod.snd (LinearMap.congr_fun huv (0, v)))
  have hW : Subalgebra.toSubmodule ((G.smallSubalgebra q).map (prodFree P V).obj.ρ) =
      (LinearMap.range (f₁.prod f₂)).map e := by
    rw [← LinearMap.range_comp, Subalgebra.map_toSubmodule, ← LinearMap.range_domRestrict]
    rfl
  have h₁ : LinearMap.range f₁ =
      Subalgebra.toSubmodule ((G.smallSubalgebra q).map P.obj.ρ) := by
    rw [LinearMap.range_domRestrict, Subalgebra.map_toSubmodule]
  have hle : d (prodFree P V) ≤ d P :=
    (le_csSup (s := Set.range d) ⟨C, by rintro _ ⟨U, rfl⟩; exact hC U⟩ ⟨prodFree P V, rfl⟩).trans_eq hP.symm
  rw [(Submodule.equivMapOfInjective e he (LinearMap.range (f₁.prod f₂))).finrank_eq, h₁]
  exact (congrArg (fun S : Submodule ℂ _ => Module.finrank ℂ S) hW).symm.trans_le hle

end ChainFactorization.SmallImage

end
