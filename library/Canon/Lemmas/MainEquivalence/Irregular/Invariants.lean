/-
The invariants of a module over the functions on a group.
-/
import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPrimes
import Canon.Lemmas.MainEquivalence.Irregular.BorelFiltration
import Canon.Lemmas.MainEquivalence.Irregular.CoefficientFiltration
import Canon.Lemmas.MainEquivalence.Irregular.FlagSections

/-!
# Invariants of modules over functions on a group

Let `D` be a ring with a differential frame and `M` a finitely generated module over `D` and the
functions on a connected reductive group, on which the Lie algebra acts along the right translations
of functions.  The vectors of one weight that are invariant under the unipotent radical of a Borel
subgroup form a finitely generated module over `D`: they are sections of a module over the flag
variety.  Their covectors lie under covectors of `M`.

## Main result

* `HopfAlgebra.TriangularFrame.IsTranslationModule.exists_invariants`
-/

open MvPolynomial TensorProduct RootPairing DifferentialFrame DifferentialFrame.Filtration

universe u

namespace HopfAlgebra.TriangularFrame.IsTranslationModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X ι Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} {F : TriangularFrame φ b}
  {R D M : Type*} [CommRing R] [IsNoetherianRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  (Φ : DifferentialFrame R D n) (hΦ : ∀ a, Φ.coeff (algebraMap k R a) = algebraMap k D a)
  [AddCommGroup M] [Module k M] [Module (H ⊗[k] D) M] [IsScalarTower k (H ⊗[k] D) M]
  {ρ : Base.WeightRep k b M}

/-- The filtration of the invariants is good. -/
theorem isGood_ofCoefficients (h : F.IsTranslationModule D ρ) [Module D M]
    (hD : ∀ (d : D) (m : M), ((1 : H) ⊗ₜ[k] d) • m = d • m) {κ : X} {Q : Submodule D M}
    (hQ : ∀ m ∈ Q, m ∈ ρ.wt κ ∧ ∀ i, ρ.e i m = 0) {G : (Φ.withCoefficients hΦ H).Filtration M}
    (hG : G.IsGood) (hGe : ∀ i j, ∀ m ∈ G.level j, ρ.e i m ∈ G.level j)
    (hGt : ∀ (l : X →+ k) (t : M →ₗ[k] M), (∀ μ, ∀ x ∈ ρ.wt μ, t x = l μ • x) →
      ∀ j, ∀ m ∈ G.level j, t m ∈ G.level j) : (G.ofCoefficients hD Q).IsGood := by
  let S := MvPolynomial (Fin n) R
  let e : H ⊗[k] S ≃ₐ[H] MvPolynomial (Fin n) (H ⊗[k] R) := rTensorAlgEquiv
  have := Algebra.FiniteType.isNoetherianRing_tensorProduct k H R
  have : IsNoetherianRing (H ⊗[k] S) := isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  let _ : Module (H ⊗[k] S) G.Gr := Module.compHom G.Gr e.toAlgHom.toRingHom
  let _ : Module k G.Gr := Module.compHom G.Gr (algebraMap k (H ⊗[k] S))
  let _ : Module k (G.ofCoefficients hD Q).Gr :=
    Module.compHom (G.ofCoefficients hD Q).Gr (algebraMap k S)
  have : IsScalarTower k (H ⊗[k] S) G.Gr := ⟨fun c a x =>
    (congrArg (· • x) (Algebra.smul_def c a)).trans (mul_smul _ _ _)⟩
  have : IsScalarTower k S (G.ofCoefficients hD Q).Gr := ⟨fun c a x =>
    (congrArg (· • x) (Algebra.smul_def c a)).trans (mul_smul _ _ _)⟩
  have : Module.Finite (H ⊗[k] S) G.Gr := by
    have : Module.Finite (MvPolynomial (Fin n) (H ⊗[k] R)) G.Gr := hG
    have : RingHomSurjective e.symm.toAlgHom.toRingHom := ⟨e.symm.surjective⟩
    let f : G.Gr →ₛₗ[e.symm.toAlgHom.toRingHom] G.Gr :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => congrArg (· • x) (e.apply_symm_apply a).symm }
    exact Module.Finite.of_surjective f Function.surjective_id
  have hsmul (α : Fin n →₀ ℕ) (a : H) (r : R) (j : ℕ) (x : G.level (j + 1)) :
      (a ⊗ₜ[k] (monomial α r : S)) • G.cls j x = G.cls (α.degree + j)
        ⟨(a ⊗ₜ[k] Φ.nf (monomial α r)) • (x : M), G.smul_mem_succ
          (tmul_mem_orderLT _ a (Φ.nf_mem_orderLT (monomial_mem_polyLT r (Nat.lt_succ_self _))))
          x.2⟩ :=
    G.rTensorAlgEquiv_smul_cls α a r j x
  let i := G.grInclusion hD Q
  have hi (s : S) (v) : i (s • v) = ((1 : H) ⊗ₜ[k] s) • i v := G.grInclusion_smul hD Q s v
  let i' : (G.ofCoefficients hD Q).Gr →ₗ[k] G.Gr :=
    { i with
      map_smul' := fun c v => (hi (algebraMap k S c) v).trans (by
        change _ = algebraMap k (H ⊗[k] S) c • i v
        rw [Algebra.algebraMap_eq_smul_one, tmul_smul, Algebra.algebraMap_eq_smul_one]
        rfl) }
  have key (ξ : PointDerivation k H) (t : M →+ M) (ht : ∀ j, ∀ m ∈ G.level j, t m ∈ G.level j)
      (htQ : ∀ (a : H), ∀ m ∈ Q, t ((a ⊗ₜ[k] (1 : D)) • m) =
        (ξ.leftInvariant a ⊗ₜ[k] (1 : D)) • m) (a : H) (v) :
      grAdd G G t ht ((a ⊗ₜ[k] (1 : S)) • i' v) = (ξ.leftInvariant a ⊗ₜ[k] (1 : S)) • i' v := by
    change grAdd G G t ht ((a ⊗ₜ[k] (1 : S)) • i v) = (ξ.leftInvariant a ⊗ₜ[k] (1 : S)) • i v
    induction v using (G.ofCoefficients hD Q).gr_induction with
    | zero => rw [map_zero, smul_zero, smul_zero, map_zero]
    | add x y hx hy => rw [map_add, smul_add, map_add, hx, hy, smul_add]
    | cls j x =>
      have h1 : (1 : S) = monomial 0 1 := rfl
      rw [grInclusion_cls, h1, hsmul, hsmul, grAdd_cls]
      refine G.cls_congr rfl ?_
      have h2 : Φ.nf (monomial 0 1 : S) = 1 := Φ.nf_one
      simp only [h2]
      exact htQ a x x.1.2
  change Module.Finite S _
  refine F.finite_of_derivations i' (G.grInclusion_injective hD Q) hi
    (fun l => ⟨_, key (F.e l) (ρ.e l).toAddMonoidHom (hGe l) fun a m hm => ?_⟩) fun l => ?_
  · refine (h.e_smul l a 1 m).trans ?_
    rw [(hQ m hm).2 l, smul_zero, add_zero]
    rfl
  · obtain ⟨t, ht⟩ := ρ.exists_torusAction l
    refine ⟨_, key (torusLie φ l) (t - l κ • LinearMap.id).toAddMonoidHom (fun j m hm => ?_)
      fun a m hm => ?_⟩
    · refine sub_mem (hGt l t ht j m hm) ?_
      change l κ • m ∈ G.level j
      rw [← algebraMap_smul (H ⊗[k] D) (l κ) m, ← zero_add j]
      exact G.smul_mem' (tmul_mem_orderLT _ _ Φ.one_mem_orderLT) hm
    · change t _ - l κ • _ = _
      rw [h.torus_smul ht, ht κ m (hQ m hm).1]
      rw [smul_algebra_smul_comm (l κ) (a ⊗ₜ[k] (1 : D)) m]
      exact add_sub_cancel_right _ _

/-- **The invariants of one weight are finitely generated** over the operators on the base, and
their covectors lie under covectors of the module. -/
theorem exists_invariants (h : F.IsTranslationModule D ρ) [Module.Finite (H ⊗[k] D) M] [Module D M]
    (hD : ∀ (d : D) (m : M), ((1 : H) ⊗ₜ[k] d) • m = d • m) (κ : X) :
    ∃ Q : Submodule D M, (∀ m, m ∈ Q ↔ m ∈ ρ.wt κ ∧ ∀ i, ρ.e i m = 0) ∧ Module.Finite D Q ∧
      ∀ θ ∈ Φ.characteristicPrimes Q, ∃ 𝔷 ∈ (Φ.withCoefficients hΦ H).characteristicPrimes M,
        ∀ p : MvPolynomial (Fin n) R, MvPolynomial.map (Algebra.TensorProduct.includeRight :
          R →ₐ[k] H ⊗[k] R) p ∈ 𝔷.asIdeal → p ∈ θ.asIdeal := by
  have := Algebra.FiniteType.isNoetherianRing_tensorProduct k H R
  obtain ⟨G, hG, hGe, hGt⟩ := h.exists_stable_filtration Φ hΦ
  let Q : Submodule D M :=
    { carrier := {m | m ∈ ρ.wt κ ∧ ∀ i, ρ.e i m = 0}
      zero_mem' := ⟨zero_mem _, fun i => map_zero _⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun i => by
        rw [map_add, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun d m hm => by
        have h1 : (1 : H) ∈ F.functionRep.wt 0 := mem_functionWeight.2 fun l => by
          rw [map_zero, zero_smul, Derivation.map_one_eq_zero]
        rw [← hD]
        refine ⟨zero_add κ ▸ h.smul_mem d h1 hm.1, fun i => ?_⟩
        rw [h.e_smul, hm.2, smul_zero, add_zero]
        refine Eq.trans (congrArg (fun a : H => (a ⊗ₜ[k] d) • m) (Derivation.map_one_eq_zero _)) ?_
        rw [zero_tmul, zero_smul] }
  have hQ : (G.ofCoefficients hD Q).IsGood :=
    h.isGood_ofCoefficients Φ hΦ hD (fun m hm => hm) hG hGe hGt
  refine ⟨Q, fun m => Iff.rfl, hQ.finite, fun θ hθ => ?_⟩
  rw [hQ.characteristicPrimes_eq] at hθ
  let g : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) (H ⊗[k] R) :=
    MvPolynomial.map (Algebra.TensorProduct.includeRight : R →ₐ[k] H ⊗[k] R).toRingHom
  have hg (p : MvPolynomial (Fin n) R) : g p = rTensorAlgEquiv ((1 : H) ⊗ₜ[k] p) := by
    ext α
    rw [coeff_rTensorAlgEquiv_tmul, coeff_map]
    rfl
  have hle : (Module.annihilator (MvPolynomial (Fin n) (H ⊗[k] R)) G.Gr).comap g ≤ θ.asIdeal :=
    fun p hp => hθ (Module.mem_annihilator.2 fun v => G.grInclusion_injective hD Q (by
      rw [G.grInclusion_smul, ← hg, Module.mem_annihilator.1 hp, map_zero]))
  obtain ⟨𝔭, h𝔭, hle'⟩ := Ideal.exists_minimalPrimes_le hle
  obtain ⟨𝔷, h𝔷, hG𝔷, rfl⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes g 𝔭 h𝔭
  refine ⟨⟨𝔷, h𝔷⟩, ?_, fun p hp => hle' hp⟩
  rw [hG.characteristicPrimes_eq]
  exact hG𝔷

end HopfAlgebra.TriangularFrame.IsTranslationModule
