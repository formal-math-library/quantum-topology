/-
Deformed irreducible representations of a semisimple Lie algebra and lattices of the simple
modules of the quantum group.
-/
import Canon.Lemmas.Lie.EnvelopingRigidity
import Canon.Lemmas.Lie.ReductiveDecomposition
import Canon.Lemmas.Lie.Split.Highest
import Canon.Lemmas.QuantumGroup.HadicPBW.LatticeRep
import Canon.Lemmas.QuantumInvariant.KillingSlTwoSum

/-!
# Deformations of irreducible representations with a highest weight

Let `b` be Chevalley generators of a Lie algebra with Cartan datum `C` of finite type and `ψ` an
identification of `U_h` with `U(g)⟦h⟧` that is the identity on the generators modulo `h`.  The
deformation through `ψ` of an irreducible representation of highest weight `x` is conjugate to
the lattice representation of the simple module of highest weight `x` of the quantum group.

## Main results

* `QuantumGroup.UhB.exists_highestLatticeRep`: the lattice with its highest weight vector.
* `LieAlgebra.Basis.exists_linearEquiv_of_highest`: uniqueness of the irreducible representation
  with a highest weight vector of given weight.
* `QuantumInvariant.exists_envelopeAction_conj_latticeRep`: the conjugation.
-/

open PowerSeries

noncomputable section

namespace QuantumGroup.UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) {K : Type*} [Field K] [Algebra k⟦X⟧ K] [IsFractionRing k⟦X⟧ K]
  {q : Kˣ}

/-- **The lattice of a dominant weight.**  The simple module of highest weight `x` over a field
of fractions of `k⟦X⟧` is, in a basis of words in the `F i` applied to the highest weight vector,
given by matrices of power series that define a representation of `U_h`. -/
theorem exists_highestLatticeRep
    (hu : Units.map (algebraMap k⟦X⟧ K).toMonoidHom (UhB.q k t) = q) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℕ) :
    ∃ (d : ℕ) (a₀ : Fin d) (y : Fin d → I → ℤ)
      (Λ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin d) (Fin d) k⟦X⟧)
      (ρ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin d) (Fin d) K),
      (∀ i, y a₀ i = x i) ∧ (∀ j, (∀ i, y j i = x i) → j = a₀) ∧
      (∀ i, Λ (UhB.H k C t i) = Matrix.diagonal fun j => ((y j i : ℤ) : k⟦X⟧)) ∧
      (∀ i j, Λ (UhB.E k C t i) j a₀ = 0) ∧
      (∀ j, ∃ w : List I, ((w.map fun i => Λ (UhB.F k C t i)).prod).mulVec (Pi.single a₀ 1) =
        Pi.single j 1) ∧
      (∀ i, (Λ (UhB.E k C t i)).map (algebraMap k⟦X⟧ K) =
        ρ (Uq.E K q (RootDatum.rootLattice C) i)) ∧
      (∀ i, (Λ (UhB.F k C t i)).map (algebraMap k⟦X⟧ K) =
        ρ (Uq.F K q (RootDatum.rootLattice C) i)) ∧
      (∀ μ, ρ (Uq.K K q (RootDatum.rootLattice C) μ) =
        Matrix.diagonal fun j => ((q ^ C.weight (y j) μ : Kˣ) : K)) ∧
      ∀ v : Fin d → K, v ≠ 0 → ∀ v' : Fin d → K, ∃ u, (ρ u).mulVec v = v' := by
  classical
  set S := SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))
  obtain ⟨d, a, b, Λ, hba, hH, hE, hF⟩ := exists_latticeRep_words k C t hu hC hq x
  set y : Fin d → I → ℤ := fun j =>
    (fun i => (x i : ℤ)) - C.toWeight fun i => ((a j : Multiset I).count i : ℤ) with hy
  have hb : ∀ j, b j ∈ weightSpace q (RootDatum.rootLattice C) S (C.weight (y j)) := fun j => by
    rw [hba j]
    exact Uq.prod_F_smul_mem_weightSpace_weight (K_smul_simpleVac q
      (RootDatum.rootLattice C) _) (a j)
  have hnil : ∀ j, C.weight (y j) = C.weight (fun i => (x i : ℤ)) → a j = [] := fun j hj => by
    have h0 : C.weight ((fun i => (x i : ℤ)) -
        C.toWeight fun i => (((0 : Multiset I)).count i : ℤ)) = C.weight fun i => (x i : ℤ) := by
      congr 1
      simp [← Pi.zero_def, CartanDatum.toWeight_zero]
    have := hC.weight_sub_toWeight_count_injective _ (hj.trans h0.symm)
    exact Multiset.coe_eq_zero _ |>.1 this
  obtain ⟨a₀, ha₀⟩ : ∃ j, a j = [] := by
    by_contra! h
    refine simpleVac_ne_zero q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))
      (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun j => ?_))
    exact QuantumGroup.repr_eq_zero_of_mem_weightSpace hq b (fun j => C.weight (y j)) hb
      (K_smul_simpleVac q (RootDatum.rootLattice C) _) fun e => h j (hnil j e)
  have hv : b a₀ = simpleVac q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)) := by
    rw [hba, ha₀, List.map_nil, List.prod_nil, one_smul]
  have huniq : ∀ j, a j = [] → j = a₀ := fun j hj => b.injective (by rw [hba, hj, hba, ha₀])
  let ρ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin d) (Fin d) K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul K K S)
  have hρ : ∀ u z, (ρ u).mulVec (b.equivFun z) = b.equivFun (u • z) := fun u z =>
    LinearMap.toMatrix_mulVec_repr b b _ z
  have hone : ∀ j, b.equivFun (b j) = Pi.single j 1 := fun j => funext fun l => by
    rw [b.equivFun_apply, b.repr_self, Finsupp.single_eq_pi_single]
  refine ⟨d, a₀, y, Λ, ρ, fun i => ?_, fun j hj => huniq j (hnil j ?_), hH, fun i j => ?_,
    fun j => ⟨a j, ?_⟩, fun i => (hE i).trans rfl, fun i => (hF i).trans rfl, fun μ => ?_,
    fun v hv0 v' => ?_⟩
  · simp [hy, ha₀, ← Pi.zero_def, CartanDatum.toWeight_zero]
  · exact congrArg C.weight (funext hj)
  · refine IsFractionRing.injective k⟦X⟧ K ?_
    have h1 := congrFun (congrFun (hE i) j) a₀
    rw [Matrix.map_apply, LinearMap.toMatrix_apply] at h1
    rw [h1, map_zero, hv]
    show b.repr (Uq.E K q (RootDatum.rootLattice C) i • _) j = 0
    rw [E_smul_simpleVac, map_zero]
    rfl
  · funext l
    refine IsFractionRing.injective k⟦X⟧ K ?_
    rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
    have hw : (a j).map ((algebraMap k⟦X⟧ K).mapMatrix ∘ fun i => Λ (UhB.F k C t i)) =
        (a j).map fun i => ρ (Uq.F K q (RootDatum.rootLattice C) i) :=
      List.map_congr_left fun i _ => hF i
    rw [hw, show ((a j).map fun i => ρ (Uq.F K q (RootDatum.rootLattice C) i)).prod =
      ρ (((a j).map (Uq.F K q (RootDatum.rootLattice C))).prod) from by
        rw [map_list_prod, List.map_map]; rfl]
    rw [show (algebraMap k⟦X⟧ K) ∘ Pi.single a₀ 1 = b.equivFun (b a₀) from by
      rw [hone]
      funext l
      by_cases h : l = a₀ <;> simp [h], hρ, hv, ← hba, hone]
    by_cases h : l = j <;> simp [h]
  · ext p p'
    have h1 : ρ (Uq.K K q (RootDatum.rootLattice C) μ) p p' =
        b.repr (Uq.K K q (RootDatum.rootLattice C) μ • b p') p :=
      LinearMap.toMatrix_apply b b _ p p'
    rw [h1, hb p' μ, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases h : p = p'
    · subst h
      simp
    · simp [h, Ne.symm h]
  · have hsimple : IsSimpleModule (Uq K q (RootDatum.rootLattice C)) S :=
      isSimpleModule_simpleModule
        (Uq.serreDatum_wt_ne_one (k := K) hq (LatticeDatum.separates_rootLattice C hC))
    have hne : b.equivFun.symm v ≠ 0 := fun h => hv0 (by
      rw [← b.equivFun.apply_symm_apply v, h, map_zero])
    have hspan : Submodule.span (Uq K q (RootDatum.rootLattice C)) {b.equivFun.symm v} = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left fun h => hne (Submodule.span_singleton_eq_bot.mp h)
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_top : b.equivFun.symm v' ∈ _)
    refine ⟨u, ?_⟩
    have h1 := hρ u (b.equivFun.symm v)
    rwa [hu, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1

end QuantumGroup.UhB

namespace LieAlgebra.Basis

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsKilling ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [FiniteDimensional ℂ V]
  (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ' : L →ₗ⁅ℂ⁆ Module.End ℂ V')

/-- A representation generated under the `f i` by its only highest weight vector of weight `x`
is isomorphic to every irreducible representation with such a vector. -/
theorem exists_linearEquiv_of_highest (x : ι → ℂ) {v : V} {v' : V'}
    (hv : v ≠ 0) (hv' : v' ≠ 0) (he : ∀ i, σ (b.e i) v = 0) (hh : ∀ i, σ (b.h i) v = x i • v)
    (hgen : Submodule.span ℂ (Set.range fun w : List ι =>
      (w.map fun i => σ (b.f i)).prod v) = ⊤)
    (hline : ∀ u : V, (∀ i, σ (b.h i) u = x i • u) → u ∈ ℂ ∙ v)
    (he' : ∀ i, σ' (b.e i) v' = 0) (hh' : ∀ i, σ' (b.h i) v' = x i • v')
    (hirr : ∀ U : Submodule ℂ V', (∀ z, ∀ u ∈ U, σ' z u ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ e : V ≃ₗ[ℂ] V', ∀ z u, e (σ z u) = σ' z (e u) := by
  classical
  let π : L →ₗ⁅ℂ⁆ Module.End ℂ (V × V') :=
    { toFun := fun z => (σ z).prodMap (σ' z)
      map_add' := fun y z => by ext <;> simp
      map_smul' := fun c z => by ext <;> simp
      map_lie' := fun {y z} => LinearMap.ext fun p => by
        simp [LieRing.of_associative_ring_bracket] }
  let : LieRingModule L (V × V') := LieRingModule.compLieHom (V × V') π
  have : LieModule ℂ L (V × V') := LieModule.compLieHom (V × V') π
  let : LieRingModule L V := LieRingModule.compLieHom V σ
  have : LieModule ℂ L V := LieModule.compLieHom V σ
  set M : LieSubmodule ℂ L (V × V') := LieSubmodule.lieSpan ℂ L {(v, v')}
  have hact : ∀ {z : L} {p : V × V'}, p ∈ M → (σ z p.1, σ' z p.2) ∈ M := fun hp =>
    M.lie_mem hp
  have hM : (M : Submodule ℂ (V × V')) = Submodule.span ℂ (Set.range fun w : List ι =>
      ((w.map fun i => π (b.f i)).prod (v, v'))) :=
    b.lieSpan_singleton_eq_span (v, v') (fun i => Prod.ext (he i) (he' i)) x
      fun i => Prod.ext (hh i) (hh' i)
  have hprod : ∀ w : List ι, (w.map fun i => π (b.f i)).prod (v, v') =
      ((w.map fun i => σ (b.f i)).prod v, (w.map fun i => σ' (b.f i)).prod v') := fun w => by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
      rfl
  have hvM : (v, v') ∈ M := LieSubmodule.subset_lieSpan rfl
  -- the level operator
  have hdet : ((Int.castRingHom ℂ).mapMatrix b.A).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using b.nondegen.det_ne_zero
  set c : ι → ℂ := ((Int.castRingHom ℂ).mapMatrix b.A)⁻¹.mulVec 1 with hc
  have hAc : ∀ i, ∑ j, c j * (b.A i j : ℂ) = 1 := fun i => by
    have h := congrFun (Matrix.mulVec_mulVec (1 : ι → ℂ) ((Int.castRingHom ℂ).mapMatrix b.A)
      ((Int.castRingHom ℂ).mapMatrix b.A)⁻¹) i
    rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec, ← hc] at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  set hℓ : L := ∑ j, c j • b.h j
  set ℓ : ℂ := ∑ j, c j * x j
  have hlf : ∀ i, ⁅hℓ, b.f i⁆ = -b.f i := fun i => by
    simp only [hℓ, sum_lie, smul_lie, b.lie_h_f, ← Int.cast_smul_eq_zsmul ℂ, smul_neg, smul_smul,
      Finset.sum_neg_distrib, ← Finset.sum_smul, hAc, one_smul, Int.cast_neg, neg_smul]
  have hlevel : ∀ w : List ι, π hℓ ((w.map fun i => π (b.f i)).prod (v, v')) =
      (ℓ - w.length) • (w.map fun i => π (b.f i)).prod (v, v') := fun w => by
    induction w with
    | nil =>
      have h1 : π hℓ (v, v') = ℓ • (v, v') := by
        simp only [hℓ, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ℓ,
          Finset.sum_smul, mul_smul]
        refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
        exact Prod.ext (hh j) (hh' j)
      simpa using h1
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons]
      have h2 := LinearMap.congr_fun (π.map_lie hℓ (b.f i))
        ((w.map fun i => π (b.f i)).prod (v, v'))
      rw [hlf, map_neg, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.mul_apply, ih, map_smul, LinearMap.neg_apply] at h2
      rw [eq_sub_iff_add_eq] at h2
      rw [← h2]
      push_cast
      module
  have hnot : ((0 : V), v') ∉ M := fun h0 => by
    have h1 : ((0 : V), v') ∈ (π hℓ).eigenspace ℓ := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [hℓ, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ℓ,
        Finset.sum_smul, mul_smul]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      exact Prod.ext (by simp [π]) (hh' j)
    have h2 : (M : Submodule ℂ (V × V')) ≤
        (ℂ ∙ (v, v')) ⊔ ⨆ (μ : ℂ) (_ : μ ≠ ℓ), (π hℓ).eigenspace μ := by
      rw [hM, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rcases eq_or_ne w [] with rfl | hw
      · exact Submodule.mem_sup_left (by simp [Submodule.mem_span_singleton_self])
      · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (ℓ - w.length)
          (Submodule.mem_iSup_of_mem ?_ (Module.End.mem_eigenspace_iff.2 (hlevel w))))
        simpa [sub_eq_self] using List.length_eq_zero_iff.not.2 hw
    obtain ⟨a, ha, r, hr, hsum⟩ := Submodule.mem_sup.1 (h2 h0)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have hvv : (v, v') ∈ (π hℓ).eigenspace ℓ := by
      simpa [Module.End.mem_eigenspace_iff] using hlevel []
    have hr0 : r = 0 := by
      refine Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (π hℓ) ℓ) r ?_ hr
      rw [← add_sub_cancel_left (a • (v, v')) r, hsum]
      exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ a hvv)
    rw [hr0, add_zero] at hsum
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hsum
    rcases smul_eq_zero.1 h3 with ha0 | hv0
    · exact hv' (h4.symm.trans (by simp [ha0]))
    · exact hv hv0
  -- the kernel of the graph on either side
  have hker' : ∀ u : V', ((0 : V), u) ∈ M → u = 0 := by
    let U : Submodule ℂ V' := (M : Submodule ℂ (V × V')).comap (LinearMap.inr ℂ V V')
    intro u hu
    rcases hirr U (fun z u hu => by
      have h := hact (z := z) hu
      simpa [U] using h) with h | h
    · exact (Submodule.mem_bot ℂ).1 (h ▸ hu : u ∈ (⊥ : Submodule ℂ V'))
    · exact absurd (h ▸ Submodule.mem_top : v' ∈ U) hnot
  have hker : ∀ u : V, (u, (0 : V')) ∈ M → u = 0 := by
    let N : LieSubmodule ℂ L V :=
      { (M : Submodule ℂ (V × V')).comap (LinearMap.inl ℂ V V') with
        lie_mem := fun {z u} hu => by
          have h := hact (z := z) hu
          have h' : ((σ z u, (0 : V')) : V × V') ∈ M := by simpa using h
          exact h' }
    obtain ⟨U, hU⟩ := LieAlgebra.IsKilling.exists_isCompl_lieSubmodule ℂ L N
    have hc' := LieSubmodule.isCompl_toSubmodule.2 hU
    obtain ⟨k, hk, u, hu, hku⟩ := Submodule.mem_sup.1
      (hc'.sup_eq_top ▸ Submodule.mem_top : v ∈ (N : Submodule ℂ V) ⊔ (U : Submodule ℂ V))
    have hkw : ∀ i, σ (b.h i) k = x i • k := fun i => by
      refine sub_eq_zero.1 (Submodule.disjoint_def.1 hc'.disjoint _
        (N.toSubmodule.sub_mem (N.lie_mem (x := b.h i) hk) (N.toSubmodule.smul_mem _ hk)) ?_)
      have h1 : σ (b.h i) k - x i • k = x i • u - σ (b.h i) u := by
        have h := hh i
        rw [← hku, map_add, smul_add] at h
        rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
      show σ (b.h i) k - x i • k ∈ U.toSubmodule
      rw [h1]
      exact U.toSubmodule.sub_mem (U.toSubmodule.smul_mem _ hu) (U.lie_mem (x := b.h i) hu)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hline k hkw)
    by_cases ha0 : a = 0
    · have hvU : v ∈ U := by
        rw [← hku, ← ha, ha0, zero_smul, zero_add]
        exact hu
      have hall : ∀ u : V, u ∈ U.toSubmodule := fun u => by
        refine (Submodule.span_le.2 ?_) (hgen ▸ Submodule.mem_top : u ∈ _)
        rintro _ ⟨w, rfl⟩
        induction w with
        | nil => simpa using hvU
        | cons i w ih =>
          simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
          exact U.lie_mem (x := b.f i) ih
      exact fun p hp => Submodule.disjoint_def.1 hc'.disjoint p hp (hall p)
    · have hvN : v ∈ N.toSubmodule := by
        rw [← inv_smul_smul₀ ha0 v, ha]
        exact N.toSubmodule.smul_mem _ hk
      refine absurd ?_ hnot
      have := M.toSubmodule.sub_mem hvM (hvN : (v, (0 : V')) ∈ M.toSubmodule)
      simpa using this
  let p₁ : M.toSubmodule →ₗ[ℂ] V := (LinearMap.fst ℂ V V').comp M.toSubmodule.subtype
  let p₂ : M.toSubmodule →ₗ[ℂ] V' := (LinearMap.snd ℂ V V').comp M.toSubmodule.subtype
  have h₁ : Function.Bijective p₁ := by
    refine ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_), LinearMap.range_eq_top.1 ?_⟩
    · rintro ⟨⟨p, u⟩, hpu⟩ (h : p = 0)
      subst h
      exact Subtype.ext (Prod.ext rfl (hker' u hpu))
    · rw [eq_top_iff, ← hgen, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      refine ⟨⟨(w.map fun i => π (b.f i)).prod (v, v'), ?_⟩, congrArg Prod.fst (hprod w)⟩
      rw [hM]
      exact Submodule.subset_span ⟨w, rfl⟩
  have h₂ : Function.Bijective p₂ := by
    refine ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_), LinearMap.range_eq_top.1 ?_⟩
    · rintro ⟨⟨p, u⟩, hpu⟩ (h : u = 0)
      subst h
      exact Subtype.ext (Prod.ext (hker p hpu) rfl)
    · refine (hirr _ ?_).resolve_left fun h => hv' ?_
      · rintro z _ ⟨⟨p, hp⟩, rfl⟩
        exact ⟨⟨_, hact (z := z) hp⟩, rfl⟩
      · exact (Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_range_self p₂ ⟨_, hvM⟩ :
          v' ∈ (⊥ : Submodule ℂ V'))
  let e₁ := LinearEquiv.ofBijective p₁ h₁
  let e₂ := LinearEquiv.ofBijective p₂ h₂
  refine ⟨e₁.symm.trans e₂, fun z u => ?_⟩
  obtain ⟨m, rfl⟩ := e₁.surjective u
  have hm : e₁ ⟨_, hact (z := z) m.2⟩ = σ z (e₁ m) := rfl
  rw [← hm, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  rfl

end LieAlgebra.Basis

namespace QuantumInvariant

open QuantumGroup IsKillingWordValue

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Formal series of matrices are the matrices of power series. -/
theorem bijective_seriesMatrix (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Function.Bijective (seriesMatrixHom κ) := by
  refine ⟨fun P Q h => Hadic.FormalSeries.toPowerSeries.injective (PowerSeries.ext fun d => ?_),
    fun M => ⟨Hadic.FormalSeries.toPowerSeries.symm (mk fun d => M.map (coeff d)), ?_⟩⟩
  · ext a b
    rw [← coeff_seriesMatrix, ← coeff_seriesMatrix]
    exact congrArg (coeff d) (congrFun (congrFun h a) b)
  · ext a b d
    change coeff d (seriesMatrix _ a b) = _
    rw [coeff_seriesMatrix, RingEquiv.apply_symm_apply, coeff_mk, Matrix.map_apply]

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {t : ℂ⟦X⟧} {𝔥 : LieSubalgebra ℂ g}
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ g] in
/-- Through a lift, series equal modulo `h` have images equal modulo `h` in every representation
by matrices of power series. -/
theorem map_constantCoeff_eq_of_constantCoeff_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ⟦X⟧] Matrix κ κ ℂ⟦X⟧)
    {a a' : Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}
    (h : constantCoeff (Hadic.FormalSeries.toPowerSeries a) =
      constantCoeff (Hadic.FormalSeries.toPowerSeries a')) :
    (φ a).map constantCoeff = (φ a').map constantCoeff := by
  obtain ⟨z, hz⟩ := Hadic.FormalSeries.exists_eq_smul_of_constantCoeff_eq_zero (k := ℂ)
    (a := a - a') (by rw [map_sub, map_sub, h, sub_self])
  rw [sub_eq_iff_eq_add.1 hz, map_add, map_smul, Matrix.map_add _ (map_add _),
    add_eq_right]
  ext i j
  simp

/-- The reduction of a representation of `U_h` through a lift. -/
def reducedRep {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (Λ : UhB ℂ C t →ₐ[ℂ⟦X⟧] Matrix κ κ ℂ⟦X⟧) : g →ₗ⁅ℂ⁆ Module.End ℂ (κ → ℂ) where
  toFun x := Matrix.toLinAlgEquiv' ((Λ (ψ.symm (Hadic.FormalSeries.const
    (UniversalEnvelopingAlgebra.ι ℂ x)))).map constantCoeff)
  map_add' x y := by
    rw [map_add, map_add, map_add, map_add, Matrix.map_add _ (map_add _), map_add]
  map_smul' c x := by
    rw [map_smul (UniversalEnvelopingAlgebra.ι ℂ), Hadic.FormalSeries.const_smul, map_smul,
      map_smul, RingHom.id_apply, ← map_smul]
    congr 1 with i j
    simp
  map_lie' {x y} := by
    rw [UniversalEnvelopingAlgebra.const_ι_lie, map_sub, map_sub, map_mul, map_mul, map_mul,
      map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, map_sub, map_mul,
      map_mul, LieRing.of_associative_ring_bracket]

omit [FiniteDimensional ℂ g] [Fintype I] [DecidableEq I] in
/-- The reduction at a generator that lifts an element of `g`. -/
theorem reducedRep_of_constantCoeff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (Λ : UhB ℂ C t →ₐ[ℂ⟦X⟧] Matrix κ κ ℂ⟦X⟧) {u : UhB ℂ C t} {x : g}
    (h : constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ u)) =
      UniversalEnvelopingAlgebra.ι ℂ x) :
    reducedRep ψ Λ x = Matrix.toLinAlgEquiv' ((Λ u).map constantCoeff) := by
  refine congrArg Matrix.toLinAlgEquiv' ?_
  have h2 := map_constantCoeff_eq_of_constantCoeff_eq (Λ.comp ψ.symm.toAlgHom) (a' := ψ u)
    (a := Hadic.FormalSeries.const (UniversalEnvelopingAlgebra.ι ℂ x))
    (by rw [Hadic.FormalSeries.toPowerSeries_const, constantCoeff_C, h])
  simpa using h2

omit [DecidableEq I] in
/-- **The deformation of an irreducible representation with a highest weight.**  It is conjugate,
in a basis of vectors that the generators give, to the lattice of the simple module of the same
highest weight. -/
theorem exists_envelopeAction_conj_latticeRep (b : LieAlgebra.Basis I 𝔥)
    [LieAlgebra.IsKilling ℂ g]
    {ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}
    (hψ : IsKillingLinkValue.IsLift b ψ) {d : ℕ} {a₀ : Fin d} {y : Fin d → I → ℤ} {x : I → ℕ}
    (Λ : UhB ℂ C t →ₐ[ℂ⟦X⟧] Matrix (Fin d) (Fin d) ℂ⟦X⟧)
    (hy : ∀ i, y a₀ i = x i) (huniq : ∀ j, (∀ i, y j i = x i) → j = a₀)
    (hH : ∀ i, Λ (UhB.H ℂ C t i) = Matrix.diagonal fun j => ((y j i : ℤ) : ℂ⟦X⟧))
    (hE : ∀ i j, Λ (UhB.E ℂ C t i) j a₀ = 0)
    (hF : ∀ j, ∃ w : List I, ((w.map fun i => Λ (UhB.F ℂ C t i)).prod).mulVec (Pi.single a₀ 1) =
      Pi.single j 1)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hirr : ∀ U : Submodule ℂ W, (∀ z, ∀ u ∈ U, σ z u ∈ U) → U = ⊥ ∨ U = ⊤) {v : W} (hv : v ≠ 0)
    (hev : ∀ i, σ (b.e i) v = 0) (hhv : ∀ i, σ (b.h i) v = (x i : ℂ) • v) :
    ∃ (β : Module.Basis (Fin d) ℂ W) (T : (Matrix (Fin d) (Fin d) ℂ⟦X⟧)ˣ),
      ∀ u, envelopeAction ((LinearMap.toMatrixAlgEquiv β).toAlgHom.comp
          (UniversalEnvelopingAlgebra.lift ℂ σ)) ψ u = T.val * Λ u * T.inv := by
  classical
  set σ₀ := reducedRep ψ Λ
  have hh0 : ∀ i, σ₀ (b.h i) = Matrix.toLinAlgEquiv'
      (Matrix.diagonal fun j => ((y j i : ℤ) : ℂ)) := fun i => by
    rw [reducedRep_of_constantCoeff ψ Λ (hψ.2.2 i), hH, Matrix.diagonal_map (map_zero _)]
    simp
  have hsingle : ∀ j : Fin d, ((constantCoeff : ℂ⟦X⟧ →+* ℂ) ∘ (Pi.single j (1 : ℂ⟦X⟧))) =
      Pi.single j (1 : ℂ) := fun j => funext fun l => by
    by_cases h : l = j <;> simp [h]
  have hgen : Submodule.span ℂ (Set.range fun w : List I =>
      (w.map fun i => σ₀ (b.f i)).prod (Pi.single a₀ (1 : ℂ))) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨w, hw⟩ := hF j
    refine Submodule.subset_span ⟨w, ?_⟩
    show (w.map fun i => σ₀ (b.f i)).prod (Pi.single a₀ (1 : ℂ)) = Pi.basisFun ℂ (Fin d) j
    rw [show (w.map fun i => σ₀ (b.f i)) =
        (w.map fun i => (Λ (UhB.F ℂ C t i)).map constantCoeff).map Matrix.toLinAlgEquiv' by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => reducedRep_of_constantCoeff ψ Λ (hψ.2.1 i),
      ← map_list_prod, Matrix.toLinAlgEquiv'_apply, Pi.basisFun_apply, ← hsingle, ← hsingle, ← hw,
      show (w.map fun i => (Λ (UhB.F ℂ C t i)).map constantCoeff).prod =
        ((w.map fun i => Λ (UhB.F ℂ C t i)).prod).map constantCoeff by
        rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_map]; rfl]
    exact funext fun l => (RingHom.map_mulVec _ _ _ l).symm
  obtain ⟨e, he⟩ := b.exists_linearEquiv_of_highest σ₀ σ (fun i => (x i : ℂ))
    (v := Pi.single a₀ 1) (by simp) hv
    (fun i => by
      rw [reducedRep_of_constantCoeff ψ Λ (hψ.1 i), Matrix.toLinAlgEquiv'_apply,
        Matrix.mulVec_single_one]
      funext l
      simp [hE i l])
    (fun i => by
      rw [hh0, Matrix.toLinAlgEquiv'_apply]
      funext l
      rw [Matrix.mulVec_diagonal]
      by_cases h : l = a₀
      · simp [h, hy i]
      · simp [h])
    hgen
    (fun u hu => Submodule.mem_span_singleton.2 ⟨u a₀, funext fun l => by
      by_cases h : l = a₀
      · simp [h]
      · rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
        by_contra hl
        refine h (huniq l fun i => ?_)
        have h1 := congrFun (hu i) l
        rw [hh0, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
          smul_eq_mul] at h1
        exact_mod_cast mul_right_cancel₀ (Ne.symm hl) h1⟩)
    hev hhv hirr
  let β : Module.Basis (Fin d) ℂ W := (Pi.basisFun ℂ (Fin d)).map e
  let mat := LinearMap.toMatrixAlgEquiv β
  let S := AlgEquiv.ofBijective (seriesMatrixHom (Fin d)) (bijective_seriesMatrix (Fin d))
  obtain ⟨P, -, hP⟩ := UniversalEnvelopingAlgebra.exists_unit_conj_rep σ
    ((Hadic.FormalSeries.map mat.symm.toAlgHom).comp
      (S.symm.toAlgHom.comp (Λ.comp ψ.symm.toAlgHom))) fun z => by
    show constantCoeff (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.map mat.symm.toAlgHom
      (S.symm (Λ (ψ.symm (Hadic.FormalSeries.const (UniversalEnvelopingAlgebra.ι ℂ z))))))) = _
    set M := Λ (ψ.symm (Hadic.FormalSeries.const (UniversalEnvelopingAlgebra.ι ℂ z))) with hM
    rw [Hadic.FormalSeries.toPowerSeries_map, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, ← map_constantCoeff_seriesMatrix]
    rw [show seriesMatrix (S.symm M) = M from S.apply_symm_apply M]
    refine mat.injective ((mat.apply_symm_apply _).trans ?_)
    ext p q
    rw [LinearMap.toMatrixAlgEquiv_apply, Module.Basis.map_apply, ← he, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      show σ₀ z = Matrix.toLinAlgEquiv' (M.map constantCoeff) from rfl,
      Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  let Q : (Matrix (Fin d) (Fin d) ℂ⟦X⟧)ˣ := Units.map
    ((seriesMatrixHom (Fin d)).comp (Hadic.FormalSeries.map mat.toAlgHom)).toMonoidHom P
  refine ⟨β, Q⁻¹, fun u => ?_⟩
  have h := congrArg ((seriesMatrixHom (Fin d)).comp (Hadic.FormalSeries.map mat.toAlgHom))
    (hP (ψ u))
  rw [map_mul, map_mul] at h
  have e1 : ((seriesMatrixHom (Fin d)).comp (Hadic.FormalSeries.map mat.toAlgHom))
      (Hadic.FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ σ) (ψ u)) =
      envelopeAction (mat.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ σ)) ψ u := by
    ext a a' n
    rw [coeff_envelopeAction]
    change coeff n (seriesMatrix (Hadic.FormalSeries.map mat.toAlgHom
      (Hadic.FormalSeries.map (UniversalEnvelopingAlgebra.lift ℂ σ) (ψ u))) a a') = _
    rw [coeff_seriesMatrix, Hadic.FormalSeries.toPowerSeries_map,
      Hadic.FormalSeries.toPowerSeries_map, coeff_map, coeff_map]
    rfl
  have e2 : ((seriesMatrixHom (Fin d)).comp (Hadic.FormalSeries.map mat.toAlgHom))
      (((Hadic.FormalSeries.map mat.symm.toAlgHom).comp
        (S.symm.toAlgHom.comp (Λ.comp ψ.symm.toAlgHom))) (ψ u)) = Λ u := by
    have hid : ∀ X' : Hadic.FormalSeries (Matrix (Fin d) (Fin d) ℂ),
        Hadic.FormalSeries.map mat.toAlgHom (Hadic.FormalSeries.map mat.symm.toAlgHom X') = X' :=
      fun X' => Hadic.FormalSeries.toPowerSeries.injective (PowerSeries.ext fun n => by
        simp [Hadic.FormalSeries.toPowerSeries_map])
    simp only [AlgHom.comp_apply, hid]
    change S (S.symm (Λ (ψ.symm (ψ u)))) = _
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  rw [e1, e2] at h
  change envelopeAction (mat.toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ σ)) ψ u =
    (Q⁻¹).val * Λ u * Q.val
  rw [Matrix.mul_assoc, show Λ u * Q.val = Q.val * _ from h, ← Matrix.mul_assoc, Q.inv_mul,
    Matrix.one_mul]

end QuantumInvariant
