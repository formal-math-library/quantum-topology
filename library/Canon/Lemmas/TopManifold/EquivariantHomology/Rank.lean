/-
The homology of a covering of a compact manifold has finite rank.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.Generating
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveCohomology
import Canon.Lemmas.TopologicalFour.LTwoSignature.PairCocycle
import Canon.Lemmas.TopologicalFour.LTwoSignature.PolyTorsionFree
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Finite rank of the homology of a covering

Let a compact manifold `V` carry a cocycle with values in a group `Γ` with Følner sets.  The chains
of the covering modulo boundaries carry a tautological twisted cocycle.  It passes, up to a
coboundary, through the finitely many tuples of a fine nerve, so all homology classes lie in a
finitely generated module over `ℤ[Γ]`, and more of them than there are generators are dependent.

## Main results

* `TopManifold.EquivariantHomology.exists_isGenerating`: finitely many cycles generate the homology
  up to nonzero factors.
-/

open CategoryTheory Simplicial AlgebraicTopology
open TopManifold.IsEquivariantL2Signature
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo

noncomputable section

namespace TopManifold.EquivariantHomology

section Act

variable (R : Type) [CommRing R] (Γ : Type) [Group Γ] (M : Type*) [AddCommGroup M]
  [Module (MonoidAlgebra R Γ) M]

/-- A group element acts on a module over the group ring. -/
def moduleAct : Γ →* AddMonoid.End M :=
  (Module.toAddMonoidEnd (MonoidAlgebra R Γ) M).toMonoidHom.comp (MonoidAlgebra.of R Γ)

variable {Γ M} in
/-- The action is that of the group ring. -/
@[simp] theorem moduleAct_apply (g : Γ) (m : M) :
    moduleAct R Γ M g m = MonoidAlgebra.single g (1 : R) • m := rfl

end Act

section Span

variable {R : Type} [CommRing R] {Γ : Type} [Group Γ] {M : Type*} [AddCommGroup M]
  [Module (MonoidAlgebra R Γ) M] {S : Submodule (MonoidAlgebra R Γ) M}

/-- The values of a twisted pullback lie in the module that the cochain generates. -/
theorem pullback_mem {X I J : Type} (c : X → X → Γ) (p : I → X) (q : J → X)
    (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) {φ : J → M} (hφ : ∀ j, φ j ∈ S) (i : I) :
    pullback (moduleAct R Γ M) c p q D φ i ∈ S :=
  Submodule.sum_mem _ fun j _ => zsmul_mem (S.smul_mem _ (hφ j)) _

/-- The values of a twisted cochain on chains lie in the module that it generates. -/
theorem ev_mem {X : Type} [TopologicalSpace X] {n : ℕ} {φ : Twisted.Simplex X n → M}
    (hφ : ∀ σ, φ σ ∈ S) (d : Twisted.Chain X Γ n) : Twisted.ev (moduleAct R Γ M) φ d ∈ S := by
  rw [Twisted.ev, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun p _ => zsmul_mem (S.smul_mem _ (hφ p.1)) _

end Span

section Coboundary

variable {R : Type} [CommRing R] {Γ : Type} [Group Γ] {M : Type*} [AddCommGroup M]
  [Module (MonoidAlgebra R Γ) M] {V : Type} [TopologicalSpace V] {a : singularCochain V Γ 1} {n : ℕ}

/-- The coboundary of a twisted cochain is its value on boundaries. -/
theorem linearCombination_cobdry (ha : IsGroupCocycle a) (φ : Twisted.Simplex V n → M)
    (c : CoverChain R V Γ (n + 1)) :
    Finsupp.linearCombination (MonoidAlgebra R Γ) (Twisted.cobdry (moduleAct R Γ M) a φ) c =
      Finsupp.linearCombination (MonoidAlgebra R Γ) φ (coverBoundary R a n c) := by
  rw [coverBoundary, Finsupp.linearCombination_linearCombination]
  refine congrArg (fun f => Finsupp.linearCombination (MonoidAlgebra R Γ) f c) (funext fun σ => ?_)
  rw [Twisted.cobdry, Twisted.bdryOne, map_sum, Fin.sum_univ_succ, simplexBoundary, map_add,
    map_sum, Finsupp.linearCombination_single]
  simp only [map_zsmul, Twisted.ev_single, moduleAct_apply, Finsupp.linearCombination_single]
  congr 1
  · rw [Fin.val_zero, pow_zero, one_smul, label_toMap_vertex σ 0 ((0 : Fin (n + 2)).succAbove 0)
      (Fin.zero_le _), Fin.succAbove_zero, Fin.succ_zero_eq_one]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [label_toMap_vertex σ 0 (i.succ.succAbove 0) (Fin.zero_le _), Fin.succ_succAbove_zero,
      edgeValue_self ha, ← MonoidAlgebra.one_def, one_smul]

/-- The boundary of a boundary is zero. -/
theorem coverBoundary_coverBoundary (ha : IsGroupCocycle a) (c : CoverChain R V Γ (n + 2)) :
    coverBoundary R a n (coverBoundary R a (n + 1) c) = 0 := by
  let φ : Twisted.Simplex V n → CoverChain R V Γ n := fun σ => Finsupp.single σ 1
  have hφ : ∀ c, Finsupp.linearCombination (MonoidAlgebra R Γ) φ c = c := fun c => by
    rw [Finsupp.linearCombination_apply]
    simp [φ]
  rw [← hφ (coverBoundary R a n _), ← linearCombination_cobdry ha, ← linearCombination_cobdry ha,
    Twisted.cobdry_cobdry _ (isCocycle_of_isGroupCocycle ha)]
  simp

/-- **The classes of cycles lie in a finitely generated module**: on a compact manifold the chains
modulo boundaries have a finite family whose span contains all cycles. -/
theorem exists_finite_span [CompactSpace V] [Nonempty V] {m : ℕ} (hV : IsTopologicalManifold m V)
    (ha : IsGroupCocycle a) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (u : J → CoverChain R V Γ (n + 1) ⧸ LinearMap.range (coverBoundary R a (n + 1))),
      ∀ y, coverBoundary R a n y = 0 →
        Submodule.Quotient.mk y ∈ Submodule.span (MonoidAlgebra R Γ) (Set.range u) := by
  have := hV.2.1
  have := hV.1
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have ha' := isCocycle_of_isGroupCocycle ha
  obtain ⟨ρ, hρ, c, hc, hac⟩ := exists_pairCocycle hV ha'
  obtain ⟨N⟩ := exists_nerve hV (show 0 < ρ / 8 by positivity)
  set M := CoverChain R V Γ (n + 1) ⧸ LinearMap.range (coverBoundary R a (n + 1))
  let φ : Twisted.Simplex V (n + 1) → M := fun σ => Submodule.Quotient.mk (Finsupp.single σ 1)
  have hφ : ∀ c, Finsupp.linearCombination (MonoidAlgebra R Γ) φ c = Submodule.Quotient.mk c :=
    fun c => by
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c c' h h' => rw [map_add, h, h', Submodule.Quotient.mk_add]
      | single σ r =>
        rw [Finsupp.linearCombination_single, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
          smul_eq_mul, mul_one]
  have hd : Twisted.cobdry (moduleAct R Γ M) a φ = 0 := funext fun σ => by
    have h := linearCombination_cobdry ha φ (Finsupp.single σ (1 : MonoidAlgebra R Γ))
    rw [Finsupp.linearCombination_single, one_smul, hφ] at h
    exact h.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩)
  obtain ⟨ψ, hψ⟩ := N.exists_extendCochain_restrictCochain (act := moduleAct R Γ M)
    (show 0 < ρ / 8 by positivity) (by linarith) hc hac ha' hd
  refine ⟨N.Tuple (n + 1), inferInstance, N.restrictCochain (moduleAct R Γ M) c φ, fun y hy => ?_⟩
  have h1 := linearCombination_cobdry ha ψ y
  rw [hy, map_zero] at h1
  have h2 : Finsupp.linearCombination (MonoidAlgebra R Γ)
      (N.extendCochain (moduleAct R Γ M) c a (N.restrictCochain (moduleAct R Γ M) c φ)) y =
        Submodule.Quotient.mk y := by
    rw [hψ, ← hφ y]
    have : ∀ f g : Twisted.Simplex V (n + 1) → M, Finsupp.linearCombination (MonoidAlgebra R Γ)
        (f + g) y = Finsupp.linearCombination (MonoidAlgebra R Γ) f y +
          Finsupp.linearCombination (MonoidAlgebra R Γ) g y := fun f g => by
      simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
    rw [this, h1, add_zero]
  rw [← h2, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
  exact ev_mem (fun σ => pullback_mem c _ _ _
    (fun j => Submodule.subset_span (Set.mem_range_self j)) _) _

end Coboundary

section Rank

variable {Γ : Type} [Group Γ]

/-- A rational element of the group ring has an integral multiple. -/
theorem exists_zsmul_eq_mapRingHom (x : MonoidAlgebra ℚ Γ) : ∃ d ≠ (0 : ℤ), ∃ y : MonoidAlgebra ℤ Γ,
    MonoidAlgebra.mapRingHom Γ (Int.castRingHom ℚ) y = d • x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add x x' h h' =>
    obtain ⟨d, hd, y, hy⟩ := h
    obtain ⟨d', hd', y', hy'⟩ := h'
    refine ⟨d * d', mul_ne_zero hd hd', d' • y + d • y', ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hy, hy', smul_add, mul_smul, mul_smul, smul_comm d' d x]
  | single g q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, MonoidAlgebra.single g q.num, ?_⟩
    rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.smul_single]
    refine congrArg _ ?_
    rw [zsmul_eq_mul, mul_comm]
    exact_mod_cast (Rat.mul_den_eq_num q).symm

/-- More rows than columns over the integral group ring are dependent. -/
theorem exists_int_vecMul_eq_zero (hΓ : HasFolnerSets Γ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card κ < Fintype.card ι) (M : Matrix ι κ (MonoidAlgebra ℤ Γ)) :
    ∃ x : ι → MonoidAlgebra ℤ Γ, x ≠ 0 ∧ Matrix.vecMul x M = 0 := by
  classical
  set f := MonoidAlgebra.mapRingHom Γ (Int.castRingHom ℚ)
  have hf : Function.Injective f := MonoidAlgebra.map_injective _ Int.cast_injective
  obtain ⟨x, hx, hx0⟩ := exists_vecMul_eq_zero hΓ hcard (M.map f)
  choose d hd y hy using fun i => exists_zsmul_eq_mapRingHom (x i)
  have hy' : ∀ i, f ((∏ j ∈ Finset.univ.erase i, d j) • y i) = (∏ j, d j) • x i := fun i => by
    rw [map_zsmul, hy, smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨fun i => (∏ j ∈ Finset.univ.erase i, d j) • y i, fun h => hx (funext fun i => ?_),
    funext fun j => hf ?_⟩
  · have h1 := hy' i
    rw [congrFun h i, Pi.zero_apply, map_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => hd j)
  · have h0 : ∑ i, x i * f (M i j) = 0 := congrFun hx0 j
    rw [Pi.zero_apply, map_zero, Matrix.vecMul, dotProduct, map_sum]
    refine (Finset.sum_congr rfl fun i _ => (map_mul f _ _).trans ?_).trans
      ((Finset.smul_sum (r := ∏ j, d j)).symm.trans ((congrArg _ h0).trans (smul_zero _)))
    rw [hy', smul_mul_assoc]

variable {V : Type} [TopologicalSpace V] {a : singularCochain V Γ 1}

/-- **Finite rank**: on a compact manifold finitely many cycles of the covering generate its
homology up to nonzero factors. -/
theorem exists_isGenerating [CompactSpace V] {m : ℕ} (hV : IsTopologicalManifold m V)
    (hΓ : HasFolnerSets Γ) (ha : IsGroupCocycle a) (n : ℕ) :
    ∃ (k : ℕ) (x : Fin k → CoverChain ℤ V Γ (n + 1)), IsGenerating ℤ a x := by
  classical
  rcases isEmpty_or_nonempty V with hE | hne
  · have : IsEmpty ((TopCat.toSSet.obj (TopCat.of V)) _⦋n + 1⦌) :=
      ⟨fun σ => isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))⟩
    exact ⟨0, Fin.elim0, fun i => i.elim0, fun y _ => ⟨1, one_ne_zero, 0, 0, Subsingleton.elim _ _⟩⟩
  obtain ⟨J, _, u, hu⟩ := exists_finite_span (R := ℤ) hV ha n
  let P : ℕ → Prop := fun k => ∃ x : Fin k → CoverChain ℤ V Γ (n + 1),
    (∀ i, coverBoundary ℤ a n (x i) = 0) ∧ ∀ d : Fin k → MonoidAlgebra ℤ Γ,
      ∑ i, d i • x i ∈ LinearMap.range (coverBoundary ℤ a (n + 1)) → d = 0
  have hP : ¬P (Fintype.card J + 1) := by
    rintro ⟨x, hx, hd⟩
    choose M hM using fun i =>
      (Submodule.mem_span_range_iff_exists_fun (MonoidAlgebra ℤ Γ)).1 (hu (x i) (hx i))
    obtain ⟨d, hd0, hdM⟩ := exists_int_vecMul_eq_zero hΓ (by simp) M
    refine hd0 (hd d ((Submodule.Quotient.mk_eq_zero _).1 ?_))
    rw [← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply, ← hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul, show ∑ i, d i * M i j = 0 from congrFun hdM j, zero_smul]
  obtain ⟨k, ⟨x, hx, hd⟩, hk⟩ : ∃ k, P k ∧ ¬P (k + 1) := by
    by_contra! h
    have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun d _ => funext fun i => i.elim0⟩
    exact hP (Nat.rec (motive := P) h0 h _)
  refine ⟨k, x, hx, fun y hy => ?_⟩
  by_contra! h
  refine hk ⟨Fin.cons y x, Fin.cases hy hx, fun d h1 => ?_⟩
  rw [Fin.sum_univ_succ] at h1
  simp only [Fin.cons_zero, Fin.cons_succ] at h1
  have h0 : d 0 = 0 := by
    by_contra h0
    obtain ⟨w, hw⟩ := h1
    exact h (d 0) h0 (fun i => -d i.succ) w (by simp [hw])
  rw [h0, zero_smul, zero_add] at h1
  exact funext (Fin.cases h0 fun i => congrFun (hd _ h1) i)

end Rank

end TopManifold.EquivariantHomology

end
