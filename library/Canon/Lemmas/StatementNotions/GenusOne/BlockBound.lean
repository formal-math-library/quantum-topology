/-
The ranks of blocks from below.
-/
import Canon.Lemmas.StatementNotions.GenusOne.AbsolutelySimple
import Canon.Lemmas.StatementNotions.GenusOne.TorusBlocks
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.GroupTheory.CosetCover

/-!
# The ranks of blocks from below

An algebra over a ring `R` is a block over a root `c` of a point `s` of a torus if the germs that
the stabiliser of `c` fixes act on it, and those that the stabiliser of `s` fixes act by elements of
`R`.  Its modules over the algebraically closed extensions of `R` have large dimensions, as all the
germs act on them by scalars: this bounds the rank of the block from below.

## Main result

* `StatementNotions.GenusOne.sq_mul_finrank_le`
-/

open Module Multiplicative TensorProduct

noncomputable section

universe u

namespace StatementNotions.GenusOne

/-- A finite free algebra that is not zero spans the matrices over an algebraically closed field. -/
private theorem exists_matrices {R Ω B : Type u} [CommRing R] [Field Ω] [IsAlgClosed Ω]
    [Algebra R Ω] [Ring B] [Nontrivial B] [Algebra R B] [Module.Free R B] [Module.Finite R B] :
    ∃ (m : ℕ) (ρ : B →+* Matrix (Fin m) (Fin m) Ω), m ≠ 0 ∧
      (∀ r, ρ (algebraMap R B r) = algebraMap Ω _ (algebraMap R Ω r)) ∧
      Submodule.span Ω (Set.range ρ) = ⊤ := by
  have : Nontrivial R := (algebraMap R Ω).domain_nontrivial
  let T := Ω ⊗[R] B
  have : Nontrivial T := by
    let b := Module.Free.chooseBasis R B
    have : Nonempty (Module.Free.ChooseBasisIndex R B) := b.index_nonempty
    exact (b.baseChange Ω).repr.toEquiv.nontrivial
  let μ : B →+* End Ω T := (Algebra.lmul Ω T).toRingHom.comp
    (Algebra.TensorProduct.includeRight : B →ₐ[R] T).toRingHom
  obtain ⟨N, ⟨hN, hμ⟩, hmin⟩ := wellFounded_lt.has_min
    {N : Submodule Ω T | N ≠ ⊥ ∧ ∀ b, ∀ t ∈ N, μ b t ∈ N} ⟨⊤, top_ne_bot, fun _ _ _ => trivial⟩
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN
  let σ : B →+* End Ω N :=
    { toFun := fun b => (μ b).restrict (hμ b)
      map_one' := LinearMap.ext fun v => Subtype.ext <| LinearMap.congr_fun (map_one μ) v.1
      map_mul' := fun f g => LinearMap.ext fun v => Subtype.ext <|
        LinearMap.congr_fun (map_mul μ f g) v.1
      map_zero' := LinearMap.ext fun v => Subtype.ext <| LinearMap.congr_fun (map_zero μ) v.1
      map_add' := fun f g => LinearMap.ext fun v => Subtype.ext <|
        LinearMap.congr_fun (map_add μ f g) v.1 }
  have hσ : Submodule.span Ω (Set.range σ) = ⊤ := span_range_eq_top fun N' hN' h => by
    have h1 : N'.map N.subtype = N := by
      refine eq_of_le_of_not_lt (Submodule.map_subtype_le N N') (hmin _ ⟨?_, ?_⟩)
      · exact fun h0 => hN' (Submodule.map_injective_of_injective N.subtype_injective
          (h0.trans (Submodule.map_bot _).symm))
      · rintro b - ⟨t, ht, rfl⟩
        exact ⟨σ b t, h b t ht, rfl⟩
    exact Submodule.map_injective_of_injective N.subtype_injective
      (h1.trans (Submodule.map_subtype_top N).symm)
  let e := LinearMap.toMatrixAlgEquiv (finBasis Ω N)
  refine ⟨finrank Ω N, e.toRingEquiv.toRingHom.comp σ, finrank_pos.ne', fun r => ?_, ?_⟩
  · refine (congrArg e (LinearMap.ext fun v => Subtype.ext ?_ :
      σ (algebraMap R B r) = algebraMap Ω _ (algebraMap R Ω r))).trans (e.commutes _)
    change (1 : Ω) ⊗ₜ[R] algebraMap R B r * v.1 = algebraMap R Ω r • v.1
    rw [← Algebra.TensorProduct.algebraMap_apply', algebraMap_smul, Algebra.smul_def]
  · have h := congrArg (Submodule.map e.toLinearMap) hσ
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top] at h
    exact h.trans (LinearMap.range_eq_top.2 e.surjective)

variable {k Λ : Type*} [Field k] [CharZero k] [AddCommGroup Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W]
  {s c : Multiplicative Λ →* kˣ} {l : ℕ}

/-- The germs that the stabiliser of `c` fixes act by scalars through an element of the stabiliser
of `s`. -/
private theorem exists_forall_eq_smul (hc : c ^ l = s) {Ω D : Type*} [Field Ω]
    [Algebra (torusGerm k Λ) Ω] [Ring D] [Nontrivial D] [Algebra Ω D] [Algebra.IsCentral Ω D]
    (σ : stableGerms W c →+* D) (hσ : ∀ a d, Commute (σ a) d)
    (hs : ∀ y : stableGerms W s, σ (Subalgebra.inclusion (stableGerms_le W hc) y) =
      algebraMap Ω D (algebraMap (torusGerm k Λ) Ω y)) :
    ∃ w : pointStabiliser W s, ∀ a,
      σ a = algebraMap Ω D (algebraMap (torusGerm k Λ) Ω (w • (a : torusGerm k Λ))) := by
  have : Infinite k := .of_injective ((↑) : ℕ → k) Nat.cast_injective
  let := Fintype.ofFinite (pointStabiliser W s)
  have : Algebra.IsInvariant (stableGerms W s) (torusGerm k Λ) (pointStabiliser W s) :=
    ⟨fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hk (r : k) : σ (algebraMap k _ r) =
      algebraMap Ω D (algebraMap (torusGerm k Λ) Ω (algebraMap k _ r)) := hs (algebraMap k _ r)
  let p (w : pointStabiliser W s) : Submodule k (stableGerms W c) :=
    { carrier := {a | σ a =
        algebraMap Ω D (algebraMap (torusGerm k Λ) Ω (w • (a : torusGerm k Λ)))}
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at *
        rw [map_add, ha, hb, ← map_add, ← map_add, ← smul_add]
        rfl
      zero_mem' := by simp
      smul_mem' := fun r a ha => by
        rw [Set.mem_ofPred_eq] at *
        rw [Algebra.smul_def, map_mul, ha, hk, ← map_mul, ← map_mul]
        congr 2
        exact ((smul_mul' w (algebraMap k (torusGerm k Λ) r) a).trans
          (congrArg (· * w • (a : torusGerm k Λ)) (torusGerm.smul_algebraMap_self w.1 r))).symm }
  obtain ⟨w, hw⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) <| by
    refine Set.eq_univ_of_forall fun a => Set.mem_iUnion.2 ?_
    obtain ⟨z, hz⟩ : ∃ z, algebraMap Ω D z = σ a :=
      Algebra.mem_bot.1 <| Algebra.IsCentral.out <| Subalgebra.mem_center_iff.2 fun d =>
        (hσ a d).eq.symm
    obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 (Algebra.IsInvariant.charpoly_mem_lifts
      (stableGerms W s) (torusGerm k Λ) (pointStabiliser W s) a)
    let can := algebraMap (torusGerm k Λ) Ω
    let i : stableGerms W s →+* stableGerms W c :=
      (Subalgebra.inclusion (stableGerms_le W hc)).toRingHom
    have h1 : P.eval₂ i a = 0 := by
      refine Subtype.ext ((Polynomial.hom_eval₂ P i (stableGerms W c).val.toRingHom a).trans ?_)
      refine Eq.trans ?_ (MulSemiringAction.eval_charpoly (pointStabiliser W s) (a : torusGerm k Λ))
      rw [← hP, Polynomial.eval_map]
      rfl
    have h2 : P.eval₂ (can.comp (algebraMap (stableGerms W s) _)) z = 0 := by
      refine (algebraMap Ω D).injective ?_
      rw [map_zero, Polynomial.hom_eval₂, hz, ← map_zero σ, ← h1, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext fun y => (hs y).symm
    rw [← Polynomial.eval₂_map, hP, MulSemiringAction.charpoly_eq, Polynomial.eval₂_finsetProd,
      Finset.prod_eq_zero_iff] at h2
    obtain ⟨w, -, hw⟩ := h2
    refine ⟨w, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at hw
    exact hz.symm.trans (congrArg _ hw)
  exact ⟨w, fun a => (hw ▸ Submodule.mem_top : a ∈ p w)⟩

/-- **The rank of a block from below.** The algebra `B` over `R` belongs to a root `c` of a point
`s` of the torus, and `d` is a lower bound of the dimensions of its modules over extensions of `R`.
The field `L` is generated by the germs over the fractions of `R`. -/
theorem sq_mul_finrank_le (hc : c ^ l = s) {n : ℕ}
    (e : Basis (Fin n) (stableGerms W c) (torusGerm k Λ))
    {R L B : Type u} [CommRing R] [IsDomain R] [Field L] [Algebra R L] [FaithfulSMul R L]
    [Algebra.IsAlgebraic R L] [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    [Algebra (torusGerm k Λ) L] (hint : ∀ u : L, IsIntegral R u → ∃ (m : ℕ) (a : Fin m → R)
      (g : Fin m → torusGerm k Λ), u = ∑ i, algebraMap R L (a i) * algebraMap _ L (g i))
    [Ring B] [Nontrivial B] [Algebra R B] [Module.Free R B] [Module.Finite R B]
    [Algebra (stableGerms W c) B]
    (hB : ∀ y : stableGerms W s, ∃ r : R, algebraMap R L r = algebraMap (torusGerm k Λ) L y ∧
      algebraMap R B r = algebraMap (stableGerms W c) B
        (Subalgebra.inclusion (stableGerms_le W hc) y))
    {d : ℕ} (hd : ∀ (E V : Type u) [Field E] [Algebra R E] [FaithfulSMul R E] [AddCommGroup V]
      [Module E V] [FiniteDimensional E V] [Nontrivial V] (ρ : B →+* End E V),
      (∀ r, ρ (algebraMap R B r) = algebraMap R E r • 1) → d ≤ finrank E V) :
    d ^ 2 * finrank (FractionRing R) L ≤ n * finrank R B := by
  let Ω := AlgebraicClosure L
  let Q := FractionRing R
  have : FaithfulSMul R Ω := .trans R L Ω
  obtain ⟨m, ρ, hm, hR, hρ⟩ := exists_matrices (R := R) (Ω := Ω) (B := B)
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  let D := Matrix (Fin m) (Fin m) Ω
  have hdm : d ≤ m := by
    have h := hd Ω (Fin m → Ω) ((Matrix.toLinAlgEquiv' (R := Ω)).toRingEquiv.toRingHom.comp ρ)
      fun r => (congrArg Matrix.toLinAlgEquiv' (hR r)).trans (AlgEquiv.commutes _ _)
    simpa using h
  obtain ⟨w, hw⟩ := exists_forall_eq_smul hc (Ω := Ω) (ρ.comp (algebraMap (stableGerms W c) B))
    (fun a d => by
      have h : d ∈ Submodule.span Ω (Set.range ρ) := hρ ▸ Submodule.mem_top
      induction h using Submodule.span_induction with
      | mem d hd =>
        obtain ⟨b, rfl⟩ := hd
        exact (Algebra.commute_algebraMap_left a b).map ρ
      | zero => exact Commute.zero_right _
      | add _ _ _ _ h h' => exact h.add_right h'
      | smul r _ _ h => exact h.smul_right r) fun y => by
    obtain ⟨r, hr, hr'⟩ := hB y
    rw [RingHom.comp_apply, ← hr', hR, IsScalarTower.algebraMap_apply R L Ω, hr,
      ← IsScalarTower.algebraMap_apply (torusGerm k Λ) L Ω]
  let b := Module.Free.chooseBasis R B
  let can := algebraMap (torusGerm k Λ) L
  let v (j : Fin n × Module.Free.ChooseBasisIndex R B) : D := can (w • e j.1) • ρ (b j.2)
  let C : Submodule Q D := Submodule.span Q (Set.range v)
  have hRC (r : R) {t : D} (ht : t ∈ C) : algebraMap R L r • t ∈ C := by
    rw [IsScalarTower.algebraMap_apply R Q L, algebraMap_smul]
    exact C.smul_mem _ ht
  have hC₀ (j : Fin n) (f : B) : can (w • e j) • ρ f ∈ C := by
    have hf : f ∈ Submodule.span R (Set.range b) := b.span_eq ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i, rfl⟩ := hf
      exact Submodule.subset_span ⟨(j, i), rfl⟩
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add, smul_add]; exact C.add_mem h h'
    | smul r f _ h =>
      rw [Algebra.smul_def r f, map_mul, hR, IsScalarTower.algebraMap_apply R L Ω,
        ← IsScalarTower.algebraMap_apply L Ω D, ← Algebra.smul_def, smul_comm]
      exact hRC r h
  have hC (x : torusGerm k Λ) (f : B) : can x • ρ f ∈ C := by
    have hx : x = ∑ j, (w • (e.repr (w⁻¹ • x) j : torusGerm k Λ)) * (w • e j) := by
      have h := congrArg (w • ·) (e.sum_repr (w⁻¹ • x))
      simp only [smul_inv_smul, Finset.smul_sum] at h
      exact h.symm.trans (Finset.sum_congr rfl fun j _ => smul_mul' w _ _)
    rw [hx, map_sum, Finset.sum_smul]
    refine C.sum_mem fun j _ => ?_
    have h := hC₀ j (algebraMap _ B (e.repr (w⁻¹ • x) j) * f)
    have h1 := hw (e.repr (w⁻¹ • x) j)
    rw [RingHom.comp_apply] at h1
    rwa [map_mul, h1, IsScalarTower.algebraMap_apply (torusGerm k Λ) L Ω,
      ← IsScalarTower.algebraMap_apply L Ω D, ← Algebra.smul_def, smul_smul, mul_comm, ← map_mul]
      at h
  have hLC (u : L) {t : D} (ht : t ∈ C) : u • t ∈ C := by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      obtain ⟨r, hr, hu⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) u).exists_integral_multiple
      obtain ⟨m, a, g, h⟩ := hint _ hu
      have h1 : (r • u) • v j ∈ C := by
        rw [h, Finset.sum_smul]
        refine C.sum_mem fun i _ => ?_
        have h2 := hC (g i * w • e j.1) (b j.2)
        rw [map_mul, mul_smul] at h2
        rw [mul_smul]
        exact hRC (a i) h2
      have h2 := C.smul_mem (algebraMap R Q r)⁻¹ h1
      rwa [← algebraMap_smul Q r u, smul_assoc, inv_smul_smul₀] at h2
      exact (map_ne_zero_iff _ (IsFractionRing.injective R Q)).2 hr
    | zero => simp
    | add _ _ _ _ h h' => rw [smul_add]; exact C.add_mem h h'
    | smul q t _ h => rw [smul_comm]; exact C.smul_mem q h
  let C' : Submodule L D := { C with smul_mem' := fun u _ ht => hLC u ht }
  have : Module.Finite Q C' := Module.Finite.span_of_finite Q (Set.finite_range v)
  have : Module.Finite L C' := .of_restrictScalars_finite Q L C'
  have h1 : finrank Q C' ≤ n * finrank R B := by
    refine (finrank_range_le_card (R := Q) v).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin, finrank_eq_card_chooseBasisIndex]
  have h2 : m ^ 2 ≤ finrank L C' := by
    let β := finBasis L C'
    have h : Submodule.span Ω (Set.range fun i => (β i : D)) = ⊤ := by
      refine top_unique (hρ.ge.trans (Submodule.span_le.2 ?_))
      rintro - ⟨f, rfl⟩
      have hf : ρ f ∈ C' := by
        have h := hC 1 f
        rwa [map_one, one_smul] at h
      have h := congrArg Subtype.val (β.sum_repr ⟨ρ f, hf⟩)
      rw [Submodule.coe_sum] at h
      refine Set.mem_of_eq_of_mem h.symm (Submodule.sum_mem _ fun i _ => ?_)
      rw [Submodule.coe_smul, ← algebraMap_smul Ω]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h3 := finrank_range_le_card (R := Ω) fun i => (β i : D)
    rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h3
    refine Eq.trans_le ?_ h3
    simp [D, finrank_matrix, sq]
  rw [← Module.finrank_mul_finrank Q L C', mul_comm] at h1
  exact (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hdm 2).trans h2)).trans h1

end StatementNotions.GenusOne
