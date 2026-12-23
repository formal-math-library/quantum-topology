/-
The skein algebra of braids acts through an enhanced Yang–Baxter matrix with a quadratic
relation, and the twisted trace is the framed HOMFLY value of the closed braid.
-/
import Canon.Lemmas.QuantumInvariant.MarkovTrace
import Canon.Lemmas.Homfly.SkeinHeckeValue

/-!
# An enhanced Yang–Baxter matrix with a quadratic relation

Let `c` be an invertible solution of the Yang–Baxter equation with `x⁻¹ c - x c⁻¹ = z`,
`z = s - s⁻¹`.  Its operators give an anti-representation of the skein algebra of braids on the
tensor powers (`QuantumInvariant.skeinOp`).  If moreover `c` commutes with `G ⊗ G`, the trace of
`G` is `(v⁻¹ - v) / z` and the partial trace of `c` twisted by `G` is `x v⁻¹`, then the trace of
an element of the skein algebra times the tensor power of `G` is the framed HOMFLY value of its
closure (`QuantumInvariant.skeinTrace_eq_trace`).
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace of a tensor power times an operator on all but the last factor. -/
theorem trace_powOp_mul_extend {m : ℕ} (G : Matrix ι ι K)
    (W : Matrix (Fin m → ι) (Fin m → ι) K) :
    (powOp G * extend W).trace = G.trace * (powOp G * W).trace := by
  let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) := Fin.snocEquiv fun _ => ι
  have h : ∀ a f, ((powOp G : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K) * extend W)
      (e (a, f)) (e (a, f)) =
        G a a * ((powOp G : Matrix (Fin m → ι) (Fin m → ι) K) * W) f f := by
    intro a f
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
      ← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun g _ => ?_
      simp [e, powOp_apply, extend_apply, Fin.snocEquiv, Fin.prod_univ_castSucc]
      ring
    · intro b _ hb
      exact Finset.sum_eq_zero fun g _ => by simp [e, extend_apply, Fin.snocEquiv, hb]
    · exact fun h => absurd (Finset.mem_univ _) h
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]
  rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => h a f

variable (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)

/-- The operator of a braid, the first letter acting first, as a homomorphism to the opposite
algebra. -/
noncomputable def braidOp (n : ℕ) :
    Braid.BraidGroup n →* (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ where
  toFun β := MulOpposite.op ((braidUnit c hc hybe n β)⁻¹).val
  map_one' := by simp
  map_mul' a b := by simp [mul_inv_rev]

/-- The operator of the braid of a word. -/
theorem braidOp_mk {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    braidOp c hc hybe n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      MulOpposite.op (wordOp c w) :=
  congrArg MulOpposite.op (val_inv_braidUnit_mk c hc hybe w)

/-- The operator of a generator. -/
theorem braidOp_σ {n : ℕ} (i : Fin (n - 1)) :
    braidOp c hc hybe n (Braid.BraidGroup.σ i) = MulOpposite.op (siteOp i c) := by
  show MulOpposite.op _ = _
  rw [braidUnit, Braid.BraidGroup.lift_σ]
  rfl

/-- The operator of the inverse of a generator. -/
theorem braidOp_σ_inv {n : ℕ} (i : Fin (n - 1)) :
    braidOp c hc hybe n (Braid.BraidGroup.σ i)⁻¹ = MulOpposite.op (siteOp i c⁻¹) := by
  show MulOpposite.op _ = _
  rw [map_inv, inv_inv, braidUnit, Braid.BraidGroup.lift_σ]
  rfl

variable {x s : Kˣ}
  (hquad : (x : K)⁻¹ • c - (x : K) • c⁻¹ = ((s : K) - (s : K)⁻¹) • 1)

include hquad in
/-- The skein relation for the operators of a letter. -/
theorem siteOp_skein {n : ℕ} (i : Fin (n - 1)) :
    (x : K)⁻¹ • siteOp i c - (x : K) • siteOp i c⁻¹ =
      ((s : K) - (s : K)⁻¹) • (1 : Matrix (Fin n → ι) (Fin n → ι) K) := by
  rw [← siteOp_one i]
  ext f g
  simp only [Matrix.sub_apply, Matrix.smul_apply, siteOp, Matrix.of_apply, smul_eq_mul]
  split_ifs
  · simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun hquad (_, _)) (_, _)
  · ring

/-- The anti-representation of the skein algebra of braids on a tensor power. -/
noncomputable def skeinOp (n : ℕ) :
    Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n →ₐ[K]
      (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ :=
  Homfly.SkeinAlgebra.lift _ _ (braidOp c hc hybe n) fun i => by
    rw [braidOp_σ, braidOp_σ_inv, inv_inv, ← MulOpposite.op_smul, ← MulOpposite.op_smul,
      ← MulOpposite.op_sub, siteOp_skein c hquad i, MulOpposite.op_smul, MulOpposite.op_one]

/-- The anti-representation on the class of a braid. -/
theorem skeinOp_ofBraid {n : ℕ} (β : Braid.BraidGroup n) :
    skeinOp c hc hybe hquad n (Homfly.SkeinAlgebra.ofBraid _ _ β) = braidOp c hc hybe n β :=
  Homfly.SkeinAlgebra.lift_ofBraid _ _ _ _ β

/-- The anti-representation of the Hecke algebra `T² = z T + 1`, with `T = x⁻¹ σ`. -/
noncomputable def heckeOp (n : ℕ) :
    HeckeAlgebraB K ((s : K) - (s : K)⁻¹) 1 n →ₐ[K]
      (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ :=
  HeckeAlgebraB.lift _ _ (fun i => (x : K)⁻¹ • braidOp c hc hybe n (Braid.BraidGroup.σ i))
    (fun i => by
      have h := congrArg MulOpposite.op (siteOp_skein c hquad (n := n) i)
      rw [MulOpposite.op_sub, MulOpposite.op_smul, MulOpposite.op_smul, MulOpposite.op_smul,
        MulOpposite.op_one, ← braidOp_σ c hc hybe, ← braidOp_σ_inv c hc hybe, sub_eq_iff_eq_add]
        at h
      nth_rewrite 2 [h]
      rw [map_one, mul_add, smul_mul_smul_comm _ _ (x : K), ← map_mul (braidOp c hc hybe n),
        mul_inv_cancel, map_one, inv_mul_cancel₀ (Units.ne_zero x), one_smul, mul_smul_comm,
        mul_one])
    (fun i j h => by
      simp only [smul_mul_smul_comm, ← map_mul, Braid.BraidGroup.σ_braid h.symm])
    (fun i j h => by simp only [smul_mul_smul_comm, ← map_mul, Braid.BraidGroup.σ_comm h])

/-- The anti-representation of the Hecke algebra commutes with adding a strand. -/
theorem heckeOp_incl (n : ℕ) (u : HeckeAlgebraB K ((s : K) - (s : K)⁻¹) 1 n) :
    (heckeOp c hc hybe hquad (n + 1)
        (HeckeAlgebraB.incl _ _ (Nat.le_succ n) u)).unop =
      extend (heckeOp c hc hybe hquad n u).unop := by
  have key : ∀ β, (braidOp c hc hybe (n + 1) (Braid.BraidGroup.inclSucc n β)).unop =
      extend (braidOp c hc hybe n β).unop := fun β => by
    show ((braidUnit c hc hybe (n + 1) (Braid.BraidGroup.inclSucc n β))⁻¹).val = _
    rw [braidUnit_inclSucc, ← map_inv]
    rfl
  induction u using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply,
      MulOpposite.algebraMap_apply, MulOpposite.unop_op, MulOpposite.unop_op,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, extend_smul, extend_one]
  | gen i =>
    rw [HeckeAlgebraB.incl_T, heckeOp, heckeOp, HeckeAlgebraB.lift_T, HeckeAlgebraB.lift_T,
      MulOpposite.unop_smul, MulOpposite.unop_smul, extend_smul, ← key,
      Braid.BraidGroup.inclSucc_σ]
    rfl
  | add a b ha hb =>
    simp only [map_add, MulOpposite.unop_add, ha, hb]
    ext f g
    simp only [Matrix.add_apply, extend_apply]
    split_ifs <;> simp
  | mul a b ha hb => simp only [map_mul, MulOpposite.unop_mul, extend_mul, ha, hb]

variable (G : Matrix ι ι K)

/-- The trace with the tensor power of `G`, on the opposite algebra. -/
noncomputable def opTrace (n : ℕ) : (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ →ₗ[K] K :=
  (Matrix.traceLinearMap (Fin n → ι) K K) ∘ₗ LinearMap.mulLeft K (powOp G) ∘ₗ
    (MulOpposite.opLinearEquiv K).symm.toLinearMap

/-- The trace with the tensor power of `G`, unfolded. -/
theorem opTrace_apply (n : ℕ) (a : (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ) :
    opTrace G n a = (powOp G * a.unop).trace := rfl

/-- Two linear maps on the skein algebra agree once they agree on braids. -/
theorem skein_linearMap_ext {t z : K} {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    {f g : Homfly.SkeinAlgebra K t z n →ₗ[K] M}
    (h : ∀ β, f (Homfly.SkeinAlgebra.ofBraid t z β) = g (Homfly.SkeinAlgebra.ofBraid t z β)) :
    f = g := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (Homfly.skeinRel K t z n) u
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact (map_zero f).trans (map_zero g).symm
  | add a b ha hb =>
    rw [map_add]
    exact ((map_add f _ _).trans (congrArg₂ (· + ·) ha hb)).trans (map_add g _ _).symm
  | single β r =>
    have : RingQuot.mkAlgHom K (Homfly.skeinRel K t z n) (MonoidAlgebra.single β r) =
        r • RingQuot.mkAlgHom K (Homfly.skeinRel K t z n) (MonoidAlgebra.of K _ β) := by
      rw [← map_smul, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact ((map_smul f r _).trans (congrArg (r • ·) (h β))).trans (map_smul g r _).symm

/-- **The twisted trace is the framed HOMFLY value.** -/
theorem skeinTrace_eq_trace (v : Kˣ) (hG : c * (G ⊗ₖ G) = (G ⊗ₖ G) * c)
    (hδ : Homfly.circleValue v s ≠ 0) (htr : G.trace = Homfly.circleValue v s)
    (hpos : ∀ a b, ∑ p, ∑ q, G q p * c (a, p) (b, q) =
      (x : K) * (v : K)⁻¹ * (1 : Matrix ι ι K) a b)
    (n : ℕ) (u : Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) :
    Homfly.skeinTrace x v s n u = (powOp G * (skeinOp c hc hybe hquad n u).unop).trace := by
  let : Invertible (1 : K) := invertibleOne
  let tr : ∀ m, HeckeAlgebraB K ((s : K) - (s : K)⁻¹) 1 m →ₗ[K] K := fun m =>
    (Homfly.circleValue v s ^ m)⁻¹ • (opTrace G m).comp (heckeOp c hc hybe hquad m).toLinearMap
  have tr_apply : ∀ m w, tr m w = (Homfly.circleValue v s ^ m)⁻¹ *
      (powOp G * (heckeOp c hc hybe hquad m w).unop).trace := fun m w => rfl
  have hcomm : ∀ m w, Commute (powOp G) (heckeOp c hc hybe hquad m w).unop := by
    intro m w
    induction w using HeckeAlgebraB.induction_on with
    | scalar r =>
      rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
      exact Algebra.commute_algebraMap_right r _
    | gen i =>
      rw [heckeOp, HeckeAlgebraB.lift_T, MulOpposite.unop_smul]
      exact (Commute.units_inv_right (powOp_commute_braidUnit c hc hybe hG _)).smul_right _
    | add a b ha hb => rw [map_add, MulOpposite.unop_add]; exact ha.add_right hb
    | mul a b ha hb => rw [map_mul, MulOpposite.unop_mul]; exact hb.mul_right ha
  have key : (x : K)⁻¹ * ((x : K) * (v : K)⁻¹) * (Homfly.circleValue v s)⁻¹ =
      ((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2) := by
    have hx : (x : K) ≠ 0 := Units.ne_zero x
    have hv' : (v : K) ≠ 0 := Units.ne_zero v
    rw [inv_mul_cancel_left₀ hx, Homfly.circleValue, inv_div, mul_div_assoc',
      ← mul_div_mul_left (((s : K) - (s : K)⁻¹)) (1 - (v : K) ^ 2) (inv_ne_zero hv')]
    congr 1
    field_simp
  have hone : HeckeAlgebraB.IsOcneanuTrace ((s : K) - (s : K)⁻¹) 1
      (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)) tr := by
    refine HeckeAlgebraB.IsOcneanuTrace.of_markov_right ?_ ?_ ?_ ?_
    · intro m
      have hm : (powOp G : Matrix (Fin m → ι) (Fin m → ι) K).trace = G.trace ^ m := by
        simp only [Matrix.trace, Matrix.diag_apply, powOp_apply]
        rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      rw [tr_apply, map_one, MulOpposite.unop_one, mul_one, hm, htr,
        inv_mul_cancel₀ (pow_ne_zero m hδ)]
    · intro m w
      rw [tr_apply, tr_apply, heckeOp_incl, trace_powOp_mul_extend, htr, pow_succ, mul_inv,
        mul_assoc, inv_mul_cancel_left₀ hδ]
    · intro m a b
      rw [tr_apply, tr_apply, map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
        ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← (hcomm m a).eq, mul_assoc]
    · intro m w
      have hT : (heckeOp c hc hybe hquad (m + 2)
          (HeckeAlgebraB.T _ _ (n := m + 2) (Fin.last m))).unop =
            (x : K)⁻¹ • pair (Fin.last m).castSucc (Fin.last (m + 1)) c := by
        rw [heckeOp, HeckeAlgebraB.lift_T, MulOpposite.unop_smul, braidOp_σ,
          MulOpposite.unop_op, siteOp_eq_pair]
        rfl
      rw [tr_apply, tr_apply, map_mul, MulOpposite.unop_mul, hT, heckeOp_incl, smul_mul_assoc,
        mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
        trace_powOp_mul_pair_mul_extend G c _ hpos (Fin.last m),
        pow_succ (Homfly.circleValue v s) (m + 1), mul_inv, ← key]
      ring
  let e : Braid.BraidGroup n →* (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ :=
    { toFun := fun β => (x : K) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) •
        heckeOp c hc hybe hquad n (HeckeAlgebraB.braidHom _ _ n β)
      map_one' := by simp
      map_mul' := fun β γ => by
        rw [map_mul (Braid.BraidGroup.exponentSum n), map_mul (HeckeAlgebraB.braidHom _ _ n),
          map_mul (heckeOp c hc hybe hquad n), toAdd_mul, zpow_add₀ (Units.ne_zero x),
          smul_mul_smul_comm] }
  have he : e = braidOp c hc hybe n := Braid.BraidGroup.monoidHom_ext fun i => by
    have hb : HeckeAlgebraB.braidHom ((s : K) - (s : K)⁻¹) 1 n (Braid.BraidGroup.σ i) =
        HeckeAlgebraB.T _ _ i := by
      simp [HeckeAlgebraB.braidHom, HeckeAlgebraB.braidUnitHom, HeckeAlgebraB.unitT]
    show (x : K) ^ _ • heckeOp c hc hybe hquad n _ = _
    rw [hb, heckeOp, HeckeAlgebraB.lift_T, smul_smul]
    simp [Braid.BraidGroup.exponentSum]
  have hval : ∀ β, Homfly.circleValue v s ^ n *
      (x : K) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) *
        tr n (HeckeAlgebraB.braidHom _ _ n β) =
      opTrace G n (braidOp c hc hybe n β) := fun β => by
    rw [← DFunLike.congr_fun he β, tr_apply, opTrace_apply]
    show _ = (powOp G * MulOpposite.unop
      ((x : K) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) • _)).trace
    rw [MulOpposite.unop_smul, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
      mul_comm (Homfly.circleValue v s ^ n), mul_assoc, ← mul_assoc (Homfly.circleValue v s ^ n),
      mul_inv_cancel₀ (pow_ne_zero n hδ), one_mul]
  clear_value tr
  have h : Homfly.skeinTrace x v s n =
      (opTrace G n).comp (skeinOp c hc hybe hquad n).toLinearMap :=
    skein_linearMap_ext fun β => by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, skeinOp_ofBraid, ← hval β]
      exact Homfly.skeinTrace_ofBraid x v s hone n β
  exact LinearMap.congr_fun h u

end QuantumInvariant
