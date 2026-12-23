/-
Lemmas on the specialisation of the De Concini–Kac form.
-/
import Canon.QuantumGroup.DeConciniKacSpecialization
import Canon.Lemmas.QuantumGroup.DeConciniKac
import Canon.RepresentationTheory.QuantumGroup.Forms
import Mathlib.RingTheory.Congruence.Hom

/-!
# The specialisation of the De Concini–Kac form

A map out of the form that sends `v` to `ζ` factors in one way through the specialisation, a
Laurent polynomial acts there by its value at `ζ`, the generators satisfy the torus relations, and
for quantum `sl₂` the class of `E` is neither zero nor, at `ζ² ≠ 1`, central.
-/

noncomputable section

namespace QuantumGroup.Uq.deConciniKacSpecialization

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The value at `ζ` of a Laurent polynomial in the variable. -/
def evalAt : laurentSubalgebra k k →ₐ[k] k :=
  adjoinUnitEval (genericParameter k) RatFunc.transcendental_X ζ

/-- The class of `v` is the scalar `ζ`. -/
theorem mk_parameter :
    mk k C ζ (deConciniKacParameter k (RootDatum.rootLattice C)) =
      algebraMap k (deConciniKacSpecialization k C ζ) (ζ : k) :=
  (RingQuot.mkAlgHom_rel k (s := deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ)
    (x := deConciniKacParameter k (RootDatum.rootLattice C)) (y := algebraMap k
        (deConciniKacFormBase k (RootDatum.rootLattice C)) (ζ : k))
    ⟨rfl, rfl⟩).trans (AlgHom.commutes _ _)

/-- A map out of the form that sends `v` to `ζ` factors in exactly one way. -/
theorem existsUnique_lift {B : Type*} [Semiring B] [Algebra k B]
    (f : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] B)
    (hf : f (deConciniKacParameter k (RootDatum.rootLattice C)) = algebraMap k B (ζ : k)) :
    ∃! g : deConciniKacSpecialization k C ζ →ₐ[k] B, g.comp (mk k C ζ) = f := by
  have hrel : ∀ ⦃a b⦄, deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ a b → f a = f b := by
    rintro a b ⟨rfl, rfl⟩
    rw [hf, AlgHom.commutes]
  refine ⟨RingQuot.liftAlgHom k ⟨f, hrel⟩,
    AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply k f hrel x, fun g hg => ?_⟩
  refine RingQuot.ringQuot_ext' k _ _ ?_
  exact hg.trans (AlgHom.ext fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k f hrel x).symm)

/-- A Laurent polynomial is an element of the form. -/
def scalar : laurentSubalgebra k k →ₐ[k] deConciniKacFormBase k (RootDatum.rootLattice C) :=
  (IsScalarTower.toAlgHom k (laurentSubalgebra k k)
    (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))).codRestrict _
      fun c => (Uq.deConciniKacForm k k (RootDatum.rootLattice C)).algebraMap_mem c

/-- The class of a Laurent polynomial is its value at `ζ`. -/
theorem mk_scalar (c : laurentSubalgebra k k) :
    mk k C ζ (scalar k C c) =
      algebraMap k (deConciniKacSpecialization k C ζ) (evalAt k ζ c) := by
  have hX : mk k C ζ (scalar k C ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) =
      algebraMap k _ (ζ : k) := mk_parameter k C ζ
  set x : laurentSubalgebra k k := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ with hx
  let y : laurentSubalgebra k k :=
    ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hY : mk k C ζ (scalar k C y) = algebraMap k _ ((ζ⁻¹ : kˣ) : k) := by
    have h1 : x * y = 1 := Subtype.ext (Units.mul_inv (genericParameter k))
    have h2 := congrArg (fun t => mk k C ζ (scalar k C t)) h1
    simp only [map_mul, map_one, hX] at h2
    calc mk k C ζ (scalar k C y)
        = algebraMap k _ ((ζ⁻¹ : kˣ) : k) *
            (algebraMap k _ (ζ : k) * mk k C ζ (scalar k C y)) := by
          rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      _ = _ := by rw [h2, mul_one]
  obtain ⟨c, hc⟩ := c
  induction hc using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact hX.trans (congrArg _ (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ).symm)
    · exact hY.trans (congrArg _ (adjoinUnitEval_unit_inv _ RatFunc.transcendental_X ζ).symm)
  | algebraMap r =>
    exact ((mk k C ζ).comp (scalar k C)).commutes r |>.trans
      (congrArg _ ((evalAt k ζ).commutes r).symm)
  | add a b ha hb iha ihb =>
    have e : (⟨a + b, _⟩ : laurentSubalgebra k k) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [e, map_add, map_add, map_add, map_add, iha, ihb]
  | mul a b ha hb iha ihb =>
    have e : (⟨a * b, _⟩ : laurentSubalgebra k k) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, map_mul, map_mul, map_mul, iha, ihb]

/-- Scaling by a Laurent polynomial becomes scaling by its value at `ζ`. -/
theorem mk_smul {c : RatFunc k} (hc : c ∈ laurentSubalgebra k k)
    (x y : deConciniKacFormBase k (RootDatum.rootLattice C))
    (h : (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) = c • (x : _)) :
    mk k C ζ y = evalAt k ζ ⟨c, hc⟩ • mk k C ζ x := by
  have e : y = scalar k C ⟨c, hc⟩ * x :=
    Subtype.ext (h.trans (Algebra.smul_def c (x : Uq (RatFunc k) (genericParameter k)
        (RootDatum.rootLattice C))))
  rw [e, map_mul, mk_scalar, ← Algebra.smul_def]

/-- The powers of the variable lie among the Laurent polynomials. -/
theorem zpow_mem (n : ℤ) :
    ((genericParameter k ^ n : (RatFunc k)ˣ) : RatFunc k) ∈ laurentSubalgebra k k :=
  zpow_mem_adjoin_unit _ n

/-- The value at `ζ` of a power of the variable. -/
theorem evalAt_zpow (n : ℤ) : evalAt k ζ ⟨_, zpow_mem k n⟩ = ((ζ ^ n : kˣ) : k) := by
  exact (adjoinUnitEval_eq _ RatFunc.transcendental_X ζ _ (LaurentPolynomial.T n)
    (laurentAEval_T _ n)).trans (laurentAEval_T _ _)

/-- `K_0 = 1` and `K_μ K_ν = K_(μ + ν)`. -/
theorem K_relations :
    deConciniKacSpecialization.K k C ζ 0 = 1 ∧ ∀ μ ν, deConciniKacSpecialization.K k C ζ μ *
        deConciniKacSpecialization.K k C ζ ν = deConciniKacSpecialization.K k C ζ (μ + ν) := by
  refine ⟨(congrArg (mk k C ζ) (Subtype.ext ?_)).trans (map_one _), fun μ ν =>
    (map_mul (mk k C ζ) _ _).symm.trans (congrArg (mk k C ζ) (Subtype.ext ?_))⟩
  · exact Uq.K_zero
  · exact Uq.K_mul_K μ ν

/-- `K_μ E_i = ζ ^ (μ, α_i) E_i K_μ`. -/
theorem K_mul_E (μ : I →₀ ℤ) (i : I) :
    deConciniKacSpecialization.K k C ζ μ * deConciniKacSpecialization.E k C ζ i =
        ((ζ ^ (RootDatum.rootLattice C).pairing i μ : kˣ) : k) •
        (deConciniKacSpecialization.E k C ζ i * deConciniKacSpecialization.K k C ζ μ) := by
  rw [← evalAt_zpow, deConciniKacSpecialization.K, deConciniKacSpecialization.E, ← map_mul,
    ← map_mul]
  exact mk_smul k C ζ _ _ _ (Uq.K_mul_E μ i)

/-- `K_μ F_i = ζ ^ (-(μ, α_i)) F_i K_μ`. -/
theorem K_mul_F (μ : I →₀ ℤ) (i : I) :
    deConciniKacSpecialization.K k C ζ μ * deConciniKacSpecialization.F k C ζ i =
        ((ζ ^ (-(RootDatum.rootLattice C).pairing i μ) : kˣ) : k) •
        (deConciniKacSpecialization.F k C ζ i * deConciniKacSpecialization.K k C ζ μ) := by
  rw [← evalAt_zpow, deConciniKacSpecialization.K, deConciniKacSpecialization.F, ← map_mul,
    ← map_mul]
  exact mk_smul k C ζ _ _ _ (Uq.K_mul_F μ i)

/-- `(ζ_i - ζ_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`. -/
theorem E_mul_F_sub (i : I) :
    deConciniKacSpecialization.K k C ζ ((RootDatum.rootLattice C).root i) -
        deConciniKacSpecialization.K k C ζ (-(RootDatum.rootLattice C).root i) =
      (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
        (deConciniKacSpecialization.E k C ζ i * deConciniKacSpecialization.F k C ζ i -
            deConciniKacSpecialization.F k C ζ i * deConciniKacSpecialization.E k C ζ i) := by
  have h0 := val_sub_val_inv_ne_zero (genericParameter k ^ C.d i)
    (pow_zpow_eq_one _ (genericParameter_zpow_eq_one k) (C.d_pos i).ne')
  have hc : ((genericParameter k ^ C.d i : (RatFunc k)ˣ) : RatFunc k) -
      (((genericParameter k ^ C.d i)⁻¹ : (RatFunc k)ˣ) : RatFunc k) ∈ laurentSubalgebra k k := by
    rw [← zpow_natCast, ← zpow_neg]
    exact sub_mem (zpow_mem k _) (zpow_mem k _)
  have he : evalAt k ζ ⟨_, hc⟩ = ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) := by
    have e : (⟨_, hc⟩ : laurentSubalgebra k k) =
        ⟨_, zpow_mem k (C.d i : ℤ)⟩ - ⟨_, zpow_mem k (-(C.d i : ℤ))⟩ :=
      Subtype.ext (by simp only [zpow_neg, zpow_natCast]; rfl)
    rw [e, map_sub, evalAt_zpow, evalAt_zpow, zpow_neg, zpow_natCast]
  simp only [deConciniKacSpecialization.K, deConciniKacSpecialization.E,
    deConciniKacSpecialization.F, ← map_mul, ← map_sub]
  rw [← he]
  refine mk_smul k C ζ _ _ _ ?_
  change Uq.K (RatFunc k) _ (RootDatum.rootLattice C) _ -
      Uq.K (RatFunc k) _ (RootDatum.rootLattice C) _ =
    _ • (Uq.E (RatFunc k) _ (RootDatum.rootLattice C) i *
        Uq.F (RatFunc k) _ (RootDatum.rootLattice C) i -
      Uq.F (RatFunc k) _ (RootDatum.rootLattice C) i *
          Uq.E (RatFunc k) _ (RootDatum.rootLattice C) i)
  rw [Uq.E_mul_F_sub, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- The classes of the generators generate. -/
theorem adjoin_eq_top :
    Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ) ∪
        Set.range (deConciniKacSpecialization.F k C ζ) ∪
        Set.range (deConciniKacSpecialization.K k C ζ)) = ⊤ := by
  set S := Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C ζ) ∪
    Set.range (deConciniKacSpecialization.F k C ζ) ∪
    Set.range (deConciniKacSpecialization.K k C ζ)) with hS
  suffices key : ∀ x, x ∈ Uq.deConciniKacForm k k (RootDatum.rootLattice C) →
      ∀ z : deConciniKacFormBase k (RootDatum.rootLattice C),
          (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) = x →
        mk k C ζ z ∈ S by
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) z
    exact key _ ((Subalgebra.mem_restrictScalars k).mp x.2) x rfl
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    intro z hz
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · obtain rfl : z = ⟨_, E_mem_deConciniKacFormBase k (RootDatum.rootLattice C) i⟩ :=
          Subtype.ext hz
      exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
    · obtain rfl : z = ⟨_, F_mem_deConciniKacFormBase k (RootDatum.rootLattice C) i⟩ :=
          Subtype.ext hz
      exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩))
    · obtain rfl : z = ⟨_, K_mem_deConciniKacFormBase k (RootDatum.rootLattice C) μ⟩ :=
          Subtype.ext hz
      exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨μ, rfl⟩)
  | algebraMap a =>
    intro z hz
    have e : z = scalar k C a := Subtype.ext hz
    rw [e, mk_scalar]
    exact Subalgebra.algebraMap_mem _ _
  | add a b ha hb iha ihb =>
    intro z hz
    let za : deConciniKacFormBase k (RootDatum.rootLattice C) :=
        ⟨a, (Subalgebra.mem_restrictScalars k).mpr ha⟩
    let zb : deConciniKacFormBase k (RootDatum.rootLattice C) :=
        ⟨b, (Subalgebra.mem_restrictScalars k).mpr hb⟩
    have e : z = za + zb := Subtype.ext hz
    rw [e, map_add]
    exact Subalgebra.add_mem _ (iha za rfl) (ihb zb rfl)
  | mul a b ha hb iha ihb =>
    intro z hz
    let za : deConciniKacFormBase k (RootDatum.rootLattice C) :=
        ⟨a, (Subalgebra.mem_restrictScalars k).mpr ha⟩
    let zb : deConciniKacFormBase k (RootDatum.rootLattice C) :=
        ⟨b, (Subalgebra.mem_restrictScalars k).mpr hb⟩
    have e : z = za * zb := Subtype.ext hz
    rw [e, map_mul]
    exact Subalgebra.mul_mem _ (iha za rfl) (ihb zb rfl)

/-- `v - ζ` is central in the form. -/
theorem parameter_sub_mul_comm (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    (deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) * x =
      x * (deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) := by
  have h : deConciniKacParameter k (RootDatum.rootLattice C) * x = x *
      deConciniKacParameter k (RootDatum.rootLattice C) :=
    Subtype.ext (Algebra.commutes _ _)
  rw [sub_mul, mul_sub, h, Algebra.commutes]

/-- Multiplication by `v - ζ` is injective on the form. -/
theorem parameter_sub_mul_injective :
    Function.Injective fun x : deConciniKacFormBase k (RootDatum.rootLattice C) =>
      (deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) * x := by
  intro x y h
  have hne : (RatFunc.X : RatFunc k) - algebraMap k (RatFunc k) (ζ : k) ≠ 0 :=
    sub_ne_zero.mpr fun e => RatFunc.transcendental_X (K := k)
      (e ▸ isAlgebraic_algebraMap (R := k) (A := RatFunc k) (ζ : k))
  have hc := congrArg Subtype.val h
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, deConciniKacParameter,
    Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply k (RatFunc k)
      (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)), ← map_sub,
          ← Algebra.smul_def] at hc
  exact Subtype.ext (smul_right_injective _ hne hc)

/-- Two elements of the form have the same class exactly when they differ by a multiple of
`v - ζ`. -/
theorem mk_eq_mk_iff (x y : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    mk k C ζ x = mk k C ζ y ↔
      ∃ w, x - y = (deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) *
          w := by
  set t := deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k) with ht
  constructor
  · intro h
    let c : RingCon (deConciniKacFormBase k (RootDatum.rootLattice C)) :=
      { r := fun a b => ∃ w, a - b = t * w
        iseqv := ⟨fun a => ⟨0, by simp⟩, fun ⟨w, hw⟩ => ⟨-w, by rw [mul_neg, ← hw, neg_sub]⟩,
          fun ⟨w, hw⟩ ⟨u, hu⟩ => ⟨w + u, by rw [mul_add, ← hw, ← hu]; abel⟩⟩
        mul' := fun {a b a' b'} ⟨w, hw⟩ ⟨u, hu⟩ => ⟨w * a' + b * u, by
          have e : t * (b * u) = b * (t * u) := by
            rw [← mul_assoc, ht, parameter_sub_mul_comm k C ζ b, mul_assoc]
          rw [mul_add, ← mul_assoc, ← hw, e, ← hu, sub_mul, mul_sub]
          abel⟩
        add' := fun {a b a' b'} ⟨w, hw⟩ ⟨u, hu⟩ => ⟨w + u, by
          rw [mul_add, ← hw, ← hu]; abel⟩ }
    have hrel : c.mkₐ k (deConciniKacParameter k (RootDatum.rootLattice C)) =
        algebraMap k c.Quotient (ζ : k) := by
      rw [← (c.mkₐ k).commutes]
      exact (RingCon.eq c).mpr ⟨1, (mul_one _).symm⟩
    obtain ⟨g, hg, -⟩ := existsUnique_lift k C ζ (c.mkₐ k) hrel
    exact (RingCon.eq c).mp ((DFunLike.congr_fun hg x).symm.trans
      ((congrArg g h).trans (DFunLike.congr_fun hg y)))
  · rintro ⟨w, hw⟩
    have h0 : mk k C ζ t = 0 := by rw [ht, map_sub, mk_parameter, AlgHom.commutes, sub_self]
    rw [← sub_eq_zero, ← map_sub, hw, map_mul, h0, zero_mul]

/-- The class of a quotient `(x y - y x) / (v - ζ)` depends only on the classes of `x` and `y`
when these are central. -/
theorem mk_commutatorQuotient_unique {x y z x' y' z' : deConciniKacFormBase k (RootDatum.rootLattice
    C)}
    (hx : mk k C ζ x = mk k C ζ x') (hy : mk k C ζ y = mk k C ζ y')
    (hcx : ∀ a, mk k C ζ x * a = a * mk k C ζ x) (hcy : ∀ a, mk k C ζ y * a = a * mk k C ζ y)
    (hz : x * y - y * x = (deConciniKacParameter k (RootDatum.rootLattice C) -
        algebraMap k _ (ζ : k)) * z)
    (hz' : x' * y' - y' * x' = (deConciniKacParameter k (RootDatum.rootLattice C) -
        algebraMap k _ (ζ : k)) * z') :
    mk k C ζ z = mk k C ζ z' := by
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff k C ζ x x').mp hx
  obtain ⟨v, hv⟩ := (mk_eq_mk_iff k C ζ y y').mp hy
  set t := deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k) with ht
  have h : z - z' = (u * y - y * u) + (x' * v - v * x') := by
    refine parameter_sub_mul_injective k C ζ ?_
    change t * _ = t * _
    rw [mul_sub, ← hz, ← hz']
    simp only [mul_add, mul_sub, ← mul_assoc]
    rw [← hu, parameter_sub_mul_comm k C ζ y, parameter_sub_mul_comm k C ζ x', mul_assoc y t,
      mul_assoc x' t, ← hu, ← hv]
    noncomm_ring
  rw [← sub_eq_zero, ← map_sub, h, map_add, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
    hcy, ← hx, hcx, sub_self, sub_self, add_zero]

/-- A representation of the generic algebra by matrices with Laurent entries on the generators
specialises at every `ζ`, entry by entry. -/
theorem exists_specialized_rep {n : ℕ}
    (ρ : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) →ₐ[RatFunc k] Matrix (Fin n)
        (Fin n) (RatFunc k))
    (hE : ∀ a i j, ρ (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) a) i j ∈
        laurentSubalgebra k k)
    (hF : ∀ a i j, ρ (Uq.F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) a) i j ∈
        laurentSubalgebra k k)
    (hK : ∀ μ i j, ρ (Uq.K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) μ) i j ∈
        laurentSubalgebra k k) :
    ∃ g : deConciniKacSpecialization k C ζ →ₐ[k] Matrix (Fin n) (Fin n) k,
      ∀ (x : deConciniKacFormBase k (RootDatum.rootLattice C)) (i j : Fin n) (c : laurentSubalgebra
          k k),
        ρ (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) i j =
            (c : RatFunc k) →
          g (mk k C ζ x) i j = evalAt k ζ c := by
  let S : Subalgebra k (RatFunc k) := laurentSubalgebra k k
  have hgen : ∀ y ∈ Set.range (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∪
      Set.range (Uq.F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∪
      Set.range (Uq.K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)), ∀ i j,
      ρ y i j ∈ (⊥ : Subalgebra (laurentSubalgebra k k) (RatFunc k)) := by
    intro y hy i j
    refine mem_bot_of_mem_laurentSubalgebra k k ?_
    rcases hy with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨μ, rfl⟩
    exacts [hE a i j, hF a i j, hK μ i j]
  let ι : Matrix (Fin n) (Fin n) S →ₐ[k] Matrix (Fin n) (Fin n) (RatFunc k) := S.val.mapMatrix
  have hι : Function.Injective ι := fun a b h =>
    Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  let τ : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] Matrix (Fin n) (Fin n) (RatFunc k)
      :=
    (ρ.restrictScalars k).comp (deConciniKacFormBase k (RootDatum.rootLattice C)).val
  have hmem : ∀ x, τ x ∈ ι.range := fun x =>
    ⟨fun i j => ⟨τ x i j, mem_laurentSubalgebra_of_mem_bot k k
      (apply_mem_of_mem_adjoin ρ ⊥ hgen ((Subalgebra.mem_restrictScalars k).mp x.2) i j)⟩, rfl⟩
  let Φ₀ : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] Matrix (Fin n) (Fin n) S :=
    (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (τ.codRestrict ι.range hmem)
  have hΦ₀ : ∀ x, ι (Φ₀ x) = τ x := fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjective ι hι).apply_symm_apply ⟨τ x, hmem x⟩)
  let v : S := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hv : Φ₀ (deConciniKacParameter k (RootDatum.rootLattice C)) = Matrix.diagonal fun _ => v :=
      hι <| by
    rw [hΦ₀]
    refine (ρ.commutes RatFunc.X).trans ?_
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [ι, v, Matrix.algebraMap_matrix_apply]
    · simp [ι, Matrix.algebraMap_matrix_apply, h]
  let Φ : deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] Matrix (Fin n) (Fin n) k :=
    (evalAt k ζ).mapMatrix.comp Φ₀
  have hv' : evalAt k ζ v = (ζ : k) := adjoinUnitEval_unit _ RatFunc.transcendental_X ζ
  have hΦ : Φ (deConciniKacParameter k (RootDatum.rootLattice C)) = algebraMap k _ (ζ : k) := by
    change (evalAt k ζ).mapMatrix (Φ₀ _) = _
    rw [hv]
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [hv', Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply, h]
  obtain ⟨g, hg', -⟩ := existsUnique_lift k C ζ Φ hΦ
  exact ⟨g, fun x i j c hc =>
    (congrFun (congrFun (DFunLike.congr_fun hg' x) i) j).trans
      (congrArg (evalAt k ζ) (Subtype.ext ((congrFun (congrFun (hΦ₀ x) i) j).trans hc)))⟩

/-- The two-dimensional representation of quantum `sl₂`, at every `ζ`. -/
theorem exists_sl2_rep :
    ∃ g : deConciniKacSpecialization k (CartanDatum.typeA 1) ζ →ₐ[k] Matrix (Fin 2) (Fin 2) k,
      g (deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0) = !![0, 1; 0, 0] ∧
        ∀ m : ℤ, g (deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 m)) =
          Matrix.diagonal ![((ζ ^ m : kˣ) : k), ((ζ ^ (-m) : kˣ) : k)] := by
  let ρ := Sl2Weyl.rootLatticeRep (C := CartanDatum.typeA 1) (genericParameter k) 1
    (typeA_one_sub_inv_ne_zero k)
  have hg := genericParameter_and_inv_mem_laurentSubalgebra k k
  obtain ⟨g, hval⟩ := exists_specialized_rep k (CartanDatum.typeA 1) ζ ρ
    (fun a i j => by
      simp only [ρ, Sl2Weyl.rootLatticeRep_E, Sl2Weyl.E_apply]
      split
      · rw [show (CartanDatum.typeA 1).d default = 1 from rfl, pow_one]
        exact qInt_mem _ _ hg.1 hg.2 _
      · exact zero_mem _)
    (fun a i j => by
      simp only [ρ, Sl2Weyl.rootLatticeRep_F, Sl2Weyl.F_apply]
      split
      · rw [show (CartanDatum.typeA 1).d default = 1 from rfl, pow_one]
        exact qInt_mem _ _ hg.1 hg.2 _
      · exact zero_mem _)
    (fun μ i j => by
      simp only [ρ, Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_K, Sl2Weyl.torus, Matrix.diagonal_apply]
      split
      · exact val_zpow_mem _ _ hg.1 hg.2 _
      · exact zero_mem _)
  refine ⟨g, ?_, fun m => ?_⟩
  · ext i j
    rw [deConciniKacSpecialization.E, hval _ i j (if (i : ℕ) + 1 = j then 1 else 0)]
    · fin_cases i <;> fin_cases j <;> simp
    · change ρ (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice (CartanDatum.typeA 1))
          0) i j = _
      fin_cases i <;> fin_cases j <;> simp [ρ, Sl2Weyl.E_apply, qInt_one]
  · ext i j
    rw [deConciniKacSpecialization.K, hval _ i j
      (if i = j then ⟨_, zpow_mem k ((if i = 0 then 1 else -1) * m)⟩ else 0)]
    · fin_cases i <;> fin_cases j <;>
        first
        | exact (map_zero (evalAt k ζ)).trans (by simp)
        | exact (evalAt_zpow k ζ _).trans (by simp)
    · change ρ (Uq.K (RatFunc k) (genericParameter k) (RootDatum.rootLattice (CartanDatum.typeA 1))
          (Finsupp.single 0 m)) i j = _
      have hd : Sl2Weyl.rootLatticeWeight (CartanDatum.typeA 1) 1 (Finsupp.single 0 m) = m := by
        simp [Sl2Weyl.rootLatticeWeight, show (CartanDatum.typeA 1).d (0 : Fin 1) = 1 from rfl]
      have hp : ((RootDatum.rootLattice (CartanDatum.typeA 1))).pairing 0 (Finsupp.single 0 m) = 2 *
          m := by
        have h := ((RootDatum.rootLattice (CartanDatum.typeA 1))).pairing_root 0 0
        rw [show ((RootDatum.rootLattice (CartanDatum.typeA 1))).root 0 =
            Finsupp.single 0 1 from rfl] at h
        rw [← Finsupp.smul_single_one, map_zsmul, h, smul_eq_mul, mul_comm]
        rfl
      simp only [ρ, Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_K, Sl2Weyl.torus, Matrix.diagonal_apply,
        show (default : Fin 1) = 0 from rfl, hd, hp]
      fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, two_mul]

/-- For quantum `sl₂` the class of `E` is not zero, at every `ζ`. -/
theorem sl2_E_ne_zero : deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 ≠ 0 := by
  intro h0
  obtain ⟨g, hE, -⟩ := exists_sl2_rep k ζ
  rw [h0, map_zero] at hE
  simpa using congrFun (congrFun hE 0) 1

/-- For quantum `sl₂` and `ζ² ≠ 1` the class of `E` is not central, so the algebra is not
commutative. -/
theorem sl2_E_not_central (h : ζ ^ 2 ≠ 1) :
    deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 1) *
        deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 ≠
      deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 *
        deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 1) := by
  intro hc
  have hp : (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 (Finsupp.single 0 1) = 2 := by
    have hp := (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing_root 0 0
    rw [show (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0 =
        Finsupp.single 0 1 from rfl] at hp
    rw [hp]
    decide
  have h1 := K_mul_E k (CartanDatum.typeA 1) ζ (Finsupp.single 0 1) 0
  rw [hc, hp] at h1
  have h2 : (((ζ ^ (2 : ℤ) : kˣ) : k) - 1) •
      (deConciniKacSpecialization.E k (CartanDatum.typeA 1) ζ 0 *
      deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 1)) = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact h (Units.ext (by simpa using sub_eq_zero.mp h3))
  · apply sl2_E_ne_zero k ζ
    have := congrArg (· *
        deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (-Finsupp.single 0 1)) h3
    simpa [mul_assoc, (K_relations k (CartanDatum.typeA 1) ζ).2,
        (K_relations k (CartanDatum.typeA 1) ζ).1] using this

/-- The three-dimensional representation of generic quantum `sl₂` in the basis `u, F u, F² u`. -/
theorem exists_sl2_shift_generic :
    ∃ ρ : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice (CartanDatum.typeA 1))
        →ₐ[RatFunc k]
        Matrix (Fin 3) (Fin 3) (RatFunc k),
      (∀ a, ρ (Uq.E (RatFunc k) (genericParameter k) _ a) =
        !![0, (genericParameter k : RatFunc k) + ((genericParameter k)⁻¹ : (RatFunc k)ˣ), 0;
          0, 0, (genericParameter k : RatFunc k) + ((genericParameter k)⁻¹ : (RatFunc k)ˣ);
          0, 0, 0]) ∧
      (∀ a, ρ (Uq.F (RatFunc k) (genericParameter k) _ a) = !![0, 0, 0; 1, 0, 0; 0, 1, 0]) ∧
      ∀ μ, ρ (Uq.K (RatFunc k) (genericParameter k) _ μ) =
        Matrix.diagonal ![((genericParameter k ^ (2 * μ 0) : (RatFunc k)ˣ) : RatFunc k), 1,
          ((genericParameter k ^ (-(2 * μ 0)) : (RatFunc k)ˣ) : RatFunc k)] := by
  let C := CartanDatum.typeA 1
  let q := genericParameter k
  let c : RatFunc k := (q : RatFunc k) + (q⁻¹ : (RatFunc k)ˣ)
  let tor : (Fin 1 →₀ ℤ) → Matrix (Fin 3) (Fin 3) (RatFunc k) := fun μ =>
    Matrix.diagonal ![((q ^ (2 * μ 0) : (RatFunc k)ˣ) : RatFunc k), 1,
      ((q ^ (-(2 * μ 0)) : (RatFunc k)ˣ) : RatFunc k)]
  have hp : ∀ μ, (RootDatum.rootLattice C).pairing 0 μ = 2 * μ 0 := by
    intro μ
    have h := (RootDatum.rootLattice C).pairing_root 0 0
    rw [show (RootDatum.rootLattice C).root 0 = Finsupp.single 0 1 from rfl] at h
    conv_lhs => rw [Finsupp.unique_single μ, ← Finsupp.smul_single_one, map_zsmul]
    rw [show (default : Fin 1) = 0 from rfl, h, smul_eq_mul, mul_comm]
    rfl
  have hne : ((q : (RatFunc k)ˣ) : RatFunc k) - (q⁻¹ : (RatFunc k)ˣ) ≠ 0 := by
    simpa [q, show (CartanDatum.typeA 1).d (0 : Fin 1) = 1 from rfl] using
      typeA_one_sub_inv_ne_zero k
  let ρ : Uq (RatFunc k) q (RootDatum.rootLattice C) →ₐ[RatFunc k] Matrix (Fin 3) (Fin 3)
      (RatFunc k) :=
    Uq.lift (fun _ => !![0, c, 0; 0, 0, c; 0, 0, 0]) (fun _ => !![0, 0, 0; 1, 0, 0; 0, 1, 0]) tor
      (by
        simp only [tor]
        rw [← Matrix.diagonal_one]
        congr 1
        funext i
        fin_cases i <;> simp)
      (fun μ ν => by
        simp only [tor, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        fin_cases i <;>
          simp [mul_add, zpow_add₀, mul_comm])
      (fun μ i => by
        rw [Subsingleton.elim i 0, hp]
        ext a b
        simp only [tor, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
        fin_cases a <;> fin_cases b <;> simp <;> field_simp)
      (fun μ i => by
        rw [Subsingleton.elim i 0, hp]
        ext a b
        simp only [tor, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
        fin_cases a <;> fin_cases b <;> simp <;> field_simp)
      (fun i => by
        rw [Subsingleton.elim i 0, show (CartanDatum.typeA 1).d (0 : Fin 1) = 1 from rfl, pow_one,
          eq_inv_smul_iff₀ hne, show (RootDatum.rootLattice C).root 0 = Finsupp.single 0 1 from rfl]
        ext a b
        simp only [tor, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.diagonal_apply]
        fin_cases a <;> fin_cases b <;> simp [c] <;> ring1)
      (fun i j h => (h (Subsingleton.elim i j)).elim)
      (fun i j h => (h (Subsingleton.elim i j)).elim)
      (fun i j h => (h (Subsingleton.elim i j)).elim)
  exact ⟨ρ, fun a => lift_E _ _ _ _ _ _ _ _ _ _ _ a, fun a => lift_F _ _ _ _ _ _ _ _ _ _ _ a,
    fun μ => lift_K _ _ _ _ _ _ _ _ _ _ _ μ⟩

/-- The three-dimensional representation of quantum `sl₂` in the basis `u, F u, F² u` of a
highest weight vector `u`, at every `ζ`. -/
theorem exists_sl2_rep_shift :
    ∃ g : deConciniKacSpecialization k (CartanDatum.typeA 1) ζ →ₐ[k] Matrix (Fin 3) (Fin 3) k,
      g (deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0) = !![0, 0, 0; 1, 0, 0; 0, 1, 0] ∧
        ∀ m : ℤ, g (deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 m)) =
          Matrix.diagonal ![((ζ ^ (2 * m) : kˣ) : k), 1, ((ζ ^ (-(2 * m)) : kˣ) : k)] := by
  obtain ⟨ρ, hρE, hρF, hρK⟩ := exists_sl2_shift_generic k
  have hq := genericParameter_and_inv_mem_laurentSubalgebra k k
  obtain ⟨g, hval⟩ := exists_specialized_rep k _ ζ ρ
    (fun a i j => by
      rw [hρE]
      fin_cases i <;> fin_cases j <;>
        first | exact zero_mem _ | exact add_mem hq.1 hq.2)
    (fun a i j => by
      rw [hρF]
      fin_cases i <;> fin_cases j <;> first | exact zero_mem _ | exact one_mem _)
    (fun μ i j => by
      rw [hρK]
      simp only [Matrix.diagonal_apply]
      split
      · fin_cases i <;>
          first | exact one_mem _ | exact val_zpow_mem _ _ hq.1 hq.2 _
      · exact zero_mem _)
  refine ⟨g, ?_, fun m => ?_⟩
  · ext i j
    rw [deConciniKacSpecialization.F, hval _ i j (if (i : ℕ) = j + 1 then 1 else 0)]
    · fin_cases i <;> fin_cases j <;> simp
    · refine (congrFun (congrFun (hρF 0) i) j).trans ?_
      fin_cases i <;> fin_cases j <;> simp
  · ext i j
    rw [deConciniKacSpecialization.K, hval _ i j
      (if i = j then ⟨_, zpow_mem k ((![1, 0, -1] : Fin 3 → ℤ) i * (2 * m))⟩ else 0)]
    · fin_cases i <;> fin_cases j <;>
        first
        | exact (map_zero (evalAt k ζ)).trans (by simp)
        | exact (evalAt_zpow k ζ _).trans (by simp)
    · refine (congrFun (congrFun (hρK _) i) j).trans ?_
      fin_cases i <;> fin_cases j <;> simp

/-- In quantum `sl₂` at `ζ ^ 2 = -1` the elements `K²` and `F²` are central. -/
theorem sl2_sq_central (h : (ζ : k) ^ 2 = -1) (h2 : (2 : k) ≠ 0) :
    (∀ a, deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 2) * a =
        a * deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 2)) ∧
      ∀ a, deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 ^ 2 * a =
        a * deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 ^ 2 := by
  let C := CartanDatum.typeA 1
  let e := deConciniKacSpecialization.E k C ζ 0
  let f := deConciniKacSpecialization.F k C ζ 0
  let K : (Fin 1 →₀ ℤ) → deConciniKacSpecialization k C ζ := deConciniKacSpecialization.K k C ζ
  have hp : ∀ μ, (RootDatum.rootLattice C).pairing 0 μ = 2 * μ 0 := by
    intro μ
    have h := (RootDatum.rootLattice C).pairing_root 0 0
    rw [show (RootDatum.rootLattice C).root 0 = Finsupp.single 0 1 from rfl] at h
    conv_lhs => rw [Finsupp.unique_single μ, ← Finsupp.smul_single_one, map_zsmul]
    rw [show (default : Fin 1) = 0 from rfl, h, smul_eq_mul, mul_comm]
    rfl
  have hpow : ∀ m : ℤ, ((ζ ^ (2 * m) : kˣ) : k) = (-1) ^ m := fun m => by
    rw [Units.val_zpow_eq_zpow_val, zpow_mul, zpow_ofNat, h]
  have hKe : ∀ μ, K μ * e = (-1 : k) ^ (μ 0) • (e * K μ) := fun μ => by
    rw [← hpow, ← hp]
    exact K_mul_E k C ζ μ 0
  have hKf : ∀ μ, K μ * f = (-1 : k) ^ (μ 0) • (f * K μ) := fun μ => by
    have h0 := K_mul_F k C ζ μ 0
    rw [hp, ← mul_neg, hpow, zpow_neg, ← inv_zpow, inv_neg, inv_one] at h0
    exact h0
  have hne : ((ζ ^ 1 : kˣ) : k) - (((ζ ^ 1)⁻¹ : kˣ) : k) ≠ 0 := by
    intro h0
    rw [pow_one, Units.val_inv_eq_inv_val, sub_eq_zero] at h0
    have : (ζ : k) ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h0]; exact mul_inv_cancel₀ ζ.ne_zero
    rw [h] at this
    exact h2 (by linear_combination -this)
  have hL : (e * f - f * e) * f + f * (e * f - f * e) = 0 := by
    have hd := E_mul_F_sub k C ζ 0
    rw [show (CartanDatum.typeA 1).d (0 : Fin 1) = 1 from rfl,
      show (RootDatum.rootLattice C).root 0 = Finsupp.single 0 1 from rfl] at hd
    have h3 : (K (Finsupp.single 0 1) - K (-Finsupp.single 0 1)) * f +
        f * (K (Finsupp.single 0 1) - K (-Finsupp.single 0 1)) = 0 := by
      rw [sub_mul, mul_sub, hKf, hKf]
      simp
    rw [show K (Finsupp.single 0 1) - K (-Finsupp.single 0 1) = _ from hd, smul_mul_assoc,
      mul_smul_comm, ← smul_add] at h3
    exact (smul_eq_zero.mp h3).resolve_left hne
  have hcK : ∀ μ, f ^ 2 * K μ = K μ * f ^ 2 := fun μ => by
    rw [pow_two, ← mul_assoc (K μ), hKf, smul_mul_assoc, mul_assoc f (K μ), hKf, mul_smul_comm,
      smul_smul, ← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_smul]
  have h2' : (Finsupp.single (0 : Fin 1) (2 : ℤ)) 0 = 2 := Finsupp.single_eq_same
  have gen : ∀ S : Subalgebra k (deConciniKacSpecialization k C ζ),
      e ∈ S → f ∈ S → (∀ μ, K μ ∈ S) → ∀ a, a ∈ S := by
    intro S he hf hK a
    have : (⊤ : Subalgebra k (deConciniKacSpecialization k C ζ)) ≤ S := by
      rw [← adjoin_eq_top k C ζ, Algebra.adjoin_le_iff]
      rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
      · rw [Subsingleton.elim i 0]; exact he
      · rw [Subsingleton.elim i 0]; exact hf
      · exact hK μ
    exact this trivial
  refine ⟨fun a => (Subalgebra.mem_centralizer_iff k).mp
      (gen (Subalgebra.centralizer k {K (Finsupp.single 0 2)}) ?_ ?_ ?_ a) _ rfl,
    fun a => (Subalgebra.mem_centralizer_iff k).mp
      (gen (Subalgebra.centralizer k {f ^ 2}) ?_ ?_ ?_ a) _ rfl⟩
  all_goals intro g; simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff]
  · rintro rfl; rw [hKe, h2', zpow_two, neg_one_mul, neg_neg, one_smul]
  · rintro rfl; rw [hKf, h2', zpow_two, neg_one_mul, neg_neg, one_smul]
  · rintro x rfl; exact ((K_relations k C ζ).2 _ _).trans
      ((congrArg K (add_comm _ _)).trans ((K_relations k C ζ).2 _ _).symm)
  · rintro rfl
    rw [← sub_eq_zero, pow_two]
    linear_combination (norm := noncomm_ring) -hL
  · rintro rfl; rw [pow_two, mul_assoc]
  · rintro x rfl; exact hcK g

/-- For quantum `sl₂` at `ζ ^ 2 = -1` preimages of `K²` and `F²` with the quotient of their
commutator by `v - ζ`. -/
theorem exists_sl2_sq_commutatorQuotient (h : (ζ : k) ^ 2 = -1) :
    ∃ x y z : deConciniKacFormBase k (RootDatum.rootLattice (CartanDatum.typeA 1)),
      mk k (CartanDatum.typeA 1) ζ x =
          deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 2) ∧
      mk k (CartanDatum.typeA 1) ζ y =
          deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 ^ 2 ∧
      mk k (CartanDatum.typeA 1) ζ z = (-8 * (ζ : k) ^ 7) •
          (deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 ^ 2 *
        deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 2)) ∧
      x * y - y * x = (deConciniKacParameter k (RootDatum.rootLattice (CartanDatum.typeA 1)) -
          algebraMap k _ (ζ : k)) * z := by
  let C := CartanDatum.typeA 1
  let x : deConciniKacFormBase k (RootDatum.rootLattice C) :=
      ⟨_, K_mem_deConciniKacFormBase k (RootDatum.rootLattice C) (Finsupp.single 0 2)⟩
  let f : deConciniKacFormBase k (RootDatum.rootLattice C) :=
      ⟨_, F_mem_deConciniKacFormBase k (RootDatum.rootLattice C) 0⟩
  let v : laurentSubalgebra k k := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let w : laurentSubalgebra k k := ⟨_, zpow_mem k (-8 : ℤ)⟩
  let σ : laurentSubalgebra k k :=
    -(w * ∑ j ∈ Finset.range 8, v ^ j * algebraMap k _ (ζ : k) ^ (8 - 1 - j))
  refine ⟨x, f * f, scalar k C σ * (f * f * x), rfl, (map_mul _ _ _).trans (pow_two _).symm, ?_, ?_⟩
  · rw [map_mul, map_mul, map_mul, mk_scalar, ← Algebra.smul_def, pow_two]
    congr 1
    have hv : evalAt k ζ v = (ζ : k) := adjoinUnitEval_unit _ RatFunc.transcendental_X ζ
    have hw : evalAt k ζ w = 1 := by
      rw [evalAt_zpow, show (-8 : ℤ) = 2 * -4 from rfl, Units.val_zpow_eq_zpow_val, zpow_mul,
        zpow_ofNat, h]
      norm_num
    simp only [σ, map_neg, map_mul, map_sum, map_pow, hv, hw, AlgHom.commutes, one_mul]
    simp [Finset.sum_range_succ]
    ring
  · refine Subtype.ext ?_
    have hp : (RootDatum.rootLattice C).pairing 0 (Finsupp.single 0 2) = 4 := by
      have h := (RootDatum.rootLattice C).pairing_root 0 0
      rw [show (RootDatum.rootLattice C).root 0 = Finsupp.single 0 1 from rfl] at h
      rw [← Finsupp.smul_single_one, map_zsmul, h]
      rfl
    have hK := Uq.K_mul_F (k := RatFunc k) (q := genericParameter k) (R := (RootDatum.rootLattice
        C))
      (Finsupp.single 0 2) 0
    rw [hp] at hK
    have hσ : ((genericParameter k : RatFunc k) - algebraMap k (RatFunc k) (ζ : k)) *
        (σ : RatFunc k) = ((genericParameter k ^ (-8 : ℤ) : (RatFunc k)ˣ) : RatFunc k) - 1 := by
      have hg := geom_sum₂_mul (genericParameter k : RatFunc k)
        (algebraMap k (RatFunc k) (ζ : k)) 8
      have h8 : algebraMap k (RatFunc k) (ζ : k) ^ 8 = 1 := by
        rw [← map_pow, show (ζ : k) ^ 8 = ((ζ : k) ^ 2) ^ 4 by ring, h]
        norm_num
      have hσv : (σ : RatFunc k) = -(((genericParameter k ^ (-8 : ℤ) : (RatFunc k)ˣ) : RatFunc k) *
          ∑ j ∈ Finset.range 8, (genericParameter k : RatFunc k) ^ j *
            algebraMap k (RatFunc k) (ζ : k) ^ (8 - 1 - j)) := by
        simp [σ, v, w]
      rw [hσv]
      have hw1 : ((genericParameter k ^ (-8 : ℤ) : (RatFunc k)ˣ) : RatFunc k) *
          (genericParameter k : RatFunc k) ^ 8 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
        simp
      linear_combination -((genericParameter k ^ (-8 : ℤ) : (RatFunc k)ˣ) : RatFunc k) * hg +
        ((genericParameter k ^ (-8 : ℤ) : (RatFunc k)ˣ) : RatFunc k) * h8 - hw1
    let U := Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
    have hs : ((scalar k C σ : deConciniKacFormBase k (RootDatum.rootLattice C)) : U) =
        algebraMap (RatFunc k) U (σ : RatFunc k) := rfl
    have hx : ((deConciniKacParameter k (RootDatum.rootLattice C) -
        algebraMap k _ (ζ : k) : deConciniKacFormBase k (RootDatum.rootLattice C)) :
        U) = algebraMap (RatFunc k) U
          ((genericParameter k : RatFunc k) - algebraMap k (RatFunc k) (ζ : k)) := by
      rw [map_sub]; rfl
    have hKF : Uq.K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (Finsupp.single 0 2)
        *
        (Uq.F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) 0 *
            Uq.F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) 0) =
        ((genericParameter k ^ (-8 : ℤ) : (RatFunc k)ˣ) : RatFunc k) •
          (Uq.F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) 0 *
              Uq.F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) 0 *
            Uq.K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) (Finsupp.single 0 2))
                := by
      rw [← mul_assoc, hK, smul_mul_assoc, mul_assoc, hK, mul_smul_comm, smul_smul,
        ← Units.val_mul, ← zpow_add, ← mul_assoc]
      norm_num
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub] at hx ⊢
    rw [hx, hs]
    change Uq.K _ _ (RootDatum.rootLattice C) _ * (Uq.F _ _ (RootDatum.rootLattice C) 0 *
        Uq.F _ _ (RootDatum.rootLattice C) 0) -
        Uq.F _ _ (RootDatum.rootLattice C) 0 * Uq.F _ _ (RootDatum.rootLattice C) 0 *
            Uq.K _ _ (RootDatum.rootLattice C) _ = _ * (_ * (Uq.F _ _ (RootDatum.rootLattice C) 0 *
            Uq.F _ _ (RootDatum.rootLattice C) 0 *
          Uq.K _ _ (RootDatum.rootLattice C) _))
    rw [hKF, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, hσ, sub_smul, one_smul]

/-- That value is not zero when `2` is not. -/
theorem sl2_sq_value_ne_zero (h2 : (2 : k) ≠ 0) :
    (-8 * (ζ : k) ^ 7) • (deConciniKacSpecialization.F k (CartanDatum.typeA 1) ζ 0 ^ 2 *
      deConciniKacSpecialization.K k (CartanDatum.typeA 1) ζ (Finsupp.single 0 2)) ≠ 0 := by
  obtain ⟨g, hF, hK⟩ := exists_sl2_rep_shift k ζ
  intro h0
  have h1 := congrArg (fun a => g a 2 0) h0
  simp [hF, hK, pow_two, Matrix.vecMul_diagonal] at h1
  exact h2 (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by
    norm_num
    simpa using h1))

end QuantumGroup.Uq.deConciniKacSpecialization

end
