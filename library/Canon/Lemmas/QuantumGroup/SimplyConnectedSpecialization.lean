/-
Lemmas on the specialisation of the De Concini–Kac form of the simply connected quantum group.
-/
import Canon.QuantumGroup.SimplyConnectedSpecialization
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization

/-!
# The simply connected De Concini–Kac algebra at `q = ζ`

Let `U_A` be the De Concini–Kac form of the simply connected quantum group over `A = k[q, q⁻¹]`,
and `U_ζ` its quotient by `q - ζ`.

* `mk_parameter`, `existsUnique_lift`, `mk_eq_mk_iff`: a map out of `U_A` that sends `q` to `ζ`
  factors in one way through `U_ζ`, and elements of `U_A` have the same class exactly when they
  differ by a multiple of `q - ζ`.
* `mk_scalar`, `mk_smul`: a Laurent polynomial acts on `U_ζ` by its value at `ζ`.
* `K_relations`, `K_mul_E`, `K_mul_F`, `E_mul_F_sub`, `adjoin_eq_top`: the classes of the `E_i`,
  `F_i` and `K_λ` satisfy the relations at `ζ` and generate `U_ζ`.
-/

noncomputable section

namespace QuantumGroup.Uq.simplyConnectedSpecialization

open deConciniKacSpecialization (evalAt zpow_mem evalAt_zpow)

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)
  (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1)

/-- Every element of `U_ζ` is a class. -/
theorem mk_surjective : Function.Surjective (mk k C ζ hζ) :=
  RingQuot.mkAlgHom_surjective k _

/-- The class of `q` is the scalar `ζ`. -/
theorem mk_parameter :
    mk k C ζ hζ (deConciniKacParameter k C.weightDatum) =
      algebraMap k (simplyConnectedSpecialization k C ζ hζ) (ζ : k) :=
  (RingQuot.mkAlgHom_rel k (s := deConciniKacSpecializationRel k C.weightDatum ζ)
    (x := deConciniKacParameter k C.weightDatum)
    (y := algebraMap k (deConciniKacFormBase k C.weightDatum) (ζ : k)) ⟨rfl, rfl⟩).trans
    (AlgHom.commutes _ _)

/-- A map out of the form that sends `q` to `ζ` factors in exactly one way. -/
theorem existsUnique_lift {B : Type*} [Semiring B] [Algebra k B]
    (f : deConciniKacFormBase k C.weightDatum →ₐ[k] B)
    (hf : f (deConciniKacParameter k C.weightDatum) = algebraMap k B (ζ : k)) :
    ∃! g : simplyConnectedSpecialization k C ζ hζ →ₐ[k] B, g.comp (mk k C ζ hζ) = f := by
  have hrel : ∀ ⦃a b⦄, deConciniKacSpecializationRel k C.weightDatum ζ a b → f a = f b := by
    rintro a b ⟨rfl, rfl⟩
    rw [hf, AlgHom.commutes]
  refine ⟨RingQuot.liftAlgHom k ⟨f, hrel⟩,
    AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply k f hrel x, fun g hg => ?_⟩
  refine RingQuot.ringQuot_ext' k _ _ ?_
  exact hg.trans (AlgHom.ext fun x => (RingQuot.liftAlgHom_mkAlgHom_apply k f hrel x).symm)

/-- A Laurent polynomial is an element of the form. -/
def scalar : laurentSubalgebra k k →ₐ[k] deConciniKacFormBase k C.weightDatum :=
  (IsScalarTower.toAlgHom k (laurentSubalgebra k k)
    (Uq (RatFunc k) (genericParameter k) C.weightDatum)).codRestrict _
      fun c => (Uq.deConciniKacForm k k C.weightDatum).algebraMap_mem c

/-- The class of a Laurent polynomial is its value at `ζ`. -/
theorem mk_scalar (c : laurentSubalgebra k k) :
    mk k C ζ hζ (scalar k C c) =
      algebraMap k (simplyConnectedSpecialization k C ζ hζ) (evalAt k ζ c) := by
  have hX : mk k C ζ hζ (scalar k C ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) =
      algebraMap k _ (ζ : k) := mk_parameter k C ζ hζ
  set x : laurentSubalgebra k k := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ with hx
  let y : laurentSubalgebra k k :=
    ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hY : mk k C ζ hζ (scalar k C y) = algebraMap k _ ((ζ⁻¹ : kˣ) : k) := by
    have h1 : x * y = 1 := Subtype.ext (Units.mul_inv (genericParameter k))
    have h2 := congrArg (fun t => mk k C ζ hζ (scalar k C t)) h1
    simp only [map_mul, map_one, hX] at h2
    calc mk k C ζ hζ (scalar k C y)
        = algebraMap k _ ((ζ⁻¹ : kˣ) : k) *
            (algebraMap k _ (ζ : k) * mk k C ζ hζ (scalar k C y)) := by
          rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      _ = _ := by rw [h2, mul_one]
  obtain ⟨c, hc⟩ := c
  induction hc using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact hX.trans (congrArg _ (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ).symm)
    · exact hY.trans (congrArg _ (adjoinUnitEval_unit_inv _ RatFunc.transcendental_X ζ).symm)
  | algebraMap r =>
    exact ((mk k C ζ hζ).comp (scalar k C)).commutes r |>.trans
      (congrArg _ ((evalAt k ζ).commutes r).symm)
  | add a b ha hb iha ihb =>
    have e : (⟨a + b, _⟩ : laurentSubalgebra k k) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [e, map_add, map_add, map_add, map_add, iha, ihb]
  | mul a b ha hb iha ihb =>
    have e : (⟨a * b, _⟩ : laurentSubalgebra k k) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, map_mul, map_mul, map_mul, iha, ihb]

/-- Scaling by a Laurent polynomial becomes scaling by its value at `ζ`. -/
theorem mk_smul {c : RatFunc k} (hc : c ∈ laurentSubalgebra k k)
    (x y : deConciniKacFormBase k C.weightDatum)
    (h : (y : Uq (RatFunc k) (genericParameter k) C.weightDatum) = c • (x : _)) :
    mk k C ζ hζ y = evalAt k ζ ⟨c, hc⟩ • mk k C ζ hζ x := by
  have e : y = scalar k C ⟨c, hc⟩ * x :=
    Subtype.ext (h.trans
      (Algebra.smul_def c (x : Uq (RatFunc k) (genericParameter k) C.weightDatum)))
  rw [e, map_mul, mk_scalar, ← Algebra.smul_def]

/-- `K_0 = 1` and `K_λ K_μ = K_(λ + μ)`. -/
theorem K_relations : K k C ζ hζ 0 = 1 ∧ ∀ x y, K k C ζ hζ x * K k C ζ hζ y = K k C ζ hζ (x + y) :=
  ⟨(congrArg (mk k C ζ hζ) (Subtype.ext Uq.K_zero)).trans (map_one _), fun x y =>
    (map_mul (mk k C ζ hζ) _ _).symm.trans (congrArg (mk k C ζ hζ) (Subtype.ext (Uq.K_mul_K x y)))⟩

/-- `K_λ E_i = ζ ^ (λ, α_i) E_i K_λ`. -/
theorem K_mul_E (x : I → ℤ) (i : I) :
    K k C ζ hζ x * E k C ζ hζ i =
      ((ζ ^ C.weightDatum.pairing i x : kˣ) : k) • (E k C ζ hζ i * K k C ζ hζ x) := by
  rw [← evalAt_zpow, K, E, ← map_mul, ← map_mul]
  exact mk_smul k C ζ hζ _ _ _ (Uq.K_mul_E x i)

/-- `K_λ F_i = ζ ^ (-(λ, α_i)) F_i K_λ`. -/
theorem K_mul_F (x : I → ℤ) (i : I) :
    K k C ζ hζ x * F k C ζ hζ i =
      ((ζ ^ (-C.weightDatum.pairing i x) : kˣ) : k) • (F k C ζ hζ i * K k C ζ hζ x) := by
  rw [← evalAt_zpow, K, F, ← map_mul, ← map_mul]
  exact mk_smul k C ζ hζ _ _ _ (Uq.K_mul_F x i)

/-- `(ζ_i - ζ_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`, where `K_i = K_(α_i)`. -/
theorem E_mul_F_sub (i : I) :
    K k C ζ hζ (C.weightDatum.root i) - K k C ζ hζ (-C.weightDatum.root i) =
      (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
        (E k C ζ hζ i * F k C ζ hζ i - F k C ζ hζ i * E k C ζ hζ i) := by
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
  simp only [K, E, F, ← map_mul, ← map_sub]
  rw [← he]
  refine mk_smul k C ζ hζ _ _ _ ?_
  change Uq.K (RatFunc k) _ C.weightDatum _ - Uq.K (RatFunc k) _ C.weightDatum _ =
    _ • (Uq.E (RatFunc k) _ C.weightDatum i * Uq.F (RatFunc k) _ C.weightDatum i -
      Uq.F (RatFunc k) _ C.weightDatum i * Uq.E (RatFunc k) _ C.weightDatum i)
  rw [Uq.E_mul_F_sub, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- The classes of the generators generate. -/
theorem adjoin_eq_top :
    Algebra.adjoin k
      (Set.range (E k C ζ hζ) ∪ Set.range (F k C ζ hζ) ∪ Set.range (K k C ζ hζ)) = ⊤ := by
  set S := Algebra.adjoin k
    (Set.range (E k C ζ hζ) ∪ Set.range (F k C ζ hζ) ∪ Set.range (K k C ζ hζ))
  suffices key : ∀ x, x ∈ Uq.deConciniKacForm k k C.weightDatum →
      ∀ z : deConciniKacFormBase k C.weightDatum,
        (z : Uq (RatFunc k) (genericParameter k) C.weightDatum) = x → mk k C ζ hζ z ∈ S by
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨x, rfl⟩ := mk_surjective k C ζ hζ z
    exact key _ ((Subalgebra.mem_restrictScalars k).mp x.2) x rfl
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    intro z hz
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · obtain rfl : z = ⟨_, E_mem_deConciniKacFormBase k C.weightDatum i⟩ := Subtype.ext hz
      exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩))
    · obtain rfl : z = ⟨_, F_mem_deConciniKacFormBase k C.weightDatum i⟩ := Subtype.ext hz
      exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩))
    · obtain rfl : z = ⟨_, K_mem_deConciniKacFormBase k C.weightDatum μ⟩ := Subtype.ext hz
      exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨μ, rfl⟩)
  | algebraMap a =>
    intro z hz
    have e : z = scalar k C a := Subtype.ext hz
    rw [e, mk_scalar]
    exact Subalgebra.algebraMap_mem _ _
  | add a b ha hb iha ihb =>
    intro z hz
    let za : deConciniKacFormBase k C.weightDatum := ⟨a, (Subalgebra.mem_restrictScalars k).mpr ha⟩
    let zb : deConciniKacFormBase k C.weightDatum := ⟨b, (Subalgebra.mem_restrictScalars k).mpr hb⟩
    have e : z = za + zb := Subtype.ext hz
    rw [e, map_add]
    exact Subalgebra.add_mem _ (iha za rfl) (ihb zb rfl)
  | mul a b ha hb iha ihb =>
    intro z hz
    let za : deConciniKacFormBase k C.weightDatum := ⟨a, (Subalgebra.mem_restrictScalars k).mpr ha⟩
    let zb : deConciniKacFormBase k C.weightDatum := ⟨b, (Subalgebra.mem_restrictScalars k).mpr hb⟩
    have e : z = za * zb := Subtype.ext hz
    rw [e, map_mul]
    exact Subalgebra.mul_mem _ (iha za rfl) (ihb zb rfl)

/-- `q - ζ` is central in the form. -/
theorem parameter_sub_mul_comm (x : deConciniKacFormBase k C.weightDatum) :
    (deConciniKacParameter k C.weightDatum - algebraMap k _ (ζ : k)) * x =
      x * (deConciniKacParameter k C.weightDatum - algebraMap k _ (ζ : k)) := by
  have h : deConciniKacParameter k C.weightDatum * x = x * deConciniKacParameter k C.weightDatum :=
    Subtype.ext (Algebra.commutes _ _)
  rw [sub_mul, mul_sub, h, Algebra.commutes]

/-- Multiplication by `q - ζ` is injective on the form. -/
theorem parameter_sub_mul_injective :
    Function.Injective fun x : deConciniKacFormBase k C.weightDatum =>
      (deConciniKacParameter k C.weightDatum - algebraMap k _ (ζ : k)) * x := by
  intro x y h
  have hne : (RatFunc.X : RatFunc k) - algebraMap k (RatFunc k) (ζ : k) ≠ 0 :=
    sub_ne_zero.mpr fun e => RatFunc.transcendental_X (K := k)
      (e ▸ isAlgebraic_algebraMap (R := k) (A := RatFunc k) (ζ : k))
  have hc := congrArg Subtype.val h
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, deConciniKacParameter,
    Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply k (RatFunc k)
      (Uq (RatFunc k) (genericParameter k) C.weightDatum), ← map_sub, ← Algebra.smul_def] at hc
  exact Subtype.ext (smul_right_injective _ hne hc)

/-- Two elements of the form have the same class exactly when they differ by a multiple of
`q - ζ`. -/
theorem mk_eq_mk_iff (x y : deConciniKacFormBase k C.weightDatum) :
    mk k C ζ hζ x = mk k C ζ hζ y ↔
      ∃ w, x - y = (deConciniKacParameter k C.weightDatum - algebraMap k _ (ζ : k)) * w := by
  set t := deConciniKacParameter k C.weightDatum - algebraMap k _ (ζ : k) with ht
  constructor
  · intro h
    let c : RingCon (deConciniKacFormBase k C.weightDatum) :=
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
    have hrel : c.mkₐ k (deConciniKacParameter k C.weightDatum) =
        algebraMap k c.Quotient (ζ : k) := by
      rw [← (c.mkₐ k).commutes]
      exact (RingCon.eq c).mpr ⟨1, (mul_one _).symm⟩
    obtain ⟨g, hg, -⟩ := existsUnique_lift k C ζ hζ (c.mkₐ k) hrel
    exact (RingCon.eq c).mp ((DFunLike.congr_fun hg x).symm.trans
      ((congrArg g h).trans (DFunLike.congr_fun hg y)))
  · rintro ⟨w, hw⟩
    have h0 : mk k C ζ hζ t = 0 := by rw [ht, map_sub, mk_parameter, AlgHom.commutes, sub_self]
    rw [← sub_eq_zero, ← map_sub, hw, map_mul, h0, zero_mul]

end QuantumGroup.Uq.simplyConnectedSpecialization

end
