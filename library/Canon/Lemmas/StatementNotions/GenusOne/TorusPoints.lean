/-
The points of a torus, the power maps and the invariants of a finite group of automorphisms.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusExpansion
import Canon.Lemmas.StatementNotions.GenusOne.TorusInvariants
import Mathlib.RingTheory.Invariant.Basic

/-!
# The points of a torus

The points of the torus with characters `Λ` are the homomorphisms `c` of `Λ` to the units of the
ground field.  Functions are determined by their expansions at finitely many points, up to powers of
the ideals of these points (`StatementNotions.GenusOne.torusGerm.exists_forall_sub_expand_mem`).

The automorphisms of `Λ` act on the points (`StatementNotions.GenusOne.movePoint`) and on the
functions.  The functions on the torus are finite over the invariants of a finite group
(`StatementNotions.GenusOne.finite_torusInvariants`) and over the powers of the characters
(`StatementNotions.GenusOne.finite_torusPower`).
-/

noncomputable section

open AddMonoidAlgebra Multiplicative IsLocalRing

namespace StatementNotions.GenusOne

variable {k Λ : Type*} [Field k] [AddCommGroup Λ]

instance (c : Multiplicative Λ →* kˣ) : (RingHom.ker (torusValue c)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k _ a, AlgHom.commutes _ a⟩

/-- Points with the same ideal are equal. -/
theorem ker_torusValue_injective :
    Function.Injective fun c : Multiplicative Λ →* kˣ => RingHom.ker (torusValue c) := by
  intro c d h
  refine MonoidHom.ext fun x => Units.ext ?_
  have h1 : single (toAdd x) 1 - algebraMap k _ (c x : k) ∈ RingHom.ker (torusValue c) := by
    rw [RingHom.mem_ker, map_sub, torusValue_single, AlgHom.commutes, one_mul]
    exact sub_self _
  rw [show RingHom.ker (torusValue c) = RingHom.ker (torusValue d) from h, RingHom.mem_ker,
    map_sub, torusValue_single, AlgHom.commutes, one_mul] at h1
  exact (sub_eq_zero.1 h1).symm

namespace torusGerm

/-- The value of an expansion. -/
theorem expand_sub_algebraMap_mem (c : Multiplicative Λ →* kˣ) (m : ℕ) (f : AddMonoidAlgebra k Λ) :
    expand c m f - algebraMap k _ (torusValue c f) ∈ maximalIdeal (torusGerm k Λ) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem hf hg
  | single x a =>
    rw [expand_single, torusValue_single, ← mul_sub_one]
    refine Ideal.mul_mem_left _ _ ?_
    rw [char_apply, ← map_pow, ← map_one (algebraMap (AddMonoidAlgebra k Λ) (torusGerm k Λ)),
      ← map_sub, ← pow_one (maximalIdeal _), algebraMap_mem_maximalIdeal_pow, pow_one]
    simp [RingHom.mem_ker]

/-- An expansion vanishes at the unit if the function vanishes at the point. -/
theorem expand_mem_maximalIdeal {c : Multiplicative Λ →* kˣ} {m : ℕ} {f : AddMonoidAlgebra k Λ} :
    expand c m f ∈ maximalIdeal (torusGerm k Λ) ↔ f ∈ RingHom.ker (torusValue c) := by
  have h1 := expand_sub_algebraMap_mem c m f
  rw [← sub_add_cancel (expand c m f) (algebraMap k _ (torusValue c f)),
    Ideal.add_mem_iff_right _ h1, RingHom.mem_ker]
  refine ⟨fun h => by_contra fun h0 => ?_, fun h => by rw [h, map_zero]; exact zero_mem _⟩
  exact (mem_maximalIdeal _).1 h ((isUnit_iff_ne_zero.2 h0).map _)

variable [CharZero k] {m : ℕ} (hm : m ≠ 0) {D : Type*} [Finite D] {c : D → Multiplicative Λ →* kˣ}
  (hc : Function.Injective c)

include hm hc

/-- Germs at finitely many points are the expansions of one function up to powers of the maximal
ideal. -/
theorem exists_forall_sub_expand_mem (n : ℕ) (g : D → torusGerm k Λ) :
    ∃ f, ∀ d, g d - expand (c d) m f ∈ maximalIdeal (torusGerm k Λ) ^ n := by
  choose f hf using fun d => exists_sub_expand_mem hm (c d) n (g d)
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun d => RingHom.ker (torusValue (c d)) ^ n) (fun d e hde =>
      (Ideal.isCoprime_of_isMaximal fun h => hde (hc (ker_torusValue_injective h))).pow) f
  refine ⟨r, fun d => ?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (expand (c d) m (f d)), ← map_sub]
  refine sub_mem (hf d) ?_
  have h1 : RingHom.ker (torusValue (c d)) ≤
      (maximalIdeal (torusGerm k Λ)).comap (expand (c d) m) := fun _ => expand_mem_maximalIdeal.2
  exact Ideal.le_comap_pow _ n (Ideal.pow_right_mono h1 n (hr d))

omit [CharZero k] hm in
/-- The powers of the ideal of finitely many points. -/
theorem mem_iInf_ker_pow {n : ℕ} {f : AddMonoidAlgebra k Λ}
    (hf : ∀ d, f ∈ RingHom.ker (torusValue (c d)) ^ n) :
    f ∈ (⨅ d, RingHom.ker (torusValue (c d))) ^ n := by
  have := Fintype.ofFinite D
  have h1 : ∀ d ∈ Finset.univ, ∀ e ∈ Finset.univ, d ≠ e →
      IsCoprime (RingHom.ker (torusValue (c d))) (RingHom.ker (torusValue (c e))) :=
    fun d _ e _ hde => Ideal.isCoprime_of_isMaximal fun h => hde (hc (ker_torusValue_injective h))
  have h2 := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
    (J := fun d => RingHom.ker (torusValue (c d))) h1
  have h3 := Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
    (J := fun d => RingHom.ker (torusValue (c d)) ^ n) fun d hd e he hde => (h1 d hd e he hde).pow
  simp only [Finset.mem_univ, iInf_pos] at h2 h3
  rw [← h2, ← Finset.prod_pow, h3]
  exact (Submodule.mem_iInf _).2 hf

end torusGerm


/-- The action of the automorphisms of the characters on the points of the torus. -/
def movePoint (w : Λ ≃ₗ[ℤ] Λ) (c : Multiplicative Λ →* kˣ) : Multiplicative Λ →* kˣ :=
  c.comp (AddMonoidHom.toMultiplicative (w.symm.toLinearMap.toAddMonoidHom))

@[simp] theorem movePoint_apply (w : Λ ≃ₗ[ℤ] Λ) (c : Multiplicative Λ →* kˣ)
    (x : Multiplicative Λ) : movePoint w c x = c (ofAdd (w.symm x.toAdd)) := rfl

theorem movePoint_mul (w v : Λ ≃ₗ[ℤ] Λ) (c : Multiplicative Λ →* kˣ) :
    movePoint (w * v) c = movePoint w (movePoint v c) := rfl

theorem movePoint_one (c : Multiplicative Λ →* kˣ) : movePoint 1 c = c := rfl

theorem movePoint_pow (w : Λ ≃ₗ[ℤ] Λ) (c : Multiplicative Λ →* kˣ) (l : ℕ) :
    movePoint w (c ^ l) = movePoint w c ^ l := rfl

/-- The functions on the torus that a group of automorphisms of the characters fixes. -/
def torusInvariants (k : Type*) [Field k] (W : Subgroup (Λ ≃ₗ[ℤ] Λ)) :
    Subalgebra k (AddMonoidAlgebra k Λ) where
  carrier := {f | ∀ w ∈ W, AddMonoidAlgebra.domCongr k k w.toAddEquiv f = f}
  mul_mem' hf hg w hw := by rw [map_mul, hf w hw, hg w hw]
  add_mem' hf hg w hw := by rw [map_add, hf w hw, hg w hw]
  algebraMap_mem' r w _ := AlgEquiv.commutes _ r

/-- The automorphisms of the characters in a group that fix a point. -/
def pointStabiliser (W : Subgroup (Λ ≃ₗ[ℤ] Λ)) (s : Multiplicative Λ →* kˣ) :
    Subgroup (Λ ≃ₗ[ℤ] Λ) where
  carrier := {w | w ∈ W ∧ movePoint w s = s}
  mul_mem' h h' := ⟨W.mul_mem h.1 h'.1, by rw [movePoint_mul, h'.2, h.2]⟩
  one_mem' := ⟨W.one_mem, rfl⟩
  inv_mem' {w} h := ⟨W.inv_mem h.1, by
    nth_rw 1 [← h.2]
    rw [← movePoint_mul, inv_mul_cancel, movePoint_one]⟩

/-- The power map of the torus. -/
def torusPower (k Λ : Type*) [Field k] [AddCommGroup Λ] (l : ℕ) :
    AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k Λ :=
  AddMonoidAlgebra.mapDomainAlgHom k k (nsmulAddMonoidHom l)

theorem torusPower_single (l : ℕ) (x : Λ) (a : k) :
    torusPower k Λ l (single x a) = single (l • x) a := by
  simp [torusPower]

theorem domCongr_torusPower (w : Λ ≃+ Λ) (l : ℕ) (f : AddMonoidAlgebra k Λ) :
    AddMonoidAlgebra.domCongr k k w (torusPower k Λ l f) =
      torusPower k Λ l (AddMonoidAlgebra.domCongr k k w f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single x a => simp [torusPower_single]

namespace torusGerm

/-- The automorphisms of the characters permute the expansions at the points. -/
theorem smul_expand (w : Λ ≃ₗ[ℤ] Λ) (c : Multiplicative Λ →* kˣ) (m : ℕ)
    (f : AddMonoidAlgebra k Λ) : w • expand c m f =
      expand (movePoint w c) m (AddMonoidAlgebra.domCongr k k w.toAddEquiv f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, smul_add, hf, hg]
  | single x a =>
    rw [expand_single, AddMonoidAlgebra.domCongr_single, expand_single, smul_mul', smul_pow',
      smul_char, smul_algebraMap_self]
    simp

/-- The expansion of the pullback of a function by a power map. -/
theorem expand_torusPower (c : Multiplicative Λ →* kˣ) (m l : ℕ) (f : AddMonoidAlgebra k Λ) :
    expand c m (torusPower k Λ l f) = expand (c ^ l) (l * m) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x a =>
    rw [torusPower_single, expand_single, expand_single, ofAdd_nsmul, map_pow, map_pow, pow_mul]
    rfl

end torusGerm

/-- The action on the functions on a torus. -/
@[reducible] def torusAction (k : Type*) [Field k] (W : Subgroup (Λ ≃ₗ[ℤ] Λ)) :
    MulSemiringAction W (AddMonoidAlgebra k Λ) where
  smul w f := AddMonoidAlgebra.domCongr k k w.1.toAddEquiv f
  one_smul f := by
    change AddMonoidAlgebra.domCongr k k _ f = f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg]
    | single x a => simp
  mul_smul w v f := by
    change AddMonoidAlgebra.domCongr k k _ f = AddMonoidAlgebra.domCongr k k _
      (AddMonoidAlgebra.domCongr k k _ f)
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | single x a => simp
  smul_zero w := map_zero (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv)
  smul_add w := map_add (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv)
  smul_one w := map_one (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv)
  smul_mul w := map_mul (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv)

/-- The value of a function at a translated point. -/
theorem torusValue_movePoint (w : Λ ≃ₗ[ℤ] Λ) (c : Multiplicative Λ →* kˣ)
    (f : AddMonoidAlgebra k Λ) :
    torusValue (movePoint w c) (AddMonoidAlgebra.domCongr k k w.toAddEquiv f) = torusValue c f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x a => simp [torusValue_single]

/-- Points that the invariants of a finite group do not separate are conjugate. -/
theorem exists_movePoint_eq {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {c d : Multiplicative Λ →* kˣ}
    (h : ∀ f ∈ torusInvariants k W, torusValue c f = 0 → torusValue d f = 0) :
    ∃ w ∈ W, movePoint w c = d := by
  let _ := torusAction k W
  have : Algebra.IsInvariant (torusInvariants k W) (AddMonoidAlgebra k Λ) W :=
    ⟨fun f hf => ⟨⟨f, fun w hw => hf ⟨w, hw⟩⟩, rfl⟩⟩
  have : SMulCommClass W (torusInvariants k W) (AddMonoidAlgebra k Λ) := ⟨fun w a f => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * _) (a.2 w w.2)⟩
  have h1 (c : Multiplicative Λ →* kˣ) :
      ((RingHom.ker (torusValue c)).under (torusInvariants k W)).IsMaximal := by
    have := Algebra.IsInvariant.isIntegral (torusInvariants k W) (AddMonoidAlgebra k Λ) W
    infer_instance
  obtain ⟨w, hw⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (torusInvariants k W)
    (AddMonoidAlgebra k Λ) W (RingHom.ker (torusValue c)) (RingHom.ker (torusValue d))
    ((h1 c).eq_of_le (h1 d).ne_top fun f hf => h f f.2 hf)
  refine ⟨w, w.2, ker_torusValue_injective (hw.trans (Ideal.ext fun f => ?_)).symm⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, RingHom.mem_ker, RingHom.mem_ker,
    ← torusValue_movePoint w.1]
  exact iff_of_eq (congrArg (torusValue _ · = 0) (smul_inv_smul w f))

variable [Module.Finite ℤ Λ]

/-- Finitely many points of a torus have a given power. -/
theorem finite_setOf_pow_eq {l : ℕ} (hl : l ≠ 0) (s : Multiplicative Λ →* kˣ) :
    {c : Multiplicative Λ →* kˣ | c ^ l = s}.Finite := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := ℤ) (M := Λ)
  have h1 (a : kˣ) : {z : kˣ | z ^ l = a}.Finite := by
    have h2 : {z : k | z ^ l = a}.Finite := by
      have := (Polynomial.X ^ l - Polynomial.C (a : k)).roots.toFinset.finite_toSet
      refine this.subset fun z hz => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hl) _)]
      simp [hz.symm]
    exact (h2.preimage Units.val_injective.injOn).subset fun z hz => by
      simpa using congrArg Units.val hz
  let φ (c : Multiplicative Λ →* kˣ) (t : T) : kˣ := c (ofAdd (t : Λ))
  have hφ : Function.Injective φ := by
    intro c d h
    have h2 : (MonoidHom.toAdditiveRight c).toIntLinearMap =
        (MonoidHom.toAdditiveRight d).toIntLinearMap :=
      LinearMap.ext_on hT fun x hx => congrArg Additive.ofMul (congrFun h ⟨x, hx⟩)
    exact MonoidHom.ext fun x => congrArg Additive.toMul (LinearMap.congr_fun h2 x.toAdd)
  refine (Set.Finite.preimage hφ.injOn (Set.Finite.pi' fun t => h1 (s (ofAdd (t : Λ))))).subset ?_
  rintro c rfl t
  rfl

/-- The power map of a torus is finite. -/
theorem finite_torusPower {l : ℕ} (hl : l ≠ 0) :
    (torusPower k Λ l : AddMonoidAlgebra k Λ →+* AddMonoidAlgebra k Λ).Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.2 ⟨fun f => ?_, ?_⟩
  · induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact RingHom.isIntegralElem_zero _
    | add f g hf hg => exact hf.add _ hg
    | single x a =>
      have h1 := Polynomial.monic_X_pow_sub_C (single x (a ^ l) : AddMonoidAlgebra k Λ) hl
      refine ⟨_, h1, ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, single_pow]
      exact sub_eq_zero.2 (torusPower_single l x _).symm
  · refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (AddMonoidAlgebra k Λ)) ?_
    rw [show (torusPower k Λ l : AddMonoidAlgebra k Λ →+* AddMonoidAlgebra k Λ).comp
      (algebraMap k _) = algebraMap k _ from AlgHom.comp_algebraMap _]
    exact RingHom.finiteType_algebraMap.2 inferInstance

/-- The functions on a torus are finite over the invariants of a finite group. -/
theorem finite_torusInvariants (W : Subgroup (Λ ≃ₗ[ℤ] Λ)) [Finite W] :
    Module.Finite (torusInvariants k W) (AddMonoidAlgebra k Λ) := by
  let _ := torusAction k W
  have : Algebra.IsInvariant (torusInvariants k W) (AddMonoidAlgebra k Λ) W :=
    ⟨fun f hf => ⟨⟨f, fun w hw => hf ⟨w, hw⟩⟩, rfl⟩⟩
  have := Algebra.IsInvariant.isIntegral (torusInvariants k W) (AddMonoidAlgebra k Λ) W
  have : Algebra.FiniteType (torusInvariants k W) (AddMonoidAlgebra k Λ) :=
    .of_restrictScalars_finiteType k _ _
  exact Algebra.IsIntegral.finite

end StatementNotions.GenusOne
