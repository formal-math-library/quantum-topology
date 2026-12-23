/-
The integral form of De Concini and Procesi comes from the generic quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.OfGeneric
import Canon.Lemmas.Links3.QuantumGroup.ScaledForm
import Canon.Published3.QuantumGroup.DeConciniProcesi

/-!
# The form `V_ℤ` and the generic quantum group

The integral form `V_ℤ` of De Concini and Procesi inside `U_h(𝔤)` consists of the elements that come
from the form of the same name of the generic quantum group, the one over `ℚ(X)`. A basis of the
latter along a longest reduced word gives one of `V_ℤ`.

## Main definitions

* `Published3.DeConciniProcesi.image ht V`: the elements of `U_h(𝔤)` that come from a subalgebra `V`
  of the generic quantum group.
* `Published3.DeConciniProcesi.preimage ht S`: the elements of the generic quantum group whose image
  lies in a subalgebra `S` of `U_h(𝔤)`.

## Main results

* `Published3.DeConciniProcesi.form_eq_image`: the form `V_ℤ` comes from the generic quantum group.
* `Published3.DeConciniProcesi.form_eq_span`: the products `(q; q)_m (q; q)_n F^(m) K_γ E^(n)` of a
  longest word span the form `V_ℤ`.
-/

noncomputable section

namespace Published3.DeConciniProcesi

open PowerSeries TensorProduct _root_.QuantumGroup

section Scalars

variable {k : Type*} [Field k] [Algebra ℚ k] {t : k⟦X⟧} (ht : constantCoeff t ≠ 0)

/-- The homomorphism `ℚ(X) → Frac k⟦X⟧` carries Laurent polynomials with integral coefficients to
Laurent polynomials in `v = e^{t h}`. -/
theorem exists_genericHom_eq {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    ∃ b ∈ UhB.integerRing k t,
      UhB.genericHom k t ht a = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) b := by
  unfold laurentSubalgebra at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨_, Subring.subset_closure (Or.inr rfl), ?_⟩
      have h := congrArg Units.val (UhB.qFrac_neg (k := k) (t := t))
      exact (UhB.genericHom_X ht).trans h
    · refine ⟨_, Subring.subset_closure (Or.inl rfl), ?_⟩
      exact congrArg Units.val (UhB.map_genericHom_vParameter (k := k) (t := t) ht)
  | algebraMap n => exact ⟨(n : k⟦X⟧), intCast_mem _ n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨c, hc, h'⟩ := hy
    exact ⟨b + c, add_mem hb hc, by rw [map_add, map_add, h, h']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨c, hc, h'⟩ := hy
    exact ⟨b * c, mul_mem hb hc, by rw [map_mul, map_mul, h, h']⟩

/-- Laurent polynomials in `v = e^{t h}` with integral coefficients come from `ℤ[X, X⁻¹]`. -/
theorem exists_eq_genericHom {b : k⟦X⟧} (hb : b ∈ UhB.integerRing k t) :
    ∃ a ∈ laurentSubalgebra ℤ ℚ,
      UhB.genericHom k t ht a = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) b := by
  unfold UhB.integerRing at hb
  induction hb using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨_, Algebra.subset_adjoin (Or.inr rfl), ?_⟩
      exact congrArg Units.val (UhB.map_genericHom_vParameter (k := k) (t := t) ht)
    · refine ⟨_, Algebra.subset_adjoin (Or.inl rfl), ?_⟩
      have h := congrArg Units.val (UhB.qFrac_neg (k := k) (t := t))
      exact (UhB.genericHom_X ht).trans h
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | one => exact ⟨1, one_mem _, by rw [map_one, map_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨c, hc, h'⟩ := hy
    exact ⟨b + c, add_mem hb hc, by rw [map_add, map_add, h, h']⟩
  | neg x _ hx =>
    obtain ⟨b, hb, h⟩ := hx
    exact ⟨-b, neg_mem hb, by rw [map_neg, map_neg, h]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, h⟩ := hx
    obtain ⟨c, hc, h'⟩ := hy
    exact ⟨b * c, mul_mem hb hc, by rw [map_mul, map_mul, h, h']⟩

end Scalars

section Form

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)

/-- The form `V_ℤ` contains `(1 - q_i) E_i`. -/
theorem smul_E_mem_form (i : I) :
    (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.E k C t i ∈ form k C t hC ht :=
  Algebra.mem_sInf.2 fun _ hS => (hS.1 i).1

/-- The form `V_ℤ` contains `(1 - q_i) F_i`. -/
theorem smul_F_mem_form (i : I) :
    (1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.F k C t i ∈ form k C t hC ht :=
  Algebra.mem_sInf.2 fun _ hS => (hS.1 i).2.1

/-- The form `V_ℤ` is invariant under the braid automorphisms. -/
theorem braidAut_mem_form_iff (i : I) (x : UhB k C t) :
    UhB.braidAut k C t hC ht i x ∈ form k C t hC ht ↔ x ∈ form k C t hC ht :=
  ⟨fun h => Algebra.mem_sInf.2 fun S hS => (hS.2 i x).1 (Algebra.mem_sInf.1 h S hS),
    fun h => Algebra.mem_sInf.2 fun S hS => (hS.2 i x).2 (Algebra.mem_sInf.1 h S hS)⟩

omit [Fintype I] [DecidableEq I] in
/-- A subalgebra that contains the `K_i` and their inverses contains the elements `K_γ`. -/
theorem rootK_mem {S : Subalgebra (UhB.integerRing k t) (UhB k C t)}
    (h : ∀ i, (UhB.K k C t i : UhB k C t) ∈ S ∧
      (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∈ S)
    (γ : I →₀ ℤ) : (UhB.rootK k C t γ : UhB k C t) ∈ S := by
  induction γ using Finsupp.induction_linear with
  | zero => rw [UhB.rootK_lattice_zero]; exact one_mem _
  | add γ δ hγ hδ => rw [UhB.rootK_lattice_add]; exact mul_mem hγ hδ
  | single i n =>
    rw [UhB.rootK_lattice_single]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem (h i).1 m
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem (h i).2 m

/-- The form `V_ℤ` contains the elements `K_γ`. -/
theorem rootK_mem_form (γ : I →₀ ℤ) : (UhB.rootK k C t γ : UhB k C t) ∈ form k C t hC ht :=
  Algebra.mem_sInf.2 fun _ hS => rootK_mem (fun i => (hS.1 i).2.2) γ

variable (V : Subalgebra (laurentSubalgebra ℤ ℚ)
    (Uq (RatFunc ℚ) LusztigFree.vParameter (RootDatum.rootLattice C)))

/-- The elements of `U_h(𝔤)` that come from a subalgebra over `ℤ[X, X⁻¹]` of the generic quantum
group, as a subalgebra over the ring of Laurent polynomials in `v`. -/
def image : Subalgebra (UhB.integerRing k t) (UhB k C t) where
  carrier := {x | ∃ y ∈ V, UhB.ofGeneric k C t ht y = Hadic.fracMk k (UhB k C t) x}
  mul_mem' := by
    rintro x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y * y', mul_mem hy hy', by rw [map_mul, map_mul, h, h']⟩
  add_mem' := by
    rintro x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y + y', add_mem hy hy', by rw [map_add, map_add, h, h']⟩
  algebraMap_mem' b := by
    obtain ⟨a, ha, h⟩ := exists_eq_genericHom ht b.2
    refine ⟨a • 1, ?_, ?_⟩
    · exact V.smul_mem (one_mem V) (⟨a, ha⟩ : laurentSubalgebra ℤ ℚ)
    · rw [UhB.ofGeneric_smul, map_one, h, ← map_one (Hadic.fracMk k (UhB k C t)),
        Hadic.algebraMap_smul_fracMk, ← Algebra.algebraMap_eq_smul_one]
      rfl

/-- The elements of the generic quantum group whose image lies in a subalgebra of `U_h(𝔤)` over the
ring of Laurent polynomials in `v`, as a subalgebra over `ℤ[X, X⁻¹]`. -/
def preimage (S : Subalgebra (UhB.integerRing k t) (UhB k C t)) :
    Subalgebra (laurentSubalgebra ℤ ℚ)
      (Uq (RatFunc ℚ) LusztigFree.vParameter (RootDatum.rootLattice C)) where
  carrier := {y | ∃ x ∈ S, UhB.ofGeneric k C t ht y = Hadic.fracMk k (UhB k C t) x}
  mul_mem' := by
    rintro x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y * y', mul_mem hy hy', by rw [map_mul, map_mul, h, h']⟩
  add_mem' := by
    rintro x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y + y', add_mem hy hy', by rw [map_add, map_add, h, h']⟩
  algebraMap_mem' a := by
    obtain ⟨b, hb, h⟩ := exists_genericHom_eq (k := k) (t := t) ht a.2
    refine ⟨(⟨b, hb⟩ : UhB.integerRing k t) • 1, S.smul_mem (one_mem S) _, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    refine (UhB.ofGeneric_smul ht (a : RatFunc ℚ) 1).trans ?_
    rw [map_one, h, ← map_one (Hadic.fracMk k (UhB k C t)), Hadic.algebraMap_smul_fracMk]
    rfl

/-- The homomorphism `ℚ(X) → Frac k⟦X⟧` sends `v ^ n`, for `v = X⁻¹`, to `e^{n t h}`. -/
theorem genericHom_vParameter_pow (n : ℕ) :
    UhB.genericHom k t ht ((LusztigFree.vParameter ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) ((UhB.q k t : k⟦X⟧) ^ n) := by
  have h : UhB.genericHom k t ht (LusztigFree.vParameter : RatFunc ℚ) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (UhB.q k t : k⟦X⟧) :=
    congrArg Units.val (UhB.map_genericHom_vParameter (k := k) (t := t) ht)
  rw [Units.val_pow_eq_pow_val, map_pow, map_pow, h]

omit [Fintype I] [DecidableEq I] in
/-- The comparison map sends `(1 - q_i) E_i` to `(1 - q_i) E_i`. -/
theorem ofGeneric_scaledE (i : I) : UhB.ofGeneric k C t ht (ScaledForm.scaledE C i) =
    Hadic.fracMk k (UhB k C t) ((1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.E k C t i) := by
  rw [ScaledForm.scaledE, UhB.ofGeneric_smul, map_sub, map_one, genericHom_vParameter_pow,
    UhB.ofGeneric_E, ← Hadic.algebraMap_smul_fracMk, map_sub, map_one]

omit [Fintype I] [DecidableEq I] in
/-- The comparison map sends `(1 - q_i) F_i` to `(1 - q_i) F_i`. -/
theorem ofGeneric_scaledF (i : I) : UhB.ofGeneric k C t ht (ScaledForm.scaledF C i) =
    Hadic.fracMk k (UhB k C t) ((1 - (UhB.q k t : k⟦X⟧) ^ (2 * C.d i)) • UhB.F k C t i) := by
  rw [ScaledForm.scaledF, UhB.ofGeneric_smul, map_sub, map_one, genericHom_vParameter_pow,
    UhB.ofGeneric_F, ← Hadic.algebraMap_smul_fracMk, map_sub, map_one]

/-- **The form `V_ℤ` comes from the generic quantum group**: it consists of the elements of
`U_h(𝔤)` that come from the smallest subalgebra over `ℤ[X, X⁻¹]` that contains the corresponding
generators and is stable under the braid automorphisms. -/
theorem form_eq_image : form k C t hC ht = image ht (ScaledForm.form hC) := by
  refine le_antisymm (sInf_le ⟨fun i => ⟨⟨_, ?_, ofGeneric_scaledE ht i⟩,
    ⟨_, ?_, ofGeneric_scaledF ht i⟩, ⟨Uq.K _ _ _ (Finsupp.single i 1), ?_, ?_⟩,
    ⟨Uq.K _ _ _ (Finsupp.single i (-1)), ?_, ?_⟩⟩, fun i x => ⟨?_, ?_⟩⟩) fun x hx => ?_
  · exact Algebra.mem_sInf.2 fun S hS => hS.1 i
  · exact Algebra.mem_sInf.2 fun S hS => hS.2.1 i
  · exact Algebra.mem_sInf.2 fun S hS => hS.2.2.1 _
  · rw [UhB.ofGeneric_K, UhB.rootK_lattice_single, zpow_one]
  · exact Algebra.mem_sInf.2 fun S hS => hS.2.2.1 _
  · rw [UhB.ofGeneric_K, UhB.rootK_lattice_single, zpow_neg_one]
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨z, rfl⟩ := (ScaledForm.braid hC i).surjective y
    exact ⟨z, Algebra.mem_sInf.2 fun S hS => (hS.2.2.2 i z).1 (Algebra.mem_sInf.1 hy S hS),
      (UhB.ofGeneric_braid_eq_iff hC ht i z x).1 hyx⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨_, Algebra.mem_sInf.2 fun S hS => (hS.2.2.2 i y).2 (Algebra.mem_sInf.1 hy S hS),
      (UhB.ofGeneric_braid_eq_iff hC ht i y x).2 hyx⟩
  · obtain ⟨y, hy, hyx⟩ := hx
    have hle : ScaledForm.form hC ≤ preimage ht (form k C t hC ht) := by
      refine sInf_le ⟨fun i => ⟨_, smul_E_mem_form hC ht i, ofGeneric_scaledE ht i⟩,
        fun i => ⟨_, smul_F_mem_form hC ht i, ofGeneric_scaledF ht i⟩,
        fun μ => ⟨_, rootK_mem_form hC ht μ, UhB.ofGeneric_K ht μ⟩, fun i z => ⟨?_, ?_⟩⟩
      · rintro ⟨x, hx, hxz⟩
        obtain ⟨x, rfl⟩ := (UhB.braidAut k C t hC ht i).surjective x
        exact ⟨x, (braidAut_mem_form_iff hC ht i x).1 hx,
          (UhB.ofGeneric_braid_eq_iff hC ht i z x).1 hxz⟩
      · rintro ⟨x, hx, hxz⟩
        exact ⟨_, (braidAut_mem_form_iff hC ht i x).2 hx,
          (UhB.ofGeneric_braid_eq_iff hC ht i z x).2 hxz⟩
    obtain ⟨x', hx', h'⟩ := hle hy
    rwa [UhB.fracMk_injective hC ht (hyx.symm.trans h')]

include hC in
/-- If a subalgebra of the generic quantum group is spanned by a family over `ℤ[X, X⁻¹]`, then the
elements of `U_h(𝔤)` that come from it are spanned by the images over the ring of Laurent
polynomials in `v`. -/
theorem image_eq_span {ι : Type*} {V : Subalgebra (laurentSubalgebra ℤ ℚ) (ScaledForm.Generic C)}
    {c : ι → ScaledForm.Generic C} {b : ι → UhB k C t}
    (hb : ∀ s, UhB.ofGeneric k C t ht (c s) = Hadic.fracMk k (UhB k C t) (b s))
    (hV : Subalgebra.toSubmodule V = Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range c)) :
    Subalgebra.toSubmodule (image ht V) = Submodule.span (UhB.integerRing k t) (Set.range b) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro x ⟨y, hy, hyx⟩
    have hy' : y ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range c) := hV ▸ hy
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy'
    choose a' ha' h using fun s => exists_genericHom_eq (k := k) (t := t) ht (a s).2
    have h1 : x = a.sum fun s _ => (⟨a' s, ha' s⟩ : UhB.integerRing k t) • b s := by
      apply UhB.fracMk_injective hC ht
      rw [← hyx, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine (UhB.ofGeneric_smul ht (a s : RatFunc ℚ) (c s)).trans ?_
      rw [h, hb, Hadic.algebraMap_smul_fracMk]
      rfl
    rw [h1]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · rintro _ ⟨s, rfl⟩
    refine ⟨c s, ?_, hb s⟩
    rw [← Subalgebra.mem_toSubmodule, hV]
    exact Submodule.subset_span ⟨s, rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- The homomorphism `ℚ(X) → Frac k⟦X⟧` carries the factors `(q; q)_n` to the factors `(q; q)_n`. -/
theorem genericHom_pochhammer (w : List I) (n : Fin w.length → ℕ) :
    UhB.genericHom k t ht (ScaledForm.pochhammer C w n) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (pochhammer k C t w n) := by
  simp only [ScaledForm.pochhammer, pochhammer, qPochhammerSelf, map_prod, map_sub, map_one,
    map_pow _ (_ : RatFunc ℚ), genericHom_vParameter_pow]
  simp only [map_pow, Units.val_pow_eq_pow_val]

/-- **The PBW basis of the form `V_ℤ`.** Along every longest reduced word the form is spanned by the
products `(q; q)_m (q; q)_n F^(m) K_γ E^(n)`. -/
theorem form_eq_span {w : List I} (hw : C.IsLongestWord w) :
    Subalgebra.toSubmodule (form k C t hC ht) = Submodule.span (UhB.integerRing k t)
      (Set.range fun p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) =>
        (pochhammer k C t w p.1 * pochhammer k C t w p.2.2) •
          (UhB.negDividedMonomial k C t w p.1 * (UhB.rootK k C t p.2.1 : UhB k C t) *
            UhB.posDividedMonomial k C t w p.2.2)) := by
  rw [form_eq_image]
  refine image_eq_span hC ht (fun p => ?_) (ScaledForm.form_eq_span hC hw)
  rw [smul_mul_assoc, smul_mul_smul_comm, UhB.ofGeneric_smul, map_mul, map_mul, map_mul,
    genericHom_pochhammer, genericHom_pochhammer, ← map_mul, UhB.ofGeneric_K,
    UhB.ofGeneric_negDividedMonomial, UhB.ofGeneric_posDividedMonomial,
    ← Hadic.algebraMap_smul_fracMk, map_mul (Hadic.fracMk k (UhB k C t)),
    map_mul (Hadic.fracMk k (UhB k C t))]

end Form

end Published3.DeConciniProcesi

end
