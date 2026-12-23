/-
The adjoint form inside the simply connected form of the De Concini–Kac algebra.
-/
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.Lemmas.QuantumGroup.SimplyConnected
import Canon.Lemmas.QuantumGroup.SimplyConnectedSpecialization

/-!
# The adjoint form inside the simply connected form

The De Concini–Kac form of the root lattice maps to the form of the weight lattice.  The form of
the weight lattice is the direct sum, over the classes `c` of weights modulo roots, of the products
`x K_λ` of an element `x` of the form of the root lattice and one `K_λ` with `λ` in `c`.  This
decomposition survives the specialisation at `v = ζ`.

## Main definitions

* `Uq.formOfRootLattice R`: the map from the form of the root lattice to the form of `R`.
* `Uq.simplyConnectedSpecialization.ofAdjoint`: its specialisation for the weight lattice.

## Main results

* `Uq.simplyConnectedSpecialization.span_ofAdjoint_mul_K`: every element is a sum of products
  `x K_λ`.
* `Uq.simplyConnectedSpecialization.eq_zero_of_sum_ofAdjoint_mul_K_eq_zero`: the sum is direct over
  the classes.
* `Uq.simplyConnectedSpecialization.ofAdjoint_injective`: the map is injective.
-/

noncomputable section

open AddMonoidAlgebra

namespace QuantumGroup

namespace Uq

section Form

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {C : CartanDatum I}
  (R : LatticeDatum C Λ)

/-- The map from the quantum group of the root lattice carries the form into the form. -/
theorem ofRootLattice_mem_formBase
    {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : x ∈ deConciniKacFormBase k (RootDatum.rootLattice C)) :
    ofRootLattice (genericParameter k) R x ∈ deConciniKacFormBase k R := by
  rw [Subalgebra.mem_restrictScalars] at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · rw [ofRootLattice_E]
      exact E_mem_deConciniKacFormBase k R i
    · rw [ofRootLattice_F]
      exact F_mem_deConciniKacFormBase k R i
    · rw [ofRootLattice_K]
      exact K_mem_deConciniKacFormBase k R _
  | algebraMap r =>
    have h : ofRootLattice (genericParameter k) R (algebraMap (laurentSubalgebra k k) _ r) =
        algebraMap (laurentSubalgebra k k) _ r :=
      (ofRootLattice (genericParameter k) R).commutes (r : RatFunc k)
    rw [h]
    exact (deConciniKacForm k k R).algebraMap_mem r
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

/-- The map from the form of the root lattice to the form of a lattice datum. -/
def formOfRootLattice :
    deConciniKacFormBase k (RootDatum.rootLattice C) →ₐ[k] deConciniKacFormBase k R :=
  (((ofRootLattice (genericParameter k) R).restrictScalars k).comp
    (deConciniKacFormBase k (RootDatum.rootLattice C)).val).codRestrict _
      fun x => ofRootLattice_mem_formBase R x.2

/-- The map of forms is the restriction of the map of quantum groups. -/
theorem coe_formOfRootLattice (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    (formOfRootLattice R x : Uq (RatFunc k) (genericParameter k) R) =
      ofRootLattice (genericParameter k) R x :=
  rfl

/-- The form is spanned by the products of an element of the form of the root lattice and a
group-like generator. -/
theorem formBase_le_span :
    Subalgebra.toSubmodule (deConciniKacFormBase k R) ≤
      Submodule.span k {y | ∃ (x : deConciniKacFormBase k (RootDatum.rootLattice C)) (lam : Λ),
        y = ofRootLattice (genericParameter k) R x * K (RatFunc k) (genericParameter k) R lam} := by
  set S := Submodule.span k {y | ∃ (x : deConciniKacFormBase k (RootDatum.rootLattice C)) (lam : Λ),
        y = ofRootLattice (genericParameter k) R x * K (RatFunc k) (genericParameter k) R lam}
  have hmem : ∀ (x : deConciniKacFormBase k (RootDatum.rootLattice C)) (lam : Λ),
      ofRootLattice (genericParameter k) R x * K (RatFunc k) (genericParameter k) R lam ∈ S :=
    fun x lam => Submodule.subset_span ⟨x, lam, rfl⟩
  have hsmul : ∀ (r : laurentSubalgebra k k)
      (x : deConciniKacFormBase k (RootDatum.rootLattice C)) (lam : Λ),
      (r : RatFunc k) • (ofRootLattice (genericParameter k) R x *
        K (RatFunc k) (genericParameter k) R lam) ∈ S := fun r x lam => by
    have h : (r : RatFunc k) • (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
        deConciniKacFormBase k (RootDatum.rootLattice C) :=
      (deConciniKacForm k k (RootDatum.rootLattice C)).smul_mem x.2 r
    rw [← smul_mul_assoc, ← map_smul]
    exact hmem ⟨_, h⟩ lam
  have hall : ∀ u ∈ deConciniKacFormBase k R, ∀ y ∈ S, y * u ∈ S := by
    intro u hu
    rw [Subalgebra.mem_restrictScalars] at hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, lam, rfl⟩ := hy
        rcases hu with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
        · rw [mul_assoc, K_mul_E, mul_smul_comm, ← mul_assoc, ← ofRootLattice_E, ← map_mul]
          exact hsmul ⟨_, deConciniKacSpecialization.zpow_mem k _⟩
            (x * ⟨_, E_mem_deConciniKacFormBase k _ i⟩) lam
        · rw [mul_assoc, K_mul_F, mul_smul_comm, ← mul_assoc, ← ofRootLattice_F, ← map_mul]
          exact hsmul ⟨_, deConciniKacSpecialization.zpow_mem k _⟩
            (x * ⟨_, F_mem_deConciniKacFormBase k _ i⟩) lam
        · rw [mul_assoc, K_mul_K]
          exact hmem x _
      | zero => rw [zero_mul]; exact S.zero_mem
      | add y z _ _ hy hz => rw [add_mul]; exact S.add_mem hy hz
      | smul c y _ hy => rw [smul_mul_assoc]; exact S.smul_mem c hy
    | algebraMap r =>
      intro y hy
      rw [← Algebra.commutes, ← Algebra.smul_def]
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x, lam, rfl⟩ := hy
        exact hsmul r x lam
      | zero => rw [smul_zero]; exact S.zero_mem
      | add y z _ _ hy hz => rw [smul_add]; exact S.add_mem hy hz
      | smul c y _ hy => rw [smul_comm]; exact S.smul_mem c hy
    | add u v _ _ hu hv => intro y hy; rw [mul_add]; exact S.add_mem (hu y hy) (hv y hy)
    | mul u v _ _ hu hv => intro y hy; rw [← mul_assoc]; exact hv _ (hu y hy)
  intro u hu
  have h1 : (1 : Uq (RatFunc k) (genericParameter k) R) ∈ S := by
    have h := hmem 1 0
    rwa [K_zero, OneMemClass.coe_one, map_one, mul_one] at h
  simpa using hall u hu 1 h1

/-- The form is spanned by the products of an element of the form of the root lattice and a
group-like generator. -/
theorem span_formOfRootLattice_mul_K :
    Submodule.span k {y : deConciniKacFormBase k R |
      ∃ (x : deConciniKacFormBase k (RootDatum.rootLattice C)) (lam : Λ),
        y = formOfRootLattice R x * ⟨_, K_mem_deConciniKacFormBase k R lam⟩} = ⊤ := by
  refine Submodule.map_injective_of_injective
    (f := (deConciniKacFormBase k R).val.toLinearMap) Subtype.val_injective (le_antisymm
      (Submodule.map_mono le_top) ?_)
  rintro _ ⟨⟨y, hy⟩, -, rfl⟩
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_ (formBase_le_span R hy)
  rintro _ ⟨x, lam, rfl⟩
  exact ⟨_, ⟨x, lam, rfl⟩, rfl⟩

/-- The product with `v - ζ` in the form. -/
theorem coe_parameter_sub_mul (ζ : kˣ) (w : deConciniKacFormBase k R) :
    (((deConciniKacParameter k R - algebraMap k _ (ζ : k)) * w : deConciniKacFormBase k R) :
      Uq (RatFunc k) (genericParameter k) R) =
        (RatFunc.X - algebraMap k (RatFunc k) (ζ : k)) •
          (w : Uq (RatFunc k) (genericParameter k) R) := by
  rw [MulMemClass.coe_mul, Algebra.smul_def, map_sub, ← IsScalarTower.algebraMap_apply]
  rfl

/-- The simple roots lie in the image of the root lattice. -/
theorem root_mem_range_rootSum (i : I) : R.root i ∈ (rootSum R).range :=
  ⟨(RootDatum.rootLattice C).root i, rootSum_root R i⟩

/-- The image of the quantum group of the root lattice has class zero. -/
theorem classHom_ofRootLattice {q : kˣ} (x : Uq k q (RootDatum.rootLattice C)) :
    classHom k q R (rootSum R).range (root_mem_range_rootSum R) (ofRootLattice q R x) =
      single 0 (ofRootLattice q R x) := by
  have h : (classHom k q R (rootSum R).range (root_mem_range_rootSum R)).comp
      (ofRootLattice q R) = (singleZeroAlgHom : Uq k q R →ₐ[k]
        AddMonoidAlgebra (Uq k q R) (Λ ⧸ (rootSum R).range)).comp (ofRootLattice q R) := by
    apply hom_ext
    · intro i
      simp
    · intro i
      simp
    · intro μ
      have h2 : ((rootSum R μ : Λ) : Λ ⧸ (rootSum R).range) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨μ, rfl⟩
      simp [h2]
  exact DFunLike.congr_fun h x

/-- The part of class `λ` of an element of the form is `x K_λ` for an element `x` of the form of
the root lattice. -/
theorem exists_coeff_classHom_eq {y : Uq (RatFunc k) (genericParameter k) R}
    (hy : y ∈ deConciniKacFormBase k R) (lam : Λ) :
    ∃ x : deConciniKacFormBase k (RootDatum.rootLattice C),
      (classHom (RatFunc k) (genericParameter k) R (rootSum R).range (root_mem_range_rootSum R)
        y).coeff lam =
      ofRootLattice (genericParameter k) R x * K (RatFunc k) (genericParameter k) R lam := by
  have h := formBase_le_span R hy
  clear hy
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, μ, rfl⟩ := hy
    rw [map_mul, classHom_ofRootLattice, classHom_K, single_mul_single, zero_add, coeff_single]
    by_cases h : (μ : Λ ⧸ (rootSum R).range) = lam
    · obtain ⟨ν, hν⟩ := QuotientAddGroup.eq.mp h.symm
      refine ⟨x * ⟨_, K_mem_deConciniKacFormBase k _ ν⟩, ?_⟩
      rw [h, Finsupp.single_eq_same, MulMemClass.coe_mul, map_mul, ofRootLattice_K, mul_assoc,
        K_mul_K, hν]
      congr 2
      abel
    · exact ⟨0, by rw [Finsupp.single_eq_of_ne (Ne.symm h), ZeroMemClass.coe_zero, map_zero,
        zero_mul]⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := hz
    exact ⟨u + v, by rw [map_add, coeff_add, Finsupp.add_apply, hu, hv, AddMemClass.coe_add,
      map_add, add_mul]⟩
  | smul c y _ hy =>
    obtain ⟨u, hu⟩ := hy
    refine ⟨c • u, ?_⟩
    have e : ((c • u : deConciniKacFormBase k (RootDatum.rootLattice C)) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
          algebraMap k (RatFunc k) c • (u : Uq _ _ (RootDatum.rootLattice C)) :=
      (algebraMap_smul (RatFunc k) c _).symm
    rw [← algebraMap_smul (RatFunc k) c y, map_smul, coeff_smul, Finsupp.smul_apply, hu, e,
      map_smul, smul_mul_assoc]

end Form

namespace simplyConnectedSpecialization

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)
  (hord : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1)

/-- The map from the specialised form of the root lattice to that of the weight lattice, with
`E_i ↦ E_i`, `F_i ↦ F_i` and `K_μ ↦ K_(∑ μ_i α_i)`. -/
def ofAdjoint : deConciniKacSpecialization k C ζ →ₐ[k] simplyConnectedSpecialization k C ζ hord :=
  RingQuot.liftAlgHom k ⟨(mk k C ζ hord).comp (formOfRootLattice C.weightDatum), fun {u w} huw => by
    obtain ⟨rfl, rfl⟩ := huw
    rw [AlgHom.commutes]
    have h : formOfRootLattice C.weightDatum (deConciniKacParameter k (RootDatum.rootLattice C)) =
        deConciniKacParameter k C.weightDatum :=
      Subtype.ext ((ofRootLattice (genericParameter k) C.weightDatum).commutes RatFunc.X)
    rw [AlgHom.comp_apply, h, mk_parameter]⟩

variable {k C ζ hord}

/-- The map on classes. -/
theorem ofAdjoint_mk (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    ofAdjoint k C ζ hord (deConciniKacSpecialization.mk k C ζ x) =
      mk k C ζ hord (formOfRootLattice C.weightDatum x) :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x

/-- `E_i` goes to `E_i`. -/
@[simp]
theorem ofAdjoint_E (i : I) :
    ofAdjoint k C ζ hord (deConciniKacSpecialization.E k C ζ i) = E k C ζ hord i :=
  (ofAdjoint_mk _).trans (congrArg (mk k C ζ hord) (Subtype.ext (ofRootLattice_E _ _ i)))

/-- `F_i` goes to `F_i`. -/
@[simp]
theorem ofAdjoint_F (i : I) :
    ofAdjoint k C ζ hord (deConciniKacSpecialization.F k C ζ i) = F k C ζ hord i :=
  (ofAdjoint_mk _).trans (congrArg (mk k C ζ hord) (Subtype.ext (ofRootLattice_F _ _ i)))

/-- `K_μ` goes to `K_(∑ μ_i α_i)`. -/
@[simp]
theorem ofAdjoint_K (μ : I →₀ ℤ) :
    ofAdjoint k C ζ hord (deConciniKacSpecialization.K k C ζ μ) =
      K k C ζ hord (rootSum C.weightDatum μ) :=
  (ofAdjoint_mk _).trans (congrArg (mk k C ζ hord) (Subtype.ext (ofRootLattice_K _ _ μ)))

variable (k C ζ hord) in
/-- The specialised form of the weight lattice is spanned by the products of an element of the
image of the specialised form of the root lattice and a `K_λ`. -/
theorem span_ofAdjoint_mul_K :
    Submodule.span k {y | ∃ (x : deConciniKacSpecialization k C ζ) (lam : I → ℤ),
      y = ofAdjoint k C ζ hord x * K k C ζ hord lam} = ⊤ := by
  have h := congrArg (Submodule.map (mk k C ζ hord).toLinearMap)
    (span_formOfRootLattice_mul_K (k := k) C.weightDatum)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr (RingQuot.mkAlgHom_surjective k _),
    Submodule.map_span] at h
  refine eq_top_iff.mpr (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨x, lam, rfl⟩, rfl⟩
  exact ⟨deConciniKacSpecialization.mk k C ζ x, lam, by
    rw [ofAdjoint_mk]
    exact map_mul (mk k C ζ hord) _ _⟩

/-- **The decomposition over the classes of weights modulo roots**: for weights `λ_c` of distinct
classes a sum `∑ x_c K_(λ_c)` with coefficients in the specialised form of the root lattice
vanishes only when all the `x_c` do. -/
theorem eq_zero_of_sum_ofAdjoint_mul_K_eq_zero (hinj : Function.Injective (rootSum C.weightDatum))
    {J : Type*} (s : Finset J) (lam : J → I → ℤ)
    (hlam : ∀ i ∈ s, ∀ j ∈ s, lam i - lam j ∈ (rootSum C.weightDatum).range → i = j)
    (x : J → deConciniKacSpecialization k C ζ)
    (h : ∑ j ∈ s, ofAdjoint k C ζ hord (x j) * K k C ζ hord (lam j) = 0) : ∀ j ∈ s, x j = 0 := by
  classical
  choose X hX using fun j => RingQuot.mkAlgHom_surjective k _ (x j)
  change ∀ j, deConciniKacSpecialization.mk k C ζ (X j) = x j at hX
  have h1 : mk k C ζ hord (∑ j ∈ s, formOfRootLattice C.weightDatum (X j) *
      ⟨_, K_mem_deConciniKacFormBase k C.weightDatum (lam j)⟩) = mk k C ζ hord 0 := by
    rw [map_zero, map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← ofAdjoint_mk, hX]
    rfl
  obtain ⟨w, hw⟩ := (mk_eq_mk_iff k C ζ hord _ _).mp h1
  intro j hj
  obtain ⟨X', hX'⟩ := exists_coeff_classHom_eq C.weightDatum w.2 (lam j)
  have h2 := congrArg Subtype.val hw
  rw [coe_parameter_sub_mul, sub_zero] at h2
  replace h2 := congrArg (fun y => (classHom (RatFunc k) (genericParameter k) C.weightDatum
    (rootSum C.weightDatum).range (root_mem_range_rootSum _) y).coeff (lam j)) h2
  simp only [map_smul, coeff_smul, Finsupp.smul_apply, hX', AddSubmonoidClass.coe_finsetSum,
    map_sum, coeff_sum, Finsupp.finsetSum_apply, MulMemClass.coe_mul, map_mul,
    coe_formOfRootLattice, classHom_ofRootLattice, classHom_K, single_mul_single, zero_add,
    coeff_single] at h2
  rw [Finset.sum_eq_single j (fun i hi hij => Finsupp.single_eq_of_ne fun e => hij
    (hlam i hi j hj ?_)) (fun h => absurd hj h), Finsupp.single_eq_same, ← smul_mul_assoc,
    ← map_smul] at h2
  · replace h2 := congrArg (· * Uq.K (RatFunc k) (genericParameter k) C.weightDatum (-lam j)) h2
    simp only [mul_assoc, K_mul_K_neg, mul_one] at h2
    have h3 : X j = (deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) *
        X' := Subtype.ext ((ofRootLattice_injective hinj h2).trans
          (coe_parameter_sub_mul (RootDatum.rootLattice C) ζ X').symm)
    rw [← hX, ← map_zero (deConciniKacSpecialization.mk k C ζ),
      deConciniKacSpecialization.mk_eq_mk_iff]
    exact ⟨X', by rw [sub_zero, h3]⟩
  · rw [← neg_sub, neg_mem_iff, sub_eq_neg_add]
    exact QuotientAddGroup.eq.mp e.symm

/-- The specialised form of the root lattice is a subalgebra of that of the weight lattice when the
root lattice is a subgroup of the weight lattice. -/
theorem ofAdjoint_injective (hinj : Function.Injective (rootSum C.weightDatum)) :
    Function.Injective (ofAdjoint k C ζ hord) :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    eq_zero_of_sum_ofAdjoint_mul_K_eq_zero hinj {()} (fun _ => 0) (fun _ _ _ _ _ => rfl)
      (fun _ => x) (by rw [Finset.sum_singleton, hx, zero_mul]) () (Finset.mem_singleton_self _)

end simplyConnectedSpecialization

end Uq

end QuantumGroup
