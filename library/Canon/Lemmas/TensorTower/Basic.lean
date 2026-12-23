import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Star.Subalgebra

/-!
# The infinite tensor power of a matrix algebra

The algebraic infinite tensor power of `M_n(ℂ)`, with one tensor factor at
each site `0, 1, 2, …`. It is built as the direct limit, over the finite sets `T` of sites, of
the matrix algebras indexed by the configurations `T → Fin n`; a matrix `x` on `T` is identified
with `x ⊗ 1` on every larger set of sites.

## Main definitions

* `TensorTower n`: the infinite tensor power, a complex star algebra.
* `TensorTower.of T`: the embedding of the local algebra of the sites `T`.
* `TensorTower.loc n T`: its range, the local algebra of `T` as a star subalgebra.
* `TensorTower.tr`: the normalised trace, which is tracial, positive and faithful.

Local algebras of disjoint sets of sites commute (`TensorTower.commute_of_mem_loc`).
-/

namespace TensorTower

variable (n : ℕ)

/-- Configurations on a finite set `T` of sites: a value in `Fin n` at each site. -/
abbrev Config (T : Finset ℕ) : Type := T → Fin n

/-- The local algebra of the sites `T`: complex matrices indexed by configurations. -/
abbrev Loc (T : Finset ℕ) : Type := Matrix (Config n T) (Config n T) ℂ

variable {n}
variable {T T' T'' : Finset ℕ}

/-- Restriction of a configuration to a smaller set of sites. -/
def res (h : T ⊆ T') (p : Config n T') : Config n T := fun m => p ⟨m.1, h m.2⟩

/-- Two configurations on `T'` agree at every site outside `T`. -/
def AgreeOff (T : Finset ℕ) (p q : Config n T') : Prop := ∀ m : T', m.1 ∉ T → p m = q m

/-- Agreement outside `T` is a finite conjunction of decidable equalities. -/
instance (T : Finset ℕ) (p q : Config n T') : Decidable (AgreeOff T p q) := by
  unfold AgreeOff; infer_instance

/-- Agreement outside `T` is symmetric. -/
theorem AgreeOff.symm {p q : Config n T'} (h : AgreeOff T p q) : AgreeOff T q p :=
  fun m hm => (h m hm).symm

/-- Agreement outside `T` is transitive. -/
theorem AgreeOff.trans {p q r : Config n T'} (h : AgreeOff T p q) (h' : AgreeOff T q r) :
    AgreeOff T p r := fun m hm => (h m hm).trans (h' m hm)

/-- Two configurations are equal exactly when they agree outside `T` and have the same
restriction to `T`. -/
theorem eq_iff_agreeOff_and_res (h : T ⊆ T') (p q : Config n T') :
    p = q ↔ AgreeOff T p q ∧ res h p = res h q := by
  constructor
  · rintro rfl; exact ⟨fun _ _ => rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext m
    by_cases hm : m.1 ∈ T
    · exact congrFun h2 ⟨m.1, hm⟩
    · exact h1 m hm

/-- Overwrite the configuration `p` on `T'` by the configuration `s` on the sites of `T`. -/
def glue (T : Finset ℕ) (s : Config n T) (p : Config n T') : Config n T' :=
  fun m => if hm : m.1 ∈ T then s ⟨m.1, hm⟩ else p m

/-- Overwriting on `T` does not change a configuration outside `T`. -/
theorem agreeOff_glue (s : Config n T) (p : Config n T') : AgreeOff T p (glue T s p) := by
  intro m hm; simp [glue, hm]

/-- The restriction to `T` of a configuration overwritten by `s` on `T` is `s`. -/
theorem res_glue (h : T ⊆ T') (s : Config n T) (p : Config n T') : res h (glue T s p) = s := by
  funext m; simp [res, glue]

/-- If `r` agrees with `p` outside `T`, overwriting `p` by the restriction of `r` gives `r`. -/
theorem glue_res (h : T ⊆ T') {p r : Config n T'} (hpr : AgreeOff T p r) :
    glue T (res h r) p = r := by
  funext m
  by_cases hm : m.1 ∈ T
  · simp [glue, hm, res]
  · simp [glue, hm, hpr m hm]

/-- The underlying function of the inclusion of local algebras: `x ↦ x ⊗ 1`. -/
def inclFun (h : T ⊆ T') (x : Loc n T) : Loc n T' :=
  fun p q => if AgreeOff T p q then x (res h p) (res h q) else 0

/-- The entries of `x ⊗ 1`. -/
theorem inclFun_apply (h : T ⊆ T') (x : Loc n T) (p q : Config n T') :
    inclFun h x p q = if AgreeOff T p q then x (res h p) (res h q) else 0 := rfl

/-- The inclusion of local algebras sends the identity matrix to the identity matrix. -/
theorem inclFun_one (h : T ⊆ T') : inclFun h (1 : Loc n T) = 1 := by
  funext p q
  rw [inclFun_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp [AgreeOff]
  · rw [if_neg hpq]
    rw [eq_iff_agreeOff_and_res h] at hpq
    by_cases h1 : AgreeOff T p q
    · rw [if_pos h1, if_neg (fun h2 => hpq ⟨h1, h2⟩)]
    · rw [if_neg h1]

/-- The inclusion of local algebras is multiplicative. -/
theorem inclFun_mul (h : T ⊆ T') (x y : Loc n T) :
    inclFun h (x * y) = inclFun h x * inclFun h y := by
  funext p q
  rw [Matrix.mul_apply, inclFun_apply]
  by_cases hpq : AgreeOff T p q
  · rw [if_pos hpq, Matrix.mul_apply]
    symm
    -- sum over r agreeing with p off T
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun r => AgreeOff T p r)))]
    · refine Finset.sum_bij' (fun r _ => res h r) (fun s _ => glue T s p) ?_ ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro s _; simp [agreeOff_glue]
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact glue_res h hr
      · intro s _; exact res_glue h s p
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [inclFun_apply, inclFun_apply, if_pos hr, if_pos (hr.symm.trans hpq)]
    · intro r _ hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [inclFun_apply, if_neg hr, zero_mul]
  · rw [if_neg hpq]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [inclFun_apply, inclFun_apply]
    by_cases h1 : AgreeOff T p r
    · by_cases h2 : AgreeOff T r q
      · exact absurd (h1.trans h2) hpq
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The inclusion of local algebras is additive. -/
theorem inclFun_add (h : T ⊆ T') (x y : Loc n T) :
    inclFun h (x + y) = inclFun h x + inclFun h y := by
  funext p q
  simp only [inclFun_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- The inclusion of local algebras commutes with multiplication by a scalar. -/
theorem inclFun_smul (h : T ⊆ T') (c : ℂ) (x : Loc n T) :
    inclFun h (c • x) = c • inclFun h x := by
  funext p q
  simp only [inclFun_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- The inclusion of local algebras commutes with the conjugate transpose. -/
theorem inclFun_star (h : T ⊆ T') (x : Loc n T) :
    inclFun h (star x) = star (inclFun h x) := by
  funext p q
  rw [Matrix.star_apply, inclFun_apply, inclFun_apply]
  by_cases hpq : AgreeOff T p q
  · rw [if_pos hpq, if_pos hpq.symm, Matrix.star_apply]
  · rw [if_neg hpq, if_neg (fun hqp : AgreeOff T q p => hpq hqp.symm), star_zero]

/-- The inclusion of a local algebra into itself is the identity. -/
theorem inclFun_self (x : Loc n T) : inclFun (Finset.Subset.refl T) x = x := by
  funext p q
  have hpq : AgreeOff T p q := fun m hm => absurd m.2 hm
  rw [inclFun_apply, if_pos hpq]
  rfl

/-- Configurations that agree outside `T` agree outside any larger set. -/
theorem agreeOff_mono (h : T ⊆ T') {p q : Config n T''} (hpq : AgreeOff T p q) :
    AgreeOff T' p q := fun m hm => hpq m (fun hm' => hm (h hm'))

/-- For `T ⊆ T' ⊆ T''`, agreement outside `T` is agreement outside `T'` together with
agreement outside `T` of the restrictions to `T'`. -/
theorem agreeOff_res (h : T ⊆ T') (h' : T' ⊆ T'') {p q : Config n T''} :
    AgreeOff T p q ↔ AgreeOff T' p q ∧ AgreeOff T (res h' p) (res h' q) := by
  constructor
  · intro hpq
    exact ⟨agreeOff_mono h hpq, fun m hm => hpq ⟨m.1, h' m.2⟩ hm⟩
  · rintro ⟨h1, h2⟩ m hm
    by_cases hm' : m.1 ∈ T'
    · exact h2 ⟨m.1, hm'⟩ hm
    · exact h1 m hm'

/-- The inclusions of local algebras compose. -/
theorem inclFun_inclFun (h : T ⊆ T') (h' : T' ⊆ T'') (x : Loc n T) :
    inclFun h' (inclFun h x) = inclFun (h.trans h') x := by
  funext p q
  rw [inclFun_apply, inclFun_apply, inclFun_apply]
  have key := agreeOff_res h h' (p := p) (q := q)
  by_cases h1 : AgreeOff T' p q
  · by_cases h2 : AgreeOff T (res h' p) (res h' q)
    · rw [if_pos h1, if_pos h2, if_pos (key.2 ⟨h1, h2⟩)]; rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h3 => h2 (key.1 h3).2)]
  · rw [if_neg h1, if_neg (fun h3 => h1 (key.1 h3).1)]

/-- For `n ≠ 0` the inclusion of local algebras is injective. -/
theorem inclFun_injective (h : T ⊆ T') [NeZero n] :
    Function.Injective (inclFun (n := n) h) := by
  intro x y hxy
  funext s t
  have p0 : Config n T' := fun _ => 0
  have key := congrFun (congrFun hxy (glue T s p0)) (glue T t p0)
  have hag : AgreeOff T (glue T s p0) (glue T t p0) :=
    (agreeOff_glue s p0).symm.trans (agreeOff_glue t p0)
  rw [inclFun_apply, inclFun_apply, if_pos hag, if_pos hag, res_glue, res_glue] at key
  exact key

/-- The inclusion of the local algebra of `T` into that of a larger set of sites, `x ↦ x ⊗ 1`,
as a homomorphism of star algebras. -/
def incl (h : T ⊆ T') : Loc n T →⋆ₐ[ℂ] Loc n T' where
  toFun := inclFun h
  map_one' := inclFun_one h
  map_mul' := inclFun_mul h
  map_zero' := by
    have := inclFun_smul h 0 (0 : Loc n T)
    simpa using this
  map_add' := inclFun_add h
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, inclFun_smul, inclFun_one]
  map_star' := inclFun_star h

/-- The star algebra homomorphism `incl` is the function `inclFun`. -/
theorem incl_apply (h : T ⊆ T') (x : Loc n T) : incl h x = inclFun h x := rfl

/-- The local algebras with their inclusions form a directed system over the finite sets of
sites. -/
instance directedSystem (n : ℕ) :
    DirectedSystem (Loc n) (fun _ _ (h : _ ≤ _) => (incl (n := n) h : Loc n _ → Loc n _)) where
  map_self _ x := inclFun_self x
  map_map _ _ _ h h' x := inclFun_inclFun h h' x

end TensorTower

/-- The algebraic infinite tensor power of the matrix algebra `M_n(ℂ)`, with one factor at each
site `0, 1, 2, …`: the union of the local algebras of all finite sets of sites, a local operator
`x` being identified with `x ⊗ 1` on every larger set of sites. -/
def TensorTower (n : ℕ) : Type :=
  DirectLimit (TensorTower.Loc n) (fun _ _ (h : _ ≤ _) => TensorTower.incl (n := n) h)

namespace TensorTower

variable {n : ℕ}

/-- The ring structure of the direct limit of the local algebras. -/
noncomputable instance : Ring (TensorTower n) :=
  inferInstanceAs (Ring (DirectLimit (Loc n) (fun _ _ (h : _ ≤ _) => incl (n := n) h)))

/-- The star of the direct limit: the conjugate transpose of a local operator. -/
noncomputable instance : StarRing (TensorTower n) :=
  inferInstanceAs (StarRing (DirectLimit (Loc n) (fun _ _ (h : _ ≤ _) => incl (n := n) h)))

/-- The complex algebra structure of the direct limit of the local algebras. -/
noncomputable instance : Algebra ℂ (TensorTower n) :=
  inferInstanceAs (Algebra ℂ (DirectLimit (Loc n) (fun _ _ (h : _ ≤ _) => incl (n := n) h)))

/-- The star is conjugate linear. -/
instance : StarModule ℂ (TensorTower n) :=
  inferInstanceAs (StarModule ℂ (DirectLimit (Loc n) (fun _ _ (h : _ ≤ _) => incl (n := n) h)))

end TensorTower

namespace TensorTower

variable {n : ℕ} {T T' : Finset ℕ}

/-- The canonical embedding of the local algebra of the sites `T` into the infinite tensor
power. -/
noncomputable def of (T : Finset ℕ) : Loc n T →⋆ₐ[ℂ] TensorTower n where
  toFun x := (⟦⟨T, x⟩⟧ : DirectLimit (Loc n) (fun _ _ (h : _ ≤ _) => incl (n := n) h))
  map_one' := (DirectLimit.one_def T).symm
  map_mul' x y := (DirectLimit.mul_def T x y).symm
  map_zero' := (DirectLimit.zero_def T).symm
  map_add' x y := (DirectLimit.add_def T x y).symm
  commutes' c := (DirectLimit.algebraMap_def T c).symm
  map_star' x := (DirectLimit.star_def T x).symm

/-- A local operator and its image in a larger local algebra are the same element of the
infinite tensor power. -/
theorem of_incl (h : T ⊆ T') (x : Loc n T) : of T' (incl h x) = of T x :=
  DirectLimit.mk_apply (f := fun _ _ (h : _ ≤ _) => incl (n := n) h) T T' x h

/-- Every element of the infinite tensor power is a local operator. -/
theorem exists_of (x : TensorTower n) : ∃ T y, x = of T y :=
  DirectLimit.exists_eq_mk (fun _ _ (h : _ ≤ _) => incl (n := n) h) x

/-- Two elements are local operators on a common finite set of sites. -/
theorem exists_of₂ (x y : TensorTower n) : ∃ T x' y', x = of T x' ∧ y = of T y' :=
  DirectLimit.exists_eq_mk₂ (fun _ _ (h : _ ≤ _) => incl (n := n) h) x y

/-- For `n ≠ 0` each local algebra embeds injectively in the infinite tensor power. -/
theorem of_injective [NeZero n] (T : Finset ℕ) : Function.Injective (of (n := n) T) :=
  DirectLimit.mk_injective (fun _ _ (h : _ ≤ _) => incl (n := n) h)
    (fun _ _ h => inclFun_injective h) T

/-- Two local operators are equal in the infinite tensor power exactly when their images in
a common larger local algebra are equal. -/
theorem of_eq_of_iff [NeZero n] {x : Loc n T} {y : Loc n T'} {S : Finset ℕ} (h : T ⊆ S)
    (h' : T' ⊆ S) : of T x = of T' y ↔ incl h x = incl h' y := by
  rw [← of_incl h x, ← of_incl h' y]
  exact (of_injective S).eq_iff

end TensorTower

namespace TensorTower

variable {n : ℕ} {T T' : Finset ℕ}

/-- A configuration on `T'` is a configuration on `T` together with one on the other sites. -/
def splitEquiv (h : T ⊆ T') : Config n T' ≃ Config n T × Config n (T' \ T) where
  toFun p := (res h p, res Finset.sdiff_subset p)
  invFun su := fun m =>
    if hm : m.1 ∈ T then su.1 ⟨m.1, hm⟩ else su.2 ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩
  left_inv p := by
    funext m
    by_cases hm : m.1 ∈ T <;> simp [res, hm]
  right_inv su := by
    refine Prod.ext ?_ ?_
    · funext m
      simp [res, m.2]
    · funext m
      have hm : m.1 ∉ T := (Finset.mem_sdiff.1 m.2).2
      simp [res, hm]

/-- The configuration on `T'` equal to `s` on `T` and to `u` elsewhere. -/
def join (h : T ⊆ T') (s : Config n T) (u : Config n (T' \ T)) : Config n T' :=
  (splitEquiv h).symm (s, u)

/-- The restriction to `T` of the joined configuration is its first part. -/
theorem res_join (h : T ⊆ T') (s : Config n T) (u : Config n (T' \ T)) :
    res h (join h s u) = s :=
  congrArg Prod.fst ((splitEquiv h).apply_symm_apply (s, u))

/-- The restriction to `T' \ T` of the joined configuration is its second part. -/
theorem res_sdiff_join (h : T ⊆ T') (s : Config n T) (u : Config n (T' \ T)) :
    res Finset.sdiff_subset (join h s u) = u :=
  congrArg Prod.snd ((splitEquiv h).apply_symm_apply (s, u))

/-- Agreement outside `T` is equality of the restrictions to `T' \ T`. -/
theorem agreeOff_iff_res_sdiff (p q : Config n T') :
    AgreeOff T p q ↔
      res (Finset.sdiff_subset (s := T') (t := T)) p = res Finset.sdiff_subset q := by
  constructor
  · intro hpq
    funext m
    exact hpq ⟨m.1, _⟩ (Finset.mem_sdiff.1 m.2).2
  · intro hpq m hm
    exact congrFun hpq ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩

/-- Two joined configurations agree outside `T` exactly when their second parts are equal. -/
theorem agreeOff_join (h : T ⊆ T') (s t : Config n T) (u v : Config n (T' \ T)) :
    AgreeOff T (join h s u) (join h t v) ↔ u = v := by
  rw [agreeOff_iff_res_sdiff, res_sdiff_join, res_sdiff_join]

/-- The entries of `x ⊗ 1` at joined configurations. -/
theorem inclFun_join (h : T ⊆ T') (x : Loc n T) (s t : Config n T) (u v : Config n (T' \ T)) :
    inclFun h x (join h s u) (join h t v) = if u = v then x s t else 0 := by
  rw [inclFun_apply, res_join, res_join]
  by_cases huv : u = v
  · rw [if_pos huv, if_pos ((agreeOff_join h s t u v).2 huv)]
  · rw [if_neg huv, if_neg (fun hag => huv ((agreeOff_join h s t u v).1 hag))]

/-- A sum over the configurations on `T'` is an iterated sum over the configurations on `T`
and on `T' \ T`. -/
theorem sum_config (h : T ⊆ T') {M : Type*} [AddCommMonoid M] (F : Config n T' → M) :
    ∑ p, F p = ∑ s, ∑ u, F (join h s u) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (splitEquiv h) _ _ (fun p => by simp [join])

/-- The number of configurations on `T'` is the product of the numbers of configurations on `T`
and on `T' \ T`. -/
theorem card_config (h : T ⊆ T') :
    Fintype.card (Config n T') = Fintype.card (Config n T) * Fintype.card (Config n (T' \ T)) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (splitEquiv h)

/-- For `n ≠ 0` there is at least one configuration. -/
theorem card_config_ne_zero [NeZero n] (T : Finset ℕ) : (Fintype.card (Config n T) : ℂ) ≠ 0 := by
  have : Nonempty (Config n T) := ⟨fun _ => 0⟩
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The trace of `x ⊗ 1` is the trace of `x` times the number of configurations on the added
sites. -/
theorem trace_inclFun (h : T ⊆ T') (x : Loc n T) :
    Matrix.trace (inclFun h x) = Fintype.card (Config n (T' \ T)) * Matrix.trace x := by
  unfold Matrix.trace
  rw [sum_config h]
  simp only [Matrix.diag_apply, inclFun_join, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [Finset.mul_sum]

/-- The normalised trace on a local algebra. -/
noncomputable def locTr (T : Finset ℕ) (x : Loc n T) : ℂ :=
  Matrix.trace x / Fintype.card (Config n T)

/-- The normalised traces of the local algebras are compatible with the inclusions. -/
theorem locTr_incl [NeZero n] (h : T ⊆ T') (x : Loc n T) : locTr T' (incl h x) = locTr T x := by
  unfold locTr
  rw [incl_apply, trace_inclFun, card_config h, Nat.cast_mul]
  have h1 := card_config_ne_zero (n := n) T
  have h2 := card_config_ne_zero (n := n) (T' \ T)
  field_simp

end TensorTower

namespace TensorTower

variable {n : ℕ} {T T' : Finset ℕ}

/-- The normalised trace of a local algebra is additive. -/
theorem locTr_add (x y : Loc n T) : locTr T (x + y) = locTr T x + locTr T y := by
  unfold locTr; rw [Matrix.trace_add, add_div]

/-- The normalised trace of a local algebra is homogeneous. -/
theorem locTr_smul (c : ℂ) (x : Loc n T) : locTr T (c • x) = c * locTr T x := by
  unfold locTr; rw [Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- The normalised trace of the identity matrix is one. -/
theorem locTr_one [NeZero n] : locTr T (1 : Loc n T) = 1 := by
  unfold locTr
  rw [Matrix.trace_one]
  exact div_self (card_config_ne_zero T)

/-- The normalised trace of a local algebra vanishes on commutators. -/
theorem locTr_mul_comm (x y : Loc n T) : locTr T (x * y) = locTr T (y * x) := by
  unfold locTr; rw [Matrix.trace_mul_comm]

/-- The trace of `x⋆ x` is the sum of the squared absolute values of the entries of `x`. -/
theorem trace_star_mul_self (x : Loc n T) :
    Matrix.trace (star x * x) = ((∑ p, ∑ q, Complex.normSq (x p q) : ℝ) : ℂ) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

/-- The normalised trace of `x⋆ x` is a real number, the normalised sum of the squared
absolute values of the entries of `x`. -/
theorem locTr_star_mul_self (x : Loc n T) :
    locTr T (star x * x) =
      (((∑ p, ∑ q, Complex.normSq (x p q)) / Fintype.card (Config n T) : ℝ) : ℂ) := by
  unfold locTr
  rw [trace_star_mul_self]
  push_cast
  rfl

/-- The normalised trace of a local algebra is faithful. -/
theorem locTr_star_mul_self_eq_zero [NeZero n] {x : Loc n T} (h : locTr T (star x * x) = 0) :
    x = 0 := by
  rw [locTr_star_mul_self, Complex.ofReal_eq_zero] at h
  have hc : (0 : ℝ) < Fintype.card (Config n T) := by
    have : Nonempty (Config n T) := ⟨fun _ => 0⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  have h0 : ∑ p, ∑ q, Complex.normSq (x p q) = 0 := by
    rcases div_eq_zero_iff.1 h with h | h
    · exact h
    · exact absurd h hc.ne'
  funext p q
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ => Finset.sum_nonneg (fun q _ => Complex.normSq_nonneg (x p q)))).1 h0 p
    (Finset.mem_univ p)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun q _ => Complex.normSq_nonneg (x p q))).1 h1 q (Finset.mem_univ q)
  exact Complex.normSq_eq_zero.1 h2

variable [NeZero n]

/-- The normalised trace on the infinite tensor power: on a local operator it is the trace of
the matrix divided by the number of configurations. -/
noncomputable def tr : TensorTower n →ₗ[ℂ] ℂ where
  toFun := DirectLimit.lift (fun _ _ (h : _ ≤ _) => incl (n := n) h) (fun T x => locTr T x)
    (fun _ _ h x => (locTr_incl h x).symm)
  map_add' x y := by
    obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
    rw [← map_add]
    exact locTr_add x y
  map_smul' c x := by
    obtain ⟨T, x, rfl⟩ := exists_of x
    rw [← map_smul]
    exact locTr_smul c x

/-- On a local operator the trace is the normalised matrix trace. -/
theorem tr_of (T : Finset ℕ) (x : Loc n T) : tr (of T x) = locTr T x := rfl

/-- The trace of the unit is one. -/
theorem tr_one : tr (1 : TensorTower n) = 1 := by
  rw [← map_one (of (n := n) ∅), tr_of, locTr_one]

/-- The trace vanishes on commutators. -/
theorem tr_mul_comm (x y : TensorTower n) : tr (x * y) = tr (y * x) := by
  obtain ⟨T, x, y, rfl, rfl⟩ := exists_of₂ x y
  rw [← map_mul, ← map_mul, tr_of, tr_of, locTr_mul_comm]

/-- The trace is positive: the trace of `x⋆ x` is a nonnegative real number. -/
theorem tr_star_mul_self_nonneg (x : TensorTower n) :
    ∃ r : ℝ, 0 ≤ r ∧ tr (star x * x) = (r : ℂ) := by
  obtain ⟨T, x, rfl⟩ := exists_of x
  rw [← map_star, ← map_mul, tr_of, locTr_star_mul_self]
  refine ⟨_, div_nonneg ?_ (Nat.cast_nonneg _), rfl⟩
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _

/-- The trace is faithful: if the trace of `x⋆ x` vanishes then `x = 0`. -/
theorem tr_star_mul_self_eq_zero {x : TensorTower n} (h : tr (star x * x) = 0) : x = 0 := by
  obtain ⟨T, x, rfl⟩ := exists_of x
  rw [← map_star, ← map_mul, tr_of] at h
  rw [locTr_star_mul_self_eq_zero h, map_zero]

end TensorTower

namespace TensorTower

variable {n : ℕ} {S S' T T' : Finset ℕ}

/-- A product of two local operators on disjoint sets of sites, entry by entry. -/
theorem inclFun_mul_inclFun (h : S ⊆ T) (h' : S' ⊆ T) (hd : Disjoint S S') (x : Loc n S)
    (y : Loc n S') (p q : Config n T) :
    (inclFun h x * inclFun h' y) p q =
      if AgreeOff (S ∪ S') p q then x (res h p) (res h q) * y (res h' p) (res h' q) else 0 := by
  rw [Matrix.mul_apply]
  -- the only contribution comes from the configuration equal to `q` on `S` and to `p` elsewhere
  have hnot : ∀ m : T, m.1 ∈ S → m.1 ∉ S' := fun m hm hm' =>
    Finset.disjoint_left.1 hd hm hm'
  rw [Finset.sum_eq_single (glue S (res h q) p)]
  · rw [inclFun_apply, inclFun_apply, if_pos (agreeOff_glue _ _), res_glue]
    have e1 : res h' (glue S (res h q) p) = res h' p := by
      funext m
      have hm : m.1 ∉ S := fun hm => Finset.disjoint_left.1 hd hm m.2
      simp [res, glue, hm]
    rw [e1]
    by_cases hpq : AgreeOff (S ∪ S') p q
    · have h2 : AgreeOff S' (glue S (res h q) p) q := by
        intro m hm
        by_cases hmS : m.1 ∈ S
        · simp [glue, hmS, res]
        · simp only [glue, hmS, dite_false]
          exact hpq m (fun hmem => (Finset.mem_union.1 hmem).elim hmS hm)
      rw [if_pos h2, if_pos hpq]
    · have h2 : ¬ AgreeOff S' (glue S (res h q) p) q := by
        intro h2
        apply hpq
        intro m hm
        have hmS : m.1 ∉ S := fun hmS => hm (Finset.mem_union_left _ hmS)
        have hmS' : m.1 ∉ S' := fun hmS' => hm (Finset.mem_union_right _ hmS')
        have := h2 m hmS'
        simpa [glue, hmS] using this
      rw [if_neg h2, if_neg hpq, mul_zero]
  · intro r _ hr
    rw [inclFun_apply, inclFun_apply]
    by_cases h1 : AgreeOff S p r
    · by_cases h2 : AgreeOff S' r q
      · exfalso
        apply hr
        funext m
        by_cases hmS : m.1 ∈ S
        · simp only [glue, hmS, dite_true, res]
          exact h2 m (hnot m hmS)
        · simp only [glue, hmS, dite_false]
          exact (h1 m hmS).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Local operators on disjoint sets of sites commute. -/
theorem inclFun_commute (h : S ⊆ T) (h' : S' ⊆ T) (hd : Disjoint S S') (x : Loc n S)
    (y : Loc n S') : inclFun h x * inclFun h' y = inclFun h' y * inclFun h x := by
  funext p q
  rw [inclFun_mul_inclFun h h' hd, inclFun_mul_inclFun h' h hd.symm, Finset.union_comm S' S,
    mul_comm]

/-- The local algebra of the sites `T` inside the infinite tensor power. -/
noncomputable def loc (n : ℕ) (T : Finset ℕ) : StarSubalgebra ℂ (TensorTower n) :=
  (of (n := n) T).range

/-- The elements of the local algebra of `T` are the images of the matrices on `T`. -/
theorem mem_loc {x : TensorTower n} : x ∈ loc n T ↔ ∃ y : Loc n T, of T y = x :=
  Iff.rfl

/-- The image of a matrix on `T` lies in the local algebra of `T`. -/
theorem of_mem_loc (x : Loc n T) : of T x ∈ loc n T := mem_loc.2 ⟨x, rfl⟩

/-- The local algebras grow with the set of sites. -/
theorem loc_mono (h : T ⊆ T') : loc n T ≤ loc n T' := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_loc.1 hx
  rw [← of_incl h]
  exact of_mem_loc _

/-- Every element lies in the local algebra of an initial segment of sites. -/
theorem exists_mem_loc_range (x : TensorTower n) : ∃ k, x ∈ loc n (Finset.range k) := by
  obtain ⟨T, y, rfl⟩ := exists_of x
  obtain ⟨k, hk⟩ := T.exists_nat_subset_range
  exact ⟨k, loc_mono hk (of_mem_loc y)⟩

/-- Local algebras of disjoint sets of sites commute with each other. -/
theorem commute_of_mem_loc (hd : Disjoint S S') {x y : TensorTower n} (hx : x ∈ loc n S)
    (hy : y ∈ loc n S') : x * y = y * x := by
  obtain ⟨x, rfl⟩ := mem_loc.1 hx
  obtain ⟨y, rfl⟩ := mem_loc.1 hy
  rw [← of_incl (Finset.subset_union_left (s₂ := S')) x,
    ← of_incl (Finset.subset_union_right (s₁ := S)) y, ← map_mul, ← map_mul]
  exact congrArg _ (inclFun_commute _ _ hd x y)

/-- Local algebras are finite dimensional. -/
instance (T : Finset ℕ) : FiniteDimensional ℂ (loc n T) :=
  LinearMap.finiteDimensional_range (of (n := n) T).toAlgHom.toLinearMap

end TensorTower
