import Canon.Lie.Reductive
import Canon.Lemmas.Lie.ReductiveDecomposition
import Canon.Lemmas.Lie.Sl2Roots
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Semisimple.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for reductive Lie algebras

* Other forms of the notion: Mathlib's class of Lie algebras with central radical, together with
  finite dimension; the radical lies in the centre; every bracket with an element of the radical
  is zero; the quotient by the centre has no solvable ideal other than zero.
* Semisimple Lie algebras and abelian Lie algebras of finite dimension are reductive; a product
  of reductive Lie algebras is reductive; a Lie algebra isomorphic to a reductive one is
  reductive; a Lie algebra with a faithful irreducible representation is reductive.
* The examples `sl₂`, `gl₂` over every field of characteristic zero and `gl(n, ℂ)`, whose
  radical consists of the scalar matrices; the product of `sl₂` with a line, which is neither
  semisimple nor abelian.
* A Lie algebra of finite dimension with an invariant bilinear form that vanishes on no pair
  `(x, x)` with `x ≠ 0` is reductive; the real Lie algebra `u(n)` of skew-Hermitian matrices,
  with the form `Re tr(x yᴴ)`.
* The structure of a reductive Lie algebra: it is the direct sum of its centre and its derived
  algebra, the derived algebra has no solvable ideal other than zero, and a Lie algebra of finite
  dimension is reductive exactly when its centre has a complementary ideal with no solvable
  ideal other than zero.
* What fails: a solvable Lie algebra that is not abelian, such as the upper triangular
  `2 × 2` matrices, in which the multiples of `E₁₂` are an ideal that is not central; the abelian
  Lie algebra of polynomials, of infinite dimension.
-/

namespace LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Solvable ideals, homomorphisms and the radical -/

section Maps

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {g' : Type*} [LieRing g'] [LieAlgebra k g']

/-- The image of the derived series of an ideal under a surjective homomorphism is the derived
series of the image of the ideal. -/
theorem map_derivedSeriesOfIdeal (f : g →ₗ⁅k⁆ g') (hf : Function.Surjective f) (I : LieIdeal k g)
    (n : ℕ) :
    (derivedSeriesOfIdeal k g n I).map f = derivedSeriesOfIdeal k g' n (I.map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, LieIdeal.map_bracket_eq f hf, ih]

/-- The image of a solvable ideal under a surjective homomorphism is a solvable ideal. -/
theorem isSolvable_map_of_surjective (f : g →ₗ⁅k⁆ g') (hf : Function.Surjective f)
    (I : LieIdeal k g) [hI : IsSolvable I] : IsSolvable (I.map f) := by
  obtain ⟨n, hn⟩ := (isSolvable_iff k I).1 hI
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  refine (isSolvable_iff k _).2 ⟨n, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff, ← map_derivedSeriesOfIdeal f hf, hn, eq_bot_iff,
    LieIdeal.map_le_iff_le_comap]
  exact bot_le

/-- A surjective homomorphism sends a solvable ideal into the radical. -/
theorem map_le_radical_of_surjective (f : g →ₗ⁅k⁆ g') (hf : Function.Surjective f)
    (I : LieIdeal k g) [IsSolvable I] : I.map f ≤ radical k g' :=
  le_sSup (isSolvable_map_of_surjective f hf I)

/-- A surjective homomorphism from a Noetherian Lie algebra sends the radical into the
radical. -/
theorem apply_mem_radical_of_surjective [IsNoetherian k g] (f : g →ₗ⁅k⁆ g')
    (hf : Function.Surjective f) {x : g} (hx : x ∈ radical k g) : f x ∈ radical k g' :=
  map_le_radical_of_surjective f hf (radical k g) (LieIdeal.mem_map hx)

/-- An isomorphism of Noetherian Lie algebras matches the radicals. -/
theorem lieEquiv_apply_mem_radical_iff [IsNoetherian k g] [IsNoetherian k g'] (e : g ≃ₗ⁅k⁆ g')
    (x : g) : e x ∈ radical k g' ↔ x ∈ radical k g := by
  refine ⟨fun h => ?_, fun h => apply_mem_radical_of_surjective (e : g →ₗ⁅k⁆ g') e.surjective h⟩
  have := apply_mem_radical_of_surjective (e.symm : g' →ₗ⁅k⁆ g) e.symm.surjective h
  simpa using this

/-- An isomorphism of Lie algebras matches the centres. -/
theorem lieEquiv_apply_mem_center_iff (e : g ≃ₗ⁅k⁆ g') (x : g) :
    e x ∈ center k g' ↔ x ∈ center k g := by
  rw [LieModule.mem_maxTrivSubmodule, LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · have := h (e y)
    rw [← LieEquiv.map_lie] at this
    simpa using this
  · obtain ⟨z, rfl⟩ : ∃ z, e z = y := ⟨e.symm y, e.apply_symm_apply y⟩
    rw [← LieEquiv.map_lie, h z, map_zero]

/-- The derived series of the inverse image of an ideal lies in the inverse image of the derived
series. -/
theorem derivedSeriesOfIdeal_comap_le (f : g →ₗ⁅k⁆ g') (J : LieIdeal k g') (n : ℕ) :
    derivedSeriesOfIdeal k g n (J.comap f) ≤ (derivedSeriesOfIdeal k g' n J).comap f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ]
    exact (LieSubmodule.mono_lie ih ih).trans (LieIdeal.comap_bracket_le f)

/-- The inverse image of a solvable ideal under an injective homomorphism is solvable. -/
theorem isSolvable_comap_of_injective (f : g →ₗ⁅k⁆ g') (hf : Function.Injective f)
    (J : LieIdeal k g') [hJ : IsSolvable J] : IsSolvable (J.comap f) := by
  obtain ⟨n, hn⟩ := (isSolvable_iff k J).1 hJ
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  refine (isSolvable_iff k _).2 ⟨n, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff, eq_bot_iff]
  intro x hx
  have h1 := derivedSeriesOfIdeal_comap_le f J n hx
  rw [hn, LieIdeal.mem_comap, LieSubmodule.mem_bot] at h1
  exact (LieSubmodule.mem_bot _).2 (hf (h1.trans (map_zero f).symm))

/-- The quotient map of a Lie algebra by an ideal, as a homomorphism of Lie algebras. -/
def quotientLieHom (I : LieIdeal k g) : g →ₗ⁅k⁆ g ⧸ I :=
  { (LieSubmodule.Quotient.mk' I : g →ₗ[k] g ⧸ I) with
    map_lie' := fun {_ _} => rfl }

theorem quotientLieHom_surjective (I : LieIdeal k g) : Function.Surjective (quotientLieHom I) :=
  LieSubmodule.Quotient.surjective_mk' I

theorem quotientLieHom_eq_zero_iff (I : LieIdeal k g) (x : g) :
    quotientLieHom I x = 0 ↔ x ∈ I :=
  LieSubmodule.Quotient.mk_eq_zero'

/-- The inverse image of a solvable ideal of the quotient by the centre is a solvable ideal. -/
theorem isSolvable_comap_quotientLieHom_center (J : LieIdeal k (g ⧸ center k g))
    [hJ : IsSolvable J] : IsSolvable (J.comap (quotientLieHom (center k g))) := by
  obtain ⟨n, hn⟩ := (isSolvable_iff k J).1 hJ
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  refine (isSolvable_iff k _).2 ⟨n + 1, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff]
  have h1 : derivedSeriesOfIdeal k g n (J.comap (quotientLieHom (center k g))) ≤ center k g := by
    intro x hx
    have h2 := derivedSeriesOfIdeal_comap_le (quotientLieHom (center k g)) J n hx
    rw [hn, LieIdeal.mem_comap, LieSubmodule.mem_bot] at h2
    exact (quotientLieHom_eq_zero_iff _ x).1 h2
  rw [derivedSeriesOfIdeal_succ, eq_bot_iff]
  refine (LieSubmodule.mono_lie h1 h1).trans ?_
  rw [LieSubmodule.lie_le_iff]
  intro x _ y hy
  rw [(LieModule.mem_maxTrivSubmodule k g g y).1 hy x]
  exact zero_mem _

/-- The radical is the centre exactly when the quotient by the centre has no solvable ideal
other than zero. -/
theorem radical_eq_center_iff_hasTrivialRadical_quotient :
    radical k g = center k g ↔ HasTrivialRadical k (g ⧸ center k g) := by
  constructor
  · intro h
    refine hasTrivialRadical_of_no_solvable_ideals fun J hJ => ?_
    have hs : IsSolvable (J.comap (quotientLieHom (center k g))) :=
      isSolvable_comap_quotientLieHom_center J
    have h0 : J.comap (quotientLieHom (center k g)) ≤ radical k g := le_sSup hs
    have h1 : J.comap (quotientLieHom (center k g)) ≤ center k g := h0.trans h.le
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := quotientLieHom_surjective (center k g) y
    exact (LieSubmodule.mem_bot _).2 ((quotientLieHom_eq_zero_iff _ x).2 (h1 hy))
  · intro h
    refine le_antisymm (sSup_le fun I hI => ?_) (center_le_radical k g)
    have hI' : IsSolvable I := hI
    have hI'' := isSolvable_map_of_surjective (quotientLieHom (center k g))
      (quotientLieHom_surjective _) I
    have h1 : I.map (quotientLieHom (center k g)) = ⊥ :=
      HasTrivialRadical.eq_bot_of_isSolvable _
    intro x hx
    have h2 : quotientLieHom (center k g) x ∈ I.map (quotientLieHom (center k g)) :=
      LieIdeal.mem_map hx
    rw [h1] at h2
    exact (quotientLieHom_eq_zero_iff _ x).1 h2

/-- The centre of a direct sum consists of the pairs of central elements. -/
theorem mem_center_prod_iff (x : g × g') :
    x ∈ center k (g × g') ↔ x.1 ∈ center k g ∧ x.2 ∈ center k g' := by
  simp only [LieModule.mem_maxTrivSubmodule]
  refine ⟨fun h => ⟨fun y => ?_, fun y => ?_⟩, fun h y => Prod.ext (h.1 y.1) (h.2 y.2)⟩
  · exact congrArg Prod.fst (h (y, 0))
  · exact congrArg Prod.snd (h (0, y))

end Maps

/-! ### Other forms of the notion -/

section Forms

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {g' : Type*} [LieRing g'] [LieAlgebra k g']

/-- The notion is Mathlib's class of Lie algebras with central radical, together with finite
dimension. -/
theorem isReductive_iff_hasCentralRadical :
    IsReductive k g ↔ Module.Finite k g ∧ HasCentralRadical k g := by
  rw [IsReductive, hasCentralRadical_iff]

/-- For a Lie algebra of finite dimension the notion is the condition of the source: the radical
is the centre. -/
theorem isReductive_iff_radical_eq_center [Module.Finite k g] :
    IsReductive k g ↔ radical k g = center k g :=
  and_iff_right inferInstance

/-- Since the centre is a solvable ideal, it is enough that the radical lies in the centre. -/
theorem isReductive_iff_radical_le_center :
    IsReductive k g ↔ Module.Finite k g ∧ radical k g ≤ center k g :=
  and_congr_right fun _ => ⟨fun h => h.le, fun h => le_antisymm h (center_le_radical k g)⟩

/-- A reductive Lie algebra is one of finite dimension in which every element of the radical
commutes with every element: `[g, rad g] = 0`. -/
theorem isReductive_iff_forall_lie_eq_zero :
    IsReductive k g ↔ Module.Finite k g ∧ ∀ x : g, ∀ y ∈ radical k g, ⁅x, y⁆ = 0 := by
  rw [isReductive_iff_radical_le_center]
  refine and_congr_right fun _ => ⟨fun h x y hy => ?_, fun h y hy => ?_⟩
  · exact (LieModule.mem_maxTrivSubmodule k g g y).1 (h hy) x
  · exact (LieModule.mem_maxTrivSubmodule k g g y).2 fun x => h x y hy

/-- A Lie algebra is reductive exactly when it has finite dimension and its quotient by the
centre is semisimple, in the sense that it has no solvable ideal other than zero. -/
theorem isReductive_iff_hasTrivialRadical_quotient :
    IsReductive k g ↔ Module.Finite k g ∧ HasTrivialRadical k (g ⧸ center k g) := by
  rw [IsReductive, radical_eq_center_iff_hasTrivialRadical_quotient]

/-- The radical of a reductive Lie algebra consists of the elements that commute with every
element. -/
theorem IsReductive.mem_radical_iff (h : IsReductive k g) (x : g) :
    x ∈ radical k g ↔ ∀ y : g, ⁅y, x⁆ = 0 := by
  rw [h.2, LieModule.mem_maxTrivSubmodule]

/-- A solvable ideal of a reductive Lie algebra is central. -/
theorem IsReductive.le_center_of_isSolvable (h : IsReductive k g) (I : LieIdeal k g)
    [hI : IsSolvable I] : I ≤ center k g :=
  h.2 ▸ le_sSup hI

/-- In a reductive Lie algebra, an element whose multiples form an ideal is central. -/
theorem IsReductive.lie_eq_zero_of_forall_lie_mem_span (h : IsReductive k g) {x : g}
    (hx : ∀ y : g, ⁅y, x⁆ ∈ Submodule.span k {x}) (y : g) : ⁅y, x⁆ = 0 := by
  let I : LieIdeal k g :=
    { Submodule.span k {x} with
      lie_mem := fun {y m} hm => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
        rw [lie_smul]
        exact Submodule.smul_mem _ _ (hx y) }
  have hab : IsLieAbelian I := ⟨fun a b => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 a.2
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 b.2
    apply Subtype.ext
    change ⁅(a : g), (b : g)⁆ = 0
    rw [← hc, ← hd, lie_smul, smul_lie, lie_self, smul_zero, smul_zero]⟩
  have hxI : x ∈ I := Submodule.subset_span rfl
  exact (LieModule.mem_maxTrivSubmodule k g g x).1 (h.le_center_of_isSolvable I hxI) y

/-- A Lie algebra isomorphic to a reductive Lie algebra is reductive. -/
theorem IsReductive.of_lieEquiv (h : IsReductive k g) (e : g ≃ₗ⁅k⁆ g') : IsReductive k g' := by
  have hfin : Module.Finite k g := h.1
  have hfin' : Module.Finite k g' := Module.Finite.equiv e.toLinearEquiv
  refine ⟨hfin', ?_⟩
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, e y = x := ⟨e.symm x, e.apply_symm_apply x⟩
  rw [lieEquiv_apply_mem_radical_iff, lieEquiv_apply_mem_center_iff, h.2]

/-- Isomorphic Lie algebras are reductive together. -/
theorem isReductive_congr (e : g ≃ₗ⁅k⁆ g') : IsReductive k g ↔ IsReductive k g' :=
  ⟨fun h => h.of_lieEquiv e, fun h => h.of_lieEquiv e.symm⟩

end Forms

/-! ### Semisimple, abelian and solvable Lie algebras, products -/

section Classes

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {g' : Type*} [LieRing g'] [LieAlgebra k g']

/-- A Lie algebra of finite dimension without solvable ideals other than zero is reductive. -/
theorem isReductive_of_hasTrivialRadical [Module.Finite k g] [HasTrivialRadical k g] :
    IsReductive k g :=
  ⟨inferInstance, le_antisymm (by rw [HasTrivialRadical.radical_eq_bot]; exact bot_le)
    (center_le_radical k g)⟩

/-- A Lie algebra of finite dimension whose Killing form is nondegenerate is reductive. -/
theorem isReductive_of_isKilling [Module.Finite k g] [IsKilling k g] : IsReductive k g :=
  isReductive_of_hasTrivialRadical

/-- A semisimple Lie algebra of finite dimension is reductive. -/
theorem isReductive_of_isSemisimple [Module.Finite k g] [IsSemisimple k g] : IsReductive k g :=
  isReductive_of_hasTrivialRadical

/-- The Lie algebras without solvable ideals other than zero are the reductive Lie algebras
with trivial centre. -/
theorem isReductive_and_center_eq_bot_iff :
    IsReductive k g ∧ center k g = ⊥ ↔ Module.Finite k g ∧ HasTrivialRadical k g := by
  constructor
  · rintro ⟨⟨hfin, h⟩, hc⟩
    exact ⟨hfin, ⟨h.trans hc⟩⟩
  · rintro ⟨hfin, h⟩
    refine ⟨isReductive_of_hasTrivialRadical, ?_⟩
    rw [eq_bot_iff, ← HasTrivialRadical.radical_eq_bot (R := k) (L := g)]
    exact center_le_radical k g

/-- An abelian Lie algebra of finite dimension is reductive. -/
theorem isReductive_of_isLieAbelian [Module.Finite k g] [IsLieAbelian g] : IsReductive k g :=
  ⟨inferInstance, by
    rw [radical_eq_top_of_isSolvable, eq_comm, ← isLieAbelian_iff_center_eq_top]
    infer_instance⟩

/-- A solvable Lie algebra is reductive only if it is abelian. -/
theorem IsReductive.isLieAbelian_of_isSolvable (h : IsReductive k g) [IsSolvable g] :
    IsLieAbelian g := by
  rw [isLieAbelian_iff_center_eq_top k g, ← h.2, radical_eq_top_of_isSolvable]

/-- A solvable Lie algebra is reductive exactly when it is abelian of finite dimension. -/
theorem isReductive_iff_of_isSolvable [IsSolvable g] :
    IsReductive k g ↔ Module.Finite k g ∧ IsLieAbelian g :=
  ⟨fun h => ⟨h.1, h.isLieAbelian_of_isSolvable⟩, fun ⟨_, _⟩ => isReductive_of_isLieAbelian⟩

/-- The product of two reductive Lie algebras is reductive. -/
theorem IsReductive.prod (h : IsReductive k g) (h' : IsReductive k g') :
    IsReductive k (g × g') := by
  have hfin : Module.Finite k g := h.1
  have hfin' : Module.Finite k g' := h'.1
  refine isReductive_iff_radical_le_center.2 ⟨inferInstance, sSup_le fun I hI => ?_⟩
  have hI' : IsSolvable I := hI
  have h1 : I.map (LieHom.fst k g g') ≤ center k g :=
    h.2 ▸ map_le_radical_of_surjective _ LieHom.fst_surjective I
  have h2 : I.map (LieHom.snd k g g') ≤ center k g' :=
    h'.2 ▸ map_le_radical_of_surjective _ LieHom.snd_surjective I
  intro x hx
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  have e1 := (LieModule.mem_maxTrivSubmodule k g g _).1 (h1 (LieIdeal.mem_map hx)) y.1
  have e2 := (LieModule.mem_maxTrivSubmodule k g' g' _).1 (h2 (LieIdeal.mem_map hx)) y.2
  exact Prod.ext e1 e2

/-- The direct sum of a semisimple Lie algebra and an abelian Lie algebra, both of finite
dimension, is reductive. -/
theorem isReductive_prod_of_isSemisimple_of_isLieAbelian [Module.Finite k g] [IsSemisimple k g]
    [Module.Finite k g'] [IsLieAbelian g'] : IsReductive k (g × g') :=
  isReductive_of_isSemisimple.prod isReductive_of_isLieAbelian

/-- The radical of the direct sum of a semisimple Lie algebra and an abelian Lie algebra is the
abelian summand. -/
theorem mem_radical_prod_iff_of_isSemisimple_of_isLieAbelian [Module.Finite k g]
    [IsSemisimple k g] [Module.Finite k g'] [IsLieAbelian g'] (x : g × g') :
    x ∈ radical k (g × g') ↔ x.1 = 0 := by
  rw [(isReductive_prod_of_isSemisimple_of_isLieAbelian (k := k) (g := g) (g' := g')).2,
    mem_center_prod_iff, (isLieAbelian_iff_center_eq_top k g').1 inferInstance]
  have h : center k g = ⊥ :=
    eq_bot_iff.2 ((center_le_radical k g).trans HasTrivialRadical.radical_eq_bot.le)
  rw [h, LieSubmodule.mem_bot]
  exact and_iff_left (LieSubmodule.mem_top _)

/-- A Lie algebra of finite dimension is reductive if all its brackets lie in a subalgebra that
has no solvable ideal other than zero. -/
theorem isReductive_of_forall_lie_mem [Module.Finite k g] (s : LieSubalgebra k g)
    [HasTrivialRadical k s] (hs : ∀ x y : g, ⁅x, y⁆ ∈ s) : IsReductive k g := by
  refine ⟨inferInstance, le_antisymm (sSup_le fun I hI => ?_) (center_le_radical k g)⟩
  have hI' : IsSolvable I := hI
  have hsol : IsSolvable (I.comap s.incl) :=
    isSolvable_comap_of_injective s.incl Subtype.val_injective I
  have hbot : I.comap s.incl = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable _
  intro x hx
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  have h1 : (⟨⁅y, x⁆, hs y x⟩ : s) ∈ I.comap s.incl := by
    rw [LieIdeal.mem_comap]
    exact lie_mem_right k g I y x hx
  rw [hbot, LieSubmodule.mem_bot] at h1
  exact congrArg Subtype.val h1

/-- A Lie algebra of finite dimension with a faithful irreducible representation of finite
dimension on which it acts by triangularizable endomorphisms is reductive. -/
theorem isReductive_of_isIrreducible_of_isFaithful [Module.Finite k g] (M : Type*)
    [AddCommGroup M] [Module k M] [LieRingModule g M] [LieModule k g M] [Module.Finite k M]
    [LieModule.IsIrreducible k g M] [LieModule.IsFaithful k g M]
    [LieModule.IsTriangularizable k g M] : IsReductive k g :=
  ⟨inferInstance,
    (hasCentralRadical_and_of_isIrreducible_of_isFaithful k g M).1.radical_eq_center⟩

end Classes

/-! ### The Lie algebra of all endomorphisms of a vector space -/

section Endomorphisms

variable (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]

/-- A vector space other than zero is an irreducible module of the Lie algebra of its
endomorphisms. -/
theorem isIrreducible_end [Nontrivial V] : LieModule.IsIrreducible K (Module.End K V) V := by
  refine ⟨fun N => ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · refine Or.inr (eq_top_iff.2 fun w _ => ?_)
    obtain ⟨v, hv, hv0⟩ : ∃ v, v ∈ N ∧ v ≠ 0 := by
      by_contra hcon
      exact hN ((LieSubmodule.eq_bot_iff N).2 fun m hm => by_contra fun hm0 => hcon ⟨m, hm, hm0⟩)
    obtain ⟨f, -, hf⟩ := LinearMap.exists_extend_of_notMem (K := K)
      (0 : (⊥ : Submodule K V) →ₗ[K] V) (by simpa using hv0 : v ∉ (⊥ : Submodule K V)) w
    rw [← hf]
    exact N.lie_mem hv

/-- The Lie algebra of endomorphisms of a vector space acts faithfully on it. -/
theorem isFaithful_end : LieModule.IsFaithful K (Module.End K V) V :=
  ⟨by rw [LieModule.toEnd_module_end]; exact Function.injective_id⟩

variable [CharZero K] [IsAlgClosed K] [Module.Finite K V]

/-- The Lie algebra of all endomorphisms of a vector space of finite dimension over an
algebraically closed field is reductive. -/
theorem isReductive_end : IsReductive K (Module.End K V) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : Subsingleton (Module.End K V) :=
      ⟨fun f f' => LinearMap.ext fun v => Subsingleton.elim _ _⟩
    have : IsLieAbelian (Module.End K V) := ⟨fun x y => Subsingleton.elim _ _⟩
    exact isReductive_of_isLieAbelian
  · have := isIrreducible_end K V
    have := isFaithful_end K V
    exact isReductive_of_isIrreducible_of_isFaithful V

/-- The radical of the Lie algebra of all endomorphisms consists of the multiples of the
identity. -/
theorem mem_radical_end_iff [Nontrivial V] (f : Module.End K V) :
    f ∈ radical K (Module.End K V) ↔ ∃ c : K, f = c • LinearMap.id := by
  have := isIrreducible_end K V
  have := isFaithful_end K V
  rw [(isReductive_end K V).2,
    (hasCentralRadical_and_of_isIrreducible_of_isFaithful K (Module.End K V) V).2 f,
    LieModule.toEnd_module_end, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

end Endomorphisms

/-! ### Matrices -/

section Matrices

open SpecialLinear

variable (K : Type*) [Field K] [CharZero K]

/-- The Lie algebra `sl₂` is reductive. -/
theorem isReductive_sl_two : IsReductive K (sl (Fin 2) K) :=
  isReductive_of_isSemisimple

/-- The radical of `sl₂` is zero. -/
theorem radical_sl_two : radical K (sl (Fin 2) K) = ⊥ :=
  HasTrivialRadical.radical_eq_bot

/-- The direct sum of `sl₂` and a line is reductive. -/
theorem isReductive_sl_two_prod : IsReductive K (sl (Fin 2) K × K) :=
  have : IsLieAbelian K := isMulCommutative_iff_isLieAbelian.1 inferInstance
  isReductive_prod_of_isSemisimple_of_isLieAbelian

/-- The radical of the direct sum of `sl₂` and a line is the line, so this reductive Lie algebra
is not semisimple. -/
theorem mem_radical_sl_two_prod_iff (x : sl (Fin 2) K × K) :
    x ∈ radical K (sl (Fin 2) K × K) ↔ x.1 = 0 :=
  have : IsLieAbelian K := isMulCommutative_iff_isLieAbelian.1 inferInstance
  mem_radical_prod_iff_of_isSemisimple_of_isLieAbelian x

theorem radical_sl_two_prod_ne_bot : radical K (sl (Fin 2) K × K) ≠ ⊥ := fun h => by
  have h1 : ((0, 1) : sl (Fin 2) K × K) ∈ radical K (sl (Fin 2) K × K) :=
    (mem_radical_sl_two_prod_iff K _).2 rfl
  rw [h, LieSubmodule.mem_bot, Prod.ext_iff] at h1
  exact one_ne_zero h1.2

/-- The Lie algebra `gl₂` of all `2 × 2` matrices is reductive. -/
theorem isReductive_matrix_two : IsReductive K (Matrix (Fin 2) (Fin 2) K) :=
  isReductive_of_forall_lie_mem (sl (Fin 2) K) fun x y => by
    change Matrix.trace (x * y - y * x) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The Lie algebra `gl(n, ℂ)` of all complex `n × n` matrices is reductive. -/
theorem isReductive_matrix_complex (n : ℕ) : IsReductive ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  (isReductive_end ℂ (Fin n → ℂ)).of_lieEquiv lieEquivMatrix'

/-- The centre of the Lie algebra of all square matrices consists of the scalar matrices. -/
theorem mem_center_matrix_iff {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (x : Matrix n n K) : x ∈ center K (Matrix n n K) ↔ ∃ c : K, x = Matrix.scalar n c := by
  rw [LieModule.mem_maxTrivSubmodule]
  have h1 : (∀ y : Matrix n n K, ⁅y, x⁆ = 0) ↔ x ∈ Set.center (Matrix n n K) := by
    rw [Semigroup.mem_center_iff]
    exact forall_congr' fun y => by rw [Ring.lie_def, sub_eq_zero]
  rw [h1, Matrix.center_eq_range]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

/-- The radical of `gl₂` consists of the scalar matrices. -/
theorem mem_radical_matrix_two_iff (x : Matrix (Fin 2) (Fin 2) K) :
    x ∈ radical K (Matrix (Fin 2) (Fin 2) K) ↔ ∃ c : K, x = Matrix.scalar (Fin 2) c := by
  rw [(isReductive_matrix_two K).2, mem_center_matrix_iff]

/-- The radical of `gl(n, ℂ)` consists of the scalar matrices. -/
theorem mem_radical_matrix_complex_iff (n : ℕ) (x : Matrix (Fin n) (Fin n) ℂ) :
    x ∈ radical ℂ (Matrix (Fin n) (Fin n) ℂ) ↔ ∃ c : ℂ, x = Matrix.scalar (Fin n) c := by
  rw [(isReductive_matrix_complex n).2, mem_center_matrix_iff]

/-- The radical of `gl₂` is not zero. -/
theorem radical_matrix_two_ne_bot : radical K (Matrix (Fin 2) (Fin 2) K) ≠ ⊥ := fun h => by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K) ∈ radical K (Matrix (Fin 2) (Fin 2) K) :=
    (mem_radical_matrix_two_iff K 1).2 ⟨1, (map_one _).symm⟩
  rw [h, LieSubmodule.mem_bot] at h1
  exact one_ne_zero h1

theorem not_isLieAbelian_matrix_two : ¬ IsLieAbelian (Matrix (Fin 2) (Fin 2) K) := fun h => by
  have h1 := h.trivial (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : K))
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : K))
  have h2 := congrFun (congrFun h1 0) 1
  simp [Ring.lie_def] at h2

/-- A reductive Lie algebra need not be semisimple or abelian: `gl₂` is reductive, it has a
solvable ideal other than zero, and it is not abelian. -/
theorem isReductive_matrix_two_and_not_hasTrivialRadical_and_not_isLieAbelian :
    IsReductive K (Matrix (Fin 2) (Fin 2) K) ∧
      ¬ HasTrivialRadical K (Matrix (Fin 2) (Fin 2) K) ∧
      ¬ IsLieAbelian (Matrix (Fin 2) (Fin 2) K) :=
  ⟨isReductive_matrix_two K,
    fun h => radical_matrix_two_ne_bot K h.radical_eq_bot, not_isLieAbelian_matrix_two K⟩

/-- The radical of the reductive Lie algebra `gl₂` consists of the scalar matrices, and that of
the reductive Lie algebra `sl₂ × K` of the pairs `(0, c)`. -/
theorem isReductive_and_mem_radical_iff_matrix_two_and_sl_two_prod :
    (IsReductive K (Matrix (Fin 2) (Fin 2) K) ∧ ∀ x : Matrix (Fin 2) (Fin 2) K,
      x ∈ radical K (Matrix (Fin 2) (Fin 2) K) ↔ ∃ c : K, x = Matrix.scalar (Fin 2) c) ∧
    (IsReductive K (sl (Fin 2) K × K) ∧ ∀ x : sl (Fin 2) K × K,
      x ∈ radical K (sl (Fin 2) K × K) ↔ x.1 = 0) :=
  ⟨⟨isReductive_matrix_two K, mem_radical_matrix_two_iff K⟩,
    ⟨isReductive_sl_two_prod K, mem_radical_sl_two_prod_iff K⟩⟩

end Matrices

/-! ### The centre and the derived algebra -/

section Decomposition

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- A reductive Lie algebra is the direct sum of its centre and its derived algebra `⁅g, g⁆`. -/
theorem IsReductive.isCompl_center_derivedSeries (h : IsReductive k g) :
    IsCompl (center k g) (derivedSeries k g 1) :=
  haveI := h.1
  isCompl_center_derivedSeries_of_radical_eq_center h.2

/-- The derived algebra of a reductive Lie algebra has no solvable ideal other than zero. -/
theorem IsReductive.hasTrivialRadical_derivedSeries (h : IsReductive k g) :
    HasTrivialRadical k (derivedSeries k g 1) :=
  haveI := h.1
  hasTrivialRadical_derivedSeries_of_radical_eq_center h.2

/-- Every element of a reductive Lie algebra is the sum of a central element and an element of
the derived algebra, in exactly one way. -/
theorem IsReductive.existsUnique_add (h : IsReductive k g) (x : g) :
    ∃! p : g × g, p.1 ∈ center k g ∧ p.2 ∈ derivedSeries k g 1 ∧ p.1 + p.2 = x := by
  have hc := h.isCompl_center_derivedSeries
  obtain ⟨c, hc1, v, hv1, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
    (hc.sup_eq_top ▸ LieSubmodule.mem_top x)
  refine ⟨(c, v), ⟨hc1, hv1, rfl⟩, ?_⟩
  rintro ⟨c', v'⟩ ⟨hc', hv', he⟩
  have h1 : c' - c = v - v' := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm v c]
    exact he
  have h2 : c' - c ∈ center k g ⊓ derivedSeries k g 1 :=
    ⟨sub_mem hc' hc1, h1 ▸ sub_mem hv1 hv'⟩
  rw [hc.inf_eq_bot, LieSubmodule.mem_bot] at h2
  have h3 : v - v' = 0 := h1 ▸ h2
  rw [sub_eq_zero.1 h2, ← sub_eq_zero.1 h3]

/-- A Lie algebra of finite dimension whose centre has a complementary ideal with no solvable
ideal other than zero is reductive. -/
theorem isReductive_of_isCompl_center [Module.Finite k g] (s : LieIdeal k g)
    (hc : IsCompl (center k g) s) [hs : HasTrivialRadical k s] : IsReductive k g := by
  refine isReductive_iff_radical_le_center.2 ⟨inferInstance, fun x hx => ?_⟩
  obtain ⟨c, hc1, v, hv1, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
    (hc.sup_eq_top ▸ LieSubmodule.mem_top x)
  have h1 : v ∈ radical k g := by
    have h2 := sub_mem hx (center_le_radical k g hc1)
    rwa [add_sub_cancel_left] at h2
  have hsol : IsSolvable ((radical k g).comap s.incl) :=
    isSolvable_comap_of_injective s.incl Subtype.val_injective (radical k g)
  have h3 : (⟨v, hv1⟩ : s) ∈ radical k s :=
    (LieIdeal.solvable_iff_le_radical k s _).1 hsol
      (show (⟨v, hv1⟩ : s) ∈ (radical k g).comap s.incl from LieIdeal.mem_comap.2 h1)
  rw [hs.radical_eq_bot, LieSubmodule.mem_bot] at h3
  have h4 : v = 0 := congrArg Subtype.val h3
  rw [h4, add_zero]
  exact hc1

/-- A Lie algebra is reductive exactly when it has finite dimension and is the direct sum of its
centre and an ideal with no solvable ideal other than zero. -/
theorem isReductive_iff_exists_isCompl_center :
    IsReductive k g ↔
      Module.Finite k g ∧ ∃ s : LieIdeal k g, IsCompl (center k g) s ∧ HasTrivialRadical k s :=
  ⟨fun h => ⟨h.1, derivedSeries k g 1, h.isCompl_center_derivedSeries,
    h.hasTrivialRadical_derivedSeries⟩,
   fun ⟨hf, s, hc, hs⟩ => haveI := hf; haveI := hs; isReductive_of_isCompl_center s hc⟩

/-- The summand complementary to the centre is the derived algebra: it is determined by the Lie
algebra. -/
theorem IsReductive.eq_derivedSeries_of_isCompl_center (h : IsReductive k g) (s : LieIdeal k g)
    (hc : IsCompl (center k g) s) : s = derivedSeries k g 1 := by
  have hd := h.isCompl_center_derivedSeries
  have hle : derivedSeries k g 1 ≤ s := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      LieSubmodule.lie_le_iff]
    intro x _ y _
    obtain ⟨c, hc1, v, hv1, rfl⟩ := (LieSubmodule.mem_sup _ _ y).1
      (hc.sup_eq_top ▸ LieSubmodule.mem_top y)
    rw [lie_add, (LieModule.mem_maxTrivSubmodule k g g c).1 hc1 x, zero_add]
    exact s.lie_mem hv1
  refine le_antisymm (fun x hx => ?_) hle
  obtain ⟨c, hc1, v, hv1, rfl⟩ := (LieSubmodule.mem_sup _ _ x).1
    (hd.sup_eq_top ▸ LieSubmodule.mem_top x)
  have h1 : c ∈ center k g ⊓ s := by
    refine ⟨hc1, ?_⟩
    have h2 := sub_mem hx (hle hv1)
    rwa [add_sub_cancel_right] at h2
  rw [hc.inf_eq_bot, LieSubmodule.mem_bot] at h1
  rw [h1, zero_add]
  exact hv1

end Decomposition

/-! ### Invariant forms without isotropic vectors, and the Lie algebra `u(n)` -/

section Anisotropic

variable {k : Type*} [Field k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- For an invariant bilinear form that vanishes on no pair `(x, x)` with `x ≠ 0`, an ideal
whose brackets are central is abelian. -/
theorem lie_self_eq_bot_of_anisotropic (B : LinearMap.BilinForm k g)
    (hB : ∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆) (h0 : ∀ x : g, B x x = 0 → x = 0)
    (I : LieIdeal k g) (hI : ⁅I, I⁆ ≤ center k g) : ⁅I, I⁆ = ⊥ := by
  rw [LieSubmodule.lie_eq_bot_iff]
  intro u hu v hv
  have hc : ⁅u, v⁆ ∈ center k g := hI (LieSubmodule.lie_mem_lie hu hv)
  refine h0 _ ?_
  rw [hB, (LieModule.mem_maxTrivSubmodule k g g _).1 hc v, map_zero]

/-- For such a form, an abelian ideal is central. -/
theorem le_center_of_anisotropic (B : LinearMap.BilinForm k g)
    (hB : ∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆) (h0 : ∀ x : g, B x x = 0 → x = 0)
    (I : LieIdeal k g) (hI : ⁅I, I⁆ = ⊥) : I ≤ center k g := by
  intro x hx
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  refine h0 _ ?_
  have h1 : ⁅x, ⁅y, x⁆⁆ = 0 :=
    ((LieSubmodule.lie_eq_bot_iff (N := I) (I := I)).1 hI) x hx ⁅y, x⁆ (lie_mem_right k g I y x hx)
  rw [hB, h1, map_zero]

/-- For such a form, an ideal whose derived series reaches zero is central. -/
theorem le_center_of_derivedSeriesOfIdeal_eq_bot (B : LinearMap.BilinForm k g)
    (hB : ∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆) (h0 : ∀ x : g, B x x = 0 → x = 0) (n : ℕ) :
    ∀ I : LieIdeal k g, derivedSeriesOfIdeal k g n I = ⊥ → I ≤ center k g := by
  induction n with
  | zero =>
    intro I hI
    rw [derivedSeriesOfIdeal_zero] at hI
    rw [hI]
    exact bot_le
  | succ n ih =>
    intro I hI
    have h1 : derivedSeriesOfIdeal k g n ⁅I, I⁆ = ⊥ := by
      have h2 := derivedSeriesOfIdeal_add (R := k) I n 1
      rw [derivedSeriesOfIdeal_succ k g I 0, derivedSeriesOfIdeal_zero] at h2
      rw [← h2]
      exact hI
    exact le_center_of_anisotropic B hB h0 I
      (lie_self_eq_bot_of_anisotropic B hB h0 I (ih _ h1))

/-- A Lie algebra of finite dimension with an invariant bilinear form `B` such that `B x x = 0`
only for `x = 0` is reductive: this is the case of the Lie algebras of compact groups. -/
theorem isReductive_of_anisotropic [CharZero k] [Module.Finite k g] (B : LinearMap.BilinForm k g)
    (hB : ∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆) (h0 : ∀ x : g, B x x = 0 → x = 0) :
    IsReductive k g := by
  refine isReductive_iff_radical_le_center.2 ⟨inferInstance, sSup_le fun I hI => ?_⟩
  obtain ⟨n, hn⟩ := (isSolvable_iff k I).1 hI
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hn
  exact le_center_of_derivedSeriesOfIdeal_eq_bot B hB h0 n I hn

end Anisotropic

section Unitary

open Matrix

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The real Lie algebra `u(n)` of skew-Hermitian complex matrices. -/
def unitaryLieAlgebra : LieSubalgebra ℝ (Matrix n n ℂ) where
  carrier := {x | xᴴ = -x}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [conjTranspose_add, hx, hy, neg_add]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [conjTranspose_zero, neg_zero]
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [conjTranspose_smul, hx, star_trivial, smul_neg]
  lie_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hx, hy]
    noncomm_ring

theorem mem_unitaryLieAlgebra_iff (x : Matrix n n ℂ) : x ∈ unitaryLieAlgebra n ↔ xᴴ = -x :=
  Iff.rfl

/-- The real bilinear form `(x, y) ↦ Re tr(x yᴴ)` on `u(n)`, which is `-Re tr(x y)`. -/
noncomputable def unitaryForm : LinearMap.BilinForm ℝ (unitaryLieAlgebra n) :=
  LinearMap.mk₂ ℝ (fun x y => (Matrix.trace (x.1 * y.1ᴴ)).re)
    (fun x x' y => by
      change (Matrix.trace ((x.1 + x'.1) * y.1ᴴ)).re = _
      rw [add_mul, trace_add, Complex.add_re])
    (fun c x y => by
      change (Matrix.trace ((c • x.1) * y.1ᴴ)).re = _
      rw [smul_mul_assoc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul])
    (fun x y y' => by
      change (Matrix.trace (x.1 * (y.1 + y'.1)ᴴ)).re = _
      rw [conjTranspose_add, mul_add, trace_add, Complex.add_re])
    (fun c x y => by
      change (Matrix.trace (x.1 * (c • y.1)ᴴ)).re = _
      rw [conjTranspose_smul, star_trivial, mul_smul_comm, trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul, smul_eq_mul])

theorem unitaryForm_apply (x y : unitaryLieAlgebra n) :
    unitaryForm n x y = (Matrix.trace (x.1 * y.1ᴴ)).re :=
  rfl

/-- The form is invariant. -/
theorem unitaryForm_lie (x y z : unitaryLieAlgebra n) :
    unitaryForm n ⁅x, y⁆ z = unitaryForm n x ⁅y, z⁆ := by
  have hy : y.1ᴴ = -y.1 := y.2
  rw [unitaryForm_apply, unitaryForm_apply]
  change (Matrix.trace ((x.1 * y.1 - y.1 * x.1) * z.1ᴴ)).re =
    (Matrix.trace (x.1 * (y.1 * z.1 - z.1 * y.1)ᴴ)).re
  have h1 : Matrix.trace ((x.1 * y.1 - y.1 * x.1) * z.1ᴴ) =
      Matrix.trace (x.1 * (y.1 * z.1ᴴ)) - Matrix.trace (x.1 * (z.1ᴴ * y.1)) := by
    rw [sub_mul, trace_sub, mul_assoc, mul_assoc, trace_mul_comm y.1, mul_assoc]
  have h2 : Matrix.trace (x.1 * (y.1 * z.1 - z.1 * y.1)ᴴ) =
      Matrix.trace (x.1 * (y.1 * z.1ᴴ)) - Matrix.trace (x.1 * (z.1ᴴ * y.1)) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hy, mul_sub, trace_sub, mul_neg,
      neg_mul, mul_neg, mul_neg, trace_neg, trace_neg]
    ring
  rw [h1, h2]

/-- `Re tr(x xᴴ)` is the sum of the squares of the absolute values of the entries of `x`. -/
theorem unitaryForm_self (x : unitaryLieAlgebra n) :
    unitaryForm n x x = ∑ i, ∑ j, Complex.normSq (x.1 i j) := by
  rw [unitaryForm_apply, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- The form vanishes on no pair `(x, x)` with `x ≠ 0`. -/
theorem eq_zero_of_unitaryForm_self_eq_zero (x : unitaryLieAlgebra n)
    (h : unitaryForm n x x = 0) : x = 0 := by
  rw [unitaryForm_self] at h
  apply Subtype.ext
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (x.1 i j))).1 h i
    (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (x.1 i j))).1 h1 j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.1 h2

/-- The Lie algebra `u(n)` is reductive. -/
theorem isReductive_unitaryLieAlgebra : IsReductive ℝ (unitaryLieAlgebra n) :=
  isReductive_of_anisotropic (unitaryForm n) (unitaryForm_lie n)
    (eq_zero_of_unitaryForm_self_eq_zero n)

/-- The matrix `i`, as an element of `u(n)`. -/
def unitaryLieAlgebraI : unitaryLieAlgebra n :=
  ⟨Complex.I • (1 : Matrix n n ℂ), by
    rw [mem_unitaryLieAlgebra_iff, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_I, neg_smul]⟩

/-- The matrix `i` is central in `u(n)`. -/
theorem unitaryLieAlgebraI_mem_center : unitaryLieAlgebraI n ∈ center ℝ (unitaryLieAlgebra n) := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  apply Subtype.ext
  change y.1 * (Complex.I • (1 : Matrix n n ℂ)) - (Complex.I • (1 : Matrix n n ℂ)) * y.1 = 0
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]

/-- The Lie algebra `u(n)` with `n ≥ 1` is reductive and not semisimple: the matrix `i` spans a
solvable ideal. -/
theorem isReductive_unitaryLieAlgebra_and_not_hasTrivialRadical [Nonempty n] :
    IsReductive ℝ (unitaryLieAlgebra n) ∧ ¬ HasTrivialRadical ℝ (unitaryLieAlgebra n) := by
  refine ⟨isReductive_unitaryLieAlgebra n, fun h => ?_⟩
  have h1 : unitaryLieAlgebraI n ∈ radical ℝ (unitaryLieAlgebra n) :=
    center_le_radical ℝ _ (unitaryLieAlgebraI_mem_center n)
  rw [h.radical_eq_bot, LieSubmodule.mem_bot] at h1
  obtain ⟨i⟩ := ‹Nonempty n›
  have h2 := congrFun (congrFun (congrArg Subtype.val h1) i) i
  change (Complex.I • (1 : Matrix n n ℂ)) i i = 0 at h2
  rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
  exact Complex.I_ne_zero h2

end Unitary

/-! ### Upper triangular matrices -/

section UpperTriangular

variable (K : Type*) [Field K]

/-- The Lie algebra of upper triangular `2 × 2` matrices. -/
def upperTriangularTwo : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {x | x 1 0 = 0}
  add_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Matrix.add_apply, hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Matrix.smul_apply, hx, smul_zero]
  lie_mem' := fun {x y} hx hy => by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, hx, hy]
    ring

theorem mem_upperTriangularTwo_iff (x : Matrix (Fin 2) (Fin 2) K) :
    x ∈ upperTriangularTwo K ↔ x 1 0 = 0 :=
  Iff.rfl

/-- The matrix unit `E₁₂`, as an upper triangular matrix. -/
def upperTriangularTwoE : upperTriangularTwo K :=
  ⟨Matrix.single 0 1 1, by simp [mem_upperTriangularTwo_iff]⟩

/-- The matrix unit `E₁₁`, as an upper triangular matrix. -/
def upperTriangularTwoH : upperTriangularTwo K :=
  ⟨Matrix.single 0 0 1, by simp [mem_upperTriangularTwo_iff]⟩

/-- The bracket of an upper triangular matrix `y` with `E₁₂` is `(y₁₁ - y₂₂) E₁₂`. -/
theorem lie_upperTriangularTwoE (y : upperTriangularTwo K) :
    ⁅y, upperTriangularTwoE K⁆ = (y.1 0 0 - y.1 1 1) • upperTriangularTwoE K := by
  apply Subtype.ext
  have hy : y.1 1 0 = 0 := y.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTriangularTwoE, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply, hy]

/-- `[E₁₁, E₁₂] = E₁₂`. -/
theorem lie_upperTriangularTwoH_upperTriangularTwoE :
    ⁅upperTriangularTwoH K, upperTriangularTwoE K⁆ = upperTriangularTwoE K := by
  rw [lie_upperTriangularTwoE]
  simp [upperTriangularTwoH]

theorem upperTriangularTwoE_ne_zero : upperTriangularTwoE K ≠ 0 := fun h => by
  have := congrArg (fun x : upperTriangularTwo K => x.1 0 1) h
  simp [upperTriangularTwoE] at this

/-- The multiples of `E₁₂` are an ideal of the upper triangular matrices that is not central, so
the Lie algebra of upper triangular `2 × 2` matrices is not reductive. -/
theorem not_isReductive_upperTriangularTwo [CharZero K] :
    ¬ IsReductive K (upperTriangularTwo K) :=
  fun h => upperTriangularTwoE_ne_zero K <| by
    rw [← lie_upperTriangularTwoH_upperTriangularTwoE]
    exact h.lie_eq_zero_of_forall_lie_mem_span
      (fun y => by
        rw [lie_upperTriangularTwoE]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)) _

end UpperTriangular

/-! ### Infinite dimension -/

section Polynomials

open Polynomial

/-- In the abelian Lie algebra of polynomials the radical and the centre are everything. -/
theorem radical_polynomial_eq_center : radical ℚ ℚ[X] = center ℚ ℚ[X] := by
  have : IsLieAbelian ℚ[X] := isMulCommutative_iff_isLieAbelian.1 inferInstance
  rw [radical_eq_top_of_isSolvable, eq_comm, ← isLieAbelian_iff_center_eq_top]
  infer_instance

/-- The abelian Lie algebra of polynomials, which has infinite dimension, is not reductive,
although its radical is its centre. -/
theorem not_isReductive_polynomial : ¬ IsReductive ℚ ℚ[X] :=
  fun h => Polynomial.not_finite h.1

end Polynomials

end LieAlgebra
