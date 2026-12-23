/-
Commutative algebra for the unicity theorem of Frohman, Kania-Bartoszynska and Lê: the
Artin–Tate lemma with a noncommutative top ring (Lemma 2.1 of their paper), and characters of
a commutative algebra of finite type over an algebraically closed field: the weak
Nullstellensatz and density of the principal open sets.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-!
# The Artin–Tate lemma and characters of an affine commutative algebra

## The Artin–Tate lemma over a noncommutative ring

Mathlib proves the Artin–Tate lemma `fg_of_fg_of_fg` for a tower `A ⊆ B ⊆ C` of commutative
rings. Here the top ring `C` may be noncommutative, as long as `B` acts on it as an algebra,
that is, centrally. The case of interest is `B = Subalgebra.center A C`.

* `Unicity.fg_top_of_fg_of_fg_of_ring`: the tower form.
* `Unicity.finiteType_center_of_span_eq_top`: a ring of finite type over a Noetherian ring `k`
  which is spanned over its centre by a finite set has a centre of finite type over `k`.

## Characters and the Zariski topology

Let `k` be an algebraically closed field and `Z` a commutative `k`-algebra of finite type.
A *character* is a `k`-algebra homomorphism `Z →ₐ[k] k`.

* `Unicity.algHom_eq_of_ker_eq`: a character is determined by its kernel.
* `Unicity.exists_algHom_ker_eq`: every maximal ideal is the kernel of a character.
* `Unicity.exists_algHom_apply_ne_zero`: in a reduced `Z`, every non-zero element is
  non-zero under some character.
* `Unicity.isOpen_induced_ker_iff`, `Unicity.isOpen_setOf_apply_ne_zero`,
  `Unicity.dense_setOf_apply_ne_zero`: for the topology on the set of characters induced
  from the Zariski topology of the maximal spectrum along `f ↦ ker f`, the open sets are the
  sets `{f | ∃ c ∈ s, f c ≠ 0}`, and `{f | f c ≠ 0}` is dense when `Z` is a domain and
  `c ≠ 0`.
-/

namespace Unicity

section ArtinTate

/-- **Artin–Tate lemma with a noncommutative top ring.** Let `A → B → C` be a tower in which
`A` and `B` are commutative rings, `A` is Noetherian, and `C` is a ring that is a `B`-algebra
(so the image of `B` is central). If `C` is finitely generated as an `A`-algebra and as a
`B`-module, and `B → C` is injective, then `B` is finitely generated as an `A`-algebra. -/
theorem fg_top_of_fg_of_fg_of_ring (A B C : Type*) [CommRing A] [CommRing B] [Ring C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [IsNoetherianRing A]
    (hAC : (⊤ : Subalgebra A C).FG) (hBC : (⊤ : Submodule B C).FG)
    (hBCi : Function.Injective (algebraMap B C)) : (⊤ : Subalgebra A B).FG := by
  obtain ⟨B₀, hAB₀, hB₀C⟩ := exists_subalgebra_of_fg A B C hAC hBC
  have hN : IsNoetherianRing B₀ := isNoetherianRing_of_fg hAB₀
  have hF : Module.Finite B₀ C := ⟨hB₀C⟩
  exact Algebra.fg_trans' (B₀.fg_top.2 hAB₀) (Subalgebra.fg_of_submodule_fg
    (fg_of_injective (IsScalarTower.toAlgHom B₀ B C).toLinearMap hBCi))

/-- **Artin–Tate for the centre.** Let `k` be a commutative Noetherian ring (for instance a
field) and `R` a `k`-algebra of finite type which is spanned, as a module over its centre, by
a finite set `s`. Then the centre of `R` is a `k`-algebra of finite type. -/
theorem finiteType_center_of_span_eq_top (k R : Type*) [CommRing k] [IsNoetherianRing k]
    [Ring R] [Algebra k R] [Algebra.FiniteType k R] (s : Finset R)
    (hs : Submodule.span (Subalgebra.center k R) (s : Set R) = ⊤) :
    Algebra.FiniteType k (Subalgebra.center k R) := by
  let alg : Algebra (Subalgebra.center k R) R :=
    RingHom.toAlgebra' (Subalgebra.center k R).val.toRingHom
      (fun z x => (Subalgebra.mem_center_iff.1 z.2 x).symm)
  have tower : @IsScalarTower k (Subalgebra.center k R) R _ alg.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq k (Subalgebra.center k R) R _ _ _ _ alg _ (fun _ => rfl)
  have hfg : (⊤ : @Submodule (Subalgebra.center k R) R _ _ alg.toModule).FG := by
    exact ⟨s, hs⟩
  exact ⟨@fg_top_of_fg_of_fg_of_ring k (Subalgebra.center k R) R _ _ _ _ alg _ tower _
    Algebra.FiniteType.out hfg Subtype.val_injective⟩

end ArtinTate

section Characters

variable {k Z : Type*} [Field k] [CommRing Z] [Algebra k Z]

/-- Every element differs from a scalar by an element of the kernel of a character. -/
theorem sub_algebraMap_mem_ker (f : Z →ₐ[k] k) (z : Z) :
    z - algebraMap k Z (f z) ∈ RingHom.ker f := by
  simp [RingHom.mem_ker]

/-- Two characters with the same kernel are equal. -/
theorem algHom_eq_of_ker_eq {f g : Z →ₐ[k] k} (h : RingHom.ker f = RingHom.ker g) :
    f = g := by
  ext z
  have hz : z - algebraMap k Z (f z) ∈ RingHom.ker g := h ▸ sub_algebraMap_mem_ker f z
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hz
  simpa using hz.symm

/-- **Weak Nullstellensatz.** Over an algebraically closed field `k`, every maximal ideal of
a commutative `k`-algebra of finite type is the kernel of a character. -/
theorem exists_algHom_ker_eq [IsAlgClosed k] [Algebra.FiniteType k Z] (m : Ideal Z)
    [hm : m.IsMaximal] : ∃ f : Z →ₐ[k] k, RingHom.ker f = m := by
  let _ : Field (Z ⧸ m) := Ideal.Quotient.field m
  have _ : Algebra.FiniteType k (Z ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have _ : Module.Finite k (Z ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (Z ⧸ m)
  have hbij : Function.Bijective (algebraMap k (Z ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] (Z ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId k (Z ⧸ m)) hbij
  refine ⟨(e.symm : (Z ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext z
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- **Nullstellensatz for elements.** Over an algebraically closed field `k`, a non-zero
element of a reduced commutative `k`-algebra of finite type has a non-zero value under some
character. -/
theorem exists_algHom_apply_ne_zero [IsAlgClosed k] [Algebra.FiniteType k Z] [IsReduced Z]
    {c : Z} (hc : c ≠ 0) : ∃ f : Z →ₐ[k] k, f c ≠ 0 := by
  have hJ : IsJacobsonRing Z := isJacobsonRing_of_finiteType (A := k)
  have hjac : (⊥ : Ideal Z).jacobson = ⊥ := hJ.out Ideal.isRadical_bot
  have hc' : c ∉ (⊥ : Ideal Z).jacobson := by
    rw [hjac]
    simpa using hc
  rw [Ideal.jacobson, Submodule.mem_sInf] at hc'
  push Not at hc'
  obtain ⟨m, ⟨-, hm⟩, hcm⟩ := hc'
  obtain ⟨f, hf⟩ := exists_algHom_ker_eq (k := k) m
  refine ⟨f, fun h => hcm ?_⟩
  rw [← hf]
  exact h

section Topology

variable (η : (Z →ₐ[k] k) → MaximalSpectrum Z)

/-- A set of characters is open for the topology induced from the Zariski topology of the
maximal spectrum along a map `η` with `η f = ker f` exactly when it is the non-vanishing
locus `{f | ∃ c ∈ s, f c ≠ 0}` of some set `s` of elements. -/
theorem isOpen_induced_ker_iff (hη : ∀ f, (η f).asIdeal = RingHom.ker f)
    (V : Set (Z →ₐ[k] k)) :
    @IsOpen _ (TopologicalSpace.induced η inferInstance) V ↔
      ∃ s : Set Z, V = {f | ∃ c ∈ s, f c ≠ 0} := by
  rw [_root_.isOpen_induced_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩
    rw [_root_.isOpen_induced_iff] at hU
    obtain ⟨W, hW, rfl⟩ := hU
    obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff W).1 hW
    refine ⟨s, ?_⟩
    ext f
    have : (MaximalSpectrum.toPrimeSpectrum (η f) ∈ W) ↔
        MaximalSpectrum.toPrimeSpectrum (η f) ∉ PrimeSpectrum.zeroLocus s := by
      rw [← hs]; simp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, this, PrimeSpectrum.mem_zeroLocus,
      Set.not_subset]
    simp [MaximalSpectrum.toPrimeSpectrum, hη, RingHom.mem_ker]
  · rintro ⟨s, rfl⟩
    refine ⟨MaximalSpectrum.toPrimeSpectrum ⁻¹' (PrimeSpectrum.zeroLocus s)ᶜ,
      (PrimeSpectrum.isClosed_zeroLocus s).isOpen_compl.preimage
        MaximalSpectrum.toPrimeSpectrum_continuous, ?_⟩
    ext f
    simp only [Set.mem_preimage, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus,
      Set.not_subset, Set.mem_ofPred_eq]
    simp [MaximalSpectrum.toPrimeSpectrum, hη, RingHom.mem_ker]

/-- The non-vanishing locus `V_c = {f | f c ≠ 0}` of an element is open for the topology
induced from the maximal spectrum along `f ↦ ker f`. -/
theorem isOpen_setOf_apply_ne_zero (hη : ∀ f, (η f).asIdeal = RingHom.ker f) (c : Z) :
    @IsOpen _ (TopologicalSpace.induced η inferInstance) {f : Z →ₐ[k] k | f c ≠ 0} :=
  (isOpen_induced_ker_iff η hη _).2 ⟨{c}, by simp⟩

/-- **Density of principal open sets.** Let `Z` be a commutative domain of finite type over
an algebraically closed field `k` and `c ≠ 0` in `Z`. Then `V_c = {f | f c ≠ 0}` is dense in
the set of characters, for the topology induced from the maximal spectrum along
`f ↦ ker f`. -/
theorem dense_setOf_apply_ne_zero [IsAlgClosed k] [Algebra.FiniteType k Z] [IsDomain Z]
    (hη : ∀ f, (η f).asIdeal = RingHom.ker f) {c : Z} (hc : c ≠ 0) :
    @Dense _ (TopologicalSpace.induced η inferInstance) {f : Z →ₐ[k] k | f c ≠ 0} := by
  let _ : TopologicalSpace (Z →ₐ[k] k) := TopologicalSpace.induced η inferInstance
  rw [dense_iff_inter_open]
  rintro U hU ⟨g, hg⟩
  obtain ⟨s, rfl⟩ := (isOpen_induced_ker_iff η hη U).1 hU
  obtain ⟨d, hds, hgd⟩ := hg
  have hd : d ≠ 0 := fun h => hgd (by simp [h])
  obtain ⟨f, hf⟩ := exists_algHom_apply_ne_zero (k := k) (mul_ne_zero hc hd)
  rw [map_mul] at hf
  exact ⟨f, ⟨d, hds, right_ne_zero_of_mul hf⟩, left_ne_zero_of_mul hf⟩

end Topology

end Characters

end Unicity
