/-
The classical limit of the h-adic quantized enveloping algebra is the enveloping algebra.
-/
import Canon.Lemmas.Hadic.Rigidity
import Canon.Lemmas.Lie.Split.Serre
import Canon.Lemmas.Lie.Split.Weight
import Canon.Lemmas.QuantumGroup.Classical.LieSubalgebra
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseAlgebra
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLift
import Canon.Lemmas.QuantumGroup.HadicPBW.TorsionFree

/-!
# The classical limit of `U_h(𝔤)` is `U(𝔤)`

Let `𝔤` be a finite-dimensional Lie algebra over a field `K` of characteristic zero with
Chevalley generators `h i`, `e i`, `f i` whose matrix is that of a Cartan datum `C` of finite
type with a longest reduced word.  Then the quotient of `U_h(𝔤)` by the multiples of `h` is the
enveloping algebra of `𝔤`, by an isomorphism that carries the classes of `E i`, `F i`, `H i` to
`e i`, `f i`, `h i` (`QuantumGroup.UhB.exists_algEquiv_enveloping_modH`); equivalently there is a
surjective homomorphism of `K`-algebras from `U_h(𝔤)` to `U(𝔤)` with these values on the
generators whose kernel is `h U_h(𝔤)` (`QuantumGroup.UhB.exists_algHom_enveloping`).

The proof runs as follows.  The Serre relations hold in `𝔤`
(`LieAlgebra.Basis.isChevalleyFamily_comp`), so the universal property of the quotient gives a
homomorphism to `U(𝔤)` (`QuantumGroup.UhB.exists_algHom_modH`).  Its composite with the adjoint
representation shows that the classes of the `H i` are linearly independent, so the classes of
the generators are Chevalley generators of the finite-dimensional Lie algebra that they span
with their brackets (`Classical.IsChevalleyFamily.lieBasis`).  By the uniqueness of the Lie
algebra with Chevalley generators of a given finite type (`LieAlgebra.Basis.exists_lieEquiv`)
this Lie algebra is `𝔤`, which gives a homomorphism from `U(𝔤)` to the quotient.  The two
homomorphisms are inverse to each other on generators.

With the absence of `h`-torsion (`QuantumGroup.UhB.eq_zero_of_X_smul_eq_zero`) and the rigidity of
the enveloping algebra of a Lie algebra with nondegenerate Killing form
(`Hadic.Rigidity.exists_algEquiv_formalSeries_of_isKilling`), this makes `U_h(𝔤)` isomorphic to
the algebra `U(𝔤)[[h]]` of formal series (`QuantumGroup.UhB.exists_algEquiv_formalSeries`).
-/

open PowerSeries

attribute [local instance] LieRing.ofAssociativeRing

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] [Fintype I] (K : Type*) [Field K] [CharZero K]
  [Algebra ℚ K] (C : CartanDatum I) (t : K⟦X⟧) {g : Type*} [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥)

omit [DecidableEq I] in
/-- The classes modulo `h` of the `H i` are linearly independent: their images under the
homomorphism to the endomorphisms of `𝔤` are the `ad (h i)`, whose values on the `e j` are
given by the nondegenerate matrix of the Chevalley generators. -/
theorem linearIndependent_toModH_H (hb : ∀ i j, b.A i j = C.cartan j i) :
    LinearIndependent K fun i => toModH K C t (H K C t i) := by
  classical
  obtain ⟨ρ, -, -, hρ⟩ := exists_algHom_modH K C t
    (b.isChevalleyFamily_comp C hb (LieAlgebra.ad K g))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : ∑ i, c i • LieAlgebra.ad K g (b.h i) = 0 := by
    have := congrArg ρ hc
    simpa [map_sum, hρ] using this
  have hdet : (b.A.map (Int.cast : ℤ → K)).det ≠ 0 := by
    have h2 : (b.A.map (Int.cast : ℤ → K)).det = ((b.A.det : ℤ) : K) :=
      (RingHom.map_det (Int.castRingHom K) b.A).symm
    rw [h2]
    exact Int.cast_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp b.nondegen)
  have hMv : (b.A.map (Int.cast : ℤ → K)).mulVec c = 0 := by
    funext j
    have h3 := congrArg (fun T : Module.End K g => T (b.e j)) h1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LieAlgebra.ad_apply,
      LinearMap.zero_apply] at h3
    have h4 : ∑ i, c i • ⁅b.h i, b.e j⁆ = (∑ i, (b.A j i : K) * c i) • b.e j := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [b.lie_h_e j i, ← Int.cast_smul_eq_zsmul K, smul_smul, mul_comm]
    rw [h4] at h3
    have h5 := (smul_eq_zero.mp h3).resolve_right (b.sl2 j).e_ne_zero
    simpa [Matrix.mulVec, dotProduct] using h5
  have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hMv
  exact fun i => congrFun hc0 i

/-- **The classical limit of `U_h(𝔤)`.**  For a finite-dimensional Lie algebra `𝔤` over a field
of characteristic zero with Chevalley generators of the matrix of a Cartan datum `C` of finite
type with a longest reduced word, the enveloping algebra of `𝔤` is isomorphic to the quotient of
`U_h(𝔤)` by the multiples of `h`, by an isomorphism that carries `e i`, `f i`, `h i` to the
classes of `E i`, `F i`, `H i`. -/
theorem exists_algEquiv_enveloping_modH (hC : C.IsFiniteType) (w : List I)
    (hw : C.IsLongestWord w) (hb : ∀ i j, b.A i j = C.cartan j i) :
    ∃ φ : UniversalEnvelopingAlgebra K g ≃ₐ[K] ModH K C t,
      (∀ i, φ (UniversalEnvelopingAlgebra.ι K (b.e i)) = toModH K C t (E K C t i)) ∧
      (∀ i, φ (UniversalEnvelopingAlgebra.ι K (b.f i)) = toModH K C t (F K C t i)) ∧
      ∀ i, φ (UniversalEnvelopingAlgebra.ι K (b.h i)) = toModH K C t (H K C t i) := by
  -- the homomorphism to the enveloping algebra
  obtain ⟨π, hπE, hπF, hπH⟩ := exists_algHom_modH K C t
    (b.isChevalleyFamily_comp C hb (UniversalEnvelopingAlgebra.ι K))
  -- the Lie algebra spanned by the classes of the generators and their brackets
  have hrep := isChevalleyFamily_toModH (k := K) (C := C) (t := t)
  have hgen := adjoin_toModH_eq_top (k := K) (C := C) (t := t)
  have hfin : FiniteDimensional K hrep.lieSubalgebra :=
    hrep.finiteDimensional_chevalleySpan hgen w hw
  obtain ⟨β, hβ⟩ : ∃ β : LieAlgebra.Basis I _,
      β = hrep.lieBasis hC (linearIndependent_toModH_H K C t b hb) := ⟨_, rfl⟩
  have hβA : ∀ i j, β.A i j = C.cartan j i := fun i j => by
    rw [hβ]
    rfl
  obtain ⟨θ, hθe, hθf, hθh⟩ := LieAlgebra.Basis.exists_lieEquiv b β C hb hβA hC
  -- the homomorphism from the enveloping algebra
  obtain ⟨lam, hlam⟩ : ∃ lam : g →ₗ⁅K⁆ ModH K C t, ∀ x, lam x = (θ x : ModH K C t) :=
    ⟨hrep.lieSubalgebra.incl.comp θ.toLieHom, fun x => rfl⟩
  have hlamE : ∀ i, lam (b.e i) = toModH K C t (E K C t i) := fun i => by
    rw [hlam, hθe, hβ]
    rfl
  have hlamF : ∀ i, lam (b.f i) = toModH K C t (F K C t i) := fun i => by
    rw [hlam, hθf, hβ]
    rfl
  have hlamH : ∀ i, lam (b.h i) = toModH K C t (H K C t i) := fun i => by
    rw [hlam, hθh, hβ]
    rfl
  have hL : ∀ x, UniversalEnvelopingAlgebra.lift K lam (UniversalEnvelopingAlgebra.ι K x) =
      lam x := fun x => UniversalEnvelopingAlgebra.lift_ι_apply K lam x
  -- the two composites
  have h1 : (UniversalEnvelopingAlgebra.lift K lam).comp π = AlgHom.id K (ModH K C t) := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hπE, hL, hlamE]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hπF, hL, hlamF]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hπH, hL, hlamH]
  have h2 : π.comp (UniversalEnvelopingAlgebra.lift K lam) =
      AlgHom.id K (UniversalEnvelopingAlgebra K g) := by
    refine UniversalEnvelopingAlgebra.hom_ext K (LieHom.ext fun x => ?_)
    have hx : x ∈ LieSubalgebra.lieSpan K g (Set.range b.e ∪ Set.range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top x
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, AlgHom.id_apply, hL]
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [hlamE, hπE]
      · rw [hlamF, hπF]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, map_smul, hx]
    | lie x y _ _ hx hy =>
      rw [LieHom.map_lie, LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul,
        hx, hy]
  refine ⟨AlgEquiv.ofAlgHom (UniversalEnvelopingAlgebra.lift K lam) π h1 h2, fun i => ?_,
    fun i => ?_, fun i => ?_⟩
  · exact (hL _).trans (hlamE i)
  · exact (hL _).trans (hlamF i)
  · exact (hL _).trans (hlamH i)

/-- **The classical limit of `U_h(𝔤)`, as a quotient map.**  For a finite-dimensional Lie
algebra `𝔤` over a field of characteristic zero with Chevalley generators of the matrix of a
Cartan datum `C` of finite type with a longest reduced word, there is a surjective homomorphism
of `K`-algebras from `U_h(𝔤)` to the enveloping algebra of `𝔤` that carries `E i`, `F i`, `H i`
to `e i`, `f i`, `h i` and whose kernel consists of the multiples of `h`. -/
theorem exists_algHom_enveloping (hC : C.IsFiniteType) (w : List I) (hw : C.IsLongestWord w)
    (hb : ∀ i j, b.A i j = C.cartan j i) :
    ∃ π : UhB K C t →ₐ[K] UniversalEnvelopingAlgebra K g,
      (∀ i, π (E K C t i) = UniversalEnvelopingAlgebra.ι K (b.e i)) ∧
      (∀ i, π (F K C t i) = UniversalEnvelopingAlgebra.ι K (b.f i)) ∧
      (∀ i, π (H K C t i) = UniversalEnvelopingAlgebra.ι K (b.h i)) ∧
      Function.Surjective π ∧ ∀ u, π u = 0 ↔ ∃ v, u = (X : K⟦X⟧) • v := by
  obtain ⟨φ, hφE, hφF, hφH⟩ := exists_algEquiv_enveloping_modH K C t b hC w hw hb
  have hcomm : ∀ c : K, φ.symm (toModH K C t (algebraMap K (UhB K C t) c)) =
      algebraMap K (UniversalEnvelopingAlgebra K g) c := by
    intro c
    have h1 : toModH K C t (algebraMap K (UhB K C t) c) = algebraMap K (ModH K C t) c := by
      change toModH K C t (algebraMap K⟦X⟧ (UhB K C t) (PowerSeries.C c)) = _
      rw [toModH_algebraMap, constantCoeff_C]
    rw [h1, AlgEquiv.commutes]
  refine ⟨{ ((φ.symm : ModH K C t →ₐ[K] UniversalEnvelopingAlgebra K g) : ModH K C t →+*
      UniversalEnvelopingAlgebra K g).comp (toModH K C t : UhB K C t →+* ModH K C t) with
      commutes' := hcomm }, fun i => ?_, fun i => ?_, fun i => ?_, ?_, fun u => ?_⟩
  · exact (AlgEquiv.symm_apply_eq φ).mpr (hφE i).symm
  · exact (AlgEquiv.symm_apply_eq φ).mpr (hφF i).symm
  · exact (AlgEquiv.symm_apply_eq φ).mpr (hφH i).symm
  · exact φ.symm.surjective.comp toModH_surjective
  · change φ.symm (toModH K C t u) = 0 ↔ _
    rw [map_eq_zero_iff _ φ.symm.injective, ← map_zero (toModH K C t), toModH_eq_iff]
    simp only [sub_zero]

/-- **`U_h(𝔤)` is `U(𝔤)[[h]]` as an algebra.**  For a finite-dimensional Lie algebra `𝔤` over a
field of characteristic zero with Chevalley generators of the matrix of a Cartan datum `C` of
finite type with a longest reduced word, and a parameter `t` with nonzero constant term, the
algebra `U_h(𝔤)` is isomorphic over `K⟦X⟧` to the algebra of formal series over the enveloping
algebra of `𝔤`, by an isomorphism under which `E i`, `F i`, `H i` have the constant terms
`e i`, `f i`, `h i`. -/
theorem exists_algEquiv_formalSeries (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (w : List I) (hw : C.IsLongestWord w) (hb : ∀ i j, b.A i j = C.cartan j i) :
    ∃ ψ : UhB K C t ≃ₐ[K⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra K g),
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (E K C t i))) =
        UniversalEnvelopingAlgebra.ι K (b.e i)) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (F K C t i))) =
        UniversalEnvelopingAlgebra.ι K (b.f i)) ∧
      ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (H K C t i))) =
        UniversalEnvelopingAlgebra.ι K (b.h i) := by
  obtain ⟨π, hπE, hπF, hπH, hπ, hker⟩ := exists_algHom_enveloping K C t b hC w hw hb
  have : LieAlgebra.IsKilling K g := b.isKilling C hb hC
  obtain ⟨ψ, hψ⟩ := Hadic.Rigidity.exists_algEquiv_formalSeries_of_isKilling π hπ hker
    fun u hu => eq_zero_of_X_smul_eq_zero K C t hC ht w hw hu
  exact ⟨ψ, fun i => (hψ _).trans (hπE i), fun i => (hψ _).trans (hπF i),
    fun i => (hψ _).trans (hπH i)⟩

end UhB

end QuantumGroup
