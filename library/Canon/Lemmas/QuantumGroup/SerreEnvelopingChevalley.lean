/-
The enveloping algebra of a Cartan datum and the Lie algebras with Chevalley generators.
-/
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.Gauge.SerreSpanning
import Canon.Lemmas.Lie.Split.Serre
import Canon.Lemmas.Lie.Split.Weight
import Canon.Lemmas.QuantumGroup.Classical.LieSubalgebra
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# `U(𝔤)` of a Cartan datum is the enveloping algebra of every Lie algebra of that type

For a Cartan datum `C` of finite type and a finite-dimensional complex Lie algebra `𝔤` with
Chevalley generators of that Cartan matrix, the algebra `C.Enveloping` is the universal
enveloping algebra of `𝔤`, generator to generator.

* `QuantumGroup.CartanDatum.Enveloping.exists_algEquiv_universalEnveloping`: the isomorphism.
-/

noncomputable section

namespace QuantumGroup.CartanDatum.Enveloping

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- An iterated commutator is the iterate of the difference of the two multiplications. -/
theorem iterate_commutator {A : Type*} [Ring A] [Algebra ℂ A] (n : ℕ) (x y : A) :
    (fun z => x * z - z * x)^[n] y =
      ((LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) ^ n) y := by
  rw [Module.End.pow_apply]
  rfl

omit [DecidableEq I] in
/-- A power of an iterated commutator that lengthens by one the Serre exponent. -/
theorem iterate_commutator_eq_qSerre {A : Type*} [Ring A] [Algebra ℂ A] {i j : I} (hij : i ≠ j)
    (x y : A) :
    (fun z => x * z - z * x)^[(-C.cartan i j).toNat] (x * y - y * x) =
      qSerre ℂ (1 : ℂˣ) (C.serreExp i j) x y := by
  have h := C.cartan_nonpos i j hij
  rw [Classical.qSerre_one_eq_ad_pow, CartanDatum.serreExp,
    show (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 by omega, pow_succ,
    Module.End.mul_apply, iterate_commutator]
  rfl

/-- The generators of `U(𝔤)` are a Chevalley family. -/
theorem isChevalleyFamily : Classical.IsChevalleyFamily ℂ C (e C) (f C) (h C) where
  h_mul_h i j := (commute_h_h C i j).eq
  h_mul_e i j := by rw [lie_h_e, Int.cast_smul_eq_zsmul]
  h_mul_f i j := by rw [lie_h_f, neg_smul, Int.cast_smul_eq_zsmul]
  e_mul_f i := by rw [lie_e_f, if_pos rfl]
  e_mul_f_of_ne i j hij := sub_eq_zero.1 ((lie_e_f C i j).trans (if_neg hij))
  serre_e i j hij := by
    have hmap : ∀ (n : ℕ) z, ι C ((fun w => ⁅CartanMatrix.serreE C.cartan i, w⁆)^[n] z) =
        (fun w => e C i * w - w * e C i)^[n] (ι C z) := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, ι_lie, ← e_eq]
    rw [← iterate_commutator_eq_qSerre C hij,
      show e C i * e C j - e C j * e C i =
        ι C ⁅CartanMatrix.serreE C.cartan i, CartanMatrix.serreE C.cartan j⁆ from
          (ι_lie C _ _).symm, ← hmap, CartanMatrix.serre_ad_E_pow, map_zero]
  serre_f i j hij := by
    have hmap : ∀ (n : ℕ) z, ι C ((fun w => ⁅CartanMatrix.serreF C.cartan i, w⁆)^[n] z) =
        (fun w => f C i * w - w * f C i)^[n] (ι C z) := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, ι_lie, ← f_eq]
    rw [← iterate_commutator_eq_qSerre C hij,
      show f C i * f C j - f C j * f C i =
        ι C ⁅CartanMatrix.serreF C.cartan i, CartanMatrix.serreF C.cartan j⁆ from
          (ι_lie C _ _).symm, ← hmap, CartanMatrix.serre_ad_F_pow, map_zero]

variable [Fintype I] {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis I H)

/-- **`U(𝔤)` of a Cartan datum.**  For a finite-dimensional complex Lie algebra with Chevalley
generators whose Cartan matrix is that of the Cartan datum of finite type `C`, the algebra
`C.Enveloping` is its universal enveloping algebra, generator to generator. -/
theorem exists_algEquiv_universalEnveloping (hC : C.IsFiniteType)
    (hb : ∀ i j, b.A i j = C.cartan j i) :
    ∃ Φ : C.Enveloping ≃ₐ[ℂ] UniversalEnvelopingAlgebra ℂ g,
      (∀ i, Φ (e C i) = UniversalEnvelopingAlgebra.ι ℂ (b.e i)) ∧
      (∀ i, Φ (f C i) = UniversalEnvelopingAlgebra.ι ℂ (b.f i)) ∧
      ∀ i, Φ (h C i) = UniversalEnvelopingAlgebra.ι ℂ (b.h i) := by
  have fam := b.isChevalleyFamily_comp C hb (UniversalEnvelopingAlgebra.ι ℂ)
  obtain ⟨π, hπH, hπE, hπF⟩ := exists_lift C
    (fun i => UniversalEnvelopingAlgebra.ι ℂ (b.h i))
    (fun i => UniversalEnvelopingAlgebra.ι ℂ (b.e i))
    (fun i => UniversalEnvelopingAlgebra.ι ℂ (b.f i))
    (fun i j => sub_eq_zero.2 (fam.h_mul_h i j))
    (fun i j => by
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, fam.e_mul_f]
      · rw [if_neg hij, fam.e_mul_f_of_ne i j hij, sub_self])
    fam.h_mul_e fam.h_mul_f
    (fun i j => by
      by_cases hij : i = j
      · subst hij
        rw [sub_self]
        exact Function.iterate_fixed (by simp only [mul_zero, zero_mul, sub_self]) _
      · rw [iterate_commutator_eq_qSerre C hij]; exact fam.serre_e i j hij)
    (fun i j => by
      by_cases hij : i = j
      · subst hij
        rw [sub_self]
        exact Function.iterate_fixed (by simp only [mul_zero, zero_mul, sub_self]) _
      · rw [iterate_commutator_eq_qSerre C hij]; exact fam.serre_f i j hij)
  have hrep := isChevalleyFamily C
  have hgen : Algebra.adjoin ℂ (Set.range (e C) ∪ Set.range (f C) ∪ Set.range (h C)) = ⊤ :=
    adjoin_generators C
  obtain ⟨w, hw⟩ := C.exists_isLongestWord_iff.2 hC
  have hfin : FiniteDimensional ℂ hrep.lieSubalgebra :=
    hrep.finiteDimensional_chevalleySpan hgen w hw
  have hli : LinearIndependent ℂ (h C) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    let ρ : C.Enveloping →ₐ[ℂ] Module.End ℂ g :=
      (UniversalEnvelopingAlgebra.lift ℂ (LieAlgebra.ad ℂ g)).comp π
    have hρ : ∀ i, ρ (h C i) = LieAlgebra.ad ℂ g (b.h i) := fun i => by
      rw [AlgHom.comp_apply, hπH]
      exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _
    have h1 : ∑ i, c i • LieAlgebra.ad ℂ g (b.h i) = 0 := by
      have := congrArg ρ hc
      simpa [map_sum, hρ] using this
    have hdet : (b.A.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
      rw [show (b.A.map (Int.cast : ℤ → ℂ)).det = ((b.A.det : ℤ) : ℂ) from
        (RingHom.map_det (Int.castRingHom ℂ) b.A).symm]
      exact Int.cast_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp b.nondegen)
    refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun j => ?_))
    have h3 := congrArg (fun T : Module.End ℂ g => T (b.e j)) h1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LieAlgebra.ad_apply,
      LinearMap.zero_apply] at h3
    rw [Finset.sum_congr rfl fun i _ => show c i • ⁅b.h i, b.e j⁆ =
        ((b.A j i : ℂ) * c i) • b.e j by
      rw [b.lie_h_e j i, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_comm],
      ← Finset.sum_smul] at h3
    simpa [Matrix.mulVec, dotProduct] using (smul_eq_zero.mp h3).resolve_right
      (b.sl2 j).e_ne_zero
  obtain ⟨β, hβ⟩ : ∃ β : LieAlgebra.Basis I _, β = hrep.lieBasis hC hli := ⟨_, rfl⟩
  have hβA : ∀ i j, β.A i j = C.cartan j i := fun i j => by rw [hβ]; rfl
  obtain ⟨θ, hθe, hθf, hθh⟩ := LieAlgebra.Basis.exists_lieEquiv b β C hb hβA hC
  obtain ⟨lam, hlam⟩ : ∃ lam : g →ₗ⁅ℂ⁆ C.Enveloping, ∀ x, lam x = (θ x : C.Enveloping) :=
    ⟨hrep.lieSubalgebra.incl.comp θ.toLieHom, fun x => rfl⟩
  have hE : ∀ i, lam (b.e i) = e C i := fun i => by rw [hlam, hθe, hβ]; rfl
  have hF : ∀ i, lam (b.f i) = f C i := fun i => by rw [hlam, hθf, hβ]; rfl
  have hH : ∀ i, lam (b.h i) = h C i := fun i => by rw [hlam, hθh, hβ]; rfl
  have hL : ∀ x, UniversalEnvelopingAlgebra.lift ℂ lam (UniversalEnvelopingAlgebra.ι ℂ x) =
      lam x := fun x => UniversalEnvelopingAlgebra.lift_ι_apply ℂ lam x
  refine ⟨AlgEquiv.ofAlgHom π (UniversalEnvelopingAlgebra.lift ℂ lam) ?_ ?_, hπE, hπF, hπH⟩
  · refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => ?_)
    have hx : x ∈ LieSubalgebra.lieSpan ℂ g (Set.range b.e ∪ Set.range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top x
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, AlgHom.id_apply, hL]
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [hE, hπE]
      · rw [hF, hπF]
    | zero =>
      rw [hlam, map_zero]
      exact (map_zero π).trans (map_zero (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap).symm
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, map_smul, hx]
    | lie x y _ _ hx hy =>
      rw [LieHom.map_lie, LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul,
        hx, hy]
  · refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hπE, hL, hE]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hπF, hL, hF]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, hπH, hL, hH]

end QuantumGroup.CartanDatum.Enveloping

end
