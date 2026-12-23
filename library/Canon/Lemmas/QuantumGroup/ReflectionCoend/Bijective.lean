/-
The reflection equation algebra and the algebra of a loop family of Rep_q(GL_N).
-/
import Canon.Lemmas.QuantumGroup.ReflectionCoend.CoendRank
import Canon.Lemmas.QuantumGroup.ReflectionCoend.FunctionsMap
import Canon.Lemmas.QuantumGroup.ReflectionCoend.Generators
import Canon.Lemmas.QuantumGroup.ReflectionCoend.LoopEntries
import Canon.Lemmas.QuantumGroup.ReflectionCoend.Ranks
import Canon.Lemmas.QuantumGroup.ReflectionCoend.ReverseFamily
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalDomain

/-!
# The reflection equation algebra is the coend algebra of `Rep_q(GL_N)`

Let `X` be a universal loop family of `Rep_q(GL_N)` with entries in an algebra `L`, at a root of
unity of odd order `ℓ > 1`.  Its matrix on the vector representation gives a map from the reflection
equation algebra to `L`.  The map is onto, as the monodromy of the vector representation generates
the small quantum group.  It is injective, as the reflection equation algebra is spanned over the
functions on `GL_N` by `ℓ ^ (N ^ 2)` elements and `L` has as many independent ones.

* `QuantumGroup.ReflectionCoend.bijective_of_isLoopFamily`: the map is bijective.
-/

open CategoryTheory MonoidalCategory TensorProduct ChainFactorization FurtherNotions.ModuliAlgebra
open ChainFactorization.IsFrobeniusMap (pullFree)
open QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius ShortProofs.CharacterVariety.Model
open FurtherTheorems.PuncturedSurface Module.GeneralLinearBasis StatementNotions StatementNotions.SmallHopf
open ShortProofs

noncomputable section

namespace QuantumGroup.ReflectionCoend

/-- A surjection is injective if its source is spanned by as many elements as its target has
independent ones. -/
theorem injective_of_forall_exists_sum {Z A L ι : Type*} [CommRing Z] [IsDomain Z] [Ring A]
    [Ring L] [Fintype ι] (i : Z →+* A) (p : A →+* L) (hp : Function.Surjective p) {m : ι → A}
    (hm : ∀ x, ∃ f : ι → Z, x = ∑ j, i (f j) * m j) {b : ι → L}
    (hb : ∀ f : ι → Z, ∑ j, p (i (f j)) * b j = 0 → f = 0) : Function.Injective p := by
  classical
  choose a ha using fun j => hp (b j)
  choose C hC using fun j => hm (a j)
  have hsum (f : ι → Z) :
      ∑ j, p (i (f j)) * b j = p (∑ k, i (Matrix.vecMul f (.of C) k) * m k) := by
    simp only [← ha, ← map_mul, ← map_sum]
    congr 1
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hC j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  have hdet : (Matrix.of C).det ≠ 0 := fun h => by
    obtain ⟨f, hf0, hf⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    exact hf0 (hb f (by rw [hsum, hf]; simp))
  refine (injective_iff_map_eq_zero p).2 fun x hx => ?_
  obtain ⟨f, rfl⟩ := hm x
  have h := hb (Matrix.vecMul f (Matrix.of C).adjugate) (by
    rw [hsum, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
    rw [hx, mul_zero])
  have h1 : (Matrix.of C).det • f = 0 := by
    rw [← Matrix.vecMul_one f, ← Matrix.vecMul_smul, ← Matrix.adjugate_mul, ← Matrix.vecMul_vecMul,
      h, Matrix.zero_vecMul]
  have h2 : f = 0 := (smul_eq_zero.1 h1).resolve_left hdet
  simp [h2]

variable {N : ℕ} {q : ℂˣ} {L : Type*} [Ring L] [Algebra ℂ L]
  {X : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] L}

/-- The space of entries is spanned by the entries in a basis. -/
theorem entrySpan_le_of_entryMatrix {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℂ M] (b : Module.Basis ι ℂ M) {Y : Module.End ℂ M ⊗[ℂ] L} {S : Submodule ℂ L}
    (hS : ∀ i j, FurtherNotions.ModuliAlgebra.entryMatrix b Y i j ∈ S) : entrySpan Y ≤ S := by
  rintro _ ⟨ξ, rfl⟩
  have h (Y : Module.End ℂ M ⊗[ℂ] L) : entriesOf Y ξ =
      ∑ i, ∑ j, ξ (Matrix.toLin b b (Matrix.single i j 1)) •
        FurtherNotions.ModuliAlgebra.entryMatrix b Y i j := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
    | tmul f a =>
      have hf : f = ∑ i, ∑ j, LinearMap.toMatrix b b f i j •
          Matrix.toLin b b (Matrix.single i j 1) := by
        conv_lhs => rw [← Matrix.toLin_toMatrix b b f,
          Matrix.matrix_eq_sum_single (LinearMap.toMatrix b b f)]
        simp [← map_smul]
      rw [entriesOf_tmul, entryMatrix_tmul]
      conv_lhs => rw [hf]
      simp only [map_sum, map_smul, Finset.sum_smul, Matrix.map_apply, ← Algebra.smul_def,
        smul_smul, smul_eq_mul, mul_comm]
  exact h Y ▸ S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (hS i j)

/-- **The reflection equation algebra** is the algebra spanned by the entries of a loop family on
which natural families of endomorphisms are functionals. -/
theorem bijective_of_isLoopFamily (hG : (gl N).IsFrobeniusOrder q)
    (hX : IsLoopFamily (crossing (rFamily (glData N q)) false) X)
    (hL : ⨆ V, entrySpan (X V) = ⊤) {p : ReflectionAlgebra q N →ₐ[ℂ] L}
    (hp : (reflGen q N).map p = FurtherNotions.ModuliAlgebra.entryMatrix (revBasis N q)
      (X (glVector N q)))
    (hu : ∀ z : ∀ V : FreeLusztigRep (gl N) ℂ q, Module.End ℂ V.obj.V,
      (∀ ⦃V W : FreeLusztigRep (gl N) ℂ q⦄ (f : V ⟶ W), f.hom.1 ∘ₗ z V = z W ∘ₗ f.hom.1) →
        ∃ χ : Module.Dual ℂ L, ∀ V ξ, χ (entriesOf (X V) ξ) = ξ (z V)) :
    Function.Bijective p := by
  have : Fact ((gl N).IsFrobeniusOrder q) := ⟨hG⟩
  have hq : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    orderOf_units (y := q) ▸ IsPrimitiveRoot.orderOf (q : ℂ)
  have hR : IsRMatrixFamily (crossing (rFamily (glData N q)) false) :=
    (isRMatrixFamily_rFamily _).isRMatrixFamily_crossing false
  have hR1 (V W : FreeLusztigRep (gl N) ℂ q) (hV : V.obj.smallInvariants = ⊤) :
    crossing (rFamily (glData N q)) false V W = 1 := crossing_eq_one hG false hV
  obtain ⟨e, he⟩ := exists_algEquiv_classicalFunctions (N := N)
  obtain ⟨i, hi⟩ := exists_pulledFunctions hG hR1 hX
  have hpi := map_comp_reflectionFrobenius hG.odd hG.one_lt hq hR isGlFamily_crossing hX hp hG hi
    (e := e.toAlgHom) he
  obtain ⟨T, hT⟩ := exists_forall_map_eq_rMatrix (D := glData N q) bicharacter_glData
  have hsurj : Function.Surjective p := fun x => by
    have hF (F : ClassicalRep (gl N) ℂ) [Module.Finite ℂ F.V] (v : F.V) (φ : Module.Dual ℂ F.V) :
        coef (X (pullFree hG F)) v φ ∈ p.range := by
      obtain ⟨f, hf⟩ := e.surjective (ClassicalFunctions.coeff F v φ)
      exact ⟨_, (DFunLike.congr_fun hpi f).trans ((congrArg i hf).trans (hi F v φ))⟩
    exact (hL.ge.trans (iSup_le fun V => entrySpan_le_of_adjoin hT
      (adjoin_monodromyMatrix_eq_top hT) hR hX hR1 hF
      (entrySpan_le_of_entryMatrix (revBasis N q) fun i j => ⟨_, congrFun (congrFun hp i) j⟩) V))
      (Submodule.mem_top (x := x))
  have := GoodLocus.isDomain_classicalFunctions (gl N)
  obtain ⟨m, hm⟩ := exists_span_reflectionAlgebra hG.odd hG.one_lt hq N
  obtain ⟨b, hb⟩ := exists_independent hG hR hR1
    (fun _ _ hW => crossing_eq_one_right hG false hW) hX hL.ge hu hi
    (ι := Fin N × Fin N → Fin (orderOf q)) (by
      rw [finrank_smallHopf_gl hG.odd hG.one_lt]
      simp [sq])
  refine ⟨injective_of_forall_exists_sum
    ((reflectionFrobenius hG.odd hG.one_lt hq N).comp e.symm.toAlgHom).toRingHom p.toRingHom hsurj
    (m := m) (fun x => ?_) (b := b) fun f hf => hb f ?_, hsurj⟩
  · obtain ⟨f, hf⟩ := hm x
    refine ⟨fun j => e (f j), hf.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
    exact congrArg (fun g => reflectionFrobenius hG.odd hG.one_lt hq N g * m j)
      (e.symm_apply_apply (f j)).symm
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hf
    refine congrArg (· * b j) (.trans ?_ (DFunLike.congr_fun hpi (e.symm (f j))).symm)
    exact congrArg i (e.apply_symm_apply (f j)).symm

end QuantumGroup.ReflectionCoend
