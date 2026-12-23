/-
Independent elements of the coend algebra over the functions on the group.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Invertible
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalDomain
import Canon.Lemmas.StatementNotions.SmallHopf.LoopFunctionals
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The rank of the coend algebra over the functions on `G`

Let `X` be the universal loop family of `Rep_q(G)` at an allowed root of unity, with entries in an
algebra `L`.  Its coefficients on the pull-backs under the quantum Frobenius map are a copy of
`O(G)` in the centre of `L`.  An element `a` of the small quantum group gives the operator of `L`
that takes the coefficients of `X_V` to those of `X_V a`.  It is linear over `O(G)`.  On an object
`P` on which the small quantum group acts faithfully `X_P⁻¹ (X_P a) = a`, so these operators are
independent over `L`.  Hence `L` has at least as many elements independent over `O(G)` as the
dimension of the small quantum group.

* `QuantumGroup.ReflectionCoend.exists_linearMap_of_functional`: the universal property.
* `QuantumGroup.ReflectionCoend.commute_coef`: the coefficients on the pull-backs are central.
* `QuantumGroup.ReflectionCoend.exists_independent`: the independent elements.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization Module
open ChainFactorization.IsFrobeniusMap (pullFree)
open ShortProofs.CharacterVariety.Model
open StatementNotions (SmallHopf)
open StatementNotions.SmallHopf

noncomputable section

namespace QuantumGroup.ReflectionCoend

/-- **A lower bound for the dimension of an algebra** with linear operators `T i` such that the sums
`∑ a * T i b` take all values `0` and `1` on the index set. -/
theorem card_le_rank_of_operators {K E ι : Type*} [Field K] [Ring E] [Nontrivial E] [Algebra K E]
    [Fintype ι] [DecidableEq ι] (T : ι → E →ₗ[K] E)
    (h : ∀ i, ∃ t : E ⊗[K] E, ∀ j,
      LinearMap.mul' K E ((T j).lTensor E t) = if j = i then 1 else 0) :
    Fintype.card ι ≤ Module.rank K E := by
  by_contra hlt
  have hfin : Module.Finite K E := Module.rank_lt_aleph0_iff.1 ((not_le.1 hlt).trans
    (Cardinal.natCast_lt_aleph0))
  rw [← Module.finrank_eq_rank, Nat.cast_le, not_le] at hlt
  let Ψ : E ⊗[K] E →ₗ[K] ι → E := LinearMap.pi fun j => LinearMap.mul' K E ∘ₗ (T j).lTensor E
  have hΨ : ∀ (a : E) t j, Ψ ((LinearMap.mulLeft K a).rTensor E t) j = a * Ψ t j := fun a t j => by
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, Pi.add_apply, hs, ht, map_add, Pi.add_apply, mul_add]
    | tmul x y => simp [Ψ, mul_assoc]
  have hs : Function.Surjective Ψ := fun c => by
    choose t ht using h
    refine ⟨∑ i, (LinearMap.mulLeft K (c i)).rTensor E (t i), funext fun j => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun i _ => (hΨ (c i) (t i) j).trans
      (congrArg (c i * ·) (ht i j))]
    simp
  have h1 := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_tensorProduct] at h1
  exact absurd (Nat.le_of_mul_le_mul_right h1 Module.finrank_pos) (not_le.2 hlt)

/-- **Independent elements over a central domain**, from operators that are linear over it. -/
theorem exists_independent_of_operators {R L ι : Type*} [CommRing R] [IsDomain R] [Ring L]
    {φ : R →+* L} (hφ : Function.Injective φ) (hc : ∀ r x, φ r * x = x * φ r) [Fintype ι]
    [DecidableEq ι] (T : ι → L →+ L) (hT : ∀ i r x, T i (φ r * x) = φ r * T i x)
    (h : ∀ i, ∃ (κ : Type) (_ : Fintype κ) (a b : κ → L), ∀ j,
      ∑ k, a k * T j (b k) = if j = i then 1 else 0) :
    ∃ b : ι → L, ∀ f : ι → R, ∑ i, φ (f i) * b i = 0 → f = 0 := by
  let _ : Algebra R L := φ.toAlgebra' hc
  let K := FractionRing R
  let E := K ⊗[R] L
  have hl : IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R K L 1) :=
    (isLocalizedModule_iff_isBaseChange _ K _).2 (TensorProduct.isBaseChange R L K)
  have : Nontrivial E := by
    refine nontrivial_of_ne 1 0 fun h0 => ?_
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R) (TensorProduct.mk R K L 1)
      (m := 1)).1 h0
    refine nonZeroDivisors.ne_zero c.2 (hφ ?_)
    rw [map_zero, ← hc, ← mul_one (φ c)]
    rfl
  let T' : ι → L →ₗ[R] L := fun i => { T i with map_smul' := hT i }
  have h1 : (Fintype.card ι : Cardinal) ≤ Module.rank K E := by
    refine card_le_rank_of_operators (fun i => (T' i).baseChange K) fun i => ?_
    obtain ⟨κ, _, a, b, hab⟩ := h i
    refine ⟨∑ k, (1 ⊗ₜ a k) ⊗ₜ[K] (1 ⊗ₜ b k), fun j => ?_⟩
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl fun k _ => (congrArg (((1 : K) ⊗ₜ[R] a k : E) * ·)
      (LinearMap.baseChange_tmul ..)).trans ((Algebra.TensorProduct.tmul_mul_tmul ..).trans
        (congrArg (· ⊗ₜ[R] (a k * T j (b k))) (one_mul 1)))).trans ?_
    rw [← TensorProduct.tmul_sum, hab]
    split_ifs
    exacts [rfl, TensorProduct.tmul_zero _ _]
  rw [IsLocalization.rank_eq K (nonZeroDivisors R) le_rfl] at h1
  obtain ⟨v, hv⟩ := Module.le_rank_iff.1 h1
  obtain ⟨w, hw⟩ := IsLocalizedModule.linearIndependent_lift (nonZeroDivisors R)
    (TensorProduct.mk R K L 1) hv
  exact ⟨w ∘ Fintype.equivFin ι, fun f hf => funext fun i => Fintype.linearIndependent_iff.1
    (hw.comp _ (Fintype.equivFin ι).injective) f hf i⟩

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {L : Type*} [Ring L] [Algebra ℂ L]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] L}

/-- **A natural family of matrices is a linear image of the universal one.** -/
theorem exists_linearMap_of_functional (hs : ⊤ ≤ ⨆ V, entrySpan (X V))
    (hu : ∀ z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V,
      (∀ ⦃V W : FreeLusztigRep G ℂ q⦄ (f : V ⟶ W), f.hom.1 ∘ₗ z V = z W ∘ₗ f.hom.1) →
        ∃ χ : Module.Dual ℂ L, ∀ V ξ, χ (entriesOf (X V) ξ) = ξ (z V))
    {B : Type*} [Ring B] [Algebra ℂ B]
    {Y : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hY : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (Y V) (Y W)) :
    ∃ ψ : L →ₗ[ℂ] B, ∀ V ξ, ψ (entriesOf (X V) ξ) = entriesOf (Y V) ξ := by
  let J := Σ V : FreeLusztigRep G ℂ q, Module.Dual ℂ (Module.End ℂ V.obj.V)
  let π : (J →₀ ℂ) →ₗ[ℂ] L := Finsupp.linearCombination ℂ fun j => entriesOf (X j.1) j.2
  let ρ : (J →₀ ℂ) →ₗ[ℂ] B := Finsupp.linearCombination ℂ fun j => entriesOf (Y j.1) j.2
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (by
    refine top_le_iff.1 (hs.trans (iSup_le fun V => ?_))
    rintro _ ⟨ξ, rfl⟩
    exact ⟨Finsupp.single ⟨V, ξ⟩ 1, by simp [π]⟩)
  have hk : ∀ t, π t = 0 → ρ t = 0 := fun t ht =>
    (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun c => by
      obtain ⟨z, hz, hc⟩ := FurtherTheory.CharacterVariety.exists_endomorphisms_of_functional hY c
      obtain ⟨χ, hχ⟩ := hu z hz
      have h : c ∘ₗ ρ = χ ∘ₗ π := Finsupp.lhom_ext fun j r => by simp [π, ρ, hχ, hc]
      rw [← LinearMap.comp_apply, h, LinearMap.comp_apply, ht, map_zero]
  refine ⟨ρ ∘ₗ s, fun V ξ => ?_⟩
  have h := hk (s (entriesOf (X V) ξ) - Finsupp.single (⟨V, ξ⟩ : J) 1) (by
    rw [map_sub, ← LinearMap.comp_apply, hs]
    simp [π])
  rw [map_sub, sub_eq_zero] at h
  exact h.trans (by simp [ρ])

/-- The functions on `G` are the span of the coefficients of its representations. -/
theorem classicalFunctions_ext {B : Type*} [AddCommGroup B] [Module ℂ B]
    {f g : ClassicalFunctions G →ₗ[ℂ] B}
    (h : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
      f (ClassicalFunctions.coeff V v φ) = g (ClassicalFunctions.coeff V v φ)) : f = g := by
  obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
  refine b.ext fun i => ?_
  obtain ⟨V, hV, v, φ, e⟩ := hb i
  rw [e, h]

variable {R : RFamily G ℂ q}

/-- The matrix of a loop family on the product of an object with trivial crossings with another. -/
theorem tensorValue_eq (hX : IsLoopFamily R X) {F V : FreeLusztigRep G ℂ q} (h : R F V = 1) :
    tensorValue X F V = leftFactor V.obj.V (X F) * rightFactor F.obj.V (X V) := by
  have h1 := hX.fusion F V
  have h2 : Slot.sc L (R F V).1 = 1 := by
    rw [h]
    exact (Slot.sc L).map_one
  rwa [h2, one_mul, mul_one] at h1

/-- **The translations are linear** over the coefficients on the pull-backs. -/
theorem translation_mul (hq : G.IsFrobeniusOrder q) (hX : IsLoopFamily R X)
    (hs : ⊤ ≤ ⨆ V, entrySpan (X V)) {a : SmallHopf G q} {T : L →ₗ[ℂ] L}
    (hT : ∀ V ξ, T (entriesOf (X V) ξ) = entriesOf (X V * (rep V a ⊗ₜ 1)) ξ)
    {F : FreeLusztigRep G ℂ q} (hF : F.obj.smallInvariants = ⊤) (hR : ∀ V, R F V = 1)
    (v : F.obj.V) (φ : Module.Dual ℂ F.obj.V) (x : L) :
    T (coef (X F) v φ * x) = coef (X F) v φ * T x := by
  suffices h : ⨆ V, entrySpan (X V) ≤ LinearMap.eqLocus (T ∘ₗ LinearMap.mulLeft ℂ (coef (X F) v φ))
      (LinearMap.mulLeft ℂ (coef (X F) v φ) ∘ₗ T) from h (hs Submodule.mem_top)
  refine iSup_le fun V => ?_
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine entrySpan_le_of_coef fun w ψ => ?_
  have hV : Slot.sc L (rep (ModuliGenerators.tensorObj F V) a) =
      rightFactor F.obj.V (rep V a ⊗ₜ[ℂ] (1 : L)) :=
    congrArg (· ⊗ₜ[ℂ] (1 : L)) (rep_tensorObj_of_smallInvariants hq hF V a)
  change T (coef (X F) v φ * coef (X V) w ψ) = coef (X F) v φ * T (coef (X V) w ψ)
  rw [← coef_leftFactor_mul_rightFactor, ← tensorValue_eq hX (hR V), hT V,
    ← coef_leftFactor_mul_rightFactor, map_mul, ← mul_assoc, ← tensorValue_eq hX (hR V), ← hV]
  exact hT _ _

/-- **The coefficients on an object with trivial crossings are central.** -/
theorem commute_coef (hR : IsRMatrixFamily R) (hX : IsLoopFamily R X)
    (hs : ⊤ ≤ ⨆ V, entrySpan (X V)) {F : FreeLusztigRep G ℂ q} (h : ∀ V, R F V = 1)
    (h' : ∀ V, R V F = 1) (v : F.obj.V) (φ : Module.Dual ℂ F.obj.V) (x : L) :
    Commute (coef (X F) v φ) x := by
  suffices h : ⨆ V, entrySpan (X V) ≤ LinearMap.eqLocus (LinearMap.mulLeft ℂ (coef (X F) v φ))
      (LinearMap.mulRight ℂ (coef (X F) v φ)) from h (hs Submodule.mem_top)
  refine iSup_le fun V => ?_
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine entrySpan_le_of_coef fun w ψ => ?_
  change coef (X F) v φ * coef (X V) w ψ = coef (X V) w ψ * coef (X F) v φ
  obtain ⟨c, hc⟩ := hR.exists_iso F V
  have h1 : c.hom.hom.1 = (TensorProduct.comm ℂ F.obj.V V.obj.V).toLinearMap :=
    hc.trans (congrArg (fun r : (Module.End ℂ (F.obj.V ⊗[ℂ] V.obj.V))ˣ =>
      (TensorProduct.comm ℂ F.obj.V V.obj.V).toLinearMap ∘ₗ r.1) (h V))
  have h2 := (hX.natural c.hom).coef_eq (v ⊗ₜ[ℂ] w : F.obj.V ⊗[ℂ] V.obj.V)
    (TensorProduct.dualDistrib ℂ V.obj.V F.obj.V (ψ ⊗ₜ[ℂ] φ))
  have h3 : (TensorProduct.dualDistrib ℂ V.obj.V F.obj.V (ψ ⊗ₜ[ℂ] φ)) ∘ₗ
      (TensorProduct.comm ℂ F.obj.V V.obj.V).toLinearMap =
        TensorProduct.dualDistrib ℂ F.obj.V V.obj.V (φ ⊗ₜ[ℂ] ψ) :=
    TensorProduct.ext' fun v w => by simp [mul_comm]
  rw [← coef_leftFactor_mul_rightFactor, ← coef_leftFactor_mul_rightFactor,
    ← tensorValue_eq hX (h V), ← tensorValue_eq hX (h' V), ← h3]
  refine Eq.trans ?_ (h2.symm.trans ?_)
  all_goals
    rw [h1]
    rfl

/-- The functions on `G` embed into the coefficients on the pull-backs. -/
theorem injective_of_coeff (hq : G.IsFrobeniusOrder q)
    (hu : ∀ z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V,
      (∀ ⦃V W : FreeLusztigRep G ℂ q⦄ (f : V ⟶ W), f.hom.1 ∘ₗ z V = z W ∘ₗ f.hom.1) →
        ∃ χ : Module.Dual ℂ L, ∀ V ξ, χ (entriesOf (X V) ξ) = ξ (z V))
    {i : ClassicalFunctions G →ₐ[ℂ] L}
    (hi : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
      i (ClassicalFunctions.coeff V v φ) = coef (X (pullFree hq V)) v φ) :
    Function.Injective i := by
  refine (injective_iff_map_eq_zero i).2 fun f hf => Subtype.ext (WithConv.ext
    (LinearMap.ext fun a => ?_))
  obtain ⟨z, hz, hz'⟩ := exists_natural_pullFree hq a
  obtain ⟨χ, hχ⟩ := hu z hz
  have h : χ ∘ₗ i.toLinearMap = valueAt a := classicalFunctions_ext fun V _ v φ => by
    refine (congrArg χ (hi V v φ)).trans ((hχ _ _).trans ?_)
    rw [hz', valueAt_coeff]
    rfl
  have h1 := LinearMap.congr_fun h f
  change χ (i f) = _ at h1
  rw [hf, map_zero] at h1
  exact h1.symm

/-- An entry of a product of matrices, for all linear images of the second one. -/
theorem exists_entriesOf_mul_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Y Z : Module.End ℂ V ⊗[ℂ] L) (ξ : Module.Dual ℂ (Module.End ℂ V)) :
    ∃ (κ : Type) (_ : Fintype κ) (a b : κ → L), ∀ T : L →ₗ[ℂ] L,
      entriesOf (Y * T.lTensor _ Z) ξ = ∑ k, a k * T (b k) := by
  obtain ⟨m, e, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq Y
  obtain ⟨n, f, z, rfl⟩ := TensorProduct.exists_sum_tmul_eq Z
  refine ⟨Fin m × Fin n, inferInstance, fun k => ξ (e k.1 * f k.2) • y k.1, fun k => z k.2,
    fun T => ?_⟩
  simp [Finset.sum_mul_sum, Fintype.sum_prod_type, entriesOf_tmul]

/-- The entries of a linear image of a matrix. -/
theorem entriesOf_lTensor {V : Type*} [AddCommGroup V] [Module ℂ V] (T : L →ₗ[ℂ] L)
    (Z : Module.End ℂ V ⊗[ℂ] L) (ξ : Module.Dual ℂ (Module.End ℂ V)) :
    entriesOf (T.lTensor _ Z) ξ = T (entriesOf Z ξ) := by
  induction Z with
  | zero => simp
  | tmul e z => simp [entriesOf_tmul]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- **Independent elements of the coend algebra**: over the functions on `G` it has at least as many
as the dimension of the small quantum group. -/
theorem exists_independent (hq : G.IsFrobeniusOrder q) (hR : IsRMatrixFamily R)
    (hR₁ : ∀ V W : FreeLusztigRep G ℂ q, V.obj.smallInvariants = ⊤ → R V W = 1)
    (hR₂ : ∀ V W : FreeLusztigRep G ℂ q, W.obj.smallInvariants = ⊤ → R V W = 1)
    (hX : IsLoopFamily R X) (hs : ⊤ ≤ ⨆ V, entrySpan (X V))
    (hu : ∀ z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V,
      (∀ ⦃V W : FreeLusztigRep G ℂ q⦄ (f : V ⟶ W), f.hom.1 ∘ₗ z V = z W ∘ₗ f.hom.1) →
        ∃ χ : Module.Dual ℂ L, ∀ V ξ, χ (entriesOf (X V) ξ) = ξ (z V))
    {i : ClassicalFunctions G →ₐ[ℂ] L}
    (hi : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
      i (ClassicalFunctions.coeff V v φ) = coef (X (pullFree hq V)) v φ)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℂ (SmallHopf G q)) :
    ∃ b : ι → L, ∀ f : ι → ClassicalFunctions G, ∑ j, i (f j) * b j = 0 → f = 0 := by
  classical
  have := Fact.mk hq
  have := ShortProofs.GoodLocus.isDomain_classicalFunctions G
  have hF := fun (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V) =>
    IsFrobeniusMap.smallInvariants_pullFree hq V
  have : Module.Free ℂ (SmallHopf G q) := Module.Free.of_divisionRing ℂ _
  let e : Basis ι ℂ (SmallHopf G q) :=
    (finBasis ℂ (SmallHopf G q)).reindex (Fintype.equivFinOfCardEq hι).symm
  choose T hT using fun a : SmallHopf G q => exists_linearMap_of_functional hs hu
    (Y := fun V => X V * (rep V a ⊗ₜ 1)) fun f => (hX.natural f).mul (intertwines_sc (comp_rep f a))
  obtain ⟨P, hP⟩ := exists_injective_rep hq
  obtain ⟨g, hg⟩ := (rep P).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hP)
  refine exists_independent_of_operators (φ := i.toRingHom) (injective_of_coeff hq hu hi)
    (fun r x => ?_) (fun j => (T (e j)).toAddMonoidHom) (fun j r x => ?_) fun j => ?_
  · exact LinearMap.congr_fun (classicalFunctions_ext (f := LinearMap.mulRight ℂ x ∘ₗ i.toLinearMap)
      (g := LinearMap.mulLeft ℂ x ∘ₗ i.toLinearMap) fun V hV v φ => by
        refine (congrArg (· * x) (hi V v φ)).trans ((commute_coef hR hX hs
          (fun W => hR₁ _ W (hF V hV)) (fun W => hR₂ W _ (hF V hV)) v φ x).eq.trans
            (congrArg (x * ·) (hi V v φ).symm))) r
  · exact LinearMap.congr_fun (classicalFunctions_ext
      (f := T (e j) ∘ₗ LinearMap.mulRight ℂ x ∘ₗ i.toLinearMap)
      (g := LinearMap.mulRight ℂ (T (e j) x) ∘ₗ i.toLinearMap) fun V hV v φ => by
        refine (congrArg (fun y => T (e j) (y * x)) (hi V v φ)).trans ((translation_mul hq hX hs
          (hT (e j)) (hF V hV) (fun W => hR₁ _ W (hF V hV)) v φ x).trans
            (congrArg (· * T (e j) x) (hi V v φ).symm))) r
  · obtain ⟨u, hu⟩ := hX.isUnit hR P
    obtain ⟨κ, _, a, b, hab⟩ := exists_entriesOf_mul_eq u⁻¹.1 (X P) (e.coord j ∘ₗ g)
    refine ⟨κ, _, a, b, fun m => (hab (T (e m))).symm.trans ?_⟩
    have : Module.Finite ℂ P.obj.V := P.property.1
    have h : (T (e m)).lTensor _ (X P) = X P * (rep P (e m) ⊗ₜ 1) :=
      eq_of_coef (finBasis ℂ P.obj.V) fun _ _ => (entriesOf_lTensor _ _ _).trans (hT _ _ _)
    have h1 : g (rep P (e m)) = e m := LinearMap.congr_fun hg (e m)
    rw [h, ← mul_assoc, ← hu, Units.inv_mul, one_mul, entriesOf_tmul, LinearMap.comp_apply, h1]
    simp [Finsupp.single_apply]

end QuantumGroup.ReflectionCoend

end
