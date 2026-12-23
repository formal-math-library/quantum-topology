/-
The simple modules of the algebra of the punctured torus are free over the algebras of its loops.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalDomain
import Canon.Lemmas.StatementNotions.AzumayaFibre.Module
import Canon.Lemmas.StatementNotions.GenusOne.CyclicModule
import Canon.Lemmas.StatementNotions.GenusOne.FibreRank
import Canon.Lemmas.StatementNotions.GenusOne.LocalGenerators
import Canon.Lemmas.StatementNotions.GenusOne.LoopExchange
import Canon.Lemmas.StatementNotions.GenusOne.LoopFibre
import Canon.Lemmas.StatementNotions.SurfaceRelations.Dimension
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# The simple modules over commuting pairs as modules over the loops

Over a commuting pair of points of the group the moduli algebra of the punctured torus is the
algebra of the endomorphisms of a space `W`.  It is the product of the algebras of its two loops,
and their fibres all have the dimension of `W`.  So `W` is free of rank one over the fibre of each
loop, and so is its dual space.  By Nakayama's lemma the same holds over local rings near the pair.

## Main results

* `StatementNotions.GenusOne.finrank_loopFibre_le`: the dimension of the fibres of the loops.
* `StatementNotions.GenusOne.exists_generator`: the simple module over a commuting pair.
* `StatementNotions.GenusOne.exists_bijective_apply_loop`: the module over a local ring.
-/

open Module TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum (loopEntries)
open ShortProofs StatementNotions.SmallHopf StatementNotions.AzumayaFibre

noncomputable section

namespace StatementNotions.GenusOne

/-- A vector space with a finite-dimensional square has a finite dimension. -/
theorem finite_of_tensor_self {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k (V ⊗[k] V)] : Module.Finite k V := by
  obtain h | h := subsingleton_or_nontrivial V
  · infer_instance
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 : LinearMap.ker (LinearMap.toSpanSingleton k V v) = ⊥ :=
      LinearMap.ker_toSpanSingleton k hv
    have h2 := Module.Flat.lTensor_preserves_injective_linearMap (M := V)
      (LinearMap.toSpanSingleton k V v) (LinearMap.ker_eq_bot.1 h1)
    exact .of_injective ((LinearMap.toSpanSingleton k V v).lTensor V ∘ₗ
      (TensorProduct.rid k V).symm.toLinearMap) (h2.comp (TensorProduct.rid k V).symm.injective)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {g : ℕ}

/-- **The simple modules over the commuting pairs** have the same dimension. -/
theorem finrank_eq_of_isFibreRep (hD : IsFactorisableBraiding D)
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g} (hFr : IsFrobeniusMap D g Fr)
    {χ χ' : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ} {W W' : Type*} [AddCommGroup W]
    [Module ℂ W] [Module.Finite ℂ W] [Nontrivial W] [AddCommGroup W'] [Module ℂ W']
    [Module.Finite ℂ W'] [Nontrivial W'] {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W}
    {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W}
    {π' : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W'} {φ' : SmallHopf G q →ₐ[ℂ] Module.End ℂ W'}
    (h : IsFibreRep Fr χ π φ) (h' : IsFibreRep Fr χ' π' φ') : finrank ℂ W = finrank ℂ W' := by
  have := GoodLocus.isDomain_classicalFunctions G
  have := SurfaceRelations.isDomain_framedRing (H := ClassicalFunctions G) g
  have hb := hD.bicharacter_nsmul_left hq.1
  have hc (f) (a : moduliAlgebra D g) : Fr.toRingHom f * a = a * Fr.toRingHom f :=
    (Subalgebra.mem_center_iff.1 (SmallHopf.range_le_center hb hFr ⟨f, rfl⟩) a).symm
  let _ := Fr.toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) :=
    .of_algebraMap_eq fun c => (Fr.commutes c).symm
  have : Module.Finite (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) := by
    let _ := Fr.rangeRestrict.toRingHom.toAlgebra' fun f a => Subtype.ext (hc f a)
    have : IsScalarTower (FramedRing (ClassicalFunctions G) g) Fr.range (moduliAlgebra D g) :=
      ⟨fun _ _ _ => mul_assoc ..⟩
    have : Module.Finite (FramedRing (ClassicalFunctions G) g) Fr.range :=
      .of_surjective (Algebra.linearMap _ _) Fr.rangeRestrict_surjective
    have := moduleFinite_frobeniusRange hq.1 hb hFr
    exact .trans Fr.range _
  let b := Module.finBasis ℂ W
  let b' := Module.finBasis ℂ W'
  exact eq_of_matrix_fibres (k := ℂ) (injective_of_isFrobeniusMap hFr) finrank_pos.ne'
    finrank_pos.ne' (θ := (algEquivMatrix b).toAlgHom.comp π)
    ((algEquivMatrix b).surjective.comp h.surjective) (θ' := (algEquivMatrix b').toAlgHom.comp π')
    ((algEquivMatrix b').surjective.comp h'.surjective) (χ := χ) (χ' := χ')
    (fun s => (congrArg _ (h.map_frobenius s)).trans ((algEquivMatrix b).commutes _))
    (fun s => (congrArg _ (h'.map_frobenius s)).trans ((algEquivMatrix b').commutes _))
    (fun r hr => h.mem_span r ((algEquivMatrix b).injective (hr.trans (map_zero _).symm)))
    (fun r hr => h'.mem_span r ((algEquivMatrix b').injective (hr.trans (map_zero _).symm)))

variable {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}

/-- **The fibres of the loops** are no larger than the simple modules. -/
theorem finrank_loopFibre_le (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] [Nontrivial W] {π : moduliAlgebra D 1 →ₐ[ℂ] Module.End ℂ W}
    {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W} (h : IsFibreRep Fr χ π φ) (i : Loops 1)
    (s : ClassicalFunctions G →ₐ[ℂ] ℂ) :
    Module.Finite ℂ (loopEntries D 1 (placeLoop i) ⧸ loopKernel Fr i s) ∧
      finrank ℂ (loopEntries D 1 (placeLoop i) ⧸ loopKernel Fr i s) ≤ finrank ℂ W := by
  let p : AffineGroup.Points ℂ (ClassicalFunctions G) ℂ := .of s
  let ρ : Loops 1 → AffineGroup.Points ℂ (ClassicalFunctions G) ℂ :=
    Sum.elim (fun _ => p) fun _ => p⁻¹
  have hρ : commutatorProduct ρ = 1 := by simp [commutatorProduct, ρ, commutatorElement_def]
  obtain ⟨W', _, _, _, _, π', φ', h'⟩ := exists_isFibreRep hD hFr (framedLift ρ)
    fun f hf => relationIdeal_le_ker ρ hρ hf
  have e1 : (framedLift ρ).comp (invertedPoint G 1 (.inl 0)).hom = s :=
    congrArg AffineGroup.Points.hom (map_framedLift_universalPoint ρ (.inl 0))
  have e2 : (framedLift ρ).comp (invertedPoint G 1 (.inr 0)).hom = s := by
    have h2 := map_framedLift_universalPoint ρ (.inr 0)
    have h3 : AffineGroup.Points.map (framedLift ρ) (invertedPoint G 1 (.inr 0)) = p := by
      simp only [invertedPoint, Sum.elim_inr, map_inv, h2, ρ, inv_inv]
    exact congrArg AffineGroup.Points.hom h3
  have h1 := exists_surjective_tensor (hD.bicharacter_nsmul_left hq.1) hFr
    (framedLift ρ)
  rw [e1, e2] at h1
  obtain ⟨T, hT, hT0⟩ := h1
  let Q (i : Loops 1) := loopEntries D 1 (placeLoop i) ⧸ loopKernel Fr i s
  obtain ⟨e⟩ := nonempty_loopFibre_equiv hFr s
  have hker : LinearMap.ker π'.toLinearMap ≤ LinearMap.ker T := fun a ha =>
    hT0 a (h'.mem_span a ha)
  let S : Module.End ℂ W' →ₗ[ℂ] Q (.inl 0) ⊗[ℂ] Q (.inr 0) :=
    (LinearMap.ker π'.toLinearMap).liftQ T hker ∘ₗ
      (π'.toLinearMap.quotKerEquivOfSurjective h'.surjective).symm.toLinearMap
  have hS : Function.Surjective S := by
    rw [LinearMap.coe_comp]
    refine Function.Surjective.comp (fun t => ?_) (LinearEquiv.surjective _)
    obtain ⟨a, rfl⟩ := hT t
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  let S' : Module.End ℂ W' →ₗ[ℂ] Q (.inl 0) ⊗[ℂ] Q (.inl 0) :=
    (e.symm.toLinearMap.lTensor _) ∘ₗ S
  have hS' : Function.Surjective S' :=
    (LinearMap.lTensor_surjective _ e.symm.surjective).comp hS
  have := Module.Finite.of_surjective S' hS'
  have hf : Module.Finite ℂ (Q (.inl 0)) := finite_of_tensor_self (k := ℂ)
  have hn : finrank ℂ (Q (.inl 0)) ≤ finrank ℂ W := by
    have h2 := LinearMap.finrank_le_finrank_of_surjective hS'
    rw [finrank_tensorProduct, Module.finrank_linearMap, finrank_eq_of_isFibreRep hD hFr h' h] at h2
    exact Nat.mul_self_le_mul_self_iff.1 h2
  rcases i with i | i <;> obtain rfl := Subsingleton.elim 0 i
  · exact ⟨hf, hn⟩
  · exact ⟨.equiv e, e.finrank_eq ▸ hn⟩

omit hq in
/-- The simple module over a commuting pair is the only module of its kind. -/
theorem finrank_eq_of_surjective {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ}
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g} {W W' : Type*}
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] [Nontrivial W] [AddCommGroup W'] [Module ℂ W']
    [Module.Finite ℂ W'] [Nontrivial W'] {π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W}
    {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W} (h : IsFibreRep Fr χ π φ)
    {π' : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W'} (hπ' : Function.Surjective π')
    (hF : ∀ f, π' (Fr f) = algebraMap ℂ _ (χ f)) : finrank ℂ W' = finrank ℂ W := by
  have h1 (a) (ha : π a = 0) : π' a = 0 := by
    have h2 : Ideal.span (Fr '' {f | χ f = 0}) ≤ RingHom.ker π' := Ideal.span_le.2 (by
      rintro _ ⟨f, hf, rfl⟩
      exact (hF f).trans ((congrArg _ hf).trans (map_zero _)))
    exact h2 (h.mem_span a ha)
  let θ : Module.End ℂ W →ₐ[ℂ] Module.End ℂ W' :=
    (Ideal.Quotient.liftₐ (RingHom.ker π) π' h1).comp
      (Ideal.quotientKerAlgEquivOfSurjective h.surjective).symm.toAlgHom
  have hθ (a) : θ (π a) = π' a := congrArg (Ideal.Quotient.liftₐ (RingHom.ker π) π' h1)
    ((Ideal.quotientKerAlgEquivOfSurjective h.surjective).symm_apply_apply
      (Ideal.Quotient.mk _ a))
  have : Nonempty (Fin (finrank ℂ W)) := ⟨⟨0, finrank_pos⟩⟩
  have : IsSimpleRing (Module.End ℂ W) := .of_ringEquiv
    (algEquivMatrix (finBasis ℂ W)).symm.toRingEquiv inferInstance
  have hb : Function.Bijective θ := ⟨θ.toRingHom.injective, fun b => by
    obtain ⟨a, rfl⟩ := hπ' b
    exact ⟨π a, hθ a⟩⟩
  have h2 := (LinearEquiv.ofBijective θ.toLinearMap hb).finrank_eq
  rw [finrank_linearMap, finrank_linearMap] at h2
  exact (Nat.mul_self_inj.1 h2).symm

omit hq in
/-- The entries of one loop times those of the other one are the whole algebra. -/
theorem loopEntries_mul_placeLoop {i j : Loops 1} (hij : i ≠ j) :
    loopEntries D 1 (placeLoop i) * loopEntries D 1 (placeLoop j) = ⊤ := by
  rcases i with i | i <;> rcases j with j | j <;> obtain rfl := Subsingleton.elim 0 i <;>
    obtain rfl := Subsingleton.elim 0 j
  · exact absurd rfl hij
  · exact loopEntries_mul_eq_top
  · exact (loopEntries_mul_comm 0).trans loopEntries_mul_eq_top
  · exact absurd rfl hij

open FurtherTheory.CharacterVariety in
/-- **The simple module over a commuting pair is free of rank one** over the algebra of each loop,
and so is its dual space. -/
theorem exists_generator (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    (hχ : ∀ f ∈ relationIdeal (ClassicalFunctions G) 1, χ f = 0) {W : Type*} [AddCommGroup W]
    [Module ℂ W] [Module.Finite ℂ W] [Nontrivial W] {π : moduliAlgebra D 1 →ₐ[ℂ] Module.End ℂ W}
    (hπ : Function.Surjective π) (hF : ∀ f, π (Fr f) = algebraMap ℂ _ (χ f)) (i : Loops 1) :
    (∃ w : W, ∀ v, ∃ x ∈ loopEntries D 1 (placeLoop i), π x w = v) ∧
      ∃ ξ : Module.Dual ℂ W, ∀ η, ∃ x ∈ loopEntries D 1 (placeLoop i), ξ ∘ₗ π x = η := by
  obtain ⟨W', _, _, _, _, π', φ', h⟩ := exists_isFibreRep hD hFr χ hχ
  let B (i : Loops 1) : Subalgebra ℂ (Module.End ℂ W) := (loopSubalgebra D 1 (placeLoop i)).map π
  have hl (i : Loops 1) : placeLoop i ∈ ModuliGenerators.positiveLoops 1 := by
    rcases i with i | i
    · exact ⟨i, .inr rfl⟩
    · exact ⟨i, .inl rfl⟩
  have hB (i : Loops 1) : Subalgebra.toSubmodule (B i) =
      (loopEntries D 1 (placeLoop i)).map π.toLinearMap := by
    rw [← toSubmodule_loopSubalgebra (hl i)]
    rfl
  have hmem {i : Loops 1} {b : Module.End ℂ W} (hb : b ∈ B i) :
      ∃ x ∈ loopEntries D 1 (placeLoop i), π x = b := (hB i).le hb
  have hd (i : Loops 1) : finrank ℂ (B i) ≤ finrank ℂ W := by
    let s := χ.comp (invertedPoint G 1 i).hom
    obtain ⟨h1, h2⟩ := finrank_loopFibre_le hD hFr h i s
    rw [← finrank_eq_of_surjective h hπ hF] at h2
    refine le_trans ?_ h2
    let f : (loopEntries D 1 (placeLoop i) ⧸ loopKernel Fr i s) →ₗ[ℂ] Module.End ℂ W :=
      (loopKernel Fr i s).liftQ (π.toLinearMap ∘ₗ (loopEntries D 1 (placeLoop i)).subtype) <| by
        refine Submodule.span_le.2 ?_
        rintro x ⟨u, hu, y, hx⟩
        change π x = 0
        rw [hx, map_mul, hF, show χ ((invertedPoint G 1 i).hom u) = 0 from hu, map_zero,
          zero_mul]
    have hf : Subalgebra.toSubmodule (B i) ≤ LinearMap.range f := by
      rw [hB]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
    exact (Submodule.finrank_mono hf).trans (LinearMap.finrank_range_le f)
  have hij : i ≠ i.swap := by rcases i with i | i <;> simp
  have hmul {i j : Loops 1} (hij : i ≠ j) :
      Subalgebra.toSubmodule (B i) * Subalgebra.toSubmodule (B j) = ⊤ := by
    rw [hB, hB, ← Submodule.map_mul, loopEntries_mul_placeLoop hij, Submodule.map_top,
      LinearMap.range_eq_top]
    exact hπ
  obtain ⟨w, hw⟩ := exists_bijective_apply (hd i) (hd i.swap) (hmul hij)
  obtain ⟨ξ, hξ⟩ := exists_bijective_comp (hd i) (hd i.swap) (hmul hij.symm)
  refine ⟨⟨w, fun v => ?_⟩, ξ, fun η => ?_⟩
  · obtain ⟨b, rfl⟩ := hw.2 v
    obtain ⟨x, hx, h1⟩ := hmem b.2
    exact ⟨x, hx, LinearMap.congr_fun h1 w⟩
  · obtain ⟨b, rfl⟩ := hξ.2 η
    obtain ⟨x, hx, h1⟩ := hmem b.2
    exact ⟨x, hx, congrArg (ξ ∘ₗ ·) h1⟩

open IsLocalRing in
/-- The algebra of a loop over a local ring has no more generators than the simple module has
dimensions. -/
theorem finrank_residueField_tensor_le (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] [Module.Finite ℂ W] [Nontrivial W] {π : moduliAlgebra D 1 →ₐ[ℂ] Module.End ℂ W}
    {φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W} (h : IsFibreRep Fr χ π φ) {S F : Type*} [CommRing S]
    [IsLocalRing S] {ε : S →+* ℂ} {ι : FramedRing (ClassicalFunctions G) 1 →+* S}
    (hι : ∀ f, ε (ι f) = χ f) [AddCommGroup F] [Module S F] [Module.Finite S F] {i : Loops 1}
    {Φ : loopEntries D 1 (placeLoop i) →+ F} (hΦ : Submodule.span S (Set.range Φ) = ⊤)
    (hΦι : ∀ f (x y : loopEntries D 1 (placeLoop i)), (y : moduliAlgebra D 1) =
      Fr ((invertedPoint G 1 i).hom f) * x → Φ y = ι ((invertedPoint G 1 i).hom f) • Φ x) :
    finrank (ResidueField S) (ResidueField S ⊗[S] F) ≤ finrank ℂ W := by
  let s := χ.comp (invertedPoint G 1 i).hom
  let m := maximalIdeal S
  obtain ⟨h1, h2⟩ := finrank_loopFibre_le hD hFr h i s
  let b := finBasis ℂ (loopEntries D 1 (placeLoop i) ⧸ loopKernel Fr i s)
  choose x hx using fun j => Submodule.Quotient.mk_surjective _ (b j)
  have hε (a : S) (ha : ε a = 0) : a ∈ m :=
    (mem_maximalIdeal a).2 fun h => (h.map ε).ne_zero ha
  -- the map is linear over the constants, and the kernel goes into the maximal ideal
  have hc (c : ℂ) (y) : Φ (c • y) = ι (algebraMap ℂ _ c) • Φ y := by
    have h3 := hΦι (algebraMap ℂ _ c) y (c • y) (by
      rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.smul_def]
      rfl)
    rwa [AlgHom.commutes] at h3
  have hk (y) (hy : y ∈ loopKernel Fr i s) : Φ y ∈ m • (⊤ : Submodule S F) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, z, hz⟩ := hy
      rw [hΦι f z y hz]
      exact Submodule.smul_mem_smul (hε _ ((hι _).trans hf)) trivial
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [hc]; exact Submodule.smul_mem _ _ hy
  let g := Fintype.linearCombination S (Φ ∘ x)
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson _) ?_
    rw [← hΦ, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    have h3 : y - ∑ j, b.repr (Submodule.Quotient.mk y) j • x j ∈ loopKernel Fr i s := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero]
      refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_smul]
      exact congrArg (_ • ·) (hx j).symm
    have h4 := hk _ h3
    rw [map_sub, map_sum] at h4
    rw [← sub_add_cancel (Φ y) (∑ j, Φ (b.repr (Submodule.Quotient.mk y) j • x j))]
    refine add_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
    · rwa [hΦ]
    · exact sum_mem fun j _ => by
        rw [hc]
        exact ⟨Pi.single j _, (Fintype.linearCombination_apply_single ..)⟩
  have h3 := LinearMap.finrank_le_finrank_of_surjective
    (f := g.baseChange (ResidueField S)) (LinearMap.lTensor_surjective _ hg)
  simp at h3
  exact h3.trans h2

open IsLocalRing in
/-- **Near a commuting pair the simple module is free of rank one** over the algebra of each loop,
and so is its dual module. -/
theorem exists_bijective_apply_loop (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    (hχ : ∀ f ∈ relationIdeal (ClassicalFunctions G) 1, χ f = 0) {S P F : Type*} [CommRing S]
    [IsLocalRing S] {ε : S →+* ℂ} (hε : Function.Surjective ε) [AddCommGroup P] [Module S P]
    [Module.Free S P] [Module.Finite S P] [Nontrivial P]
    {ι : FramedRing (ClassicalFunctions G) 1 →+* S} (hι : ∀ f, ε (ι f) = χ f)
    {π : moduliAlgebra D 1 →+* Module.End S P} (hπι : ∀ f, π (Fr f) = algebraMap S _ (ι f))
    (hπ : Submodule.span S (Set.range π) = ⊤)
    [AddCommGroup F] [Module S F] [Module.Finite S F] {i : Loops 1}
    {Φ : loopEntries D 1 (placeLoop i) →+ F} (hΦ : Submodule.span S (Set.range Φ) = ⊤)
    (hΦι : ∀ f (x y : loopEntries D 1 (placeLoop i)), (y : moduliAlgebra D 1) =
      Fr ((invertedPoint G 1 i).hom f) * x → Φ y = ι ((invertedPoint G 1 i).hom f) • Φ x)
    {l : F →ₗ[S] Module.End S P} (hl : ∀ x, l (Φ x) = π x) :
    (∃ p : P, Function.Bijective fun a => l a p) ∧
      ∃ p : Module.Dual S P, Function.Bijective fun a => p ∘ₗ l a := by
  let n := finrank S P
  let b := finBasis S P
  have : Nonempty (Fin n) := b.index_nonempty
  let m := maximalIdeal S
  have hm (a : S) (ha : ε a = 0) : a ∈ m := (mem_maximalIdeal a).2 fun h => (h.map ε).ne_zero ha
  choose c hc using hε
  -- the values of the matrices at the point
  let e : Module.End S P →+* Module.End ℂ (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toRingEquiv.toRingHom.comp
      (ε.mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom)
  let r (v : P) (j : Fin n) : ℂ := ε (b.repr v j)
  have he (f : Module.End S P) (v : P) : e f (r v) = r (f v) := by
    have h1 := LinearMap.toMatrix_mulVec_repr b b f v
    funext j
    exact (ε.map_mulVec (LinearMap.toMatrix b b f) (b.repr v) j).symm.trans
      (congrArg ε (congrFun h1 j))
  have he' (c : S) (f : Module.End S P) : e (c • f) = ε c • e f := by
    refine LinearMap.ext fun v => funext fun j => ?_
    simp [e, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  let π' : moduliAlgebra D 1 →ₐ[ℂ] Module.End ℂ (Fin n → ℂ) :=
    { e.comp π with
      commutes' := fun c => by
        change e (π (algebraMap ℂ _ c)) = _
        rw [← Fr.commutes, hπι, Algebra.algebraMap_eq_smul_one, he', hι, AlgHom.commutes, map_one]
        rfl }
  have hF (f) : π' (Fr f) = algebraMap ℂ _ (χ f) := by
    change e (π (Fr f)) = _
    rw [hπι, Algebra.algebraMap_eq_smul_one, he', hι, map_one, Algebra.algebraMap_eq_smul_one]
  have hr (f : Module.End S P) : ∃ x, π' x = e f := by
    induction (hπ ▸ trivial : f ∈ Submodule.span S (Set.range π)) using
      Submodule.span_induction with
    | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      exact ⟨x, rfl⟩
    | zero => exact ⟨0, (map_zero π').trans (map_zero e).symm⟩
    | add f g _ _ hf hg =>
      obtain ⟨x, hx⟩ := hf
      obtain ⟨y, hy⟩ := hg
      exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
    | smul s f _ hf =>
      obtain ⟨x, hx⟩ := hf
      exact ⟨ε s • x, by rw [map_smul, hx, he']⟩
  have hπ' : Function.Surjective π' := fun B => by
    obtain ⟨x, hx⟩ := hr (Matrix.toLin b b ((LinearMap.toMatrix' B).map c))
    refine ⟨x, hx.trans ((congrArg Matrix.toLin' ?_).trans (Matrix.toLin'_toMatrix' B))⟩
    change (LinearMap.toMatrix b b _).map ε = LinearMap.toMatrix' B
    rw [LinearMap.toMatrix_toLin]
    exact Matrix.ext fun i j => hc _
  obtain ⟨⟨w, hw⟩, ξ, hξ⟩ := exists_generator hD hFr hχ hπ' hF i
  obtain ⟨W', _, _, _, _, π₀, φ₀, h⟩ := exists_isFibreRep hD hFr χ hχ
  have hn := finrank_residueField_tensor_le hD hFr h hι hΦ hΦι
  rw [← finrank_eq_of_surjective h hπ' hF, finrank_fin_fun] at hn
  have hmem (v : P) (hv : r v = 0) : v ∈ m • (⊤ : Submodule S P) := by
    rw [← b.sum_repr v]
    exact sum_mem fun j _ => Submodule.smul_mem_smul (hm _ (congrFun hv j)) trivial
  constructor
  · let p : P := ∑ j, c (w j) • b j
    have hp : r p = w := by
      funext j
      simp [r, p, Finsupp.single_apply, hc]
    refine ⟨p, bijective_of_residueField (f := (LinearMap.applyₗ p) ∘ₗ l) (fun v => ?_) hn⟩
    obtain ⟨x, hx, h1⟩ := hw (r v)
    refine ⟨Φ ⟨x, hx⟩, hmem _ ?_⟩
    have h2 := (he (π x) p).symm.trans ((congrArg _ hp).trans h1)
    funext j
    change ε (b.repr (v - l (Φ ⟨x, hx⟩) p) j) = 0
    rw [hl, map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
    exact (congrFun h2 j).symm
  · let p : Module.Dual S P := ∑ j, c (ξ (Pi.single j 1)) • b.coord j
    have hp (v : P) : ε (p v) = ξ (r v) := by
      conv_rhs => rw [← LinearMap.sum_single_apply (fun _ => ℂ) (r v), map_sum]
      simp only [p, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, smul_eq_mul, map_mul, hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : Pi.single j (r v j) = r v j • Pi.single (M := fun _ : Fin n => ℂ) j 1 := by
        simp [← Pi.single_smul]
      rw [h1, map_smul, smul_eq_mul, mul_comm]
      rfl
    have hn' : finrank (ResidueField S) (ResidueField S ⊗[S] F) ≤ finrank S (Module.Dual S P) := by
      rwa [finrank_linearMap, finrank_self, mul_one]
    let f : F →ₗ[S] Module.Dual S P := (LinearMap.llcomp S P P S p) ∘ₗ l
    refine ⟨p, bijective_of_residueField (f := f) (fun η => ?_) hn'⟩
    obtain ⟨x, hx, h1⟩ := hξ (∑ j, ε (η (b j)) • LinearMap.proj j)
    refine ⟨Φ ⟨x, hx⟩, ?_⟩
    rw [← b.sum_dual_apply_smul_coord (η - _)]
    refine sum_mem fun j _ => Submodule.smul_mem_smul (hm _ ?_) trivial
    change ε ((η - p ∘ₗ l (Φ ⟨x, hx⟩)) (b j)) = 0
    rw [LinearMap.sub_apply, map_sub, sub_eq_zero, hl, LinearMap.comp_apply, hp]
    have h2 := LinearMap.congr_fun h1 (r (b j))
    have h3 := congrArg ξ (he (π x) (b j))
    refine Eq.trans ?_ (h2.symm.trans h3)
    simp [r, Finsupp.single_apply]

end StatementNotions.GenusOne

end
