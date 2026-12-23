import Canon.Lemmas.MainEquivalence.Finiteness.InjectiveSums
import Canon.Lemmas.MainEquivalence.Finiteness.Representability

/-!
# Finite values of homological functors

Let `H` be a homological functor from a compactly generated triangulated category to the modules
over a noetherian ring, which preserves coproducts and is finitely generated on the generators.  The
maps from its values to an injective module are represented, and those to a direct sum of injective
modules by the coproduct.  So `H M` is finitely generated if no map from `M` to such a coproduct
meets all summands.

## Main results

* `CategoryTheory.Triangulated.finite_obj_of_forall_sigmaProj`
-/

universe w v u

namespace CategoryTheory.Triangulated

open Category Limits CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C] {R : Type w} [Ring R]

/-- Linear maps from a finitely generated module to a direct sum meet finitely many summands. -/
private lemma exists_finset_forall_eq_zero {J : Type*} {X : Type*} [AddCommGroup X] [Module R X]
    [Module.Finite R X] {I : J → Type*} [∀ j, AddCommGroup (I j)] [∀ j, Module R (I j)]
    (φ : X →ₗ[R] Π₀ j, I j) : ∃ s : Finset J, ∀ j ∉ s, ∀ x, φ x j = 0 := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := X)
  refine ⟨t.biUnion fun x => (φ x).support, fun j hj x => ?_⟩
  have h : (⊤ : Submodule R X) ≤ LinearMap.ker (DFinsupp.lapply j ∘ₗ φ) := by
    rw [← ht, Submodule.span_le]
    intro y hy
    by_contra hne
    exact hj (Finset.mem_biUnion.2 ⟨y, hy, DFinsupp.mem_support_iff.2 hne⟩)
  exact h (Submodule.mem_top (x := x))

/-- **Finite values**: let `H` be finitely generated on compact generators, and let each map from
`M` to a countable coproduct miss a summand, if the summands have only zero maps from the objects on
which `H` vanishes.  Then `H M` is finitely generated. -/
theorem finite_obj_of_forall_sigmaProj [IsNoetherianRing R] (H : C ⥤ ModuleCat.{w} R)
    [H.IsHomological] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H] {ι : Type w}
    {G : ι → C} (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    (hfin : ∀ i (n : ℤ), Module.Finite R (H.obj ((G i)⟦n⟧))) {M : C}
    (hM : ∀ E : ULift.{w} ℕ → C, (∀ n X, IsZero (H.obj X) → ∀ f : X ⟶ E n, f = 0) →
      ∀ f : M ⟶ ∐ E, ∃ n, f ≫ sigmaProj E n = 0) : Module.Finite R (H.obj M) := by
  classical
  refine Module.finite_of_forall_dfinsupp (H.obj M) fun I hI φ => ?_
  have (n : ULift.{w} ℕ) : Injective (I n) :=
    (Module.injective_iff_injective_object R (I n)).1 (hI n)
  choose E ε hε using fun n => exists_forall_bijectiveFrom (H := H) hG hdetect (I n)
  let S : ModuleCat.{w} R := ModuleCat.of R (Π₀ n, I n)
  have : Injective S :=
    (Module.injective_iff_injective_object R S).1 (Module.Injective.dfinsupp hI)
  let p (n) : S ⟶ I n := ModuleCat.ofHom (DFinsupp.lapply (M := fun n => I n) n)
  let q (n) : I n ⟶ S := ModuleCat.ofHom (DFinsupp.lsingle (M := fun n => I n) n)
  let hc := isColimitOfPreserves H (coproductIsCoproduct E)
  let δ : H.obj (∐ E) ⟶ S := hc.desc ⟨S, Discrete.natTrans fun n => ε n.as ≫ q n.as⟩
  have hδ (n) : H.map (Sigma.ι E n) ≫ δ = ε n ≫ q n := hc.fac _ ⟨n⟩
  have hp (n) : δ ≫ p n = H.map (sigmaProj E n) ≫ ε n := hc.hom_ext fun ⟨m⟩ => by
    change H.map (Sigma.ι E m) ≫ δ ≫ p n = H.map (Sigma.ι E m) ≫ H.map (sigmaProj E n) ≫ ε n
    rw [← assoc, hδ, assoc, ← H.map_comp_assoc]
    obtain rfl | h := eq_or_ne m n
    · rw [ι_sigmaProj_self, H.map_id, id_comp]
      have : q m ≫ p m = 𝟙 _ := by
        ext x
        exact DFinsupp.single_eq_same
      rw [this, comp_id]
    · rw [ι_sigmaProj_of_ne _ h, H.map_zero, zero_comp]
      have : q m ≫ p n = 0 := by
        ext x
        exact DFinsupp.single_eq_of_ne h.symm
      rw [this, comp_zero]
  -- the coproduct represents the maps to the direct sum
  have hS : ∀ X, bijectiveFrom H δ X := bijectiveFrom_of_generators hG hdetect fun i m => by
    refine ⟨fun f f' hff => sub_eq_zero.1 ?_, fun k => ?_⟩
    · have hf : H.map (f - f') ≫ δ = 0 := by
        rw [H.map_sub, Preadditive.sub_comp, sub_eq_zero]; exact hff
      obtain ⟨s, hs⟩ := (factorsFiniteSums.{w} C).le_shift m _ (hG i) E (f - f')
      rw [← hs, sigmaRestrict, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      have h : (f - f') ≫ sigmaProj E n = 0 := (hε n _).1 (by
        change H.map _ ≫ ε n = H.map 0 ≫ ε n
        rw [H.map_comp, assoc, ← hp, reassoc_of% hf, H.map_zero, zero_comp, zero_comp])
      rw [reassoc_of% h, zero_comp]
    · have := hfin i m
      obtain ⟨s, hs⟩ := exists_finset_forall_eq_zero k.hom
      choose g hg using fun n => (hε n ((G i)⟦m⟧)).2 (k ≫ p n)
      refine ⟨∑ n ∈ s, g n ≫ Sigma.ι E n, ?_⟩
      have h (n) : H.map (g n ≫ Sigma.ι E n) ≫ δ = k ≫ p n ≫ q n := by
        rw [H.map_comp, assoc, hδ, ← assoc, ← assoc]
        exact congrArg (· ≫ q n) (hg n)
      change H.map _ ≫ δ = k
      rw [H.map_sum, Preadditive.sum_comp, Finset.sum_congr rfl fun n _ => h n]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => DFinsupp.ext fun j => ?_)
      rw [ModuleCat.hom_sum, LinearMap.sum_apply, DFinsupp.finsetSum_apply]
      change ∑ n ∈ s, DFinsupp.single n (k.hom x n) j = k.hom x j
      by_cases hj : j ∈ s
      · rw [Finset.sum_eq_single_of_mem j hj fun n _ h => DFinsupp.single_eq_of_ne h.symm,
          DFinsupp.single_eq_same]
      · rw [hs j hj x]
        exact Finset.sum_eq_zero fun n hn => DFinsupp.single_eq_of_ne (by grind)
  obtain ⟨f, hf⟩ := (hS M).2 (ModuleCat.ofHom φ)
  obtain ⟨n, hn⟩ := hM E (fun n X hX f => (hε n X).1 (hX.eq_of_src _ _)) f
  have h : ModuleCat.ofHom φ ≫ p n = 0 := by
    rw [← hf]
    change (H.map f ≫ δ) ≫ p n = 0
    rw [assoc, hp, ← H.map_comp_assoc, hn, H.map_zero, zero_comp]
  exact ⟨n, fun x => ConcreteCategory.congr_hom h x⟩

end CategoryTheory.Triangulated
