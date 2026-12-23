/-
A complex linear map with kernel and cokernel of finite dimension has a complex framing.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingExistence
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Existence of complex framings

If a map commutes on its good unknowns with complex structures of source and target, its kernel
and cokernel are complex spaces.  So a complex basis of the cokernel and complex forms which give
complex coordinates on the kernel make the real border of a complex border a framing.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isComplexFraming_of_subset`: the complex framing, by
  given vectors and forms.
* `FarTopology.InstantonClosed.Cylinder.exists_isComplexFraming`: the complex framing.
* `FarTopology.InstantonClosed.Cylinder.neg_evalForms_pairI`: the evaluations allow it.
-/

open Set SingularInstanton InstantonFloer.Closed Module
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

section Algebra

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {JX : Module.End ℝ X}

/-- The first coordinate of an index of a pair. -/
theorem divNat_finProdFinEquiv {a b : ℕ} (d : Fin a) (r : Fin b) :
    (finProdFinEquiv (d, r)).divNat = d :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (d, r))

/-- Real coordinates on a complex coordinate space. -/
theorem bijective_pairCoords (a : ℕ) :
    Function.Bijective fun (c : Fin a → ℂ) (j : Fin (a * 2)) =>
      if (j.modNat : ℕ) = 0 then (c j.divNat).re else (c j.divNat).im := by
  refine ⟨fun c c' h => funext fun d => Complex.ext ?_ ?_, fun p => ⟨fun d =>
    ⟨p (finProdFinEquiv (d, 0)), p (finProdFinEquiv (d, 1))⟩, funext fun j => ?_⟩⟩
  · simpa [divNat_finProdFinEquiv] using congrFun h (finProdFinEquiv (d, 0))
  · simpa [divNat_finProdFinEquiv] using congrFun h (finProdFinEquiv (d, 1))
  · obtain ⟨⟨d, r⟩, rfl⟩ := finProdFinEquiv.surjective j
    fin_cases r <;> simp [divNat_finProdFinEquiv]

/-- The complex module of a complex structure. -/
@[implicit_reducible]
def complexModule (hJX : ∀ x, JX (JX x) = -x) : Module ℂ X :=
  Module.compHom X
    (Complex.lift ⟨JX, LinearMap.ext fun x => by simp [hJX]⟩ : ℂ →ₐ[ℝ] Module.End ℝ X).toRingHom

omit [FiniteDimensional ℝ X] in
/-- The action of the complex numbers. -/
theorem complexModule_smul (hJX : ∀ x, JX (JX x) = -x) (z : ℂ) (x : X) :
    letI := complexModule hJX
    z • x = z.re • x + z.im • JX x := by
  show (Complex.lift ⟨JX, _⟩ : ℂ →ₐ[ℝ] Module.End ℝ X) z x = _
  simp [Complex.liftAux_apply]

omit [FiniteDimensional ℝ X] in
/-- The real and complex actions are compatible. -/
theorem isScalarTower_complexModule (hJX : ∀ x, JX (JX x) = -x) :
    letI := complexModule hJX
    IsScalarTower ℝ ℂ X := by
  let := complexModule hJX
  exact ⟨fun r z x => by
    simp only [complexModule_smul, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_add,
      smul_smul]⟩

/-- A space with a complex structure has a real basis made of vectors and their multiples by
`i`. -/
theorem exists_bijective_pairs (hJX : ∀ x, JX (JX x) = -x) :
    ∃ (a : ℕ) (γ : Fin a → X), Function.Bijective fun p : Fin (a * 2) → ℝ =>
      ∑ j, p j • if (j.modNat : ℕ) = 0 then γ j.divNat else JX (γ j.divNat) := by
  let := complexModule hJX
  have := isScalarTower_complexModule hJX
  have : Module.Finite ℂ X := Module.Finite.of_restrictScalars_finite ℝ ℂ X
  let γ := finBasis ℂ X
  refine ⟨_, γ, ?_⟩
  convert γ.equivFun.symm.bijective.comp
    (Equiv.ofBijective _ (bijective_pairCoords _)).symm.bijective using 1
  funext p
  obtain ⟨c, rfl⟩ := (bijective_pairCoords (finrank ℂ X)).2 p
  rw [Function.comp_apply, Equiv.ofBijective_symm_apply_apply, Basis.equivFun_symm_apply,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [divNat_finProdFinEquiv, complexModule_smul hJX (c d) (γ d)]

/-- Forms that separate a space with a complex structure give, with their composites with the
structure, real coordinates. -/
theorem exists_bijective_pairForms (hJX : ∀ x, JX (JX x) = -x) (S : Set (Dual ℝ X))
    (hS : ∀ k, (∀ φ ∈ S, φ k = 0) → k = 0) :
    ∃ (b : ℕ) (φ : Fin b → Dual ℝ X), (∀ i, φ i ∈ S) ∧
      Function.Bijective fun (k : X) (i : Fin (b * 2)) =>
        if (i.modNat : ℕ) = 0 then φ i.divNat k else -φ i.divNat (JX k) := by
  let := complexModule hJX
  have := isScalarTower_complexModule hJX
  have : Module.Finite ℂ X := Module.Finite.of_restrictScalars_finite ℝ ℂ X
  set S' : Set (Dual ℂ X) := {Φ | ∃ φ ∈ S, ∀ k, Φ k = ⟨φ k, -φ (JX k)⟩}
  obtain ⟨b, Φ, hΦS, hΦ⟩ := exists_bijective_pi S' fun k hk => hS k fun φ hφ => by
    let Ψ : Dual ℂ X :=
      { toFun := fun k => ⟨φ k, -φ (JX k)⟩
        map_add' := fun x y => Complex.ext (map_add φ x y) (by simp; ring)
        map_smul' := fun z x => by
          rw [complexModule_smul hJX z x]
          exact Complex.ext (by simp) (by simp [hJX]; ring) }
    exact congrArg Complex.re (hk Ψ ⟨φ, hφ, fun k => rfl⟩)
  choose φ hφ hval using hΦS
  refine ⟨b, φ, hφ, ?_⟩
  convert (bijective_pairCoords b).comp hΦ using 1
  funext k i
  simp only [Function.comp_apply, LinearMap.pi_apply, hval]

end Algebra

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- **Complex framings by given vectors and forms.**  Let a map commute with complex structures on
its good unknowns and have kernel and cokernel of finite dimension.  It has a complex framing whose
vectors lie in `Ψ` and whose forms lie in `Q₁`, if vectors of `Ψ` span the cokernel, the forms in
`Q₁` separate the unknowns, and both are closed under the structures. -/
theorem exists_isComplexFraming_of_subset {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 Q₁ : Set (U → ℝ)} {Ψ : Set T}
    {D : U → T} {J : U → U} {JT : T → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hmaps : ∀ u ∈ U0, D u ∈ T0)
    (hker : ∃ K : Submodule ℝ U, FiniteDimensional ℝ K ∧ ∀ u ∈ U0, D u = 0 → u ∈ K)
    (hcoker : ∃ V : Submodule ℝ T, FiniteDimensional ℝ V ∧ V ≤ T0 ∧ (V : Set T) ⊆ Ψ ∧
      ∀ f ∈ T0, ∃ u ∈ U0, f - D u ∈ V)
    (hJ : IsLinearMap ℝ fun u : U0 => J u) (hJmaps : ∀ u ∈ U0, J u ∈ U0)
    (hJJ : ∀ u ∈ U0, J (J u) = -u)
    (hJT : IsLinearMap ℝ fun f : T0 => JT f) (hJTmaps : ∀ f ∈ T0, JT f ∈ T0)
    (hJTT : ∀ f ∈ T0, JT (JT f) = -f) (hcomm : ∀ u ∈ U0, D (J u) = JT (D u))
    (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : U0 => q u) (hΨ : ∀ f ∈ Ψ, JT f ∈ Ψ) (hQ₁ : Q₁ ⊆ Q0)
    (hsep : ∀ u ∈ U0, (∀ q ∈ Q₁, q u = 0) → u = 0)
    (hQJ : ∀ q ∈ Q₁, (fun u => -q (J u)) ∈ Q₁) :
    ∃ b : Border U T, b.IsComplexFraming D J JT U0 T0 Q0 ∧ (∀ j, b.ψ j ∈ Ψ) ∧
      ∀ i, (fun u => b.Q u i) ∈ Q₁ := by
  classical
  let D0 : U0 →ₗ[ℝ] T0 :=
    (hD.mk' (fun u : U0 => D u)).codRestrict T0 fun u => hmaps u u.2
  have hD0 : ∀ u : U0, (D0 u : T) = D u := fun u => rfl
  let J0 : Module.End ℝ U0 := (hJ.mk' _).codRestrict U0 fun u => hJmaps u u.2
  let JT0 : Module.End ℝ T0 := (hJT.mk' _).codRestrict T0 fun f => hJTmaps f f.2
  have hcomm0 : ∀ u, D0 (J0 u) = JT0 (D0 u) := fun u => Subtype.ext (hcomm u u.2)
  -- the kernel
  have hJker : ∀ u ∈ LinearMap.ker D0, J0 u ∈ LinearMap.ker D0 := fun u hu => by
    rw [LinearMap.mem_ker, hcomm0, LinearMap.mem_ker.1 hu, map_zero]
  obtain ⟨K, hK, hKmem⟩ := hker
  have hfinker : FiniteDimensional ℝ (LinearMap.ker D0) :=
    FiniteDimensional.of_injective
      ((U0.subtype ∘ₗ (LinearMap.ker D0).subtype).codRestrict K fun u =>
        hKmem _ u.1.2 (congrArg Subtype.val (LinearMap.mem_ker.1 u.2)))
      fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : K => (z : U)) h :))
  let S : Set (Dual ℝ (LinearMap.ker D0)) :=
    {φ | ∃ q ∈ Q₁, ∀ k : LinearMap.ker D0, φ k = q ((k : U0) : U)}
  obtain ⟨b, φ, hφS, hφ⟩ := exists_bijective_pairForms (X := LinearMap.ker D0)
    (JX := J0.restrict hJker) (fun x => Subtype.ext (Subtype.ext (hJJ _ x.1.2))) S fun k hk =>
      Subtype.ext (Subtype.ext (hsep _ k.1.2 fun q hq =>
        hk ((hQ q (hQ₁ hq)).mk' _ ∘ₗ (LinearMap.ker D0).subtype) ⟨q, hq, fun _ => rfl⟩))
  choose q hq hφq using hφS
  -- the cokernel
  obtain ⟨V, hV, hVle, hVΨ, hVmem⟩ := hcoker
  have hVsurj : Function.Surjective
      ((LinearMap.range D0).mkQ ∘ₗ Submodule.inclusion hVle) := fun z => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨u, hu, huV⟩ := hVmem f f.2
    refine ⟨⟨_, huV⟩, (Submodule.Quotient.eq _).2 ⟨-⟨u, hu⟩, Subtype.ext ?_⟩⟩
    simp [hD0]
  have hfincoker : FiniteDimensional ℝ (T0 ⧸ LinearMap.range D0) :=
    Module.Finite.of_surjective _ hVsurj
  have hrange : LinearMap.range D0 ≤ (LinearMap.range D0).comap JT0 := by
    rintro _ ⟨u, rfl⟩
    exact ⟨J0 u, hcomm0 u⟩
  obtain ⟨a, γ, hγ⟩ := exists_bijective_pairs
    (JX := (LinearMap.range D0).mapQ (LinearMap.range D0) JT0 hrange) fun x => by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.mapQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_neg]
      exact congrArg _ (Subtype.ext (hJTT _ f.2))
  choose v hv using fun d => hVsurj (γ d)
  let ψ : Fin a → T0 := fun d => Submodule.inclusion hVle (v d)
  have hψ : ∀ d, Submodule.Quotient.mk (ψ d) = γ d := hv
  let ψ' : Fin (a * 2) → T0 := fun j =>
    if (j.modNat : ℕ) = 0 then ψ j.divNat else JT0 (ψ j.divNat)
  let q' : Fin (b * 2) → U → ℝ := fun i =>
    if (i.modNat : ℕ) = 0 then q i.divNat else fun u => -q i.divNat (J u)
  have hψ' : ∀ j, (ψ' j : T) ∈ Ψ := fun j => by
    simp only [ψ']
    split_ifs
    exacts [hVΨ (v _).2, hΨ _ (hVΨ (v _).2)]
  have hq' : ∀ i, q' i ∈ Q₁ := fun i => by
    simp only [q']
    split_ifs
    exacts [hq _, hQJ _ (hq _)]
  have hb : Border.ofComplex JT a b (fun d => (ψ d : T)) (fun u d => ⟨q d u, -q d (J u)⟩) 0 =
      (⟨a * 2, b * 2, fun j => (ψ' j : T), fun u i => q' i u, 0⟩ : Border U T) := by
    have h1 : (fun j : Fin (a * 2) => if (j.modNat : ℕ) = 0 then (ψ j.divNat : T) else
        JT (ψ j.divNat)) = fun j => (ψ' j : T) := funext fun j => by
      simp only [ψ']
      split_ifs <;> rfl
    have h2 : (fun (u : U) (i : Fin (b * 2)) => if (i.modNat : ℕ) = 0 then
        (⟨q i.divNat u, -q i.divNat (J u)⟩ : ℂ).re else
        (⟨q i.divNat u, -q i.divNat (J u)⟩ : ℂ).im) = fun u i => q' i u :=
      funext fun u => funext fun i => by
        simp only [q']
        split_ifs <;> rfl
    rw [← h1, ← h2]
    refine congrArg (fun m => (⟨a * 2, b * 2, _, _, m⟩ : Border U T)) ?_
    ext i j
    simp
  refine ⟨_, ⟨a, b, _, _, _, hb.symm, fun u hu d => ?_,
    isFraming_of_bijective hD0 hQ ψ' q' (fun i => hQ₁ (hq' i)) ?_ ?_⟩, hψ', hq'⟩
  · have hneg : q d (-u) = -q d u := by
      simpa using (hQ _ (hQ₁ (hq d))).map_neg (⟨u, hu⟩ : U0)
    refine Complex.ext ?_ ?_ <;> simp [hJJ u hu, hneg]
  · convert hγ using 1
    funext p
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    simp only [ψ']
    split_ifs
    · rw [Submodule.mkQ_apply, hψ]
    · rw [Submodule.mkQ_apply, ← hψ, Submodule.mapQ_apply]
  · convert hφ using 1
    funext k i
    simp only [q']
    split_ifs
    · exact (hφq _ _).symm
    · exact congrArg Neg.neg (hφq _ (J0.restrict hJker k)).symm

/-- **Complex framings exist.**  A map which commutes with complex structures on its good
unknowns, has kernel and cokernel of finite dimension, and whose admitted forms separate and are
closed under composition with the structure, has a complex framing. -/
theorem exists_isComplexFraming {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {D : U → T} {J : U → U} {JT : T → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hmaps : ∀ u ∈ U0, D u ∈ T0)
    (hker : ∃ K : Submodule ℝ U, FiniteDimensional ℝ K ∧ ∀ u ∈ U0, D u = 0 → u ∈ K)
    (hcoker : ∃ V : Submodule ℝ T, FiniteDimensional ℝ V ∧ V ≤ T0 ∧
      ∀ f ∈ T0, ∃ u ∈ U0, f - D u ∈ V)
    (hJ : IsLinearMap ℝ fun u : U0 => J u) (hJmaps : ∀ u ∈ U0, J u ∈ U0)
    (hJJ : ∀ u ∈ U0, J (J u) = -u)
    (hJT : IsLinearMap ℝ fun f : T0 => JT f) (hJTmaps : ∀ f ∈ T0, JT f ∈ T0)
    (hJTT : ∀ f ∈ T0, JT (JT f) = -f) (hcomm : ∀ u ∈ U0, D (J u) = JT (D u))
    (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : U0 => q u)
    (hsep : ∀ u ∈ U0, (∀ q ∈ Q0, q u = 0) → u = 0)
    (hQJ : ∀ q ∈ Q0, (fun u => -q (J u)) ∈ Q0) :
    ∃ b : Border U T, b.IsComplexFraming D J JT U0 T0 Q0 :=
  let ⟨V, hV, hVle, hVmem⟩ := hcoker
  let ⟨b, hb, _⟩ := exists_isComplexFraming_of_subset hD hmaps hker
    ⟨V, hV, hVle, subset_univ _, hVmem⟩ hJ hJmaps hJJ hJT hJTmaps hJTT hcomm hQ
    (fun _ _ => mem_univ _) subset_rfl hsep hQJ
  ⟨b, hb⟩

/-- The evaluations are closed under composition with the complex structure, up to sign. -/
theorem neg_evalForms_pairI {M : Type*} {q : PairPath M → ℝ} (hq : q ∈ evalForms M) :
    (fun u => -q fun t => pairI (u t)) ∈ evalForms M := by
  obtain ⟨p, ⟨w₁, w₂⟩, rfl⟩ := hq
  refine ⟨p, (-w₂ 0, ![w₁, w₂ 2, -w₂ 1]), funext fun u => ?_⟩
  simp [pairI, Fin.sum_univ_three, inner_neg_left, inner_neg_right]
  ring

end FarTopology.InstantonClosed.Cylinder
