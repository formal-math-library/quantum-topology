import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Closing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelKoszul

/-!
# The classes of Koszul cycles in the cohomology of quotient stacks

If two edges of an open web are identified, then the classes of the strands of these edges agree. So
the cohomology of the new web is the Koszul homology of the differences of these classes on the
cohomology of the open web. Here this is an abstract relation between two theories. It respects the
coefficients of the powers of a class.

## Main definitions

* `WebsterWilliamson.koszulKernel`: the Koszul cycles of all internal degrees.
* `WebsterWilliamson.QuotientStack.FlagTheory.KoszulClasses`: the relation.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.KoszulClasses.exists_class`: every cycle has a class.
* `WebsterWilliamson.QuotientStack.FlagTheory.KoszulClasses.coefficient_mem`: coefficients.
-/

open CategoryTheory Soergel

noncomputable section

universe w

namespace WebsterWilliamson

section Algebra

variable {R : Type*} [CommRing R] {N : ℕ} {Y Y' X : Type*} [AddCommGroup Y] [Module R Y]
  [AddCommGroup Y'] [Module R Y'] [AddCommGroup X] [Module R X]

/-- Maps that commute with the operators commute with the Koszul differential. -/
theorem koszulMap_compLeft {θ : Fin N → Module.End R Y} {θ' : Fin N → Module.End R Y'}
    {g g' : Y →ₗ[R] Y'} (hg : ∀ s y, g' (θ s y) = θ' s (g y)) (x : Finset (Fin N) → Y) :
    koszulMap θ' (g.compLeft _ x) = g'.compLeft _ (koszulMap θ x) := by
  funext B
  rw [koszulMap_apply, LinearMap.compLeft_apply, Function.comp_apply, koszulMap_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, hg]; rfl

/-- The Koszul cycles of all internal degrees. -/
abbrev koszulKernel (θ : Fin N → Module.End R Y) (l : ℤ) : Submodule R (Finset (Fin N) → Y) :=
  koszulCycles θ (fun _ ↦ ⊤) l 0

theorem mem_koszulKernel {θ : Fin N → Module.End R Y} {l : ℤ} {x : Finset (Fin N) → Y} :
    x ∈ koszulKernel θ l ↔
      (∀ B : Finset (Fin N), (B.card : ℤ) ≠ l → x B = 0) ∧ koszulMap θ x = 0 := by
  simp [koszulCycles, mem_koszulChains]

/-- Maps that commute with the operators take cycles to cycles. -/
theorem compLeft_mem_koszulKernel {θ : Fin N → Module.End R Y} {θ' : Fin N → Module.End R Y'}
    {g : Y →ₗ[R] Y'} (hg : ∀ s y, g (θ s y) = θ' s (g y)) {l : ℤ} {x : Finset (Fin N) → Y}
    (hx : x ∈ koszulKernel θ l) : g.compLeft _ x ∈ koszulKernel θ' l := by
  rw [mem_koszulKernel] at hx ⊢
  exact ⟨fun B hB ↦ (congrArg g (hx.1 B hB)).trans (map_zero g),
    (koszulMap_compLeft hg x).trans ((congrArg (g.compLeft _) hx.2).trans (map_zero _))⟩

namespace IsKoszulHomology

variable {θ : Fin N → Module.End R Y} {P : ℤ → Submodule R Y} {Q : ℤ → Submodule R X} {l : ℤ}
  {C : Submodule R ((Finset (Fin N) → Y) × X)} (h : IsKoszulHomology θ P Q l C)

include h

/-- A Koszul cycle has one class. -/
theorem unique {x : Finset (Fin N) → Y} {y y' : X} (hy : (x, y) ∈ C) (hy' : (x, y') ∈ C) :
    y = y' :=
  sub_eq_zero.1 (h.eq_zero _ (by simpa using C.sub_mem hy hy'))

/-- Let sums `f` and `f'` of copies of modules respect the classes of Koszul cycles. Then the
coefficients respect the classes. -/
theorem exists_coefficients {X' E : Type*} {C' : Set ((Finset (Fin N) → Y') × X')}
    {c : E → Y →ₗ[R] Y'} {f : (E → Y') → Y} {f' : (E → X') → X} (hc : ∀ y, f (fun e ↦ c e y) = y)
    (hf : ∀ (x : E → Finset (Fin N) → Y') y, (∀ e, (x e, y e) ∈ C') →
      (fun B ↦ f fun e ↦ x e B, f' y) ∈ C) {x : Finset (Fin N) → Y} {y : X}
    (hx : ∀ e, ∃ v, ((c e).compLeft _ x, v) ∈ C') (hxy : (x, y) ∈ C) :
    ∃ v, f' v = y ∧ ∀ e, ((c e).compLeft _ x, v e) ∈ C' := by
  choose v hv using hx
  refine ⟨v, h.unique ?_ hxy, hv⟩
  have hx' : (fun B ↦ f fun e ↦ c e (x B)) = x := funext fun B ↦ hc (x B)
  exact hx' ▸ hf _ v hv

end IsKoszulHomology

end Algebra

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] {T₀ T : FlagTheory.{w} k R} (G₀ : T₀.Grading)
  (G : T.Grading) (N : ℕ) (l : ℤ)

/-- Let two families of characters agree after an inverse image, in a universal way. Then the
classes on the source are the classes of the Koszul cycles of degree `l` of the differences of the
products with these characters. -/
structure KoszulClasses where
  /-- The classes of the Koszul cycles. -/
  classes {U S : QuotientStack k} (φ : Map U S) (χ χ' : Fin N → Character S) :
    Submodule R ((Finset (Fin N) → T₀.H S) × T.H U)
  isKoszulHomology {U S : QuotientStack k} {φ : Map U S} {χ χ' : Fin N → Character S}
    (h : φ.IsClosing χ χ') (hS : S.IsOverOpenWeb) : IsKoszulHomology
      (fun s ↦ T₀.mul (χ s) - T₀.mul (χ' s)) (G₀.piece S) (G.piece U) l (classes φ χ χ')
  pull_mem {U S U' S' : QuotientStack k} {φ : Map U S} {φ' : Map U' S'}
    {χ χ' : Fin N → Character S} {ξ ξ' : Fin N → Character S'} (h : φ.IsClosing χ χ')
    (hS : S.IsOverOpenWeb) (h' : φ'.IsClosing ξ ξ') (hS' : S'.IsOverOpenWeb) {ψ : Map S S'}
    (hψ : ψ.IsSmooth) {ω : Map U U'} (hω : ω.IsSmooth) (hc : φ'.comp ω = ψ.comp φ)
    (hχ : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (ξ s).value A (ψ.onGroup A g) = (χ s).value A g)
    (hχ' : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
      (ξ' s).value A (ψ.onGroup A g) = (χ' s).value A g) {x : Finset (Fin N) → T₀.H S'} {y : T.H U'}
    (hxy : (x, y) ∈ classes φ' ξ ξ') : ((T₀.pull hψ).compLeft _ x, T.pull hω y) ∈ classes φ χ χ'
  mul_mem {U S : QuotientStack k} {φ : Map U S} {χ χ' : Fin N → Character S}
    (h : φ.IsClosing χ χ') (hS : S.IsOverOpenWeb) {ξ : Character S} {ξ' : Character U}
    (hξ : ∀ (A : Type) [CommRing A] [Algebra k A] (g : U.Group A),
      ξ.value A (φ.onGroup A g) = ξ'.value A g) {x : Finset (Fin N) → T₀.H S} {y : T.H U}
    (hxy : (x, y) ∈ classes φ χ χ') : ((T₀.mul ξ).compLeft _ x, T.mul ξ' y) ∈ classes φ χ χ'

namespace KoszulClasses

variable {G₀ G N l} (K : KoszulClasses G₀ G N l) {U S U' S' : QuotientStack k} {φ : Map U S}
  {φ' : Map U' S'} {χ χ' : Fin N → Character S} {ξ ξ' : Fin N → Character S'}
  (h : φ.IsClosing χ χ') (hS : S.IsOverOpenWeb) (h' : φ'.IsClosing ξ ξ') (hS' : S'.IsOverOpenWeb)
  {ψ : Map S S'} {hψ : ψ.IsSmooth} {ω : Map U U'} {hω : ω.IsSmooth} (hc : φ'.comp ω = ψ.comp φ)
  (hχ : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
    (ξ s).value A (ψ.onGroup A g) = (χ s).value A g)
  (hχ' : ∀ s (A : Type) [CommRing A] [Algebra k A] (g : S.Group A),
    (ξ' s).value A (ψ.onGroup A g) = (χ' s).value A g) {η : Character S} {η' : Character U}
  (hη : ∀ (A : Type) [CommRing A] [Algebra k A] (g : U.Group A),
    η.value A (φ.onGroup A g) = η'.value A g) {n : ℕ}
  (b₀ : Function.Bijective (T₀.powerSum hψ η n)) (b : Function.Bijective (T.powerSum hω η' n))

include h hS in
/-- Every Koszul cycle has a class. -/
theorem exists_class {x : Finset (Fin N) → T₀.H S}
    (hx : x ∈ koszulKernel (fun s ↦ T₀.mul (χ s) - T₀.mul (χ' s)) l) :
    ∃ y, (x, y) ∈ K.classes φ χ χ' := by
  rw [mem_koszulKernel] at hx
  choose s hs using fun B ↦ Internal.exists_finset_sum_proj _ (G₀.isInternal S) (x B)
  have h₁ (p : ℤ) : (G₀.proj S p).compLeft _ x ∈ koszulCycles
      (fun s ↦ T₀.mul (χ s) - T₀.mul (χ' s)) (G₀.piece S) l (p + 2 * l) := by
    refine ⟨mem_koszulChains.2 fun B ↦ ⟨fun _ ↦ ?_, fun hB ↦ ?_⟩, LinearMap.mem_ker.2 ?_⟩
    · rw [add_sub_cancel_right]
      exact G₀.proj_mem p (x B)
    · exact (congrArg (G₀.proj S p) (hx.1 B hB)).trans (map_zero _)
    · refine (koszulMap_compLeft (g' := G₀.proj S (p + 2)) (fun s z ↦ ?_) x).trans
        ((congrArg _ hx.2).trans (map_zero _))
      exact G₀.proj_add_apply (fun p z hz ↦ sub_mem (G₀.mul_mem _ hz) (G₀.mul_mem _ hz)) p z
  choose y _ hy using fun p ↦ (K.isKoszulHomology h hS).exists_class _ _ (h₁ p)
  let t := Finset.univ.biUnion s
  refine ⟨∑ p ∈ t, y p, ?_⟩
  convert (K.classes φ χ χ').sum_mem fun p (_ : p ∈ t) ↦ hy p using 1
  refine Prod.ext (funext fun B ↦ ?_) ?_
  · rw [Prod.fst_sum, Finset.sum_apply]
    refine (hs B).trans (Finset.sum_subset (Finset.subset_biUnion_of_mem s (Finset.mem_univ B))
      fun p _ hp ↦ ?_)
    rw [hs B, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hpi : p ≠ i := fun h ↦ hp (h ▸ hi)
    exact Internal.proj_of_mem_ne _ _ hpi (Internal.proj_mem _ _ i _)
  · rw [Prod.snd_sum]

include h hS h' hS' hc hχ hχ' hη in
/-- The coefficients of the powers of a class respect the classes of the Koszul cycles. -/
theorem coefficient_mem (i : Fin n) {x : Finset (Fin N) → T₀.H S} {y : T.H U}
    (hx : x ∈ koszulKernel (fun s ↦ T₀.mul (χ s) - T₀.mul (χ' s)) l)
    (hxy : (x, y) ∈ K.classes φ χ χ') :
    ((coefficient b₀ i).compLeft _ x, coefficient b i y) ∈ K.classes φ' ξ ξ' := by
  have hc₀ (s : Fin N) (i : Fin n) (z : T₀.H S) :
      coefficient b₀ i ((T₀.mul (χ s) - T₀.mul (χ' s)) z) =
        (T₀.mul (ξ s) - T₀.mul (ξ' s)) (coefficient b₀ i z) := by
    have h₁ (χ : Character S) (ξ : Character S') (h : ∀ (A : Type) [CommRing A] [Algebra k A]
        (g : S.Group A), ξ.value A (ψ.onGroup A g) = χ.value A g) :
        coefficient b₀ i (T₀.mul χ z) = T₀.mul ξ (coefficient b₀ i z) :=
      coefficient_map b₀ b₀ (T₀.mul χ).toAddMonoidHom (T₀.mul ξ).toAddMonoidHom
        (fun y ↦ (T₀.pull_mul hψ h y).symm) (fun z ↦ LinearMap.congr_fun (T₀.commute _ _).eq z) i z
    rw [LinearMap.sub_apply, map_sub, h₁ _ _ (hχ s), h₁ _ _ (hχ' s), LinearMap.sub_apply]
  have hpow (i : ℕ) {x : Finset (Fin N) → T₀.H S} {y : T.H U} (hxy : (x, y) ∈ K.classes φ χ χ') :
      ((T₀.mul η ^ i).compLeft _ x, (T.mul η' ^ i) y) ∈ K.classes φ χ χ' := by
    induction i with
    | zero => exact hxy
    | succ i ih =>
      rw [pow_succ', pow_succ']
      exact K.mul_mem h hS hη ih
  have hsum (x : Fin n → Finset (Fin N) → T₀.H S') (v : Fin n → T.H U')
      (hxv : ∀ i, (x i, v i) ∈ K.classes φ' ξ ξ') :
      (fun B ↦ T₀.powerSum hψ η n fun i ↦ x i B, T.powerSum hω η' n v) ∈ K.classes φ χ χ' := by
    have := (K.classes φ χ χ').sum_mem fun i (_ : i ∈ Finset.univ) ↦
      hpow i.1 (K.pull_mem h hS h' hS' hψ hω hc hχ hχ' (hxv i))
    convert this using 1
    refine Prod.ext (funext fun B ↦ ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      exact T₀.powerSum_apply ..
    · rw [Prod.snd_sum, T.powerSum_apply]
  obtain ⟨v, rfl, hv⟩ := (K.isKoszulHomology h hS).exists_coefficients
    (LinearEquiv.ofBijective _ b₀).apply_symm_apply hsum
      (fun i ↦ K.exists_class h' hS' (compLeft_mem_koszulKernel (fun s z ↦ hc₀ s i z) hx)) hxy
  rw [coefficient_powerSum]
  exact hv i

include h hS in
/-- The products with polynomials in the classes of characters respect the classes of the Koszul
cycles. -/
theorem eval_mem {κ : Type} {η : κ → Character S} {η' : κ → Character U}
    (hη : ∀ i (A : Type) [CommRing A] [Algebra k A] (g : U.Group A),
      (η i).value A (φ.onGroup A g) = (η' i).value A g) (p : MvPolynomial κ R)
    {x : Finset (Fin N) → T₀.H S} {y : T.H U} (hxy : (x, y) ∈ K.classes φ χ χ') :
    ((T₀.eval η p).compLeft _ x, T.eval η' p y) ∈ K.classes φ χ χ' := by
  induction p using MvPolynomial.induction_on generalizing x y with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact (K.classes φ χ χ').smul_mem r hxy
  | add p q hp hq =>
    rw [map_add, map_add]
    exact (K.classes φ χ χ').add_mem (hp hxy) (hq hxy)
  | mul_X p i hp =>
    rw [map_mul, map_mul, eval_X, eval_X]
    exact hp (K.mul_mem h hS (hη i) hxy)

end KoszulClasses

end QuotientStack.FlagTheory

end WebsterWilliamson
