import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.PivotWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightComponents

/-!
# Maps between theories of cohomology

Let additive maps between the cohomology of quotient stacks in two theories commute with inverse
images, with the products with the classes of characters and with the direct images for pivots. Then
they commute with the maps of the letters of a coloured braid word. Examples are the extension of
the scalars and the inclusion of generalised eigenspaces.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory.Hom`: maps between two theories.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.Hom.app_letterMap`: they commute with the maps of the
  letters.
* `WebsterWilliamson.QuotientStack.FlagTheory.letterMap_baseChange`,
  `WebsterWilliamson.QuotientStack.FlagTheory.coe_letterMap_part`: the two examples.
-/

open MvPolynomial Soergel TensorProduct

noncomputable section

universe w

namespace WebsterWilliamson

namespace QuotientStack.FlagTheory

section

variable {k R R' : Type} [CommRing k] [CommRing R] [CommRing R']

/-- Additive maps between two theories that commute with inverse images and with the products with
the classes of characters. -/
structure Hom (T : FlagTheory.{w} k R) (T' : FlagTheory.{w} k R') where
  /-- The map for a quotient stack. -/
  app (S : QuotientStack k) : T.H S →+ T'.H S
  app_pull {S S' : QuotientStack k} {φ : Map S S'} (hφ : φ.IsSmooth) (x : T.H S') :
    app S (T.pull hφ x) = T'.pull hφ (app S' x)
  app_mul {S : QuotientStack k} (χ : Character S) (x : T.H S) :
    app S (T.mul χ x) = T'.mul χ (app S x)

namespace Hom

variable {T : FlagTheory.{w} k R} {T' : FlagTheory.{w} k R'} (f : T.Hom T') {S S' : QuotientStack k}

theorem app_mul_pow (χ : Character S) (n : ℕ) (x : T.H S) :
    f.app S ((T.mul χ ^ n) x) = (T'.mul χ ^ n) (f.app S x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, f.app_mul]

theorem app_eval_monomial {κ : Type} [Fintype κ] (χ : κ → Character S) (e : κ → ℕ) (x : T.H S) :
    f.app S (T.eval χ (∏ i, X i ^ e i) x) = T'.eval χ (∏ i, X i ^ e i) (f.app S x) := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, map_pow, map_pow, eval_X, eval_X, f.app_mul_pow, ih]

theorem app_coefficient {φ : Map S S'} {hφ : φ.IsSmooth} {χ : Character S} {n : ℕ}
    (h : Function.Bijective (T.powerSum hφ χ n)) (h' : Function.Bijective (T'.powerSum hφ χ n))
    (i : Fin n) (x : T.H S) :
    f.app S' (coefficient h i x) = coefficient h' i (f.app S x) := by
  obtain ⟨y, rfl⟩ := h.2 x
  have key : f.app S (T.powerSum hφ χ n y) = T'.powerSum hφ χ n fun i ↦ f.app S' (y i) := by
    simp only [powerSum_apply, map_sum, app_mul_pow, f.app_pull]
  rw [key, coefficient_powerSum, coefficient_powerSum]

variable {N : ℕ} (W : Web N) [Finite W.Vertex] [Finite W.Edge] (x : W.Edge)

theorem app_splitImage (p : Fin N) (y) :
    f.app _ (T.splitImage W x p y) = T'.splitImage W x p (f.app _ y) :=
  f.app_coefficient _ (T'.bijective_powerSum_fromSplitOff W x p) _ y

theorem app_constantTerm (y) :
    f.app _ (T.constantTerm W x y) = T'.constantTerm W x (f.app _ y) := by
  obtain ⟨z, rfl⟩ := (T.bijective_edgeMap rfl).2 y
  have h₀ : 0 ∈ blockExponents (W.edge x) := by simp [mem_blockExponents]
  have key : f.app _ (T.edgeMap W x (blockExponents (W.edge x)) z) =
      T'.edgeMap W x (blockExponents (W.edge x)) fun e ↦ f.app _ (z e) := by
    simp only [edgeMap_apply, map_sum, monomialOf, app_eval_monomial, f.app_pull]
  rw [key, T.constantTerm_edgeMap rfl h₀, T'.constantTerm_edgeMap rfl h₀]

end Hom

end

section Letters

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} (Z : LevelWebs μ w)
  {k R R' : Type} [Field k] [CommRing R] [CommRing R'] {T : FlagTheory.{w} k R}
  {T' : FlagTheory.{w} k R'}

/-- The maps of the letters commute with maps between two theories. -/
theorem Hom.app_letterMap (f : T.Hom T') {D : T.PivotImage} {D' : T'.PivotImage}
    (h : ∀ {V : Web (∑ r, μ r)} (p : V.Pivot) (hp : Function.Injective (V.edge (V.left p.vertex)))
      (y : T.H (p.web.stack k)), f.app _ (D.push p hp y) = D'.push p hp (f.app _ y))
    (t : Fin w.length) (I J : Levels μ w) (x) :
    f.app _ (Z.letterMap D t I J x) = Z.letterMap D' t I J (f.app _ x) := by
  unfold LevelWebs.letterMap letterMap
  split_ifs with _ hI hI
  · let m := Z.move hI
    refine (f.app_splitImage _ _ _ _).trans (congrArg (T'.splitImage _ m.leftEdge m.index) ?_)
    refine (f.app_splitImage m.leftWeb m.rightEdge _ _).trans
      (congrArg (T'.splitImage m.leftWeb m.rightEdge m.index) ?_)
    refine (f.app_constantTerm m.web m.leftEdge _).trans
      (congrArg (T'.constantTerm m.web m.leftEdge) ?_)
    exact (h _ _ _).trans (congrArg (D'.push _ _) (f.app_pull m.isSmooth_flagTarget x))
  · exact map_zero _
  · let m := Z.move hI
    exact (f.app_coefficient (m.bijective_powerSum T) (m.bijective_powerSum T') _ _).trans
      (congrArg (coefficient _ _) (f.app_pull (m.isSmooth_toSource k) x))
  · exact map_zero _

variable (K : Type) [CommRing K] [Algebra R K]

/-- The maps of the letters after an extension of the scalars. -/
theorem letterMap_baseChange (D : T.PivotImage) (t : Fin w.length) (I J : Levels μ w)
    (x : K ⊗[R] T.H ((Z.web I).stack k)) :
    Z.letterMap (D.baseChange K) t I J x = (Z.letterMap D t I J).baseChange K x := by
  let f : T.Hom (T.baseChange K) :=
    { app S := (TensorProduct.mk R K (T.H S) 1).toAddMonoidHom
      app_pull _ _ := rfl
      app_mul _ _ := rfl }
  let F : K ⊗[R] T.H ((Z.web I).stack k) →ₗ[K] K ⊗[R] T.H ((Z.web J).stack k) :=
    Z.letterMap (D.baseChange K) t I J
  refine LinearMap.congr_fun (f := F) (AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (LinearMap.ext fun x ↦ ?_))) x
  exact (f.app_letterMap Z (fun _ _ _ ↦ rfl) t I J x).symm

/-- The maps of the letters on the sums of generalised eigenspaces. -/
theorem coe_letterMap_part {φ : T.Endomorphism} {D : T.PivotImage}
    (h : ∀ {V : Web (∑ r, μ r)} (p : V.Pivot) (hp : Function.Injective (V.edge (V.left p.vertex)))
      (y : T.H (p.web.stack k)), D.push p hp (φ.app _ y) = φ.app _ (D.push p hp y)) (A : Set R)
    (t : Fin w.length) (I J : Levels μ w) (x : (φ.part A).H ((Z.web I).stack k)) :
    (Z.letterMap (D.part h A) t I J x).1 = Z.letterMap D t I J x.1 :=
  let f : (φ.part A).Hom T :=
    { app S := (eigenvaluePart (φ.app S) A).subtype.toAddMonoidHom
      app_pull _ _ := rfl
      app_mul _ _ := rfl }
  f.app_letterMap Z (fun _ _ _ ↦ rfl) t I J x

end Letters

section Part

variable {k R : Type} [CommRing k] [CommRing R] (K : Type) [CommRing K] [Algebra R K]
  {T : FlagTheory.{w} k R} {φ : T.Endomorphism} {G : T.Grading} {S : QuotientStack k} {p : ℤ}

/-- An injective map onto the part of one degree gives one for generalised eigenspaces. -/
theorem exists_partMap (h : ∀ S p, ∀ x ∈ G.piece S p, φ.app S x ∈ G.piece S p)
    {M : Type*} [AddCommGroup M] [Module R M] {Φ : Module.End R M} {ψ : M →ₗ[R] T.H S}
    (hψ : Function.Injective ψ) (hr : LinearMap.range ψ = G.piece S p)
    (hΦ : ∀ x, ψ (Φ x) = φ.app S (ψ x)) (A : Set K) :
    ∃ ψ' : eigenvaluePart (Φ.baseChange K) A →ₗ[K] ((φ.baseChange K).part A).H S,
      (∀ x, (ψ' x).1 = ψ.baseChange K x.1) ∧ Function.Injective ψ' ∧
        LinearMap.range ψ' = ((G.baseChange K).part (φ := φ.baseChange K)
          (fun S p _ ↦ baseChange_apply_mem (h S p)) A).piece S p := by
  let g : T.H S →ₗ[R] M := (LinearEquiv.ofInjective ψ hψ).symm.toLinearMap ∘ₗ
    (G.proj S p).codRestrict _ fun x ↦ hr ▸ G.proj_mem p x
  have h₁ (x) : ψ (g x) = G.proj S p x :=
    congrArg Subtype.val ((LinearEquiv.ofInjective ψ hψ).apply_symm_apply _)
  have h₂ (x) : g (ψ x) = x :=
    hψ ((h₁ _).trans (Grading.proj_of_mem (hr ▸ LinearMap.mem_range_self ψ x)))
  have h₃ (x) : g (φ.app S x) = Φ (g x) := hψ <| by
    rw [h₁, hΦ, h₁]
    exact Internal.proj_comm _ (G.isInternal S) _ (h S) p x
  have h₄ (x : K ⊗[R] M) : g.baseChange K (ψ.baseChange K x) = x := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show g ∘ₗ ψ = .id from
      LinearMap.ext h₂, LinearMap.baseChange_id, LinearMap.id_apply]
  have h₅ (z : K ⊗[R] G.piece S p) :
      ψ.baseChange K (g.baseChange K ((G.piece S p).subtype.baseChange K z)) =
        (G.piece S p).subtype.baseChange K z := by
    induction z with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a x => exact congrArg (a ⊗ₜ[R] ·) ((h₁ x.1).trans (Grading.proj_of_mem x.2))
  let Ψ : K ⊗[R] M →ₗ[K] (T.baseChange K).H S := ψ.baseChange K
  let Γ : (T.baseChange K).H S →ₗ[K] K ⊗[R] M := g.baseChange K
  refine ⟨Ψ.restrict fun _ ↦ apply_mem_eigenvaluePart (baseChange_apply_apply hΦ),
    fun _ ↦ rfl, fun x y hxy ↦ Subtype.ext ?_, le_antisymm ?_ fun y hy ↦ ?_⟩
  · have := congrArg (fun z ↦ Γ z.1) hxy
    exact (h₄ _).symm.trans (this.trans (h₄ _))
  · rintro _ ⟨x, rfl⟩
    refine baseChange_apply_mem (p := ⊤) (fun x _ ↦ hr ▸ LinearMap.mem_range_self ψ x) ?_
    rw [Submodule.baseChange_top]
    trivial
  · obtain ⟨z, hz⟩ : y.1 ∈ (G.piece S p).baseChange K := hy
    exact ⟨⟨Γ y.1, apply_mem_eigenvaluePart (baseChange_apply_apply h₃) y.2⟩,
      Subtype.ext ((congrArg (Ψ ∘ Γ) hz.symm).trans ((h₅ z).trans hz))⟩

end Part

end QuotientStack.FlagTheory

end WebsterWilliamson
