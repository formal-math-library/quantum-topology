/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.OblomkovRozansky.ReducedKernel
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerEquivalence

/-!
# The convolution on the reduced space

The Knörrer reduction takes the push-forward of a factorization along `π₁₃ : 𝒳_3 → 𝒳_2` to that of
its kernel along `π̄₁₃ : 𝒳̄_3 → 𝒳̄_2`.  So the Knörrer functor takes the convolution on the reduced
space to the convolution on `𝒳_2`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `FurtherTheory.knorrerReductionPush`: the isomorphism of the two push-forwards.

## Main results

* `FurtherTheory.nonempty_knorrerFunctor_reducedKernel`: the convolution as a value of the Knörrer
  functor.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ} {T : BorelSpace Unit unitFunctions n 3} {Q : T.Projection (reducedSpace n)}
  {g₁₂ : Q.fibre.Point ≃ GL (Fin n) ℂ} (K : MixedFactorization (configurationSpace n 3)
    fun z => potential n ((proj13 n).toMorphism.toFun z))

/-! ### The fibres -/

/-- The point `(g, A)` of the fibre of `π₁₃`. -/
def flagPoint (g : GL (Fin n) ℂ) (A : strictUpper n) : (proj13 n).fibre.Point :=
  (⟨⟨0, fun _ => g, fun _ => A.1, fun _ => A.2⟩, rfl⟩ : flagFibre n)

theorem flagPoint_smul (hQ : IsTripleProjection Q g₁₂) (h : EquivGroup Unit n 3)
    (y : Q.fibre.Point) (A : (secondUpper n).Point) :
    flagPoint (g₁₂ (h • y)) (h • A) = (tripleSlice hQ).groupHom h • flagPoint (g₁₂ y) A := by
  refine Subtype.ext (ConfigPoint.ext ?_ (funext fun _ => ?_) rfl)
  · show (0 : Matrix (Fin n) (Fin n) ℂ) = (_ : ℂ) • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _)
    simp
  · exact hQ.smul h y

theorem proj13_triplePoint (r : ReducedPoint n) (g : GL (Fin n) ℂ) (A₁ A₂ : strictUpper n) :
    (proj13 n).equiv (triplePoint r g A₁ A₂) = (slicePoint r A₁, flagPoint g A₂) :=
  Prod.ext (ConfigPoint.ext rfl (funext fun k => by fin_cases k <;> rfl)
    (funext fun k => by fin_cases k <;> rfl)) rfl

theorem comp_flagPoint_mem (hQ : IsTripleProjection Q g₁₂)
    {a : (proj13 n).fibre.Point → ℂ} (ha : a ∈ (proj13 n).fibre.ring) :
    (fun q : Q.fibre.Point × strictUpper n => a (flagPoint (g₁₂ q.1) q.2)) ∈
      prodRing Q.fibre.ring (strictRing n) := by
  obtain ⟨b, hb, rfl⟩ := ha
  have hg (a) (ha : a ∈ regularFunctions (Fin n) ℂ) :
      (fun q : Q.fibre.Point × strictUpper n => a (g₁₂ q.1)) ∈
        prodRing Q.fibre.ring (strictRing n) := fst_mem_prodRing ((hQ.regular a).1 ha)
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
    · exact Subalgebra.zero_mem _
    · exact hg _ (Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩))
    · exact hg _ (Algebra.subset_adjoin (Or.inr rfl))
    · exact snd_mem_prodRing (entry_mem_strictRing i j)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The coordinates of a point of the fibre of `π₁₃`. -/
def flagCoordinates (g₁₂ : Q.fibre.Point ≃ GL (Fin n) ℂ) (p : (proj13 n).fibre.Point) :
    Q.fibre.Point × strictUpper n :=
  let q : flagFibre n := p
  (g₁₂.symm (q.1.g 0), ⟨q.1.Y 0, q.1.Y_strict 0⟩)

theorem flagPoint_flagCoordinates (p : (proj13 n).fibre.Point) :
    flagPoint (g₁₂ (flagCoordinates g₁₂ p).1) (flagCoordinates g₁₂ p).2 = p := by
  refine Subtype.ext (ConfigPoint.ext p.2.symm (funext fun k => ?_) (funext fun k => ?_))
  · rw [Subsingleton.elim k 0]
    exact g₁₂.apply_symm_apply _
  · rw [Subsingleton.elim k 0]
    rfl

theorem flagCoordinates_flagPoint (y : Q.fibre.Point) (A : strictUpper n) :
    flagCoordinates g₁₂ (flagPoint (g₁₂ y) A) = (y, A) :=
  Prod.ext (g₁₂.symm_apply_apply y) rfl

theorem comp_flagCoordinates_mem (hQ : IsTripleProjection Q g₁₂)
    {a : Q.fibre.Point × strictUpper n → ℂ} (ha : a ∈ prodRing Q.fibre.ring (strictRing n)) :
    (fun p => a (flagCoordinates g₁₂ p)) ∈ (proj13 n).fibre.ring := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · have key (c) (hc : c ∈ regularFunctions (Fin n) ℂ) :
          (fun z : ConfigPoint n 1 => c (z.g 0)) ∈ configRing n 1 := by
        induction hc using Algebra.adjoin_induction with
        | mem y hy =>
          rcases hy with ⟨p, rfl⟩ | rfl
          exacts [g_mem_configRing 0 p.1 p.2, detInv_mem_configRing 0]
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
        | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
      exact ⟨_, key _ ((hQ.regular fun g => a (g₁₂.symm g)).2 (by simpa using ha)), rfl⟩
    · refine ⟨fun z => b ⟨z.Y 0, z.Y_strict 0⟩, ?_, rfl⟩
      change (fun z : ConfigPoint n 1 => b ⟨z.Y 0, z.Y_strict 0⟩) ∈ configRing n 1
      induction hb using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨p, rfl⟩ := hy
        exact Y_mem_configRing 0 p.1 p.2
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

section FibreModule

variable {ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S' : BorelSpace G R₀ n (ℓ + 1)}
  {S : BorelSpace G R₀ n ℓ} (P : S'.Projection S) {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W} {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)}

/-- A regular map to the forms on the fibre has values that are regular on the product. -/
theorem uncurry_fibreModule {f : Z → P.fibreModule ρ} (hf : f ∈ regularMaps R (P.fibreModule ρ))
    (V : Finset (Root n 1)) : (fun q : Z × P.fibre.Point => (f q.1).1 V q.2) ∈
      regularMaps (prodRing R P.fibre.ring) W :=
  regularMaps_induction (P := fun f : Z → P.fibreModule ρ => (fun q : Z × P.fibre.Point =>
      (f q.1).1 V q.2) ∈ regularMaps (prodRing R P.fibre.ring) W) hf
    (fun _ ha v => smul_mem_regularMaps (fst_mem_prodRing ha)
      (comp_mem_regularMaps Prod.snd (fun _ => snd_mem_prodRing) (v.2.1 V))) fun _ _ => add_mem

/-- Values that are regular on the product give a regular map to the forms on the fibre. -/
theorem curry_fibreModule {f : Finset (Root n 1) → Z × P.fibre.Point → W}
    (hf : ∀ V, f V ∈ regularMaps (prodRing R P.fibre.ring) W)
    (hi : ∀ z, (fun V y => f V (z, y)) ∈ P.fibreModule ρ) :
    (fun z => (⟨fun V y => f V (z, y), hi z⟩ : P.fibreModule ρ)) ∈
      regularMaps R (P.fibreModule ρ) :=
  codRestrict_mem_regularMaps (f := fun z V y => f V (z, y))
    (regularMaps_pi fun V => curry_vec_mem_regularMaps (hf V)) hi

end FibreModule

theorem tripleFibre_mem (hQ : IsTripleProjection Q g₁₂)
    (u : fibreMaps n ((proj13 n).fibreModule K.rep)) (V : Finset (Root n 1)) :
    (fun q : (Q.fibre.Point × strictUpper n) × strictUpper n =>
      (u.1 q.2).1 V (flagPoint (g₁₂ q.1.1) q.1.2)) ∈
        regularMaps (prodRing (prodRing Q.fibre.ring (strictRing n)) (strictRing n)) K.carrier :=
  comp_mem_regularMaps (fun q : (Q.fibre.Point × strictUpper n) × strictUpper n =>
      (q.2, flagPoint (g₁₂ q.1.1) q.1.2))
    (fun _ ha => comp_prodRing_mem ha (fun _ => snd_mem_prodRing)
      fun _ hb => fst_mem_prodRing (comp_flagPoint_mem hQ hb))
    (uncurry_fibreModule (proj13 n) u.2 V)

theorem tripleFibre_symm_mem (hQ : IsTripleProjection Q g₁₂)
    (v : Q.fibreModule (reducedKernel K hQ).rep) (V : Finset (Root n 1)) :
    (fun q : strictUpper n × (proj13 n).fibre.Point =>
      ((v.1 V (flagCoordinates g₁₂ q.2).1).1 (flagCoordinates g₁₂ q.2).2).1 q.1) ∈
        regularMaps (prodRing (strictRing n) (proj13 n).fibre.ring) K.carrier :=
  comp_mem_regularMaps (fun q : strictUpper n × (proj13 n).fibre.Point =>
      (flagCoordinates g₁₂ q.2, q.1))
    (fun _ ha => comp_prodRing_mem ha
      (fun _ hb => snd_mem_prodRing (comp_flagCoordinates_mem hQ hb)) fun _ => fst_mem_prodRing)
    (uncurry_mem_regularMaps (uncurry_mem_regularMaps (v.2.1 V)))

/-- The torus of the forgotten copy. -/
theorem groupHom_copyTorus (hQ : IsTripleProjection Q g₁₂) (c : Fin n → ℂˣ) :
    (tripleSlice hQ).groupHom (strongIncl Unit n 3 (copyTorus Unit 1 c)) =
      strongIncl (GL (Fin n) ℂ) n 3 (copyTorus (GL (Fin n) ℂ) 1 c) :=
  Prod.ext (congrArg Subtype.val (map_one borelDiag)) rfl

theorem copyTorus_smul_firstUpper (c : Fin n → ℂˣ) (A : (firstUpper n).Point) :
    (strongIncl Unit n 3 (copyTorus Unit 1 c))⁻¹ • A = A := by
  set τ := strongIncl Unit n 3 (copyTorus Unit 1 c)
  have e : τ.2.1 0 = 1 := map_one borelDiag
  refine inv_smul_eq_iff.2 (Subtype.ext ?_)
  show A.1 = ((1 ^ 2 * 1 ^ 2 : ℂˣ) : ℂ) •
    ((τ.2.1 0 : GL (Fin n) ℂ).val * A.1 * ((τ.2.1 0 : GL (Fin n) ℂ)⁻¹).val)
  rw [e]
  simp

/-- The action of the torus of the forgotten copy on the forms on both fibres. -/
theorem torusAction_tripleFibre (hQ : IsTripleProjection Q g₁₂) (c : Fin n → ℂˣ)
    (v : Finset (Root n 1) → Q.fibre.Point → (reducedKernel K hQ).carrier)
    (w : strictUpper n → Finset (Root n 1) → (proj13 n).fibre.Point → K.carrier)
    (h : ∀ V y A₂ A₁, ((v V y).1 A₂).1 A₁ = w A₁ V (flagPoint (g₁₂ y) A₂))
    (V : Finset (Root n 1)) (y : Q.fibre.Point) (A₂ : (secondUpper n).Point)
    (A₁ : (firstUpper n).Point) : ((Q.torusAction (reducedKernel K hQ).rep c v V y).1 A₂).1 A₁ =
      (proj13 n).torusAction K.rep c (w A₁) V (flagPoint (g₁₂ y) A₂) := by
  have hm : monomialWeight Unit (V.map (Root.inner 1)) (copyTorus Unit (1 : Fin 3) c) =
      monomialWeight (GL (Fin n) ℂ) (V.map (Root.inner 1))
        (copyTorus (GL (Fin n) ℂ) (1 : Fin 3) c) := by
    simp only [monomialWeight, MonoidHom.finsetProd_apply]
    rfl
  simp only [Projection.torusAction, hQ.copy_eq]
  set τ := strongIncl Unit n 3 (copyTorus Unit 1 c) with hτ
  show (monomialWeight Unit (V.map (Root.inner 1)) (copyTorus Unit (1 : Fin 3) c) : ℂ) •
    topCharacter n (restrictHom Unit n (Fin.succAboveOrderEmb 1) τ) •
      K.rep ((tripleSlice hQ).groupHom τ) (((v V (τ⁻¹ • y)).1 (τ⁻¹ • A₂)).1 (τ⁻¹ • A₁)) = _
  rw [h, flagPoint_smul hQ, hτ, copyTorus_smul_firstUpper, restrictHom_copyTorus, map_one, one_smul,
    hm, map_inv, groupHom_copyTorus]
  rfl

theorem tripleFibre_symm_invariant (hQ : IsTripleProjection Q g₁₂)
    (v : Q.fibreModule (reducedKernel K hQ).rep) (A₁ : strictUpper n) :
    (fun V p => ((v.1 V (flagCoordinates g₁₂ p).1).1 (flagCoordinates g₁₂ p).2).1 A₁) ∈
      (proj13 n).fibreModule K.rep := by
  refine ⟨fun V => section_vec_mem_regularMaps (tripleFibre_symm_mem K hQ v V) A₁, fun c =>
    funext fun V => funext fun p => ?_⟩
  have h := torusAction_tripleFibre K hQ c v.1
    (fun A₁ V p => ((v.1 V (flagCoordinates g₁₂ p).1).1 (flagCoordinates g₁₂ p).2).1 A₁)
    (fun V y A₂ A₁ => (congrArg (fun q : Q.fibre.Point × strictUpper n =>
      ((v.1 V q.1).1 q.2).1 A₁) (flagCoordinates_flagPoint y A₂)).symm) V (flagCoordinates g₁₂ p).1
    (flagCoordinates g₁₂ p).2 A₁
  rw [flagPoint_flagCoordinates, v.2.2 c] at h
  exact h.symm

/-- Regular maps from `𝔫` to the invariant forms on the fibre of `π₁₃` are invariant forms on the
fibre of `π̄₁₃` with values in the regular maps from `𝔫²`. -/
def tripleFibreEquiv (hQ : IsTripleProjection Q g₁₂) :
    fibreMaps n ((proj13 n).fibreModule K.rep) ≃ₗ[ℂ]
      Q.fibreModule (reducedKernel K hQ).rep where
  toFun u := ⟨fun V => curryMap (curryMap_mem (tripleFibre_mem K hQ u V)),
    fun _ => curryMap_mem _, fun c => funext fun V => funext fun y => Subtype.ext (funext fun A₂ =>
      Subtype.ext (funext fun A₁ => (torusAction_tripleFibre K hQ c _ (fun A => (u.1 A).1)
        (fun _ _ _ _ => rfl) V y A₂ A₁).trans (congrFun (congrFun ((u.1 A₁).2.2 c) V) _)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun A₁ => ⟨_, tripleFibre_symm_invariant K hQ v A₁⟩,
    curry_fibreModule (proj13 n) (tripleFibre_symm_mem K hQ v) (tripleFibre_symm_invariant K hQ v)⟩
  left_inv u := Subtype.ext (funext fun A₁ => Subtype.ext (funext fun V => funext fun p =>
    congrArg ((u.1 A₁).1 V) (flagPoint_flagCoordinates p)))
  right_inv v := Subtype.ext (funext fun V => funext fun y => Subtype.ext (funext fun A₂ =>
    Subtype.ext (funext fun A₁ => congrArg (fun q : Q.fibre.Point × strictUpper n =>
      ((v.1 V q.1).1 q.2).1 A₁) (flagCoordinates_flagPoint y A₂))))

/-! ### The isomorphism -/

variable (hQ : IsTripleProjection Q g₁₂)

theorem groupHom_extendHom (h : EquivGroup Unit n 2) :
    (tripleSlice hQ).groupHom (extendHom Unit n 1 h) =
      extendHom (GL (Fin n) ℂ) n 1 (sliceHom n h) :=
  rfl

/-- The equivalence is equivariant. -/
theorem tripleFibreEquiv_rep (h : EquivGroup Unit n 2)
    (u : fibreMaps n ((proj13 n).fibreModule K.rep)) :
    tripleFibreEquiv K hQ ((knorrerReductionObj ((proj13 n).pushObj K)).rep h u) =
      Q.fibreRep (reducedKernel K hQ).rep h (tripleFibreEquiv K hQ u) := by
  refine Subtype.ext (funext fun V => funext fun y => Subtype.ext (funext fun A₂ =>
    Subtype.ext (funext fun A₁ => ?_)))
  have hc := hQ.copy_eq
  show topCharacter n h • ((h.2.2.2 : ℂ)⁻¹ ^ V.card) •
      K.rep (extendHom (GL (Fin n) ℂ) n 1 (sliceHom n h)) ((u.1 (h⁻¹ • A₁)).1 V
        ((extendHom (GL (Fin n) ℂ) n 1 (sliceHom n h))⁻¹ • flagPoint (g₁₂ y) A₂)) =
    ((h.2.2.2 : ℂ)⁻¹ ^ V.card) •
      topCharacter n (restrictHom Unit n (Fin.succAboveOrderEmb 1) (extendHom Unit n Q.copy h)) •
        K.rep ((tripleSlice hQ).groupHom (extendHom Unit n Q.copy h))
          ((u.1 ((extendHom Unit n Q.copy h)⁻¹ • (show (firstUpper n).Point from A₁))).1 V
            (flagPoint (g₁₂ ((extendHom Unit n Q.copy h)⁻¹ • y))
              ((extendHom Unit n Q.copy h)⁻¹ • A₂)))
  rw [flagPoint_smul hQ, hc, restrictHom_extendHom, smul_comm, map_inv, groupHom_extendHom]
  rfl

theorem pull_tripleSlice {W : Type*} [AddCommGroup W] [Module ℂ W]
    (M : Finset (Root n 3) → (configurationSpace n 3).Point → W) :
    (tripleSlice hQ).pull M = fun S p => M S ((tripleSlice hQ).toFun p) := by
  have h := Forms.reindex_id (fun S p => M S ((tripleSlice hQ).toFun p))
  refine Eq.trans ?_ h
  funext S p
  rw [Forms.reindex_apply, Forms.reindex_apply]
  rfl

/-- Forms on the reduced space and forms on `𝒳_2` that correspond are one form on `𝒳_3`, when the
values are forms on the fibres. -/
theorem sliceValues_flattenFibre
    {m : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n ((proj13 n).fibreModule K.rep)}
    {M : Finset (Root n 2) → (configurationSpace n 2).Point → (proj13 n).fibreModule K.rep}
    (h : IsSliceForm m M) :
    sliceValues K hQ (Q.flattenFibre (reducedKernel K hQ).rep fun S r =>
      tripleFibreEquiv K hQ (m S r)) =
        (tripleSlice hQ).pull ((proj13 n).flattenFibre K.rep M) := by
  rw [pull_tripleSlice]
  funext S p
  have hc := hQ.copy_eq
  show Root.joinSign Q.copy (Root.outerPart Q.copy S) (Root.innerPart Q.copy S) •
      ((m (Root.outerPart Q.copy S) (Q.equiv p.1.1).1).1 p.2).1 (Root.innerPart Q.copy S)
        (flagPoint (g₁₂ (Q.equiv p.1.1).2) p.1.2) =
    Root.joinSign 1 (Root.outerPart 1 S) (Root.innerPart 1 S) •
      (M (Root.outerPart 1 S) ((proj13 n).equiv ((tripleSlice hQ).toFun p)).1).1
        (Root.innerPart 1 S) ((proj13 n).equiv ((tripleSlice hQ).toFun p)).2
  rw [hc, h]
  exact congrArg (fun q : (configurationSpace n 2).Point × (proj13 n).fibre.Point =>
      Root.joinSign 1 (Root.outerPart 1 S) (Root.innerPart 1 S) •
        (M (Root.outerPart 1 S) q.1).1 (Root.innerPart 1 S) q.2)
    (proj13_triplePoint (Q.equiv p.1.1).1 (g₁₂ (Q.equiv p.1.1).2) p.2 p.1.2).symm

/-- A form that is fixed by `G` is fixed by `G` as a form on `𝒳_3`. -/
theorem isRootFixed_flattenFibre
    {M : Finset (Root n 2) → (configurationSpace n 2).Point → (proj13 n).fibreModule K.rep}
    (hfix : ∀ S g, (configurationSpace n 2).mapRep ((proj13 n).pushObj K).rep (groupIncl g) (M S) =
      M S) : (tripleSlice hQ).IsRootFixed K.rep ((proj13 n).flattenFibre K.rep M) := fun r t S => by
  set g : GL (Fin n) ℂ := firstCopy n (rootSubgroup r t)
  have e : extendHom (GL (Fin n) ℂ) n 1 (groupIncl g) = (g, 1, 1) :=
    Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)
  have hz (z) : (proj13 n).equiv ((extendHom (GL (Fin n) ℂ) n 1 (groupIncl g))⁻¹ • z) =
      ((groupIncl (n := n) g)⁻¹ • ((proj13 n).equiv z).1,
        (extendHom (GL (Fin n) ℂ) n 1 (groupIncl g))⁻¹ • ((proj13 n).equiv z).2) := by
    rw [← map_inv, (proj13 n).equiv_smul]
    exact Prod.ext (congrArg (· • ((proj13 n).equiv z).1)
      (restrictHom_extendHom (G := GL (Fin n) ℂ) 1 (groupIncl g)⁻¹)) rfl
  funext z
  have h := congrFun (congrFun (congrArg Subtype.val (congrFun (hfix (Root.outerPart 1 S) g)
    ((proj13 n).equiv z).1)) (Root.innerPart 1 S)) ((proj13 n).equiv z).2
  show K.rep (g, 1, 1) (Root.joinSign 1 (Root.outerPart 1 S) (Root.innerPart 1 S) •
    (M (Root.outerPart 1 S) ((proj13 n).equiv ((g, 1, 1)⁻¹ • z)).1).1 (Root.innerPart 1 S)
      ((proj13 n).equiv ((g, 1, 1)⁻¹ • z)).2) = Root.joinSign 1 (Root.outerPart 1 S)
        (Root.innerPart 1 S) • (M (Root.outerPart 1 S) ((proj13 n).equiv z).1).1
          (Root.innerPart 1 S) ((proj13 n).equiv z).2
  rw [← h, ← e, hz, map_smul]
  congr 1
  show K.rep _ _ = ((1 : ℂˣ) : ℂ)⁻¹ ^ (Root.innerPart 1 S).card • K.rep _ _
  rw [Units.val_one, inv_one, one_pow, one_smul]
  rfl

/-- The character is trivial on the root subgroups. -/
theorem topCharacter_restrictHom_rootSubgroup (r : Root n 3) (t : ℂ) :
    topCharacter n (restrictHom Unit n (Fin.succAboveOrderEmb 1) (rootSubgroup r t)) = 1 := by
  rcases Root.exists_outer_or_inner 1 r with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [restrictHom_rootSubgroup_map, topCharacter_rootSubgroup]
  · rw [restrictHom_rootSubgroup_of_notMem _ fun ⟨k, hk⟩ => Fin.succAbove_ne 1 k hk, map_one]

/-- The total operators correspond. -/
theorem total_pull_tripleSlice {M : Finset (Root n 3) → (configurationSpace n 3).Point → K.carrier}
    (hM : M ∈ (configurationSpace n 3).cochains K.carrier)
    (hfix : (tripleSlice hQ).IsRootFixed K.rep M) :
    (tripleRestriction K hQ).total ((tripleSlice hQ).pull M) = (tripleSlice hQ).pull (K.total M) :=
  (tripleSlice hQ).totalOp_pull K (tripleRestriction K hQ).rational (fun r t w =>
    (rep_tripleRestriction K hQ _ w).trans (by
      rw [topCharacter_restrictHom_rootSubgroup, one_smul])) (conjParity_pow_smul ..) hM hfix

theorem tripleFibreEquiv_single (u : fibreMaps n ((proj13 n).fibreModule K.rep)) :
    (fun S r => tripleFibreEquiv K hQ ((Forms.single ∅ fun _ => u :
      Finset (Root n 2) → (reducedSpace n).Point → _) S r)) =
        Forms.single ∅ fun _ => tripleFibreEquiv K hQ u := by
  funext S r
  by_cases h : S = ∅
  · rw [h, Forms.single_apply_self, Forms.single_apply_self]
  · rw [Forms.single_apply_ne h, Forms.single_apply_ne h]
    rfl

/-- The total operators correspond. -/
theorem tripleFibreEquiv_total (u : fibreMaps n ((proj13 n).fibreModule K.rep)) :
    (fun S r => tripleFibreEquiv K hQ ((knorrerReductionObj ((proj13 n).pushObj K)).total
      (Forms.single ∅ fun _ => u) S r)) =
        (Q.pushObj (F := fun r => -reducedPotential n r) (reducedKernel K hQ)).total
          (Forms.single ∅ fun _ => tripleFibreEquiv K hQ u) := by
  obtain ⟨M, hM, hfix, h⟩ := exists_isSliceForm (X := (proj13 n).pushObj K) u
  have hm := const_mem_cochains (S := reducedSpace n) (tripleFibreEquiv K hQ u)
  refine Q.flattenFibre_injective (reducedKernel K hQ).rep (sliceValues_injective ?_)
  refine (sliceValues_flattenFibre K hQ (h.total hM hfix)).trans ?_
  refine Eq.trans ?_ (congrArg (sliceValues K hQ) (Q.flatten_total
    (F := fun r => -reducedPotential n r) (reducedKernel K hQ) hm).symm)
  refine Eq.trans ?_ (sliceValues_total (Q.flatten_mem_cochains (reducedKernel K hQ).rep hm)).symm
  refine (congrArg (tripleSlice hQ).pull ((proj13 n).flatten_total K hM)).trans ?_
  refine (total_pull_tripleSlice K hQ ((proj13 n).flatten_mem_cochains K.rep hM)
    (isRootFixed_flattenFibre K hQ hfix)).symm.trans ?_
  refine congrArg (tripleRestriction K hQ).total ?_
  refine (sliceValues_flattenFibre K hQ h).symm.trans ?_
  exact congrArg (fun f => sliceValues K hQ (Q.flattenFibre (reducedKernel K hQ).rep f))
    (tripleFibreEquiv_single K hQ u)

/-- The reduction of a push-forward along `π₁₃` is the push-forward of the kernel along `π̄₁₃`. -/
def knorrerReductionPush : ConstantIso (knorrerReductionObj ((proj13 n).pushObj K))
    (Q.pushObj (F := fun r => -reducedPotential n r) (reducedKernel K hQ)) where
  toEquiv := tripleFibreEquiv K hQ
  isConstant :=
    { map_rep := tripleFibreEquiv_rep K hQ
      map_sign := fun u => Subtype.ext (funext fun V => funext fun y => Subtype.ext (funext
        fun A₂ => Subtype.ext (funext fun A₁ => smul_comm ((-1 : ℂ) ^ Module.finrank ℂ
          (strictUpper n)) ((-1 : ℂ) ^ V.card) (K.sign ((u.1 A₁).1 V (flagPoint (g₁₂ y) A₂))))))
      map_total := fun u S r => congrFun (congrFun (tripleFibreEquiv_total K hQ u) S) r }

/-- The convolution of two factorizations is the value of the Knörrer functor at the push-forward of
the kernel along `π̄₁₃`. -/
theorem nonempty_knorrerFunctor_reducedKernel
    (X Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj
      (Q.pushObj (F := fun r => -reducedPotential n r)
        (reducedKernel (convolutionKernel X Y) hQ))) ≅
          (Quotient.functor _).obj (convolutionObj X Y)) := by
  obtain ⟨e, h, h'⟩ := FurtherNotions.OblomkovRozansky.exists_equivalence_knorrerFunctor n
  have i := (Quotient.functor EquivariantFactorization.homotopic).mapIso
    (knorrerReductionPush (convolutionKernel X Y) hQ).iso
  have j : (Quotient.functor _).obj (knorrerReductionObj (convolutionObj X Y)) =
      e.inverse.obj ((Quotient.functor _).obj (convolutionObj X Y)) := by
    rw [h']
    rfl
  exact h ▸ ⟨e.functor.mapIso (i.symm ≪≫ eqToIso j) ≪≫ e.counitIso.app _⟩

end FurtherTheory
