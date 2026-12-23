import Canon.Other.Proofs.Manifold.BordismSignature

/-!
# The cup square on relative cocycles

The product of two cocycles vanishes on boundaries and, when one of them vanishes on a subset, on
the chains lying there; coboundaries of cochains vanishing on the boundary lie in the radical; and
spaces of cocycles that exhaust them modulo the radical have the same indices of inertia.
-/

noncomputable section

open Module

namespace Canon

variable {X : Type} [TopologicalSpace X] {n m k : ℕ}

namespace SingularSimplex

/-- Restricting to vertices in two steps is restricting along the composite. -/
theorem restrictVertices_restrictVertices (σ : SingularSimplex X n)
    (f : Fin (m + 1) → Fin (n + 1)) (g : Fin (k + 1) → Fin (m + 1)) :
    (σ.restrictVertices f).restrictVertices g = σ.restrictVertices (f ∘ g) :=
  ContinuousMap.ext fun t => congrArg σ (stdSimplex.map_comp_apply (S := ℝ) g f t)

/-- A face is the restriction to the other vertices. -/
theorem face_eq_restrictVertices (σ : SingularSimplex X (n + 1)) (i : Fin (n + 2)) :
    σ.face i = σ.restrictVertices i.succAbove :=
  rfl

end SingularSimplex

/-- A relative cocycle has coboundary zero on every tetrahedron of a simplex. -/
theorem relativeTwoCocycles_tetrahedron {A : Set X} {a : SingularSimplex X 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles A) (σ : SingularSimplex X n) (f : Fin 4 → Fin (n + 1)) :
    a (σ.restrictVertices ![f 1, f 2, f 3]) - a (σ.restrictVertices ![f 0, f 2, f 3]) +
      a (σ.restrictVertices ![f 0, f 1, f 3]) - a (σ.restrictVertices ![f 0, f 1, f 2]) = 0 := by
  have h := ha.1 (σ.restrictVertices f)
  simp only [Fin.sum_univ_four, SingularSimplex.face_eq_restrictVertices,
    SingularSimplex.restrictVertices_restrictVertices] at h
  have e : ∀ i : Fin 4, f ∘ i.succAbove =
      ![f (i.succAbove 0), f (i.succAbove 1), f (i.succAbove 2)] := fun i => by
    funext j; fin_cases j <;> rfl
  rw [e 0, e 1, e 2, e 3] at h
  norm_num [Fin.succAbove, Fin.lt_def, show Fin.succ (2 : Fin 3) = 3 from rfl,
    show Fin.castSucc (2 : Fin 3) = 2 from rfl] at h
  linear_combination h

/-- The cup product of two relative cocycles vanishes on boundaries. -/
theorem cupEvaluation_singularBoundary {A : Set X} {a b : SingularSimplex X 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles A) (hb : b ∈ relativeTwoCocycles A)
    (e : singularChains X 5) : cupEvaluation (singularBoundary X 4 e) a b = 0 := by
  have key : (evalChain (cupTwoTwo a b)).comp (singularBoundary X 4) = 0 :=
    singularChains_addHom_ext fun τ => by
      rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, AddMonoidHom.zero_apply]
      have h6 : ∀ g : Fin 6 → ℝ, ∑ i, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := fun g => by
        simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
        rfl
      rw [h6]
      simp only [map_zsmul, evalChain_toChain, cupTwoTwo,
        SingularSimplex.face_eq_restrictVertices,
        SingularSimplex.restrictVertices_restrictVertices]
      have e : ∀ (i : Fin 6) (p q r : Fin 5), i.succAbove ∘ ![p, q, r] =
          ![i.succAbove p, i.succAbove q, i.succAbove r] := fun i p q r => by
        funext j; fin_cases j <;> rfl
      simp only [e]
      have hA := relativeTwoCocycles_tetrahedron ha τ ![0, 1, 2, 3]
      have hB := relativeTwoCocycles_tetrahedron hb τ ![2, 3, 4, 5]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA hB
      simp only [show (0 : Fin 6).succAbove (0 : Fin 5) = 1 by decide,
        show (0 : Fin 6).succAbove (1 : Fin 5) = 2 by decide,
        show (0 : Fin 6).succAbove (2 : Fin 5) = 3 by decide,
        show (0 : Fin 6).succAbove (3 : Fin 5) = 4 by decide,
        show (0 : Fin 6).succAbove (4 : Fin 5) = 5 by decide,
        show (1 : Fin 6).succAbove (0 : Fin 5) = 0 by decide,
        show (1 : Fin 6).succAbove (1 : Fin 5) = 2 by decide,
        show (1 : Fin 6).succAbove (2 : Fin 5) = 3 by decide,
        show (1 : Fin 6).succAbove (3 : Fin 5) = 4 by decide,
        show (1 : Fin 6).succAbove (4 : Fin 5) = 5 by decide,
        show (2 : Fin 6).succAbove (0 : Fin 5) = 0 by decide,
        show (2 : Fin 6).succAbove (1 : Fin 5) = 1 by decide,
        show (2 : Fin 6).succAbove (2 : Fin 5) = 3 by decide,
        show (2 : Fin 6).succAbove (3 : Fin 5) = 4 by decide,
        show (2 : Fin 6).succAbove (4 : Fin 5) = 5 by decide,
        show (3 : Fin 6).succAbove (0 : Fin 5) = 0 by decide,
        show (3 : Fin 6).succAbove (1 : Fin 5) = 1 by decide,
        show (3 : Fin 6).succAbove (2 : Fin 5) = 2 by decide,
        show (3 : Fin 6).succAbove (3 : Fin 5) = 4 by decide,
        show (3 : Fin 6).succAbove (4 : Fin 5) = 5 by decide,
        show (4 : Fin 6).succAbove (0 : Fin 5) = 0 by decide,
        show (4 : Fin 6).succAbove (1 : Fin 5) = 1 by decide,
        show (4 : Fin 6).succAbove (2 : Fin 5) = 2 by decide,
        show (4 : Fin 6).succAbove (3 : Fin 5) = 3 by decide,
        show (4 : Fin 6).succAbove (4 : Fin 5) = 5 by decide,
        show (5 : Fin 6).succAbove (0 : Fin 5) = 0 by decide,
        show (5 : Fin 6).succAbove (1 : Fin 5) = 1 by decide,
        show (5 : Fin 6).succAbove (2 : Fin 5) = 2 by decide,
        show (5 : Fin 6).succAbove (3 : Fin 5) = 3 by decide,
        show (5 : Fin 6).succAbove (4 : Fin 5) = 4 by decide]
      norm_num
      linear_combination (b (τ.restrictVertices ![3, 4, 5])) * hA +
        (a (τ.restrictVertices ![0, 1, 2])) * hB
  exact DFunLike.congr_fun key e

/-- The cup product vanishes on chains lying where the first cochain vanishes. -/
theorem cupEvaluation_eq_zero_of_mem {A : Set X} {a : SingularSimplex X 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles A) (b : SingularSimplex X 2 → ℝ) {c : singularChains X 4}
    (hc : c ∈ chainsWithin A 4) : cupEvaluation c a b = 0 := by
  refine AddSubgroup.mem_bot.1
    (map_mem_of_mem_chainsOf (evalChain (cupTwoTwo a b)) (H := ⊥) (fun σ hσ => ?_) hc)
  rw [AddSubgroup.mem_bot, evalChain_toChain, cupTwoTwo, ha.2 _ ?_, zero_mul]
  exact (Set.range_comp_subset_range _ σ).trans hσ

/-- The form of a chain is additive in the chain. -/
theorem cupEvaluation_add (c c' : singularChains X 4) (a b : SingularSimplex X 2 → ℝ) :
    cupEvaluation (c + c') a b = cupEvaluation c a b + cupEvaluation c' a b :=
  map_add (evalChain (cupTwoTwo a b)) c c'

section Inertia

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z]

/-- The positive index on one space of representatives is at most that on another. -/
theorem sigPos_le_of_exhausts (B : LinearMap.BilinForm 𝕜 Z) {V V' : Submodule 𝕜 Z}
    [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 V']
    (h : ∀ a, ∃ v ∈ V', ∀ b, B (a - v) b = 0 ∧ B b (a - v) = 0) :
    sigPos ((LinearMap.BilinMap.toQuadraticMap B).restrict V) ≤
      sigPos ((LinearMap.BilinMap.toQuadraticMap B).restrict V') := by
  obtain ⟨P, hP, hPpos⟩ := exists_finrank_eq_sigPos_and_posDef
    ((LinearMap.BilinMap.toQuadraticMap B).restrict V)
  let b := Module.finBasis 𝕜 P
  choose w hw hwr using fun i => h ((b i : V) : Z)
  let L : P →ₗ[𝕜] V' := b.constr 𝕜 fun i => ⟨w i, hw i⟩
  have hd : ∀ (p : P) (x : Z), B (((p : V) : Z) - L p) x = 0 ∧ B x (((p : V) : Z) - L p) = 0 := by
    intro p x
    let D : P →ₗ[𝕜] Z := V.subtype ∘ₗ P.subtype - V'.subtype ∘ₗ L
    have h1 : B.flip x ∘ₗ D = 0 := b.ext fun i => by simpa [D, L] using (hwr i x).1
    have h2 : B x ∘ₗ D = 0 := b.ext fun i => by simpa [D, L] using (hwr i x).2
    exact ⟨LinearMap.congr_fun h1 p, LinearMap.congr_fun h2 p⟩
  have hq : ∀ p : P, B (L p : Z) (L p) = B ((p : V) : Z) (p : V) := fun p => by
    have h1 := (hd p ((p : V) : Z)).1
    have h2 := (hd p (L p : Z)).2
    simp only [map_sub, LinearMap.sub_apply] at h1 h2
    linear_combination -h2 - h1
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
    by_contra hne
    have := hPpos p hne
    have e := hq p
    simp only [hp, Submodule.coe_zero, map_zero] at e
    simp [LinearMap.BilinMap.toQuadraticMap_apply, ← e] at this
  rw [← hP, ← LinearMap.finrank_range_of_inj hinj]
  refine le_sigPos_of_posDef _ fun y hy => ?_
  obtain ⟨p, hp⟩ := LinearMap.mem_range.1 y.2
  have hne : p ≠ 0 := fun h0 => hy (Subtype.ext (by simp [← hp, h0]))
  have := hPpos p hne
  simpa [LinearMap.BilinMap.toQuadraticMap_apply, ← hp, hq p] using this

/-- The negative index on one space of representatives is at most that on another. -/
theorem sigNeg_le_of_exhausts (B : LinearMap.BilinForm 𝕜 Z) {V V' : Submodule 𝕜 Z}
    [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 V']
    (h : ∀ a, ∃ v ∈ V', ∀ b, B (a - v) b = 0 ∧ B b (a - v) = 0) :
    sigNeg ((LinearMap.BilinMap.toQuadraticMap B).restrict V) ≤
      sigNeg ((LinearMap.BilinMap.toQuadraticMap B).restrict V') := by
  have key := sigPos_le_of_exhausts (-B) (V := V) (V' := V') fun a => by
    obtain ⟨v, hv, hr⟩ := h a
    exact ⟨v, hv, fun b => ⟨by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, (hr b).1, neg_zero], by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, (hr b).2, neg_zero]⟩⟩
  have e : ∀ W : Submodule 𝕜 Z, (LinearMap.BilinMap.toQuadraticMap (-B)).restrict W =
      -((LinearMap.BilinMap.toQuadraticMap B).restrict W) := fun W => by ext x; simp
  rwa [e V, e V', sigPos_neg, sigPos_neg] at key

end Inertia

end Canon

end
