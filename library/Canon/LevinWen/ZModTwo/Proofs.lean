import Canon.LevinWen.ZModTwo.Statements
import Canon.Lemmas.LevinWen.GroundSpace
import Canon.Lemmas.LevinWen.StringExchange
import Canon.Lemmas.TensorCat.VecG.ToricNormalizedTwist
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The Levin–Wen model of `ℤ/2`-graded vector spaces is the toric code: proof
-/

open CategoryTheory MonoidalCategory Quantum

namespace LevinWen

open ZModTwo

section Lemmas

variable {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq V] [DecidableEq E]
  [DecidableEq F]

/-- The number of ends of an edge path with different ends at a vertex, modulo 2, is `1` at the
two ends and `0` elsewhere. -/
theorem ite_add_ite_eq_of_ne {α : Type*} [DecidableEq α] {u w : α} (h : u ≠ w) (v : α) :
    ((if v = u then 1 else 0) + (if v = w then 1 else 0) : ZMod 2) =
      if v = u ∨ v = w then 1 else 0 := by
  by_cases h1 : v = u
  · subst h1
    rw [if_pos rfl, if_neg h, if_pos (Or.inl rfl), add_zero]
  · by_cases h2 : v = w
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add]
    · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩), add_zero]

/-- The product `X(γ)` of `σˣ` along an edge path `γ` with different ends commutes with the
product of `σˣ` around every face, and with the product of `σᶻ` over the star of a vertex it
anticommutes at the two ends of `γ` and commutes elsewhere. -/
theorem pauliXString_pathChain (M : CombinatorialMapB D V E F) (γ : List D) (u w : V)
    (h : M.IsPath γ u w) (huw : u ≠ w) :
    (∀ p, Commute (pauliXString (M.pathChain γ)) (pauliXString (M.dual.star p))) ∧
      ∀ v, if v = u ∨ v = w then
          pauliXString (M.pathChain γ) * pauliZString (M.star v) =
            -(pauliZString (M.star v) * pauliXString (M.pathChain γ))
        else Commute (pauliXString (M.pathChain γ)) (pauliZString (M.star v)) := by
  refine ⟨fun p => commute_pauliXString _ _, fun v => ?_⟩
  have hdot : M.pathChain γ ⬝ᵥ M.star v = if v = u ∨ v = w then 1 else 0 := by
    rw [dotProduct_comm, M.star_dotProduct_pathChain v γ u w h, ite_add_ite_eq_of_ne huw]
  split_ifs with hv
  · exact pauliXString_mul_pauliZString_of_ne (by rw [hdot, if_pos hv]; exact one_ne_zero)
  · exact commute_pauliXString_pauliZString (by rw [hdot, if_neg hv])

/-- The product `Z(γ')` of `σᶻ` over the edges crossed by a path `γ'` of the dual map with
different end faces commutes with the product of `σᶻ` over the star of every vertex, and with the
product of `σˣ` around a face it anticommutes at the two end faces and commutes elsewhere. -/
theorem pauliZString_dual_pathChain (M : CombinatorialMapB D V E F) (γ' : List D) (p q : F)
    (h : M.dual.IsPath γ' p q) (hpq : p ≠ q) :
    (∀ v, Commute (pauliZString (M.dual.pathChain γ')) (pauliZString (M.star v))) ∧
      ∀ r, if r = p ∨ r = q then
          pauliZString (M.dual.pathChain γ') * pauliXString (M.dual.star r) =
            -(pauliXString (M.dual.star r) * pauliZString (M.dual.pathChain γ'))
        else Commute (pauliZString (M.dual.pathChain γ')) (pauliXString (M.dual.star r)) := by
  refine ⟨fun v => commute_pauliZString _ _, fun r => ?_⟩
  have hdot : M.dual.star r ⬝ᵥ M.dual.pathChain γ' = if r = p ∨ r = q then 1 else 0 := by
    rw [M.dual.star_dotProduct_pathChain r γ' p q h, ite_add_ite_eq_of_ne hpq]
  split_ifs with hr
  · rw [pauliXString_mul_pauliZString_of_ne (a := M.dual.star r) (b := M.dual.pathChain γ')
      (by rw [hdot, if_pos hr]; exact one_ne_zero), neg_neg]
  · exact (commute_pauliXString_pauliZString (by rw [hdot, if_neg hr])).symm

/-- The string operators `X(a • c) Z(b • c')` of the four types `(a, b)` multiply, up to sign, by
adding the types. -/
theorem stringOp_add (c c' : E → ZMod 2)
    (S : ZMod 2 × ZMod 2 → EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2))
    (hS : ∀ t, S t = pauliXString (t.1 • c) * pauliZString (t.2 • c')) (s t : ZMod 2 × ZMod 2) :
    S (s + t) = S s * S t ∨ S (s + t) = -(S s * S t) := by
  have key : S s * S t = (if (s.2 • c') ⬝ᵥ (t.1 • c) = 0 then 1 else -1 : ℂ) • S (s + t) := by
    rw [hS s, hS t, hS (s + t), Prod.fst_add, Prod.snd_add, add_smul, add_smul,
      ← pauliXString_mul, ← pauliZString_mul, mul_assoc, ← mul_assoc (pauliZString (s.2 • c')),
      pauliZString_mul_pauliXString, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc]
  split_ifs at key with h0
  · left
    rw [key, one_smul]
  · right
    rw [key.trans (neg_one_smul ℂ (S (s + t))), neg_neg]

/-- A string operator `X(a • c) Z(b • c')` applied to a state fixed by `Z(d)` gives an eigenvector
of `Z(d)`, with eigenvalue `-1` exactly when `a • c` meets `d` oddly. -/
theorem pauliZString_apply_stringOp (c c' d : E → ZMod 2) (a b : ZMod 2)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hψ : pauliZString d ψ = ψ) :
    pauliZString d ((pauliXString (a • c) * pauliZString (b • c')) ψ) =
      (if d ⬝ᵥ (a • c) = 0 then 1 else -1 : ℂ) •
        (pauliXString (a • c) * pauliZString (b • c')) ψ := by
  have h1 : pauliZString d * (pauliXString (a • c) * pauliZString (b • c')) =
      (if d ⬝ᵥ (a • c) = 0 then 1 else -1 : ℂ) •
        (pauliXString (a • c) * pauliZString (b • c') * pauliZString d) := by
    rw [← mul_assoc, pauliZString_mul_pauliXString, smul_mul_assoc, mul_assoc,
      (commute_pauliZString d (b • c')).eq, mul_assoc]
  have h2 := congrArg (fun O : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) =>
    O ψ) h1
  simp only [mul_apply_eq_comp, smul_apply, hψ] at h2
  simpa only [mul_apply_eq_comp] using h2

/-- A string operator `X(a • c) Z(b • c')` applied to a state fixed by `X(d)` gives an eigenvector
of `X(d)`, with eigenvalue `-1` exactly when `b • c'` meets `d` oddly. -/
theorem pauliXString_apply_stringOp (c c' d : E → ZMod 2) (a b : ZMod 2)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hψ : pauliXString d ψ = ψ) :
    pauliXString d ((pauliXString (a • c) * pauliZString (b • c')) ψ) =
      (if d ⬝ᵥ (b • c') = 0 then 1 else -1 : ℂ) •
        (pauliXString (a • c) * pauliZString (b • c')) ψ := by
  have h1 : pauliXString d * (pauliXString (a • c) * pauliZString (b • c')) =
      (if d ⬝ᵥ (b • c') = 0 then 1 else -1 : ℂ) •
        (pauliXString (a • c) * pauliZString (b • c') * pauliXString d) := by
    rw [← mul_assoc, (commute_pauliXString d (a • c)).eq, mul_assoc,
      pauliXString_mul_pauliZString, mul_smul_comm, mul_assoc]
  have h2 := congrArg (fun O : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) =>
    O ψ) h1
  simp only [mul_apply_eq_comp, smul_apply, hψ] at h2
  simpa only [mul_apply_eq_comp] using h2

omit [DecidableEq E] in
/-- For `a` in `ℤ/2` and a chain `c` that meets `d` oddly exactly when `P` holds, the chain
`a • c` meets `d` evenly unless `a = 1` and `P` holds. -/
theorem dotProduct_smul_eq_zero_iff (c d : E → ZMod 2) (a : ZMod 2) (P : Prop) [Decidable P]
    (h : d ⬝ᵥ c = if P then 1 else 0) : d ⬝ᵥ (a • c) = 0 ↔ ¬(a = 1 ∧ P) := by
  rw [dotProduct_smul, h, smul_eq_mul]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · simp
  · by_cases hP : P <;> simp [hP]

/-- The sign `(-1) ^ (a * b)` of a type `(a, b)` in `ℤ/2 × ℤ/2` is `-1` for the type `(1, 1)` and
`1` for the other three. -/
theorem neg_one_pow_smul_eq_ite {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] {X Y : C}
    (f : X ⟶ Y) (t : ZMod 2 × ZMod 2) :
    ((-1 : ℂ) ^ (t.1.val * t.2.val)) • f = if t = (1, 1) then -f else f := by
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases (by decide : ∀ t : ZMod 2 × ZMod 2, t = (0, 0) ∨ t = (0, 1) ∨ t = (1, 0) ∨ t = (1, 1)) t
    with rfl | rfl | rfl | rfl
  · rw [if_neg (by decide), h0, zero_mul, pow_zero, one_smul]
  · rw [if_neg (by decide), h0, zero_mul, pow_zero, one_smul]
  · rw [if_neg (by decide), h0, mul_zero, pow_zero, one_smul]
  · rw [if_pos rfl, h1, mul_one, pow_one, neg_one_smul]

omit [DecidableEq F] in
/-- A state lies in the eigenspace of every vertex projector for the eigenvalue `1` exactly when
every vertex projector fixes it. -/
theorem mem_iInf_eigenspace_vertexProj (M : CombinatorialMapB D V E F)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    ψ ∈ ⨅ v, Module.End.eigenspace (vertexProj M v).toLinearMap 1 ↔
      ∀ v, vertexProj M v ψ = ψ := by
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, one_smul,
    ContinuousLinearMap.coe_coe]

end Lemmas

/- The ring structure of the integers modulo `2` is found through the commutative ring, as in
the statement's file, and not through the field. -/
attribute [local instance 50] DivisionSemiring.toSemiring Semifield.toCommSemiring
  DivisionRing.toRing

/-- The Levin–Wen model of `ℤ/2`-graded vector spaces on a cell decomposition of a closed oriented
surface is the toric code, its ground space has dimension `4 ^ g`, and its excitations are those
of the toric code, which match the simple objects of the Drinfeld centre.

Route: the vertex projector is diagonal and equals `(1 + A_v) / 2` by inspection
(`LevinWen.vertexProj_eq`). The product of the F-symbols around a face is `1` when the fusion rule
holds at the vertices of the face and `0` otherwise (`LevinWen.prod_fSymbol`), so on the states
fixed by every vertex projector the plaquette operator is `(1 + B'_p) / 2`
(`LevinWen.plaquetteOp_apply_of_vertexProj`). The toric code Hamiltonian of the dual map is minus
the sum of the products of `σᶻ` over the stars of the vertices and of `σˣ` around the faces
(`LevinWen.toricHamiltonian_dual`), so the two Hamiltonians agree there up to the factor `1 / 2` and
a constant (`LevinWen.hamiltonian_apply_of_vertexProj`). The terms of the toric code, and `2 P - 1`
for the projectors `P` of the Levin–Wen model, preserve the norm and have a common fixed vector, so
the ground states are the common fixed vectors of all the terms
(`LevinWen.coe_groundSpace_hamiltonian`, `LevinWen.coe_groundSpace_toricHamiltonian`). These are the
functions on the cycles modulo 2 that are constant on homology classes, so the dimension is the
order of the first homology with coefficients in `ℤ/2`, which is `4 ^ g` by a count of dimensions
from the Euler characteristic (`LevinWen.finrank_groundSpace_hamiltonian`,
`CombinatorialMapB.card_homology`). The commutation rules of the string operators follow from the
sign rule for products of Pauli operators (`Quantum.pauliXString_mul_pauliZString`) and from the
boundary of a path (`CombinatorialMapB.star_dotProduct_pathChain`). The sign of an exchange
(`LevinWen.exchange_eq`) comes from the crossings of strings that leave one corner
(`CombinatorialMapB.pathChain_dotProduct_turn`). An inherited pair of structures on the centre is
the centre's own (`TensorCat.DrinfeldCenter.isInherited`,
`TensorCat.DrinfeldCenter.IsInherited.preadditive_eq`,
`TensorCat.DrinfeldCenter.IsInherited.linear_eq`), and for it the simple objects of the centre,
their tensor products, braidings and the twist that is the braiding on each of them are computed in
`TensorCat.VecG.exists_toric_simples_drinfeldCenter_normalizedTwist`; this twist is the only one
because a natural automorphism of the identity functor of the centre is determined by its components
at the four simple objects (`ToricCenter.PointData.natTrans_ext_toricAnyon`). Departure: the
dimension of the ground space is found by linear algebra over `ℤ/2` on the combinatorial map, not by
comparison with a topological field theory. -/
theorem levinWen_zmodTwo_toricCode_proved {D V E F : Type*} [Fintype D] [Fintype V] [Fintype E]
    [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (g : ℕ) (hg : M.HasGenus g) :
    (let A := fun v => pauliZString (M.star v)
      let B := fun p => pauliXString (M.dual.star p)
      let W : Submodule ℂ (QubitSpace E) :=
        ⨅ v, Module.End.eigenspace (vertexProj M v).toLinearMap 1
      let X := fun γ => pauliXString (M.pathChain γ)
      let Z := fun γ' => pauliZString (M.dual.pathChain γ')
      let S := fun (t : ZMod 2 × ZMod 2) γ γ' => X γ ^ t.1.val * Z γ' ^ t.2.val
      ((∀ v, vertexProj M v = (1 / 2 : ℂ) • (1 + A v)) ∧
        (∀ p, ∀ ψ ∈ W, plaquetteOp M p ψ = (1 / 2 : ℂ) • (ψ + B p ψ)) ∧
        (∀ ψ ∈ W, hamiltonian M ψ = (1 / 2 : ℂ) • M.dual.toricHamiltonian 1 1 ψ -
          (((Fintype.card V : ℂ) + Fintype.card F) / 2) • ψ) ∧
        groundSpace (hamiltonian M) ≤ W ∧ groundSpace (M.dual.toricHamiltonian 1 1) ≤ W) ∧
      Module.finrank ℂ (groundSpace (hamiltonian M)) = 4 ^ g ∧
      (∀ (γ : List D) (u w : V), M.IsPath γ u w → u ≠ w → (∀ p, Commute (X γ) (B p)) ∧
        ∀ v, if v = u ∨ v = w then X γ * A v = -(A v * X γ) else Commute (X γ) (A v)) ∧
      (∀ (γ' : List D) (p q : F), M.dual.IsPath γ' p q → p ≠ q → (∀ v, Commute (Z γ') (A v)) ∧
        ∀ r, if r = p ∨ r = q then Z γ' * B r = -(B r * Z γ') else Commute (Z γ') (B r)) ∧
      (∀ (γ γ' : List D) (u w : V) (p q : F), M.IsPath γ u w → u ≠ w → M.dual.IsPath γ' p q →
        p ≠ q →
        (∀ s t, S (s + t) γ γ' = S s γ γ' * S t γ γ' ∨ S (s + t) γ γ' = -(S s γ γ' * S t γ γ')) ∧
          ∀ ψ ∈ groundSpace (M.dual.toricHamiltonian 1 1), ∀ t,
            (∀ v, A v (S t γ γ' ψ) =
              (if t.1 = 1 ∧ (v = u ∨ v = w) then -1 else 1 : ℂ) • S t γ γ' ψ) ∧
            ∀ r, B r (S t γ γ' ψ) =
              (if t.2 = 1 ∧ (r = p ∨ r = q) then -1 else 1 : ℂ) • S t γ γ' ψ) ∧
      (∀ (γ γ' : List D) (u : V) (p q : F), M.IsPath γ u u → M.dual.IsPath γ' p q →
        M.pathChain γ ⬝ᵥ M.dual.pathChain γ' = 1 → X γ * Z γ' = -(Z γ' * X γ)) ∧
      ∀ (d : D) (n : Fin 3 → ℕ) (γ γ' : Fin 3 → List D),
        StrictMono n ∧ (List.iterate M.rot.symm d (n 2 + 1)).Nodup ∧
          (∀ i, (∃ w, M.IsPath (γ i) (M.vert d) w) ∧ [M.rot.symm^[n i] d] <+: γ i ∧
            (∃ q, M.dual.IsPath (γ' i) (M.face d) q) ∧ List.iterate M.rot.symm d (n i) <+: γ' i ∧
            ∀ a ∈ γ i, M.vert (M.flip a) ≠ M.vert d ∧
              ∀ j ≠ i, ∀ b ∈ (γ' j).drop (n j), M.edge b ≠ M.edge a) →
        ∀ t, let m := fun i j => S t (γ i) (γ' i) * star (S t (γ j) (γ' j))
          m 1 2 * m 0 1 * m 2 0 = if t = (1, 1) then -1 else 1) ∧
    (let C := TensorCat.VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ);
      let Z := TensorCat.DrinfeldCenter C;
      (∃ (_ : Preadditive Z) (_ : Linear ℂ Z), TensorCat.DrinfeldCenter.IsInherited ℂ C) ∧
      ∀ [Preadditive Z] [Linear ℂ Z], TensorCat.DrinfeldCenter.IsInherited ℂ C →
        ∃ X : ZMod 2 × ZMod 2 → Z,
          (∀ t, Simple (X t)) ∧ (∀ Y, Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
          Nonempty (X 0 ≅ 𝟙_ Z) ∧ (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
          (∃! θ : 𝟭 Z ≅ 𝟭 Z, TensorCat.IsTwist θ ∧
            ∀ t, θ.hom.app (X t) ▷ X t = (β_ (X t) (X t)).hom) ∧
          (∀ θ : 𝟭 Z ≅ 𝟭 Z, TensorCat.IsTwist θ →
            (∀ t, θ.hom.app (X t) ▷ X t = (β_ (X t) (X t)).hom) →
            ∀ t, θ.hom.app (X t) = if t = (1, 1) then -𝟙 (X t) else 𝟙 (X t)) ∧
          (∀ t, (β_ (X t) (X t)).hom = if t = (1, 1) then -𝟙 (X t ⊗ X t) else 𝟙 (X t ⊗ X t)) ∧
          (β_ (X (1, 0)) (X (0, 1))).hom ≫ (β_ (X (0, 1)) (X (1, 0))).hom =
            -𝟙 (X (1, 0) ⊗ X (0, 1))) := by
  have hTC : ∀ ψ ∈ groundSpace (M.dual.toricHamiltonian 1 1),
      (∀ v, pauliZString (M.star v) ψ = ψ) ∧ ∀ p, pauliXString (M.dual.star p) ψ = ψ := by
    intro ψ hψ
    have h : ψ ∈
        (groundSpace (M.dual.toricHamiltonian 1 1) : Set (EuclideanSpace ℂ (E → ZMod 2))) := hψ
    rw [coe_groundSpace_toricHamiltonian M 1 1 one_pos one_pos] at h
    exact h
  have hLW : ∀ ψ ∈ groundSpace (hamiltonian M), ∀ v, vertexProj M v ψ = ψ := by
    intro ψ hψ
    have h : ψ ∈ (groundSpace (hamiltonian M) : Set (EuclideanSpace ℂ (E → ZMod 2))) := hψ
    rw [coe_groundSpace_hamiltonian M] at h
    exact h.1
  have hfix := mem_iInf_eigenspace_vertexProj M
  refine ⟨?_, ?_⟩
  · intro A B W X Z S
    have hS : ∀ t γ γ', S t γ γ' =
        pauliXString (t.1 • M.pathChain γ) * pauliZString (t.2 • M.dual.pathChain γ') :=
      fun t γ γ' => congrArg₂ (· * ·) (pauliXString_pow_val _ t.1) (pauliZString_pow_val _ t.2)
    refine ⟨⟨vertexProj_eq M,
      fun p ψ hψ => plaquetteOp_apply_of_vertexProj M p ψ ((hfix ψ).mp hψ),
      fun ψ hψ => hamiltonian_apply_of_vertexProj M ψ ((hfix ψ).mp hψ),
      fun ψ hψ => (hfix ψ).mpr (hLW ψ hψ),
      fun ψ hψ => (hfix ψ).mpr fun v =>
        (vertexProj_apply_eq_self_iff M v ψ).mpr ((hTC ψ hψ).1 v)⟩,
      finrank_groundSpace_hamiltonian M g hg, pauliXString_pathChain M,
      pauliZString_dual_pathChain M, ?_, ?_, ?_⟩
    · intro γ γ' u w p q hγ huw hγ' hpq
      refine ⟨stringOp_add _ _ (fun t => S t γ γ') fun t => hS t γ γ',
        fun ψ hψ t => ⟨fun v => ?_, fun r => ?_⟩⟩
      · have hdot : M.star v ⬝ᵥ M.pathChain γ = if v = u ∨ v = w then 1 else 0 := by
          rw [M.star_dotProduct_pathChain v γ u w hγ, ite_add_ite_eq_of_ne huw]
        rw [hS t, pauliZString_apply_stringOp _ _ _ _ _ ψ ((hTC ψ hψ).1 v)]
        congr 1
        simp only [dotProduct_smul_eq_zero_iff _ _ t.1 _ hdot, ite_not]
      · have hdot : M.dual.star r ⬝ᵥ M.dual.pathChain γ' = if r = p ∨ r = q then 1 else 0 := by
          rw [M.dual.star_dotProduct_pathChain r γ' p q hγ', ite_add_ite_eq_of_ne hpq]
        rw [hS t, pauliXString_apply_stringOp _ _ _ _ _ ψ ((hTC ψ hψ).2 r)]
        congr 1
        simp only [dotProduct_smul_eq_zero_iff _ _ t.2 _ hdot, ite_not]
    · intro γ γ' u p q _ _ h
      exact pauliXString_mul_pauliZString_of_ne (by rw [h]; exact one_ne_zero)
    · intro d n γ γ' h t m
      exact exchange_eq M h.1 h.2.1 (fun i => ⟨(h.2.2 i).1, (h.2.2 i).2.1, (h.2.2 i).2.2.2.1⟩)
        (fun i => (h.2.2 i).2.2.2.2) t fun i => hS t (γ i) (γ' i)
  · intro C Z
    refine ⟨⟨inferInstance, inferInstance, TensorCat.DrinfeldCenter.isInherited ℂ C⟩, ?_⟩
    intro P L hPL
    obtain rfl := hPL.preadditive_eq
    obtain rfl := hPL.linear_eq
    obtain ⟨X, h₁, h₂, h₃, ⟨θ, hθ, hθu, hθX⟩, h₅, h₆, h₇⟩ :=
      TensorCat.VecG.exists_toric_simples_drinfeldCenter_normalizedTwist ℂ two_ne_zero
    refine ⟨X, h₁, h₂, h₇, h₃, ⟨θ, hθ, fun θ' hθ' => hθu θ' hθ'.2⟩,
      fun θ' _ hn t => ?_, fun t => ?_, ?_⟩
    · rw [hθu θ' hn, hθX t, neg_one_pow_smul_eq_ite]
    · rw [h₅ t, neg_one_pow_smul_eq_ite]
    · rw [h₆, neg_one_smul]

end LevinWen
