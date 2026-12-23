/-
The transpose of a form on the coend of graded vector spaces, and a larger cowedge.
-/
import Canon.Lemmas.TensorCat.VecG.CoendPairing
import Canon.Lemmas.TensorCat.VecG.CoendModels

/-!
# Forms on the coend of graded vector spaces

* `TensorCat.VecG.mat_whiskerRight_comp_evaluation`: the form of a morphism `F ⟶ F*`.
* `TensorCat.VecG.mat_unit_comp_coendPairing`: the form at an element `𝟙 ⟶ F`.
* `TensorCat.VecG.sum_pairingScalar_toric`: the matrix of the pairing of the toric code squares
  to `4`.
* `TensorCat.VecG.coendExtra`, `coendExtraIncl`, `coendExtraProj`, `coendExtraJunk`: the coend
  with one more basis vector, and its two direct summands.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

section Forms

variable (ζ : mulAbelianCocycles₃ G kˣ)

/-- The morphism `F ⟶ F*` with a given matrix. -/
def coendTransposeOf (M : Matrix G G k) :
    coendObj k (toCocycle ζ) ⟶ ((coendObj k (toCocycle ζ))ᘁ : VecG k (toCocycle ζ)) :=
  ofMat (X := coendObj k (toCocycle ζ)) (Y := dual (coendObj k (toCocycle ζ))) M
    (fun _ _ h => absurd inv_one.symm h)

/-- The matrix of the morphism of `M` has the entries of `M`. -/
theorem mat_coendTransposeOf (M : Matrix G G k) (g h : G) :
    mat (Y := dual (coendObj k (toCocycle ζ))) (coendTransposeOf ζ M) g h = M g h :=
  rfl

/-- The form of a morphism `F ⟶ F*`, for a trivial associator, has the same matrix. -/
theorem mat_whiskerRight_comp_evaluation (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (t : coendObj k (toCocycle ζ) ⟶ ((coendObj k (toCocycle ζ))ᘁ : VecG k (toCocycle ζ)))
    (g h : G) (u : PUnit) :
    mat (t ▷ coendObj k (toCocycle ζ) ≫
        ε_ (coendObj k (toCocycle ζ)) ((coendObj k (toCocycle ζ))ᘁ : VecG k (toCocycle ζ)))
          (g, h) u =
      mat (Y := dual (coendObj k (toCocycle ζ))) t g h := by
  rw [mat_comp_apply]
  change ∑ q : G × G, mat (t ▷ coendObj k (toCocycle ζ)) (g, h) q *
    mat (ev (coendObj k (toCocycle ζ))) q u = _
  rw [Finset.sum_eq_single (h, h)]
  · rw [mat_whiskerRight, if_pos rfl, mat_ev, if_pos rfl]
    simp [evScalar, mulAbelianCocycles₃.toCocycle_apply, h1]
  · rintro ⟨a, b⟩ _ hne
    rw [mat_whiskerRight, mat_ev]
    by_cases h2 : h = b
    · by_cases h3 : a = b
      · exact absurd (by rw [h3, h2]) hne
      · simp [h3]
    · simp [h2]
  · intro hh
    exact absurd (Finset.mem_univ _) hh

/-- The form at an element `f : 𝟙 ⟶ F`: `e_h ↦ ∑ f_g ω(e_g ⊗ e_h)`. -/
theorem mat_unit_comp_coendPairing (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (f : 𝟙_ (VecG k (toCocycle ζ)) ⟶ coendObj k (toCocycle ζ)) (h : G) (u : PUnit) :
    mat ((λ_ (coendObj k (toCocycle ζ))).inv ≫ f ▷ coendObj k (toCocycle ζ) ≫
        coendPairing ζ) h u =
      ∑ g : G, mat f PUnit.unit g * (pairingScalar ζ g h : k) := by
  rw [leftUnitor_inv_eq, mat_mono_comp]
  change _ * mat (f ▷ coendObj k (toCocycle ζ) ≫ coendPairing ζ) (PUnit.unit, h) u = _
  rw [mat_whiskerRight_comp_coendPairing]
  simp [mulAbelianCocycles₃.toCocycle_apply, h1]

end Forms

/-- The matrix of the pairing of the coend of the toric code squares to `4`. -/
theorem sum_pairingScalar_toric (g g' : Multiplicative (ZMod 2 × ZMod 2)) :
    ∑ h, (pairingScalar (toricCocycle k) g h : k) * (pairingScalar (toricCocycle k) h g' : k) =
      if g = g' then 4 else 0 := by
  have h0 : ∀ a b : Multiplicative (ZMod 2 × ZMod 2),
      (pairingScalar (toricCocycle k) a b : k) =
        ((zsign ℤ (a.toAdd.1 * b.toAdd.2 + b.toAdd.1 * a.toAdd.2) : ℤ) : k) := by
    intro a b
    rw [pairingScalar_toricCocycle]
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide)
      (a.toAdd.1 * b.toAdd.2 + b.toAdd.1 * a.toAdd.2) with h | h <;> simp [h, zsign]
  have key : ∀ g g' : Multiplicative (ZMod 2 × ZMod 2),
      ∑ h : Multiplicative (ZMod 2 × ZMod 2),
        (zsign ℤ (g.toAdd.1 * h.toAdd.2 + h.toAdd.1 * g.toAdd.2) : ℤ) *
          (zsign ℤ (h.toAdd.1 * g'.toAdd.2 + g'.toAdd.1 * h.toAdd.2) : ℤ) =
      if g = g' then 4 else 0 := by decide
  simp only [h0, ← Int.cast_mul, ← Int.cast_sum, key]
  split_ifs <;> simp

section Extra

variable {ω : mulCocycles₃ G kˣ}

variable (k ω) in
/-- The coend with one more basis vector of degree `1`. -/
abbrev coendExtra : VecG k ω := Obj.of k ω (G ⊕ PUnit) fun _ => 1

/-- The inclusion of the coend. -/
def coendExtraIncl : coendObj k ω ⟶ coendExtra k ω :=
  ofMat (Matrix.of fun (g : G) (x : G ⊕ PUnit) => if x = Sum.inl g then 1 else 0)
    (fun _ _ h => absurd rfl h)

/-- The projection to the coend. -/
def coendExtraProj : coendExtra k ω ⟶ coendObj k ω :=
  ofMat (Matrix.of fun (x : G ⊕ PUnit) (g : G) => if x = Sum.inl g then 1 else 0)
    (fun _ _ h => absurd rfl h)

/-- The inclusion of the extra basis vector. -/
def coendExtraJunk : 𝟙_ (VecG k ω) ⟶ coendExtra k ω :=
  ofMat (Matrix.of fun (_ : PUnit) (x : G ⊕ PUnit) => if x = Sum.inr PUnit.unit then 1 else 0)
    (fun _ _ h => absurd rfl h)

/-- The coordinate of the extra basis vector. -/
def coendExtraCoord : coendExtra k ω ⟶ 𝟙_ (VecG k ω) :=
  ofMat (Matrix.of fun (x : G ⊕ PUnit) (_ : PUnit) => if x = Sum.inr PUnit.unit then 1 else 0)
    (fun _ _ h => absurd rfl h)

/-- Projection followed by inclusion is the identity off the extra basis vector and zero on it. -/
theorem mat_coendExtraProj_comp_incl (x y : G ⊕ PUnit) :
    mat (coendExtraProj (k := k) (ω := ω) ≫ coendExtraIncl) x y =
      if x = y ∧ x ≠ Sum.inr PUnit.unit then 1 else 0 := by
  rw [mat_comp_apply]
  change ∑ g : G, (if x = Sum.inl g then (1 : k) else 0) * (if y = Sum.inl g then 1 else 0) = _
  rcases x with a | ⟨⟩
  · rw [Finset.sum_eq_single a] <;> simp +contextual [eq_comm]
  · simp

/-- The inclusion of the coend followed by the projection is the identity. -/
theorem coendExtraIncl_comp_proj :
    coendExtraIncl ≫ coendExtraProj = 𝟙 (coendObj k ω) := by
  apply hom_ext
  intro g g'
  rw [mat_comp_apply, mat_id_apply]
  change ∑ x : G ⊕ PUnit, (if x = Sum.inl g then (1 : k) else 0) *
    (if x = Sum.inl g' then 1 else 0) = _
  simp [eq_comm]

/-- The extra basis vector has coordinate one. -/
theorem coendExtraJunk_comp_coord :
    coendExtraJunk ≫ coendExtraCoord = 𝟙 (𝟙_ (VecG k ω)) := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_comp_apply, mat_id_apply]
  change ∑ x : G ⊕ PUnit, (if x = Sum.inr PUnit.unit then (1 : k) else 0) *
    (if x = Sum.inr PUnit.unit then 1 else 0) = _
  simp

/-- The extra basis vector projects to zero. -/
theorem coendExtraJunk_comp_proj :
    coendExtraJunk ≫ coendExtraProj = (0 : 𝟙_ (VecG k ω) ⟶ coendObj k ω) := by
  apply hom_ext
  rintro ⟨⟩ g
  rw [mat_comp_apply]
  change ∑ x : G ⊕ PUnit, (if x = Sum.inr PUnit.unit then (1 : k) else 0) *
    (if x = Sum.inl g then 1 else 0) = 0
  simp

/-- The larger object is the sum of the coend and the extra basis vector. -/
theorem coendExtra_decomposition :
    coendExtraProj ≫ coendExtraIncl + coendExtraCoord ≫ coendExtraJunk =
      𝟙 (coendExtra k ω) := by
  apply hom_ext
  intro x y
  rw [mat_add_apply, mat_coendExtraProj_comp_incl, mat_comp_apply, mat_id_apply]
  change _ + ∑ _u : PUnit, (if x = Sum.inr PUnit.unit then (1 : k) else 0) *
    (if y = Sum.inr PUnit.unit then 1 else 0) = _
  rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩ <;> simp
  exact if_congr ⟨congrArg _, Sum.inl.inj⟩ rfl rfl

/-- The coend is not all of the larger object. -/
theorem coendExtraProj_comp_incl_ne_id [Nontrivial k] :
    coendExtraProj ≫ coendExtraIncl ≠ 𝟙 (coendExtra k ω) := by
  intro h
  have h1 := congrArg (fun f => mat f (Sum.inr PUnit.unit) (Sum.inr PUnit.unit)) h
  simp only [mat_id_apply] at h1
  rw [mat_coendExtraProj_comp_incl] at h1
  simp at h1

end Extra

end VecG

end TensorCat
