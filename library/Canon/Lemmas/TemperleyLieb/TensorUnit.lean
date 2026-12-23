import Canon.Lemmas.TemperleyLieb.TensorLaws
import Canon.Lemmas.TemperleyLieb.Interchange

/-!
# Unit laws of juxtaposition

Juxtaposing the empty diagram on the right of a diagram gives the diagram back
(`tensorPartner_idPartner_zero`, `Diagram.tensor_id_zero`, `tensorLin_id_zero`); on the left it
does so up to the identification of `0 + m` with `m` (`tensorPartner_idPartner_zero_left`,
`Diagram.id_zero_tensor_heq`, `tensorLin_id_zero_left_heq`). Juxtaposition with a diagram on one
strand is associative on the nose, because `m + (m' + 1)` and `m + m' + 1` are the same natural
number by definition (`Diagram.tensor_tensor_one`, `tensorLin_tensorLin_one`).
-/

namespace TemperleyLiebB

open Sum

variable {m n m' n' : ℕ}

/-- Juxtaposing a pairing with the empty pairing on its right gives the pairing back. -/
theorem tensorPartner_idPartner_zero (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    tensorPartner f (idPartner 0) = f := by
  funext w
  obtain ⟨w, rfl⟩ := (tensorEquiv m n 0 0).surjective w
  rcases w with u | v
  · rw [tensorPartner_apply, Sum.map_inl]
    have h : ∀ u : Fin m ⊕ Fin n, tensorEquiv m n 0 0 (inl u) = u := by
      rintro (i | j)
      · rfl
      · rfl
    rw [h, h]
  · rcases v with i | i <;> exact i.elim0

/-- Juxtaposition with one more strand is associative without any identification of the
boundary points: the two bracketings have the same type. -/
theorem tensorPartner_tensorPartner_one (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (h : Fin 1 ⊕ Fin 1 → Fin 1 ⊕ Fin 1) :
    tensorPartner (tensorPartner f g) h = tensorPartner f (tensorPartner g h) := by
  funext w
  have key : ∀ w : Fin (m + m' + 1) ⊕ Fin (n + n' + 1), assocCast m n m' n' 1 1 w = w := by
    rintro (i | j)
    · rfl
    · rfl
  have := assocCast_tensorPartner f g h w
  rwa [key, key] at this

/-- The identification of the boundary points of a strip with those of the same strip with an
empty strip on its left. -/
def zeroAddCast (m n : ℕ) : Fin m ⊕ Fin n → Fin (0 + m) ⊕ Fin (0 + n) :=
  Sum.map (Fin.cast (Nat.zero_add m).symm) (Fin.cast (Nat.zero_add n).symm)

/-- Juxtaposing the empty pairing on the left of a pairing gives the pairing back, up to the
identification of the boundary points. -/
theorem tensorPartner_idPartner_zero_left (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (v : Fin m ⊕ Fin n) :
    tensorPartner (idPartner 0) f (zeroAddCast m n v) = zeroAddCast m n (f v) := by
  have h : ∀ v : Fin m ⊕ Fin n, zeroAddCast m n v = tensorEquiv 0 0 m n (inr v) := by
    rintro (i | j)
    · rw [tensorEquiv_inr_inl]
      simp only [zeroAddCast, Sum.map_inl]
      congr 1
      ext
      simp
    · rw [tensorEquiv_inr_inr]
      simp only [zeroAddCast, Sum.map_inr]
      congr 1
      ext
      simp
  rw [h, h, tensorPartner_apply, Sum.map_inr]

namespace Diagram

/-- Placing the empty diagram to the right of a diagram gives the diagram back. -/
theorem tensor_id_zero (D : Diagram m n) : D.tensor (Diagram.id 0) = D :=
  Subtype.ext (tensorPartner_idPartner_zero D.1)

/-- Juxtaposition with a diagram on one strand is associative; the two bracketings have the
same type. -/
theorem tensor_tensor_one (D : Diagram m n) (E : Diagram m' n') (F : Diagram 1 1) :
    (D.tensor E).tensor F = D.tensor (E.tensor F) :=
  Subtype.ext (tensorPartner_tensorPartner_one D.1 E.1 F.1)

/-- Two diagrams whose numbers of boundary points are equal, and whose pairings correspond
under the identification of the boundary points, are equal up to this identification. -/
theorem heq_of_cast {m₁ n₁ : ℕ} (hm : m₁ = m) (hn : n₁ = n) (D₁ : Diagram m₁ n₁)
    (D : Diagram m n)
    (h : ∀ v, D₁.1 (Sum.map (Fin.cast hm.symm) (Fin.cast hn.symm) v) =
      Sum.map (Fin.cast hm.symm) (Fin.cast hn.symm) (D.1 v)) : HEq D₁ D := by
  subst hm hn
  have h' : D₁ = D := Subtype.ext (funext fun v => by simpa using h v)
  rw [h']

/-- Placing the empty diagram to the left of a diagram gives the diagram back, up to the
identification of `0 + m` with `m`. -/
theorem id_zero_tensor_heq (D : Diagram m n) : HEq ((Diagram.id 0).tensor D) D :=
  heq_of_cast (Nat.zero_add m) (Nat.zero_add n) _ D (tensorPartner_idPartner_zero_left D.1)

end Diagram

variable {k : Type*} [CommRing k]

/-- Placing the empty diagram to the right of a combination of diagrams gives the combination
back: the right unit law of juxtaposition. -/
theorem tensorLin_id_zero (x : Diagram m n →₀ k) :
    tensorLin x (Finsupp.single (Diagram.id 0) (1 : k)) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [LinearMap.map_add₂, h₁, h₂]
  | single D r => rw [tensorLin_single_single, Diagram.tensor_id_zero, mul_one]

/-- Juxtaposition with a combination of diagrams on one strand is associative; the two
bracketings have the same type. -/
theorem tensorLin_tensorLin_one (x : Diagram m n →₀ k) (y : Diagram m' n' →₀ k)
    (z : Diagram 1 1 →₀ k) : tensorLin (tensorLin x y) z = tensorLin x (tensorLin y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [LinearMap.map_add₂, h₁, h₂]
  | single D r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single E r' =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single F r'' =>
        rw [tensorLin_single_single, tensorLin_single_single, tensorLin_single_single,
          tensorLin_single_single, Diagram.tensor_tensor_one, mul_assoc]

/-- Transporting a combination of diagrams along a map of diagrams that is the identity up to an
identification of the numbers of boundary points gives the combination back, up to this
identification. -/
theorem mapDomain_heq {m₁ n₁ : ℕ} (hm : m₁ = m) (hn : n₁ = n)
    (φ : Diagram m n → Diagram m₁ n₁) (hφ : ∀ D, HEq (φ D) D) (x : Diagram m n →₀ k) :
    HEq (Finsupp.mapDomain φ x) x := by
  subst hm hn
  have h : φ = id := funext fun D => eq_of_heq (hφ D)
  rw [h, Finsupp.mapDomain_id]

/-- Placing the empty diagram to the left of a combination of diagrams gives the combination
back, up to the identification of `0 + m` with `m`: the left unit law of juxtaposition. -/
theorem tensorLin_id_zero_left_heq (x : Diagram m n →₀ k) :
    HEq (tensorLin (Finsupp.single (Diagram.id 0) (1 : k)) x) x := by
  have h : tensorLin (Finsupp.single (Diagram.id 0) (1 : k)) x =
      Finsupp.mapDomain (fun D : Diagram m n => (Diagram.id 0).tensor D) x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, Finsupp.mapDomain_add, h₁, h₂]
    | single D r => rw [tensorLin_single_single, Finsupp.mapDomain_single, one_mul]
  rw [h]
  exact mapDomain_heq (Nat.zero_add m) (Nat.zero_add n) _ Diagram.id_zero_tensor_heq x

end TemperleyLiebB
