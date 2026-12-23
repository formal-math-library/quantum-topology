/-
Graded vector spaces in the matrix model: a tensorator between the categories of two cocycles
gives a 2-cochain.
-/
import Canon.TensorCat.VecG

/-!
# The 2-cochain of a tensorator between two categories `Vec_G^ω`

Let `ω` and `ω'` be 3-cocycles on a group `G`. An object of `Vec_G^ω` has the same basis and
the same degrees as an object of `Vec_G^ω'`, and a morphism the same matrix. A natural family
of isomorphisms between the tensor products for `ω'` and those for `ω` that carries one
associator to the other has a scalar `ψ a b` on each object `δ_a ⊗ δ_b`, and the two cocycles
differ by the coboundary of the 2-cochain `ψ`.

* `TensorCat.VecG.exists_cochain_of_tensorator`: the cochain.
-/

namespace TensorCat

namespace VecG

universe u v

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω ω' : groupCohomology.mulCocycles₃ G kˣ}

/-- The matrix entry of a composite through an object with one basis vector. -/
theorem mat_comp_of_forall_eq {X Y Z : VecG k ω} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι)
    (l : Z.ι) (j : Y.ι) (hj : ∀ j' : Y.ι, j' = j) :
    mat (f ≫ g) i l = mat f i j * mat g j l := by
  rw [mat_comp_apply, Finset.sum_eq_single j]
  · intro j' _ h
    exact absurd (hj j') h
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The morphism of `Vec_G^ω'` with the matrix of a morphism `f` of `Vec_G^ω` has the matrix
of `f`. -/
theorem mat_ofMat_mat {X Y : VecG k ω} (f : X ⟶ Y) :
    mat (ofMat (X := Obj.of k ω' X.ι X.deg) (Y := Obj.of k ω' Y.ι Y.deg) (mat f)
      (preservesDeg_mat f)) = mat f :=
  rfl

/-- A natural family of isomorphisms from the tensor products for the cocycle `ω'` to those
for `ω`, on the same bases, that carries one associator to the other shows that the two
cocycles differ by the coboundary of a 2-cochain: its scalars on the objects
`δ_a ⊗ δ_b`.  Here an object `X` of `Vec_G^ω` is read in `Vec_G^ω'` as
`Obj.of k ω' X.ι X.deg` and a morphism `f` as the morphism with the matrix of `f`. -/
theorem exists_cochain_of_tensorator
    (t : ∀ X Y : VecG k ω, Obj.of k ω' X.ι X.deg ⊗ Obj.of k ω' Y.ι Y.deg ⟶
      Obj.of k ω' (X ⊗ Y).ι (X ⊗ Y).deg)
    (s : ∀ X Y : VecG k ω, Obj.of k ω' (X ⊗ Y).ι (X ⊗ Y).deg ⟶
      Obj.of k ω' X.ι X.deg ⊗ Obj.of k ω' Y.ι Y.deg)
    (hts : ∀ X Y, t X Y ≫ s X Y = 𝟙 _)
    (hl : ∀ {X Y : VecG k ω} (f : X ⟶ Y) (Z : VecG k ω),
      ofMat (X := Obj.of k ω' X.ι X.deg) (Y := Obj.of k ω' Y.ι Y.deg) (mat f)
          (preservesDeg_mat f) ▷ Obj.of k ω' Z.ι Z.deg ≫ t Y Z =
        t X Z ≫ ofMat (X := Obj.of k ω' (X ⊗ Z).ι (X ⊗ Z).deg)
          (Y := Obj.of k ω' (Y ⊗ Z).ι (Y ⊗ Z).deg) (mat (f ▷ Z)) (preservesDeg_mat (f ▷ Z)))
    (hr : ∀ (Z : VecG k ω) {X Y : VecG k ω} (f : X ⟶ Y),
      Obj.of k ω' Z.ι Z.deg ◁ ofMat (X := Obj.of k ω' X.ι X.deg)
          (Y := Obj.of k ω' Y.ι Y.deg) (mat f) (preservesDeg_mat f) ≫ t Z Y =
        t Z X ≫ ofMat (X := Obj.of k ω' (Z ⊗ X).ι (Z ⊗ X).deg)
          (Y := Obj.of k ω' (Z ⊗ Y).ι (Z ⊗ Y).deg) (mat (Z ◁ f)) (preservesDeg_mat (Z ◁ f)))
    (ha : ∀ X Y Z : VecG k ω,
      t X Y ▷ Obj.of k ω' Z.ι Z.deg ≫ t (X ⊗ Y) Z ≫
          ofMat (X := Obj.of k ω' ((X ⊗ Y) ⊗ Z).ι ((X ⊗ Y) ⊗ Z).deg)
            (Y := Obj.of k ω' (X ⊗ Y ⊗ Z).ι (X ⊗ Y ⊗ Z).deg) (mat (α_ X Y Z).hom)
            (preservesDeg_mat (α_ X Y Z).hom) =
        (α_ (Obj.of k ω' X.ι X.deg) (Obj.of k ω' Y.ι Y.deg) (Obj.of k ω' Z.ι Z.deg)).hom ≫
          Obj.of k ω' X.ι X.deg ◁ t Y Z ≫ t X (Y ⊗ Z)) :
    ∃ ψ : G → G → kˣ, ∀ a b c,
      ω'.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c := by
  let u2 : PUnit × PUnit := (PUnit.unit, PUnit.unit)
  let m : G → G → k := fun a b => mat (t (single k ω a) (single k ω b)) u2 u2
  let d : G → G → k := fun a b => mat (s (single k ω a) (single k ω b)) u2 u2
  let σ : ∀ a b : G, single k ω a ⊗ single k ω b ≅ single k ω (a * b) := fun a b =>
    monoIso (Equiv.prodPUnit PUnit) (fun _ => rfl) (fun _ => 1)
  have hmd : ∀ a b, m a b * d a b = 1 := by
    intro a b
    have h := congrArg (fun f => mat f u2 u2) (hts (single k ω a) (single k ω b))
    rw [mat_comp_of_forall_eq _ _ _ _ u2 (fun _ => rfl), mat_id, Matrix.one_apply_eq] at h
    exact h
  let ψ : G → G → kˣ := fun a b => Units.mkOfMulEqOne (m a b) (d a b) (hmd a b)
  refine ⟨ψ, fun a b c => ?_⟩
  apply Units.ext
  simp only [Units.val_mul]
  change (ω'.1 a b c : k) * m b c * m a (b * c) = (ω.1 a b c : k) * m a b * m (a * b) c
  have h1 : mat (t (single k ω a ⊗ single k ω b) (single k ω c))
      ((PUnit.unit, PUnit.unit), PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit) =
        m (a * b) c := by
    have h := congrArg (fun f => mat f ((PUnit.unit, PUnit.unit), PUnit.unit) u2)
      (hl (σ a b).hom (single k ω c))
    rw [mat_comp_of_forall_eq _ _ _ _ u2 (fun _ => rfl),
      mat_comp_of_forall_eq _ _ _ _ ((PUnit.unit, PUnit.unit), PUnit.unit) (fun _ => rfl),
      mat_whiskerRight, mat_ofMat_mat, mat_ofMat_mat, mat_whiskerRight, if_pos rfl] at h
    change 1 * m (a * b) c = _ * 1 at h
    rw [one_mul, mul_one] at h
    exact h.symm
  have h2 : mat (t (single k ω a) (single k ω b ⊗ single k ω c))
      (PUnit.unit, (PUnit.unit, PUnit.unit)) (PUnit.unit, (PUnit.unit, PUnit.unit)) =
        m a (b * c) := by
    have h := congrArg (fun f => mat f (PUnit.unit, (PUnit.unit, PUnit.unit)) u2)
      (hr (single k ω a) (σ b c).hom)
    rw [mat_comp_of_forall_eq _ _ _ _ u2 (fun _ => rfl),
      mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, (PUnit.unit, PUnit.unit)) (fun _ => rfl),
      mat_whiskerLeft, mat_ofMat_mat, mat_ofMat_mat, mat_whiskerLeft, if_pos rfl] at h
    change 1 * m a (b * c) = _ * 1 at h
    rw [one_mul, mul_one] at h
    exact h.symm
  have h := congrArg (fun f => mat f ((PUnit.unit, PUnit.unit), PUnit.unit)
    (PUnit.unit, (PUnit.unit, PUnit.unit))) (ha (single k ω a) (single k ω b) (single k ω c))
  rw [mat_comp_of_forall_eq _ _ _ _ ((PUnit.unit, PUnit.unit), PUnit.unit) (fun _ => rfl),
    mat_comp_of_forall_eq _ _ _ _ ((PUnit.unit, PUnit.unit), PUnit.unit) (fun _ => rfl),
    mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, (PUnit.unit, PUnit.unit)) (fun _ => rfl),
    mat_comp_of_forall_eq _ _ _ _ (PUnit.unit, (PUnit.unit, PUnit.unit)) (fun _ => rfl),
    mat_whiskerRight, mat_whiskerLeft, mat_ofMat_mat, mat_associator_hom, mat_associator_hom,
    if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, h1, h2] at h
  change m a b * (m (a * b) c * (ω.1 a b c : k)) =
    (ω'.1 a b c : k) * (m b c * m a (b * c)) at h
  rw [mul_assoc, ← h]
  ring

end VecG

end TensorCat
