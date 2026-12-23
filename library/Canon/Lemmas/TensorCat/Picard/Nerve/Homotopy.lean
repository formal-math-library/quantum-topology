/-
The homotopy groups of the classifying space of a closed class of bimodule categories.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.TensorCat.Picard.Nerve.Spheres

/-!
# The homotopy groups of the realisation of the nerve

Let `S` be a closed class of bimodule categories presented by a categorical group `P`, with Kan
nerve. At any vertex the realisation of the nerve has

* `TensorCat.BimodClass.exists_pi_one_equiv`: `π₁` the classes of objects under the product;
* `TensorCat.BimodClass.nonempty_pi_two_mulEquiv`: `π₂` the automorphisms of the unit of `P`;
* `TensorCat.BimodClass.nonempty_pi_three_mulEquiv`: `π₃` the units of the field;
* `TensorCat.BimodClass.subsingleton_pi_of_four_le`: the higher groups trivial.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory Simplicial

open scoped Topology

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}
variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)] [SSet.KanComplex S.sSet] (v : S.sSet _⦋0⦌)

section

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]

/-- **The fundamental group is the group of classes of objects.** -/
theorem exists_pi_one_equiv (pres : S.GroupPresentation P) :
    ∃ φ : Skeleton P ≃ π_ 1 (SSet.toTop.obj S.sSet) (SSet.realizationPoint v),
      ∀ a b, φ (a * b) = φ a * φ b := by
  let : Group (Skeleton P) := groupOfIsUnit IsCategoricalGroup.isUnit_skeleton
  obtain ⟨e⟩ := SSet.nonempty_pi_mulEquiv (n := 0) (v := v)
    (fun s => edgeValue pres s.1)
    (fun g => by
      obtain ⟨x, hx, rfl⟩ := exists_edgeValue_eq pres v g
      exact ⟨⟨x, hx⟩, rfl⟩)
    (fun y _ ⟨a, _⟩ ⟨b, _⟩ ⟨c, _⟩ ha hb hc => by
      subst ha hb hc
      exact edgeValue_mul pres y)
    fun s hs => exists_face_eq_of_edgeValue_eq_one pres s.2 hs
  exact ⟨e.symm.toEquiv, e.symm.map_mul⟩

/-- **The second homotopy group is the automorphism group of the unit.** -/
theorem nonempty_pi_two_mulEquiv (pres : S.GroupPresentation P) :
    Nonempty (π_ 2 (SSet.toTop.obj S.sSet) (SSet.realizationPoint v) ≃* Aut (𝟙_ P)) :=
  SSet.nonempty_pi_mulEquiv (n := 1) (v := v)
    (fun s => triangleValue pres s.2)
    (fun g => by
      obtain ⟨x, hx, rfl⟩ := exists_triangleValue_eq pres v g
      exact ⟨⟨x, hx⟩, rfl⟩)
    (fun y hfirst ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c, hc'⟩ ha hb hc => by
      subst ha hb hc
      exact triangleValue_mul pres (hfirst 0 (by decide)) hb' hc' ha')
    fun s hs => exists_face_eq_of_triangleValue_eq_one pres s.2 hs

end

omit [IsAlgClosed k] [Simple (𝟙_ C.carrier)] in
/-- **The higher homotopy groups are trivial.** -/
theorem subsingleton_pi_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    Subsingleton (π_ n (SSet.toTop.obj S.sSet) (SSet.realizationPoint v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  exact SSet.subsingleton_pi_of_forall_sphere (v := v) (n := m + 3)
    fun _ hs => Simplex.IsSphere.eq_const hs

/-- **The third homotopy group is the group of units of the field.** -/
theorem nonempty_pi_three_mulEquiv :
    Nonempty (π_ 3 (SSet.toTop.obj S.sSet) (SSet.realizationPoint v) ≃* kˣ) :=
  SSet.nonempty_pi_mulEquiv (n := 2) (v := v)
    (fun s => tetrahedronValue s.2)
    (fun r => by
      obtain ⟨x, hx, rfl⟩ := exists_tetrahedronValue_eq v r
      exact ⟨⟨x, hx⟩, rfl⟩)
    (fun y hfirst ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c, hc'⟩ ha hb hc => by
      subst ha hb hc
      exact tetrahedronValue_mul (hfirst 0 (by decide)) (hfirst 1 (by decide)) hb' hc' ha')
    fun s hs => exists_face_eq_of_tetrahedronValue_eq_one s.2 hs

end TensorCat.BimodClass

end
