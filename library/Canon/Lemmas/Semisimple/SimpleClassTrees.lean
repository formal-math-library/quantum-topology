import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.Semisimple.TreeBasis

/-!
# Trees through the simple objects of a semisimple category

Let `C` be a semisimple locally finite linear category over an algebraically closed field `k`.
The chosen representatives `n.1.out` of the classes `n : CategoryTheory.SimpleClass C` of simple
objects form a Hom-orthogonal family with scalar endomorphisms, and every object is a finite
direct sum of members of the family. Hence, for a `k`-linear functor `F` from `C`, an object `Z`
of `C` and an object `d` of the target, bases of the spaces `Z ⟶ n.1.out` and
`F.obj n.1.out ⟶ d` give a basis of `F.obj Z ⟶ d` made of the trees through the simple objects.

* `Semisimple.homOrthogonal_simpleClass_out`, `Semisimple.exists_eq_smul_id_simpleClass_out`,
  `Semisimple.nonempty_decomposition_simpleClass_out`: the three properties of the family.
* `Semisimple.linearIndependent_tree_simpleClass`, `Semisimple.span_tree_simpleClass`: the trees
  are linearly independent and span.
-/

open CategoryTheory

namespace CategoryTheory.Semisimple

universe w v u v' u'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Two classes of simple objects with isomorphic representatives are equal. -/
theorem simpleClass_eq_of_iso_out {n n' : CategoryTheory.SimpleClass C}
    (e : n.1.out ≅ n'.1.out) : n = n' := by
  apply Subtype.ext
  rw [← Quotient.out_eq n.1, ← Quotient.out_eq n'.1]
  exact _root_.Quotient.sound ⟨e⟩

/-- Every simple object is isomorphic to the representative of a class of simple objects. -/
theorem exists_iso_simpleClass_out (Z : C) (hZ : Simple Z) :
    ∃ n : CategoryTheory.SimpleClass C, Nonempty (Z ≅ n.1.out) := by
  obtain ⟨e⟩ : Nonempty ((_root_.Quotient.mk (isIsomorphicSetoid C) Z).out ≅ Z) :=
    _root_.Quotient.mk_out (s := isIsomorphicSetoid C) Z
  exact ⟨⟨_root_.Quotient.mk (isIsomorphicSetoid C) Z, Simple.of_iso e⟩, ⟨e.symm⟩⟩

variable [TensorCat.IsLocallyFinite k C]

include k in
/-- The representatives of the classes of simple objects are Hom-orthogonal. -/
theorem homOrthogonal_simpleClass_out :
    HomOrthogonal (fun n : CategoryTheory.SimpleClass C => n.1.out) :=
  FSymbol.homOrthogonal_of_simple (k := k) _ (fun n => n.2) fun _ _ h =>
    simpleClass_eq_of_iso_out h.some

/-- The endomorphisms of a representative of a class of simple objects are scalars. -/
theorem exists_eq_smul_id_simpleClass_out [IsAlgClosed k] (n : CategoryTheory.SimpleClass C)
    (f : n.1.out ⟶ n.1.out) : ∃ c : k, f = c • 𝟙 n.1.out :=
  have := n.2
  FSymbol.exists_eq_smul_id_of_simple n.1.out f

include k in
/-- Every object of a semisimple locally finite category is a finite direct sum of
representatives of classes of simple objects. -/
theorem nonempty_decomposition_simpleClass_out [TensorCat.IsSemisimple C] (Z : C) :
    Nonempty (Decomposition (fun n : CategoryTheory.SimpleClass C => n.1.out) Z) :=
  FSymbol.nonempty_decomposition_of_simple (k := k) _ exists_iso_simpleClass_out Z

variable [IsAlgClosed k] [TensorCat.IsSemisimple C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] {Z : C} {d : D}
  {ι κ : CategoryTheory.SimpleClass C → Type*}
  (B : ∀ n : CategoryTheory.SimpleClass C, Module.Basis (ι n) k (Z ⟶ n.1.out))
  (W : ∀ n : CategoryTheory.SimpleClass C, Module.Basis (κ n) k (F.obj n.1.out ⟶ d))

/-- In a semisimple locally finite category over an algebraically closed field, the trees
`F.map (B n u) ≫ W n v` through the simple objects are linearly independent. -/
theorem linearIndependent_tree_simpleClass :
    LinearIndependent k
      (fun j : Σ n, ι n × κ n => F.map (B j.1 j.2.1) ≫ W j.1 j.2.2) :=
  (nonempty_decomposition_simpleClass_out (k := k) Z).some.linearIndependent_tree F B W
    (homOrthogonal_simpleClass_out (k := k)) exists_eq_smul_id_simpleClass_out

omit [IsAlgClosed k] in
/-- In a semisimple locally finite category, the trees `F.map (B n u) ≫ W n v` through the simple
objects span the morphisms `F.obj Z ⟶ d`. -/
theorem span_tree_simpleClass :
    ⊤ ≤ Submodule.span k
      (Set.range fun j : Σ n, ι n × κ n => F.map (B j.1 j.2.1) ≫ W j.1 j.2.2) :=
  (nonempty_decomposition_simpleClass_out (k := k) Z).some.span_tree F B W

end CategoryTheory.Semisimple
