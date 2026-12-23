import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeParts
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeRepresentatives
import Canon.Lemmas.MainEquivalence.HighestParts.IrreducibleLabels
import Canon.Lemmas.MainEquivalence.Torus.Reductive

/-!
# Labels are sums of irreducible labels

The labels are the graded representations of a reductive group with bounded weights.  They are sums
of irreducible ones.  If each representation of the group has a weight that is at least zero, the
degree of a label that is not zero is a natural number.

## Main results

* `MainEquivalence.exists_simple_labels`: labels are sums.
* `MainEquivalence.nonneg_of_hasWeight`: the degrees.
* `MainEquivalence.isIrreducibleLabel_of_simple`: the summands of labels of one degree.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod Limits
open scoped TensorProduct

namespace MainEquivalence

/-- Semisimple objects are sums of simple ones in a part of a category that contains the summands of
its objects. -/
theorem exists_simple_bicone {C : Type*} [Category* C] [Preadditive C] {P : ObjectProperty C}
    (hP : ∀ {V W : C} (i : W ⟶ V) (r : V ⟶ W), i ≫ r = 𝟙 W → P V → P W) (V : P.FullSubcategory)
    (hV : TensorCat.IsSemisimpleObject V.obj) :
    ∃ (m : ℕ) (T : Fin m → P.FullSubcategory) (b : Bicone T), b.pt = V ∧
      ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt ∧ ∀ j, Simple (T j).obj := by
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hV
  have h (j) : (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j = 𝟙 _ := by simp
  let T (j) : P.FullSubcategory := ⟨S j, hP _ _ (h j) V.2⟩
  refine ⟨m, T, ⟨V, fun j => P.homMk (e.hom ≫ b.π j), fun j => P.homMk (b.ι j ≫ e.inv),
    fun j j' => P.hom_ext ?_⟩, rfl, P.ι.map_injective ((P.ι.map_sum _ _).trans ?_), hS⟩
  · change (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j' = _
    rw [Category.assoc, e.inv_hom_id_assoc]
    rcases eq_or_ne j j' with rfl | h
    · rw [bicone_ι_π_self, dif_pos rfl]
      rfl
    · rw [bicone_ι_π_ne _ h, dif_neg h]
      rfl
  · have h₁ := congrArg (fun x => e.hom ≫ x ≫ e.inv) (IsBilimit.total hb)
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h₁

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The weight of a representation is that of its summands. -/
theorem HasWeight.of_retract {ζ : H →ₐc[k] AddMonoidAlgebra k ℤ} {w : ℤ} {V W : FDComod.{u, u} k H}
    (hV : HasWeight ζ w V) {i : W ⟶ V} {r : V ⟶ W} (h : i ≫ r = 𝟙 W) : HasWeight ζ w W := by
  intro x
  have h₁ := map_mem_weightSpace ζ r (hV (Hom.toLinearMap i x))
  exact (congrArg (· ∈ weightSpace ζ W w)
    (LinearMap.congr_fun (congrArg Hom.toLinearMap h) x)).mp h₁

variable {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Labels are sums of irreducible ones.** -/
theorem exists_simple_labels [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (V : (levelRepresentations ψ).FullSubcategory) :
    ∃ (m : ℕ) (T : Fin m → (levelRepresentations ψ).FullSubcategory) (b : Bicone T), b.pt = V ∧
      ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt ∧ ∀ j, Simple (T j).obj := by
  have hT := isReductive_addMonoidAlgebra k ℤ
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := hT.1
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) := .trans (S := H) inferInstance
    inferInstance
  have := connectedSpace_addMonoidAlgebra k ℤ
  obtain ⟨h, _⟩ := isReductive_tensorProduct hH hT
  exact exists_simple_bicone (fun {V W} i r h => levelRepresentations_of_injective i
    (Function.LeftInverse.injective (f := Hom.toLinearMap i) (g := Hom.toLinearMap r) fun x =>
      LinearMap.congr_fun (congrArg Hom.toLinearMap h) x)) V
    (h.isActSemisimple V.obj).isSemisimpleObject

/-- **The degree of a label that is not zero** is at least zero, if each representation of the group
has a weight that is at least zero. -/
theorem nonneg_of_hasWeight
    (hψ : ∀ V : FDComod.{u, u} k H, (∀ n, 0 ≤ n → weightSpace ψ V n = ⊥) → Subsingleton V)
    {V : (levelRepresentations ψ).FullSubcategory} [Nontrivial V.obj] {w : ℤ}
    (hV : HasWeight (degreeCocharacter k H) w V.obj) : 0 ≤ w := by
  by_contra! hw
  refine not_subsingleton V.obj (hψ (corestrictObj (graphHom (.id k H) 1).toCoalgHom V.obj)
    fun n hn => (Submodule.eq_bot_iff _).2 fun v hv => ?_)
  have h := act_levelCocharacter (BialgHom.comp_id ψ) hV (n - w) v
  rw [sub_add_cancel, act_weightFunctional_eq _ _ hv n, if_pos rfl] at h
  have h' := act_weightFunctional_mem (levelCocharacter ψ) V.obj (n - w) v
  rw [V.property _ (by omega), Submodule.mem_bot] at h'
  exact h.symm.trans h'

/-- **Irreducible representations of one degree** are irreducible labels of this degree. -/
theorem isIrreducibleLabel_of_simple {w : ℕ} {V : (levelRepresentations ψ).FullSubcategory}
    [Simple V.obj] (hV : HasWeight (degreeCocharacter k H) w V.obj) : IsIrreducibleLabel w V := by
  obtain ⟨⟨⟨⟨v⟩, U⟩, hU⟩, e, ⟨g⟩⟩ := exists_ofBounded_iso hV
  obtain rfl : w = v := Discrete.eq_of_hom g
  let i : corestrictObj (ofDegree k H w) U ≅ V.obj := (levelRepresentations ψ).ι.mapIso e
  have : Simple (corestrictObj (ofDegree k H w) U) := .of_iso i
  exact ⟨⟨U, hU⟩, LanglandsSatake.simple_of_simple_corestrictObj (ofDegree k H w) U, ⟨e⟩⟩

end MainEquivalence

end
