import Canon.Other.Proofs.Lemmas.Category.Collage
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesAt
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.CollageVertical

/-!
# The fibres of boxes over the bottom

The boxes of one index ending at one vertex are the fibre over them of the functor from boxes to
maps into the index and vertices, so this fibre is weakly contractible and final among the boxes
mapping to them.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace Canon.Bordism.FamilyBoxes

variable {n : ℕ} {k : MultiSimplex n} {a : SimplexCategory}
  (I : IntervalGrid (fun i ↦ (k i).len) a.len)

variable (θ : Over k) (r : Fin (a.len + 1))

theorem toOver_forget_obj (X : At I θ r) :
    (toOver k I).obj ((At.forget I θ r).obj X) = (op θ, r) :=
  Prod.ext rfl X.base.property

theorem fibreArrows_toComma (X : At I θ r) :
    fibreArrows (toOver k I) (op θ, r) ((At.toComma I θ r).obj X) := by
  have key : ∀ {Z Z' : (Over k)ᵒᵖ × Fin (a.len + 1)} (e : Z = Z') (u : Z ⟶ Z'),
      HEq u.1 (𝟙 Z.1) → u = eqToHom e := by
    rintro Z _ rfl u hu
    exact Prod.ext (eq_of_heq hu) (Subsingleton.elim _ _)
  exact ⟨toOver_forget_obj I θ r X, key _ _ HEq.rfl⟩

/-- The boxes of one index ending at one vertex, in the fibre over them. -/
def At.toFibre : At I θ r ⥤ (fibreArrows (toOver k I) (op θ, r)).FullSubcategory :=
  ObjectProperty.lift _ (At.toComma I θ r) (fibreArrows_toComma I θ r)

theorem At.faithful_toFibre : (At.toFibre I θ r).Faithful := by
  refine ⟨fun {X Y f g} e ↦ OrderTotal.hom_ext ?_⟩
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (congrArg (fun u ↦ u.hom.left.base) e))

theorem At.full_toFibre : (At.toFibre I θ r).Full := by
  refine ⟨fun {X Y} f ↦ ?_⟩
  have hid : f.hom.left.index = 𝟙 θ.left := by
    have h := congrArg (fun u ↦ u.1.unop.left) (CostructuredArrow.w f.hom)
    exact (Category.id_comp _).symm.trans h
  refine ⟨⟨ObjectProperty.homMk (Over.homMk f.hom.left.base f.hom.left.base_comp), ?_⟩, ?_⟩
  · intro p
    have h : SegalGamma.Covers (f.hom.left.index p.1) p.2 p.2 := by
      rw [hid]; exact ⟨le_rfl, Nat.lt_succ_self _⟩
    exact ⟨fun s ↦ (f.hom.left.nests p.1 p.2 p.2 h s).1,
      fun s ↦ (f.hom.left.nests p.1 p.2 p.2 h s).2⟩
  · exact ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      (FamilyBoxes.hom_ext rfl hid.symm))

theorem At.essSurj_toFibre : (At.toFibre I θ r).EssSurj := by
  refine ⟨fun ⟨x, e, he⟩ ↦ ?_⟩
  obtain ⟨⟨p, t, v, o, l, l', h₁, h₂, h₃, h₄⟩, ⟨⟨⟩⟩, u⟩ := x
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  obtain rfl : θ = Over.mk o := (Opposite.op_injective e₁).symm
  let X : At I (Over.mk o) r :=
    { base := ⟨Over.mk t, e₂⟩
      point := ⟨fun e ↦ (OrderDual.toDual (l e.1 e.2), l' e.1 e.2), h₁, h₂, h₃, h₄⟩ }
  exact ⟨X, ⟨(fibreArrows _ _).isoMk (CostructuredArrow.isoMk (Iso.refl _) (by
    obtain ⟨e', he'⟩ := fibreArrows_toComma I (Over.mk o) r X
    show (toOver k I).map (𝟙 _) ≫ u = ((At.toComma I (Over.mk o) r).obj X).hom
    rw [he', CategoryTheory.Functor.map_id, Category.id_comp]
    exact he))⟩⟩

theorem At.isEquivalence_toFibre : (At.toFibre I θ r).IsEquivalence :=
  have := At.faithful_toFibre I θ r
  have := At.full_toFibre I θ r
  have := At.essSurj_toFibre I θ r
  { }

/-- The fibres of boxes over the bottom are weakly contractible. -/
theorem isWeakEquivalence_fibreArrows (b : (Over k)ᵒᵖ × Fin (a.len + 1)) :
    IsWeakEquivalence (terminal.from (nerve (fibreArrows (toOver k I) b).FullSubcategory)) := by
  obtain ⟨⟨θ⟩, r⟩ := b
  have := At.isEquivalence_toFibre I θ r
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (At.toFibre I θ r).inv
    (isWeakEquivalence_terminalFrom_nerve_at I θ r)

/-- The fibres of boxes over the bottom are final among the boxes mapping to their points. -/
theorem isWeakEquivalence_fibreArrows_under (b : (Over k)ᵒᵖ × Fin (a.len + 1))
    (x : CostructuredArrow (toOver k I) b) :
    IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow x (fibreArrows (toOver k I) b).ι))) := by
  obtain ⟨⟨θ⟩, r⟩ := b
  have := At.isEquivalence_toFibre I θ r
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence
    (StructuredArrow.pre x (At.toFibre I θ r) _).inv (at_toComma_final (θ := θ) (r := r) x)

end Canon.Bordism.FamilyBoxes
