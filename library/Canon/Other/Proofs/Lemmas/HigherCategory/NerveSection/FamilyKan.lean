import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.HornExtension
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Spaces of families are Kan complexes

For a diagram of quasicategories, the space of families of sections with a property is a Kan
complex when the property is invariant along invertible families over an interval; restriction
along a monomorphism of the base is then a Kan fibration.

## Main results

* `Canon.NerveSection.fibration_familyMap`
* `Canon.NerveSection.kanComplex_familySpace`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X X' : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}
  {P : NerveSection p F → Prop}

variable (p F P) in
/-- A property of sections is invariant along invertible families, relative to a property of their
restrictions: of the two ends of a family over an interval with invertible edges one has it if the
other does, provided both restrictions have theirs. -/
def IsInvariant (φ : X' ⟶ X) (P' : NerveSection (φ ≫ p) F → Prop) : Prop :=
  ∀ t : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) F,
    (∀ e : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e))) →
    (∀ a : (Δ[1] : SSet.{0}) _⦋0⦌, P' ((t.atParam a).pullback φ)) →
      ∀ a b : (Δ[1] : SSet.{0}) _⦋0⦌, P (t.atParam a) → P (t.atParam b)

/-- A family on the part over a horn and one on the part of the base extend to a family with the
property, when that is invariant along invertible families. -/
theorem exists_family_extension_horn (hF : ∀ c, SSet.Quasicategory (F.obj c)) {φ : X' ⟶ X} [Mono φ]
    {P' : NerveSection (φ ≫ p) F → Prop} (hinv : IsInvariant p F P φ P') {n : ℕ} (i : Fin (n + 2))
    (u : NerveSection (fst X ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet.{0}) ≫ p) F)
    (v : NerveSection (fst X' (Δ[n + 1] : SSet.{0}) ≫ φ ≫ p) F)
    (hu : IsFamily P u) (hv : IsFamily P' v)
    (h : ∀ {k} (x : X'.obj k)
      (b : ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet.{0}).obj k),
        u.app ((φ.app k x, b) : (X ⊗ _).obj k) = v.app ((x, b.1) : (X' ⊗ _).obj k)) :
    ∃ t : NerveSection (fst X (Δ[n + 1] : SSet.{0}) ≫ p) F, IsFamily P t ∧
      t.along (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι = u ∧ t.restrictBase φ = v := by
  obtain ⟨s, hsu, hsv, hs⟩ := exists_section_unionProd u v h
  obtain ⟨t, ht, hte⟩ := exists_extension_horn hF s fun z ⟨a, ha⟩ ↦ by
    rcases z.2 with hz | ⟨⟨x, hx⟩, -⟩
    · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (hsu ((z.1.1, ⟨z.1.2, hz.2⟩) :
          (X ⊗ ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex) : SSet.{0})) _⦋1⦌)).symm
        (hu.2 _ ⟨a, ha⟩)
    · have hx' : x = X'.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (X'.map (SimplexCategory.δ (n := 0) 1).op x) := by
        refine (mono_iff_injective (φ.app _)).1 inferInstance ?_
        rw [NatTrans.naturality_apply φ, NatTrans.naturality_apply φ, hx, ha,
          ← X.map_comp_apply, ← X.map_comp_apply]
        exact congrArg (fun g ↦ X.map g a)
          (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
      obtain ⟨⟨z₁, z₂⟩, hz⟩ := z
      obtain rfl : φ.app _ x = z₁ := hx
      exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (hsv ((x, z₂) : (X' ⊗ (Δ[n + 1] : SSet.{0})) _⦋1⦌)).symm
        (hv.2 _ ⟨_, hx'⟩)
  obtain ⟨htu, htv⟩ := hs t ht
  refine ⟨t, ⟨fun b ↦ ?_, hte⟩, htu, htv⟩
  have hP' : ∀ b, P' ((t.atParam b).pullback φ) := fun b ↦ by
    subst htv
    exact hv.1 b
  have hin : ∀ b, b ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj _ →
      P (t.atParam b) := fun b hb ↦ by
    subst htu
    exact hu.1 ⟨b, hb⟩
  rcases n with - | n
  · refine hinv t hte hP' (SSet.stdSimplex.obj₀Equiv.symm i) b (hin _ ?_)
    fin_cases i
    · refine SSet.mem_horn_of_missing _ 1 (by decide) fun k ↦ ?_
      exact (by decide : (0 : Fin 2) ≠ 1)
    · refine SSet.mem_horn_of_missing _ 0 (by decide) fun k ↦ ?_
      exact (by decide : (1 : Fin 2) ≠ 0)
  · exact hin b (by rw [SSet.horn_obj_zero]; trivial)

/-- Restriction of families along a monomorphism of the base is a Kan fibration when the property
is invariant along invertible families. -/
theorem fibration_familyMap (hF : ∀ c, SSet.Quasicategory (F.obj c)) {φ : X' ⟶ X} [Mono φ]
    {P' : NerveSection (φ ≫ p) F → Prop} (hP : ∀ s, P s → P' (s.pullback φ))
    (hinv : IsInvariant p F P φ P') : Fibration (familyMap φ hP) := by
  rw [fibration_iff]
  intro _ _ f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {f v} sq ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := exists_lift_familyMap hP f v sq.w fun u v hu hv h ↦
    exists_family_extension_horn hF hinv i u v hu hv h
  exact CommSq.HasLift.mk' ⟨g, hg, hg'⟩

/-- The section over nothing. -/
def botSection (B : SSet.{0}) :
    NerveSection (fst ((⊥ : X.Subcomplex) : SSet.{0}) B ≫ (⊥ : X.Subcomplex).ι ≫ p) F where
  app x := False.elim x.1.2
  compat _ x := False.elim x.1.2

theorem eq_botSection {B : SSet.{0}}
    (s : NerveSection (fst ((⊥ : X.Subcomplex) : SSet.{0}) B ≫ (⊥ : X.Subcomplex).ι ≫ p) F) :
    s = botSection B :=
  NerveSection.ext (funext fun _ ↦ funext fun x ↦ False.elim x.1.2)

/-- The space of families over nothing is a point. -/
noncomputable def isTerminalFamilySpaceBot :
    IsTerminal (familySpace ((⊥ : X.Subcomplex).ι ≫ p) F fun _ ↦ True) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦
      { app := fun _ ↦ ↾fun _ ↦ ⟨botSection _, fun _ ↦ trivial, fun e _ ↦ False.elim e.1.2⟩
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
          Subtype.ext (eq_botSection _).symm })
    fun _ _ ↦ SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Subtype.ext (eq_botSection _)

/-- The space of families with a property invariant along invertible families is a Kan complex. -/
theorem kanComplex_familySpace (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (hinv : ∀ t : NerveSection (fst X (Δ[1] : SSet.{0}) ≫ p) F,
      (∀ e : (X ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
        (∃ a, e.1 = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e))) →
      ∀ a b : (Δ[1] : SSet.{0}) _⦋0⦌, P (t.atParam a) → P (t.atParam b)) :
    SSet.KanComplex (familySpace p F P) := by
  have h := fibration_familyMap (P' := fun _ ↦ True) hF (φ := (⊥ : X.Subcomplex).ι)
    (fun _ _ ↦ trivial) fun t ht _ ↦ hinv t ht
  let e := (isTerminalFamilySpaceBot (X := X) (p := p) (F := F)).uniqueUpToIso terminalIsTerminal
  have : Fibration (familyMap (⊥ : X.Subcomplex).ι (P := P) (P' := fun _ ↦ True)
      (fun _ _ ↦ trivial) ≫ e.hom) := inferInstance
  exact (isFibrant_iff _).2 (terminal.hom_ext
    (familyMap (⊥ : X.Subcomplex).ι (P := P) (P' := fun _ ↦ True) (fun _ _ ↦ trivial) ≫ e.hom)
    (terminal.from _) ▸ this)

end Canon.NerveSection
