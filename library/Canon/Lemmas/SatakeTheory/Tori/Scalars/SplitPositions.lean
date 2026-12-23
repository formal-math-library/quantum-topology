import Canon.Lemmas.SatakeTheory.Existence.FamilyTuples
import Canon.Lemmas.SatakeTheory.Existence.SplitFibre

/-!
# The fibre of a family over a tuple, split by its positions

The coCartesian sections over a coproduct are the product of those over the summands.  So the fibre
of a family on correspondences over a tuple is, by transport, the product of the fibres over its
positions, when the spaces over the operations lift backwards to these.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main results

* `SatakeTheory.isEquivalence_lift_restriction`: sections over a coproduct.
* `SatakeTheory.splitsFibre_family`: the fibre over a tuple.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair LanglandsTheory
open LanglandsSpectral (constantChain vertexBase vertexSections toFibre tupleFibre
  HasPartitionExtensions)

noncomputable section

namespace SatakeTheory

/-- **Sections over a coproduct are families of sections over the summands.** -/
theorem isEquivalence_lift_restriction {X S K : SSet.{w}} {q : X ⟶ S} [InnerFibration q]
    {u : K ⟶ S} {I : Type} {L : I → SSet.{w}} (a : ∀ i, L i ⟶ K)
    (ha : ∀ n, Function.Bijective fun x : Σ i : ULift.{w} I, (L i.down).obj n =>
      (a x.1.down).app n x.2) :
    IsEquivalence (Pi.lift fun i => restriction q (a i) (rfl : a i ≫ u = a i ≫ u)) := by
  obtain ⟨F, hF⟩ := Sections.exists_glue_sectionsOver (q := q) (u := u)
    (fun i : ULift.{w} I => a i.down) ha (L := ∏ᶜ fun i : I => sectionsOver q (a i ≫ u))
    fun i => Pi.π (fun i : I => sectionsOver q (a i ≫ u)) i.down
  have := quasicategory_sectionsOver (q := q) inferInstance u
  have : IsIso (Pi.lift fun i => restriction q (a i) (rfl : a i ≫ u = a i ≫ u)) :=
    ⟨F, Sections.sectionsOver_hom_ext (fun i : ULift.{w} I => a i.down) ha fun i => by
      rw [Category.assoc, hF, Pi.lift_π]
      exact (Category.id_comp _).symm,
    Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, Category.id_comp]
      exact hF ⟨i⟩⟩
  exact isEquivalence_of_isIso _

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {I : Type}

/-- **Sections over a tuple are families of sections at its positions.** -/
theorem isEquivalence_lift_positions [InnerFibration p] {σ₀ : ComposableArrows O 0}
    {r : I → Fin (π.obj (σ₀.obj 0)).card} (hr : Function.Bijective r) {C : I → SSet.{w}}
    {g : ∀ i, C i ⟶ (positionRegion ω σ₀ fun _ : PUnit.{1} => r i : SSet.{w})}
    (h : ∀ i, Descends p ((positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι ≫ vertexBase ω β σ₀)
      (g i)) {u : ∀ i, C i ⟶ B ⊗ NFin.{w}}
    (hu : ∀ i, (g i ≫ (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι) ≫ vertexBase ω β σ₀ =
      u i) :
    IsEquivalence (Pi.lift fun i => restriction p _ (hu i)) := by
  have hA := isEquivalence_lift_restriction (q := p) (u := vertexBase ω β σ₀)
    (fun i => (positionRegion ω σ₀ fun _ : PUnit.{1} => r i).ι) (fun d => ?_)
  · have hG := fun i =>
      (descends_iff_isEquivalence ((Category.assoc _ _ _).symm.trans (hu i))).1 (h i)
    refine Eq.mp (congrArg IsEquivalence (Pi.hom_ext _ _ fun i => ?_))
      (hA.comp (isEquivalence_piMap _ hG))
    rw [Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Pi.lift_π]
    exact restriction_comp _ _
  · refine ⟨?_, fun z => ?_⟩
    · rintro ⟨⟨i⟩, x⟩ ⟨⟨i'⟩, x'⟩ hx
      obtain ⟨_, y, hy⟩ := exists_toRegion_eq x
      obtain ⟨_, y', hy'⟩ := exists_toRegion_eq x'
      obtain rfl : i = i' := hr.1 (eq_of_toRegion_eq (e := r) (j := i) (j' := i')
        ((congrArg Subtype.val hy).trans (hx.trans (congrArg Subtype.val hy').symm)))
      exact congrArg (Sigma.mk _) (Subtype.ext hx)
    · obtain ⟨⟨⟨a⟩, x⟩, rfl⟩ := Sections.toParts_bijective ω σ₀ d |>.2 z
      obtain ⟨i, rfl⟩ := hr.2 a
      exact ⟨⟨⟨i⟩, (toRegion ω σ₀ (fun _ : PUnit.{1} => r i) ⟨⟩).app d x⟩, rfl⟩

/-- **The fibre of a family on correspondences over a tuple** is by transport the product of those
over its positions. -/
theorem splitsFibre_family {X : O} {Y : I → O} {f : ∀ i, X ⟶ Y i} {r : I → Fin (π.obj X).card}
    [Quasicategory B] (hr : Function.Bijective r) (hf : ∀ i, SelectsPosition π (f i) (r i))
    (hW : leftFibrations (lift ω β)) (hlow : ∀ i, LiftsAlongParts ω β (ComposableArrows.mk₁ (f i)))
    (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)
    (hq : IsCoCartesianFibration (correspondenceFamily.proj ω β p)) :
    SplitsFibre (correspondenceFamily.proj ω β p) f := by
  have := hp.1
  have := hq.1
  have := quasicategory_tensor_NFin B
  have : ∀ σ₀ : ComposableArrows O 0, Quasicategory (tupleFibre ω β p σ₀) :=
    InfinityCat.quasicategory_fibre (correspondenceFamily.proj ω β p)
  choose g hg hd ht using fun i => (hf i).exists_restriction hW (hlow i) hp hpart hq
  exact SplitsFibre.of_model hq (V := vertexSections ω β p (nerveEquiv.symm X))
    (LevelFibre.isEquivalence_toFibre ω β p _ hp)
    (V' := fun i => vertexSections ω β p (nerveEquiv.symm (Y i)))
    (j' := fun i => toFibre ω β p (nerveEquiv.symm (Y i)))
    (fun i => LevelFibre.isEquivalence_toFibre ω β p _ hp)
    (isEquivalence_lift_positions hr hd hg) fun i F hF => ht i F hF

end SatakeTheory
