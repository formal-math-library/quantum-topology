import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.InfinityCat.FamilySheaves.MemberTransfer
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.InfinityCat.Segal.StarSegal
import Canon.Lemmas.SatakeTheory.Existence.ProductFibre

/-!
# Fibres split by transport

In a coCartesian fibration over the nerve of a category let functors associated to some morphisms
out of one object exhibit its fibre as the product of the fibres at their ends.  This holds in
particular if the ends are split by further morphisms and all composites split the fibre.  Maps then
extend from the leaves of a star to the star.

See more: Lurie, *Higher algebra*, Definition 2.1.1.10.

## Main definitions and results

* `SatakeTheory.SplitsFibre q f`: functors associated to the `f i` exhibit the fibre as a product.
* `SatakeTheory.SplitsFibre.of_comp`: morphisms whose composites split the fibre.
* `SatakeTheory.SplitsFibre.isStablyExtendable`: extension to a star.
-/

universe w

open CategoryTheory Limits SSet Simplicial InfinityCat

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {M : SSet.{w}} {q : M ⟶ nerve O} {X : O} {I : Type}
  {Y : I → O} {f : ∀ i, X ⟶ Y i}

variable (q f) in
/-- Functors associated to the `f i` exhibit the fibre over `X` as the product of those over the
`Y i`. -/
def SplitsFibre : Prop :=
  ∃ F : ∀ i, (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶ fibre q (nerveEquiv.symm (Y i)),
    (∀ i, IsAssociatedFunctor q (nerve.edgeMk (f i)) (F i)) ∧ IsEquivalence (Pi.lift F)

namespace SplitsFibre

/-- The fibre is then such a product up to homotopy. -/
theorem hasProductFibre [InnerFibration q] (h : SplitsFibre q f) : HasProductFibre q f := by
  obtain ⟨F, hF, h⟩ := h
  choose H hH h₀ h₁ using hF
  have : ∀ i, Quasicategory (fibreQCat q (Y i)).obj := fun i => (fibreQCat q (Y i)).property
  exact ⟨fun i => ⟨ObjectProperty.homMk (F i), H i, hH i, h₀ i, h₁ i⟩,
    isEquivalence_pi'_of_isEquivalence_pi_lift h⟩

/-- The condition for fibres that are given up to equivalence. -/
theorem of_model (hq : IsCoCartesianFibration q) {V : SSet.{w}} {V' : I → SSet.{w}}
    {j : V ⟶ (fibre q (nerveEquiv.symm X) : SSet.{w})} (hj : IsEquivalence j)
    {j' : ∀ i, V' i ⟶ (fibre q (nerveEquiv.symm (Y i)) : SSet.{w})}
    (hj' : ∀ i, IsEquivalence (j' i)) {G : ∀ i, V ⟶ V' i} (hG : IsEquivalence (Pi.lift G))
    (h : ∀ i {F}, IsAssociatedFunctor q (nerve.edgeMk (f i)) F →
      AreNaturallyEquivalent (j ≫ F) (G i ≫ j' i)) : SplitsFibre q f := by
  choose F hF using fun i =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk (f i))
  refine ⟨F, hF, IsEquivalence.of_comp_left hj ?_⟩
  have : ∀ i, Quasicategory (fibre q (nerveEquiv.symm (Y i)) : SSet.{w}) := fun i =>
    (hj' i).2.1
  rw [show j ≫ Pi.lift F = Pi.lift fun i => j ≫ F i from Pi.hom_ext _ _ fun i => by simp]
  refine IsEquivalence.of_areNaturallyEquivalent ?_
    (AreNaturallyEquivalent.pi_lift fun i => h i (hF i)).symm
  rw [show (Pi.lift fun i => G i ≫ j' i) = Pi.lift G ≫ Limits.Pi.map j' from
    Pi.hom_ext _ _ fun i => by simp]
  exact hG.comp (isEquivalence_piMap j' hj')

/-- All associated functors exhibit the fibre as a product. -/
theorem isEquivalence (hq : IsCoCartesianFibration q) (h : SplitsFibre q f)
    {F : ∀ i, (fibre q (nerveEquiv.symm X) : SSet.{w}) ⟶ fibre q (nerveEquiv.symm (Y i))}
    (hF : ∀ i, IsAssociatedFunctor q (nerve.edgeMk (f i)) (F i)) : IsEquivalence (Pi.lift F) := by
  obtain ⟨F', hF', h⟩ := h
  have := hq.1
  have : ∀ Z, Quasicategory (fibre q (nerveEquiv.symm Z) : SSet.{w}) := fun _ =>
    quasicategory_fibre q _
  exact h.of_areNaturallyEquivalent
    (AreNaturallyEquivalent.pi_lift fun i => (hF' i).areNaturallyEquivalent hq rfl (hF i))

/-- **Morphisms split a fibre** if they do so together with morphisms that split the fibres at their
ends. -/
theorem of_comp (hq : IsCoCartesianFibration q) {J : I → Type} {Z : ∀ i, J i → O}
    {g : ∀ i j, Y i ⟶ Z i j} (hg : ∀ i, SplitsFibre q (g i)) {K : Type} {W : K → O}
    {a : ∀ k, X ⟶ W k} (ha : SplitsFibre q a) (σ : (Σ i, J i) ≃ K)
    (e : ∀ x : Σ i, J i, W (σ x) ≅ Z x.1 x.2)
    (h : ∀ x : Σ i, J i, a (σ x) ≫ (e x).hom = f x.1 ≫ g x.1 x.2) : SplitsFibre q f := by
  have := hq.1
  have : ∀ Z, Quasicategory (fibre q (nerveEquiv.symm Z) : SSet.{w}) := fun _ =>
    quasicategory_fibre q _
  choose F hF using fun i =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk (f i))
  choose G hG hGe using hg
  obtain ⟨A, hA, hAe⟩ := ha
  choose E hE using fun x => IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (nerve.edgeMk (e x).hom)
  refine ⟨F, hF, isEquivalence_of_factors (b := fun x : Σ i, J i => Pi.π _ x.1 ≫ G x.1 x.2) hAe ?_ σ
    E (fun x => (hE x).isEquivalence_of_isInvertibleEdge hq ?_) fun x => ?_⟩
  · rw [show (Pi.lift fun x : Σ i, J i => Pi.π _ x.1 ≫ G x.1 x.2) =
      Limits.Pi.map (fun i => Pi.lift (G i)) ≫ (piPiIso J _).hom from Pi.hom_ext _ _ fun x => by
        simp [piPiIso]]
    have := (isEquivalence_piMap _ hGe).2.1
    exact (isEquivalence_piMap _ hGe).comp (isEquivalence_of_isIso _)
  · exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_edgeMk_of_isIso _)
  · rw [Pi.lift_π_assoc]
    obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
      (nerve.edgeMk (f x.1 ≫ g x.1 x.2))
    exact ((hF x.1).areNaturallyEquivalent_comp hq rfl (hG x.1 x.2) hH).trans
      ((hA (σ x)).areNaturallyEquivalent_comp hq (h x) (hE x) hH).symm

/-- **Maps extend from the leaves of a star** whose rays split the fibre at its centre. -/
theorem isStablyExtendable (hq : IsCoCartesianFibration q) {n : ℕ} {Y : Fin n → O}
    {f : ∀ i, X ⟶ Y i} (h : SplitsFibre q f) {w : Star.{w} n ⟶ nerve O}
    (hX : w.app _ (Star.centre n) = nerveEquiv.symm X)
    (hY : ∀ i, w.app _ (Star.leaf i) = nerveEquiv.symm (Y i))
    (hf : ∀ i, ((Star.rayEdge i).map w).edge = (nerve.edgeMk (f i)).edge) :
    IsStablyExtendable q (Star.points Star.leaf) Set.univ w := by
  have key : ∀ {s : (nerve O) _⦋0⦌} {t : Fin n → (nerve O) _⦋0⦌} (e : ∀ i, Edge s (t i))
      (_ : s = nerveEquiv.symm X) (_ : ∀ i, t i = nerveEquiv.symm (Y i))
      (_ : ∀ i, (e i).edge = (nerve.edgeMk (f i)).edge),
      ∃ G : ∀ i, (fibre q s : SSet.{w}) ⟶ fibre q (t i),
        (∀ i, IsAssociatedFunctor q (e i) (G i)) ∧ IsEquivalence (Pi.lift G) := by
    rintro s t e rfl ht he
    obtain rfl : t = fun i => nerveEquiv.symm (Y i) := funext ht
    obtain rfl : e = fun i => nerve.edgeMk (f i) := funext fun i => Edge.ext (he i)
    exact h
  obtain ⟨G, hG, hE⟩ := key (fun i => (Star.rayEdge i).map w) hX hY hf
  exact Star.isStablyExtendable_leaves hq G hG hE

end SplitsFibre

end SatakeTheory
