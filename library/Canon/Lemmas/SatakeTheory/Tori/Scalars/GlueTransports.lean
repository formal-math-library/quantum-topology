import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.ColourInverse
import Canon.Lemmas.SatakeTheory.Tori.Orbit.TransportComp
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourTransport
import Canon.Lemmas.SatakeTheory.Tori.Scalars.StarLeaves
import Canon.Lemmas.SatakeTheory.Unique.Linear.LinearExtension

/-!
# Objects given by their transports

Let transformations `α i : F ⟶ G i` split the fibres of a coCartesian fibration over the values of
`F`.  Then objects over these values are given by their transports along all `α i`: they exist, and
they are determined up to equivalence.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19.

## Main results

* `SatakeTheory.exists_isTransportOf_of_splitsFibre`: objects with given transports.
* `SatakeTheory.areNaturallyEquivalentOver_of_splitsFibre`: they are unique.
* `SatakeTheory.isCoCartesianEdge_of_splitsFibre`: coCartesian edges between them.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory

variable {D O : Type u} [Category.{0} D] [Category.{0} O] {M K : SSet.{u}} {q : M ⟶ nerve O} {n : ℕ}
  {F : D ⥤ O} {G : Fin n → (D ⥤ O)} {α : ∀ i, F ⟶ G i} {t : K ⟶ nerve D}

variable (α) in
/-- The transformations as a star. -/
def transformationStar : Star.{u} n ⊗ nerve D ⟶ nerve O :=
  Star.desc (nerveMap F) (fun i => nerveHomotopy (α i)) fun i => ι₀_nerveHomotopy (α i)

lemma centre_transformationStar :
    lift (SSet.const (Star.centre n)) (𝟙 _) ≫ transformationStar α = nerveMap F :=
  Star.centre_desc _ _ _

lemma alongRay_transformationStar (i : Fin n) :
    Star.alongRay (transformationStar α) i = nerveHomotopy (α i) :=
  Star.ray_desc _ _ _ i

lemma leaf_transformationStar (i : Fin n) :
    lift (SSet.const (Star.leaf i)) (𝟙 _) ≫ transformationStar α = nerveMap (G i) := by
  rw [← Star.ι₁_alongRay, alongRay_transformationStar, ι₁_nerveHomotopy]

/-- **Restriction to the leaves is a trivial fibration** if the transformations split the fibres. -/
theorem rlp_restrict_leaves (hq : IsCoCartesianFibration q)
    (h : ∀ Y, SplitsFibre q fun i => (α i).app Y) : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (coCartesianSectionsRestrict q (transformationStar α) (leaves n).ι) :=
  rlp_coCartesianSectionsRestrict hq
    (SplitsFibre.isStablyExtendable_desc hq h centre_transformationStar alongRay_transformationStar)

/-- A family over the star has its values at the leaves as transports of that at the centre. -/
theorem isTransportOf_family (φ : Star.{u} n ⊗ K ⟶ M)
    (hφ : φ ≫ q = Star.{u} n ◁ t ≫ transformationStar α)
    (hc : ∀ (e : (Star.{u} n) _⦋1⦌) (y : K _⦋0⦌), IsCoCartesianEdge q (φ.app _ (e, K.σ 0 y)))
    (i : Fin n) : IsTransportOf q (α i) t (lift (SSet.const (Star.centre n)) (𝟙 K) ≫ φ)
      (lift (SSet.const (Star.leaf i)) (𝟙 K) ≫ φ) := by
  refine ⟨Star.alongRay φ i, ?_, Star.ι₀_alongRay φ i, Star.ι₁_alongRay φ i, fun k => ?_⟩
  · rw [Category.assoc, hφ, lift_whiskerLeft_assoc, ← alongRay_transformationStar, Star.alongRay,
      comp_lift_assoc, whiskerRight_snd_assoc, whiskerRight_fst]
  · rw [Star.component_alongRay]
    exact hc _ _

/-- **Objects with given transports exist** if the transformations split the fibres. -/
theorem exists_isTransportOf_of_splitsFibre (hq : IsCoCartesianFibration q)
    (h : ∀ Y, SplitsFibre q fun i => (α i).app Y) {e : Fin n → (K ⟶ M)}
    (he : ∀ i, e i ≫ q = t ≫ nerveMap (G i)) : ∃ s, ∀ i, IsTransportOf q (α i) t s (e i) := by
  obtain ⟨b, hb, hbt⟩ := exists_hom_coCartesianFamilies (q := q)
    (g := (leaves n).ι ▷ nerve D ≫ transformationStar α) (atLeaves e) t
    (leaves_hom_ext fun i => by
      rw [← Category.assoc, atLeaf_atLeaves, he, ← leaf_transformationStar (α := α)]
      rfl)
    (fun x y => isCoCartesianEdge_atLeaves hq.1 (atLeaves e) x y)
  obtain ⟨r, hr⟩ := exists_section_of_trivialFibrations (rlp_restrict_leaves hq h)
  let l := b ≫ r
  have hl : l ≫ coCartesianSectionsRestrict q _ (leaves n).ι = b := by
    rw [Category.assoc, hr, Category.comp_id]
  have hlt : l ≫ (coCartesianSections q (transformationStar α)).ι ≫ snd _ _ = t := by
    rw [← hbt, ← hl, Category.assoc]
    exact congrArg (l ≫ ·) (coCartesianSectionsRestrict_proj q _ (leaves n).ι).symm
  let φ := MonoidalClosed.uncurry (l ≫ (coCartesianSections q (transformationStar α)).ι ≫ fst _ _)
  have hφ : (leaves n).ι ▷ K ≫ φ = atLeaves e := by
    rw [← uncurry_comp_coCartesianSectionsRestrict, hl, hb]
  refine ⟨lift (SSet.const (Star.centre n)) (𝟙 K) ≫ φ, fun i => ?_⟩
  have hi : lift (SSet.const (Star.leaf i)) (𝟙 K) ≫ φ = e i := by
    rw [← atLeaf_ι, Category.assoc, hφ, atLeaf_atLeaves]
  rw [← hi]
  exact isTransportOf_family φ (by rw [uncurry_coCartesianFamilies_comp, hlt])
    (isCoCartesianEdge_uncurry_coCartesianFamilies l) i

/-- An end of a transport may be replaced by an equivalent object. -/
theorem IsTransportOf.congr_right {F G : D ⥤ O} {α : F ⟶ G} {s e e' : K ⟶ M}
    (hq : IsCoCartesianFibration q) (h : IsTransportOf q α t s e)
    (he : AreNaturallyEquivalentOver q e e') : IsTransportOf q α t s e' :=
  Category.comp_id α ▸ h.comp hq.1 (.of_equivalent hq h.comp_eq he)

/-- An object with its transports is a family over the star. -/
theorem exists_family_of_isTransportOf (hq : InnerFibration q) {s : K ⟶ M} {e : Fin n → (K ⟶ M)}
    (ht : s ≫ q = t ≫ nerveMap F) (hs : ∀ i, IsTransportOf q (α i) t s (e i)) :
    ∃ l : K ⟶ (coCartesianSections q (transformationStar α) : SSet.{u}),
      lift (SSet.const (Star.centre n)) (𝟙 K) ≫ MonoidalClosed.uncurry
          (l ≫ (coCartesianSections q (transformationStar α)).ι ≫ fst _ _) = s ∧
        (leaves n).ι ▷ K ≫ MonoidalClosed.uncurry
          (l ≫ (coCartesianSections q (transformationStar α)).ι ≫ fst _ _) = atLeaves e ∧
          l ≫ coCartesianSectionsProj q (transformationStar α) = t := by
  choose H hH hH₀ hH₁ hHc using hs
  let φ := Star.desc s H hH₀
  have hφ₀ : lift (SSet.const (Star.centre n)) (𝟙 K) ≫ φ = s := Star.centre_desc s H hH₀
  have hφ : ∀ i, Star.alongRay φ i = H i := Star.ray_desc s H hH₀
  obtain ⟨l, hl, hlt⟩ := exists_hom_coCartesianFamilies (q := q) (g := transformationStar α) φ t
    (Star.hom_ext (by
      rw [reassoc_of% hφ₀, ht, lift_whiskerLeft_assoc, Category.id_comp,
        ← centre_transformationStar (α := α), comp_lift_assoc, comp_const, Category.comp_id])
      fun i => by
        refine (congrArg (· ≫ q) (hφ i)).trans ((hH i).trans ?_)
        rw [← alongRay_transformationStar, lift_whiskerLeft_assoc, Star.alongRay, comp_lift_assoc,
          whiskerRight_snd_assoc, whiskerRight_fst]) fun x y => by
      rcases Star.edge_cases x with ⟨x, rfl⟩ | ⟨i, rfl⟩
      · exact isCoCartesianEdge_app_σ hq φ (x, y)
      · rw [← Star.component_alongRay, hφ]
        exact hHc i y
  refine ⟨l, by rw [hl, hφ₀], leaves_hom_ext fun i => ?_, hlt⟩
  rw [hl, atLeaf_atLeaves, ← Category.assoc, atLeaf_ι, ← Star.ι₁_alongRay, hφ, hH₁]

/-- **Objects over the values of `F` are determined by their transports** if the transformations
split the fibres. -/
theorem areNaturallyEquivalentOver_of_splitsFibre (hq : IsCoCartesianFibration q)
    (h : ∀ Y, SplitsFibre q fun i => (α i).app Y) {s s' : K ⟶ M} (ht : s ≫ q = t ≫ nerveMap F)
    (ht' : s' ≫ q = t ≫ nerveMap F) {e e' : Fin n → (K ⟶ M)}
    (hs : ∀ i, IsTransportOf q (α i) t s (e i)) (hs' : ∀ i, IsTransportOf q (α i) t s' (e' i))
    (he : ∀ i, AreNaturallyEquivalentOver q (e i) (e' i)) : AreNaturallyEquivalentOver q s s' := by
  have := hq.1
  obtain ⟨l, rfl, hl, hlt⟩ := exists_family_of_isTransportOf hq.1 ht fun i =>
    (hs i).congr_right hq (he i)
  obtain ⟨l', rfl, hl', hlt'⟩ := exists_family_of_isTransportOf hq.1 ht' hs'
  let g := transformationStar α
  have hR := coCartesianSectionsRestrict_proj q g (leaves n).ι
  have key : l ≫ coCartesianSectionsRestrict q g (leaves n).ι =
      l' ≫ coCartesianSectionsRestrict q g (leaves n).ι := coCartesianFamilies_hom_ext
    (by rw [uncurry_comp_coCartesianSectionsRestrict, uncurry_comp_coCartesianSectionsRestrict, hl,
      hl'])
    ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hR).trans (hlt.trans (hlt'.symm.trans
      ((congrArg (l' ≫ ·) hR).symm.trans (Category.assoc _ _ _).symm)))))
  have := (hq.isCoCartesianFibration_familiesProj (g := (leaves n).ι ▷ nerve D ≫ g)).1
  have := quasicategory_of_innerFibration (coCartesianSectionsProj q ((leaves n).ι ▷ nerve D ≫ g))
  let c := lift (SSet.const (Star.centre n)) (𝟙 _) ≫ familiesMap q g
  have hc : c ≫ q = coCartesianSectionsRestrict q g (leaves n).ι ≫
      coCartesianSectionsProj q _ ≫ nerveMap F := by
    refine Eq.trans ?_ ((congrArg (· ≫ nerveMap F) hR).symm.trans (Category.assoc _ _ _))
    rw [Category.assoc, familiesMap_comp, lift_whiskerLeft_assoc, Category.id_comp,
      ← centre_transformationStar (α := α), comp_lift_assoc, comp_const, Category.comp_id]
  have hlc : ∀ l : K ⟶ (coCartesianSections q g : SSet.{u}), l ≫ c =
      lift (SSet.const (Star.centre n)) (𝟙 K) ≫
        MonoidalClosed.uncurry (l ≫ (coCartesianSections q g).ι ≫ fst _ _) := fun l => by
    rw [uncurry_eq_familiesMap, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
      comp_const, Category.comp_id]
  rw [← hlc, ← hlc]
  exact LanglandsTheory.areNaturallyEquivalentOver_comp_base c hc
    (areNaturallyEquivalentOver_of_rlp (rlp_restrict_leaves hq h) key)

/-- **An edge between objects over the values of `F` is coCartesian if its transports are**, when
the transformations split the fibres. -/
theorem isCoCartesianEdge_of_splitsFibre (hq : IsCoCartesianFibration q)
    (h : ∀ Y, SplitsFibre q fun i => (α i).app Y) {s : K ⟶ M} (ht : s ≫ q = t ≫ nerveMap F)
    {e : Fin n → (K ⟶ M)} (hs : ∀ i, IsTransportOf q (α i) t s (e i)) {x : K _⦋1⦌}
    (hx : ∀ i, IsCoCartesianEdge q ((e i).app _ x)) : IsCoCartesianEdge q (s.app _ x) := by
  obtain ⟨l, rfl, hl, -⟩ := exists_family_of_isTransportOf hq.1 ht hs
  let g := transformationStar α
  let R := coCartesianSectionsRestrict q g (leaves n).ι
  have h₀ : IsCoCartesianEdge (coCartesianSectionsProj q _) (R.app _ (l.app _ x)) := by
    refine (hq.isCoCartesianEdge_familiesProj_iff _).2 fun k => ?_
    have e₁ := uncurry_eq_familiesMap (l ≫ R)
    rw [uncurry_comp_coCartesianSectionsRestrict, hl] at e₁
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋1⦌))
      (((leaves n : SSet.{u}).σ 0 k, x) : ((leaves n : SSet.{u}) ⊗ K) _⦋1⦌)
    exact e₂ ▸ hx _
  have h₁ := (isCoCartesianEdge_comp_iff_of_rlp (rlp_restrict_leaves hq h) _ _).2 h₀
  rw [coCartesianSectionsRestrict_proj] at h₁
  have h₂ := (hq.isCoCartesianEdge_familiesProj_iff _).1 h₁ (Star.centre n)
  rw [uncurry_eq_familiesMap]
  exact h₂

end SatakeTheory
