import Canon.Lemmas.MainEquivalence.Isogeny.SectionMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitBaseChange

/-!
# Splittings of direct images

A sheaf with a dual can be taken out of a direct image.  So if the identity of a sheaf `R` on the
classifying stack of a subgroup is a sum of maps through restrictions of representations of the
group, then the identity of a direct image of `R` is a sum of maps through products with these
representations.

## Main results

* `SatakeTheory.MainEquivalence.exists_couniversal_productWith`: the projection formula.
* `SatakeTheory.MainEquivalence.exists_splitting_pointImages`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- **Projection formula** for direct images, as couniversal arrows. -/
theorem exists_couniversal_productWith (f : Y ⟶ Z) {c : SheafClasses Z}
    (hc : c ∈ dualisableClasses Z) {N : StableHomotopy (isStableCategory_qcoh Z)}
    {V : StableHomotopy (isStableCategory_qcoh Y)} {v : (hoPull f).obj N ⟶ V}
    (hv : ∀ M, Function.Bijective fun a : M ⟶ N => (hoPull f).map a ≫ v) :
    ∃ w : (hoPull f).obj ((productWith c).obj N) ⟶ (productWith (pullbackClass f c)).obj V,
      ∀ M, Function.Bijective fun a : M ⟶ (productWith c).obj N => (hoPull f).map a ≫ w := by
  obtain ⟨o, o', ⟨_⟩, rfl⟩ := hc
  let _ : ExactPairing o' o := BraidedCategory.exactPairing_swap o o'
  let F := colourPullback f
  let _ : ExactPairing (F.obj o') (F.obj o) := Functor.Monoidal.mapExactPairing F o' o
  obtain ⟨a⟩ := nonempty_adjunction_tensorClass o' o
  obtain ⟨a'⟩ := nonempty_adjunction_tensorClass (F.obj o') (F.obj o)
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback] at a'
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso f (toSkeleton o')
  exact exists_couniversal_of_square i (fun M => (a.homEquiv M N).symm.bijective) hv
    fun M => (a'.homEquiv M V).symm.bijective

/-- **Splittings of the identity of a direct image.** -/
theorem exists_splitting_pointImages {BA BB : Prestack k} {e : Y ⟶ BA} {o : Y ⟶ Z} {e' : Z ⟶ BB}
    {ι : BA ⟶ BB}
    (h : AreNaturallyEquivalentOver BB.proj (Hom.points (o ≫ e')) (Hom.points (e ≫ ι)))
    {R : StableHomotopy (isStableCategory_qcoh BA)} {i : unitObject BA ⟶ R} {p : R ⟶ unitObject BA}
    (hip : i ≫ p = 𝟙 _) {m : ℕ} {E : Fin m → (QCoh BB : SSet.{u + 1}) _⦋0⦌}
    {α : ∀ l, R ⟶ (inverseImage ι).obj (hoObj (E l))}
    {β : ∀ l, (inverseImage ι).obj (hoObj (E l)) ⟶ R}
    (hαβ : p ≫ i + ∑ l, α l ≫ β l = 𝟙 _) (hE : ∀ l, sheafClass (E l) ∈ dualisableClasses BB)
    {N M : StableHomotopy (isStableCategory_qcoh Z)} {v : (hoPull o).obj N ⟶ unitObject Y}
    (hv : ∀ V, Function.Bijective fun a : V ⟶ N => (hoPull o).map a ≫ v)
    {τ : (hoPull o).obj M ⟶ (hoPull e).obj R}
    (hτ : ∀ V, Function.Bijective fun a : V ⟶ M => (hoPull o).map a ≫ τ) :
    ∃ (g : N ⟶ M) (ρ : M ⟶ N)
      (α : ∀ l, M ⟶ (productWith (pullbackClass e' (sheafClass (E l)))).obj N) (β : ∀ _, _ ⟶ M),
      g ≫ ρ = 𝟙 N ∧ ρ ≫ g + ∑ l, α l ≫ β l = 𝟙 M := by
  have hc (l) : ∃ ω : (hoPull o).obj ((productWith (pullbackClass e' (sheafClass (E l)))).obj N) ⟶
      (hoPull e).obj ((inverseImage ι).obj (hoObj (E l))),
      ∀ V, Function.Bijective fun a : V ⟶ _ => (hoPull o).map a ≫ ω := by
    obtain ⟨w, hw⟩ := exists_couniversal_productWith o
      (pullbackClass_mem_dualisableClasses e' (hE l)) hv
    obtain ⟨j⟩ := Tori.nonempty_tensorClass_obj_iso (a := structureSheaf Y)
      (c := pullbackClass o (pullbackClass e' (sheafClass (E l))))
      (x := (underlyingPullback e).app _ ((underlyingPullback ι).app _ (E l))) (by
        rw [pullbackClass_pullbackClass, pullbackClass_eq_of_areNaturallyEquivalentOver h,
          ← pullbackClass_pullbackClass, pullbackClass_sheafClass, pullbackClass_sheafClass,
          sheafClass_structureSheaf, one_mul])
    let j' : (productWith (pullbackClass o (pullbackClass e' (sheafClass (E l))))).obj
      (unitObject Y) ≅ (hoPull e).obj ((inverseImage ι).obj (hoObj (E l))) := j
    refine ⟨w ≫ j'.hom, fun V => ?_⟩
    simp_rw [← Category.assoc]
    exact j'.homToEquiv.bijective.comp (hw V)
  choose ω hω using hc
  let u : unitObject Y ≅ (hoPull e).obj (unitObject BA) := eqToIso (hoPull_obj_unitObject e).symm
  refine exists_splitting_of_couniversal (E := hoPull e) hip hαβ (v := v ≫ u.hom) (fun V => ?_) hτ
    hω
  simp_rw [← Category.assoc]
  exact u.homToEquiv.bijective.comp (hv V)

end SatakeTheory.MainEquivalence

end
