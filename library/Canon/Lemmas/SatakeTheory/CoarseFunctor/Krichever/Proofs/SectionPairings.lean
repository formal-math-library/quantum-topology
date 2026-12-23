import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FormFunctionals

/-!
# Functions from forms and sections

A form on the tensor product of two pulled back sheaves gives functions from pairs of sections.
Where the sections are combinations of vectors of a point, the function is the combination of the
values of the form.  If the second sheaf is induced from a section, then the forms are the linear
functions of the sections of the first.

## Main definitions

* `SatakeTheory.CoarseFunctor.sectionPairing`: the function that a form gives on two sections.

## Main results

* `SatakeTheory.CoarseFunctor.pullFunction_sectionPairing`: combinations of vectors of a point.
* `SatakeTheory.CoarseFunctor.existsUnique_sectionPairing`: forms are linear functions of sections.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsSpectral.RankOne SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Arrows into composites and their images in other categories. -/
theorem map_comp_inv_app {B D H H' C C' : Type*} [Category* B] [Category* D] [Category* H]
    [Category* H'] [Category* C] [Category* C'] {t : H ⥤ C} {t' : H' ⥤ C'} {h : H ⥤ H'} {c : C ⥤ C'}
    {θ : h ⋙ t' ≅ t ⋙ c} {s : B ⥤ D} {g : B ⥤ H} {g' : B ⥤ H'} {m : D ⥤ C} {m' : D ⥤ C'}
    {ψ : g ⋙ t ≅ s ⋙ m} {ψ' : g' ⋙ t' ≅ s ⋙ m'} {α : g ⋙ h ≅ g'} {β : m ⋙ c ≅ m'} {K : B}
    (hK : t'.map (α.hom.app K) ≫ ψ'.hom.app K =
      θ.hom.app (g.obj K) ≫ c.map (ψ.hom.app K) ≫ β.hom.app (s.obj K)) {L : D} (i : s.obj K ⟶ L)
    {O : H'} (a : O ⟶ g'.obj K) :
    (t'.map a ≫ ψ'.hom.app K ≫ m'.map i) ≫ β.inv.app L =
      (t'.map (a ≫ α.inv.app K) ≫ θ.hom.app (g.obj K)) ≫ c.map (ψ.hom.app K ≫ m.map i) := by
  have h₁ : t'.map a = t'.map (a ≫ α.inv.app K) ≫ t'.map (α.hom.app K) := by
    rw [← t'.map_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have h₂ := β.hom.naturality i
  dsimp only [Functor.comp_map] at h₂
  rw [h₁, ← cancel_mono (β.hom.app L)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, c.map_comp, reassoc_of% hK, h₂]

/-- A section over the second factor of a product, where it is a combination of sections of a
point. -/
theorem restrictSection_prodSnd_eq_sum {k : Type u} [Field k] [CharZero k]
    {S Y Y' W : Prestack k} {q : Y' ⟶ Y} {c : Y ⟶ W} {z : point k ⟶ W}
    (hq : q ≫ c = toPoint Y' ≫ z) {D : StableHomotopy (isStableCategory_qcoh W)}
    {a : unitObject Y ⟶ (hoPull c).obj D} {ι : Type*} {s : Finset ι} {τ : ι → End (unitObject Y')}
    {b : ι → (unitObject (point k) ⟶ (hoPull z).obj D)}
    (ha : restrictSection hq a = ∑ l ∈ s, τ l ≫ restrictSection rfl (b l)) {m : prod S Y' ⟶ W}
    (w : prod.map (𝟙 S) q ≫ prod.snd S Y ≫ c = m) (w' : toPoint (prod S Y') ≫ z = m) :
    restrictSection w (restrictSection rfl a) =
      ∑ l ∈ s, pullFunction (prod.snd S Y') (τ l) ≫ restrictSection w' (b l) := by
  have h : prod.snd S Y' ≫ toPoint Y' ≫ z = m := by
    rw [← w', ← Category.assoc]
    exact congrArg (· ≫ z) (toPoint_ext _ _)
  have h' : (prod.snd S Y' ≫ q) ≫ c = m := by rw [Category.assoc, hq, h]
  rw [restrictSection_restrictSection rfl w (prod.map_snd (𝟙 S) q) h',
    ← restrictSection_restrictSection hq h rfl h', ha, restrictSection_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [restrictSection_function_comp, restrictSection_restrictSection rfl h (toPoint_ext _ _) w']

attribute [local instance] preadditiveColours monoidalPreadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S T T' Z B B' : Prestack k}
  {K : StableHomotopy (isStableCategory_qcoh B)} {O : ColoursQCoh hm B}
  (i : (toColours hm B).obj K ≅ O) {L : StableHomotopy (isStableCategory_qcoh B')}
  {P : ColoursQCoh hm B'} (j : (toColours hm B').obj L ≅ P) {h : T ⟶ Z} {m : Z ⟶ B} {n : Z ⟶ B'}
  {m₁ : T ⟶ B} {n₁ : T ⟶ B'} (w : h ≫ m = m₁) (w' : h ≫ n = n₁)
  (g : (pullbackColourMap hm m).obj O ⊗ (pullbackColourMap hm n).obj P ⟶ 𝟙_ _)

/-- **The function that a form gives on two sections.** -/
def sectionPairing (u : unitObject T ⟶ (hoPull m₁).obj K) (a : unitObject T ⟶ (hoPull n₁).obj L) :
    End (unitObject T) :=
  (colourFunction hm T).symm (formPairing (colourPullbacks hm) w w' g (sectionVector hm i m₁ u)
    (sectionVector hm j n₁ a))

variable {u : unitObject T ⟶ (hoPull m₁).obj K} {a : unitObject T ⟶ (hoPull n₁).obj L}
  {x : S ⟶ Z} {b : point k ⟶ B} {b' : point k ⟶ B'} (hb : toPoint S ≫ b = x ≫ m)
  (hb' : toPoint S ≫ b' = x ≫ n) {q : T' ⟶ T} {r : T' ⟶ S} (hr : r ≫ x = q ≫ h) {m₂ : T' ⟶ B}
  {n₂ : T' ⟶ B'} (e : q ≫ m₁ = m₂) (e' : q ≫ n₁ = n₂) (w₂ : toPoint T' ≫ b = m₂)
  (w₂' : toPoint T' ≫ b' = n₂)

/-- Sections that are combinations of vectors of a point. -/
theorem restrictVector_sectionVector_eq_sum {ι : Type*} {s : Finset ι}
    {α : ι → End (unitObject T')} {ξ : ι → (𝟙_ _ ⟶ (pullbackColourMap hm b).obj O)}
    (hu : restrictSection e u = ∑ l ∈ s, α l ≫ restrictSection w₂ (pointVector hm i (ξ l))) :
    restrictVector (colourPullbacks hm) e (sectionVector hm i m₁ u) =
      ∑ l ∈ s, colourFunction hm T' (α l) ≫ restrictVector (colourPullbacks hm) w₂ (ξ l) := by
  rw [← sectionVector_restrictSection, hu, map_sum]
  exact Finset.sum_congr rfl fun l _ => (sectionVector_comp hm i _ _).trans
    (congrArg (_ ≫ ·) (sectionVector_restrictSection_pointVector hm i w₂ _))

include hr in
/-- **Combinations of vectors of a point** have the combinations of the values of the form as
pairings. -/
theorem pullFunction_sectionPairing {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    {α : ι → End (unitObject T')} {β : κ → End (unitObject T')}
    {ξ : ι → (𝟙_ _ ⟶ (pullbackColourMap hm b).obj O)}
    {δ : κ → (𝟙_ _ ⟶ (pullbackColourMap hm b').obj P)}
    (hu : restrictSection e u = ∑ l ∈ s, α l ≫ restrictSection w₂ (pointVector hm i (ξ l)))
    (ha : restrictSection e' a = ∑ l ∈ t, β l ≫ restrictSection w₂' (pointVector hm j (δ l)))
    {f : ι → κ → End (unitObject S)} (hf : ∀ l l', colourFunction hm S (f l l') =
      formValue (colourPullbacks hm) hb hb' (ξ l) (δ l') g) :
    pullFunction q (sectionPairing i j w w' g u a) =
      ∑ l ∈ s, α l ≫ ∑ l' ∈ t, β l' ≫ pullFunction r (f l l') := by
  have hc (a b : End (unitObject T')) : colourFunction hm T' (a ≫ b) =
    colourFunction hm _ a ≫ colourFunction hm _ b := map_mul (colourFunction hm T') b a
  refine (colourFunction hm T').injective ?_
  rw [colourFunction_pullFunction, sectionPairing, RingEquiv.apply_symm_apply]
  refine (formPairing_restrict (colourPullbacks hm) w w' g e e' rfl
    ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·) w).trans e))
    ((Category.assoc _ _ _).trans ((congrArg (q ≫ ·) w').trans e')) _ _).symm.trans ?_
  rw [restrictVector_sectionVector_eq_sum i e w₂ hu,
    restrictVector_sectionVector_eq_sum j e' w₂' ha]
  refine (formPairing_eq_sum (colourPullbacks hm) g hb hb' hr (toPoint_ext _ _) _ _ w₂ w₂' s t _ _
    ξ δ).trans (Eq.trans ?_ (map_sum (colourFunction hm T') _ _).symm)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc, map_sum]
  refine congrArg (_ ≫ ·) (Finset.sum_congr rfl fun l' _ => ?_)
  rw [hc, colourFunction_pullFunction, hf]
  rfl

/-- Sections from which a sheaf is induced are vectors from which it is induced. -/
theorem isUniversalArrowTo_sectionVector {V W Y : Prestack k} {d : Y ⟶ V} {o : V ⟶ W}
    {D : StableHomotopy (isStableCategory_qcoh W)} {P : ColoursQCoh hm W}
    (j : (toColours hm W).obj D ≅ P) {a : unitObject Y ⟶ (hoPull (d ≫ o)).obj D}
    (ha : ∀ K, Function.Bijective fun v : (hoPull o).obj D ⟶ K =>
      a ≫ (hoPullComp (f := d) (g := o) rfl).inv.app _ ≫ (hoPull d).map v) :
    (pullbackColourMap hm d).IsUniversalArrowTo
      (sectionVector hm j (d ≫ o) a ≫ (pullbackColourMapComp hm d o).inv.app P) := by
  have hF : (pullbackColourMapComp hm d o).inv.app P =
      ((colourPullbacks hm).comp (rfl : d ≫ o = _)).inv.app P := by
    obtain ⟨h₁, e₁⟩ := exists_pullbackColourMapComp_app hm d o P
    obtain ⟨h₂, e₂⟩ := isStrict_colourPullbacks hm (rfl : d ≫ o = _) P
    have h : (pullbackColourMapComp hm d o).app P =
      ((colourPullbacks hm).comp (rfl : d ≫ o = _)).app P := Iso.ext (e₁.trans e₂.symm)
    exact congrArg Iso.inv h
  have hb : (hoPull d).IsUniversalArrowTo (a ≫ (hoPullComp (f := d) (g := o) rfl).inv.app D) :=
    fun K => by simpa only [Category.assoc] using ha K
  have key := map_comp_inv_app (map_hoPullComp_comp hm (rfl : d ≫ o = _) D) j.hom a
  have h₁ : sectionVector hm j (d ≫ o) a ≫ (pullbackColourMapComp hm d o).inv.app P = _ :=
    (congrArg (_ ≫ ·) hF).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) key))
  rw [h₁]
  exact (Functor.IsUniversalArrowTo.precomp_iff (unitColour hm Y).inv _).2
    ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.map_equivalence_iff (toColoursPull hm d) _).2 hb))

/-- **Forms are linear functions of sections** over a chart from which the second sheaf is
induced. -/
theorem existsUnique_sectionPairing {V W Y : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {d : Y ⟶ V} (hd : IsUniversallyLeftAdjointable d) (hd' : leftFibrations (Hom.points d))
    {q : V ⟶ W} {D : StableHomotopy (isStableCategory_qcoh W)} {P : ColoursQCoh hm W}
    (j : (toColours hm W).obj D ≅ P) {a : unitObject Y ⟶ (hoPull (d ≫ q)).obj D}
    (ha : ∀ K, Function.Bijective fun v : (hoPull q).obj D ⟶ K =>
      a ≫ (hoPullComp (f := d) (g := q) rfl).inv.app _ ≫ (hoPull d).map v)
    {O' : ColoursQCoh hm B} [ExactPairing O O'] (hO : toSkeleton O ∈ connectiveClasses B)
    (hO' : toSkeleton O' ∈ connectiveClasses B) {m : prod S V ⟶ B} {m₁ : prod S Y ⟶ B}
    (hm₁ : prod.map (𝟙 S) d ≫ m = m₁)
    {l : (unitObject (prod S Y) ⟶ (hoPull m₁).obj K) → End (unitObject (prod S Y))}
    (hl : ∀ u u', l (u + u') = l u + l u') (hl' : ∀ κ u, l (κ ≫ u) = κ ≫ l u) :
    ∃! g : (pullbackColourMap hm m).obj O ⊗ (pullbackColourMap hm (prod.snd S V ≫ q)).obj P ⟶ 𝟙_ _,
      ∀ u, sectionPairing i j hm₁ (prodMap_snd_comp S d q) g u (restrictSection rfl a) = l u := by
  have h := existsUnique_formPairing (O' := O') hw hy hd hd'
    (isUniversalArrowTo_sectionVector j ha) hO hO' hm₁
    (l := fun v => colourFunction hm _ (l ((sectionVector hm i m₁).symm v)))
    (fun v v' => by rw [map_add, hl, map_add]) fun κ v => by
      obtain ⟨κ, rfl⟩ := (colourFunction hm _).surjective κ
      obtain ⟨u, rfl⟩ := (sectionVector hm i m₁).surjective v
      rw [← sectionVector_comp, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hl']
      exact map_mul (colourFunction hm (prod S Y)) _ _
  refine (existsUnique_congr fun g => ?_).1 h
  refine (sectionVector hm i m₁).surjective.forall.trans (forall_congr' fun u => ?_)
  rw [AddEquiv.symm_apply_apply, sectionPairing, RingEquiv.symm_apply_eq,
    sectionVector_restrictSection]

end SatakeTheory.CoarseFunctor

end
