import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.MainEquivalence.Isogeny.TorsorMaps
import Canon.Lemmas.MainEquivalence.Torsors.TorsorPairs

/-!
# Gluing maps to products of torsors

Let a group be the product of two, and let a torsor come on a disc from the first factor.  Then the
maps from it to a torsor of the second factor are the points of that torsor over the disc.  So a map
to a product of torsors off the disc extends as soon as this point does.

## Main results

* `MainEquivalence.exists_section_of_trivial`: the point over the disc.
* `MainEquivalence.exists_mapOver_pair`: maps to products of torsors glue.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra LanglandsSpectral
  LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver PairMaps existsUnique_induced_desc
  isPullback_of_equivariant)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open scoped MonObj

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  {φ : H →ₐc[k] H₁}
  (h₂ : (φ : H →ₐ[k] H₁).comp (φ₂ : H₂ →ₐ[k] H) =
    (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂))

include h₂ in
/-- Points of the first factor have trivial second component. -/
theorem comp_comp_eq_one {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ hopfGroup k H₁) :
    (x ≫ algHomEquivSpec (φ : H →ₐ[k] H₁)) ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H) = 1 := by
  have h : (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂) =
    (1 : WithConv (H₂ →ₐ[k] H₁)).ofConv := rfl
  rw [Category.assoc, ← algHomEquivSpec_comp, h₂, h, algHomEquivSpec_one]
  exact MonObj.comp_one x

variable {Z C D : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor (hopfGroup k H₂) Z}

include h₂ in
/-- **Maps to a torsor of the second factor are points** of it, on torsors that come from the
first. -/
theorem exists_section_of_trivial {F : SchemeTorsor (hopfGroup k H₁) D}
    {Q : SchemeTorsor (hopfGroup k H) D} (q : TorsorMapAlong φ F Q) {r : Q.tot ⟶ P.tot}
    (hr : Q.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) ≫ P.act) :
    ∃ s : D ⟶ P.tot, F.proj ≫ s = q.hom ≫ r := by
  refine (F.existsUnique_desc (q.hom ≫ r) ?_).exists
  rw [reassoc_of% q.act_hom, hr, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
    comp_comp_eq_one h₂, P.action.act_one_point, Category.assoc]

variable [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {y : C ⟶ Z} {W : SchemeTorsor (hopfGroup k H) C} {E : SchemeTorsor (hopfGroup k H₁) C}
  (T : PairMaps (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) W E P y)

include h₂ in
/-- A torsor that comes from the first factor maps to a product as soon as it maps to the first
factor and the second has a point. -/
theorem exists_mapOver_of_section {i : D ⟶ C} {F : SchemeTorsor (hopfGroup k H₁) D}
    {Q : SchemeTorsor (hopfGroup k H) D} (q : TorsorMapAlong φ F Q) {l : Q.tot ⟶ E.tot}
    (hl : l ≫ E.proj = Q.proj ≫ i)
    (hl' : Q.act ≫ l = lift (fst _ _ ≫ l) (snd _ _ ≫ algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) ≫ E.act)
    {s : D ⟶ P.tot} (hs : s ≫ P.proj = i ≫ y) :
    ∃ b : MapOver i Q W, q.hom ≫ b.hom ≫ T.left = q.hom ≫ l ∧
      q.hom ≫ b.hom ≫ T.right = F.proj ≫ s := by
  have w : (q.hom ≫ l) ≫ E.proj ≫ y = (F.proj ≫ s) ≫ P.proj := by
    rw [Category.assoc, reassoc_of% hl, reassoc_of% q.hom_proj, Category.assoc, hs]
  let m : F.tot ⟶ W.tot := T.isPullback.lift _ _ w
  have h₃ : m ≫ T.left = q.hom ≫ l := T.isPullback.lift_fst _ _ w
  have h₄ : m ≫ T.right = F.proj ≫ s := T.isPullback.lift_snd _ _ w
  obtain ⟨θ, ⟨hθ, h₅, h₆⟩, -⟩ := existsUnique_induced_desc (algHomEquivSpec (φ : H →ₐ[k] H₁)) q.hom
    q.hom_proj q.act_hom (q := i) (F := W) m
    (by rw [← T.left_proj, reassoc_of% h₃, hl, reassoc_of% q.hom_proj]) (by
      apply T.hom_ext
      · rw [Category.assoc, h₃, reassoc_of% q.act_hom, hl', Category.assoc, T.act_left]
        simp [h₃]
      · rw [Category.assoc, h₄, reassoc_of% F.act_proj, Category.assoc, T.act_right,
          comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, comp_comp_eq_one h₂,
          P.action.act_one_point, Category.assoc, h₄])
  exact ⟨⟨θ, isPullback_of_equivariant θ h₅ h₆, h₆⟩, by rw [reassoc_of% hθ, h₃],
    by rw [reassoc_of% hθ, h₄]⟩

include h₂ in
/-- **Maps to products of torsors glue** from a map off a disc and a point over the disc, if the
torsor comes there from the first factor. -/
theorem exists_mapOver_pair {U V : Over (Spec (CommRingCat.of k))} {j : U ⟶ C} {i : D ⟶ C}
    {u : V ⟶ U} {w : V ⟶ D} (h : HasGlueCharts j i) (hV : IsPullback u w j i)
    {N : SchemeTorsor (hopfGroup k H) C} {NU : SchemeTorsor (hopfGroup k H) U}
    {ND : SchemeTorsor (hopfGroup k H) D} {NV : SchemeTorsor (hopfGroup k H) V}
    {FD : SchemeTorsor (hopfGroup k H₁) D} {FV : SchemeTorsor (hopfGroup k H₁) V}
    (l : TorsorMapAlong φ₁ N E) (a : MapOver j NU N) (b : MapOver i ND N) (eU : MapOver u NV NU)
    (eD : MapOver w NV ND) (hab : eU.hom ≫ a.hom = eD.hom ≫ b.hom) (fD : TorsorMapAlong φ FD ND)
    (fV : TorsorMapAlong φ FV NV) (f : MapOver w FV FD) (hf : f.hom ≫ fD.hom = fV.hom ≫ eD.hom)
    {r : NU.tot ⟶ P.tot} (hr : r ≫ P.proj = NU.proj ≫ j ≫ y)
    (hr' : NU.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) ≫ P.act)
    {s : D ⟶ P.tot} (hs : s ≫ P.proj = i ≫ y)
    (hrs : fV.hom ≫ eU.hom ≫ r = FV.proj ≫ w ≫ s) :
    ∃ m : MapOver (𝟙 C) N W, a.hom ≫ m.hom ≫ T.left = a.hom ≫ l.hom ∧
      a.hom ≫ m.hom ≫ T.right = r := by
  let a₀ : MapOver j NU W := T.ofComponents (l := a.hom ≫ l.hom) (r := r)
    (by rw [Category.assoc, l.hom_proj, a.isPullback.w]) hr
    (by rw [reassoc_of% a.act_hom, l.act_hom]; simp) hr'
  obtain ⟨b₀, h₃, h₄⟩ := exists_mapOver_of_section h₂ T fD (l := b.hom ≫ l.hom)
    (by rw [Category.assoc, l.hom_proj, b.isPullback.w])
    (by rw [reassoc_of% b.act_hom, l.act_hom]; simp) hs
  have h₅ : a₀.hom ≫ T.left = a.hom ≫ l.hom := T.ofComponents_left _ _ _ _
  have h₆ : a₀.hom ≫ T.right = r := T.ofComponents_right _ _ _ _
  obtain ⟨m, hm, -⟩ := h.exists_mapOver hV eU eD a b hab (Category.comp_id j) (Category.comp_id i)
    a₀ b₀ (hom_ext_along fV (m := eU.comp a₀) (n := eD.comp b₀) (by
      change fV.hom ≫ eU.hom ≫ a₀.hom = fV.hom ≫ eD.hom ≫ b₀.hom
      rw [← reassoc_of% hf]
      apply T.hom_ext
      · simp only [Category.assoc]
        rw [h₅, h₃, reassoc_of% hf, reassoc_of% hab]
      · simp only [Category.assoc]
        rw [h₆, h₄, hrs, reassoc_of% f.isPullback.w]))
  exact ⟨m, by rw [reassoc_of% hm, h₅], by rw [reassoc_of% hm, h₆]⟩

end MainEquivalence
