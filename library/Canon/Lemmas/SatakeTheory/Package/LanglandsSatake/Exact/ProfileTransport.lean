import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkLocal

/-!
# Costalk profiles through local forms

A profile of a holonomic complex is a finite list of sets of points with a bound for each, such
that at every rational point the costalk vanishes or the point lies in a set of the list and the
costalk is in degrees at least its bound.  When a complex is, near every point where it is not
zero, the direct image along a closed immersion of the restriction of a second complex to an open
part, profiles of the second complex and of its dual give those of the first and of its dual.

## Main results

* `LanglandsSatake.exists_costalk_iso_of_localForm`
* `LanglandsSatake.nonempty_dual_localForm`
* `LanglandsSatake.costalkProfile_of_localForms`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {T T₀ X : SmoothVariety k} (W : T.obj.left.Opens) (ι : T₀ ⟶ restrictOpen T W)
  [IsClosedImmersion (toSchemeHom ι)] (j : T₀ ⟶ X) (K : Hol.{w} T) (K₀ : Hol.{w} X)

include I in
/-- **The costalk at a point of a local form.** It is zero, or it is the costalk of the model at
the point over it. -/
theorem exists_costalk_iso_of_localForm
    (e : (P.holPull (openInclusion T W)).obj K ≅ (P.holPush ι).obj ((P.holPull j).obj K₀))
    (x : point (k := k) ⟶ restrictOpen T W) :
    IsZero ((P.holPull (x ≫ openInclusion T W)).obj K) ∨
      ∃ z : point ⟶ T₀, z ≫ ι = x ∧
        Nonempty ((P.holPull (x ≫ openInclusion T W)).obj K ≅ (P.holPull (z ≫ j)).obj K₀) := by
  obtain ⟨c⟩ := nonempty_costalk_restrict_iso (P := P) W K x
  by_cases hx : pointImage x ∈ Set.range (toSchemeHom ι)
  · obtain ⟨z, hz⟩ := exists_point_lift ι x hx
    refine Or.inr ⟨z, hz, ?_⟩
    obtain ⟨adj, hu⟩ := I.closedAdj ι ‹_›
    obtain ⟨a⟩ := P.nonempty_holPullComp z ι
    obtain ⟨b⟩ := P.nonempty_holPullComp z j
    have u : (P.holPull j).obj K₀ ≅ (P.holPull ι).obj ((P.holPush ι).obj ((P.holPull j).obj K₀)) :=
      (asIso adj.unit).app ((P.holPull j).obj K₀)
    subst hz
    exact ⟨c.symm ≪≫ (P.holPull (z ≫ ι)).mapIso e ≪≫ (a.app _).symm ≪≫
      (P.holPull z).mapIso u.symm ≪≫ b.app K₀⟩
  · exact Or.inl ((isZero_costalk_closedPush I W ι ((P.holPull j).obj K₀) x hx).of_iso
      (c.symm ≪≫ (P.holPull x).mapIso e))

include I in
/-- Duality commutes with restriction along an open immersion on holonomic complexes. -/
theorem nonempty_holDual_holPull_iso [IsOpenImmersion (toSchemeHom j)] :
    Nonempty ((P.holDual T₀).obj (.op ((P.holPull j).obj K₀)) ≅
      (P.holPull j).obj ((P.holDual X).obj (.op K₀))) := by
  obtain ⟨e⟩ := I.operations.nonempty_star_iso_pull j
  exact ⟨(P.holDual _).mapIso (((P.holPull j).mapIso (P.holBiduality X |>.app K₀)).op.symm) ≪≫
    e.app ((P.holDual X).obj (.op K₀))⟩

include I in
/-- **The dual of a local form** is the local form of the dual. -/
theorem nonempty_dual_localForm [IsOpenImmersion (toSchemeHom j)]
    (e : (P.holPull (openInclusion T W)).obj K ≅ (P.holPush ι).obj ((P.holPull j).obj K₀)) :
    Nonempty ((P.holPull (openInclusion T W)).obj ((P.holDual T).obj (.op K)) ≅
      (P.holPush ι).obj ((P.holPull j).obj ((P.holDual X).obj (.op K₀)))) := by
  obtain ⟨d⟩ := nonempty_holDual_holPull_openInclusion_iso I T W K
  obtain ⟨g⟩ := I.closedDual ι ‹_›
  obtain ⟨h⟩ := nonempty_holDual_holPull_iso I j K₀
  exact ⟨d.symm ≪≫ (P.holDual _).mapIso e.symm.op ≪≫
    (g.app (.op ((P.holPull j).obj K₀))).symm ≪≫ (P.holPush ι).mapIso h⟩

include I in
/-- A complex zero on an open has zero costalks there, and so has its dual. -/
theorem isZero_costalk_of_vanishesOn (hK : IsZero ((P.holPull (openInclusion T W)).obj K))
    (x : point (k := k) ⟶ restrictOpen T W) :
    IsZero ((P.holPull (x ≫ openInclusion T W)).obj K) ∧
      IsZero ((P.holPull (x ≫ openInclusion T W)).obj ((P.holDual T).obj (.op K))) := by
  obtain ⟨d⟩ := nonempty_holDual_holPull_openInclusion_iso I T W K
  obtain ⟨c⟩ := nonempty_costalk_restrict_iso (P := P) W K x
  obtain ⟨c'⟩ := nonempty_costalk_restrict_iso (P := P) W ((P.holDual T).obj (.op K)) x
  exact ⟨((P.holPull x).map_isZero hK).of_iso c.symm,
    ((P.holPull x).map_isZero
      (((P.holDual _).map_isZero hK.op).of_iso d.symm)).of_iso c'.symm⟩

include I in
/-- **Profiles pass through local forms.** If at every rational point `K` is zero on a
neighbourhood or is there the direct image along a closed immersion `ι` of the restriction of `K₀`
along an open immersion `j`, carrying the sets of the profile of `K₀` into those of the profile
wanted, then profiles of `K₀` and of its dual give those of `K` and of its dual. -/
theorem costalkProfile_of_localForms {κ κ' : Type*} (S₀ : κ → Set X.obj.left) (c₀ : κ → ℤ)
    (S : κ' → Set T.obj.left) (c : κ' → ℤ) (f : κ → κ') (hc : ∀ i, c (f i) ≤ c₀ i)
    (hloc : ∀ x : point ⟶ T,
      ∃ (W : T.obj.left.Opens) (x' : point ⟶ restrictOpen T W), x' ≫ openInclusion T W = x ∧
        (IsZero ((P.holPull (openInclusion T W)).obj K) ∨
          ∃ (T₀ : SmoothVariety k) (ι : T₀ ⟶ restrictOpen T W) (j : T₀ ⟶ X),
            IsClosedImmersion (toSchemeHom ι) ∧ IsOpenImmersion (toSchemeHom j) ∧
            Nonempty ((P.holPull (openInclusion T W)).obj K ≅
              (P.holPush ι).obj ((P.holPull j).obj K₀)) ∧
            ∀ z : point ⟶ T₀, z ≫ ι = x' → ∀ i,
              pointImage (z ≫ j) ∈ S₀ i → pointImage x ∈ S (f i)))
    (hK₀ : ∀ z : point ⟶ X, IsZero ((P.holPull z).obj K₀) ∨
      ∃ i, pointImage z ∈ S₀ i ∧ ((P.holPull z).obj K₀).obj.IsGE (c₀ i))
    (hD₀ : ∀ z : point ⟶ X, IsZero ((P.holPull z).obj ((P.holDual X).obj (.op K₀))) ∨
      ∃ i, pointImage z ∈ S₀ i ∧
        ((P.holPull z).obj ((P.holDual X).obj (.op K₀))).obj.IsGE (c₀ i))
    (x : point ⟶ T) :
    (IsZero ((P.holPull x).obj K) ∨
      ∃ i, pointImage x ∈ S i ∧ ((P.holPull x).obj K).obj.IsGE (c i)) ∧
    (IsZero ((P.holPull x).obj ((P.holDual T).obj (.op K))) ∨
      ∃ i, pointImage x ∈ S i ∧
        ((P.holPull x).obj ((P.holDual T).obj (.op K))).obj.IsGE (c i)) := by
  obtain ⟨W, x', rfl, h | ⟨T₀, ι, j, _, _, ⟨e⟩, hS⟩⟩ := hloc x
  · obtain ⟨h₁, h₂⟩ := isZero_costalk_of_vanishesOn I W K h x'
    exact ⟨Or.inl h₁, Or.inl h₂⟩
  obtain ⟨e'⟩ := nonempty_dual_localForm I W ι j K K₀ e
  have main : ∀ (M : Hol.{w} T) (M₀ : Hol.{w} X)
      (_ : (P.holPull (openInclusion T W)).obj M ≅ (P.holPush ι).obj ((P.holPull j).obj M₀))
      (_ : ∀ z : point ⟶ X, IsZero ((P.holPull z).obj M₀) ∨
        ∃ i, pointImage z ∈ S₀ i ∧ ((P.holPull z).obj M₀).obj.IsGE (c₀ i)),
      IsZero ((P.holPull (x' ≫ openInclusion T W)).obj M) ∨
        ∃ i, pointImage (x' ≫ openInclusion T W) ∈ S i ∧
          ((P.holPull (x' ≫ openInclusion T W)).obj M).obj.IsGE (c i) := by
    intro M M₀ eM hM₀
    rcases exists_costalk_iso_of_localForm I W ι j M M₀ eM x' with h | ⟨z, hz, ⟨a⟩⟩
    · exact Or.inl h
    rcases hM₀ (z ≫ j) with h | ⟨i, hi, h⟩
    · exact Or.inl (h.of_iso a)
    · refine Or.inr ⟨f i, hS z hz i hi, ?_⟩
      have h' : ((P.holPull (x' ≫ openInclusion T W)).obj M).obj.IsGE (c₀ i) :=
        @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
          ((holonomicComplexes _).ι.mapIso a.symm) (c₀ i) h
      exact DerivedCategory.TStructure.t.isGE_of_ge _ (c (f i)) (c₀ i) (hc i)
  exact ⟨main K K₀ e hK₀, main _ _ e' hD₀⟩

end SatakePackage.LanglandsSatake

end
