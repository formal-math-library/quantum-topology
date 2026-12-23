import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyFibreChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LowestLocalForm

/-!
# The fibre of the lowest truncation of a family of local products

If near every rational point of a fibre a complex in degrees at least `n` is zero or a product with
the base, its lowest truncation has inverse image to the fibre in the degree `n + c`, `c` the
dimension of the base, and the rest has it in higher degrees.

## Main results

* `LanglandsSatake.bounds_pull_lowest_of_products`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {T C Z : SmoothVariety k} (base : T ⟶ C) {c : ℕ}
  [SmoothOfRelativeDimension c (toSchemeHom (toPoint C))] (i : Z ⟶ T) (z : Z ⟶ point)
  (s : point ⟶ C)
  (hfib : IsPullback (toSchemeHom i) (toSchemeHom z) (toSchemeHom base) (toSchemeHom s))
  {M L G : Hol.{w} T} {n : ℤ} (hM : M.obj.IsGE n)
  (hloc : ∀ x : point ⟶ Z, ∃ W : T.obj.left.Opens, pointImage (x ≫ i) ∈ W ∧
    (IsZero ((P.holPull (openInclusion T W)).obj M) ∨
      ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T W) (f : T₁ ⟶ V) (K : Hol.{w} V),
        IsClosedImmersion (toSchemeHom ι) ∧
        IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T W ≫ base))
          (toSchemeHom (toPoint V)) (toSchemeHom (toPoint C)) ∧
        Nonempty ((P.holPull (openInclusion T W)).obj M ≅
          (P.holPush ι).obj ((P.holPull f).obj K))))
  {a : L ⟶ M} {b : M ⟶ G} {d : G ⟶ L⟦(1 : ℤ)⟧} (hd : Triangle.mk a b d ∈ distTriang _)
  (hL : L.obj.IsLE n) (hG : G.obj.IsGE (n + 1))

include I hfib hM hloc hd hL hG in
/-- **The fibre of the lowest truncation of local products.** -/
theorem bounds_pull_lowest_of_products :
    ((P.holPull i).obj L).obj.IsLE (n + c) ∧ ((P.holPull i).obj L).obj.IsGE (n + c) ∧
      ((P.holPull i).obj G).obj.IsGE (n + c + 1) := by
  obtain ⟨W, hW'⟩ := Classical.axiom_of_choice hloc
  have hW : ∀ x, pointImage (x ≫ i) ∈ W x := fun x => (hW' x).1
  have h := fun x => (hW' x).2
  have hcover : ∀ p, ∃ x, p ∈ fibreOpen i (W x) := fun p => by
    have := Z.property.1
    have : JacobsonSpace Z.obj.left := LocallyOfFiniteType.jacobsonSpace Z.obj.hom
    obtain ⟨t, ht, htc⟩ := nonempty_inter_closedPoints (Z := closure {p})
      ⟨p, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
    obtain ⟨x, hx⟩ := exists_pointImage_eq t htc
    refine ⟨x, ?_⟩
    have htW : t ∈ fibreOpen i (W x) := hx ▸ (hW x :)
    obtain ⟨q, hq, rfl⟩ := mem_closure_iff.1 ht _ (fibreOpen i (W x)).isOpen htW
    exact hq
  have key : ∀ x,
      ((P.holPull (openInclusion Z (fibreOpen i (W x)))).obj ((P.holPull i).obj L)).obj.IsLE (n + c)
          ∧
      ((P.holPull (openInclusion Z (fibreOpen i (W x)))).obj ((P.holPull i).obj L)).obj.IsGE (n + c)
          ∧
      ((P.holPull (openInclusion Z (fibreOpen i (W x)))).obj
        ((P.holPull i).obj G)).obj.IsGE (n + c + 1) := fun x => by
    let w := openInclusion T (W x)
    have : SmoothOfRelativeDimension 0 w.hom.left :=
      inferInstanceAs (SmoothOfRelativeDimension 0 (W x).ι)
    let Δ := (P.holPull w).mapTriangle.obj (Triangle.mk a b d)
    have hΔ : Δ ∈ distTriang _ := (P.holPull w).map_distinguished _ hd
    have h₁ := isLE_holPull_of_smooth P w 0 L n hL
    have h₂ := isGE_holPull_of_smooth P w 0 M n hM
    have h₃ := isGE_holPull_of_smooth P w 0 G (n + 1) hG
    simp only [Nat.cast_zero, neg_zero, add_zero] at h₁ h₂ h₃
    let r := restrictHom i (W x) _ le_rfl
    obtain ⟨c₁⟩ := I.operations.pullComp r w
    obtain ⟨c₂⟩ := I.operations.pullComp (openInclusion Z (fibreOpen i (W x))) i
    let e := c₂ ≪≫ eqToIso (congrArg P.holPull (restrictHom_comp i (W x) _ le_rfl).symm) ≪≫ c₁.symm
    let ι₀ := (holonomicComplexes (restrictOpen Z (fibreOpen i (W x))).obj).ι
    suffices hk : ((P.holPull r).obj Δ.obj₁).obj.IsLE (n + c) ∧
        ((P.holPull r).obj Δ.obj₁).obj.IsGE (n + c) ∧
        ((P.holPull r).obj Δ.obj₃).obj.IsGE (n + c + 1) by
      exact ⟨@Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          (ι₀.mapIso (e.app L)).symm _ hk.1,
        @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          (ι₀.mapIso (e.app L)).symm _ hk.2.1,
        @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          (ι₀.mapIso (e.app G)).symm _ hk.2.2⟩
    rcases h x with hz | ⟨T₁, V, ι, f, K, hι, hbase, ⟨eK⟩⟩
    · have hz₁ : IsZero Δ.obj₁ := isZero_pull_lowest P hd hL hG hz
      have hz₃ : IsZero Δ.obj₃ :=
        (Triangle.isZero₃_iff_isIso₁ _ hΔ).2 ⟨0, hz₁.eq_of_src _ _, hz.eq_of_src _ _⟩
      have a₁ := ι₀.map_isZero ((P.holPull r).map_isZero hz₁)
      have a₃ := ι₀.map_isZero ((P.holPull r).map_isZero hz₃)
      exact ⟨TStructure.t.isLE_of_isZero a₁ _, TStructure.t.isGE_of_isZero a₁ _,
        TStructure.t.isGE_of_isZero a₃ _⟩
    · have := smoothOfRelativeDimension_isStableUnderBaseChange c
      have hf : SmoothOfRelativeDimension c f.hom.left :=
        MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension c) hbase.flip
          ‹SmoothOfRelativeDimension c (toSchemeHom (toPoint C))›
      obtain ⟨g, j₀, hgf, hj₀, hsq⟩ := exists_fibre_chart (W x) ι f base hbase i z s hfib
      have hK : K.obj.IsGE (n + c) := isGE_of_isGE_push_pull P I f (d := c) g hgf ι K n
        (@Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
          ((holonomicComplexes _).ι.mapIso eK) _ h₂)
      have : SmoothOfRelativeDimension 0 (g ≫ f).hom.left := by
        rw [hgf]
        exact inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 V.obj.left))
      exact bounds_pull_of_chart P I ι f r g j₀ hsq Δ hΔ n h₁ h₃ K eK hK
  exact ⟨isLE_of_cover P I _ hcover _ _ fun x => (key x).1,
    isGE_of_cover P I _ hcover _ _ fun x => (key x).2.1,
    isGE_of_cover P I _ hcover _ _ fun x => (key x).2.2⟩

end SatakePackage.LanglandsSatake

end
