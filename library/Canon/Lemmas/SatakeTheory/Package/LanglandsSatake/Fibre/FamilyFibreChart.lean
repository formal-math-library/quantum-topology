import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkLocal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyDual

/-!
# A chart of a family on the fibre

Let `T` be over `S`, `ι` a chart over an open `W` of `T` whose source is a product of `V` with the
base and `i` the fibre over a rational point of `S`.  Then `V` is a chart of the fibre over `i⁻¹ W`.
If a family `M` is the direct image along `ι` of the inverse image of `K` on `V`, its inverse image
to the fibre is there the direct image of `K` and that of its dual the direct image of the dual of
`K`, shifted by twice the dimension of the base.  So bounds and profiles of costalks of `K` and of
its dual pass to the fibre.

## Main results

* `LanglandsSatake.exists_fibre_chart`: the chart.
* `LanglandsSatake.nonempty_pull_fibre_iso`, `LanglandsSatake.nonempty_pull_fibre_dual_iso`: the
  local forms on the fibre.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry Opposite
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k]

/-- A lift into a fibre product is a morphism of varieties. -/
theorem exists_hom_of_isPullback {X Y₁ Y₂ Y A : SmoothVariety k} {p₁ : X ⟶ Y₁} {p₂ : X ⟶ Y₂}
    {f₁ : Y₁ ⟶ Y} {f₂ : Y₂ ⟶ Y}
    (h : IsPullback (toSchemeHom p₁) (toSchemeHom p₂) (toSchemeHom f₁) (toSchemeHom f₂))
    (a₁ : A ⟶ Y₁) (a₂ : A ⟶ Y₂) (ha : a₁ ≫ f₁ = a₂ ≫ f₂) :
    ∃ l : A ⟶ X, l ≫ p₁ = a₁ ∧ l ≫ p₂ = a₂ := by
  have w := h.lift_fst (toSchemeHom a₁) (toSchemeHom a₂) (congrArg toSchemeHom ha)
  refine ⟨ObjectProperty.homMk (Over.homMk
    (h.lift (toSchemeHom a₁) (toSchemeHom a₂) (congrArg toSchemeHom ha)) ?_), ?_, ?_⟩
  · exact ((congrArg (_ ≫ ·) (Over.w p₁.hom)).symm.trans (Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ Y₁.obj.hom) w).trans (Over.w a₁.hom))
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext w)
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.lift_snd _ _ _))

/-- A map into the preimage of an open factors through it. -/
theorem exists_hom_restrictOpen {X Y : SmoothVariety k} (c : Y ⟶ X) (U : X.obj.left.Opens)
    (h : ∀ y, toSchemeHom c y ∈ U) : ∃ c₀ : Y ⟶ restrictOpen X U, c₀ ≫ openInclusion X U = c := by
  have hr : Set.range (toSchemeHom c) ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    exact U.range_ι.symm ▸ h y
  let l : Y.obj.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι (toSchemeHom c) hr
  refine ⟨ObjectProperty.homMk (Over.homMk l
    ((IsOpenImmersion.lift_fac_assoc U.ι (toSchemeHom c) hr X.obj.hom).trans (Over.w c.hom))), ?_⟩
  exact ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι (toSchemeHom c) hr))

/-- **A chart of the fibre over a rational point.** A chart whose source is a product of `V` with
the base gives `V` as a chart of the fibre, cartesian over the given one. -/
theorem exists_fibre_chart {T S Z T₁ V : SmoothVariety k} (W : T.obj.left.Opens)
    (ι : T₁ ⟶ restrictOpen T W) [IsClosedImmersion (toSchemeHom ι)] (f : T₁ ⟶ V) (base : T ⟶ S)
    (hbase : IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T W ≫ base))
      (toSchemeHom (toPoint V)) (toSchemeHom (toPoint S)))
    (i : Z ⟶ T) (z : Z ⟶ point) (s : point ⟶ S)
    (hfib : IsPullback (toSchemeHom i) (toSchemeHom z) (toSchemeHom base) (toSchemeHom s)) :
    ∃ (g : V ⟶ T₁) (ι₀ : V ⟶ restrictOpen Z (toSchemeHom i ⁻¹ᵁ W)),
      g ≫ f = 𝟙 V ∧ IsClosedImmersion (toSchemeHom ι₀) ∧
        IsPullback (toSchemeHom g) (toSchemeHom ι₀) (toSchemeHom ι)
          (toSchemeHom (restrictHom i W _ le_rfl)) := by
  obtain ⟨g, hgf, hgb⟩ := exists_hom_of_isPullback hbase (𝟙 V) (toPoint V ≫ s) (hom_ext_point _ _)
  have hgj : (g ≫ ι ≫ openInclusion T W) ≫ base = toPoint V ≫ s := by
    rw [Category.assoc, Category.assoc, hgb]
  obtain ⟨c, hci, hcz⟩ := exists_hom_of_isPullback hfib (g ≫ ι ≫ openInclusion T W) (toPoint V) hgj
  obtain ⟨ι₀, hι₀⟩ := exists_hom_restrictOpen c (toSchemeHom i ⁻¹ᵁ W) fun v => by
    have e : toSchemeHom i (toSchemeHom c v) = W.ι (toSchemeHom (g ≫ ι) v) :=
      congrArg (fun φ => toSchemeHom φ v) hci
    change toSchemeHom i (toSchemeHom c v) ∈ W
    rw [e]
    exact (toSchemeHom (g ≫ ι) v).2
  have h₁ : IsPullback (toSchemeHom g) (toSchemeHom (toPoint V))
      (toSchemeHom (ι ≫ openInclusion T W ≫ base)) (toSchemeHom s) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hgb) hbase
    have e₁ : toSchemeHom g ≫ toSchemeHom f = 𝟙 _ := congrArg toSchemeHom hgf
    have e₂ : toSchemeHom s ≫ toSchemeHom (toPoint S) = 𝟙 _ :=
      congrArg toSchemeHom (hom_ext_point (s ≫ toPoint S) (𝟙 _))
    rw [e₁, e₂]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have h₂ : IsPullback (toSchemeHom g) (toSchemeHom c) (toSchemeHom (ι ≫ openInclusion T W))
      (toSchemeHom i) := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom hci).symm hfib
    have e₁ : toSchemeHom c ≫ toSchemeHom z = toSchemeHom (toPoint V) := congrArg toSchemeHom hcz
    have e₂ : toSchemeHom (ι ≫ openInclusion T W) ≫ toSchemeHom base =
        toSchemeHom (ι ≫ openInclusion T W ≫ base) :=
      congrArg toSchemeHom (Category.assoc ι (openInclusion T W) base)
    rw [e₁, e₂]
    exact h₁
  have hr : ι₀ ≫ restrictHom i W _ le_rfl ≫ openInclusion T W = g ≫ ι ≫ openInclusion T W := by
    rw [restrictHom_comp, ← Category.assoc ι₀, hι₀, hci]
  have h₃ : IsPullback (toSchemeHom g) (toSchemeHom ι₀) (toSchemeHom ι)
      (toSchemeHom (restrictHom i W _ le_rfl)) := by
    refine IsPullback.of_bot ?_ ?_ (Operations.isPullback_restrictHom i W).flip
    · have e₁ : toSchemeHom ι₀ ≫ toSchemeHom (openInclusion Z (toSchemeHom i ⁻¹ᵁ W)) =
          toSchemeHom c := congrArg toSchemeHom hι₀
      rw [e₁]
      exact h₂
    · exact (cancel_mono W.ι).1 ((Category.assoc _ _ _).trans
        ((congrArg toSchemeHom hr).symm.trans (Category.assoc _ _ _).symm))
  exact ⟨g, ι₀, hgf, MorphismProperty.of_isPullback h₃ ‹_›, h₃⟩

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {T T₁ V Z : SmoothVariety k} (W : T.obj.left.Opens) (ι : T₁ ⟶ restrictOpen T W)
  (f : T₁ ⟶ V) (i : Z ⟶ T) (g : V ⟶ T₁) (ι₀ : V ⟶ restrictOpen Z (toSchemeHom i ⁻¹ᵁ W))
  (hgf : g ≫ f = 𝟙 V)
  (hsq : IsPullback (toSchemeHom g) (toSchemeHom ι₀) (toSchemeHom ι)
    (toSchemeHom (restrictHom i W _ le_rfl)))
  {M : Hol.{w} T} (K : Hol.{w} V)
  (a : (P.holPull (openInclusion T W)).obj M ≅ (P.holPush ι).obj ((P.holPull f).obj K))

include I hgf hsq a in
/-- **The local form on the fibre.** -/
theorem nonempty_pull_fibre_iso :
    Nonempty ((P.holPull (openInclusion Z (toSchemeHom i ⁻¹ᵁ W))).obj ((P.holPull i).obj M) ≅
      (P.holPush ι₀).obj K) := by
  let O := I.operations
  let r := restrictHom i W (toSchemeHom i ⁻¹ᵁ W) le_rfl
  obtain ⟨c₁⟩ := P.nonempty_holPullComp (openInclusion Z (toSchemeHom i ⁻¹ᵁ W)) i
  obtain ⟨c₂⟩ := P.nonempty_holPullComp r (openInclusion T W)
  obtain ⟨c₃⟩ := P.nonempty_holPullComp g f
  obtain ⟨b⟩ := O.baseChange g ι₀ ι r hsq
  obtain ⟨u⟩ := O.pull_id V
  exact ⟨c₁.app M ≪≫
    (eqToIso (congrArg P.holPull (restrictHom_comp i W _ le_rfl).symm)).app _ ≪≫
    (c₂.app _).symm ≪≫ (P.holPull r).mapIso a ≪≫ b.app _ ≪≫
    (P.holPush ι₀).mapIso (c₃.app K ≪≫ (eqToIso (congrArg P.holPull hgf)).app K ≪≫ u.app K)⟩

include I hgf hsq a in
/-- **The local form of the dual on the fibre.** -/
theorem nonempty_pull_fibre_dual_iso [IsClosedImmersion (toSchemeHom ι)] (d : ℕ)
    [SmoothOfRelativeDimension d f.hom.left] :
    Nonempty ((P.holPull (openInclusion Z (toSchemeHom i ⁻¹ᵁ W))).obj
      ((P.holPull i).obj ((P.holDual T).obj (op M))) ≅
        (P.holPush ι₀).obj (((P.holDual V).obj (op K))⟦-(2 * (d : ℤ))⟧)) := by
  let O := I.operations
  let r := restrictHom i W (toSchemeHom i ⁻¹ᵁ W) le_rfl
  obtain ⟨c₁⟩ := P.nonempty_holPullComp (openInclusion Z (toSchemeHom i ⁻¹ᵁ W)) i
  obtain ⟨c₂⟩ := P.nonempty_holPullComp r (openInclusion T W)
  obtain ⟨c₃⟩ := P.nonempty_holPullComp g f
  obtain ⟨b⟩ := O.baseChange g ι₀ ι r hsq
  obtain ⟨u⟩ := O.pull_id V
  obtain ⟨δ⟩ := nonempty_holDual_holPull_openInclusion_iso I T W M
  obtain ⟨γ⟩ := I.closedDual ι ‹_›
  obtain ⟨q⟩ := nonempty_holDual_holPull_smooth_iso (P := P) f d K
  let D := (P.holDual V).obj (op K)
  exact ⟨c₁.app _ ≪≫
    (eqToIso (congrArg P.holPull (restrictHom_comp i W _ le_rfl).symm)).app _ ≪≫
    (c₂.app _).symm ≪≫ (P.holPull r).mapIso (δ.symm ≪≫ (P.holDual _).mapIso a.symm.op ≪≫
      (γ.app (op ((P.holPull f).obj K))).symm) ≪≫ b.app _ ≪≫
    (P.holPush ι₀).mapIso ((P.holPull g).mapIso q ≪≫
      ((P.holPull g).commShiftIso (-(2 * (d : ℤ)))).app _ ≪≫
      (shiftFunctor _ (-(2 * (d : ℤ)))).mapIso
        (c₃.app D ≪≫ (eqToIso (congrArg P.holPull hgf)).app D ≪≫ u.app D))⟩

end SatakePackage.LanglandsSatake

end
