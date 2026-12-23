import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SectionTriangle
import Canon.Lemmas.LanglandsSatake.Fibre.PushCover
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations

/-!
# Sections with support as a functor of the six operations

For the formal operations on holonomic complexes and an open `U` of `X`, the part of a complex `M`
supported off `U` is a map `a : A ⟶ M` from a complex vanishing on `U`, universal among these. It
is the fibre of the unit `M ⟶ j_* j^! M` of the inclusion of `U`, hence commutes with inverse and
direct images and is inverted by inverse images to varieties missing `U`.

## Main definitions

* `LanglandsSatake.IsSupportPart`
* `LanglandsSatake.supportFunctor`, `LanglandsSatake.supportι`
* `LanglandsSatake.IsSupportPart.natIso`

## Main results

* `LanglandsSatake.isSupportPart_of_distTriang`
* `LanglandsSatake.IsSupportPart.pull`, `LanglandsSatake.IsSupportPart.push`: base change.
* `LanglandsSatake.IsSupportPart.isIso_pull_point`
* `LanglandsSatake.isSupportPart_of_points`: on holonomic complexes the points decide.
-/

noncomputable section

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

open ClassicalLanglands.ProperComparison _root_.ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y : SmoothVariety k} {U : X.obj.left.Opens}

/-- The shifts of an object vanishing on an open vanish on it. -/
theorem vanishesOn_shift {M : H X} (hM : O.vanishesOn X U M) (n : ℤ) :
    O.vanishesOn X U (M⟦n⟧) :=
  ((shiftFunctor _ n).map_isZero hM).of_iso (((O.pull (openInclusion X U)).commShiftIso n).app M)

/-- A direct image from an open receives nothing from the objects vanishing on it. -/
theorem comesFrom_push_openInclusion (N : H (restrictOpen X U)) :
    comesFrom O U ((O.push (openInclusion X U)).obj N) :=
  fun _ hT f => eq_zero_of_isZero_pull O (openInclusion X U) hT f

variable {O} in
/-- Receiving nothing from the objects vanishing on an open is invariant under isomorphisms. -/
theorem comesFrom.of_iso {M N : H X} (hM : comesFrom O U M) (e : M ≅ N) : comesFrom O U N :=
  fun T hT f => (cancel_mono e.inv).1 (by rw [hM T hT (f ≫ e.inv), zero_comp])

variable {O} in
/-- Receiving nothing from the objects vanishing on an open is invariant under shifts. -/
theorem comesFrom.shift {M : H X} (hM : comesFrom O U M) (n : ℤ) : comesFrom O U (M⟦n⟧) := by
  intro T hT f
  refine (shiftFunctor (H X) (-n)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono ((shiftFunctorCompIsoId (H X) n (-n) (by simp)).app M).hom,
    zero_comp]
  exact hM _ (vanishesOn_shift O hT (-n)) _

variable (U) in
/-- A map `a : A ⟶ M` is the part of `M` supported off `U` when `A` vanishes on `U` and every map
to `M` from an object vanishing on `U` factors uniquely through `a`. -/
structure IsSupportPart {A M : H X} (a : A ⟶ M) : Prop where
  /-- The source vanishes on the open. -/
  vanishesOn : O.vanishesOn X U A
  /-- The factorisation exists and is unique. -/
  bijective (T : H X) (hT : O.vanishesOn X U T) : Function.Bijective fun g : T ⟶ A => g ≫ a

namespace IsSupportPart

variable {O} {A A' M : H X} {a : A ⟶ M} {a' : A' ⟶ M}

/-- The factorisation through the supported part. -/
def lift (h : IsSupportPart O U a) {T : H X} (hT : O.vanishesOn X U T) (f : T ⟶ M) : T ⟶ A :=
  (Equiv.ofBijective _ (h.bijective T hT)).symm f

/-- The factorisation composed with the inclusion. -/
@[reassoc (attr := simp)]
theorem lift_comp (h : IsSupportPart O U a) {T : H X} (hT : O.vanishesOn X U T) (f : T ⟶ M) :
    h.lift hT f ≫ a = f :=
  (Equiv.ofBijective _ (h.bijective T hT)).apply_symm_apply f

/-- Maps into the supported part are determined by their composites with the inclusion. -/
theorem hom_ext (h : IsSupportPart O U a) {T : H X} (hT : O.vanishesOn X U T) {f g : T ⟶ A}
    (w : f ≫ a = g ≫ a) : f = g :=
  (h.bijective T hT).1 w

/-- Two supported parts of the same object are isomorphic over it. -/
@[simps]
def iso (h : IsSupportPart O U a) (h' : IsSupportPart O U a') : A ≅ A' where
  hom := h'.lift h.vanishesOn a
  inv := h.lift h'.vanishesOn a'
  hom_inv_id := h.hom_ext h.vanishesOn (by simp)
  inv_hom_id := h'.hom_ext h'.vanishesOn (by simp)

/-- An object over `M` isomorphic to the supported part is the supported part. -/
theorem of_iso (h : IsSupportPart O U a') (e : A ≅ A') (he : e.hom ≫ a' = a) :
    IsSupportPart O U a := by
  refine ⟨(O.vanishesOn X U).prop_of_iso e.symm h.vanishesOn, fun T hT => ?_⟩
  have := (h.bijective T hT).comp e.homToEquiv.bijective
  convert this using 2 with g
  simp [← he]

/-- The supported part of an object vanishing on the open is the whole object. -/
theorem isIso_of_vanishesOn (h : IsSupportPart O U a) (hM : O.vanishesOn X U M) : IsIso a :=
  ⟨h.lift hM (𝟙 M), h.hom_ext h.vanishesOn (by simp), lift_comp h hM _⟩

end IsSupportPart

/-- In a triangle `A ⟶ M ⟶ N ⟶` with `A` vanishing on `U` and `N` receiving nothing from such
objects, `A` is the part of `M` supported off `U`. -/
theorem isSupportPart_of_distTriang (T : Triangle (H X)) (hT : T ∈ distTriang _)
    (h₁ : O.vanishesOn X U T.obj₁) (h₃ : comesFrom O U T.obj₃) :
    IsSupportPart O U T.mor₁ := by
  refine ⟨h₁, fun S hS => ⟨fun f g w => ?_, fun f => ?_⟩⟩
  · obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (f - g)
      (show (f - g) ≫ T.mor₁ = 0 by rw [Preadditive.sub_comp]; exact sub_eq_zero.2 w)
    have hl0 : l = 0 := h₃.shift (-1) S hS l
    rw [hl0] at hl
    exact sub_eq_zero.1 (hl.trans zero_comp)
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f (h₃ S hS _)
    exact ⟨g, hg.symm⟩

variable (U) in
/-- The fibre of the unit of the inclusion of `U` is the part supported off `U`. -/
theorem exists_supportTriangle (M : H X) :
    ∃ (A : H X) (a : A ⟶ M), IsSupportPart O U a ∧
      ∃ δ, Triangle.mk a ((O.openAdj (openInclusion X U)).unit.app M) δ ∈ distTriang _ := by
  let j := openInclusion X U
  obtain ⟨A, a, δ, h⟩ := distinguished_cocone_triangle₁ ((O.openAdj j).unit.app M)
  refine ⟨A, a, isSupportPart_of_distTriang O _ h ?_ (comesFrom_push_openInclusion O _), δ, h⟩
  refine Triangle.isZero₁_of_isIso₂ _ ((O.pull j).map_distinguished _ h) ?_
  have := O.isIso_openAdj_counit j
  have : IsIso ((O.pull j).map ((O.openAdj j).unit.app M) ≫
      (O.openAdj j).counit.app ((O.pull j).obj M)) := by
    rw [(O.openAdj j).left_triangle_components M]; exact IsIso.id _
  exact IsIso.of_isIso_comp_right ((O.pull j).map ((O.openAdj j).unit.app M))
    ((O.openAdj j).counit.app ((O.pull j).obj M))

variable (U) in
/-- The part of `M` supported off `U`. -/
def supportObj (M : H X) : H X :=
  (exists_supportTriangle O U M).choose

variable (U) in
/-- Its map to `M`. -/
def supportHom (M : H X) : supportObj O U M ⟶ M :=
  (exists_supportTriangle O U M).choose_spec.choose

variable (U) in
/-- The chosen map is the part supported off `U`. -/
theorem isSupportPart_supportHom (M : H X) : IsSupportPart O U (supportHom O U M) :=
  (exists_supportTriangle O U M).choose_spec.choose_spec.1

/-- Every supported part is the fibre of the unit of the inclusion of the open. -/
theorem IsSupportPart.exists_distTriang {O : Operations H} {A M : H X} {a : A ⟶ M}
    (h : IsSupportPart O U a) :
    ∃ δ, Triangle.mk a ((O.openAdj (openInclusion X U)).unit.app M) δ ∈ distTriang _ := by
  obtain ⟨A', a', h', δ, hT⟩ := exists_supportTriangle O U M
  refine ⟨δ ≫ (shiftFunctor _ (1 : ℤ)).map (h.iso h').inv, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (h.iso h') (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans (h'.lift_comp h.vanishesOn a).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (δ ≫ (shiftFunctor _ (1 : ℤ)).map (h.iso h').inv) ≫
      (shiftFunctor _ (1 : ℤ)).map (h.iso h').hom = 𝟙 _ ≫ δ
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

namespace IsSupportPart

variable {O}

/-- **Base change for inverse images.** -/
theorem pull (f : X ⟶ Y) {W : Y.obj.left.Opens} {A M : H Y} {a : A ⟶ M}
    (h : IsSupportPart O W a) :
    IsSupportPart O (toSchemeHom f ⁻¹ᵁ W) ((O.pull f).map a) := by
  obtain ⟨δ, hT⟩ := h.exists_distTriang
  obtain ⟨e⟩ := O.baseChange _ _ _ _ (Operations.isPullback_restrictHom f W).flip
  exact isSupportPart_of_distTriang O _ ((O.pull f).map_distinguished _ hT)
    (O.vanishesOn_pull f h.vanishesOn)
    ((comesFrom_push_openInclusion O _).of_iso (e.app _).symm)

/-- **Base change for direct images.** -/
theorem push (f : X ⟶ Y) {W : Y.obj.left.Opens} {A M : H X} {a : A ⟶ M}
    (h : IsSupportPart O (toSchemeHom f ⁻¹ᵁ W) a) : IsSupportPart O W ((O.push f).map a) := by
  obtain ⟨δ, hT⟩ := h.exists_distTriang
  obtain ⟨e₁⟩ := O.pushComp (openInclusion X (toSchemeHom f ⁻¹ᵁ W)) f
  obtain ⟨e₂⟩ := O.pushComp (restrictHom f W _ le_rfl) (openInclusion Y W)
  exact isSupportPart_of_distTriang O _ ((O.push f).map_distinguished _ hT)
    (O.vanishesOn_push f h.vanishesOn) ((comesFrom_push_openInclusion O _).of_iso
      ((e₁ ≪≫ eqToIso (congrArg O.push (restrictHom_comp f W _ le_rfl).symm) ≪≫
        e₂.symm).app _).symm)

/-- An inverse image to a variety missing the open inverts the inclusion of the supported part. -/
theorem isIso_pull_of_preimage_eq_bot (g : Y ⟶ X) (hg : toSchemeHom g ⁻¹ᵁ U = ⊥) {A M : H X}
    {a : A ⟶ M} (h : IsSupportPart O U a) : IsIso ((O.pull g).map a) :=
  (h.pull g).isIso_of_vanishesOn (hg ▸ O.vanishesOn_bot _)

/-- At a point outside the open the inclusion of the supported part is invertible. -/
theorem isIso_pull_point (x : point ⟶ X) (hx : pointImage x ∉ U) {A M : H X} {a : A ⟶ M}
    (h : IsSupportPart O U a) : IsIso ((O.pull x).map a) :=
  h.isIso_pull_of_preimage_eq_bot x <| eq_bot_iff.2 fun p (hp : toSchemeHom x p ∈ U) => by
    obtain rfl : p = default := Subsingleton.elim _ _
    exact (hx hp).elim

end IsSupportPart

variable (U) in
/-- The functor taking the part supported off `U`. -/
def supportFunctor : H X ⥤ H X where
  obj M := supportObj O U M
  map {M N} f := (isSupportPart_supportHom O U N).lift
    (isSupportPart_supportHom O U M).vanishesOn (supportHom O U M ≫ f)
  map_id M := (isSupportPart_supportHom O U M).hom_ext
    (isSupportPart_supportHom O U M).vanishesOn (by simp)
  map_comp {M N L} f g := (isSupportPart_supportHom O U L).hom_ext
    (isSupportPart_supportHom O U M).vanishesOn (by simp)

variable (U) in
/-- The inclusion of the part supported off `U`. -/
def supportι : supportFunctor O U ⟶ 𝟭 (H X) where
  app M := supportHom O U M
  naturality M N f := IsSupportPart.lift_comp (isSupportPart_supportHom O U N)
    (isSupportPart_supportHom O U M).vanishesOn (supportHom O U M ≫ f)

variable (U) in
/-- Each component of the inclusion is a supported part. -/
theorem isSupportPart_supportι (M : H X) : IsSupportPart O U ((supportι O U).app M) := by
  exact isSupportPart_supportHom O U M

namespace IsSupportPart

variable {O} {C : Type*} [Category C] {F G : C ⥤ H X} (α : F ⟶ G)
  (hα : ∀ c, IsSupportPart O U (α.app c))

/-- A natural family of supported parts is the supported part, naturally. -/
def natIso : F ≅ G ⋙ supportFunctor O U :=
  NatIso.ofComponents (fun c => (hα c).iso (isSupportPart_supportι O U (G.obj c))) fun {c c'} f =>
    (isSupportPart_supportι O U (G.obj c')).hom_ext (hα c).vanishesOn (by
      have h₁ := (isSupportPart_supportι O U (G.obj c)).lift_comp (hα c).vanishesOn (α.app c)
      have h₂ := (isSupportPart_supportι O U (G.obj c')).lift_comp (hα c').vanishesOn (α.app c')
      have h₃ := (supportι O U).naturality (G.map f)
      change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
      refine (Category.assoc _ _ _).trans ((congrArg (F.map f ≫ ·) h₂).trans ?_)
      refine (α.naturality f).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact (congrArg (· ≫ G.map f) h₁.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) h₃.symm)))

end IsSupportPart

/-- The supported part commutes with inverse images. -/
def supportPullIso (f : X ⟶ Y) (W : Y.obj.left.Opens) :
    supportFunctor O W ⋙ O.pull f ≅ O.pull f ⋙ supportFunctor O (toSchemeHom f ⁻¹ᵁ W) :=
  IsSupportPart.natIso (F := supportFunctor O W ⋙ O.pull f) (G := O.pull f)
    (Functor.whiskerRight (supportι O W) (O.pull f) ≫ (Functor.leftUnitor _).hom)
    fun M => ((isSupportPart_supportι O W M).pull f).of_iso (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The supported part commutes with direct images. -/
def supportPushIso (f : X ⟶ Y) (W : Y.obj.left.Opens) :
    supportFunctor O (toSchemeHom f ⁻¹ᵁ W) ⋙ O.push f ≅ O.push f ⋙ supportFunctor O W :=
  IsSupportPart.natIso (F := supportFunctor O (toSchemeHom f ⁻¹ᵁ W) ⋙ O.push f) (G := O.push f)
    (Functor.whiskerRight (supportι O (toSchemeHom f ⁻¹ᵁ W)) (O.push f) ≫
      (Functor.leftUnitor _).hom)
    fun M => ((isSupportPart_supportι O (toSchemeHom f ⁻¹ᵁ W) M).push f).of_iso (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- If the inverse images at points detect zero, a map whose source vanishes on `U` and which is
inverted at the points outside `U` is the part supported off `U`. -/
theorem isSupportPart_of_detect
    (det : ∀ C : H X, (∀ x : point ⟶ X, IsZero ((O.pull x).obj C)) → IsZero C)
    {A N : H X} (a : A ⟶ N) (hA : O.vanishesOn X U A)
    (ha : ∀ x : point ⟶ X, pointImage x ∉ U → IsIso ((O.pull x).map a)) :
    IsSupportPart O U a := by
  have h := isSupportPart_supportι O U N
  let l := h.lift hA a
  have hl : l ≫ (supportι O U).app N = a := h.lift_comp hA a
  obtain ⟨C, b, c, hT⟩ := distinguished_cocone_triangle l
  have hC : IsZero C := det C fun x => by
    refine Triangle.isZero₃_of_isIso₁ _ ((O.pull x).map_distinguished _ hT) ?_
    by_cases hx : pointImage x ∈ U
    · obtain ⟨x', rfl⟩ := exists_lift_openInclusion _ hx
      have hz : ∀ M, O.vanishesOn X U M → IsZero ((O.pull (x' ≫ openInclusion X U)).obj M) :=
        fun M hM => ((O.pull x').map_isZero hM).of_iso
          ((O.pullComp x' (openInclusion X U)).some.app M).symm
      exact ⟨0, (hz _ hA).eq_of_src _ _, (hz _ h.vanishesOn).eq_of_src _ _⟩
    · have := h.isIso_pull_point x hx
      have : IsIso ((O.pull x).map l ≫ (O.pull x).map ((supportι O U).app N)) := by
        rw [← Functor.map_comp, hl]; exact ha x hx
      exact IsIso.of_isIso_comp_right ((O.pull x).map l) ((O.pull x).map ((supportι O U).app N))
  have : IsIso l := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC
  exact h.of_iso (asIso l) hl

section Holonomic

open DerivedGeometry _root_.DerivedGeometry ClassicalLanglands _root_.ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include I in
/-- **The points decide.** A map of holonomic complexes whose source vanishes on `U` and which
is inverted at the points outside `U` is the part supported off `U`. -/
theorem isSupportPart_of_points {X : SmoothVariety k} {U : X.obj.left.Opens} {A N : Hol.{w} X}
    (a : A ⟶ N) (hA : I.operations.vanishesOn X U A)
    (ha : ∀ x : point (k := k) ⟶ X, pointImage x ∉ U → IsIso ((P.holPull x).map a)) :
    IsSupportPart I.operations U a :=
  isSupportPart_of_detect I.operations (fun C h =>
    IsZero.of_full_of_faithful_of_isZero (holonomicComplexes X.obj).ι C
      (isZero_of_shriekPullback_at_points C.property fun x =>
        (holonomicComplexes (point (k := k)).obj).ι.map_isZero
          (X := (I.operations.pull x).obj C) (h x))) a hA ha

end Holonomic

end SatakePackage.LanglandsSatake

end
