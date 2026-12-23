import Canon.Lemmas.LanglandsSatake.Fibre.FamilyConstant
import Canon.Lemmas.LanglandsSatake.Fibre.PointwiseSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLocalForm

/-!
# Charts of a family of twisted products

Let `π : O ⟶ T` be the pairing of a family over `S`, `p : T ⟶ B` the projection to the first
ambient and the parameter, `c : B₀ ⟶ B` the closed immersion of the smaller ambient and the
parameter and `l : B₀ ⟶ V` its projection to that ambient.  An open `U` of `V` gives the open
`familyOpen p c l U` of `T`, the complement of what lies over `c (l⁻¹ Uᶜ)`.  A chart over `U` is the
geometry of the local form over this open, its target being a product with `S` compatible with
`c`.  Charts over a finite cover of the support make the push to `S` of the direct image constant.

## Main definitions

* `LanglandsSatake.familyOpen`
* `LanglandsSatake.FamilyChart`

## Main results

* `LanglandsSatake.FamilyChart.preimage_familyOpen`: traces of the cover are products.
* `LanglandsSatake.FamilyChart.nonempty_restrict_iso`: the local form.
* `LanglandsSatake.constant_push_of_familyCharts`: constancy.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] {X₀ X₁ Y O T S B B₀ V : SmoothVariety k}
  (pr : X₁ ⟶ X₀) (e : X₁ ⟶ Y) (q : O ⟶ Y) (D : O.obj.left.Opens) (off : X₀.obj.left.Opens)
  (π : O ⟶ T) (base : T ⟶ S) (p : T ⟶ B) (c : B₀ ⟶ B) [IsClosedImmersion (toSchemeHom c)]
  (l : B₀ ⟶ V)

/-- The open of `T` away from what lies over `c (l⁻¹ Uᶜ)`. -/
def familyOpen (U : V.obj.left.Opens) : T.obj.left.Opens :=
  ⟨(toSchemeHom p ⁻¹' (toSchemeHom c '' (toSchemeHom l ⁻¹' (U : Set V.obj.left)ᶜ)))ᶜ,
    ((((toSchemeHom c).isClosedEmbedding.isClosedMap _
      (U.2.isClosed_compl.preimage (toSchemeHom l).continuous))).preimage
        (toSchemeHom p).continuous).isOpen_compl⟩

theorem mem_familyOpen {U : V.obj.left.Opens} {t : T.obj.left} :
    t ∈ familyOpen p c l U ↔
      ∀ b, toSchemeHom c b = toSchemeHom p t → toSchemeHom l b ∈ U := by
  refine ⟨fun h b hb => by_contra fun hU => h ⟨b, hU, hb⟩, fun h => ?_⟩
  rintro ⟨b, hU, hb⟩
  exact hU (h b hb)

/-- A chart of a family over an open `U`: the geometry of the local form over `familyOpen U`,
with a target which is a product with the base. -/
structure FamilyChart (U : V.obj.left.Opens) where
  /-- The source of the chart. -/
  source : SmoothVariety k
  /-- The source without the parameter. -/
  source' : SmoothVariety k
  /-- The target of the chart. -/
  target : SmoothVariety k
  /-- The target without the parameter. -/
  target' : SmoothVariety k
  /-- The chart. -/
  γ : source ⟶ restrictOpen O (toSchemeHom π ⁻¹ᵁ familyOpen p c l U)
  isClosedImmersion_γ : IsClosedImmersion (toSchemeHom γ)
  /-- The lift of the chart. -/
  lift : source ⟶ X₁
  γ_comp : γ ≫ openInclusion O (toSchemeHom π ⁻¹ᵁ familyOpen p c l U) ≫ q = lift ≫ e
  /-- Forgetting the parameter. -/
  forget : source ⟶ source'
  /-- The point of the first variety. -/
  point₀ : source' ⟶ X₀
  lift_comp : lift ≫ pr = forget ≫ point₀
  mem_off : ∀ x : point (k := k) ⟶ source,
    pointImage (x ≫ γ ≫ openInclusion O (toSchemeHom π ⁻¹ᵁ familyOpen p c l U)) ∈ D →
      pointImage (x ≫ forget ≫ point₀) ∈ off
  /-- The automorphism of the source. -/
  τ : source ≅ source
  /-- The projection to the target. -/
  proj : source ⟶ target
  /-- The projection without the parameter. -/
  proj' : source' ⟶ target'
  /-- Forgetting the parameter on the target. -/
  forgetTarget : target ⟶ target'
  isPullback_forget : IsPullback (toSchemeHom forget) (toSchemeHom proj) (toSchemeHom proj')
    (toSchemeHom forgetTarget)
  /-- The target inside `T`. -/
  ι : target ⟶ restrictOpen T (familyOpen p c l U)
  γ_restrict : γ ≫ restrictHom π (familyOpen p c l U) _ le_rfl = τ.hom ≫ proj ≫ ι
  cover : ∀ o,
    o ∈ toSchemeHom (openInclusion O (toSchemeHom π ⁻¹ᵁ familyOpen p c l U)) ⁻¹ᵁ D ∨
      o ∈ Set.range (toSchemeHom γ)
  isPullback_base : IsPullback (toSchemeHom forgetTarget)
    (toSchemeHom (ι ≫ openInclusion T (familyOpen p c l U) ≫ base))
    (toSchemeHom (toPoint target')) (toSchemeHom (toPoint S))
  /-- The point of `B₀` under a point of the target. -/
  point₁ : target ⟶ B₀
  ι_comp : ι ≫ openInclusion T (familyOpen p c l U) ≫ p = point₁ ≫ c
  /-- The point of `V` under a point of the target. -/
  point₁' : target' ⟶ V
  point₁_comp : point₁ ≫ l = forgetTarget ≫ point₁'

variable {pr e q D off π base p c l} {U : V.obj.left.Opens}
  (F : FamilyChart pr e q D off π base p c l U)

/-- The opens of the cover meet a chart in products with the base. -/
theorem FamilyChart.preimage_familyOpen (U' : V.obj.left.Opens) :
    toSchemeHom (F.ι ≫ openInclusion T (familyOpen p c l U)) ⁻¹ᵁ familyOpen p c l U' =
      toSchemeHom F.forgetTarget ⁻¹ᵁ (toSchemeHom F.point₁' ⁻¹ᵁ U') := by
  ext t
  have h₁ : toSchemeHom p (toSchemeHom (F.ι ≫ openInclusion T (familyOpen p c l U)) t) =
      toSchemeHom c (toSchemeHom F.point₁ t) := by
    have h := congrArg (fun f => toSchemeHom f t) F.ι_comp
    exact h
  have h₂ : toSchemeHom l (toSchemeHom F.point₁ t) =
      toSchemeHom F.point₁' (toSchemeHom F.forgetTarget t) :=
    congrArg (fun f => toSchemeHom f t) F.point₁_comp
  change toSchemeHom (F.ι ≫ openInclusion T (familyOpen p c l U)) t ∈ familyOpen p c l U' ↔
    toSchemeHom F.point₁' (toSchemeHom F.forgetTarget t) ∈ U'
  rw [mem_familyOpen, h₁, ← h₂]
  exact ⟨fun h => h _ rfl, fun h b hb => (toSchemeHom c).isClosedEmbedding.injective hb ▸ h⟩

/-- A cover of `V` gives one of `T`. -/
theorem mem_familyOpen_or_exists {U₀ : V.obj.left.Opens}
    {κ : Type*} {U : κ → V.obj.left.Opens} (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i) (t : T.obj.left) :
    t ∈ familyOpen p c l U₀ ∨ ∃ i, t ∈ familyOpen p c l (U i) := by
  by_cases ht : t ∈ familyOpen p c l U₀
  · exact Or.inl ht
  · obtain ⟨b, hb, hb₀⟩ : ∃ b, toSchemeHom c b = toSchemeHom p t ∧ toSchemeHom l b ∉ U₀ := by
      simpa [mem_familyOpen] using ht
    obtain ⟨i, hi⟩ := (hcover (toSchemeHom l b)).resolve_left hb₀
    exact Or.inr ⟨i, (mem_familyOpen p c l).2 fun b' hb' =>
      (toSchemeHom c).isClosedEmbedding.injective (hb'.trans hb.symm) ▸ hi⟩

section Operations

universe v w'

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w'} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O' : Operations H)

/-- Local forms on charts over a cover of the support make the direct image constant. -/
theorem constant_push_of_familyChart_forms [(O'.pull (toPoint S)).Full]
    {U₀ : V.obj.left.Opens} {M : H T} (hM : O'.vanishesOn T (familyOpen p c l U₀) M)
    {κ : Type*} [Finite κ] {U : κ → V.obj.left.Opens} (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, FamilyChart pr e q D off π base p c l (U i)) (Z : ∀ i, H (F i).target')
    (he : ∀ i, Nonempty ((O'.pull (openInclusion T (familyOpen p c l (U i)))).obj M ≅
      (O'.push (F i).ι).obj ((O'.pull (F i).forgetTarget).obj (Z i)))) :
    constantObjects O' S ((O'.push base).obj M) := by
  refine constant_push_of_charts O' base (familyOpen p c l U₀) hM
    (fun i => familyOpen p c l (U i)) (fun i => (F i).ι) (fun i => (F i).forgetTarget) Z
    (fun i => (F i).isPullback_base) he (fun i U' hU' => ?_) (mem_familyOpen_or_exists hcover)
  rcases hU' with rfl | ⟨i', rfl⟩
  · exact ⟨_, (F i).preimage_familyOpen U₀⟩
  · exact ⟨_, (F i).preimage_familyOpen (U i')⟩

end Operations

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  [IsClosedImmersion (toSchemeHom e)]
  {X : Hol.{w} X₀} (hX : I.operations.vanishesOn X₀ off X) {A : Hol.{w} O}
  (a : A ⟶ (P.holPull q).obj ((P.holPush e).obj ((P.holPull pr).obj X)))
  (hA : I.operations.vanishesOn O D A)
  (ha : ∀ x : point (k := k) ⟶ O, pointImage x ∉ D → IsIso ((P.holPull x).map a))

include I hX hA ha in
/-- **The local form on a chart.** -/
theorem FamilyChart.nonempty_restrict_iso
    (hτ : Nonempty ((P.holPull (F.τ.inv ≫ F.forget ≫ F.point₀)).obj X ≅
      (P.holPull (F.forget ≫ F.point₀)).obj X)) :
    Nonempty ((P.holPull (openInclusion T (familyOpen p c l U))).obj ((P.holPush π).obj A) ≅
      (P.holPush F.ι).obj ((P.holPull F.forgetTarget).obj
        ((P.holPush F.proj').obj ((P.holPull F.point₀).obj X)))) :=
  haveI := F.isClosedImmersion_γ
  nonempty_restrict_family_iso P I pr e q D π _ F.γ F.lift F.γ_comp F.forget F.point₀ F.lift_comp
    a hA ha (fun x hx => isZero_pull_of_vanishesOn I.operations hX _ (F.mem_off x hx))
    F.τ F.proj F.proj' F.forgetTarget F.isPullback_forget F.ι F.γ_restrict hτ F.cover

include I hX hA ha in
/-- **Charts over a cover of the support make the direct image to the base constant.** -/
theorem constant_push_of_familyCharts [(I.operations.pull (toPoint S)).Full] (U₀ : V.obj.left.Opens)
    (hsupp : ∀ o, toSchemeHom π o ∈ familyOpen p c l U₀ → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → V.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, FamilyChart pr e q D off π base p c l (U i))
    (hτ : ∀ i, Nonempty ((P.holPull ((F i).τ.inv ≫ (F i).forget ≫ (F i).point₀)).obj X ≅
      (P.holPull ((F i).forget ≫ (F i).point₀)).obj X)) :
    constantObjects I.operations S ((P.holPush base).obj ((P.holPush π).obj A)) := by
  exact constant_push_of_familyChart_forms I.operations
    (I.operations.vanishesOn_push π (I.operations.vanishesOn_mono (fun o => hsupp o) hA)) hcover F
    (fun i => (P.holPush (F i).proj').obj ((P.holPull (F i).point₀).obj X))
    fun i => (F i).nonempty_restrict_iso P I hX a hA ha (hτ i)

end SatakePackage.LanglandsSatake

end
