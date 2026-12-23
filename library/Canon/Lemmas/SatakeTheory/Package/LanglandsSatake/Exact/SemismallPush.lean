import Canon.Lemmas.LanglandsSatake.Exact.DualityDegree
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.CostalkBound

/-!
# Push-forwards along stratified semismall maps

Let `f : X ⟶ Y` be a map of smooth varieties, `Y` covered by finitely many sets `S a` of dimension
at most `δ a`, and let the fibre over a point of `S a` meet sets `T a i` in dimension at most
`d a i`, a holonomic complex `K` having costalks in degrees `≥ c a i` there and none elsewhere.
If `δ a + 2 d a i ≤ c a i` then `f_* K` is in degrees `≥ 0`: base change makes its costalk the de
Rham cohomology of the fibre.  If `f_!` and `f_*` agree at `K` and the dual of `K` has the same
bounds, `f_* K` is in degree zero.

## Main results

* `LanglandsSatake.SemismallPush.isGE_pull_push`: the costalks of the push-forward.
* `LanglandsSatake.SemismallPush.isGE_push`: the lower bound.
* `LanglandsSatake.SemismallPush.isLE_push_of_isGE_push_dual`: the upper bound by duality.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry Opposite

open ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake.SemismallPush

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X Y : SmoothVariety k}

omit [CharZero k] [IsAlgClosed k] in
/-- Lower bounds on degrees pass along isomorphisms of holonomic complexes. -/
theorem isGE_obj_of_iso {Z : SmoothVariety k} {A B : Hol.{w} Z} (e : A ≅ B) {n : ℤ}
    (h : A.obj.IsGE n) : B.obj.IsGE n :=
  @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
    ((holonomicComplexes Z.obj).ι.mapIso e) n h

omit [CharZero k] [IsAlgClosed k] in
/-- Upper bounds on degrees pass along isomorphisms of holonomic complexes. -/
theorem isLE_obj_of_iso {Z : SmoothVariety k} {A B : Hol.{w} Z} (e : A ≅ B) {n : ℤ}
    (h : A.obj.IsLE n) : B.obj.IsLE n :=
  @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
    ((holonomicComplexes Z.obj).ι.mapIso e) n h

omit [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A point of the fibre over `y` maps to a point over `y`. -/
theorem comp_pullbackFst_comp (f : X ⟶ Y) [Smooth (toSchemeHom f)] (y : point ⟶ Y)
    (z : point ⟶ pullbackVariety f y) : (z ≫ pullbackFst f y) ≫ f = y := by
  have h : z ≫ pullbackSnd f y = 𝟙 point := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    exact (Category.comp_id _).symm.trans (Over.w (z ≫ pullbackSnd f y).hom)
  rw [Category.assoc, pullback_condition, ← Category.assoc, h, Category.id_comp]

omit [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The closure of the part of a fibre over a set has at most the dimension of the closure of the
intersection of the set with the fibre. -/
theorem topologicalKrullDim_closure_preimage_le (f : X ⟶ Y) [Smooth (toSchemeHom f)]
    (y : point ⟶ Y) (T : Set X.obj.left) :
    topologicalKrullDim ↥(closure (toSchemeHom (pullbackFst f y) ⁻¹' T)) ≤
      topologicalKrullDim ↥(closure (T ∩ toSchemeHom f ⁻¹' {pointImage y})) := by
  let φ := toSchemeHom (pullbackFst f y)
  let ψ := toSchemeHom (pullbackSnd f y)
  have hmaps : Set.MapsTo φ (φ ⁻¹' T) (T ∩ toSchemeHom f ⁻¹' {pointImage y}) := fun z hz => by
    refine ⟨hz, ?_⟩
    show (φ ≫ toSchemeHom f) z = toSchemeHom y default
    rw [(isPullback_pullbackVariety f y).w]
    exact congrArg (toSchemeHom y) (Subsingleton.elim (ψ z) default)
  exact (((Scheme.Hom.isClosedEmbedding φ).isInducing.comp
    Topology.IsInducing.subtypeVal).codRestrict
      (fun z => hmaps.closure φ.continuous z.2)).topologicalKrullDim_le

include I in
/-- **The costalks of a push-forward.** The costalk at `y` of `f_* K` is the de Rham cohomology of
the fibre. -/
theorem isGE_pull_push (f : X ⟶ Y) [Smooth (toSchemeHom f)] (y : point ⟶ Y) (K : Hol.{w} X)
    {ι : Type*} [Finite ι] (T : ι → Set X.obj.left) (d : ι → ℕ) (c : ι → ℤ)
    (hd : ∀ i, topologicalKrullDim ↥(closure (T i ∩ toSchemeHom f ⁻¹' {pointImage y})) ≤ d i)
    (hK : ∀ x : point ⟶ X, x ≫ f = y → IsZero ((P.holPull x).obj K) ∨
      ∃ i, pointImage x ∈ T i ∧ ((P.holPull x).obj K).obj.IsGE (c i))
    {m : ℤ} (hm : ∀ i, m ≤ c i - 2 * d i) :
    ((P.holPull y).obj ((P.holPush f).obj K)).obj.IsGE m := by
  let φ := pullbackFst f y
  let ψ := pullbackSnd f y
  obtain ⟨e⟩ := I.operations.baseChange φ ψ f y (isPullback_pullbackVariety f y)
  have hψ : ψ = toPoint _ := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    exact (Category.comp_id _).symm.trans (Over.w ψ.hom)
  suffices ((P.holPush ψ).obj ((P.holPull φ).obj K)).obj.IsGE m from
    isGE_obj_of_iso (e.app K).symm this
  rw [hψ]
  refine isGE_push_point_of_costalk P I _ (fun i => toSchemeHom φ ⁻¹' T i) d c
    (fun i => (topologicalKrullDim_closure_preimage_le f y (T i)).trans (hd i)) (fun z => ?_) m hm
  obtain ⟨a⟩ := (P.nonempty_holPullComp z φ).map fun a => a.app K
  rcases hK (z ≫ φ) (comp_pullbackFst_comp f y z) with h | ⟨i, hi, h⟩
  · exact Or.inl ((holonomicComplexes (point (k := k)).obj).ι.map_isZero (h.of_iso a))
  · exact Or.inr ⟨i, hi, isGE_obj_of_iso a.symm h⟩

include I in
/-- **A stratified semismall push-forward is in degrees at least zero.** Over the stratum `S a`
of dimension at most `δ a` the support of `K` meets each fibre in parts `T a i` of dimension at
most `d a i` with costalks in degrees `≥ c a i`, where `δ a + 2 d a i ≤ c a i`. -/
theorem isGE_push (f : X ⟶ Y) [Smooth (toSchemeHom f)] (K : Hol.{w} X)
    {α : Type*} [Finite α] (S : α → Set Y.obj.left) (δ : α → ℕ)
    (hS : ∀ a, topologicalKrullDim ↥(closure (S a)) ≤ δ a)
    (hout : ∀ x : point ⟶ X, (∀ a, pointImage (x ≫ f) ∉ S a) → IsZero ((P.holPull x).obj K))
    {ι : α → Type*} [∀ a, Finite (ι a)] (T : ∀ a, ι a → Set X.obj.left) (d : ∀ a, ι a → ℕ)
    (c : ∀ a, ι a → ℤ)
    (hd : ∀ a i (y : point ⟶ Y), pointImage y ∈ S a →
      topologicalKrullDim ↥(closure (T a i ∩ toSchemeHom f ⁻¹' {pointImage y})) ≤ d a i)
    (hK : ∀ a (x : point ⟶ X), pointImage (x ≫ f) ∈ S a → IsZero ((P.holPull x).obj K) ∨
      ∃ i, pointImage x ∈ T a i ∧ ((P.holPull x).obj K).obj.IsGE (c a i))
    (hsemi : ∀ a i, (δ a : ℤ) + 2 * d a i ≤ c a i) :
    ((P.holPush f).obj K).obj.IsGE 0 := by
  refine isGE_of_costalk P I _ S δ (fun a => (δ a : ℤ)) hS (fun y => ?_) 0
    fun a => (sub_self _).ge
  by_cases hy : ∃ a, pointImage y ∈ S a
  · obtain ⟨a, ha⟩ := hy
    exact Or.inr ⟨a, ha, isGE_pull_push I f y K (T a) (d a) (c a) (fun i => hd a i y ha)
      (fun x hx => hK a x (by rwa [hx])) fun i => by have := hsemi a i; omega⟩
  · have hz (m : ℤ) : ((P.holPull y).obj ((P.holPush f).obj K)).obj.IsGE m :=
      isGE_pull_push I f y K (fun i : PEmpty.{1} => i.elim) (fun i => i.elim) (fun i => i.elim)
        (fun i => i.elim) (fun x hx => Or.inl (hout x fun a ha => hy ⟨a, by rwa [hx] at ha⟩))
        fun i => i.elim
    obtain ⟨b, hb⟩ := ((P.holPull y).obj ((P.holPush f).obj K)).property.1.2
    have := hz (b + 1)
    exact Or.inl (DerivedCategory.TStructure.t.isZero
      ((P.holPull y).obj ((P.holPush f).obj K)).obj b (b + 1) (by omega))

omit [IsAlgClosed k] in
/-- **The upper bound by duality.** When `f_!` and `f_*` agree at `K`, a push-forward of the dual
in degrees `≥ 0` puts that of `K` in degrees `≤ 0`. -/
theorem isLE_push_of_isGE_push_dual (P : HolonomicPreservation.{w} k) (f : X ⟶ Y) (K : Hol.{w} X)
    (e : (P.holBang f).obj K ≅ (P.holPush f).obj K)
    (h : ((P.holPush f).obj ((P.holDual X).obj (op K))).obj.IsGE 0) :
    ((P.holPush f).obj K).obj.IsLE 0 := by
  let L := (P.holPush f).obj ((P.holDual X).obj (op K))
  have : ((duality Y.obj).obj (op L.obj)).IsLE (-0) :=
    isLE_duality_of_isGE Y.obj L.obj L.property 0
  rw [neg_zero] at this
  exact isLE_obj_of_iso e this

end SatakePackage.LanglandsSatake.SemismallPush
