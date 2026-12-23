import Canon.Lemmas.LanglandsSpectral.HK.HeckeModification
import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseExtension
import Canon.MainEquivalence.PartialBundles

/-!
# Bundles that agree on a part of a curve as modifications

Let a part of the product of a curve with an affine scheme be the complement of the graphs of some
points. An isomorphism of two bundles on this part makes the first one a modification of the second
at the points, and each modification comes from one.

## Main definitions

* `SatakeTheory.MainEquivalence.IsOffPoints`: the part is the complement of the graphs.
* `SatakeTheory.MainEquivalence.partModification`: the modification of an isomorphism on the part.

## Main results

* `SatakeTheory.MainEquivalence.isPush_partModification_iff`: the inverse images of the modifications.
* `SatakeTheory.MainEquivalence.exists_partModification_eq`: each modification comes from the part.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open Modification (IsPush)

namespace SatakeTheory.MainEquivalence

/-- Commutative squares do not change along equalities of categories. -/
private theorem comp_eq_comp_of_category_heq.{v, w} {C C' : Type w} {c : Category.{v} C}
    {c' : Category.{v} C'} {A B D E : C} {A' B' D' E' : C'} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ E}
    {i : E ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'} {h' : A' ⟶ E'} {i' : E' ⟶ D'}
    (s : f' ≫ g' = h' ≫ i') (hC : C = C') (hc : HEq c c') (hA : HEq A A') (hB : HEq B B')
    (hD : HEq D D') (hE : HEq E E') (hf : HEq f f') (hg : HEq g g') (hh : HEq h h')
    (hi : HEq i i') : f ≫ g = h ≫ i := by
  subst hC
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hi
  exact s

section Off

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y₀ U U' U₀ C C' : Over B}
  {P : SchemeTorsor G Y₀} {T : SchemeTorsor G Y} {T' : SchemeTorsor G Y'} {j : U ⟶ Y} {j' : U' ⟶ Y'}
  {j₀ : U₀ ⟶ Y₀} {m : U ⟶ U₀} {m' : U' ⟶ U₀} {i : C ⟶ Y} {i' : C' ⟶ Y'} {o : C ⟶ Y₀}
  {o' : C' ⟶ Y₀} {e : C ⟶ U} {e' : C' ⟶ U'} (α : MapOver m (T.pullback j) (P.pullback j₀))
  (α' : MapOver m' (T'.pullback j') (P.pullback j₀)) (ho : (e ≫ m) ≫ j₀ = o)
  (ho' : (e' ≫ m') ≫ j₀ = o') (he : e ≫ j = i) (he' : e' ≫ j' = i')

/-- The restriction of `P` maps to that of a torsor that is isomorphic to `P` on a part. -/
def partLift : MapOver e (P.pullback o) (T.pullback j) :=
  α.lift ((MapOver.ofPullback P j₀).lift (.ofPullback P o) (e ≫ m) ho) e rfl

theorem partLift_hom :
    (partLift α ho).hom ≫ α.hom ≫ P.pullbackFst j₀ = P.pullbackFst o := by
  have h : (partLift α ho).hom ≫ α.hom =
      ((MapOver.ofPullback P j₀).lift (.ofPullback P o) (e ≫ m) ho).hom :=
    MapOver.lift_hom_fst _ _ _ rfl
  rw [reassoc_of% h]
  exact MapOver.lift_hom_fst _ _ _ ho

/-- The map from the restriction of `P` to a torsor that is isomorphic to `P` on a part. -/
def partOff : MapOver i (P.pullback o) T :=
  (partLift α ho).compOver (.ofPullback T j) he

variable {α α'}

/-- Maps of torsors respect the maps from the restrictions of `P` if they respect the isomorphisms
on the parts. -/
theorem partOff_comp_iff [IsIso e'] {a : Y' ⟶ Y} (s : MapOver a T' T) {c : U' ⟶ U}
    (w : c ≫ j = j' ≫ a) {d : C' ⟶ C} (μ : MapOver d (P.pullback o') (P.pullback o))
    (hμ : μ.hom ≫ P.pullbackFst o = P.pullbackFst o') (hd : e' ≫ c = d ≫ e) (hm : c ≫ m = m') :
    (partOff α' ho' he').hom ≫ s.hom = μ.hom ≫ (partOff α ho he).hom ↔
      (s.restrict c w).hom ≫ α.hom = α'.hom := by
  have h₀ : ((partLift α' ho').hom ≫ (s.restrict c w).hom) ≫ (T.pullback j).proj =
      (μ.hom ≫ (partLift α ho).hom) ≫ (T.pullback j).proj := by
    rw [Category.assoc, Category.assoc, (s.restrict c w).isPullback.w, (partLift α ho).isPullback.w,
      reassoc_of% (partLift α' ho').isPullback.w, reassoc_of% μ.isPullback.w, hd]
  have h₁ : (μ.hom ≫ (partLift α ho).hom) ≫ α.hom = (partLift α' ho').hom ≫ α'.hom := by
    refine (P.isPullback_pullbackFst j₀).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, partLift_hom, Category.assoc, partLift_hom, hμ]
    · rw [Category.assoc, Category.assoc, Category.assoc, α.isPullback.w, α'.isPullback.w,
        reassoc_of% (partLift α ho).isPullback.w, reassoc_of% (partLift α' ho').isPullback.w,
        reassoc_of% μ.isPullback.w, ← hm, reassoc_of% hd]
  have h₂ : (partOff α' ho' he').hom ≫ s.hom =
      ((partLift α' ho').hom ≫ (s.restrict c w).hom) ≫ T.pullbackFst j := by
    rw [Category.assoc, MapOver.restrict_hom_fst]
    exact Category.assoc _ _ _
  have h₃ : μ.hom ≫ (partOff α ho he).hom = (μ.hom ≫ (partLift α ho).hom) ≫ T.pullbackFst j :=
    (Category.assoc _ _ _).symm
  rw [h₂, h₃]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : IsIso (partLift α' ho').hom :=
      IsPullback.isIso_fst_of_isIso (partLift α' ho').isPullback inferInstance
    rw [← cancel_epi (partLift α' ho').hom, ← h₁, ← Category.assoc,
      (T.isPullback_pullbackFst j).hom_ext h h₀]
  · rw [α.isPullback.hom_ext (by rw [h₁, Category.assoc, h]) h₀]

/-- Each map from the restriction of `P` comes from an isomorphism on the part. -/
theorem exists_partOff_eq [IsIso e] (E : MapOver i (P.pullback o) T) :
    ∃ α : MapOver m (T.pullback j) (P.pullback j₀), partOff α ho he = E := by
  let r := E.lift (.ofPullback T j) (inv e) (by rw [← he, IsIso.inv_hom_id_assoc])
  let n := (MapOver.ofPullback P j₀).lift (.ofPullback P o) (e ≫ m) ho
  let α : MapOver m (T.pullback j) (P.pullback j₀) := r.compOver n (IsIso.inv_hom_id_assoc e m)
  have hr : r.hom ≫ E.hom = T.pullbackFst j := MapOver.lift_hom_fst _ _ _ _
  have h : (partLift α ho).hom ≫ r.hom = 𝟙 _ := by
    refine n.isPullback.hom_ext ?_ ?_
    · rw [Category.id_comp, Category.assoc]
      exact MapOver.lift_hom_fst _ _ _ rfl
    · rw [Category.assoc, r.isPullback.w, reassoc_of% (partLift α ho).isPullback.w,
        IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  refine ⟨α, MapOver.ext ?_⟩
  change (partLift α ho).hom ≫ T.pullbackFst j = _
  rw [← hr, reassoc_of% h]

end Off

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Part

variable {k : Type u} [Field k] {X U G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {S : CommAlgCat.{u} k} {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {I : Type u} [Fintype I]

variable (p v) in
/-- The part of the curve over an algebra `A` is the complement of the graphs of points. -/
def IsComplement {A : CommAlgCat.{u} k} (h : S ⟶ A) (x : I → ((algSpec (.of k)).obj (op A) ⟶ X)) :
    Prop :=
  ∃ e : graphsComplement x ⟶ familyPullback p h,
    IsIso e ∧ e ≫ familyPullbackToCurve v h = graphsComplementι x

variable (p v) in
/-- The part is the complement of the graphs of points, also after all base changes. -/
def IsOffPoints {R : CommAlgCat.{u} k} (f : S ⟶ R) (x : I → ((algSpec (.of k)).obj (op R) ⟶ X)) :
    Prop :=
  ∀ ⦃A : CommAlgCat.{u} k⦄ (g : R ⟶ A), IsComplement p v (f ≫ g) (paramTuple x g.hom)

/-- Base changes of points whose complement is the part. -/
theorem IsOffPoints.comp {R R' : CommAlgCat.{u} k} {f : S ⟶ R}
    {x : I → ((algSpec (.of k)).obj (op R) ⟶ X)} (hx : IsOffPoints p v f x) (g : R ⟶ R') :
    IsOffPoints p v (f ≫ g) (paramTuple x g.hom) := fun _ g' => by
  have h : paramTuple (paramTuple x g.hom) g'.hom = paramTuple x (g ≫ g').hom :=
    funext fun i => (paramTuple_comp rfl i).symm
  rw [h, Category.assoc]
  exact hx _

variable {b E E' : BunPoint X G} {x : I → ((algSpec (.of k)).obj (op b.algebra) ⟶ X)}
  {f : S ⟶ b.algebra} {h : S ⟶ E.algebra} {h' : S ⟶ E'.algebra}

/-- The part over an algebra is a part of the curve. -/
theorem IsComplement.mono {A : CommAlgCat.{u} k} {h : S ⟶ A}
    {x : I → ((algSpec (.of k)).obj (op A) ⟶ X)} (hx : IsComplement p v h x) :
    Mono (familyPullbackToCurve (p := p) v h) := by
  obtain ⟨e, he, he'⟩ := hx
  rw [← (IsIso.inv_comp_eq e).2 he'.symm]
  exact mono_comp _ _

/-- The part over an algebra and the complement over the parameters. -/
theorem comp_offToBase {A : CommAlgCat.{u} k} {g : b.algebra ⟶ A} {h : S ⟶ A} (hg : f ≫ g = h)
    {e : graphsComplement (paramTuple x g.hom) ⟶ familyPullback p h}
    (he : e ≫ familyPullbackToCurve v h = graphsComplementι _) :
    (e ≫ familyPullbackMap p g hg) ≫ familyPullbackToCurve v f = offToBase x g.hom :=
  (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (familyPullbackMap_toCurve v g hg)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he)))

variable (hx : IsOffPoints p v f x)
  (α : PartialBundle.restriction (p := p) v b f ⟶ PartialBundle.restriction v E h)

include hx in
theorem IsOffPoints.isComplement : IsComplement p v h (paramTuple x α.map.hom) :=
  have e : f ≫ α.map = h := α.base_map
  (congrArg (IsComplement p v · (paramTuple x α.map.hom)) e).mp (hx α.map)

/-- **The modification of an isomorphism on the part.** -/
def partModification : Modification E.algebra x b.torsor where
  map := α.map.hom
  source := E.torsor
  off := partOff α.torsor (comp_offToBase α.base_map (hx.isComplement α).choose_spec.2)
    (hx.isComplement α).choose_spec.2

/-- **Each modification** comes from an isomorphism on the part. -/
theorem exists_partModification_eq {A : CommAlgCat.{u} k} (M : Modification A x b.torsor) :
    ∃ α : PartialBundle.restriction (p := p) v b f ⟶
      PartialBundle.restriction v ⟨A, M.source⟩ (f ≫ CommAlgCat.ofHom M.map),
      partModification hx α = M := by
  obtain ⟨g, T, o⟩ := M
  have he := (hx (CommAlgCat.ofHom g)).choose_spec
  have := he.1
  obtain ⟨α, hα⟩ := exists_partOff_eq
    (comp_offToBase (f := f) (g := CommAlgCat.ofHom g) rfl he.2) he.2 o
  exact ⟨⟨CommAlgCat.ofHom g, rfl, α⟩, congrArg (Modification.mk g T) hα⟩

variable {α} {α' : PartialBundle.restriction (p := p) v b f ⟶ PartialBundle.restriction v E' h'}
  [IsSeparated X.hom]

theorem partModification_off_comp_iff {γ : E.algebra ⟶ E'.algebra} (hγ : h ≫ γ = h')
    (hg : γ.hom.comp (partModification hx α).map = (partModification hx α').map)
    (m : MapOver (X ◁ (algSpec (.of k)).map γ.op) E'.torsor E.torsor) :
    (partModification hx α').off.hom ≫ m.hom =
        (offMap x b.torsor hg).hom ≫ (partModification hx α).off.hom ↔
      (PartialBundle.restrictionMap v (⟨γ, m⟩ : BunPoint.Hom E E') hγ).torsor.hom ≫
        α.torsor.hom = α'.torsor.hom := by
  have hα := (hx.isComplement α).choose_spec
  have hα' := (hx.isComplement α').choose_spec
  have := hα'.1
  have := (hx.isComplement α).mono
  have w : (hx.isComplement α').choose ≫ familyPullbackMap p γ hγ =
      complementMap x hg ≫ (hx.isComplement α).choose := by
    refine (cancel_mono (familyPullbackToCurve v h)).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (familyPullbackMap_toCurve v γ hγ)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hα'.2).trans ?_)))
    exact (complementMap_ι x hg).symm.trans ((congrArg (_ ≫ ·) hα.2.symm).trans
      (Category.assoc _ _ _).symm)
  have key := partOff_comp_iff (α := α.torsor) (α' := α'.torsor)
    (comp_offToBase α.base_map hα.2) (comp_offToBase α'.base_map hα'.2)
    hα.2 hα'.2 m (familyPullbackMap_toCurve v γ hγ) (offMap x b.torsor hg) (offMap_hom_fst hg) w
    (familyPullbackMap_comp p _ _ _ (CommAlgCat.hom_ext hg))
  exact ⟨fun h => comp_eq_of_heq (key.1 (comp_eq_comp_of_heq h rfl rfl rfl rfl .rfl .rfl .rfl .rfl))
    rfl rfl rfl .rfl .rfl .rfl, fun h => comp_eq_comp_of_heq (key.2 (comp_eq_of_heq h rfl rfl rfl
      .rfl .rfl .rfl)) rfl rfl rfl rfl .rfl .rfl .rfl .rfl⟩

/-- Inverse images of modifications respect the maps of algebras. -/
theorem comp_eq_of_isPush {γ : E.algebra ⟶ E'.algebra}
    (hγ : IsPush γ.hom (partModification hx α) (partModification hx α')) : h ≫ γ = h' := by
  have h₁ : f ≫ α.map = h := α.base_map
  have h₂ : f ≫ α'.map = h' := α'.base_map
  have h₃ : α.map ≫ γ = α'.map := CommAlgCat.hom_ext hγ.1
  rw [← h₁, ← h₂, ← h₃, Category.assoc]

/-- **Maps of bundles that respect the isomorphisms on the part** are inverse images of
modifications. -/
theorem isPush_partModification_iff {γ : E.algebra ⟶ E'.algebra} (hγ : h ≫ γ = h') :
    IsPush γ.hom (partModification hx α) (partModification hx α') ↔
      ∃ m : MapOver (X ◁ (algSpec (.of k)).map γ.op) E'.torsor E.torsor,
        α ≫ PartialBundle.restrictionMap v (⟨γ, m⟩ : BunPoint.Hom E E') hγ = α' := by
  refine ⟨fun ⟨hg, m, hm⟩ => ⟨m, PartialBundle.Hom.ext (CommAlgCat.hom_ext hg)
    ((PartialBundle.comp_torsor_hom _ _).trans ((partModification_off_comp_iff hx hγ hg m).1
      (comp_eq_comp_of_category_heq hm rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl)))⟩,
    fun ⟨m, hm⟩ => ?_⟩
  have hg : γ.hom.comp (partModification hx α).map = (partModification hx α').map :=
    congrArg (fun z => z.map.hom) hm
  exact ⟨hg, m, comp_eq_comp_of_category_heq ((partModification_off_comp_iff hx hγ hg m).2
    ((PartialBundle.comp_torsor_hom _ _).symm.trans (congrArg (fun z => z.torsor.hom) hm)))
      rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl .rfl⟩

end Part

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S : CommAlgCat.{u} k} {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}
  {I : Type u} [Fintype I] {b E E' : BunPoint X (hopfGroup k H)}
  {x : I → ((algSpec (.of k)).obj (op b.algebra) ⟶ X)}
  {f : S ⟶ b.algebra} (hx : IsOffPoints p v f x) {h : S ⟶ E.algebra} {h' : S ⟶ E'.algebra}
  {α : PartialBundle.restriction (p := p) v b f ⟶ PartialBundle.restriction v E h}

include hx in
/-- Maps of bundles are determined by their restrictions to the part. -/
theorem eq_of_comp_restrictionMap_eq {m n : E ⟶ E'} (hm : m.map = n.map) (h₁ : h ≫ m.map = h')
    (h₂ : h ≫ n.map = h')
    (e : α ≫ PartialBundle.restrictionMap v m h₁ = α ≫ PartialBundle.restrictionMap v n h₂) :
    m = n := by
  obtain ⟨γ, m⟩ := m
  obtain ⟨γ', n⟩ := n
  obtain rfl : γ = γ' := hm
  let α' := α ≫ PartialBundle.restrictionMap v (⟨γ, n⟩ : BunPoint.Hom E E') h₂
  have h₃ := (partModification_off_comp_iff hx (α := α) (α' := α') h₁ rfl m).2
    ((PartialBundle.comp_torsor_hom _ _).symm.trans (congrArg (fun z => z.torsor.hom) e))
  have h₄ := (partModification_off_comp_iff hx (α := α) (α' := α') h₁ rfl n).2
    (PartialBundle.comp_torsor_hom _ _).symm
  exact congrArg (BunPoint.Hom.mk γ) (LanglandsSpectral.mapOver_eq_of_hasGlueCharts
    (hasGlueCharts_discι _) (partModification hx α').off (h₃.trans h₄.symm))

end Curve

end SatakeTheory.MainEquivalence

end
