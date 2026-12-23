import Canon.Models.SatakeTheory.GroundLinear.ConstantSheaves
import Canon.SatakeTheory.ActionTuple.Sanity

/-!
# The part of a complex that an idempotent keeps

An idempotent `e` of a `k`-algebra `A` cuts out a complex of `k`-modules `e M` of each complex `M`
of left `A`-modules.  Over a field of characteristic zero this gives a linear functor from the
derived infinity-category of `A` to the sheaves on every prestack.

## Main results

* `SatakeTheory.exists_isGroundLinear_kept`
-/

universe u

open CategoryTheory DirectSum Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

namespace SatakeTheory

variable (k : Type u) [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The elements of a left `A`-module that an element `e` of `A` keeps, as a `k`-module. -/
def keptPart (e : A) : ModuleCat.{u} A ⥤ ModuleCat.{u} k where
  obj M :=
    letI := Module.compHom M (algebraMap k A)
    ModuleCat.of k
      ({ carrier := {m | e • m = m}
         add_mem' := fun {x y} hx hy => (smul_add e x y).trans (congrArg₂ (· + ·) hx hy)
         zero_mem' := smul_zero e
         smul_mem' := fun r m hm => by
          change e • algebraMap k A r • m = algebraMap k A r • m
          rw [smul_smul, ← Algebra.commutes, mul_smul, show e • m = m from hm] } : Submodule k M)
  map f :=
    ModuleCat.ofHom
      { toFun := fun m => ⟨f.hom m.1, (f.hom.map_smul e m.1).symm.trans (congrArg f.hom m.2)⟩
        map_add' := fun x y => Subtype.ext (f.hom.map_add x.1 y.1)
        map_smul' := fun r x => Subtype.ext (f.hom.map_smul (algebraMap k A r) x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance (e : A) : (keptPart k e).Additive where
  map_add := rfl

/-- The inclusion of the elements that `e` keeps. -/
noncomputable def keptPartInclusion (e : A) :
    keptPart k e ⟶ ModuleCat.restrictScalars (algebraMap k A) where
  app M := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (algebraMap k A)).obj M)
    { toFun := fun m => m.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The part `e M` of a complex `M` of left `A`-modules, as a complex of `k`-modules. -/
abbrev keptComplex (e : A) : ChainComplex (ModuleCat.{u} A) ℤ ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
  (keptPart k e).mapHomologicalComplex _

/-- Additive maps between the terms of complexes over two algebras that commute with the
differentials and with scalars in `k`, as a map of complexes of `k`-modules. -/
noncomputable def totalHomOfAdd {B : Type u} [Ring B] [Algebra k B]
    {K : ChainComplex (ModuleCat.{u} A) ℤ} {L : ChainComplex (ModuleCat.{u} B) ℤ}
    (f : ∀ n, K.X n →+ L.X n)
    (hsmul : ∀ n (r : k) x, f n (algebraMap k A r • x) = algebraMap k B r • f n x)
    (hd : ∀ n x, f (n - 1) (K.d n (n - 1) x) = L.d n (n - 1) (f n x)) : total k K ⟶ total k L :=
  have hterm : ∀ n x, DirectSum.map f (term K n x) = term L n (f n x) := DirectSum.map_of f
  dgModuleHom (DirectSum.map f)
    (fun r x => by
      change DirectSum.map f (algebraMap k A r • (show ⨁ n, K.X n from x)) =
        algebraMap k B r • (show ⨁ n, L.X n from DirectSum.map f x)
      induction x using total_induction with
      | h₀ => simp
      | h₂ y z hy hz => rw [smul_add, map_add, hy, hz, ← smul_add, map_add]
      | h₁ n y => rw [← map_smul, hterm, hterm, hsmul, map_smul])
    (by
      rintro n _ ⟨x, rfl⟩
      exact ⟨f n x, (hterm n x).symm⟩)
    (fun x => by
      change DirectSum.map f (totalDifferential K x) = totalDifferential L (DirectSum.map f x)
      induction x using total_induction with
      | h₀ => simp
      | h₂ y z hy hz => simp only [map_add, hy, hz]
      | h₁ n y => rw [totalDifferential_term, hterm, hterm, totalDifferential_term, hd])

variable {k}

lemma totalHomOfAdd_term {B : Type u} [Ring B] [Algebra k B]
    {K : ChainComplex (ModuleCat.{u} A) ℤ} {L : ChainComplex (ModuleCat.{u} B) ℤ}
    (f : ∀ n, K.X n →+ L.X n) (hsmul) (hd) (n : ℤ) (x : K.X n) :
    (totalHomOfAdd k f hsmul hd).toLinearMap (term K n x) = term L n (f n x) :=
  DirectSum.map_of f n x

/-- Maps out of the complex of `k`-modules beneath a complex of `A`-modules agree if they agree on
the terms. -/
theorem hom_ext_total {K : ChainComplex (ModuleCat.{u} A) ℤ} {N : DGModule (groundAlgebra k).obj}
    {f g : total k K ⟶ N}
    (h : ∀ n x, f.toLinearMap (term K n x) = g.toLinearMap (term K n x)) : f = g :=
  DGModule.hom_ext fun x => by
    induction x using total_induction with
    | h₀ => exact (map_zero f.toLinearMap).trans (map_zero g.toLinearMap).symm
    | h₂ y z hy hz => exact (map_add f.toLinearMap y z).trans ((congrArg₂ (· + ·) hy hz).trans
        (map_add g.toLinearMap y z).symm)
    | h₁ n y => exact h n y

section Complex

variable (e : A) (he : e * e = e) (K : ChainComplex (ModuleCat.{u} A) ℤ)

/-- The inclusion of the part that `e` keeps. -/
noncomputable def keptInclusion : total k ((keptComplex k e).obj K) ⟶ total k K :=
  totalHomOfAdd (K := (keptComplex k e).obj K) (L := K) k
    (fun _ => AddMonoidHom.mk' (fun x => x.1) fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => rfl

lemma keptInclusion_term (n : ℤ) (x : ((keptComplex k e).obj K).X n) :
    (keptInclusion e K).toLinearMap (term _ n x) = term K n x.1 :=
  totalHomOfAdd_term (K := (keptComplex k e).obj K) (L := K) _ _ _ n x

variable {e}
include he

/-- Multiplication by `e`, as a projection to the part that it keeps. -/
noncomputable def keptProjection : total k K ⟶ total k ((keptComplex k e).obj K) :=
  totalHomOfAdd (K := K) (L := (keptComplex k e).obj K) k
    (fun _ => AddMonoidHom.mk' (fun x => ⟨e • x, (mul_smul e e x).symm.trans
      (congrArg (· • x) he)⟩) fun x y => Subtype.ext (smul_add e x y))
    (fun _ r x => Subtype.ext ((mul_smul e (algebraMap k A r) x).symm.trans
      ((congrArg (· • x) (Algebra.commutes r e).symm).trans (mul_smul _ _ _))))
    fun n x => Subtype.ext ((K.d n (n - 1)).hom.map_smul e x).symm

lemma keptProjection_term (n : ℤ) (x : K.X n) :
    (keptProjection he K).toLinearMap (term K n x) = term ((keptComplex k e).obj K) n
      ⟨e • x, (mul_smul e e x).symm.trans (congrArg (· • x) he)⟩ :=
  totalHomOfAdd_term (K := K) (L := (keptComplex k e).obj K) _ _ _ n x

theorem keptInclusion_comp_keptProjection :
    keptInclusion (k := k) e K ≫ keptProjection he K = 𝟙 _ :=
  hom_ext_total fun n x => (congrArg (keptProjection he K).toLinearMap
    (keptInclusion_term e K n x)).trans ((keptProjection_term he K n x.1).trans
      (congrArg (term ((keptComplex k e).obj K) n) (Subtype.ext x.2)))

theorem keptProjection_comp_keptInclusion :
    keptProjection (k := k) he K ≫ keptInclusion e K = totalScale e K :=
  hom_ext_total fun n x => (congrArg (keptInclusion e K).toLinearMap
    (keptProjection_term he K n x)).trans ((keptInclusion_term e K n _).trans
      ((term K n).map_smul e x))

end Complex

section Tuples

variable (e : A)

/-- The inclusion of the part of a member of a tuple that `e` keeps.  Complexes of `k`-modules stay
as they are. -/
noncomputable def entryInclusion (x : ActionEntry k A) :
    ActionEntry.toDGModule (k := k) (x.map id (keptComplex k e).obj) ⟶ x.toDGModule :=
  match x with
  | .inl V => 𝟙 V.toDGModule
  | .inr K => keptInclusion e K

variable {e} (he : e * e = e)
include he

/-- The projection of a member of a tuple to the part that `e` keeps. -/
noncomputable def entryProjection (x : ActionEntry k A) :
    x.toDGModule ⟶ ActionEntry.toDGModule (k := k) (x.map id (keptComplex k e).obj) :=
  match x with
  | .inl V => 𝟙 V.toDGModule
  | .inr K => keptProjection he K

theorem entryInclusion_comp_entryProjection (x : ActionEntry k A) :
    entryInclusion e x ≫ entryProjection he x = 𝟙 _ :=
  match x with
  | .inl V => Category.comp_id (𝟙 V.toDGModule)
  | .inr K => keptInclusion_comp_keptProjection he K

theorem entryProjection_comp_entryInclusion (x : ActionEntry k A) :
    entryProjection he x ≫ entryInclusion e x = x.scaleHom e :=
  match x with
  | .inl V => Category.comp_id (𝟙 V.toDGModule)
  | .inr K => keptProjection_comp_keptInclusion he K

namespace ActionTuple

omit he in
variable (e) in
/-- The tuple of the parts that `e` keeps. -/
noncomputable abbrev kept (X : ActionTuple k A) : ActionTuple k k :=
  ⟨X.index, fun a => (X.obj a).map id (keptComplex k e).obj⟩

omit he in
variable (e) in
/-- The inclusions of the parts that `e` keeps. -/
noncomputable def inclusion (X : ActionTuple k A) :
    (X.kept e).toModuleTuple ⟶ X.toModuleTuple :=
  familyHom fun a => entryInclusion e (X.obj a)

/-- The projections to the parts that `e` keeps. -/
noncomputable def projection (X : ActionTuple k A) :
    X.toModuleTuple ⟶ (X.kept e).toModuleTuple :=
  familyHom fun a => entryProjection he (X.obj a)

theorem inclusion_projection (X : ActionTuple k A) : X.inclusion e ≫ X.projection he = 𝟙 _ := by
  refine (familyHom_comp _ _).trans ((congrArg familyHom (funext fun a => ?_)).trans familyHom_id)
  exact entryInclusion_comp_entryProjection he (X.obj a)

theorem projection_inclusion (X : ActionTuple k A) :
    X.projection he ≫ X.inclusion e = X.scaleTuple e :=
  (familyHom_comp _ _).trans (congrArg familyHom (funext fun a =>
    entryProjection_comp_entryInclusion he (X.obj a)))

theorem inclusion_comp_scaleTuple (X : ActionTuple k A) :
    X.inclusion e ≫ X.scaleTuple e = X.inclusion e := by
  rw [← projection_inclusion he, ← Category.assoc, inclusion_projection, Category.id_comp]

theorem scaleTuple_comp_projection (X : ActionTuple k A) :
    X.scaleTuple e ≫ X.projection he = X.projection he := by
  rw [← projection_inclusion he, Category.assoc, inclusion_projection, Category.comp_id]

omit he in
/-- A map of tuples commutes with multiplication by `e`. -/
theorem scaleTuple_comp {X Y : ActionTuple k A} (F : X ⟶ Y) :
    X.scaleTuple e ≫ F.1 = F.1 ≫ Y.scaleTuple e :=
  ((isActionMap_iff F.1).1 F.2).2 e

/-- The functor that takes a tuple to the parts that the idempotent `e` keeps. -/
noncomputable def keep : ActionTuple k A ⥤ ActionTuple k k where
  obj X := X.kept e
  map {X Y} F := ⟨X.inclusion e ≫ F.1 ≫ Y.projection he,
    ActionTupleSanity.isActionMap_of_sum_eq _ fun j => by
      have h : (X.inclusion e ≫ F.1 ≫ Y.projection he).indexHom = F.1.indexHom :=
        (Category.id_comp _).trans (Category.comp_id F.1.indexHom)
      rw [h]
      simpa using (F.2 j).1⟩
  map_id X := Subtype.ext ((congrArg (X.inclusion e ≫ ·) (Category.id_comp _)).trans
    (inclusion_projection he X))
  map_comp {X Y Z} F G := Subtype.ext (by
    change X.inclusion e ≫ (F.1 ≫ G.1) ≫ Z.projection he =
      (X.inclusion e ≫ F.1 ≫ Y.projection he) ≫ Y.inclusion e ≫ G.1 ≫ Z.projection he
    have h := reassoc_of% projection_inclusion he Y
    have h' := reassoc_of% inclusion_comp_scaleTuple he X
    simp only [Category.assoc, h]
    rw [← Category.assoc F.1 (Y.scaleTuple e), ← scaleTuple_comp, Category.assoc, h'])

/-- Complexes of `k`-modules stay as they are. -/
theorem ofComplexes_keep : ofComplexes k A ⋙ keep he = ofComplexes k k := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq (Subtype.ext ?_)
  have h : ∀ X : SemifreeOperators (groundAlgebra k),
      ((ofComplexes k A).obj X).inclusion e = 𝟙 _ ∧ ((ofComplexes k A).obj X).projection he = 𝟙 _ :=
    fun X => ⟨familyHom_id, familyHom_id⟩
  change ((ofComplexes k A).obj X).inclusion e ≫ F.1 ≫ ((ofComplexes k A).obj Y).projection he = F.1
  rw [(h X).1, (h Y).2]
  exact (Category.id_comp _).trans (Category.comp_id F.1)

/-- On a single complex `M` the functor is `e M`. -/
theorem keep_map_single {K L : ChainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L) :
    (keep he).map ((single k A).map f) = (single k k).map ((keptComplex k e).map f) := by
  refine Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j x => ?_)
  refine (familyHom_comp_maps (n := FinPtd.of.{u} 1) _ _ j x).trans ?_
  refine (comp_familyHom_maps (n := FinPtd.of.{u} 1) _ _ j _).trans ?_
  refine congrArg (fun g => g.toLinearMap (x j).val) (?_ : keptInclusion e K ≫ totalHom f ≫
    keptProjection he L = totalHom ((keptComplex k e).map f))
  refine hom_ext_total fun n x => ?_
  refine (congrArg (fun y => (keptProjection he L).toLinearMap ((totalHom f).toLinearMap y))
    (keptInclusion_term e K n x)).trans ?_
  refine (congrArg (keptProjection he L).toLinearMap (totalMap_term f n x.1)).trans ?_
  refine (keptProjection_term he L n _).trans (Eq.trans ?_
    (totalMap_term ((keptComplex k e).map f) n x).symm)
  exact congrArg (term _ n) (Subtype.ext (((f.f n).hom.map_smul e x.1).symm.trans
    (congrArg (f.f n).hom x.2)))

/-- On single complexes `M` the functor is `e M`. -/
theorem single_keep : single k A ⋙ keep he = keptComplex k e ⋙ single k k :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (keep_map_single he f)

/-- The functor keeps the positions. -/
theorem keep_toFinPtd : keep he ⋙ toFinPtd k k = toFinPtd k A :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ F => heq_of_eq
    ((Category.id_comp _).trans (Category.comp_id F.1.indexHom))

/-- The functor keeps tensor products. -/
theorem isUniversalMap_keep {X Y : ActionTuple k A} {φ : X ⟶ Y} (hφ : IsUniversalMap φ) :
    IsUniversalMap ((keep he).map φ) := by
  intro Z β F hF
  change (X.kept e).toModuleTuple ⟶ Z at F
  let ψ : (X.kept e).toModuleTuple ⟶ (Y.kept e).toModuleTuple :=
    X.inclusion e ≫ φ.1 ≫ Y.projection he
  have h₁ : ψ ≫ Y.inclusion e = X.inclusion e ≫ φ.1 := by
    simp only [ψ, Category.assoc]
    rw [projection_inclusion, ← scaleTuple_comp, ← Category.assoc, inclusion_comp_scaleTuple he]
  have h₂ : φ.1 ≫ Y.projection he = X.projection he ≫ ψ := by
    change _ = X.projection he ≫ X.inclusion e ≫ φ.1 ≫ Y.projection he
    rw [← Category.assoc (X.projection he), projection_inclusion, ← Category.assoc,
      scaleTuple_comp, Category.assoc, scaleTuple_comp_projection]
  obtain ⟨G, ⟨hG, hcomp⟩, huniq⟩ := hφ Z β (X.projection he ≫ F)
    ((Category.id_comp _).trans (hF.trans (congrArg (· ≫ β)
      ((Category.id_comp _).trans (Category.comp_id φ.1.indexHom)))))
  change ∃! G' : (Y.kept e).toModuleTuple ⟶ Z, G'.indexHom = β ∧ ψ ≫ G' = F
  refine ⟨Y.inclusion e ≫ G, ⟨(Category.id_comp _).trans hG, ?_⟩, fun G' ⟨hG', hcomp'⟩ => ?_⟩
  · rw [← Category.assoc, h₁, Category.assoc, hcomp, ← Category.assoc, inclusion_projection,
      Category.id_comp]
  · rw [← huniq (Y.projection he ≫ G') ⟨(Category.id_comp _).trans hG', by
      rw [← Category.assoc, h₂, Category.assoc, hcomp']⟩, ← Category.assoc, inclusion_projection,
      Category.id_comp]

end ActionTuple

/-- The part that an idempotent keeps has the homology that it keeps, so quasi-isomorphisms stay
quasi-isomorphisms. -/
theorem quasiIso_keptComplex {K L : ChainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L)
    [hf : QuasiIso f] : QuasiIso ((keptComplex k e).map f) := by
  refine ⟨fun n => (HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n + 1) n (n - 1)
    (by simp) (by simp)).2 ?_⟩
  obtain ⟨h₁, h₂⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff f (n + 1) n (n - 1)
    (by simp) (by simp)).1 (hf.quasiIsoAt n)
  have hmul : ∀ (M : ChainComplex (ModuleCat.{u} A) ℤ) n (x : M.X n), e • e • x = e • x :=
    fun M n x => (mul_smul e e x).symm.trans (congrArg (· • x) he)
  refine ⟨fun y hy => ?_, fun x w hx hw => ?_⟩
  · obtain ⟨x, w, hx, hyx⟩ := h₁ y.1 (congrArg Subtype.val hy)
    refine ⟨⟨e • x, hmul K n x⟩, ⟨e • w, hmul L (n + 1) w⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · exact ((K.d n (n - 1)).hom.map_smul e x).trans ((congrArg (e • ·) hx).trans (smul_zero e))
    · refine y.2.symm.trans ((congrArg (e • ·) hyx).trans ((smul_add e _ _).trans ?_))
      exact congrArg₂ (· + ·) ((f.f n).hom.map_smul e x).symm
        ((L.d (n + 1) n).hom.map_smul e w).symm
  · obtain ⟨y, hy⟩ := h₂ x.1 w.1 (congrArg Subtype.val hx) (congrArg Subtype.val hw)
    refine ⟨⟨e • y, hmul K (n + 1) y⟩, Subtype.ext ?_⟩
    exact x.2.symm.trans ((congrArg (e • ·) hy).trans ((K.d (n + 1) n).hom.map_smul e y).symm)

end Tuples

section Field

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [Ring A] [Algebra k A]

/-- **The part that an idempotent keeps is linear.**  For an idempotent `e` of an algebra `A` and a
prestack `Y` there is a linear functor that sends a complex `M` of `A`-modules to the pullback to
`Y` of the complex of vector spaces `e M`. -/
theorem exists_isGroundLinear_kept
    {V : nerve (SemifreeOperators (groundAlgebra k)) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (hV : AreNaturallyEquivalentOver (modProj _) (V ≫ evaluation (point k) (groundPoint k))
      (constantForms (groundSemifree k))) {e : A} (he : e * e = e) (Y : Prestack k) :
    ∃ E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh Y : SSet.{u + 1}),
      IsGroundLinear E ∧ AreNaturallyEquivalentOver (qcohProj Y)
        (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ keptComplex k e ⋙
            ActionTuple.single k k) ≫
          nerveMap (ActionTuple.toComplexes k k) ≫ V ≫ pullback (toPoint Y))
        (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫ (QCoh Y).ι) := by
  let Λ := nerveMap (ActionTuple.toComplexes k k) ≫ V ≫ pullback (toPoint Y)
  have hΛ : IsSymMonFunctor (ActionTuple.toNFin k A) (qcohProj Y)
      (nerveMap (ActionTuple.keep he) ≫ Λ) := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Category.assoc, (isSymMonFunctor_constant k hV Y).1]
      ext d F
      exact congrArg (fun G => F ⋙ G) (ActionTuple.keep_toFinPtd he)
    · obtain ⟨_, _, φ, rfl⟩ := ComposableArrows.mk₁_surjective x
      have := quasicategory_dgAlgebra k
      have h := (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) (toPoint Y)).2 _
        (isCoCartesianEdge_complexesOnPoint hV _ (ActionTuple.isUniversalMap_keep he
          (ActionTuple.isUniversalMap_of_isCoCartesianEdge φ hx)).isCoCartesianEdge_toComplexes)
      refine (congrArg (fun x => IsCoCartesianEdge (qcohProj Y)
        ((pullback (toPoint Y)).app _ (V.app _ x))) ?_).mpr h
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hc : AreNaturallyEquivalentOver (qcohProj Y)
      (nerveMap (ActionTuple.ofComplexes k A) ≫ nerveMap (ActionTuple.keep he) ≫ Λ)
      (V ≫ pullback (toPoint Y)) := by
    have h : nerveMap (ActionTuple.ofComplexes k A) ≫ nerveMap (ActionTuple.keep he) =
        nerveMap (ActionTuple.ofComplexes k k) := by
      ext d F
      exact congrArg (fun G => F ⋙ G) (ActionTuple.ofComplexes_keep he)
    rw [← Category.assoc, h]
    exact areNaturallyEquivalentOver_constant k V Y
  obtain ⟨E, hE, h⟩ := exists_isGroundLinear hV hΛ hc fun K L f hf => by
    refine isInvertibleEdge_of_edge_eq (congrArg (Λ.app _) ?_)
      (invertsEdge_constant k hV Y ((keptComplex k e).map f) (quasiIso_keptComplex he f))
    rw [← ActionTuple.keep_map_single he]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨E, hE, ?_⟩
  have hs : nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A) ≫
      nerveMap (ActionTuple.keep he) = nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙
        keptComplex k e ⋙ ActionTuple.single k k) := by
    ext d F
    exact congrArg (fun G => F ⋙ (IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ G)
      (ActionTuple.single_keep he)
  rwa [← Category.assoc, hs] at h

end Field

end SatakeTheory
