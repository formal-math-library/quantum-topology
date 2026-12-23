import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Linear families in a site of structured manifolds

For a family of linear automorphisms of `ℝ^d` over a cartesian space `L` this file constructs the
morphism `ℝ^d × L ⟶ ℝ^d` of the site and proves its functoriality.

## Main definitions

* `CartesianSpace.linearGroup`: the smooth families of linear automorphisms of `ℝ^d`.
* `StructuredManifoldSite.CartesianEmbedding.linearAction`: their action on the standard fibre.
-/

open CategoryTheory Limits Opposite
open scoped Manifold ContDiff

noncomputable section

namespace CartesianSpace

/-- The linear automorphisms of `ℝ^d`. -/
abbrev LinearAut (d : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ

/-- The smooth families of linear automorphisms of `ℝ^d` over `L`, whose inverse families are
smooth too, under pointwise composition. -/
def linearFamilies (d : ℕ) (L : CartesianSpace) : Subgroup (L.carrier → LinearAut d) where
  carrier := {g | ContMDiff (𝓡 L.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      ∞ (fun l => (g l).val) ∧
    ContMDiff (𝓡 L.dim) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      ∞ (fun l => (g l)⁻¹.val)}
  one_mem' := ⟨contMDiff_const, contMDiff_const⟩
  mul_mem' {g h} hg hh := ⟨hg.1.clm_comp hh.1, by
    simpa [mul_inv_rev, ContinuousLinearMap.mul_def] using hh.2.clm_comp hg.2⟩
  inv_mem' {g} hg := ⟨hg.2, by simpa using hg.1⟩

/-- The presheaf of groups `L ↦ C^∞(L, GL(d))` on cartesian spaces. -/
def linearGroup (d : ℕ) : CartesianSpaceᵒᵖ ⥤ GrpCat.{0} where
  obj L := GrpCat.of (linearFamilies d L.unop)
  map a := GrpCat.ofHom
    { toFun := fun g => ⟨g.1 ∘ a.unop, g.2.1.comp a.unop.contMDiff, g.2.2.comp a.unop.contMDiff⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end CartesianSpace

namespace StructuredManifoldSite

namespace CartesianEmbedding

open CartesianSpace

variable {S : StructuredManifoldSite} (j : S.CartesianEmbedding) (d : ℕ)

/-- The point of `L` underlying a point of its realisation. -/
def realiseToCarrier (L : CartesianSpace) (x : j.realise.obj L) : L.carrier :=
  j.diffeo L (S.reduction.map (j.iso.inv.app L)
    (eqToHom (Functor.congr_obj S.embedding_comp_reduction (j.realise.obj L)).symm x))

/-- `realiseToCarrier` is smooth. -/
theorem contMDiff_realiseToCarrier (L : CartesianSpace) :
    ContMDiff (𝓡 (j.realise.obj L).dim) (𝓡 L.dim) ∞ (j.realiseToCarrier L) :=
  (j.diffeo L).contMDiff.comp ((S.reduction.map (j.iso.inv.app L)).contMDiff.comp
    (eqToHom (Functor.congr_obj S.embedding_comp_reduction (j.realise.obj L)).symm).contMDiff)

/-- `realiseToCarrier` is natural. -/
theorem realiseToCarrier_map {L L' : CartesianSpace} (a : L ⟶ L') (x : j.realise.obj L) :
    j.realiseToCarrier L' (j.realise.map a x) = a (j.realiseToCarrier L x) := by
  rw [realiseToCarrier, realiseToCarrier, ← j.diffeo_map a]
  congr 1
  have h : (j.realise.map a ≫
      eqToHom (Functor.congr_obj S.embedding_comp_reduction (j.realise.obj L')).symm) ≫
        S.reduction.map (j.iso.inv.app L') =
      (eqToHom (Functor.congr_obj S.embedding_comp_reduction (j.realise.obj L)).symm ≫
        S.reduction.map (j.iso.inv.app L)) ≫ S.reduction.map (j.map a) := by
    rw [Category.assoc, Category.assoc, ← S.reduction.map_comp, ← j.iso.inv.naturality a,
      S.reduction.map_comp]
    have e := Functor.congr_hom S.embedding_comp_reduction.symm (j.realise.map a)
    simp only [Functor.id_map, Functor.comp_map] at e
    rw [e]
    simp
  exact congrArg (fun φ : j.realise.obj L ⟶ _ => φ x) h

/-- The standard fibre: the realisation of `ℝ^d`. -/
abbrev fibre : SmallSmoothManifoldCat :=
  j.realise.obj (ExtendedSimplex.cartesianSpace d)

/-- The coordinates of a point of the standard fibre. -/
def fibreCoords (x : j.fibre d) : EuclideanSpace ℝ (Fin d) :=
  (j.realiseToCarrier (ExtendedSimplex.cartesianSpace d) x).1

/-- The standard fibre is diffeomorphic to `ℝ^d` by its coordinates. -/
def fibreDiffeo : Diffeomorph (𝓡 (j.fibre d).dim) (𝓡 d) (j.fibre d) (EuclideanSpace ℝ (Fin d)) ∞ :=
  let e := Functor.congr_obj S.embedding_comp_reduction (j.fibre d)
  let r := S.reduction.mapIso (j.iso.app (ExtendedSimplex.cartesianSpace d)) ≪≫ eqToIso e
  { toFun := j.fibreCoords d
    invFun := fun y => r.hom ((j.diffeo (ExtendedSimplex.cartesianSpace d)).symm ⟨y, trivial⟩)
    left_inv := fun x => by
      show r.hom ((j.diffeo _).symm (j.diffeo _ (r.inv x))) = x
      rw [Diffeomorph.symm_apply_apply]
      exact congrArg (fun φ : j.fibre d ⟶ j.fibre d => φ x) r.inv_hom_id
    right_inv := fun y => by
      show ((j.diffeo _ (r.inv (r.hom ((j.diffeo _).symm ⟨y, trivial⟩)))).1) = y
      rw [show r.inv (r.hom ((j.diffeo _).symm ⟨y, trivial⟩)) =
        (j.diffeo (ExtendedSimplex.cartesianSpace d)).symm ⟨y, trivial⟩ from
          congrArg (fun φ : S.reduction.obj (j.obj _) ⟶ S.reduction.obj (j.obj _) =>
            φ ((j.diffeo (ExtendedSimplex.cartesianSpace d)).symm ⟨y, trivial⟩)) r.hom_inv_id,
        Diffeomorph.apply_symm_apply]
    contMDiff_toFun := contMDiff_subtype_val.comp (j.contMDiff_realiseToCarrier _)
    contMDiff_invFun := r.hom.contMDiff.comp ((j.diffeo _).symm.contMDiff.comp fun y =>
      (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 d) (I' := 𝓡 d) ⊤ _ y).1 contMDiffAt_id) }

/-- The standard fibre is diffeomorphic to a Euclidean space of dimension `d`. -/
theorem isDiffeomorphicEuclidean_fibre : (j.fibre d).IsDiffeomorphicEuclidean d :=
  ⟨j.fibreDiffeo d⟩

variable {d}

/-- The map `(x, l) ↦ g(l) x` of manifolds. -/
def fibreMap (L : CartesianSpace) (g : linearFamilies d L) :
    (j.fibre d ⨯ j.realise.obj L : SmallSmoothManifoldCat) ⟶ j.fibre d :=
  ⟨fun p => (j.fibreDiffeo d).symm
      ((g.1 (j.realiseToCarrier L ((prod.snd : j.fibre d ⨯ j.realise.obj L ⟶ _) p))).val
        (j.fibreDiffeo d ((prod.fst : j.fibre d ⨯ j.realise.obj L ⟶ _) p))),
    (j.fibreDiffeo d).symm.contMDiff.comp
      ((g.2.1.comp ((j.contMDiff_realiseToCarrier L).comp
        (prod.snd : j.fibre d ⨯ j.realise.obj L ⟶ _).contMDiff)).clm_apply
        ((j.fibreDiffeo d).contMDiff.comp
          (prod.fst : j.fibre d ⨯ j.realise.obj L ⟶ _).contMDiff))⟩

/-- The embedded fibre times `j L` is the embedded product. -/
def fibreProdIso (L : CartesianSpace) :
    S.embedding.obj (j.fibre d) ⨯ j.obj L ≅ S.embedding.obj (j.fibre d ⨯ j.realise.obj L) :=
  prod.mapIso (Iso.refl _) (j.iso.app L) ≪≫ (PreservesLimitPair.iso S.embedding _ _).symm

theorem fibreProdIso_inv (L : CartesianSpace) :
    (j.fibreProdIso (d := d) L).inv = prod.lift (S.embedding.map prod.fst)
      (S.embedding.map prod.snd ≫ j.iso.inv.app L) := by
  apply prod.hom_ext <;>
    simp [fibreProdIso, PreservesLimitPair.iso_hom, prodComparison]

/-- The action of a linear family: the morphism `ℝ^d × L ⟶ ℝ^d`, `(x, l) ↦ g(l) x`. -/
def linearAction (L : CartesianSpace) (g : linearFamilies d L) :
    S.embedding.obj (j.fibre d) ⨯ j.obj L ⟶ S.embedding.obj (j.fibre d) :=
  (j.fibreProdIso L).hom ≫ S.embedding.map (j.fibreMap L g)

/-- The trivial family acts by the projection. -/
theorem linearAction_one (L : CartesianSpace) :
    j.linearAction L (1 : linearFamilies d L) = prod.fst := by
  rw [linearAction, ← Iso.eq_inv_comp, fibreProdIso_inv, prod.lift_fst]
  congr 1
  refine ContMDiffMap.ext fun p => ?_
  exact (j.fibreDiffeo d).symm_apply_apply _

theorem fibreProdIso_hom_fst (L : CartesianSpace) :
    (j.fibreProdIso (d := d) L).hom ≫ S.embedding.map prod.fst = prod.fst := by
  rw [← Iso.eq_inv_comp, fibreProdIso_inv, prod.lift_fst]

theorem fibreProdIso_hom_snd (L : CartesianSpace) :
    (j.fibreProdIso (d := d) L).hom ≫ S.embedding.map prod.snd =
      prod.snd ≫ j.iso.hom.app L := by
  rw [← Iso.eq_inv_comp, fibreProdIso_inv, ← Category.assoc, prod.lift_snd, Category.assoc,
    Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

/-- The identification of products is natural in the parameter space. -/
theorem fibreProdIso_naturality {L L' : CartesianSpace} (a : L ⟶ L') :
    prod.map (𝟙 _) (j.map a) ≫ (j.fibreProdIso (d := d) L').hom =
      (j.fibreProdIso L).hom ≫ S.embedding.map (prod.map (𝟙 _) (j.realise.map a)) := by
  rw [← cancel_mono (j.fibreProdIso L').inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    fibreProdIso_inv]
  apply prod.hom_ext
  · rw [prod.map_fst, Category.comp_id, Category.assoc, Category.assoc, prod.lift_fst,
      ← S.embedding.map_comp, prod.map_fst, Category.comp_id, j.fibreProdIso_hom_fst]
  · have e := j.iso.hom.naturality a
    simp only [Functor.comp_map] at e
    rw [prod.map_snd, Category.assoc, Category.assoc, prod.lift_snd, ← Category.assoc
      (S.embedding.map _) (S.embedding.map prod.snd), ← S.embedding.map_comp, prod.map_snd,
      S.embedding.map_comp, ← Category.assoc, ← Category.assoc, j.fibreProdIso_hom_snd,
      Category.assoc, Category.assoc, ← reassoc_of% e, Iso.hom_inv_id_app, Category.comp_id]

/-- The action is natural in the parameter space. -/
theorem linearAction_map {L L' : CartesianSpace} (a : L ⟶ L') (g : linearFamilies d L') :
    prod.map (𝟙 _) (j.map a) ≫ j.linearAction L' g =
      j.linearAction L ((linearGroup d).map a.op g) := by
  change _ ≫ (j.fibreProdIso L').hom ≫ _ = (j.fibreProdIso L).hom ≫ _
  rw [← Category.assoc, j.fibreProdIso_naturality a, Category.assoc, ← S.embedding.map_comp]
  congr 2
  refine ContMDiffMap.ext fun p => ?_
  have h1 : (prod.fst : j.fibre d ⨯ j.realise.obj L' ⟶ _)
      ((prod.map (𝟙 _) (j.realise.map a) : j.fibre d ⨯ j.realise.obj L ⟶ _) p) =
        (prod.fst : j.fibre d ⨯ j.realise.obj L ⟶ _) p :=
    congrArg (fun φ : j.fibre d ⨯ j.realise.obj L ⟶ j.fibre d => φ p)
      ((prod.map_fst _ _).trans (Category.comp_id _))
  have h2 : (prod.snd : j.fibre d ⨯ j.realise.obj L' ⟶ _)
      ((prod.map (𝟙 _) (j.realise.map a) : j.fibre d ⨯ j.realise.obj L ⟶ _) p) =
        j.realise.map a ((prod.snd : j.fibre d ⨯ j.realise.obj L ⟶ _) p) :=
    congrArg (fun φ : j.fibre d ⨯ j.realise.obj L ⟶ j.realise.obj L' => φ p) (prod.map_snd _ _)
  show (j.fibreDiffeo d).symm ((g.1 (j.realiseToCarrier L' _)).val (j.fibreDiffeo d _)) = _
  rw [h1, h2, j.realiseToCarrier_map]
  rfl

/-- Acting by `h` and then by `g` is acting by `g * h`. -/
theorem linearAction_mul (L : CartesianSpace) (g h : linearFamilies d L) :
    prod.lift (j.linearAction L h) prod.snd ≫ j.linearAction L g = j.linearAction L (g * h) := by
  have key : prod.lift (j.linearAction L h) prod.snd ≫ (j.fibreProdIso L).hom =
      (j.fibreProdIso L).hom ≫ S.embedding.map (prod.lift (j.fibreMap L h) prod.snd) := by
    rw [← cancel_mono (j.fibreProdIso L).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      fibreProdIso_inv]
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, Category.assoc, prod.lift_fst, ← S.embedding.map_comp,
        prod.lift_fst]
      rfl
    · rw [prod.lift_snd, Category.assoc, Category.assoc, prod.lift_snd, ← Category.assoc
        (S.embedding.map _) (S.embedding.map prod.snd), ← S.embedding.map_comp, prod.lift_snd,
        ← Category.assoc, j.fibreProdIso_hom_snd, Category.assoc, Iso.hom_inv_id_app,
        Category.comp_id]
  change _ ≫ (j.fibreProdIso L).hom ≫ _ = (j.fibreProdIso L).hom ≫ _
  rw [← Category.assoc, key, Category.assoc, ← S.embedding.map_comp]
  congr 2
  refine ContMDiffMap.ext fun p => ?_
  have h1 : (prod.fst : j.fibre d ⨯ j.realise.obj L ⟶ _)
      ((prod.lift (j.fibreMap L h) prod.snd : j.fibre d ⨯ j.realise.obj L ⟶ _) p) =
        j.fibreMap L h p :=
    congrArg (fun φ : j.fibre d ⨯ j.realise.obj L ⟶ j.fibre d => φ p) (prod.lift_fst _ _)
  have h2 : (prod.snd : j.fibre d ⨯ j.realise.obj L ⟶ _)
      ((prod.lift (j.fibreMap L h) prod.snd : j.fibre d ⨯ j.realise.obj L ⟶ _) p) =
        (prod.snd : j.fibre d ⨯ j.realise.obj L ⟶ _) p :=
    congrArg (fun φ : j.fibre d ⨯ j.realise.obj L ⟶ j.realise.obj L => φ p) (prod.lift_snd _ _)
  show (j.fibreDiffeo d).symm ((g.1 (j.realiseToCarrier L _)).val (j.fibreDiffeo d _)) = _
  rw [h1, h2]
  show (j.fibreDiffeo d).symm ((g.1 _).val
    (j.fibreDiffeo d ((j.fibreDiffeo d).symm _))) = _
  rw [Diffeomorph.apply_symm_apply]
  rfl

/-- The action of a family on a morphism to the standard fibre, at a morphism to the parameters. -/
def actOn {L : CartesianSpace} {Z : S.C} (g : linearFamilies d L)
    (x : Z ⟶ S.embedding.obj (j.fibre d)) (l : Z ⟶ j.obj L) : Z ⟶ S.embedding.obj (j.fibre d) :=
  prod.lift x l ≫ j.linearAction L g

variable {L : CartesianSpace} {Z : S.C} (x : Z ⟶ S.embedding.obj (j.fibre d)) (l : Z ⟶ j.obj L)

theorem actOn_one : j.actOn (1 : linearFamilies d L) x l = x := by
  rw [actOn, linearAction_one, prod.lift_fst]

theorem actOn_actOn (g h : linearFamilies d L) :
    j.actOn g (j.actOn h x l) l = j.actOn (g * h) x l := by
  rw [actOn, actOn, actOn, ← j.linearAction_mul L g h, ← Category.assoc (prod.lift x l)]
  congr 1
  apply prod.hom_ext
  · rw [prod.lift_fst, Category.assoc, prod.lift_fst]
  · rw [prod.lift_snd, Category.assoc, prod.lift_snd, prod.lift_snd]

theorem comp_actOn (g : linearFamilies d L) {W : S.C} (w : W ⟶ Z) :
    w ≫ j.actOn g x l = j.actOn g (w ≫ x) (w ≫ l) := by
  rw [actOn, actOn, prod.comp_lift_assoc]

theorem linearAction_eq_actOn (g : linearFamilies d L) :
    j.linearAction L g = j.actOn g prod.fst prod.snd := by
  rw [actOn, prod.lift_fst_snd, Category.id_comp]

theorem actOn_map {L' : CartesianSpace} (g : linearFamilies d L') (a : L ⟶ L') :
    j.actOn g x (l ≫ j.map a) = j.actOn ((linearGroup d).map a.op g) x l := by
  change prod.lift x (l ≫ j.map a) ≫ j.linearAction L' g =
    prod.lift x l ≫ j.linearAction L ((linearGroup d).map a.op g)
  rw [← j.linearAction_map a g, ← Category.assoc, prod.lift_map, Category.comp_id]

omit x l

/-- The family `((x, u), l) ↦ (g(l) x, a u)`. -/
def twist {A B : S.C} (a : A ⟶ B) (g : linearFamilies d L) :
    (S.embedding.obj (j.fibre d) ⨯ A) ⨯ j.obj L ⟶ (S.embedding.obj (j.fibre d) ⨯ B) :=
  prod.lift (j.actOn g (prod.fst ≫ prod.fst) prod.snd) (prod.fst ≫ prod.snd ≫ a)

theorem twist_snd {A B : S.C} (a : A ⟶ B) (g : linearFamilies d L) :
    j.twist a g ≫ prod.snd = prod.fst ≫ prod.snd ≫ a :=
  prod.lift_snd _ _

theorem twist_restrict {A B : S.C} (a : A ⟶ B) {L' : CartesianSpace} (f : L' ⟶ L)
    (g : linearFamilies d L) :
    prod.map (𝟙 _) (j.map f) ≫ j.twist a g = j.twist a ((linearGroup d).map f.op g) := by
  rw [twist, prod.comp_lift, j.comp_actOn, prod.map_fst_assoc, Category.id_comp, prod.map_snd,
    prod.map_fst_assoc, Category.id_comp, j.actOn_map]
  rfl

theorem twist_id (A : S.C) : j.twist (𝟙 A) (1 : linearFamilies d L) = prod.fst := by
  rw [twist, j.actOn_one]
  apply prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd]

theorem twist_comp {A B C : S.C} (a : A ⟶ B) (b : B ⟶ C) (g h : linearFamilies d L) :
    prod.lift (j.twist a g) prod.snd ≫ j.twist b h = j.twist (a ≫ b) (h * g) := by
  rw [twist, twist, twist, prod.comp_lift, j.comp_actOn, prod.lift_fst_assoc, prod.lift_fst,
    prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, j.actOn_actOn]
  simp

/-- A twisted family is a base change. -/
theorem isPullback_twist {A B : S.C} (a : A ⟶ B) (g : linearFamilies d L) :
    IsPullback (j.twist a g)
      (prod.map (prod.snd : (S.embedding.obj (j.fibre d) ⨯ A) ⟶ A) (𝟙 (j.obj L)))
      (prod.snd : (S.embedding.obj (j.fibre d) ⨯ B) ⟶ B) (prod.fst ≫ a) := by
  refine IsPullback.mk' ?_ (fun Z φ φ' h₁ h₂ => ?_) (fun Z s b e => ?_)
  · rw [j.twist_snd, prod.map_fst_assoc]
  · have ht : φ ≫ prod.snd = φ' ≫ prod.snd := by
      simpa using congrArg (fun q : Z ⟶ A ⨯ j.obj L => q ≫ prod.snd) h₂
    have hu : φ ≫ prod.fst ≫ prod.snd = φ' ≫ prod.fst ≫ prod.snd := by
      simpa using congrArg (fun q : Z ⟶ A ⨯ j.obj L => q ≫ prod.fst) h₂
    have hx := congrArg (fun q : Z ⟶ S.embedding.obj (j.fibre d) ⨯ B => q ≫ prod.fst) h₁
    simp only [twist, Category.assoc, prod.lift_fst, j.comp_actOn, ← ht] at hx
    have hx' := congrArg (fun x => j.actOn g⁻¹ x (φ ≫ prod.snd)) hx
    simp only [j.actOn_actOn, inv_mul_cancel, j.actOn_one] at hx'
    exact prod.hom_ext (prod.hom_ext (by simpa using hx') (by simpa using hu)) ht
  · refine ⟨prod.lift (prod.lift (j.actOn g⁻¹ (s ≫ prod.fst) (b ≫ prod.snd)) (b ≫ prod.fst))
      (b ≫ prod.snd), prod.hom_ext ?_ ?_, ?_⟩
    · simp [twist, j.comp_actOn, j.actOn_actOn, j.actOn_one, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc]
    · simpa [twist, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc] using e.symm
    · apply prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd]

/-- A linear family acting by the projection is trivial. -/
theorem eq_one_of_linearAction_eq_fst {g : linearFamilies d L}
    (h : j.linearAction L g = prod.fst) : g = 1 := by
  rw [← j.linearAction_one (d := d) L, linearAction, linearAction, cancel_epi] at h
  have hm := congrArg S.reduction.map h
  have e₁ := Functor.congr_hom S.embedding_comp_reduction (j.fibreMap L g)
  have e₂ := Functor.congr_hom S.embedding_comp_reduction (j.fibreMap L (1 : linearFamilies d L))
  simp only [Functor.comp_map, Functor.id_map] at e₁ e₂
  rw [e₁, e₂] at hm
  have hmap : j.fibreMap L g = j.fibreMap L 1 := by
    simpa only [cancel_epi, cancel_mono] using hm
  refine Subtype.ext (funext fun c => Units.ext (ContinuousLinearMap.ext fun y => ?_))
  obtain ⟨r, rfl⟩ : ∃ r, j.realiseToCarrier L r = c := by
    let q := S.reduction.mapIso (j.iso.app L) ≪≫
      eqToIso (Functor.congr_obj S.embedding_comp_reduction (j.realise.obj L))
    refine ⟨q.hom ((j.diffeo L).symm c), ?_⟩
    show j.diffeo L (q.inv (q.hom ((j.diffeo L).symm c))) = c
    rw [show q.inv (q.hom ((j.diffeo L).symm c)) = (j.diffeo L).symm c from
      congrArg (fun φ : S.reduction.obj (j.obj L) ⟶ S.reduction.obj (j.obj L) =>
        φ ((j.diffeo L).symm c)) q.hom_inv_id, Diffeomorph.apply_symm_apply]
  let x : j.fibre d := (j.fibreDiffeo d).symm y
  let k : SmallSmoothManifoldCat.Sanity.point ⟶ j.fibre d ⨯ j.realise.obj L :=
    prod.lift (SmallSmoothManifoldCat.Sanity.pt x) (SmallSmoothManifoldCat.Sanity.pt r)
  have h1 : (prod.fst : j.fibre d ⨯ j.realise.obj L ⟶ _) (k default) = x :=
    congrArg (fun φ : SmallSmoothManifoldCat.Sanity.point ⟶ j.fibre d => φ default) (prod.lift_fst _ _)
  have h2 : (prod.snd : j.fibre d ⨯ j.realise.obj L ⟶ _) (k default) = r :=
    congrArg (fun φ : SmallSmoothManifoldCat.Sanity.point ⟶ j.realise.obj L => φ default)
      (prod.lift_snd _ _)
  have hp := congrArg (fun φ : j.fibre d ⨯ j.realise.obj L ⟶ j.fibre d =>
    j.fibreDiffeo d (φ (k default))) hmap
  change j.fibreDiffeo d ((j.fibreDiffeo d).symm ((g.1 (j.realiseToCarrier L _)).val _)) =
    j.fibreDiffeo d ((j.fibreDiffeo d).symm _) at hp
  rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply, h1, h2] at hp
  simpa [x, Diffeomorph.apply_symm_apply] using hp

end CartesianEmbedding

end StructuredManifoldSite

end
