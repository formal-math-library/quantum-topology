import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.SemilinearLines

/-!
# The prestack of lines

The points of the prestack of lines over an algebra are its invertible modules.  A line on a
prestack in groupoids is the same as a morphism to it.

## Main definitions

* `LanglandsStatement.linePrestack k`: the prestack of invertible modules.
* `LanglandsStatement.StackLine.toLines`: the morphism of a line on a prestack.
* `LanglandsStatement.StackLine.Iso.toLines`: the transformation of an isomorphism of lines.
* `LanglandsStatement.tautologicalLine k`: the line on the prestack of lines.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsStatement

variable (k : Type u) [CommRing k]

/-- A point of the prestack of lines: an algebra and an invertible module over it. -/
structure LinePoint : Type (u + 1) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The module. -/
  module : ModuleCat.{u} base
  invertible : Module.Invertible base module

variable {k}

namespace LinePoint

instance (M : LinePoint k) : Module.Invertible M.base M.module :=
  M.invertible

/-- A morphism of points of the prestack of lines: a map of algebras and a semilinear map of the
modules whose image spans. -/
@[ext]
structure Hom (M N : LinePoint k) where
  /-- The map of algebras. -/
  base : M.base ⟶ N.base
  /-- The map of modules. -/
  map : M.module →ₛₗ[base.hom.toRingHom] N.module
  span_range : Submodule.span N.base (Set.range map) = ⊤

/-- Morphisms with equal maps of algebras and of elements are equal. -/
theorem Hom.ext_apply {M N : LinePoint k} {f g : Hom M N} (h : f.base = g.base)
    (h' : ∀ x, f.map x = g.map x) : f = g := by
  obtain ⟨f, φ, hf⟩ := f
  obtain ⟨g, ψ, hg⟩ := g
  obtain rfl : f = g := h
  obtain rfl : φ = ψ := LinearMap.ext h'
  rfl

instance category : Category.{u} (LinePoint k) where
  Hom := Hom
  id M :=
    { base := 𝟙 M.base
      map := { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      span_range := top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩ }
  comp {M N P} f g :=
    { base := f.base ≫ g.base
      map :=
        { toFun := fun x => g.map (f.map x)
          map_add' := fun x y => by rw [map_add, map_add]
          map_smul' := fun r x => by rw [map_smulₛₗ, map_smulₛₗ]; rfl }
      span_range := by
        refine top_unique (g.span_range.ge.trans (Submodule.span_le.2 ?_))
        rintro _ ⟨y, rfl⟩
        induction f.span_range.ge (Submodule.mem_top (x := y)) using
          Submodule.span_induction with
        | mem y hy =>
          obtain ⟨x, rfl⟩ := hy
          exact Submodule.subset_span ⟨x, rfl⟩
        | zero => rw [map_zero]; exact zero_mem _
        | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
        | smul c a _ ha => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha }
  id_comp f := Hom.ext_apply (Category.id_comp f.base) fun _ => rfl
  comp_id f := Hom.ext_apply (Category.comp_id f.base) fun _ => rfl
  assoc f g h := Hom.ext_apply (Category.assoc f.base g.base h.base) fun _ => rfl

variable (k) in
/-- The algebra under a point. -/
def forget : LinePoint k ⥤ CommAlgCat.{u} k where
  obj M := M.base
  map f := f.base

theorem exists_lift (M : LinePoint k) {S : CommAlgCat.{u} k} (f : M.base ⟶ S) :
    ∃ (N : LinePoint k) (φ : M ⟶ N), (forget k).IsHomLift f φ := by
  obtain ⟨N, i, hN, hi⟩ := exists_baseChange_line f.hom.toRingHom M.module
  let φ : M ⟶ (⟨S, N, hN⟩ : LinePoint k) := ⟨f, i, hi⟩
  exact ⟨_, φ, IsHomLift.map (forget k) φ⟩

theorem isStronglyCocartesian {M N : LinePoint k} (φ : M ⟶ N) :
    (forget k).IsStronglyCocartesian ((forget k).map φ) φ :=
  ClassicalPrestack.isStronglyCocartesian_of_unique _ φ fun {P} (g : N.base ⟶ P.base) ψ h => by
    replace h : ψ.base = φ.base ≫ g := h
    obtain ⟨r, hr, hu⟩ := existsUnique_semilinear_extension (τ := g.hom.toRingHom) φ.span_range
      (fun x => congr($(h).hom x)) ψ.map
    exact ⟨⟨g, r, span_range_of_comp ψ.span_range hr⟩, ⟨rfl, Hom.ext_apply h.symm hr⟩,
      fun χ ⟨hχ, hc⟩ => by
        subst hχ
        subst hc
        exact Hom.ext_apply rfl fun x => congr($(hu χ.map fun _ => rfl) x)⟩

end LinePoint

variable (k) in
/-- **The prestack of lines**: its points over an algebra are the invertible modules, its morphisms
the base changes. -/
def linePrestack : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (LinePoint.forget k)
  exists_lift M _ f := M.exists_lift f
  isStronglyCocartesian φ := LinePoint.isStronglyCocartesian φ

variable (k) in
/-- The tautological line on the prestack of lines. -/
def tautologicalLine : StackLine (linePrestack k) where
  module M := LinePoint.module M
  invertible M := LinePoint.invertible M
  map φ := (LinePoint.Hom.map φ).toAddMonoidHom
  map_smul φ := (LinePoint.Hom.map φ).map_smulₛₗ
  span_range_map φ := LinePoint.Hom.span_range φ
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

namespace StackLine

variable {X : ClassicalPrestack k}

/-- **The morphism to the prestack of lines** of a line on a prestack. -/
def toLines (L : StackLine X) : X.toBasedCategory ⥤ᵇ (linePrestack k).toBasedCategory where
  obj a := (⟨X.p.obj a, L.module a, L.invertible a⟩ : LinePoint k)
  map φ :=
    { base := X.p.map φ
      map := { L.map φ with map_smul' := L.map_smul φ }
      span_range := L.span_range_map φ }
  map_id a := LinePoint.Hom.ext_apply (X.p.map_id a) (L.map_id a)
  map_comp φ ψ := LinePoint.Hom.ext_apply (X.p.map_comp φ ψ) (L.map_comp φ ψ)
  w := rfl

/-- The morphism of points of the prestack of lines given by an isomorphism of lines at a point. -/
def Iso.lineHom {L M : StackLine X} (e : Iso L M) (a : X.obj) :
    L.toLines.obj a ⟶ M.toLines.obj a :=
  show LinePoint.Hom (L.toLines.obj a) (M.toLines.obj a) from
  { base := 𝟙 (X.p.obj a)
    map := (e.app a).toLinearMap
    span_range := top_unique fun y _ =>
      Submodule.subset_span ⟨(e.app a).symm y, (e.app a).apply_symm_apply y⟩ }

/-- Isomorphic lines have isomorphic morphisms to the prestack of lines. -/
def Iso.toLines {L M : StackLine X} (e : Iso L M) : L.toLines ⟶ M.toLines where
  app a := e.lineHom a
  naturality _ _ φ := LinePoint.Hom.ext_apply
    ((Category.comp_id (X.p.map φ)).trans (Category.id_comp (X.p.map φ)).symm) (e.naturality φ)
  isHomLift' a := IsHomLift.map (linePrestack k).p (e.lineHom a)

end StackLine

end LanglandsStatement

end
