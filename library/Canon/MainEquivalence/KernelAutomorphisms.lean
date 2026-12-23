import Canon.MainEquivalence.AddedAutomorphisms
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Automorphisms that a morphism of prestacks kills

Let `z : V → E` and `q : E → W` be morphisms of prestacks in groupoids. The automorphisms of the
points `z v` that are trivial in `W` form a functor of groups on `V`. An example are the
automorphisms of a bundle for a parabolic subgroup that comes from the Levi subgroup, which are
trivial on the bundle for the quotient by the unipotent radical. The prestack with these
automorphisms added maps to `E`.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.kernelAutomorphisms`: the functor of groups.
* `DerivedGeometry.ClassicalPrestack.fromKernelAutomorphisms`: the morphism to `E`.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {V E W : ClassicalPrestack k}
  (z : V.toBasedCategory ⥤ᵇ E.toBasedCategory) (q : E.toBasedCategory ⥤ᵇ W.toBasedCategory)

/-- An automorphism of the image of a point that is trivial in `W`. -/
@[ext]
structure KernelAutomorphism (v : V.obj) where
  /-- The automorphism. -/
  hom : z.obj v ⟶ z.obj v
  map_hom : q.map hom = 𝟙 _

namespace KernelAutomorphism

variable {z q}

/-- It lies over the identity of the algebra. -/
theorem map_eq_id {v : V.obj} (n : KernelAutomorphism z q v) : E.p.map n.hom = 𝟙 _ := by
  have h := (Functor.congr_hom q.w n.hom).symm
  rw [Functor.comp_map, n.map_hom, CategoryTheory.Functor.map_id] at h
  exact (cancel_mono (eqToHom (q.w_obj _).symm)).1 (by simpa [← IsIso.eq_inv_comp] using h)

/-- Morphisms over the identity of the algebra are determined after a morphism. -/
theorem eq_of_comp_eq {X : ClassicalPrestack k} {a b : X.obj} (f : a ⟶ b) {m m' : b ⟶ b}
    (hm : X.p.map m = 𝟙 _) (hm' : X.p.map m' = 𝟙 _) (h : f ≫ m = f ≫ m') : m = m' :=
  (X.existsUnique_factor f (f ≫ m') (𝟙 _) (by simp [hm'])).unique ⟨hm, h⟩ ⟨hm', rfl⟩

/-- An automorphism along a morphism of points. -/
theorem existsUnique {v w : V.obj} (f : v ⟶ w) (n : KernelAutomorphism z q v) :
    ∃! m : KernelAutomorphism z q w, z.map f ≫ m.hom = n.hom ≫ z.map f := by
  obtain ⟨m, ⟨hm, hm'⟩, -⟩ := E.existsUnique_factor (z.map f) (n.hom ≫ z.map f) (𝟙 _) (by
    simp [n.map_eq_id])
  refine ⟨⟨m, eq_of_comp_eq (q.map (z.map f)) ?_ (W.p.map_id _) ?_⟩, hm', fun m' h' =>
    KernelAutomorphism.ext (eq_of_comp_eq _ m'.map_eq_id hm (h'.trans hm'.symm))⟩
  · have h := Functor.congr_hom q.w m
    rw [hm] at h
    simpa using h
  · rw [← q.map_comp, hm', q.map_comp, n.map_hom, Category.id_comp, Category.comp_id]

/-- The inverse automorphism. -/
theorem exists_inv {v : V.obj} (n : KernelAutomorphism z q v) :
    ∃ m : KernelAutomorphism z q v, n.hom ≫ m.hom = 𝟙 _ := by
  obtain ⟨m, ⟨hm, hm'⟩, -⟩ := E.existsUnique_factor n.hom (𝟙 _) (𝟙 _) (by simp [n.map_eq_id])
  refine ⟨⟨m, ?_⟩, hm'⟩
  rw [← q.map_id, ← hm', q.map_comp, n.map_hom, Category.id_comp]

instance (v : V.obj) : Mul (KernelAutomorphism z q v) :=
  ⟨fun m n => ⟨n.hom ≫ m.hom, by rw [q.map_comp, m.map_hom, n.map_hom, Category.id_comp]⟩⟩

instance (v : V.obj) : One (KernelAutomorphism z q v) := ⟨𝟙 _, q.map_id _⟩

instance (v : V.obj) : Inv (KernelAutomorphism z q v) := ⟨fun n => n.exists_inv.choose⟩

instance (v : V.obj) : Group (KernelAutomorphism z q v) :=
  .ofLeftAxioms (fun _ _ _ => KernelAutomorphism.ext (Category.assoc _ _ _).symm)
    (fun _ => KernelAutomorphism.ext (Category.comp_id _)) fun n =>
      KernelAutomorphism.ext n.exists_inv.choose_spec

end KernelAutomorphism

/-- **The automorphisms that a morphism of prestacks kills**, as a functor. -/
def kernelAutomorphisms : V.obj ⥤ GrpCat.{u} where
  obj v := .of (KernelAutomorphism z q v)
  map f := GrpCat.ofHom (MonoidHom.mk' (fun n => (n.existsUnique f).choose) fun m n =>
    ((m * n).existsUnique f).unique ((m * n).existsUnique f).choose_spec.1 (by
      change z.map f ≫ (n.existsUnique f).choose.hom ≫ (m.existsUnique f).choose.hom =
        (n.hom ≫ m.hom) ≫ z.map f
      rw [reassoc_of% (n.existsUnique f).choose_spec.1, (m.existsUnique f).choose_spec.1,
        Category.assoc]))
  map_id v := GrpCat.hom_ext (MonoidHom.ext fun n =>
    (n.existsUnique (𝟙 v)).unique (n.existsUnique (𝟙 v)).choose_spec.1 (by
      change z.map (𝟙 v) ≫ n.hom = n.hom ≫ z.map (𝟙 v)
      simp))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun n =>
    (n.existsUnique (f ≫ g)).unique (n.existsUnique (f ≫ g)).choose_spec.1 (by
      have h := ((n.existsUnique f).choose.existsUnique g).choose_spec.1
      change z.map (f ≫ g) ≫ ((n.existsUnique f).choose.existsUnique g).choose.hom =
        n.hom ≫ z.map (f ≫ g)
      rw [z.map_comp, Category.assoc, h, reassoc_of% (n.existsUnique f).choose_spec.1]))

/-- The automorphism along a morphism of points. -/
theorem map_comp_kernelAutomorphisms {v w : V.obj} (f : v ⟶ w) (n : KernelAutomorphism z q v) :
    z.map f ≫ KernelAutomorphism.hom ((kernelAutomorphisms z q).map f n) = n.hom ≫ z.map f :=
  (n.existsUnique f).choose_spec.1

/-- **The morphism of prestacks from that with the automorphisms added.** -/
def fromKernelAutomorphisms :
    (withAutomorphisms (kernelAutomorphisms z q)).toBasedCategory ⥤ᵇ E.toBasedCategory where
  obj a := z.obj a.point
  map f := z.map f.point ≫ KernelAutomorphism.hom f.elem
  map_id a := (congrArg (· ≫ _) (z.map_id _)).trans (Category.id_comp _)
  map_comp {a b c} f g := by
    change z.map (f.point ≫ g.point) ≫ KernelAutomorphism.hom
      ((kernelAutomorphisms z q).map g.point f.elem) ≫ KernelAutomorphism.hom g.elem = _
    rw [z.map_comp, Category.assoc, Category.assoc,
      reassoc_of% map_comp_kernelAutomorphisms z q g.point f.elem]
  w := by
    refine CategoryTheory.Functor.ext (fun a => z.w_obj a.point) fun a b f => ?_
    exact (E.p.map_comp _ _).trans ((congrArg (_ ≫ ·) (KernelAutomorphism.map_eq_id f.elem)).trans
      ((Category.comp_id _).trans (Functor.congr_hom z.w f.point)))

end DerivedGeometry.ClassicalPrestack

end
