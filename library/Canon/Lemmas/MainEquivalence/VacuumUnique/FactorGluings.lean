import Canon.Lemmas.MainEquivalence.VacuumFibre.SimpleCoordinates
import Canon.Lemmas.MainEquivalence.VacuumUnique.FactorElements
import Canon.Lemmas.MainEquivalence.VacuumUnique.Gluings
import Canon.Lemmas.MainEquivalence.VacuumUnique.InducedGluing

/-!
# Gluings by root elements along a projection of pinned groups

The projection of a pinned group to a factor takes the gluings of bundles by root elements to such
gluings, in which the root elements of the other roots are left out.  Bundles that are glued by
matching points are matched by a map of bundles for the factor.

## Main results

* `MainEquivalence.VacuumUnique.TorusBundleMap.exists_hom_induced`: maps of bundles.
* `MainEquivalence.VacuumUnique.TorusBundleMap.comap_gluing_left`,
  `MainEquivalence.VacuumUnique.TorusBundleMap.comap_gluing_right`: gluings along a projection.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.BunPicard
open SatakeTheory.MainEquivalence (isogenyHom)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H H' X X' : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X'] {P : Pinning k H X}
  {P' : Pinning k H' X'} {φ : H' →ₐc[k] H} {f : X' →+ X} {g : X →+ X'}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {F' : SchemeTorsor P'.toBorelTorus.torusGroup C}

/-- Bundles glued by matching cocycles are matched by a map of bundles for the factor. -/
theorem TorusBundleMap.exists_hom_induced [Algebra.FiniteType k H'] (q : TorusBundleMap f F F')
    {w : TorusFrame F} {a : BunUnipotentPoint P.toBorelTorus C F}
    {a' : BunUnipotentPoint P'.toBorelTorus C F'}
    {γ : Points k H (a.borel.algebra ⊗[k] w.curve.A)}
    {γ' : Points k H' (a'.borel.algebra ⊗[k] w.curve.A)} (ha : w.IsGluedBy a γ)
    (ha' : (q.frame w).IsGluedBy a' γ') (e : a'.borel.algebra →ₐ[k] a.borel.algebra)
    (hγ : w.curve.GluesSame (pointsMap k H' (Algebra.TensorProduct.map e (.id k w.curve.A)) γ')
      (Points.comap φ γ)) :
    ∃ μ : a'.groupPoint ⟶ (inducedFunctor C (isogenyHom φ)).obj a.groupPoint,
      μ.map = CommAlgCat.ofHom e := by
  have : Algebra.FinitePresentation k H' := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let r := restriction w.cover ((inducedFunctor C (isogenyHom φ)).obj a.groupPoint)
  let r' := restriction w.cover a'.groupPoint
  obtain ⟨θ⟩ := (ha'.isGluedBy_family r').nonempty_hom_of_eq
    ((isGluedBy_induced φ ha r).of_gluesSame hγ) (f := e) rfl
  obtain ⟨t, -⟩ := r'.exists_hom_eq r (f := CommAlgCat.ofHom e) θ
  exact ⟨⟨_, t⟩, rfl⟩

variable [CharZero k] {ι ι' Y Y' : Type u} [AddCommGroup Y] [AddCommGroup Y']
  {D : CellDatum k H ι X Y} {D' : CellDatum k H' ι' X' Y'}

/-- The image of the point of the torus by which sections of a torus bundle differ. -/
theorem TorusBundleMap.comap_tor (q : TorusBundleMap f F F') (h : IsFactor P P' φ f g)
    (hD : D.torus = P.torus) (hD' : D'.torus = P'.torus) (w : TorusFrame F) (R : Type u)
    [CommRing R] [Algebra k R] :
    Points.comap φ (D.tor ((Algebra.TensorProduct.includeRight :
      w.curve.A →ₐ[k] R ⊗[k] w.curve.A).toMonoidHom.comp w.point)) =
        D'.tor ((Algebra.TensorProduct.includeRight :
          w.curve.A →ₐ[k] R ⊗[k] w.curve.A).toMonoidHom.comp (q.frame w).point) := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
  have h₁ : D.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (D'.torus a) := by
    rw [hD, hD', h.torus_apply]
  exact (congrArg (AddMonoidAlgebra.lift k _ X _) h₁).trans
    (AlgHom.congr_fun (lift_comp_mapDomainBialgHom k f _) _)

variable [Algebra.FiniteType k H] {m n : ℕ} {i : Fin m → ι} {i' : Fin n → ι} {R : Type u}
  [CommRing R] [Algebra k R] {w : TorusFrame F} {v : Fin m → w.curve.A} {v' : Fin n → w.curve.A}
  {x : Fin m → R} {x' : Fin n → R}

/-- The image of a gluing whose last root elements map to one. -/
theorem TorusBundleMap.comap_gluing_left (q : TorusBundleMap f F F') (h : IsFactor P P' φ f g)
    (hD : D.torus = P.torus) (hD' : D'.torus = P'.torus) {j : Fin m → ι'} {u : Fin m → w.curve.A}
    (h₁ : ∀ t, Points.comap φ (D.x (i t) (x t ⊗ₜ[k] v t)) = D'.x (j t) (x t ⊗ₜ[k] u t))
    (h₂ : ∀ t, D.P.root (i' t) ∉ Set.range f) :
    Points.comap φ (w.gluing D (Fin.append i i') (Fin.append v v') (Fin.append x x')) =
      (q.frame w).gluing D' j u x := by
  rw [TorusFrame.gluing, TorusFrame.gluing, map_mul, map_list_prod, List.map_ofFn, List.ofFn_add,
    List.prod_append]
  simp only [Function.comp_apply, Fin.append_left', Fin.append_right, h₁]
  rw [List.prod_eq_one (l := List.ofFn fun t => Points.comap φ (D.x (i' t) (x' t ⊗ₜ[k] v' t)))
    fun y hy => ?_, mul_one, q.comap_tor h hD hD']
  obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  exact h.comap_x_eq_one hD (h₂ t) _

/-- The image of a gluing whose first root elements map to one. -/
theorem TorusBundleMap.comap_gluing_right (q : TorusBundleMap f F F') (h : IsFactor P P' φ f g)
    (hD : D.torus = P.torus) (hD' : D'.torus = P'.torus) {j : Fin n → ι'} {u : Fin n → w.curve.A}
    (h₁ : ∀ t, D.P.root (i t) ∉ Set.range f)
    (h₂ : ∀ t, Points.comap φ (D.x (i' t) (x' t ⊗ₜ[k] v' t)) = D'.x (j t) (x' t ⊗ₜ[k] u t)) :
    Points.comap φ (w.gluing D (Fin.append i i') (Fin.append v v') (Fin.append x x')) =
      (q.frame w).gluing D' j u x' := by
  rw [TorusFrame.gluing, TorusFrame.gluing, map_mul, map_list_prod, List.map_ofFn, List.ofFn_add,
    List.prod_append]
  simp only [Function.comp_apply, Fin.append_left', Fin.append_right, h₂]
  rw [List.prod_eq_one (l := List.ofFn fun t => Points.comap φ (D.x (i t) (x t ⊗ₜ[k] v t)))
    fun y hy => ?_, one_mul, q.comap_tor h hD hD']
  obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  exact h.comap_x_eq_one hD (h₁ t) _

end MainEquivalence.VacuumUnique

end
