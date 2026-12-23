import Canon.Other.Proofs.FiniteType.Jacobi.BaseChange
import Canon.Other.Proofs.FiniteType.Jacobi.TrivalentAlgebra
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Family
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Pairing

/-!
# Change of coefficients and the operations on legged graphs

Change of coefficients commutes with renaming, uniting, attaching and joining legs. So it is a
ring homomorphism on trivalent graphs, which keeps the degrees and the ideals of high degree.

## Main definitions

* `Canon.FiniteType.TrivalentSpace.mapRingHom`
* `Canon.FiniteType.TruncatedTrivalentAlgebra.mapRingHom`
-/

noncomputable section

namespace Canon.FiniteType

open JacobiModule (mapCoeff)

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

namespace LeggedGraph

variable {A B L L' V J : Type} [Fintype A] [Fintype B] [Fintype L] [Fintype L'] [Fintype J]

/-- Change of coefficients fixes the class of a graph. -/
theorem mapCoeff_cls [Fintype V] (G : LeggedGraph V L) :
    mapCoeff f (cls R G) = cls S G :=
  JacobiModule.mapCoeff_mk _ _ _

/-- A semilinear map on legged graphs is fixed by its values on classes. -/
theorem semilinearMap_ext {M : Type*} [AddCommGroup M] [Module S M]
    {g h : LeggedSpace R L →ₛₗ[f] M}
    (e : ∀ n (G : LeggedGraph (Fin n) L), g (cls R G) = h (cls R G)) : g = h :=
  JacobiModule.semilinearMap_ext fun D hD => by rw [← cls_ofDiagram D hD]; exact e _ _

/-- Change of coefficients commutes with renaming legs. -/
theorem mapCoeff_mapLegsCls (π : L ≃ L') (u : LeggedSpace R L) :
    mapCoeff f (mapLegsCls R π u) = mapLegsCls S π (mapCoeff f u) := by
  refine LinearMap.congr_fun (f := (mapCoeff f).comp (mapLegsCls R π))
    (g := (mapLegsCls S π).comp (mapCoeff f)) (semilinearMap_ext f fun n G => ?_) u
  simp [LinearMap.comp_apply, mapLegsCls_cls, mapCoeff_cls]

/-- Change of coefficients commutes with disjoint union. -/
theorem mapCoeff_unionCls (u : LeggedSpace R A) (v : LeggedSpace R B) :
    mapCoeff f (unionCls R u v) = unionCls S (mapCoeff f u) (mapCoeff f v) := by
  refine LinearMap.congr_fun (f := (mapCoeff f).comp ((unionCls R).flip v))
    (g := ((unionCls S).flip (mapCoeff f v)).comp (mapCoeff f))
    (semilinearMap_ext f fun n G => ?_) u
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, mapCoeff_cls]
  refine LinearMap.congr_fun (f := (mapCoeff f).comp (unionCls R (cls R G)))
    (g := (unionCls S (cls S G)).comp (mapCoeff f)) (semilinearMap_ext f fun m H => ?_) v
  simp [LinearMap.comp_apply, unionCls_cls, mapCoeff_cls]

/-- Change of coefficients commutes with attaching a leg. -/
theorem mapCoeff_attachCls [DecidableEq L] (l : L) (u : LeggedSpace R L) :
    mapCoeff f (attachCls R l u) = attachCls S l (mapCoeff f u) := by
  refine LinearMap.congr_fun (f := (mapCoeff f).comp (attachCls R l))
    (g := (attachCls S l).comp (mapCoeff f)) (semilinearMap_ext f fun n G => ?_) u
  simp [LinearMap.comp_apply, attachCls_cls, attachValue, mapCoeff_cls]

/-- Change of coefficients commutes with grafting. -/
theorem mapCoeff_graftCls {m : ℕ} (p : Fin (m + 1)) (u : LeggedSpace R (Fin (m + 1))) :
    mapCoeff f (graftCls R p u) = graftCls S p (mapCoeff f u) := by
  rw [graftCls_apply, graftCls_apply, mapCoeff_mapLegsCls, mapCoeff_attachCls]

/-- Change of coefficients commutes with joining legs, the value of a circle being changed
along. -/
theorem mapCoeff_joinLegsCls [DecidableEq J] (c : R) {σ : Equiv.Perm J}
    (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j) (u : LeggedSpace R (J ⊕ L)) :
    mapCoeff f (joinLegsCls R c hσ hne u) = joinLegsCls S (f c) hσ hne (mapCoeff f u) := by
  refine LinearMap.congr_fun (f := (mapCoeff f).comp (joinLegsCls R c hσ hne))
    (g := (joinLegsCls S (f c) hσ hne).comp (mapCoeff f)) (semilinearMap_ext f fun n G => ?_) u
  simp [LinearMap.comp_apply, joinLegsCls_cls, joinValue, mapCoeff_cls, map_smulₛₗ]

/-- Change of coefficients commutes with pairing. -/
theorem mapCoeff_pairCls [DecidableEq J] (c : R) (u v : LeggedSpace R J) :
    mapCoeff f (pairCls c u v) = pairCls (f c) (mapCoeff f u) (mapCoeff f v) := by
  simp [pairCls, LinearMap.compr₂_apply, mapCoeff_joinLegsCls, mapCoeff_mapLegsCls,
    mapCoeff_unionCls]

/-- Change of coefficients commutes with the union of a family. -/
theorem mapCoeff_familyCls : ∀ {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)]
    (u : ∀ i, LeggedSpace R (A i)),
    mapCoeff f (familyCls R A u) = familyCls S A fun i => mapCoeff f (u i)
  | 0, A, _, u => by rw [familyCls, familyCls, mapCoeff_mapLegsCls, mapCoeff_cls]
  | k + 1, A, _, u => by
    rw [familyCls_succ, familyCls_succ, mapCoeff_mapLegsCls, mapCoeff_unionCls,
      mapCoeff_familyCls (fun i => A i.succ) fun i => u i.succ]

end LeggedGraph

open LeggedGraph

namespace TrivalentSpace

/-- Change of coefficients commutes with reading a graph without legs as a trivalent one. -/
theorem mapCoeff_ofLegged (u : LeggedSpace R Empty) :
    mapCoeff f (ofLegged u) = ofLegged (mapCoeff f u) := by
  refine LinearMap.congr_fun (f := (mapCoeff f).comp ofLegged)
    (g := ofLegged.comp (mapCoeff f)) (JacobiModule.semilinearMap_ext fun D hD => ?_) u
  simp only [LinearMap.comp_apply, ofLegged, weaken_mk, JacobiModule.mapCoeff_mk]

/-- Change of coefficients commutes with reading a trivalent graph as one without legs. -/
theorem mapCoeff_ofTrivalent (x : TrivalentSpace R) :
    mapCoeff f (ofTrivalent x) = ofTrivalent (mapCoeff f x) := by
  refine LinearMap.congr_fun (f := (mapCoeff f).comp ofTrivalent)
    (g := ofTrivalent.comp (mapCoeff f)) (JacobiModule.semilinearMap_ext fun D hD => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, JacobiModule.mapCoeff_mk, ofTrivalent,
    ofTrivalent]
  refine ((congrArg (mapCoeff f) (weaken_mk _ _ D hD)).trans
    (JacobiModule.mapCoeff_mk f D _)).trans (Eq.symm ?_)
  exact weaken_mk _ _ D hD

end TrivalentSpace

/-- Change of coefficients keeps the empty graph. -/
theorem mapCoeff_trivalentSpace_one : mapCoeff f (1 : TrivalentSpace R) = 1 :=
  (TrivalentSpace.mapCoeff_ofLegged f _).trans (congrArg TrivalentSpace.ofLegged (mapCoeff_cls f _))

namespace TrivalentSpace

/-- Change of coefficients as a ring homomorphism of trivalent graphs. -/
def mapRingHom : TrivalentSpace R →+* TrivalentSpace S where
  toFun := mapCoeff f
  map_one' := mapCoeff_trivalentSpace_one f
  map_mul' x y := by
    simp only [mul_def, disjointUnion, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      mapCoeff_ofLegged, mapCoeff_mapLegsCls, mapCoeff_unionCls, mapCoeff_ofTrivalent]
  map_zero' := map_zero _
  map_add' := map_add _

theorem mapRingHom_apply (x : TrivalentSpace R) : mapRingHom f x = mapCoeff f x := rfl

/-- Change of coefficients keeps the parts of each degree. -/
theorem mapCoeff_degreeProj (k : ℕ) (x : TrivalentSpace R) :
    mapCoeff f (degreeProj R k x) = degreeProj S k (mapCoeff f x) := by
  refine LinearMap.congr_fun (f := (mapCoeff f).comp (degreeProj R k))
    (g := (degreeProj S k).comp (mapCoeff f)) (JacobiModule.semilinearMap_ext fun D hD => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, JacobiModule.mapCoeff_mk,
    show (JacobiModule.mk D hD : TrivalentSpace R) = JacobiModule.mk D trivial from rfl,
    show (JacobiModule.mk D hD : TrivalentSpace S) = JacobiModule.mk D trivial from rfl,
    degreeProj_mk, degreeProj_mk]
  split_ifs
  · exact JacobiModule.mapCoeff_mk _ _ _
  · exact map_zero _

end TrivalentSpace

/-- Change of coefficients keeps the ideal of high degrees. -/
theorem degreeGTIdeal_le_comap (n : ℕ) :
    degreeGTIdeal R n ≤ (degreeGTIdeal S n).comap (TrivalentSpace.mapRingHom f) :=
  Ideal.span_le.2 fun x ⟨D, hD, hx⟩ => Ideal.subset_span
    ⟨D, hD, by rw [← hx]; exact (JacobiModule.mapCoeff_mk f D _).symm⟩

namespace TruncatedTrivalentAlgebra

/-- Change of coefficients as a ring homomorphism of the truncated algebras. -/
def mapRingHom (n : ℕ) : TruncatedTrivalentAlgebra R n →+* TruncatedTrivalentAlgebra S n :=
  Ideal.quotientMap _ (TrivalentSpace.mapRingHom f) (degreeGTIdeal_le_comap f n)

theorem mapRingHom_mk (n : ℕ) (x : TrivalentSpace R) :
    mapRingHom f n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (mapCoeff f x) := rfl

/-- Change of coefficients keeps the parts of each degree of a truncated element. -/
theorem component_mapRingHom (n k : ℕ) (x : TruncatedTrivalentAlgebra R n) :
    component S n k (mapRingHom f n x) = mapCoeff f (component R n k x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mapRingHom_mk]
  show (if k ≤ n then TrivalentSpace.degreeProj S k else 0) (mapCoeff f x) =
    mapCoeff f ((if k ≤ n then TrivalentSpace.degreeProj R k else 0) x)
  split_ifs
  · exact (TrivalentSpace.mapCoeff_degreeProj f k x).symm
  · exact (map_zero _).symm

end TruncatedTrivalentAlgebra

end Canon.FiniteType

end
