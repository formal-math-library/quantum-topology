import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SystemPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowBottom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowPsi

/-!
# The windows in the system of smooth spaces

The monoidal structure on cohomology is built over the system of smooth spaces: there the
compositions of graphs are associative multiplications of the windows, and cohomology gives classes
on the bottom windows out of the functions of the point.

## Main definitions

* `LanglandsSatake.systemBottom`

## Main results

* `LanglandsSatake.isIso_smoothAssocV`
* `LanglandsSatake.isAssociativeMult_systemMult`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SmoothSpace

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k]

/-- The associativity of products of smooth spaces is invertible. -/
theorem isIso_smoothAssocV (P Q R : SmoothSpace k) :
    IsIso ((smoothAssociatorSystem k).assocV P Q R) := by
  let b : P.prod (Q.prod R) ⟶ (P.prod Q).prod R :=
    ⟨(Limits.prod.associator P.toOver Q.toOver R.toOver).inv,
      SmoothSpace.smooth_left (Limits.prod.associator P.toOver Q.toOver R.toOver).symm⟩
  exact ⟨⟨b, SmoothSpace.hom_ext (Iso.hom_inv_id _), SmoothSpace.hom_ext (Iso.inv_hom_id _)⟩⟩

/-- A product of two maps in the system is their product over the field. -/
theorem smoothExternalSystem_tmap_map_eq {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    ((smoothExternalSystem k).tmap f g).map = prod.map f.map g.map := by
  change prod.map f.map (𝟙 Q.toOver) ≫ prod.map (𝟙 U.toOver) g.map = _
  rw [prod.map_map, Category.comp_id, Category.id_comp]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- **The compositions of graphs are associative in the system.** -/
theorem isAssociativeMult_systemMult (ρ : MatrixRealisation k H) :
    PairingWindows.IsAssociativeMult (smoothAssociatorSystem k) (systemMult ρ) :=
  fun a b c e => SmoothSpace.hom_ext <| by
    refine (congrArg₂ (fun u v => u ≫ v ≫ (systemMult ρ a c e).map)
      (smoothAssociatorSystem_assocV _ _ _)
      (smoothExternalSystem_tmap_map_eq (𝟙 _) (systemMult ρ a b c))).trans ?_
    refine (graphComp_assoc ρ a b c e).symm.trans ?_
    exact congrArg (fun v => v ≫ (systemMult ρ a b e).map)
      (smoothExternalSystem_tmap_map_eq (systemMult ρ b c e) (𝟙 (windowSpace ρ a b))).symm

variable {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- The classes of cohomology on the bottom windows, out of the point of the system. -/
abbrev systemBottom [MonoidalCategory (ρ.SatakeCategory P)] :
    PairingWindows.FamilyBottom (space := windowSpace ρ) P ρ γ (systemPoints k) (windowObj ρ P) :=
  fun A b => windowBottom ρ γ hγ (fun b => toPoint (windowSpace ρ 0 b)) A b

end SatakePackage.LanglandsSatake

end
