/-
Point data from a counting point over a presemisimple source.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Transparent
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.FullyFaithful

/-!
# Point data over a semisimple source

When the 1-morphisms of the source form presemisimple categories, have adjoints and the unit is
simple, a point that sees all 2-morphisms and counts the 2-morphisms between images has only
multiples of its unit as points, a retraction of its unit, and makes the homomorphism faithful; so
it is point data as soon as central 2-morphisms to the image of the identity come from the source.

* `FarTopology.Fusion.exists_smul_unit`: the points of `a` are the multiples of `η`.
* `FarTopology.Fusion.injective_map₂_of_finrank_eq`: faithfulness.
* `FarTopology.Fusion.exists_pointData`: the point data.
-/

universe z w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation UnitTransport

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  (hK : K.toPseudofunctor.IsLinear k) (hMZ : MZ.IsLinear k)
  {a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {η : 𝟙 _ ⟶ a}
  {r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit)} (η_r : K.map₂ η ≫ r = 𝟙 _)

include hK η_r in
/-- **The points of `a` are the multiples of the unit.** -/
theorem exists_smul_unit
    (h₁ : Function.Injective fun φ : 𝟙 MZ.tensorUnit.unit ⟶ a => K.map₂ φ ≫ r)
    (ψ : 𝟙 MZ.tensorUnit.unit ⟶ a) : ∃ c : k, ψ = c • η := by
  obtain ⟨c, hc⟩ := exists_smul_id_map_unit K (K.map₂ ψ ≫ r)
  refine ⟨c, h₁ (hc.trans ?_)⟩
  have := (pointMap hK r (𝟙 MZ.tensorUnit.unit)).map_smul c η
  exact ((congrArg (c • ·) η_r).symm.trans this.symm)

include hK hMZ in
/-- **Counting with a split unit makes the homomorphism faithful.** -/
theorem injective_map₂_of_finrank_eq {retr : a ⟶ 𝟙 _} (hη : η ≫ retr = 𝟙 _) {b b' : Z}
    [IsPresemisimple (b ⟶ b')]
    (hdim : ∀ f f' : b ⟶ b', Module.finrank k (f ⟶ f' ≫ twist MZ a b') =
      Module.finrank k (K.map f ⟶ K.map f'))
    (f f' : b ⟶ b') : Function.Injective fun φ : f ⟶ f' => K.map₂ φ := by
  have := hK.additive b b'
  intro φ ψ h
  by_contra hne
  obtain ⟨S, _, i, hi⟩ := IsPresemisimple.exists_simple_comp_ne_zero (sub_ne_zero.2 hne)
  obtain ⟨q, hq⟩ := exists_retraction_of_simple_source hi
  have h0 : K.map₂ (φ - ψ) = 0 := by
    have e : K.map₂ (φ - ψ) = K.map₂ φ - K.map₂ ψ :=
      (K.toPseudofunctor.mapFunctor b b').map_sub
    rw [e, show K.map₂ φ = K.map₂ ψ from h, sub_self]
  have hS : (𝟙 (K.map S) : K.map S ⟶ K.map S) = 0 := by
    rw [← K.map₂_id, ← hq, Category.assoc, K.map₂_comp, K.map₂_comp, h0, zero_comp, comp_zero]
  have := (hMZ.toLocallyLinear.homFinite b b').finiteDimensional_hom S (S ≫ twist MZ a b')
  have hfin : Module.finrank k (S ⟶ S ≫ twist MZ a b') = 0 := by
    rw [hdim S S]
    have : Subsingleton (K.map S ⟶ K.map S) := ⟨fun u v => by
      rw [← Category.id_comp u, ← Category.id_comp v, hS, zero_comp, zero_comp]⟩
    exact Module.finrank_zero_of_subsingleton
  let e := whiskerLeftIso S (twistId MZ b').symm
  have hu : (ρ_ S).inv ≫ e.hom ≫ S ◁ twist₂ MZ η b' = 0 :=
    (Module.finrank_zero_iff.1 hfin).elim _ _
  have hsplit : ((ρ_ S).inv ≫ e.hom ≫ S ◁ twist₂ MZ η b') ≫
      S ◁ twist₂ MZ retr b' ≫ e.inv ≫ (ρ_ S).hom = 𝟙 S := by
    simp only [Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, ← twist₂_comp, hη, twist₂_id,
      Bicategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  rw [hu, zero_comp] at hsplit
  exact id_nonzero S hsplit.symm

include hK hMZ η_r in
/-- **Point data over a semisimple source.** -/
theorem exists_pointData [∀ b b' : Z, IsPresemisimple (b ⟶ b')]
    [Simple (𝟙 MZ.tensorUnit.unit)] (hadj : HasAdjoints a)
    (hb : ∀ X : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit,
      Function.Bijective fun φ : X ⟶ a => K.map₂ φ ≫ r)
    (hdim : ∀ {b b' : Z} (f f' : b ⟶ b'), Module.finrank k (f ⟶ f' ≫ twist MZ a b') =
      Module.finrank k (K.map f ⟶ K.map f'))
    (hfull : ∀ (f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)
      (θ : K.map f ⟶ K.map (𝟙 MZ.tensorUnit.unit)),
      CellCompatible (K.cell f) (K.cell (𝟙 MZ.tensorUnit.unit)) θ → ∃ π, K.map₂ π = θ) :
    Nonempty (PointData K) := by
  have := hK.additive MZ.tensorUnit.unit MZ.tensorUnit.unit
  have hη0 : η ≠ 0 := fun h => id_map_unit_ne_zero K (by
    rw [← η_r, h]
    exact (congrArg (· ≫ r) ((K.toPseudofunctor.mapFunctor _ _).map_zero _ _)).trans zero_comp)
  obtain ⟨retr, hretr⟩ := exists_retraction_of_simple_source hη0
  obtain ⟨a', ⟨adj⟩⟩ := hadj.2
  exact ⟨{ a := a, a' := a', adj := adj, η := η, retr := retr, η_retr := hretr
           id_ne_zero := id_nonzero _, r := r, η_r := η_r, bijective := hb, full := hfull
           finrank_eq := fun {_ _} => hdim
           faithful := fun b b' => injective_map₂_of_finrank_eq K hK hMZ hretr (fun f f' =>
             hdim f f') }⟩

end FarTopology.Fusion

end
