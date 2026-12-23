/-
Central 1-morphisms fixed by the stabiliser of a point come from the source.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.FullyFaithful

/-!
# Preimages modulo the stabiliser of a point

Let `r : U a ⟶ U 1` be a point that sees all 2-morphisms.  The conjugates of `r` separate up to
the stabiliser of `r`, so some 2-morphism back meets the conjugate at `x` in `1` when `x` fixes
`r` and in `0` otherwise.  Hence a central 1-morphism that is a retract of an image, by a
2-morphism fixed by the stabiliser, comes from the source, whether or not the stabiliser is
trivial.

## Main results

* `FarTopology.Fusion.pointStabilizer`: the stabiliser.
* `FarTopology.Fusion.exists_dual_stabiliser`: the dual point.
* `FarTopology.Fusion.PointData.mem_essImage_of_fixed`: the preimage.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation UnitTransport

variable {k : Type z} [Field k] {G : Type} [Group G] [Fintype G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)}
  {a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
  (r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit))
  (h₁ : ∀ X : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit,
    Function.Surjective fun φ : X ⟶ a => K.map₂ φ ≫ r)

omit [Fintype G] in
/-- A conjugate is `r` exactly when its inverse degree gives `r`. -/
theorem pointConj_inv_eq_iff (x : G) : pointConj K r x⁻¹ = r ↔ pointConj K r x = r := by
  suffices h : ∀ y, pointConj K r y = r → pointConj K r y⁻¹ = r from
    ⟨fun hx => inv_inv x ▸ h x⁻¹ hx, h x⟩
  intro y hy
  refine (congrArg (fun t => conj ((K.lift _ _).obj a) ((K.lift _ _).obj (𝟙 _)) y⁻¹ t)
    hy.symm).trans
    ((conj_conj (F := (K.lift _ _).obj a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
      y y⁻¹ r).trans ?_)
  rw [mul_inv_cancel]
  exact conj_one _

/-- The degrees whose conjugation fixes `r`. -/
def pointStabilizer : Subgroup G where
  carrier := {x | pointConj K r x = r}
  one_mem' := conj_one _
  mul_mem' := fun {x y} hx hy =>
    (conj_conj (F := (K.lift _ _).obj a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
      x y r).symm.trans ((congrArg _ hx).trans hy)
  inv_mem' := fun {x} hx => (pointConj_inv_eq_iff r x).2 hx

include h₁ in
/-- A point that sees all 2-morphisms has a dual modulo its stabiliser. -/
theorem exists_dual_stabiliser {η : 𝟙 _ ⟶ a} (hη : K.map₂ η ≫ r = 𝟙 _) :
    ∃ s : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map a, ∀ x : G,
      conj ((K.lift _ _).obj (𝟙 MZ.tensorUnit.unit)) ((K.lift _ _).obj a) x s ≫ r =
        if pointConj K r x = r then 𝟙 _ else 0 := by
  have hr1 : pointConj K r 1 = r := conj_one _
  have hsep : ∀ y, ∃ g : G → k, IsValue K g ∧ g 1 ≠ 0 ∧ (pointConj K r y ≠ r → g y = 0) ∧
      ∀ x x', pointConj K r x = pointConj K r x' → g x = g x' := fun y => by
    by_cases hy : pointConj K r y = r
    · exact ⟨_, isValue_one, one_ne_zero, fun h => absurd hy h, fun _ _ _ => rfl⟩
    obtain ⟨g, hg, hg₁, hgy, hinv⟩ := exists_isValue_separating r hη (x₀ := 1) (y := y)
      (fun h => hy (h.symm.trans hr1))
    exact ⟨g, hg, hg₁, fun _ => hgy, hinv⟩
  choose g hg hg₁ hgy hinv using hsep
  have hprod : ∀ F : Finset G, IsValue K fun x => ∏ y ∈ F, g y x := fun F => by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using isValue_one
    | insert y F hy ih =>
      simp only [Finset.prod_insert hy]
      exact (hg y).mul ih
  obtain ⟨X, u, s, hsu⟩ := hprod Finset.univ
  obtain ⟨φ, rfl⟩ := h₁ X u
  set P : G → k := fun x => ∏ y, g y x
  have hP : ∀ x, P x = if pointConj K r x = r then P 1 else 0 := fun x => by
    split_ifs with hx
    · exact Finset.prod_congr rfl fun y _ => hinv y x 1 (hx.trans hr1.symm)
    · exact Finset.prod_eq_zero (Finset.mem_univ x) (hgy x hx)
  have hP₁ : P 1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun y _ => hg₁ y
  let d : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map a := (P 1)⁻¹ • (s ≫ K.map₂ φ)
  have hd : ∀ x, d ≫ pointConj K r x = if pointConj K r x = r then 𝟙 _ else 0 := fun x => by
    have hc : pointConj K (K.map₂ φ ≫ r) x = K.map₂ φ ≫ pointConj K r x :=
      unique (F := (K.lift _ _).obj X) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
        (related_conj x _) ((Related.of_compatible (K.cell_map₂ φ) _).comp
          (related_conj (F := (K.lift _ _).obj a) (H := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
            x r))
    rw [Linear.smul_comp, Category.assoc, ← hc, hsu x, smul_smul]
    change ((P 1)⁻¹ * P x) • 𝟙 _ = _
    rw [hP x]
    split_ifs
    · rw [inv_mul_cancel₀ hP₁, one_smul]
    · rw [mul_zero, zero_smul]
  refine ⟨d, fun x => ?_⟩
  let F := (K.lift MZ.tensorUnit.unit MZ.tensorUnit.unit).obj (𝟙 MZ.tensorUnit.unit)
  let H := (K.lift MZ.tensorUnit.unit MZ.tensorUnit.unit).obj a
  refine (conj_comp_eq (F := F) (H := H) (K := F) x d r).trans
    ((congrArg (conj F F x) (hd x⁻¹)).trans ?_)
  simp only [pointConj_inv_eq_iff]
  split_ifs
  · exact cellCompatible_iff_conj.1 (CellCompatible.id F.cell) x
  · exact map_zero _

section Preimage

variable [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)] (D : PointData K)

/-- **A retract of an image by a 2-morphism fixed by the stabiliser of the point comes from the
source.** -/
theorem PointData.mem_essImage_of_fixed (hK : K.toPseudofunctor.IsLinear k)
    (hMZ : MZ.IsLinear k) (hG : (Fintype.card G : k) ≠ 0) {b b' : Z}
    [IsIdempotentComplete (b ⟶ b')]
    (t : TwoHalfBraiding.Hom (K.halfBraiding b) (K.halfBraiding b')) {f : b ⟶ b'}
    (e : t.hom ⟶ ((K.lift b b').obj f).hom) (p : ((K.lift b b').obj f).hom ⟶ t.hom)
    (hep : e ≫ p = 𝟙 _)
    (hfix : ∀ x, pointConj K D.r x = D.r → conj t ((K.lift b b').obj f) x e = e) :
    (K.lift b b').essImage t := by
  obtain ⟨s, hs⟩ := exists_dual_stabiliser D.r (fun X => (D.bijective X).2) D.η_r
  let P := D.unitPoint hK hG
  let F := (K.lift b b').obj f
  let W := (K.lift b b').obj (P.extension f)
  let i : t.hom ⟶ W.hom := ∑ x : G, conj t W x (e ≫ P.extensionDual s f)
  let ρ : W.hom ⟶ F.hom := P.extensionPoint f
  let n := (Finset.univ.filter fun x : G => pointConj K D.r x = D.r).card
  have hiρ : i ≫ ρ = (n : k) • e :=
    sum_conj_comp_of_fixed (F := t) (H := F) (K := W) e (P.extensionDual s f) ρ _
      (fun x => P.conj_extensionDual (hs x) f) hfix
  have hn : (n : k) ≠ 0 := by
    let S := pointStabilizer D.r
    have hS : n = Nat.card S := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype _).symm
    obtain ⟨m, hm⟩ := S.card_subgroup_dvd_card
    intro h0
    apply hG
    rw [← Nat.card_eq_fintype_card, hm, Nat.cast_mul, ← hS, h0, zero_mul]
  refine (D.galoisDatum hK hMZ hG b b').mem_essImage_of_retraction hG t
    (cellCompatible_sum_conj t W (e ≫ P.extensionDual s f))
    (p := (n : k)⁻¹ • (ρ ≫ p)) ?_
  refine (Linear.comp_smul (R := k) t.hom W.hom t.hom i _ (ρ ≫ p)).trans ?_
  rw [← Category.assoc, hiρ, Linear.smul_comp, hep, smul_smul, inv_mul_cancel₀ hn, one_smul]

end Preimage

end FarTopology.Fusion

end
