import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.HomotopyFromInitial
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Lifts of homotopies along left fibrations

A homotopy between the images of two maps under a left fibration lifts to a homotopy of the maps if
it does so at an initial point of the source.

## Main results

* `SatakeTheory.MainEquivalence.exists_homotopy_over`
* `SatakeTheory.MainEquivalence.exists_map_homotopy`: a map over a homotopy.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Homotopies lift** along a left fibration between given maps, if they lift to an edge between
the values at an initial point of the source. -/
theorem exists_homotopy_over {B C S : SSet.{u}} {q : B ⟶ C} (hq : leftFibrations q) {w : S _⦋0⦌}
    (hw : IsStronglyInitial w) {f a : S ⟶ B} {h : S ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ h = f ≫ q)
    (h₁ : ι₁ ≫ h = a ≫ q) (E : Edge (f.app _ w) (a.app _ w))
    (hE : q.app _ E.edge = yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ h)) :
    ∃ H : S ⊗ Δ[1] ⟶ B, ι₀ ≫ H = f ∧ ι₁ ≫ H = a ∧ H ≫ q = h := by
  let e : (Δ[1] : SSet.{u}) ⟶ B := yonedaEquiv.symm E.edge
  have he₀ : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ e = (SSet.const w : Δ[0] ⟶ S) ≫ f :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const E.yonedaEquiv_symm_app_zero).trans
      (SSet.const_comp _ _).symm)
  have he₁ : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ e = (SSet.const w : Δ[0] ⟶ S) ≫ a :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const E.yonedaEquiv_symm_app_one).trans
      (SSet.const_comp _ _).symm)
  have he : e ≫ q = lift (SSet.const w) (𝟙 Δ[1]) ≫ h := yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hE])
  let i : (Δ[0] : SSet.{u}) ⟶ S := SSet.const w
  let j := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have hi : leftAnodyne i := (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ S => leftAnodyne f)
    (SSet.yonedaEquiv_symm_zero w)).mp hw.leftAnodyne
  have : Mono i := by
    have : ∀ m, Mono (i.app m) := fun m => (mono_iff_injective _).2
      fun a b _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  have hb : HigherCat.boundaryOneTensorDesc (i ≫ f) (i ≫ a) = j ▷ Δ[0] ≫ fst _ _ ≫ e := by
    rw [HigherCat.boundary_ι_whiskerRight_comp]
    exact congrArg₂ HigherCat.boundaryOneTensorDesc he₀.symm he₁.symm
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι' _ hi) h (snd _ _ ≫ e)
    ((β_ S _).hom ≫ HigherCat.boundaryOneTensorDesc f a)
    (by
      rw [Category.assoc, he, ← Category.assoc]
      refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
      · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id])
    (by
      have hd : HigherCat.boundaryOneTensorDesc f a ≫ q =
          HigherCat.boundaryOneTensorDesc (f ≫ q) (a ≫ q) := by
        ext n s
        exact apply_ite (q.app n) _ _ _
      have hj : j ▷ S ≫ (β_ Δ[1] S).hom ≫ h =
          HigherCat.boundaryOneTensorDesc (f ≫ q) (a ≫ q) := by
        rw [HigherCat.boundary_ι_whiskerRight_comp, ← h₀, ← h₁]
        rfl
      rw [Category.assoc, hd, ← hj, ← BraidedCategory.braiding_naturality_right_assoc,
        SymmetricCategory.symmetry_assoc])
    (by
      rw [BraidedCategory.braiding_naturality_left_assoc,
        HigherCat.whiskerLeft_boundaryOneTensorDesc, hb, whiskerRight_fst_assoc,
        braiding_hom_fst_assoc, whiskerLeft_snd_assoc])
  obtain ⟨e₀, e₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (K := S) (L := (β_ Δ[1] S).hom ≫ L) (b₀ := f) (b₁ := a) (by
      rw [BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc])
  exact ⟨L, e₀, e₁, hL⟩

/-- **A map with a homotopy**: let `σ` be a left fibration whose source has an initial point that
`r` keeps initial.  A homotopy from `σ` to a map through `r` lifts to one from the identity to a
map through `r`. -/
theorem exists_map_homotopy {k : Type u} [CommRing k] {S E L : Prestack k} {σ : S ⟶ L}
    (hσ : leftFibrations (Hom.points σ)) {w : S.points _⦋0⦌} (hw : IsStronglyInitial w) {r : S ⟶ E}
    (he : IsStronglyInitial ((Hom.points r).app (op ⦋0⦌) w)) (g : E ⟶ L)
    {h : S.points ⊗ Δ[1] ⟶ L.points} (h₀ : ι₀ ≫ h = Hom.points σ)
    (h₁ : ι₁ ≫ h = Hom.points (r ≫ g)) :
    ∃ (v : E ⟶ S) (H : S.points ⊗ Δ[1] ⟶ S.points), v ≫ σ = g ∧ ι₀ ≫ H = 𝟙 _ ∧
      ι₁ ≫ H = Hom.points (r ≫ v) ∧ H ≫ Hom.points σ = h := by
  let c := MapEdge.component h h₀ h₁ w
  obtain ⟨d, hd, hdc⟩ := hσ.exists_lift_edge w c.edge c.src_eq
  have hv₀ : (Hom.points σ).app _ (S.points.δ 0 d) =
      (Hom.points g).app _ ((Hom.points r).app _ w) := by
    rw [δ_naturality_apply, hdc]
    exact c.tgt_eq
  obtain ⟨v, hv, hvw⟩ := hσ.exists_map_of_isStronglyInitial (Hom.points g) he _ hv₀
  have hv' : v ≫ S.obj.hom = E.obj.hom := by
    have h := congrArg (v ≫ ·) (Hom.points_proj σ)
    refine h.symm.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.proj) hv).trans
      (Hom.points_proj g)))
  let v' : E ⟶ S := ObjectProperty.homMk (Over.homMk v hv')
  obtain ⟨H, H₀, H₁, hH⟩ := exists_homotopy_over hσ hw (f := 𝟙 _) (a := Hom.points (r ≫ v'))
    (h₀.trans (Category.id_comp _).symm) (h₁.trans ((congrArg (Hom.points r ≫ ·) hv.symm).trans
      (Category.assoc _ _ _).symm)) (Edge.mk d hd hvw.symm) hdc
  exact ⟨v', H, ObjectProperty.hom_ext _ (Over.OverMorphism.ext hv), H₀, H₁, hH⟩

end SatakeTheory.MainEquivalence
