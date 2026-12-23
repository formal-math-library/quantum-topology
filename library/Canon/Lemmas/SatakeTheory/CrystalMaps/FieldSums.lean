import Canon.Lemmas.LanglandsTheory.PushAmplitude.LinearLift
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Objects over a field are sums of shifts of the unit

Let `O` be a compact object of a triangulated category with coproducts which detects zero objects,
has no arrows between different shifts of itself and has a field as endomorphisms.  Bases of the
arrows from the shifts of `O` to an object exhibit it as the coproduct of these shifts.  So an arrow
`O ⟶ V` that is bijective on arrows from the suspensions of `O` has a sum of desuspensions as
cofibre, and exact functors that preserve sums carry it to an arrow bijective on the arrows from
any object without arrows to such sums.

## Main results

* `SatakeTheory.nonempty_isColimit_of_basis`: the coproduct.
* `SatakeTheory.bijective_comp_map_of_desuspensions`: images of the arrow.
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated LanglandsTheory

open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory

/-- A coproduct, read through isomorphisms of its terms. -/
theorem nonempty_isColimit_cofan_of_iso {C : Type*} [Category* C] {J : Type*} {X X' : J → C} {Z : C}
    (e : ∀ j, X' j ≅ X j) {i : ∀ j, X j ⟶ Z} (h : IsColimit (Cofan.mk Z i)) :
    Nonempty (IsColimit (Cofan.mk Z fun j => (e j).hom ≫ i j)) :=
  ⟨Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc h fun j => (e j).inv ≫ s.inj j)
    (fun s j => by
      have := Cofan.IsColimit.fac h (fun j => (e j).inv ≫ s.inj j) j
      simp_all)
    fun s m hm => Cofan.IsColimit.hom_ext h _ _ fun j => by
      rw [Cofan.IsColimit.fac, Iso.eq_inv_comp]
      simpa using hm j⟩

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] {O : C} {K : Type*} [Field K] {ρ : K →+* End O}
  (hρ : Function.Bijective ρ) (hc : factorsFiniteSums.{w} C O)
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)

include hρ hc hgen hO in
/-- **Bases of the arrows from the shifts of the generator exhibit an object as a coproduct.** -/
theorem nonempty_isColimit_of_basis {V : C} {B : ℤ → Type w}
    (b : ∀ n : ℤ, letI := scalarModule ρ n V; Module.Basis (B n) K (O⟦n⟧ ⟶ V)) :
    Nonempty (IsColimit (Cofan.mk V fun j : Σ n, B n =>
      letI := scalarModule ρ j.1 V; b j.1 j.2)) := by
  let : ∀ n : ℤ, Module K (O⟦n⟧ ⟶ V) := fun n => scalarModule ρ n V
  let F := fun j : Σ n, B n => O⟦j.1⟧
  let π : ∐ F ⟶ V := Sigma.desc fun j => b j.1 j.2
  have key : ∀ (n : ℤ) (c : B n →₀ K), coefficientsArrow ρ B n c ≫ π = (b n).repr.symm c := by
    intro n c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Preadditive.add_comp, ha, hb, map_add]
    | single v a =>
      rw [coefficientsArrow_single, assoc, Sigma.ι_desc, Module.Basis.repr_symm_single]
      rfl
  have : IsIso π := isIso_of_bijective_of_detects (fun n : ℤ => O⟦n⟧)
    (fun a m => ⟨a + m, ⟨(shiftFunctorAdd C a m).app O⟩⟩) hgen π fun n => by
      rw [← Function.Bijective.of_comp_iff _ (bijective_coefficientsArrow ρ hρ
        (fun n => (factorsFiniteSums.{w} C).le_shift n _ hc) hO (B := B) n)]
      exact (congrArg Function.Bijective (funext (key n))).mpr (b n).repr.symm.bijective
  exact ⟨@Cofan.isColimitOfIsIsoSigmaDesc _ _ _ F _ (Cofan.mk V _) this⟩

include hρ hc hgen hO in
/-- An object without arrows from the suspensions of the generator is a coproduct of its
desuspensions. -/
theorem exists_isColimit_desuspensions [LocallySmall.{w} C] {Z : C}
    (hZ : ∀ n : ℤ, 0 ≤ n → ∀ f : O⟦n⟧ ⟶ Z, f = 0) :
    ∃ (J : Type w) (n : J → ℤ) (i : ∀ j, O⟦n j⟧ ⟶ Z), (∀ j, n j < 0) ∧
      Nonempty (IsColimit (Cofan.mk Z i)) := by
  let : ∀ n : ℤ, Module K (O⟦n⟧ ⟶ Z) := fun n => scalarModule ρ n Z
  let b := fun n : ℤ => Module.Free.chooseBasis K (O⟦n⟧ ⟶ Z)
  have : ∀ n, Small.{w} (Module.Free.ChooseBasisIndex K (O⟦n⟧ ⟶ Z)) := fun n =>
    small_of_injective (b n).injective
  refine ⟨Σ n, Shrink.{w} (Module.Free.ChooseBasisIndex K (O⟦n⟧ ⟶ Z)), fun j => j.1, _,
    fun j => ?_, nonempty_isColimit_of_basis hρ hc hgen hO fun n => (b n).reindex (equivShrink _)⟩
  by_contra h
  exact (b j.1).ne_zero ((equivShrink _).symm j.2) (hZ _ (not_lt.1 h) _)

variable {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D]

include hρ hc hgen hO in
/-- **Images of an arrow whose cofibre is a sum of desuspensions.** -/
theorem bijective_comp_map_of_desuspensions [LocallySmall.{w} C] {V : C} {u : O ⟶ V}
    (hu : ∀ n : ℤ, 0 ≤ n → Function.Bijective fun f : O⟦n⟧ ⟶ O => f ≫ u)
    {Θ : C ⥤ D} [Θ.CommShift ℤ] [Θ.IsTriangulated]
    (hΘ : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) Θ) {M : D}
    (hM : ∀ (J : Type w) (n : J → ℤ), (∀ j, n j < 0) → ∀ (T : D) (i : ∀ j, (Θ.obj O)⟦n j⟧ ⟶ T),
      Nonempty (IsColimit (Cofan.mk T i)) → ∀ f : M ⟶ T, f = 0) :
    Function.Bijective fun f : M ⟶ Θ.obj O => f ≫ Θ.map u := by
  have key : ∀ Z : C, (∀ n : ℤ, 0 ≤ n → ∀ f : O⟦n⟧ ⟶ Z, f = 0) → ∀ f : M ⟶ Θ.obj Z, f = 0 := by
    intro Z hZ
    obtain ⟨J, n, i, hn, ⟨hi⟩⟩ := exists_isColimit_desuspensions hρ hc hgen hO hZ
    have := hΘ J
    exact hM J n hn _ _ (nonempty_isColimit_cofan_of_iso
      (fun j => ((Θ.commShiftIso (n j)).app O).symm) (isColimitCofanMkObjOfIsColimit Θ _ i hi))
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle u
  have hZ : ∀ n : ℤ, 0 ≤ n → ∀ f : O⟦n⟧ ⟶ Z, f = 0 := fun n hn f => by
    have h₀ : f ≫ δ = 0 := by
      rcases eq_or_ne n 1 with rfl | h
      · obtain ⟨s, hs⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (f ≫ δ)
        have h₁ : s ≫ u = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by
          rw [Functor.map_comp, hs, assoc, Functor.map_zero,
            show δ ≫ u⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ hT, comp_zero])
        have h₂ : (shiftFunctorZero C ℤ).hom.app O ≫ s = 0 := (hu 0 le_rfl).1 (by
          dsimp only
          rw [assoc, h₁, comp_zero, zero_comp])
        rw [← hs, (cancel_epi ((shiftFunctorZero C ℤ).hom.app O)).1 (h₂.trans comp_zero.symm),
          Functor.map_zero]
      · exact hO _ _ h _
    obtain ⟨f', rfl⟩ := Triangle.coyoneda_exact₃ _ hT f h₀
    obtain ⟨f'', rfl⟩ := (hu n hn).2 f'
    exact (assoc f'' u g).trans ((congrArg (f'' ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans
      comp_zero)
  have hZ' : ∀ n : ℤ, 0 ≤ n → ∀ f : O⟦n⟧ ⟶ Z⟦(-1 : ℤ)⟧, f = 0 := fun n hn f => by
    have h := hZ (n + 1) (by lia) ((shiftFunctorAdd C n 1).hom.app O ≫ f⟦(1 : ℤ)⟧' ≫
      (shiftFunctorCompIsoId C (-1 : ℤ) 1 (neg_add_cancel 1)).hom.app Z)
    refine (shiftFunctor C (1 : ℤ)).map_injective ?_
    simpa using h
  refine ⟨fun a b hab => sub_eq_zero.1 ?_, fun v => ?_⟩
  · obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _
      (Θ.map_distinguished _ (inv_rot_of_distTriang _ hT)) (a - b)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hab))
    exact hc.trans ((congrArg (· ≫ _) (key _ hZ' c)).trans zero_comp)
  · obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ (Θ.map_distinguished _ hT) v (key _ hZ _)
    exact ⟨c, hc.symm⟩

end SatakeTheory

end
