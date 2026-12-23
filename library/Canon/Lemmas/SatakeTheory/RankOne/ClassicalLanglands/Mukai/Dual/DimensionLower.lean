import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.PicZeroFibres
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Biextension
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.PoincareKernel
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.TranslationKernel
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The dual abelian variety has at least the dimension of the variety

A line bundle `L` on `A` gives the morphism `A ⟶ B` to any dual which classifies the translates
`t_a^*L ⊗ L⁻¹`. Two rational points with the same image differ by a point fixing `L`; if these are
finite in number the morphism is quasi-finite, so `dim A ≤ dim B`.

## Main results

* `AlgebraicGeometry.LocallyQuasiFinite.of_finite_closedPoints`
* `AlgebraicGeometry.topologicalKrullDim_le_of_locallyQuasiFinite`
* `AlgebraicGeometry.IsDualAbelianVariety.topologicalKrullDim_le_of_finite_fixed`
* `AlgebraicGeometry.IsDualAbelianVariety.topologicalKrullDim_eq`: `dim B = dim A`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules Scheme.LineClass

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A closed map of Jacobson schemes with finitely many closed points in each closed fibre is
locally quasi-finite. -/
theorem LocallyQuasiFinite.of_finite_closedPoints [JacobsonSpace X] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [UniversallyClosed f]
    (hf : ∀ x : X, IsClosed {x} → (f ⁻¹' {f x} ∩ closedPoints X).Finite) :
    LocallyQuasiFinite f := by
  rw [← f.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  obtain ⟨x, hxW, hx⟩ := nonempty_inter_closedPoints (X := X)
    (Z := (f.quasiFiniteLocus : Set X)ᶜ)
    (Set.nonempty_compl.2 fun h ↦ hne (SetLike.coe_injective h))
    f.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  refine hxW ?_
  have hy : IsClosed ({f x} : Set Y) := by simpa using f.isClosedMap _ hx
  have hF : IsClosed (f ⁻¹' {f x}) := hy.preimage f.continuous
  have hcl := closure_inter_closedPoints hF
  have hfin := hf x hx
  have hclosed : IsClosed (f ⁻¹' {f x} ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton (f ⁻¹' {f x} ∩ closedPoints X)]
    exact hfin.isClosed_biUnion fun z hz ↦ hz.2
  rw [hclosed.closure_eq] at hcl
  have : Finite ↥(f ⁻¹' {f x}) := by rw [← hcl]; exact hfin.to_subtype
  have : T1Space ↥(f ⁻¹' {f x}) := ⟨fun z ↦ by
    have hz : IsClosed ({z.1} : Set X) := (hcl.ge z.2).2
    have := hz.preimage continuous_subtype_val (X := ↥(f ⁻¹' {f x}))
    rwa [show Subtype.val ⁻¹' {z.1} = ({z} : Set ↥(f ⁻¹' {f x})) by ext; simp [Subtype.ext_iff]]
      at this⟩
  rw [SetLike.mem_coe, f.mem_quasiFiniteLocus, f.quasiFiniteAt_iff_isOpen_singleton_asFiber,
    ← (f.fiberHomeo (f x)).isOpen_image]
  exact isOpen_discrete _

section Dimension

attribute [local instance] specializationOrder

/-- A locally quasi-finite morphism does not lower the dimension. -/
theorem topologicalKrullDim_le_of_locallyQuasiFinite (f : X ⟶ Y) [LocallyQuasiFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  refine Order.krullDim_le_of_strictMono f fun a b hab ↦ ?_
  obtain ⟨hba, hne⟩ := lt_iff_le_and_ne.1 hab
  refine lt_iff_le_and_ne.2 ⟨(show b ⤳ a from hba).map f.continuous, fun h ↦ hne ?_⟩
  have := isDiscrete_iff_discreteTopology.1 (f.isDiscrete_preimage_singleton (f a))
  have hsp : (⟨b, h.symm⟩ : ↥(f ⁻¹' {f a})) ⤳ ⟨a, rfl⟩ := (subtype_specializes_iff _ _).2 hba
  exact congrArg Subtype.val hsp.eq.symm

end Dimension

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
  {P : RigidifiedLineBundle η[A] B}

/-- **The dual is at least as large**: if some line bundle on `A` is fixed by finitely many
translations only, every dual of `A` has at least the dimension of `A`. -/
theorem IsDualAbelianVariety.topologicalKrullDim_le_of_finite_fixed [CharZero k]
    [IsAbelianVariety B] (hP : IsDualAbelianVariety A B P)
    {L : A.left.Modules} (hL : L.IsInvertible)
    (hfin : {a : 𝟙_ _ ⟶ A | Nonempty ((Scheme.Modules.pullback (GrpObj.mulRight a).hom.left).obj L ≅
      L)}.Finite) :
    topologicalKrullDim A.left ≤ topologicalKrullDim B.left := by
  let Λ : A.left.LineClass := LineClass.mk L hL
  have hpt : ∀ (c : (𝟙_ (Over (Spec (CommRingCat.of k)))).left.LineClass), c = 1 := fun c ↦
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    eq_one_of_subsingleton c
  have hconst : ∀ {S : Over (Spec (CommRingCat.of k))} (a : 𝟙_ _ ⟶ A),
      along (toUnit S ≫ a) Λ = 1 := fun a ↦ by rw [← along_along, hpt (along a Λ), along_one]
  -- the family of the translates
  obtain ⟨N, hN, hNc⟩ := mk_surjective
    (along (fst A A * snd A A) Λ / (along (fst A A) Λ * along (snd A A) Λ))
  obtain ⟨ρ⟩ : Nonempty ((Scheme.Modules.pullback (sectionAlong η[A] A).left).obj N ≅
      SheafOfModules.unit A.left.ringCatSheaf) := by
    have h : along (sectionAlong η[A] A) (LineClass.mk N hN) = 1 := by
      rw [hNc, along_div, along_mul, along_along, along_along, along_along, comp_mul]
      simp only [sectionAlong, lift_fst, lift_snd]
      rw [hconst, _root_.one_mul, ← Hom.one_def, _root_.one_mul, div_self']
    exact mk_eq_one_iff.1 h
  have hfib : ∀ a : 𝟙_ _ ⟶ A, along (A ◁ a) (LineClass.mk N hN) =
      along (fst A (𝟙_ _) * (toUnit _ ≫ a)) Λ / along (fst A (𝟙_ _)) Λ := fun a ↦ by
    rw [hNc, along_div, along_mul, along_along, along_along, along_along, comp_mul,
      whiskerLeft_fst, whiskerLeft_snd, toUnit_unique (snd A (𝟙_ _)) (toUnit _), hconst,
      _root_.mul_one]
  have hpic : HasPicZeroFibres N := by
    refine ClassicalLanglands.hasPicZeroFibres_of_trivial_fibre
      (IsAbelianVariety.bijective_appTop A) hN η[A] (mk_eq_one_iff (hL := hN.pullback _) |>.1 ?_)
    change along (A ◁ η[A]) (LineClass.mk N hN) = 1
    rw [hfib, ← Hom.one_def, _root_.mul_one, div_self']
  obtain ⟨φ, ⟨e, -⟩, -⟩ := hP.universal A ⟨⟨N, hN⟩, ρ⟩ hpic
  have hφ : classAt P (fst A A) (snd A A ≫ φ) = LineClass.mk N hN := by
    rw [← mk_pullback_bundle]
    exact mk_eq_mk_iff.2 ⟨e⟩
  -- points with the same image differ by a point fixing `L`
  have hker : ∀ a a' : 𝟙_ _ ⟶ A, a ≫ φ = a' ≫ φ →
      Nonempty ((Scheme.Modules.pullback (GrpObj.mulRight (a'⁻¹ * a)).hom.left).obj L ≅ L) := by
    intro a a' h
    have h₁ : along (A ◁ a) (LineClass.mk N hN) = along (A ◁ a') (LineClass.mk N hN) := by
      simp only [← hφ, along_classAt, whiskerLeft_fst, whiskerLeft_snd_assoc, h]
    rw [hfib, hfib, div_left_inj] at h₁
    have h₂ := congrArg (along (lift (𝟙 A * (toUnit A ≫ a'⁻¹)) (toUnit A))) h₁
    simp only [along_along, comp_mul, lift_fst, comp_toUnit_assoc] at h₂
    rw [_root_.mul_assoc, _root_.mul_assoc, ← comp_mul, ← comp_mul, inv_mul_cancel, comp_one,
      _root_.mul_one] at h₂
    exact mk_eq_mk_iff.1 (h₂.trans (LineClass.pullback_id Λ))
  -- so the morphism has finite fibres on closed points
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  have : IsProper (φ.left ≫ B.hom) := by rw [Over.w]; infer_instance
  have : IsProper φ.left := IsProper.of_comp φ.left B.hom
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.hom
  let point : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hpoint : ∀ z : A.left, IsClosed {z} → ∃ a : 𝟙_ _ ⟶ A, a.left point = z := fun z hz ↦
    ⟨Over.homMk (pointOfClosedPoint A.hom z hz) (pointOfClosedPoint_comp _ _ _),
      pointOfClosedPoint_apply A.hom z hz point⟩
  have : LocallyQuasiFinite φ.left := by
    refine LocallyQuasiFinite.of_finite_closedPoints φ.left fun z hz ↦ ?_
    obtain ⟨a', ha'⟩ := hpoint z hz
    refine (hfin.image fun b ↦ (a' * b).left point).subset fun z' hz' ↦ ?_
    obtain ⟨a, ha⟩ := hpoint z' hz'.2
    have h : a ≫ φ = a' ≫ φ := Over.OverMorphism.ext (ext_of_apply_closedPoint_eq B.hom
      (Over.w (a ≫ φ)) (Over.w (a' ≫ φ)) (by
        rw [Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact (congrArg φ.left ha).trans (hz'.1.trans (congrArg φ.left ha').symm)))
    refine ⟨_, hker a a' h, ?_⟩
    simp only [mul_inv_cancel_left]
    exact ha
  exact topologicalKrullDim_le_of_locallyQuasiFinite φ.left

/-- An abelian variety in characteristic zero and any of its duals have the same dimension. -/
theorem IsDualAbelianVariety.topologicalKrullDim_eq [CharZero k] [IsAbelianVariety B]
    (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw) {g : ℕ}
    (hg : topologicalKrullDim A.left = g) : topologicalKrullDim B.left = g := by
  obtain ⟨L, hL, hfin⟩ := IsAbelianVariety.exists_isInvertible_finite_translationStabilizer A
  refine le_antisymm (topologicalKrullDim_dual_le P hg hP hT) (hg.symm.trans_le ?_)
  exact hP.topologicalKrullDim_le_of_finite_fixed hL
    (Set.finite_coe_iff.1 hfin)

end SatakeTheory.RankOne.AlgebraicGeometry
