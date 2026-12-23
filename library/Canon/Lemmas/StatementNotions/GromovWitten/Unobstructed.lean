import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology
import Canon.Lemmas.StatementNotions.GromovWitten.StableFamily
import Canon.Lemmas.StatementNotions.GromovWitten.TautologicalBaseChange

/-!
# Stable maps of genus zero have no obstructions

The obstructions of a stable map `φ` from a curve `C` to the line lie in `H¹(C, φ^* T)`, where `T`
is the tangent line `O(2)`. A vector field with a double zero at a general point is a map from the
functions to `φ^* T` that is bijective away from one fibre, so it is onto on the first cohomology.
If `C` has genus zero, then both are zero. So the stack of these maps is smooth, of the dimension
`2 d - 2` of its virtual class.

## Main definitions

* `GromovWitten.pullbackTangentLine`: the pull back of the tangent line.

## Main results

* `StatementNotions.GromovWitten.IsStableMap.subsingleton_cohomology_tangent`.
-/

universe w w' u

noncomputable section

open CategoryTheory TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) {ι : Type}
  [LinearOrder ι] [Fintype ι] (U : ι → X.Opens) [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] [X.IsSeparated]

/-- A map of modules that is bijective away from one member of an affine cover is onto on the first
cohomology. So if this is zero for the source, it is for the target. -/
theorem subsingleton_cohomology_one (hU : ⨆ b, U b = ⊤) (haff : ∀ b, IsAffineOpen (U b))
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (ψ : M ⟶ N) (a : ι)
    (hbij : ∀ b ≠ a, ∀ T ≤ U b, Function.Bijective (ψ.app T))
    (hM : Subsingleton (cohomologyModule f M 1)) : Subsingleton (cohomologyModule f N 1) := by
  let SM := (FinsetComplex.complex (cechModuleSystem f U M)).sc' 0 1 2
  let SN := (FinsetComplex.complex (cechModuleSystem f U N)).sc' 0 1 2
  let eM := cohomologyOneIsoCech f U hU haff M
  let eN := cohomologyOneIsoCech f U hU haff N
  let α : SM ⟶ SN := (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map
    (cechComplexMap f U ψ)
  have hother : ∀ (n : ℕ) (s : FinsetComplex.Simplex ι (n + 1)),
      Function.Bijective (ψ.app (s.1.inf U)) := fun n s => by
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne
      (show 1 < s.1.card by rw [s.2]; omega) a
    exact hbij b hba _ (Finset.inf_le hb)
  have hsucc : ∀ n, Function.Bijective
      (FinsetComplex.mapObj (cechModuleSystemMap f U ψ) (n + 1)) := fun n =>
    ⟨fun x y h => cechObj_ext f U fun s => (hother n s).1
      (by rw [← cechComponent_mapObj, ← cechComponent_mapObj, h]), fun y => by
      choose z hz using fun s => (hother n s).2 (cechComponent f U N y s)
      obtain ⟨x, hx⟩ := GradedCech.exists_obj (G := cechModuleSystem f U M)
        fun s => (cechTermEquiv f U M s.1).symm (z s)
      exact ⟨x, cechObj_ext f U fun s => by
        rw [cechComponent_mapObj, cechComponent, hx, AddEquiv.apply_symm_apply, hz]⟩⟩
  have h₂ : Function.Bijective α.τ₂ := hsucc 0
  have h₃ : Function.Injective α.τ₃ := (hsucc 1).1
  have hSM : SM.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    have : Subsingleton SM.homology := eM.toLinearEquiv.symm.toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  have hSN : SN.Exact := by
    rw [ShortComplex.moduleCat_exact_iff] at hSM ⊢
    intro y hy
    obtain ⟨x, rfl⟩ := h₂.2 y
    have hx : SM.g x = 0 := h₃ <| by
      rw [map_zero]
      exact (ConcreteCategory.congr_hom α.comm₂₃ x).symm.trans hy
    obtain ⟨w, rfl⟩ := hSM x hx
    exact ⟨α.τ₁ w, (ConcreteCategory.congr_hom α.comm₁₂ w)⟩
  have : Subsingleton SN.homology :=
    ModuleCat.subsingleton_of_isZero ((ShortComplex.exact_iff_isZero_homology _).1 hSN)
  exact eN.toLinearEquiv.toEquiv.subsingleton

end AlgebraicGeometry.Scheme.Modules

namespace GromovWitten

open AlgebraicGeometry MvPolynomial
open ClassicalLanglands (restrictFun restrictFun_restrictFun cocycleLine cocycleSections)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)

/-- The transition function `(x i / x j) ^ 2` of the tangent line of the line, pulled back to `C`,
for the frames `∂/∂(x 1 / x 0)` and `-∂/∂(x 0 / x 1)`. -/
def tangentTransition (i j : Fin 2) :
    Γ(C, φ ⁻¹ᵁ standardChart k i ⊓ φ ⁻¹ᵁ standardChart k j) :=
  restrictFun (le_inf inf_le_right inf_le_left) (tautologicalTransition φ j i) ^ 2

/-- The **pull back of the tangent line** of the projective line. -/
def pullbackTangentLine : C.Modules :=
  cocycleLine (fun i => φ ⁻¹ᵁ standardChart k i) (tangentTransition φ)

/-- The pull back of the tangent line is invertible. -/
theorem isInvertible_pullbackTangentLine : (pullbackTangentLine φ).IsInvertible := by
  have hone (i : Fin 2) : tangentTransition φ i i = 1 := by
    rw [tangentTransition, tautologicalTransition_self, map_one, one_pow]
  have hmul (i j l : Fin 2) (T : C.Opens) (hi : T ≤ φ ⁻¹ᵁ standardChart k i)
      (hj : T ≤ φ ⁻¹ᵁ standardChart k j) (hl : T ≤ φ ⁻¹ᵁ standardChart k l) :
      restrictFun (le_inf hi hl) (tangentTransition φ i l) =
        restrictFun (le_inf hj hl) (tangentTransition φ j l) *
          restrictFun (le_inf hi hj) (tangentTransition φ i j) := by
    simp only [tangentTransition, map_pow, restrictFun_restrictFun]
    rw [tautologicalTransition_cocycle φ l j i T hl hj hi, mul_pow, mul_comm]
  exact Scheme.Modules.isInvertible_of_isGenerator fun x =>
    let ⟨i, hi⟩ := Opens.mem_iSup.1 ((iSup_preimage_standardChart φ).ge
      (show x ∈ (⊤ : C.Opens) from trivial))
    ⟨_, hi, _, ClassicalLanglands.isFrame_cocycleFrame
      (X := Over.mk (φ ≫ (projectiveLine k).hom)) hone hmul i⟩

/-- A function times the vector field with a double zero at `[1 : c]`. -/
theorem mul_pointValue_mem (c : k) {W : C.Opens} (a : Γ(C, W)) :
    (fun i => restrictFun (inf_le_left : W ⊓ φ ⁻¹ᵁ standardChart k i ≤ W) a *
      restrictFun inf_le_right (pointValue φ c i) ^ 2) ∈
      cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tangentTransition φ) W := by
  intro i j T hW hi hj
  simp only [tangentTransition, map_mul, map_pow, restrictFun_restrictFun]
  rw [isFormValues_pointValue φ c j i T hj hi]
  ring

/-- Multiplication of the vector field with a double zero at `[1 : c]` by functions. -/
def pointField (c : k) :
    Quiver.Hom (V := C.Modules) (SheafOfModules.unit C.ringCatSheaf) (pullbackTangentLine φ) :=
  Scheme.Modules.homOfSections (M := SheafOfModules.unit C.ringCatSheaf)
    (fun W => AddMonoidHom.mk' (fun a : Γ(C, W) => (⟨_, mul_pointValue_mem φ c a⟩ :
        cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tangentTransition φ) W))
      fun a b => Subtype.ext (funext fun i => by
        show restrictFun _ (a + b) * _ = restrictFun _ a * _ + restrictFun _ b * _
        rw [map_add, add_mul]))
    (fun {W V} h a => Subtype.ext (funext fun i => by
      show restrictFun _ (restrictFun h (show Γ(C, W) from a)) * _ =
        restrictFun _ (restrictFun _ (show Γ(C, W) from a) * _)
      rw [map_mul, map_pow, restrictFun_restrictFun, restrictFun_restrictFun,
        restrictFun_restrictFun]))
    fun W r a => Subtype.ext (funext fun i => by
      show restrictFun _ ((show Γ(C, W) from r) * (show Γ(C, W) from a)) * _ =
        restrictFun _ r * (restrictFun _ (show Γ(C, W) from a) * _)
      rw [map_mul, mul_assoc])

/-- Off the fibre multiplication of the vector field by functions is bijective. -/
theorem bijective_pointField_app {c : k} {T : C.Opens} (hT : T ≤ awayFibre φ c) :
    Function.Bijective ((pointField φ c).app T) := by
  have hu (i : Fin 2) : IsUnit (restrictFun (inf_le_right : T ⊓ φ ⁻¹ᵁ standardChart k i ≤ _)
      (pointValue φ c i) ^ 2) :=
    (isUnit_pointValue φ (inf_le_left.trans hT) i inf_le_right).pow 2
  have hcov : ⨆ i, T ⊓ φ ⁻¹ᵁ standardChart k i = T := by
    rw [← inf_iSup_eq, iSup_preimage_standardChart, inf_top_eq]
  refine ⟨fun a b h => ?_, fun s => ?_⟩
  · refine C.sheaf.eq_of_locally_eq' (fun i => T ⊓ φ ⁻¹ᵁ standardChart k i) T
      (fun i => homOfLE inf_le_left) hcov.ge _ _ fun i => (hu i).mul_left_inj.1 ?_
    exact congrFun (congrArg Subtype.val (show (⟨_, mul_pointValue_mem φ c (show Γ(C, T) from a)⟩ :
      cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tangentTransition φ) T) =
        ⟨_, mul_pointValue_mem φ c (show Γ(C, T) from b)⟩ from h)) i
  · let s' : cocycleSections (fun i => φ ⁻¹ᵁ standardChart k i) (tangentTransition φ) T := s
    obtain ⟨a, ha, -⟩ := C.sheaf.existsUnique_gluing' (fun i => T ⊓ φ ⁻¹ᵁ standardChart k i) T
      (fun i => homOfLE inf_le_left) hcov.ge (fun i => s'.1 i * ((hu i).unit⁻¹ : Γ(C, _)ˣ).1)
      fun i j => by
        have hS : T ⊓ φ ⁻¹ᵁ standardChart k i ⊓ (T ⊓ φ ⁻¹ᵁ standardChart k j) ≤ T :=
          inf_le_left.trans inf_le_left
        have hi := (inf_le_left : T ⊓ φ ⁻¹ᵁ standardChart k i ⊓ (T ⊓ φ ⁻¹ᵁ standardChart k j) ≤ _)
          |>.trans inf_le_right
        have hj := (inf_le_right : T ⊓ φ ⁻¹ᵁ standardChart k i ⊓ (T ⊓ φ ⁻¹ᵁ standardChart k j) ≤ _)
          |>.trans inf_le_right
        have hinv (l : Fin 2) (hl : T ⊓ φ ⁻¹ᵁ standardChart k i ⊓ (T ⊓ φ ⁻¹ᵁ standardChart k j) ≤
            T ⊓ φ ⁻¹ᵁ standardChart k l) :
            restrictFun hl ((hu l).unit⁻¹ : Γ(C, _)ˣ).1 *
              restrictFun (hl.trans inf_le_right) (pointValue φ c l) ^ 2 = 1 := by
          have := congrArg (restrictFun hl) (hu l).val_inv_mul
          rwa [map_mul, map_one, map_pow, restrictFun_restrictFun] at this
        show restrictFun inf_le_left (_ * _) = restrictFun inf_le_right (_ * _)
        refine (isUnit_pointValue φ (hS.trans hT) j hj |>.pow 2).mul_left_inj.1 ?_
        rw [map_mul, map_mul, mul_assoc (restrictFun inf_le_right (s'.1 j)), hinv j inf_le_right,
          mul_one, s'.2 i j _ hS hi hj, isFormValues_pointValue φ c j i _ hj hi, mul_pow]
        simp only [tangentTransition, map_pow, restrictFun_restrictFun]
        linear_combination (restrictFun inf_le_left (s'.1 i) *
          restrictFun (le_inf hj hi) (tautologicalTransition φ j i) ^ 2) * hinv i inf_le_left
    refine ⟨a, Subtype.ext (funext fun i => ?_)⟩
    have hi : restrictFun (inf_le_left : T ⊓ φ ⁻¹ᵁ standardChart k i ≤ T) a =
      s'.1 i * ((hu i).unit⁻¹ : Γ(C, _)ˣ).1 := ha i
    show restrictFun _ a * _ = s'.1 i
    rw [hi, mul_assoc, IsUnit.val_inv_mul, mul_one]

variable [IsAlgClosed k] [IsProper (φ ≫ (projectiveLine k).hom)]

/-- A curve over the line has a finite affine cover of which all members but one lie off the fibre
over a suitable point. -/
theorem exists_cover_le_awayFibre (hdim : topologicalKrullDim C ≤ 1) {η : (projectiveLine k).left}
    (hη : IsGenericPoint η Set.univ) : ∃ (c : k) (n : ℕ) (U : Fin (n + 1) → C.Opens),
      ⨆ i, U i = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧ ∀ i : Fin n, U i.succ ≤ awayFibre φ c := by
  have : IsProper φ := .of_comp φ (projectiveLine k).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (φ ≫ (projectiveLine k).hom)
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (φ ≫ (projectiveLine k).hom)
  have : IsNoetherian C := {}
  obtain ⟨c, W, hW⟩ := exists_isFibreChart φ hdim hη
  obtain ⟨S, hS, hScov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (NoetherianSpace.isCompact (awayFibre φ c : Set C))
  have : Fintype S := hS.fintype
  have hS' : ∀ x, x ∈ awayFibre φ c ↔ ∃ V : S, x ∈ V.1.1 := fun x ↦ by
    rw [← SetLike.mem_coe, hScov]
    simp
  refine ⟨c, Fintype.card S, Fin.cons W fun i ↦ ((Fintype.equivFin S).symm i).1.1, ?_,
    Fin.cases hW.isAffineOpen fun i ↦ ((Fintype.equivFin S).symm i).1.2,
    fun i x hx ↦ (hS' x).2 ⟨_, hx⟩⟩
  refine top_le_iff.1 fun x _ ↦ ?_
  suffices hx : x ∈ W ∨ x ∈ awayFibre φ c by
    rcases hx with hx | hx
    · exact Opens.mem_iSup.2 ⟨0, hx⟩
    · obtain ⟨V, hV⟩ := (hS' x).1 hx
      exact Opens.mem_iSup.2 ⟨(Fintype.equivFin S V).succ, by simpa using hV⟩
  by_cases h0 : x ∈ φ ⁻¹ᵁ standardChart k 0
  · rcases hW.cover h0 with hx | hx
    exacts [.inl hx, .inr (.inl (pointValue_zero φ c ▸ hx))]
  obtain ⟨l, hl⟩ := Opens.mem_iSup.1 ((iSup_preimage_standardChart φ).ge
    (show x ∈ (⊤ : C.Opens) from trivial))
  obtain rfl : l = 1 := by fin_cases l <;> simp_all
  refine .inr (.inr ((C.mem_basicOpen _ x hl).2 ?_))
  rw [pointValue, coordinateValue_self, map_sub, map_one]
  refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ fun hu ↦ h0 ?_
  rw [map_mul] at hu
  have h : x ∈ C.basicOpen (coordinateValue φ 0 1) :=
    (C.mem_basicOpen _ x hl).2 (isUnit_of_mul_isUnit_right hu)
  rw [coordinateValue, ← φ.preimage_basicOpen, basicOpen_coordinateRatio_eq] at h
  exact h.2

end GromovWitten

namespace StatementNotions.GromovWitten

open AlgebraicGeometry _root_.GromovWitten

/-- **Stable maps of genus zero have no obstructions**: the first cohomology of the pull back of the
tangent line is zero. -/
theorem IsStableMap.subsingleton_cohomology_tangent {C : Scheme.{0}}
    {φ : C ⟶ (projectiveLine ℂ).left} {d : ℕ} (h : IsStableMap φ 0 d)
    [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] :
    Subsingleton (Scheme.Modules.cohomologyModule (φ ≫ (projectiveLine ℂ).hom)
      (pullbackTangentLine φ) 1) := by
  have := h.isProper
  have := LocallyOfFiniteType.isLocallyNoetherian (φ ≫ (projectiveLine ℂ).hom)
  have : C.IsSeparated := Scheme.Modules.isSeparated_of_spec (φ ≫ (projectiveLine ℂ).hom)
  have : IsNoetherianRing ↑(CommRingCat.of ℂ) := inferInstanceAs (IsNoetherianRing ℂ)
  obtain ⟨η, hη⟩ := exists_isGenericPoint_projectiveLine
  obtain ⟨c, n, U, hU, haff, hle⟩ := exists_cover_le_awayFibre φ h.topologicalKrullDim_le hη
  have := (isInvertible_pullbackTangentLine φ).isQuasicoherent
  have := Scheme.Modules.isQuasicoherent_unit C
  have := Scheme.Modules.finite_cohomology_of_coherent (φ ≫ (projectiveLine ℂ).hom)
    (M := SheafOfModules.unit C.ringCatSheaf)
    ⟨inferInstance, fun V _ ↦ (inferInstance : Module.Finite Γ(C, V) Γ(C, V))⟩ 1
  refine Scheme.Modules.subsingleton_cohomology_one _ U hU haff (pointField φ c) 0
    (fun b hb T hT ↦ ?_) (Module.finrank_zero_iff.1 h.genus)
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hb
  exact bijective_pointField_app φ (hT.trans (hle i))

end StatementNotions.GromovWitten

end
