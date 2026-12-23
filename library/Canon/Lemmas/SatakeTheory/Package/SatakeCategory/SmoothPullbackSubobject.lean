import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleRestriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic

/-!
# Submodules of inverse images along flat morphisms

Let a quasi-coherent D-module `M` receive no non-zero map from one vanishing on a retrocompact
open `O`, so no non-zero section of it vanishes on `O`. Vanishing on `O` is tested by powers of
finitely many functions on an affine open, so flat base change keeps this: the inverse image of `M`
along a flat morphism has no non-zero section vanishing on the preimage of `O`.

## Main results

* `ClassicalLanglands.exists_subobject_of_restrict_eq_zero`
* `ClassicalLanglands.eq_zero_to_transferPullback_of_isZeroOn`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

open scoped TensorProduct

namespace SatakePackage

/-- An element killed by finitely many scalars with no common torsion stays zero after flat base
change. -/
theorem IsBaseChange.eq_zero_of_forall_smul_eq_zero {R B M N : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Module.Flat R B] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module B N] [IsScalarTower R B N] {l : M →ₗ[R] N} (hl : IsBaseChange B l) {ι : Type*}
    [Finite ι] (a : ι → R) (ha : ∀ m : M, (∀ i, a i • m = 0) → m = 0) {x : N}
    (hx : ∀ i, a i • x = 0) : x = 0 := by
  classical
  have := Fintype.ofFinite ι
  let μ : M →ₗ[R] ι → M := LinearMap.pi fun i => a i • LinearMap.id
  have hμ : Function.Injective (μ.lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap μ
      ((injective_iff_map_eq_zero μ).2 fun m hm => ha m fun i => congrFun hm i)
  obtain ⟨z, rfl⟩ := hl.equiv.surjective x
  have key : ∀ (w : B ⊗[R] M) i,
      TensorProduct.piRight R R B (fun _ : ι => M) (μ.lTensor B w) i = a i • w := by
    intro w i
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => simp [μ, TensorProduct.piRight_apply]
    | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq, smul_add]
  have hz : μ.lTensor B z = 0 := by
    refine (TensorProduct.piRight R R B (fun _ : ι => M)).injective (funext fun i => ?_)
    rw [key z, map_zero, Pi.zero_apply]
    refine hl.equiv.injective ?_
    rw [map_zero]
    exact ((hl.equiv.toLinearMap.restrictScalars R).map_smul (a i) z).trans (hx i)
  rw [hμ (hz.trans (map_zero _).symm), map_zero]

end SatakePackage

namespace SatakePackage.SheafOfModules

open _root_.SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K M : SheafOfModules.{u} R} {W V : Opens X} {s : K.over W ⟶ M.over W} [Mono s]

/-- The extended range of the zero map contains the sections vanishing on the open. -/
theorem exists_extendRangeι_app_eq (hs : s = 0) {m : M.val.obj (op V)}
    (hm : M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op m = 0) :
    ∃ y, (extendRangeι s).val.app (op V) y = m := by
  subst hs
  exact ⟨⟨m, 0, (overApp_zero _ _).trans hm.symm⟩, rfl⟩

/-- The extended range of the zero map vanishes on the open. -/
theorem eq_zero_of_le_of_extendRange (hs : s = 0) (hV : V ≤ W)
    (y : (extendRange s).val.obj (op V)) : y = 0 := by
  subst hs
  obtain ⟨x, hx⟩ := y.2
  have h0 : overApp (0 : K.over W ⟶ M.over W) (inf_le_right : V ⊓ W ≤ W) x = 0 := rfl
  have e := congrArg (M.val.map (homOfLE (le_inf le_rfl hV : V ≤ V ⊓ W)).op) (hx.symm.trans h0)
  refine Subtype.ext ?_
  rw [map_zero, ← PresheafOfModules.map_comp_apply] at e
  exact ((ConcreteCategory.congr_hom (M.val.map_id (op V)) y.1).symm.trans
    (congrArg (fun f => M.val.map f y.1) (Subsingleton.elim _ _))).trans e

end SatakePackage.SheafOfModules

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} {O : Y.left.Opens}

/-- The sections vanishing on a retrocompact open form a quasi-coherent subobject vanishing
there. -/
theorem exists_subobject_of_restrict_eq_zero (hM : isQuasicoherentDModule Y M)
    (hO : ∀ A : Y.left.Opens, IsAffineOpen A → IsCompact ((A ⊓ O : Y.left.Opens) : Set Y.left)) :
    ∃ (P : SheafOfModules.{u} (differentialOperatorSheaf Y)) (i : P ⟶ M),
      isQuasicoherentDModule Y P ∧ IsZeroOn P O ∧
        ∀ (V : Y.left.Opens) (m : DSections M V),
          restrictDSection M (inf_le_left : V ⊓ O ≤ V) m = 0 → ∃ y, i.val.app (op V) y = m := by
  let K := kernel (𝟙 M)
  have hK : IsZero K := isZero_kernel_of_mono _
  have hK' : IsZero (K.over O) :=
    (SheafOfModules.isZero_over_iff K).2 fun V _ => subsingleton_of_forall_eq 0 fun x =>
      congr(($(hK.eq_of_src (𝟙 K) 0)).val.app (op V) x)
  let s : K.over O ⟶ M.over O := 0
  have : Mono s := ⟨fun _ _ _ => hK'.eq_of_tgt _ _⟩
  exact ⟨SheafOfModules.extendRange s, SheafOfModules.extendRangeι s,
    isQuasicoherentDModule_extendRange hO s (isQuasicoherentDModule_kernel _ hM hM) hM,
    fun V hV => subsingleton_of_forall_eq 0 (SheafOfModules.eq_zero_of_le_of_extendRange rfl hV),
    fun V m hm => SheafOfModules.exists_extendRangeι_app_eq rfl hm⟩

variable [CharZero k] [Smooth Y.hom] (f : X ⟶ Y) [Flat f.left]

/-- A section of the inverse image over an affine open vanishing on the preimage of the open is
zero. -/
theorem eq_zero_of_restrict_eq_zero (hM : isQuasicoherentDModule Y M) {V : Y.left.Opens}
    (hV : IsAffineOpen V) (hVO : IsCompact ((V ⊓ O : Y.left.Opens) : Set Y.left))
    (hsub : ∀ m : DSections M V, restrictDSection M (inf_le_left : V ⊓ O ≤ V) m = 0 → m = 0)
    {A : X.left.Opens} (hA : IsAffineOpen A) (hAV : A ≤ f.left ⁻¹ᵁ V)
    (s : DSections (transferPullback f M) A)
    (hs : restrictDSection (transferPullback f M) (inf_le_left : A ⊓ f.left ⁻¹ᵁ O ≤ A) s = 0) :
    s = 0 := by
  have : ((forgetAction Y).obj M).IsQuasicoherent := hM
  have : ((forgetAction X).obj (transferPullback f M)).IsQuasicoherent :=
    isQuasicoherent_transferPullback f M hM
  let N := (forgetAction X).obj (transferPullback f M)
  obtain ⟨F, hF⟩ : ∃ F : Finset {g : Γ(Y.left, V) // Y.left.basicOpen g ≤ O},
      ((V ⊓ O : Y.left.Opens) : Set Y.left) ⊆ ⋃ g ∈ F, (Y.left.basicOpen g.1 : Set Y.left) := by
    refine hVO.elim_finite_subcover _ (fun g => (Y.left.basicOpen g.1).2) fun x hx => ?_
    obtain ⟨g, hg, hxg⟩ := hV.exists_basicOpen_le ⟨x, hx.2⟩ hx.1
    exact Set.mem_iUnion.2 ⟨⟨g, hg⟩, hxg⟩
  let φ : Γ(Y.left, V) →+* Γ(X.left, A) := (f.left.appLE V A hAV).hom
  let s' : Γ(N, A) := s
  have htor : ∀ g : F, ∃ n : ℕ, (φ g.1.1) ^ n • s' = 0 := fun g => by
    refine (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := N) hA).exists_torsion _ _ ?_
    have hle : X.left.basicOpen (φ g.1.1) ≤ A ⊓ f.left ⁻¹ᵁ O := by
      rw [Scheme.basicOpen_appLE]
      exact le_inf inf_le_left (inf_le_right.trans (f.left.preimage_mono g.1.2))
    refine Eq.trans (restrictDSection_restrictDSection (inf_le_left : A ⊓ f.left ⁻¹ᵁ O ≤ A)
      hle s).symm ?_
    rw [hs, map_zero]
    rfl
  choose n hn using htor
  obtain ⟨L, hL⟩ := Finite.exists_le n
  let : Algebra Γ(Y.left, V) Γ(X.left, A) := φ.toAlgebra
  let : Module Γ(Y.left, V) Γ(N, A) := Module.compHom _ φ
  have : IsScalarTower Γ(Y.left, V) Γ(X.left, A) Γ(N, A) := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat Γ(Y.left, V) Γ(X.left, A) := f.left.flat_appLE hV hA hAV
  have hb := DModuleMap.isBaseChangeMap_of_bijective
    (bijective_stalkBaseChange_transferUnit f M) hV hA hAV
  let l : Γ((forgetAction Y).obj M, V) →ₗ[Γ(Y.left, V)] Γ(N, A) :=
    { toFun := (restrictDSection (transferPullback f M) hAV).comp ((transferUnit f M).app V)
      map_add' := map_add _
      map_smul' := fun r x => hb.map_smul r x }
  have hl : IsBaseChange Γ(X.left, A) l := hb.isBaseChange rfl l fun _ => rfl
  refine hl.eq_zero_of_forall_smul_eq_zero (fun g : F => g.1.1 ^ L) (fun m hm => ?_) fun g => ?_
  · refine hsub m (dSections_ext_nhds fun x hx => ?_)
    obtain ⟨g, hgF, hxg⟩ := Set.mem_iUnion₂.1 (hF hx)
    refine ⟨Y.left.basicOpen g.1, le_inf (Y.left.basicOpen_le _) g.2, hxg, ?_⟩
    rw [map_zero]
    refine (restrictDSection_restrictDSection _ _ m).trans ?_
    let M' := (forgetAction Y).obj M
    have h0 : M'.res (Y.left.basicOpen_le g.1) (g.1 ^ L • (m : Γ(M', V))) =
        M'.res (Y.left.basicOpen_le g.1) 0 := congrArg _ (hm ⟨g, hgF⟩)
    rw [Scheme.Modules.res_smul, map_pow] at h0
    have hu : IsUnit (Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le g.1)).op g.1) :=
      RingedSpace.isUnit_res_basicOpen Y.left.toRingedSpace g.1
    show (M'.res (Y.left.basicOpen_le g.1) m : Γ(M', Y.left.basicOpen g.1)) = 0
    exact ((hu.pow L).smul_eq_zero).1
      (h0.trans (map_zero (M'.presheaf.map (homOfLE (Y.left.basicOpen_le g.1)).op).hom))
  · show φ (g.1.1 ^ L) • s' = 0
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hL g)
    rw [map_pow, hj, add_comm, pow_add, mul_smul, hn g, smul_zero]

/-- **Inverse images of modules without submodules supported off an open** have none supported
off its preimage. -/
theorem eq_zero_to_transferPullback_of_isZeroOn (hM : isQuasicoherentDModule Y M)
    (hO : ∀ A : Y.left.Opens, IsAffineOpen A → IsCompact ((A ⊓ O : Y.left.Opens) : Set Y.left))
    (hsub : ∀ P, isQuasicoherentDModule Y P → IsZeroOn P O → ∀ i : P ⟶ M, i = 0)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN0 : IsZeroOn N (f.left ⁻¹ᵁ O)) (g : N ⟶ transferPullback f M) : g = 0 := by
  obtain ⟨P, i, hP, hP0, hi⟩ := exists_subobject_of_restrict_eq_zero hM hO
  refine SheafOfModules.hom_ext (PresheafOfModules.Hom.ext (funext fun W => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s => dSections_ext_nhds fun x hx => ?_)
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show f.left x ∈ (⊤ : Y.left.Opens) from trivial)
  obtain ⟨A, hA, hxA, hAW⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ W.unop ⊓ f.left ⁻¹ᵁ V from ⟨hx, hxV⟩)
  have hA₁ : A ≤ W.unop := fun y hy => (hAW hy).1
  have hA₂ : A ≤ f.left ⁻¹ᵁ V := fun y hy => (hAW hy).2
  refine ⟨A, hA₁, hxA, ?_⟩
  refine (PresheafOfModules.naturality_apply g.val (homOfLE hA₁).op s).symm.trans
    ((eq_zero_of_restrict_eq_zero f hM hV (hO V hV) (fun m hm => ?_) hA hA₂ _ ?_).trans
      (map_zero _).symm)
  · obtain ⟨y, rfl⟩ := hi V m hm
    exact congr(($(hsub P hP hP0 i)).val.app (op V) y)
  · refine (PresheafOfModules.naturality_apply g.val
      (homOfLE (inf_le_left : A ⊓ f.left ⁻¹ᵁ O ≤ A)).op _).symm.trans ?_
    have h0 : ∀ z : dSections N (A ⊓ f.left ⁻¹ᵁ O), z = 0 := fun z =>
      @Subsingleton.elim _ (hN0 _ inf_le_right) z 0
    exact (congrArg (g.val.app (op (A ⊓ f.left ⁻¹ᵁ O))) (h0 _)).trans (map_zero _)

end SatakePackage.ClassicalLanglands

end
