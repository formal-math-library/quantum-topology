import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Untwist
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InducedDeRhamSections
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Untwisting the de Rham complex of an induced D-module

Let `ρ : Z ⟶ Y` be a morphism over `X`, `P` a module with connection along `X` on `Z` and
`ι : P₀ ⟶ ρ_* P` a map of modules on `Y`, as the Poincaré bundle maps to the direct image of the
universal line bundle with connection. A section of `p'^* N ⊗ P₀` gives one of `ρ_*(p^* N ⊗ P)`.
When on affine opens the monomials in the covariant derivatives along a frame applied to `P₀`
present `P`, this identifies `p'^*(D ⊗ M) ⊗ P₀` with the cokernel of the last differential of
the de Rham complex of `p^*(D ⊗ M) ⊗ P`.

## Main results

* `ClassicalLanglands.pushComparison`: the map.
* `ClassicalLanglands.ConnectionAlong.exists_pushComparison_eq_inducedUnit_add_formsD`,
  `ClassicalLanglands.ConnectionAlong.eq_zero_of_pushComparison_eq_formsD`: its composite to the
  cokernel is bijective on affine opens.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z S : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X) (ρ : Z ⟶ Y)
  {P₀ : Y.left.Modules} {P : Z.left.Modules} (ι : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
  (N : X.left.Modules)

attribute [local instance] sectionsAlgebra

/-- An open of `Y` over an open of `X` has its inverse image over that open. -/
theorem preimage_le_comp_preimage {U : X.left.Opens} {W : Y.left.Opens}
    (h : W ≤ p.left ⁻¹ᵁ U) : ρ.left ⁻¹ᵁ W ≤ (ρ ≫ p).left ⁻¹ᵁ U :=
  fun _ hz => h hz

/-- Functions pulled back in two steps. -/
theorem pullSection_comp_preimage {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
    (r : Γ(X.left, U)) :
    (ρ ≫ p).left.appLE U (ρ.left ⁻¹ᵁ W) (preimage_le_comp_preimage p ρ h) r =
      ρ.left.app W (p.left.appLE U W h r) := by
  have e := Scheme.Hom.appLE_comp_appLE ρ.left p.left U W (ρ.left ⁻¹ᵁ W) h le_rfl
  rw [Scheme.Hom.app_eq_appLE]
  exact (congr($e r)).symm

/-- The map on pairs over one open, before sheafifying. -/
def pushPair (W : Y.left.Opens) (V : RelativeBimodule.Nhds p.left.base W) :
    Γ(P₀, W) →+ Γ(N, V.1) →+ Γ(relativeTensor (ρ ≫ p) N P, ρ.left ⁻¹ᵁ W) :=
  AddMonoidHom.mk'
    (fun t => sheafPair (ρ ≫ p) N P (preimage_le_comp_preimage p ρ V.2) ((ι.app W).hom t))
    fun t t' => AddMonoidHom.ext fun m => by
      refine (congrArg (fun a => sheafPair (ρ ≫ p) N P _ a m) (map_add (ι.app W).hom t t')).trans ?_
      exact (congrArg (Scheme.Modules.sheafificationSection _ _)
        ((moduleBimodule (ρ ≫ p) P).add_tmul (M := N.val)
          ⟨V.1, preimage_le_comp_preimage p ρ V.2⟩ _ _ m)).trans (map_add _ _ _)

/-- The comparison on one open, before sheafifying. -/
def pushComparisonApp (W : Y.left.Opens) :
    (moduleBimodule p P₀).TensorObj N.val W →ₗ[Y.left.ringCatSheaf.obj.obj (op W)]
      ((Scheme.Modules.pushforward ρ.left).obj (relativeTensor (ρ ≫ p) N P)).val.obj (op W) :=
  (moduleBimodule p P₀).lift (RingHom.id _) (fun V => pushPair p ρ ι N W V)
    (fun V a t m => by
      refine (congrArg (fun b => sheafPair (ρ ≫ p) N P (preimage_le_comp_preimage p ρ V.2) b m)
        (ι.app_smul a t)).trans ?_
      exact (congrArg (Scheme.Modules.sheafificationSection _ _)
        ((moduleBimodule (ρ ≫ p) P).smul_tmul (M := N.val)
          (V := ⟨V.1, preimage_le_comp_preimage p ρ V.2⟩) (ρ.left.app W a) _ m).symm).trans
        (Scheme.Modules.sheafificationSection_smul _ _ _ _))
    (fun V r t m => by
      refine (congrArg (fun b => sheafPair (ρ ≫ p) N P (preimage_le_comp_preimage p ρ V.2) b m)
        (ι.app_smul (p.left.appLE V.1 W V.2 r) t)).trans ?_
      refine Eq.trans ?_ (sheafPair_smul (ρ ≫ p) N P (preimage_le_comp_preimage p ρ V.2) r _ m)
      exact congrArg (fun c : Γ(Z.left, ρ.left ⁻¹ᵁ W) =>
        sheafPair (ρ ≫ p) N P (preimage_le_comp_preimage p ρ V.2)
          (c • (show Γ(P, ρ.left ⁻¹ᵁ W) from (ι.app W).hom t)) m)
        (pullSection_comp_preimage p ρ V.2 r).symm)
    fun V V' j t m => congrArg (Scheme.Modules.sheafificationSection _ _)
      ((moduleBimodule (ρ ≫ p) P).tmul_map (M := N.val)
        (⟨V.1, preimage_le_comp_preimage p ρ V.2⟩ : RelativeBimodule.Nhds (ρ ≫ p).left.base _)
        (V' := ⟨V'.1, preimage_le_comp_preimage p ρ V'.2⟩) j _ m).symm

/-- The comparison on pairs. -/
theorem pushComparisonApp_tmul (W : Y.left.Opens) (V : RelativeBimodule.Nhds p.left.base W)
    (t : Γ(P₀, W)) (m : Γ(N, V.1)) :
    pushComparisonApp p ρ ι N W ((moduleBimodule p P₀).tmul (M := N.val) V t m) =
      sheafPair (ρ ≫ p) N P (preimage_le_comp_preimage p ρ V.2) ((ι.app W).hom t) m :=
  (moduleBimodule p P₀).lift_tmul _ _ _ _ _ V t m

/-- The comparison as a map of presheaves. -/
def pushComparisonPresheaf :
    (moduleBimodule p P₀).tensorObj N.val ⟶
      ((Scheme.Modules.pushforward ρ.left).obj (relativeTensor (ρ ≫ p) N P)).val :=
  PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (pushComparisonApp p ρ ι N W.unop).toAddMonoidHom
      naturality := fun W W' i => AddCommGrpCat.hom_ext <|
        (moduleBimodule p P₀).tensor_ext (M := N.val) fun V t m => by
          refine (congrArg (pushComparisonApp p ρ ι N W'.unop)
            ((moduleBimodule p P₀).restrict_tmul (M := N.val) i.unop V t m)).trans ?_
          refine (pushComparisonApp_tmul p ρ ι N W'.unop (RelativeBimodule.nhdsMap i.unop V) _
            m).trans ?_
          refine Eq.trans ?_ (congrArg ((relativeTensor (ρ ≫ p) N P).res
            (ρ.left.preimage_mono i.unop.le)) (pushComparisonApp_tmul p ρ ι N W.unop V t m)).symm
          refine Eq.trans ?_ (Scheme.Modules.res_sheafificationSection _ _ _).symm
          refine congrArg (Scheme.Modules.sheafificationSection _ _) ?_
          refine Eq.trans ?_ ((moduleBimodule (ρ ≫ p) P).restrict_tmul (M := N.val)
            (homOfLE (ρ.left.preimage_mono i.unop.le))
            ⟨V.1, preimage_le_comp_preimage p ρ V.2⟩ _ m).symm
          exact congrArg (fun a => (moduleBimodule (ρ ≫ p) P).tmul (M := N.val)
              ⟨V.1, preimage_le_comp_preimage p ρ (i.unop.le.trans V.2)⟩ a m)
            (PresheafOfModules.naturality_apply ι.val i t) }
    fun W s x => (pushComparisonApp p ρ ι N W.unop).map_smul s x

/-- The map `p'^* N ⊗ P₀ ⟶ ρ_*(p^* N ⊗ P)` of a map `P₀ ⟶ ρ_* P`. -/
def pushComparison : relativeTensor p N P₀ ⟶
    (Scheme.Modules.pushforward ρ.left).obj (relativeTensor (ρ ≫ p) N P) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)).homEquiv
      ((moduleBimodule p P₀).tensorObj N.val)
      ((Scheme.Modules.pushforward ρ.left).obj (relativeTensor (ρ ≫ p) N P))).symm
    (pushComparisonPresheaf p ρ ι N)

/-- The map on sections of the presheaf. -/
theorem pushComparison_sheafificationSection (W : Y.left.Opens)
    (z : (moduleBimodule p P₀).TensorObj N.val W) :
    (pushComparison p ρ ι N).app W
        (Scheme.Modules.sheafificationSection ((moduleBimodule p P₀).tensorObj N.val) W z) =
      pushComparisonApp p ρ ι N W z := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.left.ringCatSheaf.obj)
  have h := (adj.homEquiv ((moduleBimodule p P₀).tensorObj N.val)
    ((Scheme.Modules.pushforward ρ.left).obj (relativeTensor (ρ ≫ p) N P))).apply_symm_apply
      (pushComparisonPresheaf p ρ ι N)
  have h' := (adj.homEquiv_unit ((moduleBimodule p P₀).tensorObj N.val)
    ((Scheme.Modules.pushforward ρ.left).obj (relativeTensor (ρ ≫ p) N P)) _).symm.trans h
  exact congr(($h').app (op W) z)

variable {U : X.left.Opens} {W : Y.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)

/-- `ι` on sections, linear over the functions on `X`. -/
def pushLinear :
    letI := pulledModule p P₀ h
    letI := pulledModule (ρ ≫ p) P (preimage_le_comp_preimage p ρ h)
    Γ(P₀, W) →ₗ[Γ(X.left, U)] Γ(P, ρ.left ⁻¹ᵁ W) :=
  letI := pulledModule p P₀ h
  letI := pulledModule (ρ ≫ p) P (preimage_le_comp_preimage p ρ h)
  { toFun := (ι.app W).hom
    map_add' := map_add _
    map_smul' := fun r t => (ι.app_smul (p.left.appLE U W h r) t).trans
      (congrArg (fun c : Γ(Z.left, ρ.left ⁻¹ᵁ W) =>
          c • (show Γ(P, ρ.left ⁻¹ᵁ W) from (ι.app W).hom t))
        (pullSection_comp_preimage p ρ h r).symm) }

namespace ConnectionAlong

open _root_.ClassicalLanglands.ConnectionAlong

variable {n : ℕ} (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (M : X.left.Modules)

/-- On an induced module the map is `ι` on the second factor. -/
theorem pushComparison_twistSection :
    letI := pulledModule p P₀ h
    letI := pulledModule (ρ ≫ p) P (preimage_le_comp_preimage p ρ h)
    ∀ x : Φ.InducedLeft Γ(M, U) ⊗[Γ(X.left, U)] Γ(P₀, W),
      (pushComparison p ρ ι ((forgetAction X).obj ((induceAction X).obj M))).app W
          (twistSection (P := P₀) Φ hΦ M h x) =
        twistSection (P := P) Φ hΦ M (preimage_le_comp_preimage p ρ h)
          ((pushLinear p ρ ι h).lTensor _ x) := by
  let := pulledModule p P₀ h
  let := pulledModule (ρ ≫ p) P (preimage_le_comp_preimage p ρ h)
  intro x
  let a := twistSection (P := P₀) Φ hΦ M h
  let b := twistSection (P := P) Φ hΦ M (preimage_le_comp_preimage p ρ h)
  let j := ((pushComparison p ρ ι ((forgetAction X).obj ((induceAction X).obj M))).app W).hom
  let l := (pushLinear p ρ ι h).lTensor (Φ.InducedLeft Γ(M, U))
  change j (a x) = b (l x)
  induction x using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg j (map_zero a)).trans (map_zero j)).trans
      ((congrArg b (map_zero l)).trans (map_zero b)).symm
  | add y z hy hz =>
    exact ((congrArg j (map_add a y z)).trans (map_add j _ _)).trans
      ((congrArg₂ (· + ·) hy hz).trans ((congrArg b (map_add l y z)).trans (map_add b _ _)).symm)
  | tmul e t =>
    exact (pushComparison_sheafificationSection p ρ ι _ W
      ((moduleBimodule p P₀).tmul (M := underlyingModule ((induceAction X).obj M)) ⟨U, h⟩ t
        (inducedLeftSection Φ hΦ M e))).trans (pushComparisonApp_tmul p ρ ι _ W ⟨U, h⟩ t _)

variable (F : Fin n → vectorFields X ⊤)
  (hF : ∀ V : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, V) =>
    ∑ j, a j • restrictVectorField (le_top : V ≤ ⊤) (F j))
  (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1) {q : Z ⟶ S}
  (C : ConnectionAlong (ρ ≫ p) q P)

/-- The monomials in the covariant derivatives along the frame on `ι(P₀)` present `P`. -/
def IsMonomialPresentation : Prop :=
  letI := pulledModule p P₀ h
  letI := pulledModule (ρ ≫ p) P (preimage_le_comp_preimage p ρ h)
  Function.Bijective (Φ.rightMonomials
    (C.act_frame_smul Φ hΦ hv (preimage_le_comp_preimage p ρ h))
    (C.act_frame_comm Φ hv (preimage_le_comp_preimage p ρ h)) (pushLinear p ρ ι h))

variable (hι : IsMonomialPresentation p ρ ι h Φ hΦ F hv C) [CharZero k] [Smooth X.hom]
  [M.IsQuasicoherent] [P₀.IsQuasicoherent] [P.IsQuasicoherent]
  (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hρW : IsAffineOpen (ρ.left ⁻¹ᵁ W))

include h Φ hΦ hF hv hι hU hρW

include hW in
/-- A section of `p'^*(D ⊗ M) ⊗ P₀` that gives an exact top form vanishes. -/
theorem eq_zero_of_pushComparison_eq_formsD (y : Γ(tensorSheaf p P₀ ((induceAction X).obj M), W))
    (θ : _)
    (he : RelativeForm.ofFrame (p := ρ ≫ p) (V := ρ.left ⁻¹ᵁ W)
        (N := tensorSheaf (ρ ≫ p) P ((induceAction X).obj M)) F hF
        (fun _ : Set.powersetCard (Fin n) n =>
        ((pushComparison p ρ ι ((forgetAction X).obj ((induceAction X).obj M))).app W y :
          Γ(tensorSheaf (ρ ≫ p) P ((induceAction X).obj M), ρ.left ⁻¹ᵁ W))) =
      (C.tensor ((induceAction X).obj M)).formsD ((ComplexShape.up ℕ).prev n) n
        (ρ.left ⁻¹ᵁ W) θ) :
    y = 0 := by
  let := pulledModule p P₀ h
  let := pulledModule (ρ ≫ p) P (preimage_le_comp_preimage p ρ h)
  let h' := preimage_le_comp_preimage p ρ h
  let D := C.tensor ((induceAction X).obj M)
  have hb := frameBasis_lie_eq_zero F hF Φ hv
  let K := D.sectionsKoszul F hF h' hb
  let u : Set.powersetCard (Fin n) n :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.2 (Fintype.card_fin n)⟩
  let g := D.frameAct F hF h'
  let e := twistSectionEquiv (P := P) h' Φ hΦ M hU hρW
  let E := D.formsKoszulEquiv F hF h' hb (i := n) (m := -1 + 1) (by omega)
  obtain ⟨x, hx⟩ : ∃ x, K.d (-1) (-1 + 1) x =
      E (D.formsD ((ComplexShape.up ℕ).prev n) n (ρ.left ⁻¹ᵁ W) θ) := by
    cases n with
    | zero =>
      refine ⟨0, (map_zero (K.d (-1) (-1 + 1)).hom).trans
        (((congrArg E ?_).trans (map_zero E)).symm)⟩
      exact congr(($(D.deRhamComplexNat.shape ((ComplexShape.up ℕ).prev 0) 0 (by simp))).val.app
        (op (ρ.left ⁻¹ᵁ W)) θ)
    | succ n' =>
      generalize hj : (ComplexShape.up ℕ).prev (n' + 1) = j at θ
      obtain rfl : j = n' := hj.symm.trans (CochainComplex.prev_nat_succ n')
      refine ⟨D.formsKoszulEquiv F hF h' hb (i := j) (m := -1) (by omega) θ, ?_⟩
      rw [D.formsD_succ]
      exact D.formsKoszulEquiv_formDiff F hF h' hb (by omega) θ
  obtain ⟨y', rfl⟩ := (bijective_twistSection (P := P₀) Φ hΦ M h hU hW).2 y
  refine (congrArg (twistSection (P := P₀) Φ hΦ M h)
    (Φ.eq_zero_of_untwist_eq_sum (C.act_frame_smul Φ hΦ hv h') (C.act_frame_comm Φ hv h')
      Γ(M, U) (pushLinear p ρ ι h) hι g e
      (twistSectionEquiv_tensorOp F hF h' Φ hΦ hv C M hU hρW) y'
      (fun j => CochainComplex.koszulSign Finset.univ j •
        CochainComplex.koszulProj n g (D.frameAct_comm F hF h' hb) (-1) (Finset.univ.erase j) x)
      ?_)).trans (map_zero _)
  refine (pushComparison_twistSection p ρ ι h Φ hΦ M y').symm.trans ?_
  refine Eq.trans ?_ ((congr($(CochainComplex.koszul_d_proj n g (D.frameAct_comm F hF h' hb) (-1)
    Finset.univ) x)).trans (by
      rw [DeRhamForm.grpHom_sum_apply]
      exact Finset.sum_congr rfl fun j _ => (map_zsmul (g j).hom _ _).symm))
  refine Eq.trans ?_ (congrArg (CochainComplex.koszulProj n g (D.frameAct_comm F hF h' hb)
    (-1 + 1) Finset.univ) ((congrArg E he).trans hx.symm))
  refine Eq.trans ?_ (D.formsKoszulEquiv_proj F hF h' hb (m := -1 + 1) (by omega) _ u).symm
  let yj : Γ(tensorSheaf (ρ ≫ p) P ((induceAction X).obj M), ρ.left ⁻¹ᵁ W) :=
    (pushComparison p ρ ι ((forgetAction X).obj ((induceAction X).obj M))).app W
      (twistSection (P := P₀) Φ hΦ M h y')
  exact ((ofFrameAt_frame F hF (fun _ => yj) (fullDomain (ρ ≫ p) (ρ.left ⁻¹ᵁ W)) u).trans
    (Scheme.Modules.res_self yj)).symm

omit [P₀.IsQuasicoherent] in
/-- Every top form with values in `p^* M ⊗ P` comes from a section of `p'^*(D ⊗ M) ⊗ P₀` up to
an exact form. -/
theorem exists_pushComparison_eq_inducedUnit_add_formsD
    (ζ : RelativeForm (ρ ≫ p) (relativeTensor (ρ ≫ p) M P) n (ρ.left ⁻¹ᵁ W)) :
    ∃ (y : Γ(tensorSheaf p P₀ ((induceAction X).obj M), W)) (θ : _),
      RelativeForm.ofFrame (p := ρ ≫ p) (V := ρ.left ⁻¹ᵁ W)
        (N := tensorSheaf (ρ ≫ p) P ((induceAction X).obj M)) F hF
        (fun _ : Set.powersetCard (Fin n) n =>
        ((pushComparison p ρ ι ((forgetAction X).obj ((induceAction X).obj M))).app W y :
          Γ(tensorSheaf (ρ ≫ p) P ((induceAction X).obj M), ρ.left ⁻¹ᵁ W))) =
        RelativeForm.mapValues (inducedTensorUnit (ρ ≫ p) P M) ζ +
          (C.tensor ((induceAction X).obj M)).formsD ((ComplexShape.up ℕ).prev n) n
            (ρ.left ⁻¹ᵁ W) θ := by
  let := pulledModule p P₀ h
  let := pulledModule (ρ ≫ p) P (preimage_le_comp_preimage p ρ h)
  let h' := preimage_le_comp_preimage p ρ h
  let D := C.tensor ((induceAction X).obj M)
  have hb := frameBasis_lie_eq_zero F hF Φ hv
  let u : Set.powersetCard (Fin n) n :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.2 (Fintype.card_fin n)⟩
  let g := D.frameAct F hF h'
  let e := twistSectionEquiv (P := P) h' Φ hΦ M hU hρW
  obtain ⟨a, ha⟩ := (bijective_affinePair (ρ ≫ p) M P h' hU hρW).2 (ζ.frameValues F u)
  let z := (TensorProduct.comm Γ(X.left, U) _ _).symm a
  obtain ⟨x', w, hxw⟩ := Φ.exists_untwist_eq_twistBase_add_sum
    (C.act_frame_smul Φ hΦ hv h') (C.act_frame_comm Φ hv h')
    Γ(M, U) (pushLinear p ρ ι h) hι g e
    (twistSectionEquiv_tensorOp F hF h' Φ hΦ hv C M hU hρW) z
  obtain ⟨x, hd⟩ :=
    CochainComplex.exists_koszul_d_proj_eq_sum g (D.frameAct_comm F hF h' hb) w
  let E := D.formsKoszulEquiv F hF h' hb (i := n) (m := -1 + 1) (by omega)
  obtain ⟨θ, hθ⟩ := D.exists_formsKoszulEquiv_formsD F hF h' hb (i := n) (m := -1) (by omega) x
  refine ⟨twistSection (P := P₀) Φ hΦ M h x', θ,
    E.injective (CochainComplex.koszul_ext _ _ fun s hs => ?_)⟩
  obtain rfl : s = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  let pr := CochainComplex.koszulProj n g (D.frameAct_comm F hF h' hb) (-1 + 1) Finset.univ
  have h₁ : e (Φ.twistBase Γ(M, U) z) =
      pr (E (RelativeForm.mapValues (inducedTensorUnit (ρ ≫ p) P M) ζ)) := by
    refine (twistSection_twistBase Φ hΦ M h' z).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    refine (congrArg ((inducedTensorUnit (ρ ≫ p) P M).app (ρ.left ⁻¹ᵁ W)).hom ha).trans ?_
    exact (RelativeForm.frameValues_mapValues F (inducedTensorUnit (ρ ≫ p) P M) ζ u).symm.trans
      (D.formsKoszulEquiv_proj F hF h' hb _ _ u).symm
  refine (D.formsKoszulEquiv_proj F hF h' hb _ _ u).trans ?_
  refine ((ofFrameAt_frame F hF _ (fullDomain (ρ ≫ p) (ρ.left ⁻¹ᵁ W)) u).trans
    (Scheme.Modules.res_self _)).trans ?_
  refine (pushComparison_twistSection p ρ ι h Φ hΦ M x').trans (hxw.trans ?_)
  exact (congrArg₂ (· + ·) h₁ ((congrArg pr hθ).trans hd).symm).trans
    ((congrArg pr (map_add E _ _)).trans (map_add pr.hom _ _)).symm

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
