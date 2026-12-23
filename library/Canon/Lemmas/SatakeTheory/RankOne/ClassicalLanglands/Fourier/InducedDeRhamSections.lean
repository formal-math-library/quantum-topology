import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.InducedKoszul
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.FormsKoszul
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.InducedUnit
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Sections of the de Rham complex of the pullback of an induced D-module

Over affine opens with a frame, the de Rham complex of `p^*(D ⊗ M) ⊗ P` is exact below the top
degree, and in the top degree every form is uniquely a form with values in `p^* M ⊗ P` up to an
exact one.

## Main results

* `ClassicalLanglands.ConnectionAlong.exists_formsD_eq`
* `ClassicalLanglands.ConnectionAlong.exists_inducedUnit_add_formsD`
* `ClassicalLanglands.ConnectionAlong.eq_zero_of_inducedUnit_eq_formsD`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct

namespace SatakeTheory.RankOne.CochainComplex

open _root_.CochainComplex

variable {A : AddCommGrpCat.{u}} {n : ℕ} (f : Fin n → (A ⟶ A))
  (h : ∀ i j, f i ≫ f j = f j ≫ f i)

/-- An element of a Koszul complex is determined by its coordinates. -/
theorem koszul_ext {m : ℤ} {x y : (koszulComplex n f h).X m}
    (e : ∀ s : Finset (Fin n), (s.card : ℤ) = m + n →
      koszulProj n f h m s x = koszulProj n f h m s y) : x = y := by
  have hx := congr($(sum_koszulProj_incl n f h m) x)
  have hy := congr($(sum_koszulProj_incl n f h m) y)
  rw [ClassicalLanglands.DeRhamForm.grpHom_sum_apply] at hx hy
  refine hx.symm.trans (Eq.trans (Finset.sum_congr rfl fun s _ => ?_) hy)
  by_cases hs : (s.card : ℤ) = m + n
  · exact congrArg (koszulIncl n f h m s) (e s hs)
  · simp [koszulProj_eq_zero n f h m s hs]

/-- Every sum of images of the endomorphisms is the top coordinate of a boundary. -/
theorem exists_koszul_d_proj_eq_sum (w : Fin n → A) :
    ∃ x : (koszulComplex n f h).X (-1), koszulProj n f h (-1 + 1) Finset.univ
      ((koszulComplex n f h).d (-1) (-1 + 1) x) = ∑ j, f j (w j) := by
  classical
  let x : (koszulComplex n f h).X (-1) := ∑ j, koszulIncl n f h (-1) (Finset.univ.erase j)
    (koszulSign Finset.univ j • w j)
  have hcard : ∀ j : Fin n, ((Finset.univ.erase j).card : ℤ) = -1 + n := fun j => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have := j.2
    omega
  have hx : ∀ j, koszulProj n f h (-1) (Finset.univ.erase j) x =
      koszulSign Finset.univ j • w j := fun j => by
    rw [map_sum, Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)]
    · exact congr($(koszulIncl_proj n f h (-1) (Finset.univ.erase j) (Finset.univ.erase j)
        (hcard j)) (koszulSign Finset.univ j • w j)).trans (by simp)
    · have el := koszulIncl_proj n f h (-1) (Finset.univ.erase l) (Finset.univ.erase j) (hcard l)
      rw [if_neg fun h' => hl (Finset.erase_injOn Finset.univ (Finset.mem_univ l)
        (Finset.mem_univ j) h')] at el
      exact congr($el _)
  refine ⟨x, (congr($(koszul_d_proj n f h (-1) Finset.univ) x)).trans ?_⟩
  rw [ClassicalLanglands.DeRhamForm.grpHom_sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (congrArg (fun y => koszulSign Finset.univ j • f j y) (hx j)).trans ?_
  rw [map_zsmul, smul_smul, show koszulSign Finset.univ j * koszulSign Finset.univ j = 1
    by simp [koszulSign, ← mul_pow], one_smul]

end SatakeTheory.RankOne.CochainComplex

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ S}

attribute [local instance] sectionsAlgebra

/-- The whole set of indices is the only one of its cardinality. -/
theorem powersetCard_eq_univ {n : ℕ} (s : Set.powersetCard (Fin n) n) : s.1 = Finset.univ :=
  Finset.eq_univ_of_card _ ((Set.powersetCard.mem_iff.1 s.2).trans (Fintype.card_fin n).symm)

namespace ConnectionAlong

open _root_.ClassicalLanglands.ConnectionAlong

variable {N : Z.left.Modules} (C : ConnectionAlong p q N)

/-- A differential of the de Rham complex on sections. -/
def formsD (i j : ℕ) (W : Z.left.Opens) : RelativeForm p N i W →+ RelativeForm p N j W :=
  ((C.deRhamComplexNat.d i j).val.app (op W)).hom.toAddMonoidHom

/-- The differential between successive degrees is the de Rham differential. -/
theorem formsD_succ (i : ℕ) (W : Z.left.Opens) (η : RelativeForm p N i W) :
    C.formsD i (i + 1) W η = C.formDiff i W η :=
  congr(($(show C.deRhamComplexNat.d i (i + 1) = C.deRhamDifferential i from
    CochainComplex.of_d ..)).val.app (op W) η)

variable {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))
  {U : X.left.Opens} {W : Z.left.Opens} (h : W ≤ p.left ⁻¹ᵁ U)
  (hb : ∀ a b, ⁅frameBasis F hF U a, frameBasis F hF U b⁆ = 0)

/-- A Koszul boundary in the degree of the `i`-forms is the differential of a form. -/
theorem exists_formsKoszulEquiv_formsD {i : ℕ} {m : ℤ} (hm : (i : ℤ) = m + 1 + n)
    (x : (C.sectionsKoszul F hF h hb).X m) :
    ∃ θ : RelativeForm p N ((ComplexShape.up ℕ).prev i) W,
      C.formsKoszulEquiv F hF h hb hm (C.formsD ((ComplexShape.up ℕ).prev i) i W θ) =
        (C.sectionsKoszul F hF h hb).d m (m + 1) x := by
  cases i with
  | zero =>
    refine ⟨0, ?_⟩
    have hx : x = 0 := CochainComplex.koszul_ext _ _ fun s hs => by omega
    rw [hx, map_zero, map_zero, map_zero]
  | succ i =>
    generalize hj : (ComplexShape.up ℕ).prev (i + 1) = j
    obtain rfl : j = i := hj.symm.trans (CochainComplex.prev_nat_succ i)
    obtain ⟨θ, rfl⟩ := (C.formsKoszulEquiv F hF h hb (i := j) (m := m) (by omega)).surjective x
    refine ⟨θ, ?_⟩
    rw [formsKoszulEquiv_formDiff, C.formsD_succ]

variable (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
  (hΦ : ∀ r, Φ.coeff r = mulOn X U r)
  (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)

include hv in
/-- The frame commutes over an open where it is a frame of operators. -/
theorem frameBasis_lie_eq_zero (a b : Fin n) :
    ⁅frameBasis F hF U a, frameBasis F hF U b⁆ = 0 := by
  rw [frameBasis_apply, frameBasis_apply]
  exact frame_lie_eq_zero Φ hv a b

variable {P : Z.left.Modules} (C' : ConnectionAlong p q P) (M : X.left.Modules)
  [CharZero k] [Smooth X.hom] [M.IsQuasicoherent] [P.IsQuasicoherent]
  (hU : IsAffineOpen U) (hW : IsAffineOpen W)

/-- The sections of `p^*(D ⊗ M) ⊗ P` in the frame. -/
def twistSectionEquiv :
    letI := pulledModule p P h
    Φ.InducedLeft Γ(M, U) ⊗[Γ(X.left, U)] Γ(P, W) ≃+
      (AddCommGrpCat.of (PullSections p (tensorSheaf p P ((induceAction X).obj M)) h)) :=
  letI := pulledModule p P h
  AddEquiv.ofBijective (twistSection (P := P) Φ hΦ M h)
    (bijective_twistSection Φ hΦ M h hU hW)

/-- The operators of the tensor connection are the covariant derivatives in the frame. -/
theorem twistSectionEquiv_tensorOp (j : Fin n) :
    letI := pulledModule p P h
    ∀ x, twistSectionEquiv h Φ hΦ M hU hW
        (Φ.tensorOp (C'.act_frame_smul Φ hΦ hv h) (Φ.inducedLeft_smul Γ(M, U)) j x) =
      (C'.tensor ((induceAction X).obj M)).frameAct F hF h j
        (twistSectionEquiv h Φ hΦ M hU hW x) := by
  let := pulledModule p P h
  intro x
  refine (C'.twistSection_tensorOp Φ hΦ hv M h j x).trans ?_
  exact congrArg (fun w => (C'.tensor ((induceAction X).obj M)).act h w
    (twistSection (P := P) Φ hΦ M h x)) (frameBasis_apply F hF U j).symm

include F hF h Φ hΦ hv hU hW

/-- Below the top degree closed forms are exact. -/
theorem exists_formsD_eq {i : ℕ} (hi : i < n)
    (η : RelativeForm p (tensorSheaf p P ((induceAction X).obj M)) i W)
    (hη : (C'.tensor ((induceAction X).obj M)).formsD i (i + 1) W η = 0) :
    ∃ θ, (C'.tensor ((induceAction X).obj M)).formsD ((ComplexShape.up ℕ).prev i) i W θ = η := by
  let := pulledModule p P h
  let D := C'.tensor ((induceAction X).obj M)
  have hb := frameBasis_lie_eq_zero F hF Φ hv
  let K := D.sectionsKoszul F hF h hb
  let m : ℤ := (i : ℤ) - n - 1
  let E := D.formsKoszulEquiv F hF h hb (i := i) (m := m + 1) (by omega)
  have hK : K.ExactAt (m + 1) :=
    Φ.exactAt_koszulComplex_twist (C'.act_frame_smul Φ hΦ hv h) (C'.act_frame_comm Φ hv h)
      Γ(M, U) (D.frameAct F hF h) (D.frameAct_comm F hF h hb)
      (twistSectionEquiv (P := P) h Φ hΦ M hU hW)
      (twistSectionEquiv_tensorOp F hF h Φ hΦ hv C' M hU hW)
      (by omega)
  rw [K.exactAt_iff' m (m + 1) (m + 1 + 1) (by simp) (by simp), ShortComplex.ab_exact_iff] at hK
  have hd : K.d (m + 1) (m + 1 + 1) (E η) = 0 := by
    refine (D.formsKoszulEquiv_formDiff F hF h hb (by omega) η).trans ?_
    rw [← D.formsD_succ, hη, map_zero]
  obtain ⟨x, hx⟩ := hK (E η) hd
  obtain ⟨θ, hθ⟩ := D.exists_formsKoszulEquiv_formsD F hF h hb (i := i) (by omega) x
  exact ⟨θ, E.injective (hθ.trans hx)⟩

/-- Every top form is one with values in `p^* M ⊗ P` up to an exact one. -/
theorem exists_inducedUnit_add_formsD
    (η : RelativeForm p (tensorSheaf p P ((induceAction X).obj M)) n W) :
    ∃ (ζ : RelativeForm p (relativeTensor p M P) n W) (θ : _),
      η = RelativeForm.mapValues (inducedTensorUnit p P M) ζ +
        (C'.tensor ((induceAction X).obj M)).formsD ((ComplexShape.up ℕ).prev n) n W θ := by
  let := pulledModule p P h
  let D := C'.tensor ((induceAction X).obj M)
  have hb := frameBasis_lie_eq_zero F hF Φ hv
  let K := D.sectionsKoszul F hF h hb
  let u : Set.powersetCard (Fin n) n :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.2 (Fintype.card_fin n)⟩
  let g := D.frameAct F hF h
  let e := twistSectionEquiv (P := P) h Φ hΦ M hU hW
  obtain ⟨z, w, hzw⟩ := Φ.exists_twistBase_add_sum (C'.act_frame_smul Φ hΦ hv h)
    (C'.act_frame_comm Φ hv h) Γ(M, U) g e
    (twistSectionEquiv_tensorOp F hF h Φ hΦ hv C' M hU hW) (η.frameValues F u)
  let c : Set.powersetCard (Fin n) n → Γ(relativeTensor p M P, W) := fun _ =>
    Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W
      (presheafPairing p M P h (TensorProduct.comm Γ(X.left, U) _ _ z))
  let ζ : RelativeForm p (relativeTensor p M P) n W := RelativeForm.ofFrame F hF c
  obtain ⟨x, hd⟩ :=
    CochainComplex.exists_koszul_d_proj_eq_sum g (D.frameAct_comm F hF h hb) w
  let E := D.formsKoszulEquiv F hF h hb (i := n) (m := -1 + 1) (by omega)
  obtain ⟨θ, hθ⟩ := D.exists_formsKoszulEquiv_formsD F hF h hb (i := n) (m := -1) (by omega) x
  refine ⟨ζ, θ, E.injective (CochainComplex.koszul_ext _ _ fun s hs => ?_)⟩
  obtain rfl : s = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
  let pr := CochainComplex.koszulProj n g (D.frameAct_comm F hF h hb) (-1 + 1) Finset.univ
  have h₁ : e (Φ.twistBase Γ(M, U) z) =
      pr (E (RelativeForm.mapValues (inducedTensorUnit p P M) ζ)) :=
    (twistSection_twistBase Φ hΦ M h z).trans (Eq.trans
      (congrArg ((inducedTensorUnit p P M).app W).hom
        ((ofFrameAt_frame F hF c (fullDomain p W) u).trans (Scheme.Modules.res_self (c u))).symm)
      (D.formsKoszulEquiv_proj F hF h hb _ (RelativeForm.mapValues (inducedTensorUnit p P M) ζ)
        u).symm)
  exact (D.formsKoszulEquiv_proj F hF h hb _ η u).trans (hzw.trans
    ((congrArg₂ (· + ·) h₁ ((congrArg pr hθ).trans hd).symm).trans
      ((congrArg pr (map_add E _ _)).trans (map_add pr.hom _ _)).symm))

/-- A top form with values in `p^* M ⊗ P` that is exact vanishes. -/
theorem eq_zero_of_inducedUnit_eq_formsD (ζ : RelativeForm p (relativeTensor p M P) n W) (θ : _)
    (he : RelativeForm.mapValues (inducedTensorUnit p P M) ζ =
      (C'.tensor ((induceAction X).obj M)).formsD ((ComplexShape.up ℕ).prev n) n W θ) :
    ζ = 0 := by
  let := pulledModule p P h
  let D := C'.tensor ((induceAction X).obj M)
  have hb := frameBasis_lie_eq_zero F hF Φ hv
  let K := D.sectionsKoszul F hF h hb
  let u : Set.powersetCard (Fin n) n :=
    ⟨Finset.univ, Set.powersetCard.mem_iff.2 (Fintype.card_fin n)⟩
  let g := D.frameAct F hF h
  let e := twistSectionEquiv (P := P) h Φ hΦ M hU hW
  let E := D.formsKoszulEquiv F hF h hb (i := n) (m := -1 + 1) (by omega)
  obtain ⟨x, hx⟩ : ∃ x, K.d (-1) (-1 + 1) x =
      E (D.formsD ((ComplexShape.up ℕ).prev n) n W θ) := by
    cases n with
    | zero =>
      refine ⟨0, (map_zero (K.d (-1) (-1 + 1)).hom).trans
        (((congrArg E ?_).trans (map_zero E)).symm)⟩
      exact congr(($(D.deRhamComplexNat.shape ((ComplexShape.up ℕ).prev 0) 0 (by simp))).val.app
        (op W) θ)
    | succ n' =>
      generalize hj : (ComplexShape.up ℕ).prev (n' + 1) = j at θ
      obtain rfl : j = n' := hj.symm.trans (CochainComplex.prev_nat_succ n')
      refine ⟨D.formsKoszulEquiv F hF h hb (i := j) (m := -1) (by omega) θ, ?_⟩
      rw [D.formsD_succ]
      exact D.formsKoszulEquiv_formDiff F hF h hb (by omega) θ
  obtain ⟨a, ha⟩ := (bijective_affinePair p M P h hU hW).2 (ζ.frameValues F u)
  have key := Φ.eq_zero_of_twistBase_eq_sum (C'.act_frame_smul Φ hΦ hv h)
    (C'.act_frame_comm Φ hv h) Γ(M, U) g e
    (twistSectionEquiv_tensorOp F hF h Φ hΦ hv C' M hU hW)
    ((TensorProduct.comm Γ(X.left, U) _ _).symm a)
    (fun j => CochainComplex.koszulSign Finset.univ j •
      CochainComplex.koszulProj n g (D.frameAct_comm F hF h hb) (-1) (Finset.univ.erase j) x) ?_
  · have ha0 : a = 0 := (LinearEquiv.map_eq_zero_iff _).1 key
    apply (RelativeForm.frameEquiv F hF).injective
    funext s
    obtain rfl : s = u := Subtype.ext (powersetCard_eq_univ s)
    rw [map_zero]
    refine ha.symm.trans ?_
    exact (congrArg (fun t => Scheme.Modules.sheafificationSection
      ((moduleBimodule p P).tensorObj M.val) W (presheafPairing p M P h t)) ha0).trans
        ((congrArg _ (map_zero (presheafPairing p M P h))).trans (map_zero _))
  · refine (twistSection_twistBase Φ hΦ M h _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    refine (congrArg ((inducedTensorUnit p P M).app W).hom ha).trans ?_
    refine (RelativeForm.frameValues_mapValues F (inducedTensorUnit p P M) ζ u).symm.trans ?_
    refine (D.formsKoszulEquiv_proj F hF h hb (m := -1 + 1) (by omega) _ u).symm.trans ?_
    refine (congrArg _ ((congrArg E he).trans hx.symm)).trans ?_
    refine (congr($(CochainComplex.koszul_d_proj n g (D.frameAct_comm F hF h hb) (-1)
      Finset.univ) x)).trans ?_
    rw [DeRhamForm.grpHom_sum_apply]
    exact Finset.sum_congr rfl fun j _ => (map_zsmul (g j).hom _ _).symm

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
