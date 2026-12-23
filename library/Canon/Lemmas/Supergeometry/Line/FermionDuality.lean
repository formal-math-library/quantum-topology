import Canon.Lemmas.Supergeometry.Fock.Duality
import Canon.Lemmas.Supergeometry.Line.FermionExists

/-!
# Duality of the twists of opposite degrees

## Main definitions

* `Supermanifold.FreeFermions.pairing F F' F₀ B`: the pairing of the families of a bordism `B` for
  degrees `n` and `-n`.

## Main results

* `Supermanifold.FreeFermions.exists_duality`: the twists of degrees `n` and `-n` are dual to each
  other.
-/

open TopologicalSpace Filter Topology Module
open scoped Manifold TensorProduct

noncomputable section

namespace SuperCommAlgebra

variable {A : SuperCommAlgebra.{0}} {E E' F G H : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  [AddCommGroup H] [Module ℝ H] {R : E →ₗ[ℝ] E} {R' : E' →ₗ[ℝ] E'} {P : F →ₗ[ℝ] F} {Q : G →ₗ[ℝ] G}
  {β : F →ₗ[ℝ] G →ₗ[ℝ] H}

theorem tensorMul_left_left (hP : ∀ v, P (P v) = v) (hQ : ∀ w, Q (Q w) = w)
    {m : E →ₗ[ℝ] F →ₗ[ℝ] F} {m' : E' →ₗ[ℝ] G →ₗ[ℝ] G} {e : E} {e' : E'} (he : R e = -e)
    (he' : R' e' = -e') (hm : ∀ v, P (m e v) = -m e (P v))
    (h : ∀ v w, β (m e v) (m' e' w) = β (P v) w) (x : A ⊗[ℝ] F) (y : A ⊗[ℝ] G) :
    tensorMul A P β (tensorMul A R m (1 ⊗ₜ e) x) (tensorMul A R' m' (1 ⊗ₜ e') y) =
      tensorMul A P β (tensorParity A P x) y := by
  induction x using tensor_induction hP with
  | h₀ => simp
  | h₁ x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | h a v p q ha hv =>
    induction y using tensor_induction hQ with
    | h₀ => simp
    | h₁ x x' h h' => simp only [map_add, h, h']
    | h b w p' q' hb hw =>
      have h₁ : P (m e v) = (-1 : ℤ) ^ (q + 1) • m e v := by
        rw [hm, hv, map_zsmul, pow_succ, mul_neg_one, neg_smul]
      have h₂ : P (P v) = (-1 : ℤ) ^ q • P v := by rw [hv, map_zsmul, hv]
      rw [tensorMul_tmul m (p := 1) (by rw [he, pow_one, neg_one_smul]) ha,
        tensorMul_tmul m' (p := 1) (by rw [he', pow_one, neg_one_smul]) hb, tensorParity_tmul,
        tensorMul_tmul β h₂ hb, ha, map_zsmul, map_zsmul, LinearMap.smul_apply, one_mul, one_mul,
        one_mul, one_mul, tensorMul_tmul β h₁ hb, h, smul_smul, smul_smul, smul_mul_assoc,
        ← TensorProduct.smul_tmul', smul_smul]
      refine congrArg (· • _) ?_
      have h₃ : (-1 : ℤ) ^ p' * (-1) ^ p' = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      rw [add_one_mul, pow_add]
      linear_combination (-1) ^ p * (-1) ^ (q * p') * h₃

theorem tensorMul_right_right (hP : ∀ v, P (P v) = v) (hQ : ∀ w, Q (Q w) = w)
    {m : F →ₗ[ℝ] E →ₗ[ℝ] F} {m' : G →ₗ[ℝ] E' →ₗ[ℝ] G} {e : E} {e' : E'}
    (hm : ∀ v, P (m v e) = -m (P v) e) (h : ∀ v w, β (m v e) (m' w e') = β v (Q w)) (x : A ⊗[ℝ] F)
    (y : A ⊗[ℝ] G) :
    tensorMul A P β (tensorMul A P m x (1 ⊗ₜ e)) (tensorMul A Q m' y (1 ⊗ₜ e')) =
      tensorMul A P β x (tensorParity A Q y) := by
  induction x using tensor_induction hP with
  | h₀ => simp
  | h₁ x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | h a v p q ha hv =>
    induction y using tensor_induction hQ with
    | h₀ => simp
    | h₁ x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | h b w p' q' hb hw =>
      have h₁ : P (m v e) = (-1 : ℤ) ^ (q + 1) • m v e := by
        rw [hm, hv, map_zsmul, LinearMap.smul_apply, pow_succ, mul_neg_one, neg_smul]
      have h₂ : A.parity (A.parity b) = (-1 : ℤ) ^ p' • A.parity b := by rw [hb, map_zsmul, hb]
      rw [tensorMul_tmul_one, tensorMul_tmul_one, tensorParity_tmul, tensorMul_tmul β hv h₂,
        tensorMul_tmul β h₁ hb, h, hb, mul_smul_comm, ← TensorProduct.smul_tmul', smul_smul,
        ← pow_add, add_one_mul]

end SuperCommAlgebra

namespace Supermanifold

open LineBordism LineFamily FurtherTheory

variable {S S' : Supermanifold.{0}}

/-- The pairing of the Fock spaces for opposite degrees. -/
def LineBordism.fockDual {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) (n : ℤ) :
    LocalSystem.Product (B.fockSystem n) (B.fockSystem (-n)) (B.fockSystem 0) where
  app s := (B.pieces s).dual n
  app_parity s := (B.pieces s).parity_dual n
  isFlat_app s := by
    filter_upwards [B.eventually_exists_isTransport s] with t ⟨φ, hφ⟩ v w
    refine Eq.trans ?_ (LinearMap.congr_fun (hφ.transport_eq 0) _).symm
    refine Eq.trans ?_ (hφ.isIso.dual_map n v w).symm
    exact congrArg₂ ((B.pieces t).dual n · ·) (LinearMap.congr_fun (hφ.transport_eq n) v)
      (LinearMap.congr_fun (hφ.transport_eq (-n)) w)

theorem ModuleSheaf.IsBasis.map {V W : ModuleSheaf S} {N : Opens S.space} {ι : Type} [Fintype ι]
    {e : ι → V.sections N} (he : V.IsBasis e) {L : ModuleSheaf.Operator V W}
    (h : ∀ U, IsHomeomorph (L.app U)) : W.IsBasis fun i => L.app N (e i) := fun U hU => by
  let := functionsTopology S U
  refine (congrArg IsHomeomorph (funext fun a => ?_)).mp ((h U).comp (he U hU))
  simp only [Function.comp_apply, Fintype.linearCombination_apply, map_sum, L.map_smul, L.natural]

theorem map_fockDual {f : Hom S' S} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
    {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ : LineBordism.Map f B' B}
    (h : φ.IsFibrewise) (n : ℤ) {U : Opens S.space} (x : (B.fockSystem n).sections U)
    (y : (B.fockSystem (-n)).sections U) :
    ((flatCliffordTwist 0).map φ h).pullback U ((B.fockDual n).mul U x y) =
      (B'.fockDual n).mul _ (((flatCliffordTwist n).map φ h).pullback U x)
        (((flatCliffordTwist (-n)).map φ h).pullback U y) :=
  LocalSystem.Map.pullback_mul (fun t v w => Fock.Iso.symm_map_eq
    (((h.pieces t).dual_map n _ _).trans (congrArg₂ ((B.pieces (f t)).dual n · ·)
      (Fock.Iso.map_symm_map _ v) (Fock.Iso.map_symm_map _ w)))) x y

instance LineObject.isEmpty_point (Y : LineObject S) [IsEmpty Y.core.space] (s : S.space) :
    IsEmpty (Y.points s).Point :=
  ⟨fun p => Quotient.ind (motive := fun _ => False) (fun a => isEmptyElim a.1.point.2.choose) p⟩

theorem LineBordism.isTensor_fockDual {Y₀ Y₁ : LineObject S} [IsEmpty Y₀.core.space]
    [IsEmpty Y₁.core.space] (B : LineBordism Y₀ Y₁) (n : ℤ) : (B.fockDual n).onSections.IsTensor :=
  LocalSystem.Product.isTensor_onSections fun s => (B.pieces s).bijective_dual n

namespace LineBordism.MovingFrame

variable {n : ℤ} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁} {U : Opens S.space}

/-- The moving frame for the opposite degree. -/
def opposite (p : B.MovingFrame n.natAbs U) : B.MovingFrame (-n).natAbs U :=
  (p.1.cast (Int.natAbs_neg n).symm, p.2)

theorem exists_wedge_eq (p : Y₁.refl.MovingFrame n.natAbs U) (s : U) :
    ∃ q : (Y₁.points s.1).Point, wedge [p] s = Fock.Pieces.toSpace _ (ExteriorAlgebra.ι ℝ
        (.of (((Y₁.refl.pieces s.1).copies n).target ⟨p.1, q⟩))) ∧
      wedge [p.opposite] s = Fock.Pieces.toSpace _ (ExteriorAlgebra.ι ℝ
        (.of (((Y₁.refl.pieces s.1).copies (-n)).target ⟨p.opposite.1, q⟩))) := by
  obtain ⟨a, ha, -, hp⟩ := p.exists_target_eq s
  have hq : p.opposite.piece s = ((Y₁.refl.pieces s.1).copies (-n)).target
      ⟨p.opposite.1, (fibreComponent a ha : Y₁.SpinComponents (Set.range Y₁.incl) s)⟩ :=
    congrArg (Sigma.mk p.opposite.1) (eq_of_heq (Sigma.mk.inj hp).2).symm
  refine ⟨(fibreComponent a ha : Y₁.SpinComponents (Set.range Y₁.incl) s), ?_, ?_⟩
  · rw [hp]
    exact congrArg (Fock.Pieces.toSpace _) (mul_one _)
  · rw [← hq]
    exact congrArg (Fock.Pieces.toSpace _) (mul_one _)

/-- Inserting the same frame from the left on both sides of the pairing has no effect. -/
theorem dual_fock_left (p : Y₁.refl.MovingFrame n.natAbs U) (s : U) (x : B.Fock n s.1)
    (y : B.Fock (-n) s.1) :
    (B.fockDual n).app s.1 (B.isGluing_reflRight.fock n s.1 (wedge [p] s) x)
      (B.isGluing_reflRight.fock (-n) s.1 (wedge [p.opposite] s) y) =
        (B.fockDual n).app s.1 (Fock.Pieces.parity _ x) y := by
  obtain ⟨q, h, h'⟩ := p.exists_wedge_eq s
  have hr (m : ℤ) : ∀ x, Fock.copy m (spinMap B.isGluing_reflRight.1.1 s.1) x = x := by
    rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (B.reflRight_pieces s.1 x)
  rw [h, h']
  refine Eq.trans (congrArg₂ ((B.pieces s.1).dual n · ·)
    (((B.isGluing_reflRight.pieces s.1).copies n).glue_target_left (hr n) ⟨p.1, q⟩ x)
    (((B.isGluing_reflRight.pieces s.1).copies (-n)).glue_target_left (hr (-n))
      ⟨p.opposite.1, q⟩ y)) ?_
  refine (B.pieces s.1).dual_act_act n (e := Sum.inr ⟨p.opposite.1, q⟩) (fun e => ?_) x y
  exact LineObject.points_ne_neg q (eq_of_heq (Sigma.mk.inj (Sum.inr_injective e)).2)

/-- Inserting the same frame from the right on both sides of the pairing has no effect. -/
theorem dual_fock_right (p : Y₀.refl.MovingFrame n.natAbs U) (s : U) (x : B.Fock n s.1)
    (y : B.Fock (-n) s.1) :
    (B.fockDual n).app s.1 (B.isGluing_reflLeft.fock n s.1 x (wedge [p] s))
      (B.isGluing_reflLeft.fock (-n) s.1 y (wedge [p.opposite] s)) =
        (B.fockDual n).app s.1 x (Fock.Pieces.parity _ y) := by
  obtain ⟨q, h, h'⟩ := p.exists_wedge_eq s
  have hl (m : ℤ) : ∀ x, Fock.copy m (spinMap B.isGluing_reflLeft.1.2 s.1) x = x := by
    rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (B.reflLeft_pieces s.1 x)
  rw [h, h']
  refine Eq.trans (congrArg₂ ((B.pieces s.1).dual n · ·)
    (((B.isGluing_reflLeft.pieces s.1).copies n).glue_target_right (hl n) ⟨p.1, q⟩ x)
    (((B.isGluing_reflLeft.pieces s.1).copies (-n)).glue_target_right (hl (-n))
      ⟨p.opposite.1, q⟩ y)) ?_
  refine ((B.pieces s.1).dual_act_act n (e := Sum.inl ⟨p.opposite.1, q⟩) (fun e => ?_) _ _).trans
    (congrArg ((B.pieces s.1).dual n · _) (Fock.Space.parity_parity x))
  exact LineObject.points_ne_neg q (eq_of_heq (Sigma.mk.inj (Sum.inl_injective e)).2)

theorem parity_wedge_singleton (p : B.MovingFrame n.natAbs U) (s : U) :
    Fock.Pieces.parity _ (wedge [p] s) = -wedge [p] s := by
  refine (congrArg (Fock.Pieces.toSpace _) ?_).trans (map_neg _ _)
  simp only [Fock.wedge, List.map_cons, List.map_nil, List.prod_singleton, AlgHom.toLinearMap_apply,
    Fock.involute_ι]

theorem mul_insertion_left (p : Y₁.refl.MovingFrame n.natAbs U) (x : (B.fockSystem n).sections U)
    (y : (B.fockSystem (-n)).sections U) : (B.fockDual n).mul U
      (((flatCliffordTwist n).glue B.isGluing_reflRight).mul U (insertion [p]) x)
      (((flatCliffordTwist (-n)).glue B.isGluing_reflRight).mul U (insertion [p.opposite]) y) =
        (B.fockDual n).mul U ((B.fockSystem n).sectionParity U x) y :=
  Subtype.ext (funext fun s => SuperCommAlgebra.tensorMul_left_left
    ((B.fockSystem n).parity_parity s.1) ((B.fockSystem (-n)).parity_parity s.1)
    (p.parity_wedge_singleton s) (p.opposite.parity_wedge_singleton s)
    (fun v => (B.isGluing_reflRight.parity_fock n s.1 _ v).trans
      ((congrArg (B.isGluing_reflRight.fock n s.1 · _) (p.parity_wedge_singleton s)).trans
        (LinearMap.map_neg₂ _ _ _))) (p.dual_fock_left s) _ _)

theorem mul_insertion_right (p : Y₀.refl.MovingFrame n.natAbs U) (x : (B.fockSystem n).sections U)
    (y : (B.fockSystem (-n)).sections U) : (B.fockDual n).mul U
      (((flatCliffordTwist n).glue B.isGluing_reflLeft).mul U x (insertion [p]))
      (((flatCliffordTwist (-n)).glue B.isGluing_reflLeft).mul U y (insertion [p.opposite])) =
        (B.fockDual n).mul U x ((B.fockSystem (-n)).sectionParity U y) :=
  Subtype.ext (funext fun s => SuperCommAlgebra.tensorMul_right_right
    ((B.fockSystem n).parity_parity s.1) ((B.fockSystem (-n)).parity_parity s.1)
    (fun v => (B.isGluing_reflLeft.parity_fock n s.1 v _).trans
      ((congrArg (B.isGluing_reflLeft.fock n s.1 _) (p.parity_wedge_singleton s)).trans
        (map_neg _ _))) (p.dual_fock_right s) _ _)

end LineBordism.MovingFrame

namespace FreeFermions

open ModuleSheaf LineBordism.Over

variable {n : ℤ} {T T' T₀ : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions n T)
  (F' : FreeFermions (-n) T') (F₀ : FreeFermions 0 T₀) {A₀ A₁ : LineObject.ToPoint S}

/-- The pairing of the families of a bordism for opposite degrees. -/
def pairing (B : LineBordism.Over A₀ A₁) : Bilinear (T.obj B) (T'.obj B) (T₀.obj B) :=
  ((B.fockDual n).onSections.precomp (F.comparison (freeFermions n) B)
    (F'.comparison (freeFermions (-n)) B)).postcomp ((freeFermions 0).comparison F₀ B)

theorem map_pairing {f : Hom S' S} {A₀' A₁' : LineObject.ToPoint S'} {B' : LineBordism.Over A₀' A₁'}
    {B : LineBordism.Over A₀ A₁} (φ : Over.Map f B' B) (U) (x : (T.obj B).sections U)
    (y : (T'.obj B).sections U) : (T₀.map φ).app U ((F.pairing F' F₀ B).app U x y) =
      (F.pairing F' F₀ B').app _ ((T.map φ).app U x) ((T'.map φ).app U y) := by
  refine ((freeFermions 0).comparison_map F₀ φ _).symm.trans (congrArg _ ?_)
  exact (map_fockDual φ.isFibrewise n _ _).trans (congrArg₂ ((B'.fockDual n).onSections.app _ · ·)
      (F.comparison_map (freeFermions n) φ x).symm (F'.comparison_map (freeFermions (-n)) φ y).symm)

theorem pairing_comparison (B : LineBordism.Over A₀ A₁) (U : Opens S.space)
    (x : (B.fockSystem n).sheaf.sections U) (y : (B.fockSystem (-n)).sheaf.sections U) :
    (F.pairing F' F₀ B).app U (((freeFermions n).comparison F B).app U x)
      (((freeFermions (-n)).comparison F' B).app U y) =
        ((freeFermions 0).comparison F₀ B).app U ((B.fockDual n).onSections.app U x y) :=
  congrArg (((freeFermions 0).comparison F₀ B).app U)
    (congrArg₂ (fun x y => (B.fockDual n).onSections.app U x y)
      ((freeFermions n).comparison_comparison F B x)
        ((freeFermions (-n)).comparison_comparison F' B y))

/-- The pairing is perfect: near every parameter there are dual bases. -/
theorem exists_dual_bases (B : LineBordism.Over A₀ A₁) (s : S.space) :
    ∃ (N : Opens S.space) (ι : Type) (_ : Fintype ι) (e : ι → (T.obj B).sections N)
      (e' : ι → (T'.obj B).sections N), s ∈ N ∧ (T.obj B).IsBasis e ∧ (T'.obj B).IsBasis e' ∧
        ∀ i, (F.pairing F' F₀ B).app N (e i) (e' i) = F₀.insert B [] ∧
          ∀ j ≠ i, (F.pairing F' F₀ B).app N (e i) (e' j) = 0 := by
  obtain ⟨N, hs, hN⟩ := exists_opens (((B.fockDual n).eventually_isRegular s).and
    (MovingFrame.eventually_transport_wedge (B := B.toLineBordism) (n := 0) (U := ⊤) []
      ⟨s, trivial⟩))
  obtain ⟨b', hb⟩ := (B.pieces s).exists_dual_basis n (finBasis ℝ (B.Fock n s))
  have hl t (ht : t ∈ N) := (hN t ht).1.left
  have hr t (ht : t ∈ N) := (hN t ht).1.right
  refine ⟨N, _, inferInstance, fun i => ((freeFermions n).comparison F B).app N
    (LocalSystem.extend hl (finBasis ℝ (B.Fock n s) i)), fun i =>
      ((freeFermions (-n)).comparison F' B).app N (LocalSystem.extend hr (b' i)), hs,
    (LocalSystem.isBasis_extend hl _).map ((freeFermions n).isHomeomorph_comparison F B),
    (LocalSystem.isBasis_extend hr b').map ((freeFermions (-n)).isHomeomorph_comparison F' B),
    fun i => ⟨?_, fun j hj => ?_⟩⟩
  · refine (F.pairing_comparison F' F₀ B N _ _).trans ((congrArg _ ?_).trans
      ((freeFermions 0).comparison_insert F₀ B []))
    refine (LocalSystem.Product.mul_extend (fun t ht => (hN t ht).1) _ _).trans ?_
    exact Subtype.ext (funext fun t => congrArg (TensorProduct.mk ℝ (stalk S t.1) _ 1)
      ((congrArg _ (hb i).1).trans ((hN t.1 t.2).2 trivial)))
  · refine (F.pairing_comparison F' F₀ B N _ _).trans ((congrArg _ ?_).trans (map_zero _))
    refine (LocalSystem.Product.mul_extend (fun t ht => (hN t ht).1) _ _).trans ?_
    exact (congrArg _ ((hb i).2 j hj)).trans (map_zero _)

/-- The families of a closed bordism for opposite degrees are lines that are dual to each other. -/
theorem isTensor_pairing [IsEmpty A₀.1.core.space] [IsEmpty A₁.1.core.space]
    (B : LineBordism.Over A₀ A₁) : (F.pairing F' F₀ B).IsTensor := by
  exact (B.isTensor_fockDual n).congr (fun _ => F.comparison_comparison _ B)
    (fun _ => (freeFermions n).comparison_comparison F B)
    (fun _ => F'.comparison_comparison _ B)
    (fun _ => (freeFermions (-n)).comparison_comparison F' B)
    (fun _ => (freeFermions 0).comparison_comparison F₀ B)
    (fun _ => F₀.comparison_comparison _ B) fun _ _ _ => rfl

theorem insert_glue_comparison {B : LineBordism.Over A₀ A₁} (g : Gluing B (refl A₁) B)
    {U : Opens S.space} (L : List ((refl A₁).MovingFrame n.natAbs U))
    (x : (B.fockSystem n).sheaf.sections U) :
    (T.glue g).app U (F.insert _ L) (((freeFermions n).comparison F B).app U x) =
      ((freeFermions n).comparison F B).app U
        (((flatCliffordTwist n).glue g.isGluing).onSections.app U (MovingFrame.insertion L) x) :=
  (congrArg ((T.glue g).app U · _) ((freeFermions n).comparison_insert F (refl A₁) L).symm).trans
    ((freeFermions n).comparison_glue F g _ x).symm

theorem glue_insert_comparison {B : LineBordism.Over A₀ A₁} (g : Gluing (refl A₀) B B)
    {U : Opens S.space} (L : List ((refl A₀).MovingFrame n.natAbs U))
    (x : (B.fockSystem n).sheaf.sections U) :
    (T.glue g).app U (((freeFermions n).comparison F B).app U x) (F.insert _ L) =
      ((freeFermions n).comparison F B).app U
        (((flatCliffordTwist n).glue g.isGluing).onSections.app U x (MovingFrame.insertion L)) :=
  (congrArg ((T.glue g).app U _) ((freeFermions n).comparison_insert F (refl A₀) L).symm).trans
    ((freeFermions n).comparison_glue F g x _).symm

/-- Inserting the same frame from the left on both sides of the pairing has no effect. -/
theorem pairing_insert_left {B : LineBordism.Over A₀ A₁} {g : Gluing B (refl A₁) B}
    (hg : g.first = .id _) {U : Opens S.space} (p : (refl A₁).MovingFrame n.natAbs U)
    (x : (T.obj B).sections U) (y : (T'.obj B).sections U) :
    (F.pairing F' F₀ B).app U ((T.glue g).app U (F.insert _ [p]) x)
      ((T'.glue g).app U (F'.insert _ [p.opposite]) y) =
        (F.pairing F' F₀ B).app U ((T.obj B).parity U x) y := by
  obtain rfl := Over.Gluing.eq_reflRight hg
  obtain ⟨x, rfl⟩ : ∃ x', ((freeFermions n).comparison F B).app U x' = x :=
    ⟨_, F.comparison_comparison _ B x⟩
  obtain ⟨y, rfl⟩ : ∃ y', ((freeFermions (-n)).comparison F' B).app U y' = y :=
    ⟨_, F'.comparison_comparison _ B y⟩
  refine (congrArg₂ (fun x y => (F.pairing F' F₀ B).app U x y) (F.insert_glue_comparison _ _ x)
    (F'.insert_glue_comparison _ _ y)).trans ((F.pairing_comparison F' F₀ B U _ _).trans ?_)
  refine (congrArg (((freeFermions 0).comparison F₀ B).app U) (p.mul_insertion_left x y)).trans ?_
  exact (F.pairing_comparison F' F₀ B U _ _).symm.trans
    (congrArg (fun x => (F.pairing F' F₀ B).app U x _)
      (((freeFermions n).comparison F B).map_parity U x))

/-- Inserting the same frame from the right on both sides of the pairing has no effect. -/
theorem pairing_insert_right {B : LineBordism.Over A₀ A₁} {g : Gluing (refl A₀) B B}
    (hg : g.second = .id _) {U : Opens S.space} (p : (refl A₀).MovingFrame n.natAbs U)
    (x : (T.obj B).sections U) (y : (T'.obj B).sections U) :
    (F.pairing F' F₀ B).app U ((T.glue g).app U x (F.insert _ [p]))
      ((T'.glue g).app U y (F'.insert _ [p.opposite])) =
        (F.pairing F' F₀ B).app U x ((T'.obj B).parity U y) := by
  obtain rfl := Over.Gluing.eq_reflLeft hg
  obtain ⟨x, rfl⟩ : ∃ x', ((freeFermions n).comparison F B).app U x' = x :=
    ⟨_, F.comparison_comparison _ B x⟩
  obtain ⟨y, rfl⟩ : ∃ y', ((freeFermions (-n)).comparison F' B).app U y' = y :=
    ⟨_, F'.comparison_comparison _ B y⟩
  refine (congrArg₂ (fun x y => (F.pairing F' F₀ B).app U x y) (F.glue_insert_comparison _ _ x)
    (F'.glue_insert_comparison _ _ y)).trans ((F.pairing_comparison F' F₀ B U _ _).trans ?_)
  refine (congrArg (((freeFermions 0).comparison F₀ B).app U) (p.mul_insertion_right x y)).trans ?_
  exact (F.pairing_comparison F' F₀ B U _ _).symm.trans
    (congrArg ((F.pairing F' F₀ B).app U _)
      (((freeFermions (-n)).comparison F' B).map_parity U y))

/-- The twists of degrees `n` and `-n` are dual to each other.  For every bordism there is a perfect
pairing of the two families with values in the trivial twist, which is their tensor product if the
bordism is closed.  The pairing is natural, and inserting the same spinor from the left, or from the
right, in both arguments has no effect. -/
theorem exists_duality (F : FreeFermions n T) (F' : FreeFermions (-n) T')
    (F₀ : FreeFermions 0 T₀) :
    ∃ β : ∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁),
        Bilinear (T.obj B) (T'.obj B) (T₀.obj B),
      (∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} (B : LineBordism.Over A₀ A₁)
        (s : S.space), ∃ (N : Opens S.space) (ι : Type) (_ : Fintype ι)
          (e : ι → (T.obj B).sections N) (e' : ι → (T'.obj B).sections N),
            s ∈ N ∧ (T.obj B).IsBasis e ∧ (T'.obj B).IsBasis e' ∧ ∀ i,
              (β B).app N (e i) (e' i) = F₀.insert B [] ∧ ∀ j ≠ i, (β B).app N (e i) (e' j) = 0) ∧
      (∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} [IsEmpty A₀.1.core.space]
        [IsEmpty A₁.1.core.space] (B : LineBordism.Over A₀ A₁), (β B).IsTensor) ∧
      (∀ {S' S : Supermanifold.{0}} {f : Hom S' S} {A₀' A₁' : LineObject.ToPoint S'}
        {A₀ A₁ : LineObject.ToPoint S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
        (φ : Over.Map f B' B) U x y, (T₀.map φ).app U ((β B).app U x y) =
          (β B').app _ ((T.map φ).app U x) ((T'.map φ).app U y)) ∧
      (∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} {B : LineBordism.Over A₀ A₁}
        (g : Gluing B (refl A₁) B), g.first = .id _ →
          ∀ U (p : (refl A₁).MovingFrame n.natAbs U) x y,
            (β B).app U ((T.glue g).app U (F.insert _ [p]) x)
              ((T'.glue g).app U (F'.insert _ [p.opposite]) y) =
                (β B).app U ((T.obj B).parity U x) y) ∧
      ∀ {S : Supermanifold.{0}} {A₀ A₁ : LineObject.ToPoint S} {B : LineBordism.Over A₀ A₁}
        (g : Gluing (refl A₀) B B), g.second = .id _ →
          ∀ U (p : (refl A₀).MovingFrame n.natAbs U) x y,
            (β B).app U ((T.glue g).app U x (F.insert _ [p]))
              ((T'.glue g).app U y (F'.insert _ [p.opposite])) =
                (β B).app U x ((T'.obj B).parity U y) :=
  ⟨F.pairing F' F₀, F.exists_dual_bases F' F₀, F.isTensor_pairing F' F₀, F.map_pairing F' F₀,
    fun _ hg _ => F.pairing_insert_left F' F₀ hg, fun _ hg _ => F.pairing_insert_right F' F₀ hg⟩

end FreeFermions

end Supermanifold

end
