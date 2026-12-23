/-
Linear forms on the elliptic double that do not see one copy of the matrix coefficients.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.InsertedRMatrix
import Canon.Lemmas.FurtherNotions.QuantumDModule.CompletionDouble
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentFusion

/-!
# The moment matrix and linear forms on the elliptic double

Let `a` and `b` be crossed fusion families in an algebra, and `l` a linear map that does not change
when the entries of `b` are multiplied from the left, that is, `l(b_W y) = l(y)`.  Then the entries
of the moment matrix `ν² b a⁻¹ b⁻¹ a` do not change `l` either
(`Supplements.QuantumDModule.lTensor_momentMatrix_mul`).  At a module of dimension one the moment
matrix is `1` (`Supplements.QuantumDModule.momentMatrix_of_finrank_eq_one`).

On the elliptic double `D_q(U)` such linear forms take at `A_W` every value that is the action of an
element of `U` on `W` (`Supplements.QuantumDModule.exists_form_eq`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion QuantumDModule FurtherNotions.QuantumDModule
open FurtherTheory

noncomputable section

namespace Supplements.QuantumDModule

section Invariant

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X P : Type*} [Ring X] [Algebra k X] [AddCommGroup P] [Module k P] {l : X →ₗ[k] P}

/-- If the entries of a matrix `t` do not change the values of a linear map `l` from the left, then
neither does `t` on the second of two factors. -/
theorem lTensor_secondLeg_mul {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F]
    [Module k F] {t : Module.End k F ⊗[k] X}
    (ht : ∀ Y, l.lTensor _ (t * Y) = l.lTensor _ Y) (Y : Module.End k (E ⊗[k] F) ⊗[k] X) :
    l.lTensor _ (secondLeg k E F X t * Y) = l.lTensor _ Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]
  | tmul T x =>
    have e : ∀ t : Module.End k F ⊗[k] X, l.lTensor _ (secondLeg k E F X t * T ⊗ₜ[k] x) =
        (LinearMap.mulRight k T ∘ₗ LinearMap.lTensorHom E).rTensor P
          (l.lTensor _ (t * 1 ⊗ₜ[k] x)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, hp, hq]
      | tmul f y => rw [secondLeg_tmul]; simp
    rw [e, ht, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    exact congrArg (· ⊗ₜ[k] l x) ((congrArg (· * T) (LinearMap.lTensor_id E F)).trans (one_mul T))

/-- The contraction with the evaluation `V* ⊗ V → k` sees a matrix only through the evaluation. -/
theorem evContract_rTensor_congr {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {s t : Module.End k (Module.Dual k V ⊗[k] V) ⊗[k] X}
    (h : (LinearMap.llcomp k _ _ k (contractLeft k V)).rTensor X s =
      (LinearMap.llcomp k _ _ k (contractLeft k V)).rTensor X t) :
    (evContract k V).rTensor X s = (evContract k V).rTensor X t := by
  have e : evContract k V = (untranspose k V ∘ₗ
      (TensorProduct.lift.equiv (RingHom.id k) (Module.Dual k V) V k).symm.toLinearMap) ∘ₗ
        LinearMap.llcomp k _ _ k (contractLeft k V) := rfl
  rw [e, LinearMap.rTensor_comp_apply, h, ← LinearMap.rTensor_comp_apply]

/-- If `ev ∘ S = ev ∘ T` for the evaluation `ev` on `V* ⊗ V`, then `S` and `T` have the same effect
on the left of a contracted matrix. -/
theorem evContract_rTensor_mul_congr {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {S T : Module.End k (Module.Dual k V ⊗[k] V)}
    (h : contractLeft k V ∘ₗ S = contractLeft k V ∘ₗ T)
    (Y : Module.End k (Module.Dual k V ⊗[k] V) ⊗[k] X) :
    (evContract k V).rTensor X (S ⊗ₜ[k] 1 * Y) = (evContract k V).rTensor X (T ⊗ₜ[k] 1 * Y) := by
  have e : ∀ T : Module.End k (Module.Dual k V ⊗[k] V),
      (LinearMap.llcomp k _ _ k (contractLeft k V)).rTensor X (T ⊗ₜ[k] 1 * Y) =
        (LinearMap.llcomp k _ _ k (contractLeft k V ∘ₗ T)).rTensor X Y := fun T => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul S x => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
  exact evContract_rTensor_congr ((e S).trans ((congrArg
    (fun f => (LinearMap.llcomp k _ _ k f).rTensor X Y) h).trans (e T).symm))

/-- If the entries of `t` do not change the values of `l` from the left, then neither does `t` on
the second factor of a contracted matrix. -/
theorem lTensor_evContract_secondLeg_mul {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {t : Module.End k V ⊗[k] X}
    (ht : ∀ Y, l.lTensor _ (t * Y) = l.lTensor _ Y)
    (Y : Module.End k (Module.Dual k V ⊗[k] V) ⊗[k] X) :
    l.lTensor _ ((evContract k V).rTensor X (secondLeg k (Module.Dual k V) V X t * Y)) =
      l.lTensor _ ((evContract k V).rTensor X Y) := by
  have e : ∀ Z, l.lTensor _ ((evContract k V).rTensor X Z) =
      (evContract k V).rTensor P (l.lTensor _ Z) := fun Z => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  rw [e, e, lTensor_secondLeg_mul ht]

variable (𝓡) in
/-- The monodromy `R₂₁ R` of `V*` and `V` followed by the evaluation is `id ⊗ ν²`. -/
theorem contractLeft_comp_monodromy (V : Hopf.FDRep k U) (hV : 𝓡.category V) :
    contractLeft k V.V ∘ₗ (𝓡.rMatrixSwap V.dual V (𝓡.dual_mem V hV) hV *
        𝓡.rMatrix V.dual V (𝓡.dual_mem V hV) hV).val =
      contractLeft k V.V ∘ₗ LinearMap.lTensor _ (𝓡.ribbon V hV * 𝓡.ribbon V hV).val := by
  have hd := 𝓡.dual_mem V hV
  have hT := 𝓡.tensor_mem V.dual V hd hV
  have e₁ := 𝓡.ribbon_natural _ _ hT 𝓡.trivial_mem _ (isRepHom_contractLeft V.ρ)
  rw [ribbon_trivial] at e₁
  have e₂ : contractLeft k V.V ∘ₗ
      TensorProduct.map (𝓡.ribbon V.dual hd).val (𝓡.ribbon V hV).val =
        contractLeft k V.V ∘ₗ LinearMap.lTensor _ (𝓡.ribbon V hV * 𝓡.ribbon V hV).val :=
    TensorProduct.ext' fun φ v =>
      LinearMap.congr_fun (LinearMap.congr_fun (𝓡.ribbon_dual V hV) φ) ((𝓡.ribbon V hV).val v)
  rw [← e₂]
  refine Eq.trans ?_ (congrArg (contractLeft k V.V ∘ₗ ·) (𝓡.ribbon_tensor V.dual V hd hV))
  exact congrArg (· ∘ₗ (𝓡.rMatrixSwap V.dual V hd hV * 𝓡.rMatrix V.dual V hd hV).val) e₁.symm

variable {a b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X} (ha : 𝓡.IsFusionFamily a)

include ha in
/-- The inverse of the matrix of `V` in a fusion family is a contraction of that of `V*`. -/
theorem evContract_unit (V : Hopf.FDRep k U) (hV : 𝓡.category V) :
    (evContract k V.V).rTensor X
        ((scalarUnit X (𝓡.rMatrix V.dual V (𝓡.dual_mem V hV) hV))⁻¹ *
          Units.map (firstLeg k V.dual.V V.V X).toMonoidHom (ha.unit V.dual (𝓡.dual_mem V hV)) *
            scalarUnit X (𝓡.rMatrix V.dual V (𝓡.dual_mem V hV) hV)).val =
      (ha.unit V hV)⁻¹.val := by
  have hd := 𝓡.dual_mem V hV
  have hT := 𝓡.tensor_mem V.dual V hd hV
  refine (Units.mul_eq_one_iff_eq_inv (u := ha.unit V hV)).1 ?_
  refine (evContract_rTensor_mul_secondLeg (ha.unit V hV).val _).symm.trans ?_
  have h := ha.natural (V.dual.tensor V) (FDRep.trivial k U) hT 𝓡.trivial_mem (contractLeft k V.V)
    (isRepHom_contractLeft V.ρ)
  rw [ha.trivial] at h
  refine (congrArg ((evContract k V.V).rTensor X)
    (congrArg Units.val (ha.unit_tensor V.dual V hd hV).symm)).trans ?_
  refine (evContract_rTensor_congr (t := 1) (h.trans ?_)).trans ?_
  · rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul]
    rfl
  · rw [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, evContract_one,
      Algebra.TensorProduct.one_def]

/-- The algebra behind `exists_inv_mul_eq`. -/
private theorem inv_mul_abstract {M N : Type*} [Monoid M] [Monoid N] {i : N →* M} {E : M → N}
    (hE : ∀ Y z, E (Y * i z) = E Y * z) {r s a₁ : Mˣ} {a b n : Nˣ}
    (h₁ : E (r⁻¹ * a₁ * r).val = a⁻¹.val)
    (h₂ : r * Units.map i b * s * a₁ = a₁ * r * Units.map i b * r⁻¹)
    (h₃ : ∀ Y, E ((s * r).val * Y) = E ((Units.map i n).val * Y))
    (h₄ : Commute (Units.map i n) (r⁻¹ * a₁ * r)) (Z : N) :
    ∃ Y, E (i b.val * Y) = a⁻¹.val * b.val * Z ∧ E Y = a⁻¹.val * (n.val * Z) := by
  have h₆ : ∀ z, a⁻¹.val * z = E ((r⁻¹ * a₁ * r).val * i z) := fun z => by rw [hE, h₁]
  have h₇ : r⁻¹ * a₁ * r * Units.map i b = Units.map i b * (s * r * (r⁻¹ * a₁ * r)) := by
    calc r⁻¹ * a₁ * r * Units.map i b = r⁻¹ * (a₁ * r * Units.map i b * r⁻¹) * r := by group
      _ = _ := by rw [← h₂]; group
  refine ⟨(s * r * (r⁻¹ * a₁ * r)).val * i Z, ?_, ?_⟩
  · refine (congrArg E (mul_assoc _ _ _).symm).trans
      ((congrArg (fun t : Mˣ => E (t.val * i Z)) h₇.symm).trans ?_)
    rw [mul_assoc a⁻¹.val, h₆, map_mul, Units.val_mul _ (Units.map i b), mul_assoc]
    rfl
  · rw [Units.val_mul (s * r), mul_assoc, h₃, ← mul_assoc, ← Units.val_mul, h₄.eq, Units.val_mul,
      mul_assoc, h₆, map_mul]
    rfl

variable (𝓡 X) in
/-- `1 ⊗ ν²` commutes with `R⁻¹ u₁ R`. -/
theorem commute_ribbonSq (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (u : (Module.End k V.V ⊗[k] X)ˣ) :
    Commute (Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X W hW))
      ((scalarUnit X (𝓡.rMatrix V W hV hW))⁻¹ *
        Units.map (firstLeg k V.V W.V X).toMonoidHom u * scalarUnit X (𝓡.rMatrix V W hV hW)) := by
  have h₁ := FurtherNotions.QuantumDModule.commute_scalarUnit_secondLeg (X := X) V W hV hW
  have h₂ : Commute (Units.map (secondLeg k V.V W.V X).toMonoidHom
      (FurtherNotions.QuantumDModule.ribbonUnit X W hW))
        (Units.map (firstLeg k V.V W.V X).toMonoidHom u) :=
    Units.ext (FurtherNotions.QuantumDModule.commute_secondLeg_scalar _ _)
  have h₃ := (h₁.symm.inv_right.mul_right h₂).mul_right h₁.symm
  have e : ribbonSq 𝓡 X W hW = FurtherNotions.QuantumDModule.ribbonUnit X W hW *
    FurtherNotions.QuantumDModule.ribbonUnit X W hW := map_mul _ _ _
  rw [e, map_mul]
  exact h₃.mul_left h₃

variable (hb : 𝓡.IsFusionFamily b) (hab : 𝓡.IsCrossed a b)

include hb hab

/-- The products `a⁻¹ b` and `a⁻¹ ν²` are contractions of two matrices that differ by `b` on the
second factor. -/
theorem exists_inv_mul_eq (V : Hopf.FDRep k U) (hV : 𝓡.category V) (Z : Module.End k V.V ⊗[k] X) :
    ∃ Y : Module.End k (Module.Dual k V.V ⊗[k] V.V) ⊗[k] X,
      (evContract k V.V).rTensor X (secondLeg k (Module.Dual k V.V) V.V X (b V hV) * Y) =
        (ha.unit V hV)⁻¹.val * b V hV * Z ∧
      (evContract k V.V).rTensor X Y =
        (ha.unit V hV)⁻¹.val * ((ribbonSq 𝓡 X V hV).val * Z) := by
  have hd := 𝓡.dual_mem V hV
  refine inv_mul_abstract (i := (secondLeg k V.dual.V V.V X).toMonoidHom) (b := hb.unit V hV)
    (fun Y z => evContract_rTensor_mul_secondLeg z Y) (evContract_unit ha V hV)
    (exchange_units hab ha hb V.dual V hd hV) (fun Y => ?_) ?_ Z
  · refine Eq.trans ?_ (evContract_rTensor_mul_congr (contractLeft_comp_monodromy 𝓡 V hV) Y)
    refine congrArg (fun t => (evContract k V.V).rTensor X (t * Y)) ?_
    exact congrArg Units.val (map_mul _ _ _).symm
  · exact commute_ribbonSq 𝓡 X V.dual V hd hV (ha.unit V.dual hd)

omit hb hab in
/-- `ν²` commutes with the matrices of a fusion family. -/
theorem commute_ribbonSq_unit (V : Hopf.FDRep k U) (hV : 𝓡.category V) :
    Commute (ribbonSq 𝓡 X V hV) (ha.unit V hV) := Units.ext <| by
  have hν : IsRepHom V.ρ V.ρ (𝓡.ribbon V hV * 𝓡.ribbon V hV).val :=
    (𝓡.ribbon_isRepHom V hV).comp (𝓡.ribbon_isRepHom V hV)
  have h := ha.natural V V hV hV _ hν
  rwa [llcomp_rTensor_eq_mul, lcomp_rTensor_eq_mul] at h

include ha in
/-- **The moment map is `1` at a module of dimension one.** -/
theorem momentMatrix_of_finrank_eq_one {V : Hopf.FDRep k U} (hV : 𝓡.category V)
    (h₁ : Module.finrank k V.V = 1) : 𝓡.momentMatrix V hV (a V hV) (b V hV) = 1 := by
  obtain ⟨Y, hY, hY'⟩ := exists_inv_mul_eq ha hb hab V hV 1
  have h : ∀ t : Module.End k V.V ⊗[k] X, ∃ x : X, t = 1 ⊗ₜ[k] x := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (tmul_zero _ _).symm⟩
    | add p q hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      exact ⟨x + y, (tmul_add _ _ _).symm⟩
    | tmul f x =>
      obtain ⟨c, rfl, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h₁ f
      exact ⟨c • x, TensorProduct.smul_tmul c LinearMap.id x⟩
  have hE : (evContract k V.V).rTensor X (secondLeg k (Module.Dual k V.V) V.V X (b V hV) * Y) =
      b V hV * (evContract k V.V).rTensor X Y := by
    obtain ⟨x, hx⟩ := h (b V hV)
    rw [hx]
    clear hY hY'
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul T y =>
      rw [secondLeg_tmul]
      change (evContract k V.V).rTensor X (LinearMap.lTensor _ LinearMap.id ⊗ₜ[k] x * T ⊗ₜ[k] y) = _
      rw [LinearMap.lTensor_id]
      simp [← Module.End.one_eq_id]
  have h' : (ha.unit V hV)⁻¹ * hb.unit V hV =
      hb.unit V hV * ((ha.unit V hV)⁻¹ * ribbonSq 𝓡 X V hV) := Units.ext <| by
    rw [hE, hY', mul_one, mul_one] at hY
    exact hY.symm
  have hc : Commute (ribbonSq 𝓡 X V hV) (hb.unit V hV * (ha.unit V hV)⁻¹) :=
    (commute_ribbonSq_unit hb V hV).mul_right (commute_ribbonSq_unit ha V hV).inv_right
  rw [momentMatrix_eq ha hb, mul_assoc _ (hb.unit V hV)⁻¹, ← mul_assoc, hc.eq, ← Units.val_one]
  refine congrArg Units.val ?_
  rw [← inv_inv (_ * ha.unit V hV), mul_inv_rev, inv_inv, h', ← mul_assoc]
  exact mul_inv_cancel _

variable (hl : ∀ W hW Y, l.lTensor _ (b W hW * Y) = l.lTensor _ Y)

omit hb hab in
/-- The algebra behind `lTensor_momentMatrix_mul`. -/
private theorem moment_abstract {N Q : Type*} [Monoid N] {L : N → Q} {a b n : Nˣ}
    (h₁ : ∀ Y, L (b.val * Y) = L Y) (h : ∀ Z, L (a⁻¹.val * b.val * Z) = L (a⁻¹.val * (n.val * Z)))
    (hna : Commute n a) (hnb : Commute n b) (Z : N) :
    L ((n * (b * a⁻¹ * b⁻¹ * a)).val * Z) = L Z := by
  have e : n * (b * a⁻¹ * b⁻¹ * a) = b * (a⁻¹ * (n * (b⁻¹ * a))) := by
    calc n * (b * a⁻¹ * b⁻¹ * a) = n * b * (a⁻¹ * b⁻¹ * a) := by group
      _ = b * (n * a⁻¹) * (b⁻¹ * a) := by rw [hnb.eq]; group
      _ = _ := by rw [hna.inv_right.eq]; group
  calc L ((n * (b * a⁻¹ * b⁻¹ * a)).val * Z) = L (a⁻¹.val * (n.val * ((b⁻¹ * a).val * Z))) := by
        rw [e, Units.val_mul, mul_assoc, h₁]
        simp only [Units.val_mul, mul_assoc]
    _ = L (a⁻¹.val * b.val * ((b⁻¹ * a).val * Z)) := (h _).symm
    _ = L Z := by simp [mul_assoc]

include ha hl in
/-- **The moment map at a linear map that does not see `b`.** If `b` does not change the values of
`l` from the left, then neither does `ν² b a⁻¹ b⁻¹ a`. -/
theorem lTensor_momentMatrix_mul (V : Hopf.FDRep k U) (hV : 𝓡.category V)
    (Z : Module.End k V.V ⊗[k] X) :
    l.lTensor _ (𝓡.momentMatrix V hV (a V hV) (b V hV) * Z) = l.lTensor _ Z := by
  rw [momentMatrix_eq ha hb]
  refine moment_abstract (hl V hV) (fun Z => ?_) (commute_ribbonSq_unit ha V hV)
    (commute_ribbonSq_unit hb V hV) Z
  obtain ⟨Y, hY, hY'⟩ := exists_inv_mul_eq ha hb hab V hV Z
  rw [← hY', ← lTensor_evContract_secondLeg_mul (hl V hV) Y, hY]
  rfl

end Invariant

section Form

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

section Completion

/-- The counit of the completion, the action on the trivial module, on the entries of a matrix. -/
theorem lTensor_counit {E : Type*} [AddCommGroup E] [Module k E]
    (Y : Module.End k E ⊗[k] completion 𝓡) :
    (LinearMap.applyₗ (1 : k) ∘ₗ
        (completion.eval 𝓡 ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩).toLinearMap).lTensor _ Y =
      (TensorProduct.rid k E).conj (act ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩ Y) ⊗ₜ[k] (1 : k) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, TensorProduct.add_tmul, hp, hq]
  | tmul f h =>
    let c : k := completion.eval 𝓡 ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩ h (1 : k)
    have e : (TensorProduct.rid k E).conj (act ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩ (f ⊗ₜ[k] h)) =
        c • f := LinearMap.ext fun v => TensorProduct.rid_tmul (f v) c
    rw [e, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    rfl

/-- The counit on the second leg of `Δᵒᵖ`. -/
theorem conj_act_opDiag (W : Hopf.FDRep k U) (hW : 𝓡.category W) (h : completion 𝓡) :
    (TensorProduct.rid k W.V).conj (act ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩ (opDiag W hW h)) =
      completion.eval 𝓡 ⟨W, hW⟩ h := by
  let T : Subtype 𝓡.category := ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩
  have e := completion.eval_comp h (Z := tensorWith W hW T) (Z' := ⟨W, hW⟩)
    (f := (TensorProduct.lid k W.V).toLinearMap) (isRepHom_lid W.ρ)
  refine (congrArg (TensorProduct.rid k W.V).conj (act_opDiag W hW h T)).trans ?_
  refine LinearMap.ext fun w => ?_
  have e' : TensorProduct.lid k W.V (completion.eval 𝓡 (tensorWith W hW T) h (1 ⊗ₜ[k] w)) =
      completion.eval 𝓡 ⟨W, hW⟩ h w :=
    (LinearMap.congr_fun e ((1 : k) ⊗ₜ[k] w)).trans
      (congrArg (completion.eval 𝓡 ⟨W, hW⟩ h) (one_smul k w))
  rw [← e']
  exact TensorProduct.rid_comm _

/-- The value of a translation after a left multiplication, at the counit. -/
theorem conj_act_valueAt (W : Hopf.FDRep k U) (hW : 𝓡.category W) (y : completion 𝓡)
    (s : Module.End k W.V ⊗[k] completion 𝓡) :
    (TensorProduct.rid k W.V).conj (act ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩
        (valueAt y (translation W hW * leftMul k W.V _ s))) =
      sandwichOp W.V (oppositeTensor k W.V W.V (act ⟨W, hW⟩ s))
        (completion.eval 𝓡 ⟨W, hW⟩ y) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, mul_add, LinearMap.add_apply, hp, hq]
  | tmul f n =>
    have e : valueAt y (translation W hW * leftMul k W.V _ (f ⊗ₜ[k] n)) =
        opDiag W hW (n * y) * f ⊗ₜ[k] 1 := by
      rw [← valueAt_translation]
      generalize translation W hW = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, add_mul, hp, hq]
      | tmul g φ => simp [valueAt, leftMul]
    have e' : (TensorProduct.rid k W.V).conj (f.rTensor (FDRep.trivial k U).V) = f :=
      LinearMap.ext fun w => one_smul k (f w)
    rw [e, map_mul, FurtherNotions.QuantumDModule.conj_mul, conj_act_opDiag, act_tmul_one, e', map_mul,
      actOn_tmul, oppositeTensor_map, sandwichOp_tmul, mul_assoc]
    rfl

end Completion

/-- `R₂₁` is `1` on `V ⊗ k`. -/
theorem rMatrixSwap_trivial_right (V : Hopf.FDRep k U) (hV : 𝓡.category V) :
    (𝓡.rMatrixSwap V (FDRep.trivial k U) hV 𝓡.trivial_mem).val = 1 := by
  change (TensorProduct.comm k k V.V).conj
    (𝓡.rMatrix (FDRep.trivial k U) V 𝓡.trivial_mem hV).val = 1
  rw [rMatrix_trivial_left]
  exact LinearEquiv.conj_id _

/-- Linear forms on `D_q(U)` that do not see the `B_W`, with given values at `A_W`. -/
theorem exists_form (y : completion 𝓡) : ∃ l : 𝓡.EllipticDouble →ₗ[k] k,
    (∀ (W : Hopf.FDRep k U) (hW : 𝓡.category W) Y,
      l.lTensor _ (EllipticDouble.matB 𝓡 W hW * Y) = l.lTensor _ Y) ∧
    ∀ (W : Hopf.FDRep k U) (hW : 𝓡.category W), l.lTensor _ (EllipticDouble.matA 𝓡 W hW) =
      ((𝓡.ribbon W hW).val * sandwichOp W.V (oppositeTensor k W.V W.V (𝓡.rMatrix W W hW hW).val)
        (completion.eval 𝓡 ⟨W, hW⟩ y)) ⊗ₜ[k] (1 : k) := by
  obtain ⟨φ, hφ⟩ := EllipticDouble.exists_algHom (isTranslation_translation 𝓡).isFusionFamily
    ((isFusionFamily_monodromyMatrix 𝓡).map (Algebra.lmul k _))
    ((isTranslation_translation 𝓡).isCrossed swap_upper_lower_yangBaxter
      (fun V W hV hW => (secondLeg_translation_mul V W hW _).trans
        (congrArg (leftMul k (V.V ⊗[k] W.V) (completion 𝓡) · * _) (insertLeg_lower V W hV hW))))
  let ε : completion 𝓡 →ₗ[k] k := LinearMap.applyₗ (1 : k) ∘ₗ
    (completion.eval 𝓡 ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩).toLinearMap
  let l : 𝓡.EllipticDouble →ₗ[k] k := ε ∘ₗ LinearMap.applyₗ y ∘ₗ φ.toLinearMap
  have hl : ∀ {E : Type _} [AddCommGroup E] [Module k E] (Z : Module.End k E ⊗[k] 𝓡.EllipticDouble),
      l.lTensor _ Z = ε.lTensor _ (valueAt y (Algebra.TensorProduct.map (AlgHom.id k _) φ Z)) :=
    fun Z => by
      rw [map_id_eq_lTensor, valueAt, ← LinearMap.lTensor_comp_apply,
        ← LinearMap.lTensor_comp_apply]
      rfl
  refine ⟨l, fun W hW Y => ?_, fun W hW => ?_⟩
  · rw [hl, hl, map_mul, (hφ W hW).2]
    refine (congrArg _ (valueAt_leftMul_mul y _ _)).trans ?_
    rw [lTensor_counit, lTensor_counit, map_mul, act_monodromyMatrix, rMatrixSwap_trivial_right,
      rMatrix_trivial_right, one_mul, one_mul]
  · rw [hl, (hφ W hW).1, differential, mul_assoc, valueAt_leftMul_mul, lTensor_counit, map_mul,
      FurtherNotions.QuantumDModule.conj_mul, conj_act_valueAt, act_upper]
    have h₁ : act ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩ ((upper 𝓡 W hW)⁻¹).val = 1 := by
      have h := congrArg (act ⟨FDRep.trivial k U, 𝓡.trivial_mem⟩) (upper 𝓡 W hW).inv_mul
      rwa [map_mul, act_upper, rMatrix_trivial_right, mul_one, map_one] at h
    have h₂ : (TensorProduct.rid k W.V).conj
        ((𝓡.ribbon W hW).val.rTensor (FDRep.trivial k U).V) = (𝓡.ribbon W hW).val :=
      LinearMap.ext fun w => one_smul k ((𝓡.ribbon W hW).val w)
    rw [map_mul, h₁, mul_one, act_tmul_one, h₂]

/-- **Linear forms on `D_q(U)` that do not see the `B_W` take every value at `A_W`** that is the
action of an element of `U`. -/
theorem exists_form_eq (W : Hopf.FDRep k U) (hW : 𝓡.category W) (u : U) :
    ∃ l : 𝓡.EllipticDouble →ₗ[k] k,
      (∀ (V : Hopf.FDRep k U) (hV : 𝓡.category V) Y,
        l.lTensor _ (EllipticDouble.matB 𝓡 V hV * Y) = l.lTensor _ Y) ∧
      l.lTensor _ (EllipticDouble.matA 𝓡 W hW) = W.ρ u ⊗ₜ[k] (1 : k) := by
  let S := LinearMap.range W.ρ.toLinearMap
  let T : Module.End k (Module.End k W.V) := LinearMap.mulLeft k (𝓡.ribbon W hW).val ∘ₗ
    sandwichOp W.V (oppositeTensor k W.V W.V (𝓡.rMatrix W W hW hW).val)
  have hT : ∀ z ∈ S, T z ∈ S := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨l, -, hl⟩ := exists_form 𝓡 (ofAlgebra 𝓡 x)
    have e : ∀ {E F : Type _} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
        (f : E →ₗ[k] F) (t : E ⊗[k] 𝓡.EllipticDouble),
        f.rTensor k (l.lTensor E t) = l.lTensor F (f.rTensor _ t) := fun f t => by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    obtain ⟨τ, hτ⟩ := mem_range_of_natural
      (fun V hV => l.lTensor _ (EllipticDouble.matA 𝓡 V hV))
      (fun V W hV hW f hf => by
        rw [e, e, (EllipticDouble.isFusionFamily_matA 𝓡).natural V W hV hW f hf]) W hW
    refine ⟨TensorProduct.rid k U τ, ?_⟩
    have h := congrArg (TensorProduct.rid k _) (hτ.trans (hl W hW))
    rw [TensorProduct.rid_tmul, one_smul] at h
    refine Eq.trans ?_ h
    clear h hτ
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul x c => simp
  have hi : Function.Injective (T.restrict hT) := fun x y hxy => Subtype.ext
    (sandwichOp_rMatrix_injective 𝓡 W hW ((𝓡.ribbon W hW).isUnit.mul_left_cancel
      (congrArg Subtype.val hxy)))
  obtain ⟨⟨_, x, rfl⟩, hx⟩ :=
    (LinearMap.injective_iff_surjective (K := k) (V := S)).1 hi ⟨W.ρ u, u, rfl⟩
  obtain ⟨l, hB, hA⟩ := exists_form 𝓡 (ofAlgebra 𝓡 x)
  exact ⟨l, hB, (hA W hW).trans (congrArg (· ⊗ₜ[k] (1 : k)) (congrArg Subtype.val hx))⟩

end Form

end Supplements.QuantumDModule
