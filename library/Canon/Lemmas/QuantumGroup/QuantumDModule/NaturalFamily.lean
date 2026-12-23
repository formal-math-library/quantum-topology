/-
Natural families of matrices are given by linear maps on the space of matrix coefficients.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix

/-!
# Natural families and matrix coefficients

A family `m_W ∈ End W ⊗ Y` natural in the modules of the class lies in the image of
`ρ_W ⊗ Y` (`mem_range_of_natural`): a module `S ⊆ End W` carries the family to the orbit of the
identity.  Hence it is given by one linear map `O → Y` on the matrix coefficients
(`exists_linearMap_of_natural`), sending `ω ∘ ρ_W` to the entry of `m_W` at `ω`.
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {Y : Type*} [AddCommGroup Y] [Module k Y]

/-- The image of a representation, as a module by left multiplication. -/
noncomputable def imageRep (W : FDRep k U) : FDRep k U where
  V := LinearMap.range W.ρ.toLinearMap
  ρ := AlgHom.ofLinearMap
    { toFun := fun u => (LinearMap.mulLeft k (W.ρ u)).restrict fun T hT => by
        obtain ⟨v, rfl⟩ := hT
        exact ⟨u * v, map_mul W.ρ u v⟩
      map_add' := fun u v => LinearMap.ext fun T => Subtype.ext (by simp [add_mul])
      map_smul' := fun c u => LinearMap.ext fun T => Subtype.ext (by simp) }
    (LinearMap.ext fun T => Subtype.ext (by simp))
    (fun u v => LinearMap.ext fun T => Subtype.ext (by simp))

/-- Evaluation at a vector, from the image of a representation. -/
noncomputable def evalImage (W : FDRep k U) (b : W.V) : (imageRep W).V →ₗ[k] W.V :=
  LinearMap.applyₗ b ∘ₗ (LinearMap.range W.ρ.toLinearMap).subtype

/-- Evaluation at a vector is a homomorphism. -/
theorem isRepHom_evalImage (W : FDRep k U) (b : W.V) :
    IsRepHom (imageRep W).ρ W.ρ (evalImage W b) :=
  fun _ => LinearMap.ext fun _ => rfl

/-- The image of a representation of the class is in the class. -/
theorem imageRep_mem (W : FDRep k U) (hW : 𝓡.category W) : 𝓡.category (imageRep W) := by
  classical
  have h : ∀ F : Finset W.V, ∃ (P : FDRep k U) (_ : 𝓡.category P)
      (f : (imageRep W).V →ₗ[k] P.V), IsRepHom (imageRep W).ρ P.ρ f ∧
        ∀ s, f s = 0 → ∀ b ∈ F, evalImage W b s = 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨FDRep.trivial k U, 𝓡.trivial_mem, 0,
        fun _ => (LinearMap.zero_comp _).trans (LinearMap.comp_zero _).symm, by simp⟩
    | insert b F _ ih =>
      obtain ⟨P, hP, f, hf, hker⟩ := ih
      refine ⟨⟨W.V × P.V, prodRep W.ρ P.ρ⟩, 𝓡.prod_mem W P hW hP, (evalImage W b).prod f,
        fun u => LinearMap.ext fun s => Prod.ext (LinearMap.congr_fun (isRepHom_evalImage W b u) s)
          (LinearMap.congr_fun (hf u) s), fun s hs c hc => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact congrArg Prod.fst hs
      · exact hker s (congrArg Prod.snd hs) c hc
  obtain ⟨B, hB⟩ : ∃ B : Finset W.V, Submodule.span k (B : Set W.V) = ⊤ :=
    Module.Finite.fg_top (R := k) (M := W.V)
  obtain ⟨P, hP, f, hf, hker⟩ := h B
  refine 𝓡.sub_mem _ P f hf (LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun s hs => ?_) hP
  exact Subtype.ext (LinearMap.ext_on hB fun b hb => hker s hs b hb)

variable (m : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] Y)
  (hm : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
    IsRepHom V.ρ W.ρ f →
      (LinearMap.llcomp k V.V V.V W.V f).rTensor Y (m V hV) =
        (LinearMap.lcomp k W.V f).rTensor Y (m W hW))

include hm

/-- **A natural family lies in the image of the representation.** -/
theorem mem_range_of_natural (W : FDRep k U) (hW : 𝓡.category W) :
    m W hW ∈ LinearMap.range (W.ρ.toLinearMap.rTensor Y) := by
  let one' : (imageRep W).V := ⟨1, ⟨1, map_one W.ρ⟩⟩
  let incl : (imageRep W).V →ₗ[k] Module.End k W.V :=
    (LinearMap.range W.ρ.toLinearMap).subtype
  let σ : (imageRep W).V ⊗[k] Y :=
    (LinearMap.applyₗ one').rTensor Y (m (imageRep W) (imageRep_mem W hW))
  have key : ∀ b : W.V, (LinearMap.applyₗ b).rTensor Y (m W hW) =
      (LinearMap.applyₗ b).rTensor Y (incl.rTensor Y σ) := by
    intro b
    have h := congrArg ((LinearMap.applyₗ one').rTensor Y)
      (hm (imageRep W) W (imageRep_mem W hW) hW (evalImage W b) (isRepHom_evalImage W b))
    rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply] at h
    calc (LinearMap.applyₗ b).rTensor Y (m W hW)
        = (LinearMap.applyₗ one' ∘ₗ LinearMap.lcomp k W.V (evalImage W b)).rTensor Y (m W hW) := rfl
      _ = _ := by
        rw [← h, ← LinearMap.rTensor_comp_apply]
        simp only [σ, ← LinearMap.rTensor_comp_apply]
        rfl
  have e : m W hW = incl.rTensor Y σ := by
    apply (rTensorHomEquivHomRTensor k W.V W.V Y).injective
    refine LinearMap.ext fun b => ?_
    have e' : ∀ t : Module.End k W.V ⊗[k] Y, rTensorHomEquivHomRTensor k W.V W.V Y t b =
        (LinearMap.applyₗ b).rTensor Y t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f y => simp [rTensorHomEquivHomRTensor_apply]
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    rw [e', e', key]
  rw [e]
  generalize σ = t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | tmul s y =>
    obtain ⟨u, hu⟩ := s.2
    exact ⟨u ⊗ₜ[k] y, congrArg (· ⊗ₜ[k] y) hu⟩
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

/-- A linear form that kills the image of the representation kills the natural family. -/
theorem lid_rTensor_eq_zero_of_natural (W : FDRep k U) (hW : 𝓡.category W)
    {ω : Module.Dual k (Module.End k W.V)} (hω : 𝓡.coefficient W hW ω = 0) :
    TensorProduct.lid k Y (ω.rTensor Y (m W hW)) = 0 := by
  obtain ⟨τ, hτ⟩ := mem_range_of_natural m hm W hW
  rw [← hτ, ← LinearMap.rTensor_comp_apply, show ω ∘ₗ W.ρ.toLinearMap = 0 from
    congrArg Subtype.val hω, LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero]

/-- The values at a module and at a module of which it is a direct summand agree. -/
theorem lid_rTensor_retract {V P : FDRep k U} (hV : 𝓡.category V) (hP : 𝓡.category P)
    (i : V.V →ₗ[k] P.V) (p : P.V →ₗ[k] V.V) (hi : IsRepHom V.ρ P.ρ i)
    (hpi : p ∘ₗ i = LinearMap.id) (ω : Module.Dual k (Module.End k V.V)) :
    TensorProduct.lid k Y ((ω ∘ₗ LinearMap.llcomp k V.V P.V V.V p ∘ₗ
        LinearMap.lcomp k P.V i).rTensor Y (m P hP)) =
      TensorProduct.lid k Y (ω.rTensor Y (m V hV)) := by
  rw [LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, ← hm V P hV hP i hi]
  refine congrArg _ ?_
  generalize m V hV = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f y =>
    simp only [LinearMap.rTensor_tmul]
    refine congrArg (· ⊗ₜ[k] y) (congrArg ω ?_)
    change p ∘ₗ i ∘ₗ f = f
    rw [← LinearMap.comp_assoc, hpi, LinearMap.id_comp]
  | add p q hp hq => simp only [map_add, hp, hq]

omit hm in
/-- Every element of `O` is a matrix coefficient of one module. -/
theorem exists_coefficient (c : 𝓡.coefficientSpace) :
    ∃ (W : FDRep k U) (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
      𝓡.coefficient W hW ω = c := by
  obtain ⟨c, hc⟩ := c
  suffices h : ∃ (W : FDRep k U) (_ : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
      ω ∘ₗ W.ρ.toLinearMap = c by
    obtain ⟨W, hW, ω, h⟩ := h
    exact ⟨W, hW, ω, Subtype.ext h⟩
  induction hc using Submodule.iSup_induction' with
  | mem W c hc =>
    obtain ⟨ω, rfl⟩ := hc
    exact ⟨W.1, W.2, ω, rfl⟩
  | zero => exact ⟨FDRep.trivial k U, 𝓡.trivial_mem, 0, LinearMap.zero_comp _⟩
  | add c d _ _ hc hd =>
    obtain ⟨V, hV, ω, rfl⟩ := hc
    obtain ⟨W, hW, ψ, rfl⟩ := hd
    refine ⟨⟨V.V × W.V, prodRep V.ρ W.ρ⟩, 𝓡.prod_mem V W hV hW,
      ω ∘ₗ LinearMap.llcomp k V.V (V.V × W.V) V.V (LinearMap.fst k V.V W.V) ∘ₗ
          LinearMap.lcomp k (V.V × W.V) (LinearMap.inl k V.V W.V) +
        ψ ∘ₗ LinearMap.llcomp k W.V (V.V × W.V) W.V (LinearMap.snd k V.V W.V) ∘ₗ
          LinearMap.lcomp k (V.V × W.V) (LinearMap.inr k V.V W.V), ?_⟩
    refine LinearMap.ext fun u => ?_
    exact congrArg₂ (fun f g => ω f + ψ g)
      (LinearMap.ext fun v => rfl) (LinearMap.ext fun w => rfl)

/-- Equal coefficients give equal entries of the natural family. -/
theorem lid_rTensor_congr_of_natural {V W : FDRep k U} (hV : 𝓡.category V) (hW : 𝓡.category W)
    {ω : Module.Dual k (Module.End k V.V)} {ψ : Module.Dual k (Module.End k W.V)}
    (h : 𝓡.coefficient V hV ω = 𝓡.coefficient W hW ψ) :
    TensorProduct.lid k Y (ω.rTensor Y (m V hV)) =
      TensorProduct.lid k Y (ψ.rTensor Y (m W hW)) := by
  have hP := 𝓡.prod_mem V W hV hW
  have e₁ := lid_rTensor_retract m hm hV hP (LinearMap.inl k V.V W.V) (LinearMap.fst k V.V W.V)
    (fun u => LinearMap.ext fun v => Prod.ext rfl (map_zero (W.ρ u)).symm)
    (LinearMap.fst_comp_inl k V.V W.V) ω
  have e₂ := lid_rTensor_retract m hm hW hP (LinearMap.inr k V.V W.V) (LinearMap.snd k V.V W.V)
    (fun u => LinearMap.ext fun v => Prod.ext (map_zero (V.ρ u)).symm rfl)
    (LinearMap.snd_comp_inr k V.V W.V) ψ
  rw [← e₁, ← e₂, ← sub_eq_zero, ← map_sub, ← LinearMap.sub_apply, ← LinearMap.rTensor_sub]
  refine lid_rTensor_eq_zero_of_natural m hm _ hP (Subtype.ext (LinearMap.ext fun u => ?_))
  exact sub_eq_zero.2 (LinearMap.congr_fun (congrArg Subtype.val h) u)

/-- **A natural family is given by a linear map on the space of matrix coefficients.** -/
theorem exists_linearMap_of_natural :
    ∃ T : 𝓡.coefficientSpace →ₗ[k] Y, ∀ (W : FDRep k U) (hW : 𝓡.category W)
      (ω : Module.Dual k (Module.End k W.V)),
      T (𝓡.coefficient W hW ω) = TensorProduct.lid k Y (ω.rTensor Y (m W hW)) := by
  choose W hW ω hω using fun c : 𝓡.coefficientSpace => exists_coefficient c
  let T : 𝓡.coefficientSpace → Y := fun c =>
    TensorProduct.lid k Y ((ω c).rTensor Y (m (W c) (hW c)))
  have hT : ∀ (V : FDRep k U) (hV : 𝓡.category V) (ψ : Module.Dual k (Module.End k V.V)),
      T (𝓡.coefficient V hV ψ) = TensorProduct.lid k Y (ψ.rTensor Y (m V hV)) :=
    fun V hV ψ => lid_rTensor_congr_of_natural m hm _ hV (hω _)
  refine ⟨{ toFun := T, map_add' := fun c d => ?_, map_smul' := fun a c => ?_ }, hT⟩
  · -- on a sum take a module that carries both coefficients
    have hP := 𝓡.prod_mem (W c) (W d) (hW c) (hW d)
    have e₁ : 𝓡.coefficient _ hP
        (ω c ∘ₗ LinearMap.llcomp k (W c).V ((W c).V × (W d).V) (W c).V (LinearMap.fst k _ _) ∘ₗ
          LinearMap.lcomp k ((W c).V × (W d).V) (LinearMap.inl k (W c).V (W d).V)) = c :=
      Eq.trans (Subtype.ext (LinearMap.ext fun u =>
        congrArg (ω c) (LinearMap.ext fun v => rfl))) (hω c)
    have e₂ : 𝓡.coefficient _ hP
        (ω d ∘ₗ LinearMap.llcomp k (W d).V ((W c).V × (W d).V) (W d).V (LinearMap.snd k _ _) ∘ₗ
          LinearMap.lcomp k ((W c).V × (W d).V) (LinearMap.inr k (W c).V (W d).V)) = d :=
      Eq.trans (Subtype.ext (LinearMap.ext fun u =>
        congrArg (ω d) (LinearMap.ext fun v => rfl))) (hω d)
    refine (congrArg T (congrArg₂ (· + ·) e₁ e₂).symm).trans ?_
    rw [← map_add, hT, LinearMap.rTensor_add, LinearMap.add_apply, map_add, ← hT, ← hT]
    exact congrArg₂ (· + ·) (congrArg T e₁) (congrArg T e₂)
  · change T (a • c) = a • T c
    conv_lhs => rw [← hω c, ← map_smul, hT]
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul]

end Hopf.RibbonCompletion
