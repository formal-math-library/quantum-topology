import Canon.Lemmas.Supergeometry.Fock.Ends

/-!
# Fock spaces of pieces with ends
-/

open Module Function

noncomputable section

namespace Fock

section Operators

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The operators satisfy the relations of a Clifford algebra. -/
theorem op_op (p q : V × Dual ℝ V) (z : ExteriorAlgebra ℝ V) :
    op p (op q z) = -(p.2 q.1 + q.2 p.1) • z - op q (op p z) := by
  have h₁ := ExteriorAlgebra.ι_add_mul_swap (R := ℝ) p.1 q.1
  have h₂ : contract p.2 (contract q.2 z) = -contract q.2 (contract p.2 z) :=
    CliffordAlgebra.contractLeft_comm _ _ _
  simp only [op_apply, map_sub, contract_ι_mul, h₂, ← mul_assoc, neg_smul, add_smul]
  rw [eq_neg_of_add_eq_zero_left h₁, neg_mul]
  abel

theorem op_mem_relations {L : Submodule ℝ (V × Dual ℝ V)} {p : V × Dual ℝ V}
    (hp : ∀ q ∈ L, p.2 q.1 + q.2 p.1 = 0) {z : ExteriorAlgebra ℝ V} (hz : z ∈ relations L) :
    op p z ∈ relations L :=
  relations_le (N := (relations L).comap (op p)) (fun q hq z => by
    rw [Submodule.mem_comap, op_op, hp q hq, neg_zero, zero_smul, zero_sub]
    exact neg_mem (op_mem hq _)) hz

theorem map_op (σ : V →ₗ[ℝ] V') (v : V) (f : Dual ℝ V') (z : ExteriorAlgebra ℝ V) :
    ExteriorAlgebra.map σ (op (v, f ∘ₗ σ) z) = op (σ v, f) (ExteriorAlgebra.map σ z) := by
  rw [op_apply, op_apply, map_sub, map_contract, map_mul, ExteriorAlgebra.map_apply_ι]

theorem contract_mul (f : Dual ℝ V) (z w : ExteriorAlgebra ℝ V) : contract f (z * w) =
    contract f z * w + CliffordAlgebra.involute z * contract f w := by
  induction z using induction with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, map_add, map_add, add_mul, add_mul]
    abel
  | ι_mul v x hx =>
    have h : CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ v) = -ExteriorAlgebra.ι ℝ v :=
      CliffordAlgebra.involute_ι _
    rw [mul_assoc, contract_ι_mul, hx, contract_ι_mul, map_mul, h, sub_mul, smul_mul_assoc,
      mul_add, neg_mul, neg_mul, mul_assoc, mul_assoc]
    abel

end Operators

variable {X X' E E' P : Type*} [InvolutiveNeg X] [InvolutiveNeg X'] [InvolutiveNeg E]
  [InvolutiveNeg E'] [InvolutiveNeg P]

/-- The Fock space of pieces with ends: the exterior algebra on the odd chains, modulo the
contractions with the functionals that vanish at the ends. -/
abbrev Space (y : E → X) : Type _ :=
  ExteriorAlgebra ℝ (Chain X) ⧸ relations (functionals (vanishing y))

/-- The class of an element of the exterior algebra. -/
abbrev Space.mk (y : E → X) : ExteriorAlgebra ℝ (Chain X) →ₗ[ℝ] Space y :=
  Submodule.mkQ _

omit [InvolutiveNeg E] in
theorem mk_contract {x : E → X} {u : Dual ℝ (Chain X)} (hu : u ∈ vanishing x)
    (z : ExteriorAlgebra ℝ (Chain X)) : Space.mk x (contract u z) = 0 := by
  have := op_mem (mem_functionals hu) z
  rw [op_zero_left] at this
  exact (Submodule.Quotient.mk_eq_zero _).2 (neg_mem_iff.1 this)

/-- The action of the ends on the Fock space: multiplication by the piece minus contraction, with a
sign, with its coefficient. -/
def IsEnds.act {x : E → X} {τ : E → ℝ} (h : IsEnds x τ) (w : Chain E) : Space x →ₗ[ℝ] Space x :=
  Submodule.mapQ _ _ (op (h.pair w)) fun _ hz => op_mem_relations (by
    rintro _ ⟨f, hf, rfl⟩
    rw [h.fst_pair]
    refine (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans ?_)
    exact LinearMap.congr_fun (Chain.hom_ext fun e => by
      rw [LinearMap.comp_apply, Chain.map_of]
      exact hf e : f ∘ₗ Chain.map x h.map_neg = 0) w) hz

theorem IsEnds.act_of_eq_neg {x : E → X} {τ : E → ℝ} (h : IsEnds x τ) {e : E} (he : e = -e) :
    h.act (.of e) = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  refine (congrArg (fun w => Space.mk x (op (h.pair w) z)) (Chain.of_eq_zero he)).trans ?_
  rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
  rfl

theorem IsEnds.act_act {x : E → X} {τ : E → ℝ} (h : IsEnds x τ) (w : Chain E) (e : E)
    (z : Space x) : h.act w (h.act (.of e) z) =
      -(2 * τ e * Chain.coeff e w) • z - h.act (.of e) (h.act w z) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  have := op_op (h.pair w) (h.pair (.of e)) z
  rw [h.pair_of, LinearMap.smul_apply, smul_eq_mul, h.green, ← h.pair_of] at this
  exact congrArg (Space.mk x) this

namespace IsCut

variable {x : E' → X'} {τ : E' → ℝ} {a b : P → E'} {o : E → E'} {π : X' → X} {y : E → X}
  (h : IsCut x τ a b o π y)

include h

/-- The linear map `σ` chooses, for each of the glued pieces, a combination of the pieces from which
it is glued. -/
structure IsSection (σ : Chain X →ₗ[ℝ] Chain X') : Prop where
  proj_comp : h.proj ∘ₗ σ = .id
  mem_span : ∀ ξ, σ (.of ξ) ∈ Submodule.span ℝ (Chain.of '' {η | π η = ξ})

theorem exists_isSection (r : X → X') (hr : ∀ ξ, π (r ξ) = ξ) :
    ∃ σ, h.IsSection σ ∧ ∀ ξ, r (-ξ) = -r ξ → σ (.of ξ) = .of (r ξ) := by
  have hσ (ξ) : π (-r (-ξ)) = ξ := by rw [h.proj_neg, hr, neg_neg]
  refine ⟨Chain.lift (fun ξ => (2⁻¹ : ℝ) • (.of (r ξ) + .of (-r (-ξ)))) fun ξ => ?_,
    ⟨Chain.hom_ext fun ξ => ?_, fun ξ => ?_⟩, fun ξ hξ => ?_⟩
  · rw [neg_neg, Chain.of_neg, Chain.of_neg, ← smul_neg, neg_add, neg_neg, add_comm]
  · rw [LinearMap.comp_apply, Chain.lift_of, map_smul, map_add, Chain.map_of, Chain.map_of, hr, hσ,
      ← two_smul ℝ, inv_smul_smul₀ two_ne_zero, LinearMap.id_apply]
  · rw [Chain.lift_of]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.subset_span ⟨_, hr ξ, rfl⟩)
      (Submodule.subset_span ⟨_, hσ ξ, rfl⟩))
  · rw [Chain.lift_of, hξ, neg_neg, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

theorem exists_isSection_of {η : X'} (hη : π η ≠ -π η) :
    ∃ σ, h.IsSection σ ∧ σ (.of (π η)) = .of η := by
  classical
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  let r' : X → X' := fun ξ => if ξ = π η then η else if ξ = -π η then -η else r ξ
  have h₁ : r' (π η) = η := if_pos rfl
  have h₂ : r' (-π η) = -η := (if_neg hη.symm).trans (if_pos rfl)
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_isSection r' fun ξ => by
    dsimp only [r']
    split_ifs with h₁ h₂
    exacts [h₁.symm, (h.proj_neg η).trans h₂.symm, hr ξ]
  exact ⟨σ, hσ, (hσ' _ (by rw [h₁, h₂])).trans (congrArg _ h₁)⟩

namespace IsSection

variable {h} {σ : Chain X →ₗ[ℝ] Chain X'} (hσ : h.IsSection σ)

include hσ

/-- A form that pairs only pieces that are glued together vanishes on the image of a section. -/
theorem form_eq_zero {B : LinearMap.BilinForm ℝ (Chain X')} (hB : ∀ v, B v v = 0)
    (hB' : ∀ η η', π η ≠ π η' → π η ≠ -π η' → B (.of η) (.of η') = 0) (v w : Chain X) :
    B (σ v) (σ w) = 0 := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (Chain.hom_ext fun ξ =>
    Chain.hom_ext fun ξ' => ?_ : B.compl₁₂ σ σ = 0) v) w
  rw [LinearMap.compl₁₂_apply]
  by_cases h₁ : ξ = ξ'
  · rw [h₁, hB, LinearMap.zero_apply, LinearMap.zero_apply]
  by_cases h₂ : ξ = -ξ'
  · rw [h₂, Chain.of_neg, map_neg, map_neg, LinearMap.neg_apply, hB, neg_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]
  refine (Submodule.span_le (p := LinearMap.ker (B.flip (σ (.of ξ'))))).2 ?_ (hσ.mem_span ξ)
  rintro _ ⟨η, rfl, rfl⟩
  refine (Submodule.span_le (p := LinearMap.ker (B (.of η)))).2 ?_ (hσ.mem_span ξ')
  rintro _ ⟨η', rfl, rfl⟩
  exact hB' _ _ h₁ h₂

theorem coeff_comp {η : X'} (h₀ : σ (.of (π η)) = .of η) (hη : π η ≠ -π η) :
    Chain.coeff η ∘ₗ σ = Chain.coeff (π η) := Chain.hom_ext fun ξ => by
  have hη' : η ≠ -η := fun e => hη ((congrArg π e).trans (h.proj_neg η))
  rw [LinearMap.comp_apply]
  by_cases h₁ : π η = ξ
  · rw [← h₁, h₀, Chain.coeff_of_self hη', Chain.coeff_of_self hη]
  by_cases h₂ : π η = -ξ
  · rw [← neg_eq_iff_eq_neg.2 h₂, Chain.of_neg, map_neg, map_neg, map_neg, h₀,
      Chain.coeff_of_self hη', Chain.coeff_of_self hη]
  rw [Chain.coeff_of_ne h₁ h₂]
  refine (Submodule.span_le (p := LinearMap.ker (Chain.coeff η))).2 ?_ (hσ.mem_span ξ)
  rintro _ ⟨η', rfl, rfl⟩
  exact Chain.coeff_of_ne (fun e => h₁ (congrArg π e)) fun e =>
    h₂ ((congrArg π e).trans (h.proj_neg η'))

end IsSection

/-- The projection of the exterior algebra to that of the glued pieces. -/
def reduce : ExteriorAlgebra ℝ (Chain X') →ₗ[ℝ] ExteriorAlgebra ℝ (Chain X) :=
  Fock.reduce h.proj h.exists_form.choose h.exists_form.choose_spec.1

theorem reduce_mem {z : ExteriorAlgebra ℝ (Chain X')} (hz : z ∈ relations h.cut) :
    h.reduce z ∈ relations (functionals (vanishing y)) :=
  Fock.reduce_mem _ h.exists_form.choose_spec.2.2 hz

variable {h} in
theorem IsSection.reduce_map {σ : Chain X →ₗ[ℝ] Chain X'} (hσ : h.IsSection σ)
    (z : ExteriorAlgebra ℝ (Chain X)) : h.reduce (ExteriorAlgebra.map σ z) = z :=
  Fock.reduce_map _ hσ.proj_comp
    (hσ.form_eq_zero h.exists_form.choose_spec.1 h.exists_form.choose_spec.2.1) z

variable {h} in
theorem IsSection.sub_mem [Finite X'] [Finite P] {σ : Chain X →ₗ[ℝ] Chain X'}
    (hσ : h.IsSection σ) (z : ExteriorAlgebra ℝ (Chain X')) :
    z - ExteriorAlgebra.map σ (h.reduce z) ∈ relations h.cut :=
  sub_map_reduce_mem _ hσ.proj_comp
    (hσ.form_eq_zero h.exists_form.choose_spec.1 h.exists_form.choose_spec.2.1)
    (fun q hq => (h.exists_form.choose_spec.2.2 q hq).2) (fun _ => h.exists_mem_cut)
    (fun _ => h.mem_cut_of_mem_vanishing) z

theorem relations_le_cut : relations (functionals (vanishing x)) ≤ relations h.cut :=
  relations_le fun _ hq => op_mem (Submodule.mem_sup_right hq)

/-- The gluing map of Fock spaces. -/
def glue : Space x →ₗ[ℝ] Space y :=
  Submodule.mapQ _ _ h.reduce fun _ hz => h.reduce_mem (h.relations_le_cut hz)

theorem glue_mk (z : ExteriorAlgebra ℝ (Chain X')) : h.glue (.mk x z) = .mk y (h.reduce z) :=
  rfl

theorem glue_act_fst (p : P) (z : Space x) :
    h.glue (h.isEnds.act (.of (a p)) z) = h.glue (h.isEnds.act (.of (b p)) z) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  have key : op (h.isEnds.pair (.of (a p))) z - op (h.isEnds.pair (.of (b p))) z ∈
      relations h.cut := by
    rw [← LinearMap.sub_apply, ← map_sub, ← map_sub, ← h.ends_of]
    exact op_mem (h.pair_ends_mem_cut (.of p)) z
  have := h.reduce_mem key
  rw [map_sub] at this
  exact (Submodule.Quotient.eq _).2 this

variable {h} in
theorem IsSection.glue_map {σ : Chain X →ₗ[ℝ] Chain X'} (hσ : h.IsSection σ)
    (z : ExteriorAlgebra ℝ (Chain X)) : h.glue (.mk x (ExteriorAlgebra.map σ z)) = .mk y z :=
  (h.glue_mk _).trans (congrArg _ (hσ.reduce_map z))

section Universal

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {F F' : Space x →ₗ[ℝ] W}

theorem relations_cut_le_ker
    (hF : ∀ p z, F (h.isEnds.act (.of (a p)) z) = F (h.isEnds.act (.of (b p)) z)) :
    relations h.cut ≤ LinearMap.ker (F ∘ₗ Space.mk x) := by
  refine relations_le fun q₀ hq₀ z => ?_
  obtain ⟨_, ⟨c, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 hq₀
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ ((congrArg F ((Submodule.Quotient.mk_eq_zero _).2 (op_mem hq z))).trans
    (map_zero F))
  refine LinearMap.congr_fun (Chain.hom_ext fun p => ?_ :
    (F ∘ₗ Space.mk x) ∘ₗ LinearMap.applyₗ z ∘ₗ op ∘ₗ h.isEnds.pair ∘ₗ h.ends = 0) c
  have := hF p (.mk x z)
  simp only [LinearMap.comp_apply, h.ends_of, map_sub]
  exact sub_eq_zero.2 this

variable [Finite X'] [Finite P]

variable {h} in
/-- A linear map for which the ends that are glued act in the same way is determined by its values
on the image of a section. -/
theorem IsSection.apply_eq {σ : Chain X →ₗ[ℝ] Chain X'} (hσ : h.IsSection σ)
    (hF : ∀ p z, F (h.isEnds.act (.of (a p)) z) = F (h.isEnds.act (.of (b p)) z))
    (z : ExteriorAlgebra ℝ (Chain X')) :
    F (.mk x z) = F (.mk x (ExteriorAlgebra.map σ (h.reduce z))) :=
  sub_eq_zero.1 ((map_sub (F ∘ₗ Space.mk x) _ _).symm.trans
    (h.relations_cut_le_ker hF (hσ.sub_mem z)))

variable {h} in
theorem IsSection.hom_ext {σ : Chain X →ₗ[ℝ] Chain X'} (hσ : h.IsSection σ)
    (hF : ∀ p z, F (h.isEnds.act (.of (a p)) z) = F (h.isEnds.act (.of (b p)) z))
    (hF' : ∀ p z, F' (h.isEnds.act (.of (a p)) z) = F' (h.isEnds.act (.of (b p)) z))
    (hFF : ∀ z, F (.mk x (ExteriorAlgebra.map σ z)) = F' (.mk x (ExteriorAlgebra.map σ z))) :
    F = F' :=
  Submodule.linearMap_qext _ (LinearMap.ext fun z =>
    (hσ.apply_eq hF z).trans ((hFF _).trans (hσ.apply_eq hF' z).symm))

/-- The Fock space of the glued pieces is universal among the images of that of the pieces for which
the ends that are glued act in the same way. -/
theorem existsUnique_glue
    (hF : ∀ p z, F (h.isEnds.act (.of (a p)) z) = F (h.isEnds.act (.of (b p)) z)) :
    ∃! L : Space y →ₗ[ℝ] W, ∀ z, L (h.glue z) = F z := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  obtain ⟨σ, hσ, -⟩ := h.exists_isSection r hr
  refine ⟨Submodule.liftQ _ (F ∘ₗ Space.mk x ∘ₗ (ExteriorAlgebra.map σ).toLinearMap) fun z hz =>
    h.relations_cut_le_ker hF (map_mem hσ.proj_comp (fun _ => h.mem_cut_of_mem_vanishing) hz),
    fun z => ?_, fun L hL => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    exact (hσ.apply_eq hF z).symm
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    exact (congrArg L (hσ.glue_map z)).symm.trans (hL _)

/-- The gluing map commutes with the action of the remaining ends. -/
theorem glue_act_outer {τ' : E → ℝ} (hy : IsEnds y τ') (hτ : ∀ e, τ (o e) = τ' e) (e : E)
    (z : Space x) : h.glue (h.isEnds.act (.of (o e)) z) = hy.act (.of e) (h.glue z) := by
  by_cases he : e = -e
  · have h₁ : o e = -o e := (congrArg o he).trans (h.outer_neg e)
    rw [h.isEnds.act_of_eq_neg h₁, hy.act_of_eq_neg he, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]
  have hη : π (x (o e)) ≠ -π (x (o e)) := by
    rw [h.proj_outer]
    exact hy.ne_neg he
  obtain ⟨σ, hσ, h₀⟩ := h.exists_isSection_of hη
  refine LinearMap.congr_fun (hσ.hom_ext (F := h.glue ∘ₗ h.isEnds.act (.of (o e)))
    (F' := hy.act (.of e) ∘ₗ h.glue) (fun p z => ?_) (fun p z => ?_) fun z => ?_) z
  · have key {q : E'} (h₁ : q ≠ o e) (h₂ : q ≠ o (-e)) : h.isEnds.act (.of (o e))
        (h.isEnds.act (.of q) z) = -h.isEnds.act (.of q) (h.isEnds.act (.of (o e)) z) := by
      rw [h.isEnds.act_act, Chain.coeff_of_ne h₁ (h.outer_neg e ▸ h₂), mul_zero, neg_zero,
        zero_smul, zero_sub]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, key (h.fst_ne_outer p _) (h.fst_ne_outer p _),
      key (h.snd_ne_outer p _) (h.snd_ne_outer p _), map_neg, map_neg, h.glue_act_fst]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, h.glue_act_fst]
  · have key := map_op σ (.of (y e)) (τ (o e) • Chain.coeff (x (o e))) z
    have h₁ : (τ (o e) • Chain.coeff (x (o e))) ∘ₗ σ = τ' e • Chain.coeff (y e) := by
      rw [LinearMap.smul_comp, hσ.coeff_comp h₀ hη, h.proj_outer, hτ]
    rw [h₁, ← h.proj_outer, h₀, h.proj_outer] at key
    refine (congrArg (fun q => h.glue (.mk x (op q _))) (h.isEnds.pair_of (o e))).trans ?_
    refine (congrArg (fun w => h.glue (.mk x w)) key).symm.trans ((hσ.glue_map _).trans ?_)
    refine (congrArg (fun q => Space.mk y (op q z)) (hy.pair_of e)).symm.trans ?_
    exact congrArg (hy.act (.of e)) (hσ.glue_map z).symm

end Universal

end IsCut

end Fock

end
