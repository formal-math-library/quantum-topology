/-
The steps of the path spaces of spheres of boxes.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BlockComponent
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSchur

/-!
# Steps of spheres of boxes

A sphere with `m` boxes and one further label is decomposed by pants along the block of its first
`m` points.  With one-dimensional pants along the edges of a graded graph and none elsewhere, the
components are steps to the spheres with one box fewer, and the half turn of the last two boxes is
a matrix of the four-pointed sphere.

## Main definitions

* `FarTopology.ConformalBlocks.boxComb`, `FarTopology.ConformalBlocks.boxPants`,
  `FarTopology.ConformalBlocks.boxQuad`: the labelled spheres.
* `FarTopology.ConformalBlocks.HasBoxPaths`: the dimensions asked of the pants.
* `FarTopology.ConformalBlocks.boxStep`: the steps; `FarTopology.ConformalBlocks.boxBlock`: the
  matrix of the last half turn.

## Main results

* `FarTopology.ConformalBlocks.subsingleton_boxComb`,
  `FarTopology.ConformalBlocks.eq_zero_of_boxStep`,
  `FarTopology.ConformalBlocks.exists_boxStep_eq`: the steps are coordinates.
* `FarTopology.ConformalBlocks.boxStep_boxTurn`: the steps commute with the turns below.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} (β : Λ)

/-- The labels `β, …, β, x` of `m + 1` points. -/
def combLabel (m : ℕ) (x : Λ) : Fin (m + 1) → Λ :=
  Fin.snoc (fun _ => β) x

/-- The sphere with `m` boxes and a last point labelled `x`. -/
def boxComb (m : ℕ) (x : Λ) : Labeled Λ :=
  standardLabeled (combLabel β m x)

/-- The pants with a box between the labels `d` and `z`. -/
def boxPants (d z : Λ) : Labeled Λ :=
  standardLabeled ![d, β, z]

/-- The sphere with two boxes between the labels `d` and `z`. -/
def boxQuad (d z : Λ) : Labeled Λ :=
  standardLabeled ![d, β, β, z]

/-- The last label of a comb. -/
theorem combLabel_last (m : ℕ) (x : Λ) : combLabel β m x (Fin.last m) = x :=
  Fin.snoc_last _ _

/-- The other labels of a comb are boxes. -/
theorem combLabel_of_lt (m : ℕ) (x : Λ) {j : Fin (m + 1)} (h : (j : ℕ) < m) :
    combLabel β m x j = β := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt (b := Fin.last m) h)
  exact Fin.snoc_castSucc _ _ _

/-- The half turn of two boxes keeps the labels of a comb. -/
theorem combLabel_swap {m i : ℕ} (hi : i + 1 < m) (x : Λ) (j : Fin (m + 1)) :
    combLabel β m x (_root_.Equiv.swap (⟨i, by omega⟩ : Fin (m + 1)) (⟨i, by omega⟩ + 1) j) =
      combLabel β m x j := by
  have h1 : ((⟨i, by omega⟩ + 1 : Fin (m + 1)) : ℕ) = i + 1 := by
    simp [Fin.val_add, Nat.mod_eq_of_lt (show i + 1 < m + 1 by omega),
      show 1 % (m + 1) = 1 from Nat.one_mod_eq_one.2 (by omega)]
  rw [_root_.Equiv.swap_apply_def]
  split_ifs with e1 e2
  · rw [combLabel_of_lt β m x (show _ < m by rw [h1]; omega), e1, combLabel_of_lt β m x]
    show i < m
    omega
  · rw [combLabel_of_lt β m x (show ((⟨i, by omega⟩ : Fin (m + 1)) : ℕ) < m by
      show i < m
      omega), e2, combLabel_of_lt β m x (show _ < m by rw [h1]; omega)]
  · rfl

/-- The half turn of the boxes `i` and `i + 1` of a comb. -/
def boxTurnHom {m i : ℕ} (hi : i + 1 < m) (x : Λ) : boxComb β m x ⟶ boxComb β m x :=
  standardHom (halfTurn (m + 1) (by omega) ⟨i, by omega⟩) _
    (halfTurn_apply (m + 1) (by omega) ⟨i, by omega⟩) (combLabel_swap β hi x) 0

/-- The half turn of the two boxes of a quadrangle. -/
def boxQuadTurnHom (d z : Λ) : boxQuad β d z ⟶ boxQuad β d z :=
  standardHom (halfTurn 4 (by omega) (1 : Fin 4)) _ (halfTurn_apply 4 (by omega) (1 : Fin 4))
    (fun j => show ![d, β, β, z] (_root_.Equiv.swap (1 : Fin 4) (1 + 1) j) = _ by
      fin_cases j <;> rfl) 0

/-- Contraction is linear in the functional. -/
theorem contract_smul {B Y : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup Y] [Module ℂ Y]
    (r : ℂ) (φ : Y →ₗ[ℂ] ℂ) (z : B ⊗[ℂ] Y) : contract (r • φ) z = r • contract φ z := by
  induction z with
  | zero => simp
  | tmul b y => simp [contract_tmul, smul_smul]
  | add u v hu hv => simp [hu, hv]

/-- Every functional is a multiple of a bijective one. -/
theorem exists_smul_of_bijective {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {ψ : Y →ₗ[ℂ] ℂ}
    (h : Function.Bijective ψ) (φ : Y →ₗ[ℂ] ℂ) : ∃ r : ℂ, φ = r • ψ := by
  obtain ⟨y₁, hy₁⟩ := h.2 1
  refine ⟨φ y₁, LinearMap.ext fun y => ?_⟩
  conv_lhs => rw [show y = ψ y • y₁ from h.1 (by simp [hy₁])]
  simp [mul_comm]

/-- A tensor with a trivial first factor is zero. -/
theorem tensor_eq_zero_of_left {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (h : Subsingleton A) (z : A ⊗[ℂ] B) : z = 0 := by
  induction z with
  | zero => rfl
  | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
  | add u v hu hv => rw [hu, hv, add_zero]

/-- A tensor with a trivial second factor is zero. -/
theorem tensor_eq_zero_of_right {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] (h : Subsingleton B) (z : A ⊗[ℂ] B) : z = 0 := by
  induction z with
  | zero => rfl
  | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
  | add u v hu hv => rw [hu, hv, add_zero]

variable [LabelSet Λ]

variable {β} in
/-- The labels along pants after `m` boxes. -/
theorem isPairLabelling_step {m : ℕ} {c : BlockMap m 2} {G : BlockGlueing m 2 c}
    (hG : IsBlockNumbered G) (x z : Λ) :
    IsPairLabelling (A := boxComb β m x) (B := boxPants β (LabelSet.dual x) z)
      (Z := boxComb β (m + 1) z) (a := standardNumbering (m + 1) (Fin.last m))
      (b := standardNumbering 3 0) G :=
  isPairLabelling_block hG (combLabel β m x) ![LabelSet.dual x, β, z] (combLabel β (m + 1) z)
    (by rw [combLabel_last]; rfl)
    (fun j => by
      rw [combLabel_of_lt β _ z (show _ < m + 1 by show (j : ℕ) < m + 1; omega),
        combLabel_of_lt β m x (show ((j.castSucc : Fin (m + 1)) : ℕ) < m from j.2)])
    (fun j => by
      fin_cases j
      · exact combLabel_of_lt β _ z (show m + 0 < m + 1 by omega)
      · exact combLabel_last β (m + 1) z)

variable {β} in
/-- The labels along a four-pointed sphere after `m` boxes. -/
theorem isPairLabelling_quad {m : ℕ} {c : BlockMap m 3} {G : BlockGlueing m 3 c}
    (hG : IsBlockNumbered G) (x z : Λ) :
    IsPairLabelling (A := boxComb β m x) (B := boxQuad β (LabelSet.dual x) z)
      (Z := boxComb β (m + 2) z) (a := standardNumbering (m + 1) (Fin.last m))
      (b := standardNumbering 4 0) G :=
  isPairLabelling_block hG (combLabel β m x) ![LabelSet.dual x, β, β, z] (combLabel β (m + 2) z)
    (by rw [combLabel_last]; rfl)
    (fun j => by
      rw [combLabel_of_lt β _ z (show _ < m + 2 by show (j : ℕ) < m + 2; omega),
        combLabel_of_lt β m x (show ((j.castSucc : Fin (m + 1)) : ℕ) < m from j.2)])
    (fun j => by
      fin_cases j
      · exact combLabel_of_lt β _ z (show m + 0 < m + 2 by omega)
      · exact combLabel_of_lt β _ z (show m + 1 < m + 2 by omega)
      · exact combLabel_last β (m + 2) z)

variable {β} in
/-- The labels along the middle of a four-pointed sphere. -/
theorem isPairLabelling_middle {c : BlockMap 2 2} {G : BlockGlueing 2 2 c}
    (hG : IsBlockNumbered G) (d x z : Λ) :
    IsPairLabelling (A := boxPants β d x) (B := boxPants β (LabelSet.dual x) z)
      (Z := boxQuad β d z) (a := standardNumbering 3 (Fin.last 2))
      (b := standardNumbering 3 0) G :=
  isPairLabelling_block hG ![d, β, x] ![LabelSet.dual x, β, z] ![d, β, β, z] rfl
    (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)

variable [Finite Λ] {I : ℕ → Type} (edge : ∀ m, I m → I (m + 1) → Prop)
  (out : ∀ m, I m → Λ) (V : BordismB.ModularFunctor Λ)

/-- **The dimensions of paths of boxes**: discs carry the roots, pants with a box the edges, each
once; `out m μ` is the last label of a comb whose boxes fuse to `μ`. -/
structure HasBoxPaths : Prop where
  /-- The labels of one level differ. -/
  injective : ∀ m, Function.Injective (out m)
  /-- Every vertex has a predecessor. -/
  pred : ∀ m ν, ∃ μ, edge m μ ν
  /-- A disc with another label has no space. -/
  root_ne : ∀ x, (∀ ρ, x ≠ out 0 ρ) → Subsingleton (V.obj (boxComb β 0 x))
  /-- A disc with the root has a line. -/
  root : ∀ ρ, Module.finrank ℂ (V.obj (boxComb β 0 (out 0 ρ))) = 1
  /-- Pants off the edges have no space. -/
  pants_ne : ∀ m μ z, (∀ ν, edge m μ ν → z ≠ out (m + 1) ν) →
    Subsingleton (V.obj (boxPants β (LabelSet.dual (out m μ)) z))
  /-- Pants along an edge have a line. -/
  pants : ∀ m μ ν, edge m μ ν →
    Module.finrank ℂ (V.obj (boxPants β (LabelSet.dual (out m μ)) (out (m + 1) ν))) = 1

open Classical in
/-- A coordinate of the pants of an edge, zero off the edges. -/
def pantsForm (m : ℕ) (μ : I m) (ν : I (m + 1)) :
    V.obj (boxPants β (LabelSet.dual (out m μ)) (out (m + 1) ν)) →ₗ[ℂ] ℂ :=
  if edge m μ ν then Classical.epsilon fun φ : V.obj
    (boxPants β (LabelSet.dual (out m μ)) (out (m + 1) ν)) →ₗ[ℂ] ℂ => Function.Bijective φ else 0

variable {β edge out V}

/-- Along an edge the coordinate is bijective. -/
theorem HasBoxPaths.bijective_pantsForm (hV : HasBoxPaths β edge out V) {m : ℕ} {μ : I m}
    {ν : I (m + 1)} (h : edge m μ ν) : Function.Bijective (pantsForm β edge out V m μ ν) := by
  classical
  rw [pantsForm, if_pos h]
  have := Module.finite_of_finrank_eq_succ (hV.pants m μ ν h)
  have hex : ∃ φ : V.obj (boxPants β (LabelSet.dual (out m μ)) (out (m + 1) ν)) →ₗ[ℂ] ℂ,
      Function.Bijective φ :=
    ⟨(LinearEquiv.ofFinrankEq _ ℂ ((hV.pants m μ ν h).trans
      (Module.finrank_self ℂ).symm)).toLinearMap, LinearEquiv.bijective _⟩
  exact Classical.epsilon_spec hex

variable (β edge out V)

/-- **The step** from `m + 1` boxes ending in `ν` to `m` boxes ending in `μ`. -/
def boxStep {m : ℕ} {c : BlockMap m 2} {G : BlockGlueing m 2 c} (hG : IsBlockNumbered G)
    (μ : I m) (ν : I (m + 1)) :
    V.obj (boxComb β (m + 1) (out (m + 1) ν)) →ₗ[ℂ] V.obj (boxComb β m (out m μ)) :=
  contract (pantsForm β edge out V m μ ν) ∘ₗ
    pairComponent V (isPairLabelling_step hG (out m μ) (out (m + 1) ν))

open Classical in
/-- The half turn of the boxes `i` and `i + 1`, the identity out of range. -/
def boxTurn (m i : ℕ) (x : Λ) : V.obj (boxComb β m x) →ₗ[ℂ] V.obj (boxComb β m x) :=
  if hi : i + 1 < m then (V.map (boxTurnHom β hi x)).hom.hom else LinearMap.id

/-- A coordinate of the four-pointed sphere: the path through `ρ`. -/
def quadForm {c : BlockMap 2 2} {G : BlockGlueing 2 2 c} (hG : IsBlockNumbered G) (m : ℕ)
    (σ : I m) (ρ : I (m + 1)) (ν : I (m + 2)) :
    V.obj (boxQuad β (LabelSet.dual (out m σ)) (out (m + 2) ν)) →ₗ[ℂ] ℂ :=
  pantsForm β edge out V (m + 1) ρ ν ∘ₗ (TensorProduct.lid ℂ _).toLinearMap ∘ₗ
    (pantsForm β edge out V m σ ρ).rTensor _ ∘ₗ
      pairComponent V (isPairLabelling_middle hG (LabelSet.dual (out m σ)) (out (m + 1) ρ)
        (out (m + 2) ν))

open Classical in
/-- The vector of the four-pointed sphere of the path through `ρ`. -/
def quadVector {c : BlockMap 2 2} {G : BlockGlueing 2 2 c} (hG : IsBlockNumbered G) (m : ℕ)
    (σ : I m) (ρ : I (m + 1)) (ν : I (m + 2)) :
    V.obj (boxQuad β (LabelSet.dual (out m σ)) (out (m + 2) ν)) :=
  Classical.epsilon fun v => ∀ ρ', quadForm β edge out V hG m σ ρ' ν v = if ρ' = ρ then 1 else 0

open Classical in
/-- **The matrix of the half turn of two boxes**: row `ρ'` and column `ρ`, zero off the paths. -/
def boxBlock {c : BlockMap 2 2} {G : BlockGlueing 2 2 c} (hG : IsBlockNumbered G) (m : ℕ)
    (σ : I m) (ρ' ρ : I (m + 1)) (ν : I (m + 2)) : ℂ :=
  if edge m σ ρ ∧ edge (m + 1) ρ ν then
    quadForm β edge out V hG m σ ρ' ν
      (V.map (boxQuadTurnHom β (LabelSet.dual (out m σ)) (out (m + 2) ν))
        (quadVector β edge out V hG m σ ρ ν))
  else 0

variable {β edge out V}

/-- **A comb whose last label ends no path has no space.** -/
theorem subsingleton_boxComb (hV : HasBoxPaths β edge out V) {cP : ∀ m, BlockMap m 2}
    (P : ∀ m, BlockGlueing m 2 (cP m)) (hP : ∀ m, IsBlockNumbered (P m)) :
    ∀ m x, (∀ μ, x ≠ out m μ) → Subsingleton (V.obj (boxComb β m x))
  | 0, x, hx => hV.root_ne x hx
  | m + 1, x, hx => by
    refine subsingleton_of_forall_eq 0 fun v => eq_zero_of_components _ _
      (fun μ => isPairLabelling_step (hP m) μ x) (fun μ => by
        show (boxComb β m μ).label _ = μ
        exact (standardLabeled_label _ _).trans (combLabel_last β m μ)) fun μ => ?_
    by_cases hμ : ∃ ρ, μ = out m ρ
    · obtain ⟨ρ, rfl⟩ := hμ
      exact tensor_eq_zero_of_right (hV.pants_ne m ρ x fun ν _ => hx ν) _
    · push Not at hμ
      exact tensor_eq_zero_of_left (subsingleton_boxComb hV P hP m μ hμ) _

/-- **A vector all of whose steps vanish is zero.** -/
theorem eq_zero_of_boxStep (hV : HasBoxPaths β edge out V) {cP : ∀ m, BlockMap m 2}
    (P : ∀ m, BlockGlueing m 2 (cP m)) (hP : ∀ m, IsBlockNumbered (P m)) {m : ℕ} {ν : I (m + 1)}
    {x : V.obj (boxComb β (m + 1) (out (m + 1) ν))}
    (hx : ∀ μ, edge m μ ν → boxStep β edge out V (hP m) μ ν x = 0) : x = 0 := by
  refine eq_zero_of_components _ _ (fun μ => isPairLabelling_step (hP m) μ (out (m + 1) ν))
    (fun μ => (standardLabeled_label _ _).trans (combLabel_last β m μ)) fun μ => ?_
  by_cases hμ : ∃ ρ, μ = out m ρ
  · obtain ⟨ρ, rfl⟩ := hμ
    by_cases he : edge m ρ ν
    · refine eq_of_contract fun φ => ?_
      have h0 : contract (pantsForm β edge out V m ρ ν)
          (pairComponent V (isPairLabelling_step (hP m) (out m ρ) (out (m + 1) ν)) x) = 0 := hx ρ he
      obtain ⟨r, hφ⟩ := exists_smul_of_bijective (hV.bijective_pantsForm he) φ
      refine (congrArg (fun ψ => contract ψ _) hφ).trans ((contract_smul _ _ _).trans ?_)
      exact ((congrArg (r • ·) h0).trans (smul_zero _)).trans (map_zero _).symm
    · exact tensor_eq_zero_of_right
        (hV.pants_ne m ρ (out (m + 1) ν) fun ν' h' e => he (hV.injective _ e ▸ h')) _
  · push Not at hμ
    exact tensor_eq_zero_of_left (subsingleton_boxComb hV P hP m μ hμ) _

/-- **Every family is the family of steps of a vector.** -/
theorem exists_boxStep_eq (hV : HasBoxPaths β edge out V) {m : ℕ} {c : BlockMap m 2}
    {G : BlockGlueing m 2 c} (hG : IsBlockNumbered G) (ν : I (m + 1))
    (f : ∀ μ, V.obj (boxComb β m (out m μ))) :
    ∃ x, ∀ μ, edge m μ ν → boxStep β edge out V hG μ ν x = f μ := by
  have hy : ∀ ρ, edge m ρ ν → ∃ y : V.obj (boxPants β (LabelSet.dual (out m ρ)) (out (m + 1) ν)),
      pantsForm β edge out V m ρ ν y = 1 := fun ρ h => (hV.bijective_pantsForm h).2 1
  choose y hy using hy
  have hT : ∀ μ, ∃ T : V.obj (boxComb β m μ) ⊗[ℂ]
      V.obj (boxPants β (LabelSet.dual μ) (out (m + 1) ν)), ∀ ρ (h : edge m ρ ν) (e : out m ρ = μ),
        T = e ▸ (f ρ ⊗ₜ[ℂ] y ρ h) := fun μ => by
    by_cases h : ∃ ρ, edge m ρ ν ∧ out m ρ = μ
    · obtain ⟨ρ, hρ, rfl⟩ := h
      exact ⟨f ρ ⊗ₜ[ℂ] y ρ hρ, fun ρ' h' e => by cases hV.injective m e; rfl⟩
    · exact ⟨0, fun ρ h' e => absurd ⟨ρ, h', e⟩ h⟩
  choose T hT using hT
  obtain ⟨z, hz⟩ := exists_forall_components _ _
    (fun μ => isPairLabelling_step hG μ (out (m + 1) ν))
    (fun μ => (standardLabeled_label _ _).trans (combLabel_last β m μ)) T
  refine ⟨z, fun ρ h => ?_⟩
  refine (congrArg (contract _) ((hz (out m ρ)).trans (hT _ ρ h rfl))).trans ?_
  exact (contract_tmul _ _ _).trans ((congrArg (· • f ρ) (hy ρ h)).trans (one_smul _ _))

/-- **The steps commute with the turns below.** -/
theorem boxStep_boxTurn {m i : ℕ} (hi : i + 1 < m) {c : BlockMap m 2} {G : BlockGlueing m 2 c}
    (hG : IsBlockNumbered G) (hL : LiftsLeft G) (μ : I m) (ν : I (m + 1))
    (x : V.obj (boxComb β (m + 1) (out (m + 1) ν))) :
    boxStep β edge out V hG μ ν (boxTurn β V (m + 1) i (out (m + 1) ν) x) =
      boxTurn β V m i (out m μ) (boxStep β edge out V hG μ ν x) := by
  rw [boxTurn, dif_pos (show i + 1 < m + 1 by omega), boxTurn, dif_pos hi]
  show contract _ (pairComponent V _ (V.map (boxTurnHom β (show i + 1 < m + 1 by omega) _) x)) = _
  rw [pairComponent_natural (isPairLabelling_step hG (out m μ) (out (m + 1) ν))
    (isPairLabelling_step hG (out m μ) (out (m + 1) ν)) (boxTurnHom β hi (out m μ)) (𝟙 _)
    (boxTurnHom β (show i + 1 < m + 1 by omega) (out (m + 1) ν)) rfl (hL i hi) x,
    V.map_id]
  exact contract_map _ _ _

end FarTopology.ConformalBlocks
