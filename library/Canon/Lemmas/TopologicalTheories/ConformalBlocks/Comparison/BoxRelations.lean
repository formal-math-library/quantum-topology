/-
The quadratic and twist relations of the matrix of the half turn of two boxes.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxMatrix
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereRelations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TwistRelations
import Canon.Lemmas.Bordism.MarkedDiffeo

/-!
# Relations of the blocks of two boxes

On the four-pointed sphere with two boxes between two labels the half turn of the boxes is, up to
the rotation by one step, glued from the half turn of pants with two boxes, and the square of the
half turn of the outer label with the first box is glued from a twist of pants.  So an equation of
degree two of the pants passes to the matrix of the half turn, and the full twist of three points
among four gives its relation with the diagonal matrix of the twists.

## Main results

* `FarTopology.ConformalBlocks.sum_boxBlock_mul`: the quadratic relation.
* `FarTopology.ConformalBlocks.sum_boxBlock_twist`: the relation with the twists.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type}

/-- Two boxes at the first points keep their labels under the half turn. -/
theorem pairLabel_swap {n : ℕ} (l : Fin (n + 2) → Λ) (h : l 0 = l 1) (j : Fin (n + 2)) :
    l (_root_.Equiv.swap (0 : Fin (n + 2)) (0 + 1) j) = l j := by
  rw [zero_add, _root_.Equiv.swap_apply_def]
  split_ifs with e e'
  · rw [e, h]
  · rw [e', h]
  · rfl

/-- An equation of degree two of a map holds for its tensor with an identity. -/
theorem tensor_map_sq {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {f : A →ₗ[ℂ] A} {r p : ℂ} (h : ∀ x, f (f x) = r • f x - p • x) (t : A ⊗[ℂ] B) :
    TensorProduct.map f LinearMap.id (TensorProduct.map f LinearMap.id t) =
      r • TensorProduct.map f LinearMap.id t - p • t := by
  induction t with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, smul_add, hu, hv]
    abel
  | tmul u v => simp [h, TensorProduct.sub_tmul, TensorProduct.smul_tmul']

/-- A composite of diffeomorphisms of a standard sphere permutes the points by the composite. -/
theorem trans_apply_standardPoint {n : ℕ}
    {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)}
    {σ τ : _root_.Equiv.Perm (Fin n)} (hσ : ∀ j, φ.1 (standardPoint n j) = standardPoint n (σ j))
    (hτ : ∀ j, ψ.1 (standardPoint n j) = standardPoint n (τ j)) (j : Fin n) :
    (φ.trans ψ).1 (standardPoint n j) = standardPoint n ((σ.trans τ) j) :=
  (congrArg ψ.1 (hσ j)).trans (hτ (σ j))

/-- Labels which correspond under two permutations correspond under the composite. -/
theorem trans_label {n : ℕ} {σ τ : _root_.Equiv.Perm (Fin n)} {l l' l'' : Fin n → Λ}
    (h : ∀ j, l' (σ j) = l j) (h' : ∀ j, l'' (τ j) = l' j) (j : Fin n) :
    l'' ((σ.trans τ) j) = l j :=
  (h' (σ j)).trans (h j)

variable (β : Λ)

/-- The half turn of the two boxes which come first among four points. -/
def firstTurnHom (d z : Λ) :
    standardLabeled ![β, β, z, d] ⟶ standardLabeled ![β, β, z, d] :=
  standardHom (halfTurn 4 (by omega) 0) _ (halfTurn_apply 4 (by omega) 0)
    (pairLabel_swap ![β, β, z, d] rfl) 0

/-- The rotation carries the half turn of the first two points to that of the next two. -/
theorem firstTurnHom_comp (d z : Λ) :
    firstTurnHom β d z ≫ rigidStepHom (l' := ![d, β, β, z]) (fun j => by fin_cases j <;> rfl) 0 =
      rigidStepHom (l' := ![d, β, β, z]) (fun j => by fin_cases j <;> rfl) 0 ≫
        boxQuadTurnHom β d z := by
  refine (standardHom_comp _ _ _ _ _ _ _ _ 0 0).trans ?_
  refine Eq.trans ?_ (standardHom_comp _ _ _ _ _ _ _ _ 0 0).symm
  refine standardHom_congr ?_ _ _ _ _ _
  rw [halfTurn_trans_rigidStep]
  exact Morphism.Isotopic.refl _

variable [LabelSet Λ] [Finite Λ] {V : BordismB.ModularFunctor Λ} {c₂ : BlockMap 2 2}
  {G : BlockGlueing 2 2 c₂}

omit [Finite Λ] in
/-- The labels of pants with two boxes in front of two further points. -/
theorem isPairLabelling_first (hG : IsBlockNumbered G) (μ d z : Λ) :
    IsPairLabelling (A := standardLabeled ![β, β, μ])
      (B := standardLabeled ![LabelSet.dual μ, z, d]) (Z := standardLabeled ![β, β, z, d])
      (a := standardNumbering 3 (Fin.last 2)) (b := standardNumbering 3 0) G :=
  isPairLabelling_block hG ![β, β, μ] ![LabelSet.dual μ, z, d] ![β, β, z, d] rfl
    (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)

/-- Two morphisms of standard spheres in a row act as the composite. -/
theorem map_map_standardHom {n : ℕ}
    {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)}
    {σ τ : _root_.Equiv.Perm (Fin n)} (hσ : ∀ j, φ.1 (standardPoint n j) = standardPoint n (σ j))
    (hτ : ∀ j, ψ.1 (standardPoint n j) = standardPoint n (τ j)) {l l' l'' : Fin n → Λ}
    (h : ∀ j, l' (σ j) = l j) (h' : ∀ j, l'' (τ j) = l' j) (v : V.obj (standardLabeled l)) :
    V.map (standardHom ψ τ hτ h' 0) (V.map (standardHom φ σ hσ h 0) v) =
      V.map (standardHom (φ.trans ψ) (σ.trans τ) (trans_apply_standardPoint hσ hτ)
        (trans_label h h') 0) v :=
  (map_comp_apply V _ _ v).symm.trans (congrArg (fun f => V.map f v)
    (standardHom_comp φ ψ σ τ hσ hτ h h' 0 0))

variable {β}

/-- An equation of degree two of the half turn of two boxes in pants holds for the half turn of
two boxes among four points. -/
theorem boxQuadTurn_sq (hG : IsBlockNumbered G) (hL : LiftsLeft G) {a b : ℂ}
    (hab : ∀ (x : Λ) (v : V.obj (standardLabeled ![β, β, x])),
      V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0)
        (V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0) v) =
        (a + b) • V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0) v - (a * b) • v)
    (d z : Λ) (w : V.obj (boxQuad β d z)) :
    V.map (boxQuadTurnHom β d z) (V.map (boxQuadTurnHom β d z) w) =
      (a + b) • V.map (boxQuadTurnHom β d z) w - (a * b) • w := by
  have h0 : ∀ u : V.obj (standardLabeled ![β, β, z, d]),
      V.map (firstTurnHom β d z) (V.map (firstTurnHom β d z) u) =
        (a + b) • V.map (firstTurnHom β d z) u - (a * b) • u := by
    intro u
    refine sub_eq_zero.1 (eq_zero_of_components _ _
      (fun μ => isPairLabelling_first β hG μ d z)
      (fun μ => standardLabeled_label ![β, β, μ] (2 : Fin 3)) fun μ => ?_)
    have key : ∀ u, pairComponent V (isPairLabelling_first β hG μ d z)
        (V.map (firstTurnHom β d z) u) =
          TensorProduct.map (V.map (standardHom (halfTurn 3 (by omega) 0) _
            (halfTurn_apply 3 (by omega) 0) (pairLabel_swap ![β, β, μ] rfl) 0)).hom.hom
            LinearMap.id (pairComponent V (isPairLabelling_first β hG μ d z) u) := fun u => by
      rw [pairComponent_natural (isPairLabelling_first β hG μ d z)
        (isPairLabelling_first β hG μ d z)
        (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, μ] rfl) 0) (𝟙 _) (firstTurnHom β d z) rfl
        (hL 0 (by omega)) u, V.map_id]
      rfl
    rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero]
    exact ((key _).trans (congrArg _ (key u))).trans ((tensor_map_sq (hab μ) _).trans
      (congrArg (fun x => (a + b) • x - (a * b) • _) (key u)).symm)
  have hc : ∀ u, V.map (boxQuadTurnHom β d z)
      (V.map (rigidStepHom (l := ![β, β, z, d]) (l' := ![d, β, β, z])
        (fun j => by fin_cases j <;> rfl) 0) u) =
        V.map (rigidStepHom (l := ![β, β, z, d]) (l' := ![d, β, β, z])
          (fun j => by fin_cases j <;> rfl) 0) (V.map (firstTurnHom β d z) u) := fun u => by
    exact (map_comp_apply V _ _ u).symm.trans
      ((congrArg (fun f => V.map f u) (firstTurnHom_comp β d z).symm).trans
        (map_comp_apply V _ _ u))
  obtain ⟨u, rfl⟩ := (bijective_map V (rigidStepHom (l := ![β, β, z, d]) (l' := ![d, β, β, z])
    (fun j => by fin_cases j <;> rfl) 0)).2 w
  rw [hc, hc, h0, map_sub, map_smul, map_smul]
  rfl

variable {J : ℕ → Type} [∀ m, Fintype (J m)]
  {e : ∀ m, J m → J (m + 1) → Prop} {out : ∀ m, J m → Λ}

omit [∀ m, Fintype (J m)] in
/-- The half turn of the vector of a path is a column of the matrix. -/
theorem quadForm_turn_quadVector (hG : IsBlockNumbered G) {m : ℕ} {σ : J m}
    {ρ : J (m + 1)} {ν : J (m + 2)} (h₁ : e m σ ρ) (h₂ : e (m + 1) ρ ν) (ρ' : J (m + 1)) :
    quadForm β e out V hG m σ ρ' ν
        (V.map (boxQuadTurnHom β (LabelSet.dual (out m σ)) (out (m + 2) ν))
          (quadVector β e out V hG m σ ρ ν)) = boxBlock β e out V hG m σ ρ' ρ ν := by
  classical
  rw [boxBlock, if_pos ⟨h₁, h₂⟩]

/-- **The quadratic relation of the half turn of two boxes.** -/
theorem sum_boxBlock_mul (hV : HasBoxPaths β e out V) (hG : IsBlockNumbered G)
    (hL : LiftsLeft G) {a b : ℂ}
    (hab : ∀ (x : Λ) (v : V.obj (standardLabeled ![β, β, x])),
      V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0)
        (V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0) v) =
        (a + b) • V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0) v - (a * b) • v)
    (m : ℕ) (σ : J m) (ρ' ρ'' : J (m + 1)) (ν : J (m + 2))
    (h₁ : e m σ ρ'') (h₂ : e (m + 1) ρ'' ν) [DecidableEq (J (m + 1))] :
    ∑ ρ, boxBlock β e out V hG m σ ρ' ρ ν * boxBlock β e out V hG m σ ρ ρ'' ν =
      (a + b) * boxBlock β e out V hG m σ ρ' ρ'' ν - if ρ' = ρ'' then a * b else 0 := by
  have h := congrArg (quadForm β e out V hG m σ ρ' ν)
    (boxQuadTurn_sq hG hL hab (LabelSet.dual (out m σ)) (out (m + 2) ν)
      (quadVector β e out V hG m σ ρ'' ν))
  rw [quadForm_turn hV hG, map_sub, map_smul, map_smul, quadForm_turn_quadVector hG h₁ h₂,
    quadForm_quadVector hV hG h₁ h₂] at h
  simp only [quadForm_turn_quadVector hG h₁ h₂, smul_eq_mul] at h
  rw [h]
  split_ifs <;> simp

/-- A twist at a point after a morphism acting by a scalar acts by the product. -/
theorem map_trans_pointTurn {n : ℕ} [NeZero n] {θ : Λ → ℂ}
    (hθ : ∀ (n : ℕ) [NeZero n] (l : Fin n → Λ) (j : Fin n) (k : ℤ)
      (v : V.obj (standardLabeled l)),
      V.map (pointTurnHom l j k 0) v = θ (l j) ^ k • v)
    {φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)}
    {l : Fin n → Λ} {r : ℂ}
    (hr : ∀ (hσ : ∀ i, φ.1 (standardPoint n i) = standardPoint n (_root_.Equiv.refl (Fin n) i))
      v, V.map (standardHom φ (_root_.Equiv.refl (Fin n)) hσ (l := l) (fun _ => rfl) 0) v = r • v)
    (j : Fin n) (k : ℤ)
    (hσ' : ∀ i, (φ.trans (pointTurn n j k)).1 (standardPoint n i) =
      standardPoint n (_root_.Equiv.refl (Fin n) i))
    (v : V.obj (standardLabeled l)) :
    V.map (standardHom (φ.trans (pointTurn n j k)) (_root_.Equiv.refl (Fin n)) hσ' (l := l)
      (fun _ => rfl) 0) v = (r * θ (l j) ^ k) • v := by
  have hσ : ∀ i, φ.1 (standardPoint n i) = standardPoint n (_root_.Equiv.refl (Fin n) i) :=
    fun i => (pointTurn n j k).1.injective ((hσ' i).trans (pointTurn_apply n j i k).symm)
  have hc : standardHom φ (_root_.Equiv.refl (Fin n)) hσ (l := l) (fun _ => rfl) 0 ≫
      pointTurnHom l j k 0 = standardHom (φ.trans (pointTurn n j k)) (_root_.Equiv.refl (Fin n))
        hσ' (l := l) (fun _ => rfl) 0 :=
    standardHom_comp _ _ _ _ _ _ _ _ 0 0
  rw [← hc, map_comp_apply, hr hσ, map_smul, hθ, smul_smul]

variable (β) in
/-- The half turn of the outer label and the first box, twice. -/
def outerTurnHom (d z : Λ) : boxQuad β d z ⟶ boxQuad β d z :=
  standardHom (halfTurn 4 (by omega) 0) _ (halfTurn_apply 4 (by omega) 0)
      (l := ![d, β, β, z]) (l' := ![β, d, β, z]) (fun j => by fin_cases j <;> rfl) 0 ≫
    standardHom (halfTurn 4 (by omega) 0) _ (halfTurn_apply 4 (by omega) 0)
      (fun j => by fin_cases j <;> rfl) 0

/-- On pants the half turn of the first two points, twice, acts by the twists. -/
theorem map_halfTurn_three_sq {θ : Λ → ℂ}
    (hθ : ∀ (n : ℕ) [NeZero n] (l : Fin n → Λ) (j : Fin n) (k : ℤ)
      (v : V.obj (standardLabeled l)),
      V.map (pointTurnHom l j k 0) v = θ (l j) ^ k • v)
    (d μ : Λ) (v : V.obj (standardLabeled ![d, β, μ])) :
    V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
      (l := ![β, d, μ]) (l' := ![d, β, μ]) (fun j => by fin_cases j <;> rfl) 0)
      (V.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (l := ![d, β, μ]) (l' := ![β, d, μ]) (fun j => by fin_cases j <;> rfl) 0) v) =
      (θ μ / (θ d * θ β)) • v := by
  refine (map_map_standardHom _ _ _ _ v).trans ((congrArg (fun f => V.map f v)
      (standardHom_congr (τ := _root_.Equiv.refl (Fin 3)) isotopic_halfTurn_three _ (fun i => by
        show (pointTurn 3 1 (-1)).1 ((pointTurn 3 0 (-1)).1
          ((pointTurn 3 2 1).1 (standardPoint 3 i))) = standardPoint 3 i
        rw [pointTurn_apply, pointTurn_apply, pointTurn_apply]) _ (fun _ => rfl) 0)).trans ?_)
  refine (map_trans_pointTurn hθ (map_trans_pointTurn hθ (fun _ u => hθ 3 _ 2 1 u) 0 (-1))
    1 (-1) _ v).trans ?_
  refine congrArg (· • v) ?_
  show θ μ ^ (1 : ℤ) * θ d ^ (-1 : ℤ) * θ β ^ (-1 : ℤ) = θ μ / (θ d * θ β)
  rw [zpow_one, zpow_neg_one, zpow_neg_one, div_eq_mul_inv, mul_inv, mul_assoc]

omit [∀ m, Fintype (J m)] in
/-- **The half turn of the outer label and the first box, twice, is diagonal on the paths.** -/
theorem quadForm_outerTurn {θ : Λ → ℂ}
    (hθ : ∀ (n : ℕ) [NeZero n] (l : Fin n → Λ) (j : Fin n) (k : ℤ)
      (v : V.obj (standardLabeled l)),
      V.map (pointTurnHom l j k 0) v = θ (l j) ^ k • v)
    (hθd : ∀ x, θ (LabelSet.dual x) = θ x) (hG : IsBlockNumbered G) (hL : LiftsLeft G) {m : ℕ}
    {σ : J m} (ρ : J (m + 1)) {ν : J (m + 2)}
    (v : V.obj (boxQuad β (LabelSet.dual (out m σ)) (out (m + 2) ν))) :
    quadForm β e out V hG m σ ρ ν
        (V.map (outerTurnHom β (LabelSet.dual (out m σ)) (out (m + 2) ν)) v) =
      θ (out (m + 1) ρ) / (θ (out m σ) * θ β) * quadForm β e out V hG m σ ρ ν v := by
  set d := LabelSet.dual (out m σ)
  set μ := out (m + 1) ρ
  set z := out (m + 2) ν
  have h' : IsPairLabelling (A := standardLabeled ![β, d, μ])
      (B := boxPants β (LabelSet.dual μ) z) (Z := standardLabeled ![β, d, β, z])
      (a := standardNumbering 3 (Fin.last 2)) (b := standardNumbering 3 0) G :=
    isPairLabelling_block hG ![β, d, μ] ![LabelSet.dual μ, β, z] ![β, d, β, z] rfl
      (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)
  have key : ∀ w, pairComponent V (isPairLabelling_middle hG d μ z)
      (V.map (outerTurnHom β d z) w) =
        (θ μ / (θ d * θ β)) • pairComponent V (isPairLabelling_middle hG d μ z) w := by
    intro w
    refine (congrArg _ (map_comp_apply V _ _ w)).trans ?_
    rw [pairComponent_natural h' (isPairLabelling_middle hG d μ z)
        (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (l := ![β, d, μ]) (l' := ![d, β, μ]) (fun j => by fin_cases j <;> rfl) 0)
        (𝟙 _) (standardHom (halfTurn 4 (by omega) 0) _ (halfTurn_apply 4 (by omega) 0)
          (l := ![β, d, β, z]) (l' := ![d, β, β, z]) (fun j => by fin_cases j <;> rfl) 0)
        ((standardLabeled_label ![d, β, μ] (Fin.last 2)).trans
          (standardLabeled_label ![β, d, μ] (Fin.last 2)).symm) (hL 0 (by omega)),
      pairComponent_natural (isPairLabelling_middle hG d μ z) h'
        (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (l := ![d, β, μ]) (l' := ![β, d, μ]) (fun j => by fin_cases j <;> rfl) 0)
        (𝟙 _) (standardHom (halfTurn 4 (by omega) 0) _ (halfTurn_apply 4 (by omega) 0)
          (l := ![d, β, β, z]) (l' := ![β, d, β, z]) (fun j => by fin_cases j <;> rfl) 0)
        ((standardLabeled_label ![β, d, μ] (Fin.last 2)).trans
          (standardLabeled_label ![d, β, μ] (Fin.last 2)).symm) (hL 0 (by omega)),
      V.map_id]
    generalize pairComponent V (isPairLabelling_middle hG d μ z) w = t
    induction t with
    | zero => simp
    | add p q hp hq => simp only [map_add, smul_add, hp, hq]
    | tmul p q =>
      simp only [TensorProduct.map_tmul]
      rw [TensorProduct.smul_tmul']
      exact congrArg (· ⊗ₜ[ℂ] q) (map_halfTurn_three_sq hθ d μ p)
  show pantsForm β e out V (m + 1) ρ ν (TensorProduct.lid ℂ _
    ((pantsForm β e out V m σ ρ).rTensor _ (pairComponent V _ _))) = _
  rw [key, map_smul, map_smul, map_smul, smul_eq_mul, hθd (out m σ)]
  rfl

/-- The full twist of three of four points through half turns acts by the twists. -/
theorem map_turn_outerTurn_sq {θ : Λ → ℂ}
    (hθ : ∀ (n : ℕ) [NeZero n] (l : Fin n → Λ) (j : Fin n) (k : ℤ)
      (v : V.obj (standardLabeled l)),
      V.map (pointTurnHom l j k 0) v = θ (l j) ^ k • v)
    (d z : Λ) (v : V.obj (boxQuad β d z)) :
    V.map (outerTurnHom β d z) (V.map (boxQuadTurnHom β d z)
      (V.map (outerTurnHom β d z) (V.map (boxQuadTurnHom β d z) v))) =
      (θ z / (θ d * θ β * θ β)) • v := by
  have ho : ∀ w, V.map (outerTurnHom β d z) w = _ := fun w =>
    (map_comp_apply V _ _ w).trans (map_map_standardHom (halfTurn_apply 4 (by omega) 0)
      (halfTurn_apply 4 (by omega) 0) _ _ w)
  have h2 : ∀ w, V.map (outerTurnHom β d z) (V.map (boxQuadTurnHom β d z) w) = _ := fun w =>
    (ho _).trans (map_map_standardHom (halfTurn_apply 4 (by omega) 1)
      (trans_apply_standardPoint (halfTurn_apply 4 (by omega) 0) (halfTurn_apply 4 (by omega) 0))
      _ _ w)
  refine ((h2 _).trans (congrArg _ (h2 v))).trans ?_
  refine (map_map_standardHom _ _ _ _ v).trans ((congrArg (fun f => V.map f v)
      (standardHom_congr (τ := _root_.Equiv.refl (Fin 4)) isotopic_halfTurn_four _ (fun i => by
        show (pointTurn 4 2 (-1)).1 ((pointTurn 4 1 (-1)).1 ((pointTurn 4 0 (-1)).1
          ((pointTurn 4 3 1).1 (standardPoint 4 i)))) = standardPoint 4 i
        rw [pointTurn_apply, pointTurn_apply, pointTurn_apply, pointTurn_apply]) _
          (fun _ => rfl) 0)).trans ?_)
  refine (map_trans_pointTurn hθ (map_trans_pointTurn hθ
    (map_trans_pointTurn hθ (fun _ u => hθ 4 _ 3 1 u) 0 (-1)) 1 (-1)) 2 (-1) _ v).trans ?_
  refine congrArg (· • v) ?_
  show θ z ^ (1 : ℤ) * θ d ^ (-1 : ℤ) * θ β ^ (-1 : ℤ) * θ β ^ (-1 : ℤ) = _
  rw [zpow_one, zpow_neg_one, zpow_neg_one, div_eq_mul_inv, mul_inv, mul_inv]
  ring

/-- **The relation of the half turn of two boxes with the twists.** -/
theorem sum_boxBlock_twist
    (hV : HasBoxPaths β e out V) (hG : IsBlockNumbered G)
    (hL : LiftsLeft G) (θ : Λ → ℂ) (hθ0 : ∀ x, θ x ≠ 0)
    (hθd : ∀ x, θ (LabelSet.dual x) = θ x)
    (hθ : ∀ (n : ℕ) [NeZero n] (l : Fin n → Λ) (j : Fin n) (k : ℤ) (v : V.obj (standardLabeled l)),
      V.map (pointTurnHom l j k 0) v = θ (l j) ^ k • v)
    (m : ℕ) (σ : J m) (ρ' ρ'' : J (m + 1)) (ν : J (m + 2))
    (h₁ : e m σ ρ'') (h₂ : e (m + 1) ρ'' ν) [DecidableEq (J (m + 1))] :
    ∑ ρ, boxBlock β e out V hG m σ ρ' ρ ν * (θ (out (m + 1) ρ) / (θ (out m σ) * θ β)) *
        boxBlock β e out V hG m σ ρ ρ'' ν =
      if ρ' = ρ'' then θ (out (m + 2) ν) / (θ (out (m + 1) ρ'') * θ β) else 0 := by
  have h := congrArg (quadForm β e out V hG m σ ρ' ν)
    (map_turn_outerTurn_sq hθ (LabelSet.dual (out m σ)) (out (m + 2) ν)
      (quadVector β e out V hG m σ ρ'' ν))
  rw [quadForm_outerTurn hθ hθd hG hL, quadForm_turn hV hG, map_smul,
    quadForm_quadVector hV hG h₁ h₂, hθd] at h
  simp only [quadForm_outerTurn hθ hθd hG hL, quadForm_turn_quadVector hG h₁ h₂,
    smul_eq_mul, ← mul_assoc] at h
  have := hθ0 (out m σ)
  have := hθ0 β
  have := hθ0 (out (m + 1) ρ')
  refine mul_left_cancel₀ (a := θ (out (m + 1) ρ') / (θ (out m σ) * θ β))
    (div_ne_zero (hθ0 _) (mul_ne_zero (hθ0 _) (hθ0 _))) (h.trans ?_)
  split_ifs with he
  · subst he
    field_simp
  · simp

end FarTopology.ConformalBlocks
