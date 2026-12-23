/-
The quantum moment ideal is stable under change of basis and under the block homomorphisms.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Psi
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardAction

/-!
# Gauge transformations of the quantum moment map

A homomorphism that gauges the matrices of the generators by an exchanged family gauges the
moment matrices at their vertices, so also these less scalars.  Hence the moment ideal of scalars
is stable under the standard action and under the block homomorphisms `Λ^±`.

* `QuantumGroup.QuiverFrobenius.momentShift_map_gauge`: the moment matrices less scalars are
  gauged.
* `QuantumGroup.QuiverFrobenius.detLambdaHom`: `Λ^σ_v` on `D_q(Mat(Q, d))°`.
* `QuantumGroup.QuiverFrobenius.detLambdaHom_mem_momentIdeal`,
  `act_mem_momentIdeal`: the ideal is stable.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

section Product

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}

/-- Gauging the matrices of the arrows gauges the moment product. -/
theorem momentProduct_gauge (hS : IsExchangeFamily d q S S') (c : k) (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) (v : Q.I₀) :
    momentProduct c (gaugeFamily S S' G) (fun e => S (Q.s e) * Gs e * S' (Q.s e))
        (fun e => S (Q.t e) * Gt e * S' (Q.t e)) v =
      S v * momentProduct c G Gs Gt v * S' v := by
  have hmul : ∀ M N : Matrix (Fin (d v)) (Fin (d v)) B,
      S v * M * S' v * (S v * N * S' v) = S v * (M * N) * S' v := fun M N => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S' v) (S v), hS.inv_mul, Matrix.one_mul]
  have hcast : ∀ {x : Q.I₀} (h : x = v) (M : Matrix (Fin (d x)) (Fin (d x)) B),
      atVertexMatrix h (S x * M * S' x) = S v * atVertexMatrix h M * S' v := by
    rintro x rfl M
    rfl
  have harrow : ∀ e, arrowMoment c (gaugeFamily S S' G) (fun e => S (Q.s e) * Gs e * S' (Q.s e))
      (fun e => S (Q.t e) * Gt e * S' (Q.t e)) v e =
        S v * arrowMoment c G Gs Gt v e * S' v := fun e => by
    unfold arrowMoment
    split_ifs with hs ht ht
    · simp only [sourceFactor_gauge hS, targetFactor_gauge hS, hcast, hmul]
    · rw [hcast]
    · rw [targetFactor_gauge hS, hcast]
    · rw [Matrix.mul_one, hS.mul_inv]
  unfold momentProduct
  induction (Finset.univ : Finset Q.I₁).sort.reverse with
  | nil => simp [hS.mul_inv]
  | cons e l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, harrow,
      hmul]

variable {C : Type*} [Ring C] [Algebra k C] {T T' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) C}

/-- A homomorphism gauging the generators gauges the moment matrices less scalars. -/
theorem momentShift_map_gauge (hT : IsExchangeFamily d q T T')
    (Θ ι : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] C)
    (hgen : ∀ x, (DetLocalizedQuantumQuiverAlgebra.gen q Q d x).map Θ =
      T (Q.doubledSource x) * (DetLocalizedQuantumQuiverAlgebra.gen q Q d x).map ι *
        T' (Q.doubledTarget x))
    (v : Q.I₀) (ξ : k) :
    (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v - ξ • 1).map Θ =
      T v * (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v - ξ • 1).map ι * T' v := by
  set c : k := (q : k) - ↑q⁻¹
  set G := DetLocalizedQuantumQuiverAlgebra.gen q Q d
  have hfam := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  have hΘ := hfam.map Θ
  have hι := hfam.map ι
  have hG : (fun x => (G x).map Θ) = gaugeFamily T T' fun x => (G x).map ι := funext hgen
  have key : ∀ {w : Q.I₀} {F F' H : Matrix (Fin (d w)) (Fin (d w)) C}, F * F' = 1 →
      H * (T w * F * T' w) = 1 → H = T w * F' * T' w := fun {w F F' H} h h' => by
    refine left_inv_eq_right_inv h' ?_
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T' w), hT.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc F, h,
      Matrix.one_mul, hT.mul_inv]
  have hs : (fun e => (Ring.inverse (sourceFactor c G e)).map Θ) =
      fun e => T (Q.s e) * (Ring.inverse (sourceFactor c G e)).map ι * T' (Q.s e) :=
    funext fun e => by
      refine key (hι.source_mul e) ?_
      rw [← sourceFactor_gauge hT, ← hG]
      exact hΘ.mul_source e
  have ht : (fun e => (Ring.inverse (targetFactor c G e)).map Θ) =
      fun e => T (Q.t e) * (Ring.inverse (targetFactor c G e)).map ι * T' (Q.t e) :=
    funext fun e => by
      refine key (hι.target_mul e) ?_
      rw [← targetFactor_gauge hT, ← hG]
      exact hΘ.mul_target e
  have hM : (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map Θ =
      T v * (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map ι * T' v := by
    rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, map_momentProduct, map_momentProduct, hG, hs,
      ht, momentProduct_gauge hT]
  have hone : ∀ f : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k] C,
      (ξ • (1 : Matrix (Fin (d v)) (Fin (d v)) (DetLocalizedQuantumQuiverAlgebra q Q d))).map f =
        ξ • (1 : Matrix (Fin (d v)) (Fin (d v)) C) := fun f =>
    (map_smul f.mapMatrix ξ 1).trans (congrArg _ (map_one f.mapMatrix))
  rw [Matrix.map_sub _ (map_sub Θ), Matrix.map_sub _ (map_sub ι), hM, hone, hone, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hT.mul_inv]

end Product

section Lambda

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

variable (q Q) in
/-- The homomorphism `Λ^σ_v` on `D_q(Mat(Q, d))°`. -/
def detLambdaHom (d : Q.I₀ → ℕ) (v : Q.I₀) (σ : Bool) :
    DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
      Matrix (Fin (d v)) (Fin (d v)) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
  (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).toAlgHom.mapMatrix.comp
    ((lambdaHom q Q d v σ).comp
      (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).symm.toAlgHom)

theorem detLambdaHom_localizationEquiv (v : Q.I₀) (σ : Bool)
    (f : LocalizedQuantumQuiverAlgebra q Q d) :
    detLambdaHom q Q d v σ (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d f) =
      (lambdaHom q Q d v σ f).map (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d) := by
  simp only [detLambdaHom, AlgHom.comp_apply]
  erw [AlgEquiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem isGauged_detLambdaHom_gen (v : Q.I₀) (σ : Bool) (x : Q.I₁ ⊕ Q.I₁) :
    IsGauged (detLambdaHom q Q d v σ)
      (vertexFamily d v (glBlock q (d v) σ) (Q.doubledSource x))
      (vertexFamily d v (glBlock q⁻¹ (d v) σ) (Q.doubledTarget x))
      (DetLocalizedQuantumQuiverAlgebra.gen q Q d x) := by
  let e := (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).toAlgHom
  have hx : (LocalizedQuantumQuiverAlgebra.gen q Q d x).map e =
      DetLocalizedQuantumQuiverAlgebra.gen q Q d x :=
    Matrix.ext fun i j => DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j
  have h : IsGauged (lambdaHom q Q d v σ) _ _ _ :=
    isGauged_gaugeHom_gen (isExchangeFamily_glBlock d v σ) x
  have hb : ∀ {a b : ℕ} (Z : Matrix (Fin a) (Fin b) (Matrix (Fin (d v)) (Fin (d v)) k)),
      (scalarBlocks (LocalizedQuantumQuiverAlgebra q Q d) Z).map e.mapMatrix =
        scalarBlocks (DetLocalizedQuantumQuiverAlgebra q Q d) Z := fun Z => by
    ext i j m n
    exact e.commutes (Z i j m n)
  have h' := congrArg (fun W => W.map e.mapMatrix) h
  rw [Matrix.map_mul, Matrix.map_mul, hb, hb] at h'
  rw [IsGauged, ← hx]
  refine Eq.trans ?_ (h'.trans ?_)
  · refine Matrix.ext fun i j => ?_
    exact detLambdaHom_localizationEquiv (q := q) (Q := Q) v σ (LocalizedQuantumQuiverAlgebra.gen q Q d x i j)
  · congr 2
    ext i j m n
    simp [Matrix.scalarAlgHom, Matrix.diagonal_apply, apply_ite e]

variable [Fintype Q.I₁]

/-- The moment matrices less scalars are gauged by `Λ^σ_v`. -/
theorem isGauged_detLambdaHom_momentShift (v : Q.I₀) (σ : Bool) (w : Q.I₀) (ξ : k) :
    IsGauged (detLambdaHom q Q d v σ) (vertexFamily d v (glBlock q (d v) σ) w)
      (vertexFamily d v (glBlock q⁻¹ (d v) σ) w)
      (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d w - ξ • 1) :=
  momentShift_map_gauge ((isExchangeFamily_glBlock d v σ).map
    (Algebra.ofId k (DetLocalizedQuantumQuiverAlgebra q Q d)).mapMatrix) _ _
    (isGauged_detLambdaHom_gen v σ) w ξ

/-- The entries of `Λ^σ_v` keep the moment ideal. -/
theorem detLambdaHom_mem_momentIdeal (v : Q.I₀) (σ : Bool) (ξ : Q.I₀ → k)
    {z : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hz : z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ) (a b : Fin (d v)) :
    detLambdaHom q Q d v σ z a b ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ := by
  induction hz using Submodule.span_induction generalizing a b with
  | mem z hz =>
    obtain ⟨w, i, j, rfl⟩ := hz
    rw [(isGauged_detLambdaHom_momentShift v σ w (ξ w)).apply]
    exact sum_mem fun u _ => sum_mem fun t _ =>
      Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨w, u, t, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, Matrix.add_apply]; exact add_mem (hy a b) (hz a b)
  | smul y z _ hz =>
    rw [smul_eq_mul, map_mul, Matrix.mul_apply]
    exact sum_mem fun m _ => Submodule.smul_mem _ _ (hz m b)

end Lambda

section Action

open Coalgebra in
/-- A module algebra acts on a product through the coproduct. -/
theorem act_mul_eq_sum {H A : Type*} [Ring H] [Bialgebra ℂ H] [Ring A] [Algebra ℂ A]
    (M : Bialgebra.ModuleAlgebra ℂ H A) (h : H) (a b : A) :
    M.act h (a * b) = ∑ i ∈ (ℛ ℂ h).index, M.act ((ℛ ℂ h).left i) a * M.act ((ℛ ℂ h).right i) b := by
  rw [← actionHom_apply, map_mul, (ℛ ℂ h).convMul_apply]
  rfl

variable {q : ℂˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {d : Q.I₀ → ℕ}
  {ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d)}

/-- The standard action keeps the moment ideal. -/
theorem act_mem_momentIdeal (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ)
    (w : Q.I₀) (ξ : Q.I₀ → ℂ) {z : DetLocalizedQuantumQuiverAlgebra q Q d}
    (hz : z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ) (h : VertexUq d q w) :
    (ρ.atVertex w).act h z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ := by
  induction hz using Submodule.span_induction generalizing h with
  | mem z hz =>
    obtain ⟨v, i, j, rfl⟩ := hz
    have hg : IsActionGauged w (actionHom (ρ.atVertex w))
        (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v - ξ v • 1) :=
      momentShift_map_gauge (isExchangeFamily_coeff d q w _) (actionHom (ρ.atVertex w)) constHom
        (actionHom_gen hρ w) v (ξ v)
    rw [← actionHom_apply (ρ.atVertex w), hg.apply]
    exact sum_mem fun x _ =>
      Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨v, x.1, x.2, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem (hy h) (hz h)
  | smul y z _ hz =>
    rw [smul_eq_mul, act_mul_eq_sum]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (hz _)

end Action

end QuantumGroup.QuiverFrobenius

end
