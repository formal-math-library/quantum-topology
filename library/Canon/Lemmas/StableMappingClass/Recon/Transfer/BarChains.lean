import Canon.Lemmas.StableMappingClass.Classifying.Nerve
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Integral

/-!
# The chains over the simplices and the chains of the fibre

For a map `c : B ⟶ BG` and a map `c' : X ⟶ BE` of a simplicial set `X` over `B`, a simplex `(x, θ)`
over a simplex `σ` of `B` gives the basis chain of the fibre with the label of `c σ` from the first
vertex to `θ 0` and the edges of `c' x`.  This is compatible with the boundaries and turns the
pushes along the faces into translations.

## Main definitions

* `StableMappingClass.FibreTransfer.toFibre`: the map of chains.
* `StableMappingClass.FibreTransfer.labelFaces`: the alternating sum of a family of chains of the
  fibre over the faces, with the translations.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open groupCohomology.TrivialCup (face)

noncomputable section

namespace StableMappingClass.FibreTransfer

open Classifying

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {p : H →* G} {X B : SSet.{u}}
  (c : B ⟶ barSSet G)

/-- The alternating sum over the faces, each translated by the label from the first vertex of the
simplex to that of the face. -/
def labelFaces {n j : ℕ} (F : B _⦋n⦌ → FibreChain k G H j) (σ : B _⦋n + 1⦌) :
    FibreChain k G H j :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    translate ((c.app _ σ).1 0 ((SimplexCategory.δ i).toOrderHom 0)) (F (B.δ i σ))

omit [Group H] in
/-- Translation by one does nothing. -/
theorem translate_one {n : ℕ} (z : FibreChain k G H n) : translate 1 z = z := by
  simp only [translate, one_mul, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_id

omit [Group H] in
/-- The sum over the faces taken twice vanishes. -/
theorem labelFaces_labelFaces {n j : ℕ} (F : B _⦋n⦌ → FibreChain k G H j) (σ : B _⦋n + 2⦌) :
    labelFaces c (labelFaces c F) σ = 0 := by
  let Φ : (Δ[n + 2] : SSet.{u}) _⦋n⦌ → FibreChain k G H j := fun θ =>
    translate ((c.app _ σ).1 0 ((SSet.stdSimplex.objEquiv θ).toOrderHom 0))
      (F (B.map (SSet.stdSimplex.objEquiv θ).op σ))
  refine Eq.trans ?_ (AlgebraicTopology.alternating_faces_sq (Δ[n + 2] : SSet.{u}) n Φ
    (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  simp only [labelFaces, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
  rw [← translate_mul]
  change translate _ (F (B.map (SimplexCategory.δ l).op (B.map (SimplexCategory.δ i).op σ))) =
    translate ((c.app _ σ).1 0 ((SimplexCategory.δ l ≫ SimplexCategory.δ i ≫ 𝟙 _).toOrderHom 0))
      (F (B.map (SimplexCategory.δ l ≫ SimplexCategory.δ i ≫ 𝟙 _).op σ))
  rw [show c.app _ (B.δ i σ) = (barSSet G).δ i (c.app _ σ) from NatTrans.naturality_apply c _ σ,
    Category.comp_id, op_comp, B.map_comp]
  exact congrArg (translate · _) ((c.app _ σ).2 _ _ _)

/-- The boundary commutes with the sum over the faces. -/
theorem fibreBoundary_labelFaces {n j : ℕ} (F : B _⦋n⦌ → FibreChain k G H (j + 1))
    (σ : B _⦋n + 1⦌) :
    fibreBoundary p j (labelFaces c F σ) = labelFaces c (fun τ => fibreBoundary p j (F τ)) σ := by
  simp only [labelFaces, map_sum, map_zsmul, fibreBoundary_translate]

omit [Group H] in
/-- The sum over the faces is linear. -/
theorem labelFaces_sub {n j : ℕ} (F F' : B _⦋n⦌ → FibreChain k G H j) :
    labelFaces c (F - F') = labelFaces c F - labelFaces c F' := by
  funext σ
  simp only [labelFaces, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]

omit [Group H] in
/-- The value of a cochain on a sum over faces is the coboundary of the values. -/
theorem chainEval_labelFaces {n j : ℕ} (a : (Fin j → H) → k) (F : B _⦋n⦌ → FibreChain k G H j)
    (σ : B _⦋n + 1⦌) :
    chainEval a (labelFaces c F σ) = SSet.coboundary (fun τ => chainEval a (F τ)) σ := by
  simp only [labelFaces, map_sum, map_zsmul, chainEval_translate, SSet.coboundary]

omit [Group H] in
/-- A family over the simplices of `BG` in terms of the edges. -/
theorem labelFaces_comp_edges {n j : ℕ} (F : (Fin n → G) → FibreChain k G H j)
    (σ : B _⦋n + 1⦌) :
    labelFaces c (fun τ => F (edges (c.app _ τ))) σ =
      translate (edges (c.app _ σ) 0) (F fun l => edges (c.app _ σ) l.succ) +
        ∑ l : Fin (n + 1), (-1 : k) ^ ((l : ℕ) + 1) •
          F (Fin.contractNth l (· * ·) (edges (c.app _ σ))) := by
  have hface : ∀ i, edges (c.app _ (B.δ i σ)) = face i (edges (c.app _ σ)) := fun i =>
    (congrArg edges (NatTrans.naturality_apply c _ σ)).trans (edges_δ i _)
  simp only [labelFaces, hface]
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => ?_)
  · rw [Fin.val_zero, pow_zero, one_smul]
    rfl
  · rw [Fin.val_succ, show (SimplexCategory.δ l.succ).toOrderHom 0 = 0 from
      Fin.succ_succAbove_zero l]
    erw [BarSimplex.self (c.app _ σ) 0]
    rw [translate_one, ← Int.cast_smul_eq_zsmul k]
    push_cast
    rfl

variable (c' : X ⟶ barSSet H)

/-- The map of the chains over a simplex to the chains of the fibre. -/
def toFibre {n : ℕ} (σ : B _⦋n⦌) (j : ℕ) :
    Chains k (X ⊗ Δ[n] : SSet.{u}) j →ₗ[k] FibreChain k G H j :=
  Finsupp.lmapDomain k k fun s =>
    ((c.app _ σ).1 0 ((SSet.stdSimplex.objEquiv s.2).toOrderHom 0), edges (c'.app _ s.1))

/-- A cochain of the group pulled back has on a chain the value of the cochain on its image. -/
theorem chainEval_toFibre {n j : ℕ} (a : (Fin j → H) → k) (σ : B _⦋n⦌)
    (z : Chains k (X ⊗ Δ[n] : SSet.{u}) j) :
    chainEval a (toFibre c c' σ j z) =
      Finsupp.linearCombination k (lift (SSet.pullCochain c' (barCochain k j a))) z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s r =>
    rw [toFibre, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, chainEval_single,
      Finsupp.linearCombination_single]
    rfl

/-- The map takes sums over faces to sums over faces. -/
theorem toFibre_faces {n j : ℕ} (T : B _⦋n⦌ → Chains k (X ⊗ Δ[n] : SSet.{u}) j)
    (σ : B _⦋n + 1⦌) :
    toFibre c c' σ j (faces T σ) = labelFaces c (fun τ => toFibre c c' τ j (T τ)) σ := by
  simp only [faces_apply, labelFaces, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  generalize T (B.δ i σ) = z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s r =>
    simp only [toFibre, chainMap, translate, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    refine congrArg (Finsupp.single · r) (Prod.ext ?_ rfl)
    change _ = _ * (c.app _ (B.δ i σ)).1 0 _
    rw [show c.app _ (B.δ i σ) = (barSSet G).δ i (c.app _ σ) from NatTrans.naturality_apply c _ σ]
    exact ((c.app _ σ).2 _ _ _).symm

variable {π : X ⟶ B}

/-- **The map commutes with the boundaries** on the chains over the simplex. -/
theorem fibreBoundary_toFibre (h : c' ≫ barMap p = π ≫ c) {n j : ℕ} (σ : B _⦋n⦌)
    {z : Chains k (X ⊗ Δ[n] : SSet.{u}) (j + 1)}
    (hz : z ∈ supp (FibreTransfer.over π σ) (j + 1)) :
    fibreBoundary p j (toFibre c c' σ (j + 1) z) = toFibre c c' σ j (chainBoundary j z) := by
  rw [supp, Finsupp.supported_eq_span_single] at hz
  refine LinearMap.eqOn_span (f := fibreBoundary p j ∘ₗ toFibre c c' σ (j + 1))
    (g := toFibre c c' σ j ∘ₗ chainBoundary j) ?_ hz
  rintro _ ⟨s, hs, rfl⟩
  have hedge : p (edges (c'.app _ s.1) 0) =
      (c.app _ σ).1 ((SSet.stdSimplex.objEquiv s.2).toOrderHom 0)
        ((SSet.stdSimplex.objEquiv s.2).toOrderHom 1) := by
    have h₁ : (barMap p).app _ (c'.app _ s.1) = c.app _ (π.app _ s.1) :=
      congrArg (fun φ : X ⟶ barSSet G => φ.app _ s.1) h
    rw [(mem_over_iff π σ s).1 hs, NatTrans.naturality_apply c] at h₁
    exact congrArg (fun g => edges g 0) h₁
  simp only [toFibre, chainBoundary, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum, map_zsmul,
    fibreBoundary_single]
  rw [Fin.sum_univ_succ (n := j + 1)]
  have hface : ∀ i, edges (c'.app _ (X.δ i s.1)) = face i (edges (c'.app _ s.1)) := fun i =>
    (congrArg edges (NatTrans.naturality_apply c' _ s.1)).trans (edges_δ i _)
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => ?_)
  · rw [Fin.val_zero, pow_zero, one_smul]
    refine congrArg (Finsupp.single · 1) (Prod.ext ?_ (hface 0).symm)
    rw [hedge]
    exact (c.app _ σ).2 _ _ _
  · rw [Fin.val_succ, ← Int.cast_smul_eq_zsmul k]
    push_cast
    refine congrArg _ (congrArg (Finsupp.single · 1) (Prod.ext ?_ (hface l.succ).symm))
    change _ = (c.app _ σ).1 0 ((SSet.stdSimplex.objEquiv s.2).toOrderHom
      ((SimplexCategory.δ l.succ).toOrderHom 0))
    rw [show (SimplexCategory.δ l.succ).toOrderHom 0 = 0 from Fin.succ_succAbove_zero l]

end StableMappingClass.FibreTransfer
