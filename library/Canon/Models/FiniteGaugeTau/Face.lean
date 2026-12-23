import Canon.Models.FiniteGaugeTau.Holonomy
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

open CategoryTheory MulOpposite groupCohomology Simplicial

universe u

namespace DijkgraafWitten.Tau

variable {F : Type} [Group F] [TopologicalSpace F] {M : Type u} [TopologicalSpace M]

/-- F2 (the map): the face `δᵢσ` is `σ` after the affine map `stdSimplex.map i.succAbove`. -/
theorem simplexMap_δ_apply {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n + 1⦌)
    (i : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))) :
    simplexMap ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) t =
      simplexMap σ (stdSimplex.map i.succAbove t) :=
  rfl

/-- F2 (the vertices): the `j`-th vertex of `δᵢσ` is the `i.succAbove j`-th vertex of `σ`. -/
theorem simplexMap_δ_vertex {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n + 1⦌)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    simplexMap ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) (stdSimplex.vertex j) =
      simplexMap σ (stdSimplex.vertex (i.succAbove j)) := by
  rw [simplexMap_δ_apply, stdSimplex.map_vertex]

/-- Two lifts of one singular simplex that agree at one point are equal (discrete `F`). -/
theorem lift_eq_of_eq [DiscreteTopology F] (P : PrincipalBundle.{u} F M) {n : ℕ}
    {f : C(stdSimplex ℝ (Fin (n + 1)), M)} {Λ Λ' : C(stdSimplex ℝ (Fin (n + 1)), P.E)}
    (hΛ : ∀ t, P.proj (Λ t) = f t) (hΛ' : ∀ t, P.proj (Λ' t) = f t)
    (a : stdSimplex ℝ (Fin (n + 1))) (ha : Λ' a = Λ a) : Λ' = Λ :=
  (existsUnique_lift P f a (Λ a) (hΛ a)).unique ⟨ha, funext hΛ'⟩ ⟨rfl, funext hΛ⟩

/-- A lift moved by `op a` (the action is continuous and preserves the fibres). -/
def liftSmul (P : PrincipalBundle.{u} F M) {n : ℕ} (a : F)
    (Λ : C(stdSimplex ℝ (Fin (n + 1)), P.E)) : C(stdSimplex ℝ (Fin (n + 1)), P.E) :=
  ⟨fun t => op a • Λ t, (continuous_const_smul (op a)).comp Λ.continuous⟩

/-- The value of `liftSmul`. -/
theorem liftSmul_apply (P : PrincipalBundle.{u} F M) {n : ℕ} (a : F)
    (Λ : C(stdSimplex ℝ (Fin (n + 1)), P.E)) (t : stdSimplex ℝ (Fin (n + 1))) :
    liftSmul P a Λ t = op a • Λ t :=
  rfl

/-- The edge law for EVERY lift: a lift of `σ` through `s(σ vⱼ)` at `vⱼ` reaches `vⱼ₊₁` at the
point that the holonomy `gⱼ` carries to `s(σ vⱼ₊₁)`. -/
theorem edge_carries [DiscreteTopology F] {P : PrincipalBundle.{u} F M} {s : Sect P} {n : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌} {g : Fin n → F} (hg : HolonomyIs P s σ g)
    (j : Fin n) (Λ : C(stdSimplex ℝ (Fin (n + 1)), P.E))
    (hΛ : ∀ t, P.proj (Λ t) = simplexMap σ t)
    (h0 : Λ (stdSimplex.vertex j.castSucc) = s.1 (simplexMap σ (stdSimplex.vertex j.castSucc))) :
    Carries P (Λ (stdSimplex.vertex j.succ)) (s.1 (simplexMap σ (stdSimplex.vertex j.succ)))
      (g j) := by
  obtain ⟨Λj, hΛj, hΛj0, hcar⟩ := hg j
  rw [lift_eq_of_eq P hΛ hΛj _ (hΛj0.trans h0.symm)] at hcar
  exact hcar

/-- Two edges in a row: a lift through `s` at `vⱼ` reaches `vⱼ₊₂` at the point that
`gⱼ gⱼ₊₁` carries to `s` (right action: `op (gⱼ gⱼ₊₁) = op gⱼ₊₁ * op gⱼ`). -/
theorem edge_carries_two [DiscreteTopology F] {P : PrincipalBundle.{u} F M} {s : Sect P}
    {n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n + 1⦌} {g : Fin (n + 1) → F}
    (hg : HolonomyIs P s σ g) (j : Fin n) (Λ : C(stdSimplex ℝ (Fin (n + 2)), P.E))
    (hΛ : ∀ t, P.proj (Λ t) = simplexMap σ t)
    (h0 : Λ (stdSimplex.vertex j.castSucc.castSucc) =
      s.1 (simplexMap σ (stdSimplex.vertex j.castSucc.castSucc))) :
    Carries P (Λ (stdSimplex.vertex j.succ.succ))
      (s.1 (simplexMap σ (stdSimplex.vertex j.succ.succ))) (g j.castSucc * g j.succ) := by
  have h1 := edge_carries hg j.castSucc Λ hΛ h0
  rw [Fin.succ_castSucc] at h1
  have hΛ' : ∀ t, P.proj (liftSmul P (g j.castSucc) Λ t) = simplexMap σ t := fun t =>
    (P.proj_smul _ _).trans (hΛ t)
  have h2 := edge_carries hg j.succ (liftSmul P (g j.castSucc) Λ) hΛ' h1
  unfold Carries at h2 ⊢
  rw [liftSmul_apply, ← mul_smul, ← op_mul] at h2
  exact h2

/-- The face law on `σ` itself: a lift of `σ` through `s` at the vertex `i.succAbove j.castSucc`
reaches `i.succAbove j.succ` at the point that `faceTuple i g j` carries to `s`. -/
theorem face_edge [DiscreteTopology F] {P : PrincipalBundle.{u} F M} {s : Sect P} {n : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n + 1⦌} {g : Fin (n + 1) → F}
    (hg : HolonomyIs P s σ g) (i : Fin (n + 2)) (j : Fin n) :
    ∃ Λ : C(stdSimplex ℝ (Fin (n + 2)), P.E), (∀ t, P.proj (Λ t) = simplexMap σ t) ∧
      Λ (stdSimplex.vertex (i.succAbove j.castSucc)) =
        s.1 (simplexMap σ (stdSimplex.vertex (i.succAbove j.castSucc))) ∧
      Carries P (Λ (stdSimplex.vertex (i.succAbove j.succ)))
        (s.1 (simplexMap σ (stdSimplex.vertex (i.succAbove j.succ)))) (faceTuple i g j) := by
  obtain ⟨Λ, hΛa, hΛp⟩ := (existsUnique_lift P (simplexMap σ)
    (stdSimplex.vertex (i.succAbove j.castSucc))
    (s.1 (simplexMap σ (stdSimplex.vertex (i.succAbove j.castSucc)))) (s.2 _)).exists
  have hp : ∀ t, P.proj (Λ t) = simplexMap σ t := fun t => congrFun hΛp t
  refine ⟨Λ, hp, hΛa, ?_⟩
  have e1 : ((j.castSucc : Fin (n + 1)).castSucc : ℕ) = j := rfl
  have e2 : ((j.succ : Fin (n + 1)).castSucc : ℕ) = j + 1 := rfl
  unfold faceTuple
  split_ifs with h1 h2
  · have la : (j.castSucc : Fin (n + 1)).castSucc < i := Fin.lt_def.mpr (by omega)
    have lb : (j.succ : Fin (n + 1)).castSucc < i := Fin.lt_def.mpr (by omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ la] at hΛa
    rw [Fin.succAbove_of_castSucc_lt _ _ lb, ← Fin.succ_castSucc]
    exact edge_carries hg j.castSucc Λ hp hΛa
  · have la : (j.castSucc : Fin (n + 1)).castSucc < i := Fin.lt_def.mpr (by omega)
    have lb : i ≤ (j.succ : Fin (n + 1)).castSucc := Fin.le_def.mpr (by omega)
    rw [Fin.succAbove_of_castSucc_lt _ _ la] at hΛa
    rw [Fin.succAbove_of_le_castSucc _ _ lb]
    exact edge_carries_two hg j Λ hp hΛa
  · have la : i ≤ (j.castSucc : Fin (n + 1)).castSucc := Fin.le_def.mpr (by omega)
    have lb : i ≤ (j.succ : Fin (n + 1)).castSucc := Fin.le_def.mpr (by omega)
    rw [Fin.succAbove_of_le_castSucc _ _ la, Fin.succ_castSucc] at hΛa
    rw [Fin.succAbove_of_le_castSucc _ _ lb]
    exact edge_carries hg j.succ Λ hp hΛa

/-- **F2 / B2 `HolonomyFace`, PROVED.** The holonomy of the face `δᵢσ` is `faceTuple i g`: the
lift of `σ` of `face_edge`, restricted along `stdSimplex.map i.succAbove`. -/
theorem holonomyFace [DiscreteTopology F] : HolonomyFace F M := by
  intro P s n σ i g hg j
  obtain ⟨Λ, hp, ha, hc⟩ := face_edge hg i j
  refine ⟨Λ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩, fun t => hp _, ?_, ?_⟩
  · rw [simplexMap_δ_vertex]
    exact (congrArg Λ (stdSimplex.map_vertex _ _)).trans ha
  · rw [simplexMap_δ_vertex]
    show Carries P (Λ (stdSimplex.map i.succAbove (stdSimplex.vertex j.succ))) _ _
    rw [stdSimplex.map_vertex]
    exact hc

/-- The face rule, read as the unique holonomy: `g'` is a holonomy of `δᵢσ` iff it is
`faceTuple i g`. -/
theorem holonomyIs_δ_iff [DiscreteTopology F] {P : PrincipalBundle.{u} F M} {s : Sect P}
    {n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n + 1⦌} {g : Fin (n + 1) → F}
    (hg : HolonomyIs P s σ g) (i : Fin (n + 2)) (g' : Fin n → F) :
    HolonomyIs P s ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) g' ↔ g' = faceTuple i g :=
  ⟨fun h => (holonomyUnique P s n _).unique h (holonomyFace P s n σ i g hg),
    fun h => h ▸ holonomyFace P s n σ i g hg⟩

omit [TopologicalSpace F] in
/-- `faceTuple 0` drops the first entry (Mathlib's first term of `d`). -/
theorem faceTuple_zero {n : ℕ} (g : Fin (n + 1) → F) : faceTuple 0 g = fun k => g k.succ := by
  funext k
  have e : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
  unfold faceTuple
  rw [e, if_neg (by omega), if_neg (by omega)]

omit [TopologicalSpace F] in
/-- `faceTuple (j + 1)` is Mathlib's `Fin.contractNth j (· * ·)`. -/
theorem faceTuple_succ {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → F) :
    faceTuple j.succ g = Fin.contractNth j (· * ·) g := by
  funext k
  have e : ((j.succ : Fin (n + 2)) : ℕ) = j + 1 := rfl
  unfold faceTuple Fin.contractNth
  rw [e]
  split_ifs <;> first | rfl | omega

omit [TopologicalSpace F] in
/-- Mathlib's inhomogeneous `d` with trivial coefficients, written over the faces:
`(d y)(g) = Σᵢ (-1)ⁱ y(faceTuple i g)`. -/
theorem d_apply_faceTuple {n : ℕ} (y : (Fin n → F) → Additive ℂˣ) (g : Fin (n + 1) → F) :
    (inhomogeneousCochains.d (coeff F) n).hom y g =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • y (faceTuple i g) := by
  rw [Fin.sum_univ_succ, inhomogeneousCochains.d_hom_apply, faceTuple_zero]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [Fin.val_zero, pow_zero, one_smul]
    rfl
  · rw [faceTuple_succ, Fin.val_succ]

omit [TopologicalSpace F] in
/-- A group cocycle is killed by Mathlib's `d`. -/
theorem d_cochainOf {n : ℕ} (z : cocycles (coeff F) n) :
    (inhomogeneousCochains.d (coeff F) n).hom (cochainOf z) = 0 := by
  have h := (inhomogeneousCochains (coeff F)).iCycles_d n (n + 1)
  rw [inhomogeneousCochains.d_def] at h
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h2
  exact h2

/-- **B2 `HolonomyCocycle`, PROVED.** `δ τ_{P,s}(σ) = Σᵢ (-1)ⁱ z(faceTuple i g) = (d z)(g) = 0`
for the holonomy `g` of `σ` (`holonomyUnique`, `holonomyFace`, F3). -/
theorem holonomyCocycle [DiscreteTopology F] : HolonomyCocycle F M := by
  intro n z P s
  rw [AddMonoidHom.mem_ker]
  refine funext fun σ => ?_
  obtain ⟨g, hg, -⟩ := holonomyUnique P s (n + 1) σ
  show ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    holonomyCochain (cochainOf z) P s ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) = 0
  have hs : ∀ i : Fin (n + 2),
      holonomyCochain (cochainOf z) P s ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) =
        cochainOf z (faceTuple i g) := fun i =>
    holonomyCochain_apply _ P s _ (faceTuple i g) (holonomyIs_δ_iff hg i)
  simp only [hs]
  rw [← d_apply_faceTuple, d_cochainOf]
  rfl

/-- **B2 `LadderOfPrism`, PROVED.** The squares of the prism are flat: for the lift `Λ` of `σ`
through `φ(s_P)` at `vⱼ`, both `gⱼ kⱼ₊₁` and `kⱼ g'ⱼ` carry `Λ(vⱼ₊₁)` to `s_Q(vⱼ₊₁)`
(`edge_carries` for `φ ∘ s_P`, and for `s_Q` on the lift moved by `kⱼ`), so they are equal. -/
theorem ladderOfPrism [DiscreteTopology F] : LadderOfPrism F M := by
  intro P Q φ hφ sP sQ n σ g g' k hg hg' hk j
  obtain ⟨Λ, hΛa, hΛp⟩ := (existsUnique_lift Q (simplexMap σ) (stdSimplex.vertex j.castSucc)
    ((pushSect hφ sP).1 (simplexMap σ (stdSimplex.vertex j.castSucc)))
    ((pushSect hφ sP).2 _)).exists
  have hp : ∀ t, Q.proj (Λ t) = simplexMap σ t := fun t => congrFun hΛp t
  have h1 := edge_carries hg j Λ hp hΛa
  have hA : Carries Q (Λ (stdSimplex.vertex j.succ))
      (sQ.1 (simplexMap σ (stdSimplex.vertex j.succ))) (g j * k j.succ) := by
    unfold Carries at h1 ⊢
    rw [op_mul, mul_smul, h1]
    exact hk j.succ
  have h0 : liftSmul Q (k j.castSucc) Λ (stdSimplex.vertex j.castSucc) =
      sQ.1 (simplexMap σ (stdSimplex.vertex j.castSucc)) := by
    rw [liftSmul_apply, hΛa]
    exact hk j.castSucc
  have h2 := edge_carries hg' j (liftSmul Q (k j.castSucc) Λ)
    (fun t => (Q.proj_smul _ _).trans (hp t)) h0
  have hB : Carries Q (Λ (stdSimplex.vertex j.succ))
      (sQ.1 (simplexMap σ (stdSimplex.vertex j.succ))) (k j.castSucc * g' j) := by
    unfold Carries at h2 ⊢
    rw [liftSmul_apply] at h2
    rw [op_mul, mul_smul]
    exact h2
  exact carries_unique Q hA hB

end DijkgraafWitten.Tau
