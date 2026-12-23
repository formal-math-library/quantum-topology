import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.LanglandsTheory.Hecke.CompositeLifts
import Canon.Lemmas.SatakeTheory.DisjointAction.SliceFibration

/-!
# CoCartesian edges from triangles

An edge `f` of an inner fibration is coCartesian as soon as every triangle of the base on its image
lifts to one triangle on `f` whose other two edges are locally coCartesian.  Nothing is asked of
other objects than the target of `f`, so a map from a coCartesian fibration to an inner fibration
over the same base keeps coCartesian edges if it carries them to locally coCartesian ones.

The map of slices that tells whether `f` is coCartesian is a left fibration, so it is enough to fill
horns on `f` whose base is constant after the first edge.  These are filled through the third vertex
of the given triangle.

See more: Lurie, *Higher topos theory*, Remark 2.4.1.4 and Proposition 2.4.2.8.

## Main results

* `SatakeTheory.DisjointAction.isCoCartesianEdge_of_triangles`: the criterion.
* `SatakeTheory.DisjointAction.isCoCartesianEdge_app`: images of coCartesian edges.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet FoundationalLemmas.CoCartesianSlice

noncomputable section

namespace SatakeTheory.DisjointAction

variable {C D : SSet.{u}} {p : C ⟶ D} {f : C _⦋1⦌}

variable (p f) in
/-- Horns on the edge `f` over the simplex `T` have fillers. -/
def FillsHornsOver {n : ℕ} (T : D _⦋n + 2⦌) : Prop :=
  ∀ σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ C, σ₀ ≫ p = Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm T →
    σ₀.app _ (InfinityCat.hornInitialEdge n) = f →
    ∃ σ : Δ[n + 2] ⟶ C, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = SSet.yonedaEquiv.symm T

/-- A simplex on an edge from its faces opposite to the later vertices. -/
theorem exists_simplex_of_later_faces {n : ℕ} {T : D _⦋n + 2⦌} (fill : FillsHornsOver p f T)
    (A : C _⦋n + 1⦌) (B : Fin (n + 1) → C _⦋n + 1⦌)
    (hAB : ∀ j, C.δ j.succ A = C.δ 1 (B j))
    (hBB : ∀ (j k : Fin (n + 1)) (h : j < k), C.δ k.succ (B j) =
      C.δ (j.succ.succ.castPred (Fin.ne_last_of_lt (Fin.succ_lt_succ_iff.2
        (Fin.succ_lt_succ_iff.2 h)))) (B k))
    (hf : C.map (initialEdge n).op (B (Fin.last n)) = f)
    (hA : p.app _ A = D.δ 1 T) (hB : ∀ j, p.app _ (B j) = D.δ j.succ.succ T) :
    ∃ σ : C _⦋n + 2⦌, C.δ 1 σ = A ∧ (∀ j, C.δ j.succ.succ σ = B j) ∧ p.app _ σ = T := by
  obtain ⟨σ, hσ, hσT⟩ := exists_simplex_of_faces (p := p) (i := 0)
    (Fin.cases A (Fin.cases A B)) T (fun j k hj hk h => by
      obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero hk
      obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt (Fin.succ_lt_succ_iff.1 h))
      rw [Fin.pred_succ]
      induction j using Fin.cases with
      | zero => exact hAB k
      | succ j => exact hBB j k (Fin.succ_lt_succ_iff.1 (Fin.succ_lt_succ_iff.1 h)))
    (fun j hj => by
      obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
      induction j using Fin.cases with
      | zero => exact hA
      | succ j => exact hB j)
    fun σ₀ hσ₀ h => fill σ₀ hσ₀ (by
      have he : InfinityCat.hornInitialEdge.{u} n =
          (horn.ι.{u} 0 (Fin.last n).succ.succ (Fin.succ_ne_zero _)).app _
            (stdSimplex.objEquiv.symm (initialEdge n)) :=
        Subtype.ext (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))))
      rw [he]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (h (Fin.last n).succ.succ (Fin.succ_ne_zero _)) _) _).trans ?_
      exact hf)
  exact ⟨σ, hσ (Fin.succ 0) (Fin.succ_ne_zero _), fun j => hσ _ (Fin.succ_ne_zero _), hσT⟩

/-- A lifting problem for the map of slices is a horn on the edge. -/
theorem exists_lift_sliceMap {n : ℕ} (v : Δ[n] ⟶ pullback (vertexMap p f) (sourceMap p f))
    (u : (∂Δ[n] : SSet.{u}) ⟶ SSet.sliceUnder (SSet.yonedaEquiv.symm f))
    (huv : u ≫ sliceMap p f = ∂Δ[n].ι ≫ v)
    (fill : FillsHornsOver p f (n := n)
      (leg₁ _ ((pullback.snd (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)))) :
    ∃ l : Δ[n] ⟶ SSet.sliceUnder (SSet.yonedaEquiv.symm f),
      ∂Δ[n].ι ≫ l = u ∧ l ≫ sliceMap p f = v := by
  let a := (pullback.fst (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)
  let b := (pullback.snd (vertexMap p f) (sourceMap p f)).app _ (SSet.yonedaEquiv v)
  let A : C _⦋n + 1⦌ := leg₀ _ a
  let T : D _⦋n + 2⦌ := leg₁ _ b
  have hAT : p.app _ A = D.δ 1 T := leg_condition (p := p) (f := f) (SSet.yonedaEquiv v)
  have key : ∀ (σ : C _⦋n + 2⦌) (hσf : C.map (firstEdge n).op σ = f) (_ : C.δ 1 σ = A)
      (_ : p.app _ σ = T), SSet.yonedaEquiv.symm (ofLeg₁ (n := ⦋n⦌) _ σ
        (hσf.trans (Equiv.apply_symm_apply _ _).symm)) ≫ sliceMap p f = v := by
    intro σ hσf hσA hσT
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact sliceMap_app_eq _ _ (by rw [leg₁_ofLeg₁]; exact hσA) (by rw [leg₁_ofLeg₁]; exact hσT)
  obtain _ | n := n
  · have hfA : C.δ (Fin.succ 0 : Fin 2) A = C.δ 1 f := by
      refine Eq.trans ?_ ((map_first_leg₀ _ a).trans (SSet.yonedaEquiv_const _))
      exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => C.map g.op A) (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    have hfT : p.app _ f = D.δ (Fin.succ (Fin.succ 0) : Fin 3) T := by
      refine (Equiv.apply_symm_apply _ _).symm.trans ((map_firstEdge_leg₁ _ b).symm.trans ?_)
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => D.map g.op T)
        (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)
    have h₀ : ∀ j : Fin (0 + 1), j = 0 := fun j => Subsingleton.elim (α := Fin 1) j 0
    obtain ⟨σ, hσA, hσf, hσT⟩ := exists_simplex_of_later_faces fill A (fun _ => f)
      (fun j => h₀ j ▸ hfA) (fun j k h => absurd h (by rw [h₀ j, h₀ k]; exact lt_irrefl _)) (by
        rw [show initialEdge 0 = 𝟙 _ from SimplexCategory.Hom.ext_one_left _ _ rfl rfl]
        simp) hAT fun j => h₀ j ▸ hfT
    refine ⟨_, boundary.hom_ext₀, key σ ?_ hσA hσT⟩
    refine Eq.trans ?_ (hσf 0)
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => C.map g.op σ) (SimplexCategory.Hom.ext_one_left
      (firstEdge 0) (SimplexCategory.δ (Fin.succ (Fin.succ 0))) rfl rfl)
  · let η : Fin (n + 2) → (SSet.sliceUnder (SSet.yonedaEquiv.symm f)).obj (op ⦋n⦌) :=
      fun j => SSet.yonedaEquiv (boundary.ι j ≫ u)
    have hη : ∀ j, (sliceMap p f).app _ (η j) =
        (pullback (vertexMap p f) (sourceMap p f)).δ j (SSet.yonedaEquiv v) := fun j => by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, huv, boundary.ι_ι_assoc,
        InfinityCat.yonedaEquiv_δ_comp]
    have hηA : ∀ j, C.δ j.succ A = C.δ 1 (leg₁ _ (η j)) := fun j => by
      refine Eq.trans ?_ (leg₀_fst_sliceMap (p := p) (η j))
      rw [hη]
      exact (leg₀_fst_δ j _).symm
    have hηT : ∀ j, p.app _ (leg₁ _ (η j)) = D.δ j.succ.succ T := fun j => by
      refine (leg₁_snd_sliceMap (p := p) (η j)).symm.trans ?_
      rw [hη]
      exact leg₁_snd_δ j _
    have hηf : ∀ j, C.map (firstEdge n).op (leg₁ _ (η j)) = f := fun j =>
      (map_firstEdge_leg₁ _ (η j)).trans (Equiv.apply_symm_apply _ _)
    obtain ⟨σ, hσA, hσB, hσT⟩ := exists_simplex_of_later_faces fill A (fun j => leg₁ _ (η j)) hηA
      (fun j k h => by
        obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
        obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
        exact δ_leg₁_boundary u j k (Fin.castSucc_lt_succ_iff.1 h)) (hηf _) hAT hηT
    have hσf : C.map (firstEdge (n + 1)).op σ = f := by
      rw [← firstEdge_δ 0, op_comp, Functor.map_comp_apply]
      exact (congrArg (C.map (firstEdge n).op) (hσB 0)).trans (hηf 0)
    refine ⟨_, boundary.hom_ext fun j => SSet.yonedaEquiv.injective (leg₁_injective _ ?_),
      key σ hσf hσA hσT⟩
    rw [boundary.ι_ι_assoc, InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      SimplicialObject.δ_def, leg₁_map, leg₁_ofLeg₁, extend₁_δ]
    exact hσB j

/-- The map of simplices that keeps the first edge and sends all later vertices to one. -/
abbrev tailMap (n : ℕ) : ⦋n + 2⦌ ⟶ ⦋2⦌ :=
  extend₁ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)

/-- The later vertices go to the last. -/
theorem tailMap_of_two_le {n : ℕ} {k : Fin (n + 3)} (hk : 2 ≤ k.val) :
    (tailMap n).toOrderHom k = 2 := by
  obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (fun h => by simp [h] at hk)
  obtain ⟨k, rfl⟩ := k.eq_succ_of_ne_zero (fun h => by simp [h] at hk)
  exact extend₁_succ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) k

section Tails

open InfinityCat InfinityCat.LocallyCoCartesian InfinityCat.CoCartesianCancel
  InfinityCat.InsertedVertex LanglandsTheory.CompositeLifts

/-- Horns on the first edge of a triangle over its image, kept constant after the first edge, have
fillers if the other two edges fill horns over their images. -/
theorem fillsHornsOver_tail (hp : InnerFibration p) (t : C _⦋2⦌)
    (h₀ : FillsHornsOverEdge p (C.δ 0 t)) (h₁ : FillsHornsOverEdge p (C.δ 1 t)) (n : ℕ) :
    FillsHornsOver p (C.δ 2 t) (D.map (tailMap n).op (p.app _ t)) := by
  intro σ₀ hσ₀ hd
  let τ : (Δ[2] : SSet.{u}) ⟶ D := SSet.yonedaEquiv.symm (p.app _ t)
  have hτ : SSet.yonedaEquiv.symm (D.map (tailMap n).op (p.app _ t)) =
      SSet.stdSimplex.map (tailMap n) ≫ τ := by
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact congrArg (fun g => D.map (Quiver.Hom.op g) (p.app _ t)) (Category.id_comp _).symm
  rw [hτ] at hσ₀ ⊢
  let i : Fin (n + 3) := ⟨2, by omega⟩
  have hi : 2 ≤ i.val := le_rfl
  let θ : (⦋n + 3⦌ : SimplexCategory) ⟶ ⦋2⦌ := SimplexCategory.σ i ≫ tailMap n
  have hlast : ∀ k : Fin (n + 3), i ≤ k → (tailMap n).toOrderHom k = 2 := fun k hk =>
    tailMap_of_two_le hk
  have hθ' : ∀ k, newVertex i ≤ k → θ.toOrderHom k = 2 := fun k hk =>
    hlast _ ((Fin.predAbove_castSucc_self i).symm.le.trans (Fin.predAbove_right_monotone i hk))
  have hθ : ∀ k, newVertex i ≤ k → θ.toOrderHom k = θ.toOrderHom (newVertex i) := fun k hk =>
    (hθ' k hk).trans (hθ' _ le_rfl).symm
  let v : (Δ[n + 3] : SSet.{u}) ⟶ D := SSet.stdSimplex.map θ ≫ τ
  have hδv : SSet.stdSimplex.δ (newVertex i) ≫ v = SSet.stdSimplex.map (tailMap n) ≫ τ := by
    have h : SimplexCategory.δ i.castSucc ≫ θ = tailMap n :=
      SimplexCategory.δ_comp_σ_self_assoc (tailMap n)
    rw [← h]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ τ) (SSet.stdSimplex.map_comp (SimplexCategory.δ i.castSucc) θ).symm)
  have ht : SSet.yonedaEquiv.symm t ≫ p = faceMap (triangle i hi) ≫ v := by
    have h : SimplexCategory.Hom.mk (triangle i hi).toOrderHom ≫ θ = 𝟙 ⦋2⦌ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
      fin_cases k
      · exact extend₁_zero (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
      · refine Eq.trans ?_ (extend₁_one (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
        refine congrArg (tailMap n).toOrderHom ?_
        refine (Fin.predAbove_of_le_castSucc i (srcVertex i) ?_).trans
          (Fin.ext (Fin.val_one (n + 1)).symm)
        exact Nat.le_succ 1
      · exact hθ' _ le_rfl
    rw [SSet.yonedaEquiv_symm_comp]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine (Category.id_comp τ).symm.trans (congrArg (· ≫ τ) ?_)
    refine (SSet.stdSimplex.map_id _).symm.trans ((congrArg _ h.symm).trans ?_)
    exact SSet.stdSimplex.map_comp _ _
  obtain ⟨φ₀, w₀, hφh, hφt⟩ := exists_start i hi t σ₀ v (by rw [hσ₀, hδv]) (by
    rw [show srcEdge.{u} i = hornInitialEdge n from Subtype.ext (edge_ext rfl
      (Fin.ext (Fin.val_one (n + 1)).symm))]
    exact hd) ht
  obtain ⟨φ₁, hφ₁, w₁⟩ := exists_extend_tail i hi hp θ hθ τ t h₀ φ₀ hφt w₀
  let g : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
    SimplexCategory.δ (srcVertex i) ≫ SimplexCategory.σ i
  obtain ⟨ψ, hψp, hψ⟩ := exists_extend_top (srcVertex_ne_zero i hi)
    (srcVertex_lt_newVertex i hi).ne (show 1 < i.val from one_lt_two)
    (show i.val < n + 3 from i.isLt) le_sup_left (fun V => notMem_given i hi) v φ₁ w₁
    fun σ hσ hσφ => by
      have hbase : faceMap (Fin.succAboveOrderEmb (srcVertex i)) ≫ v =
          SSet.stdSimplex.map (g ≫ tailMap n) ≫ τ := by
        refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ) ?_)
        rw [show g ≫ tailMap n = SimplexCategory.δ (srcVertex i) ≫ θ from Category.assoc _ _ _]
        exact (SSet.stdSimplex.map_comp (SimplexCategory.δ (srcVertex i)) θ).symm
      rw [hbase] at hσ ⊢
      obtain ⟨hz, hedge⟩ := app_first_edge i hi t σ₀ φ₀ hφh hφt
      rw [← (hσφ _ _ (facesIn_mono le_sup_left _ hz)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ _) ⟨_, hz⟩), if_pos rfl] at hedge
      have hconst : ∀ k : Fin (n + 3), k ≠ 0 →
          (g ≫ tailMap n).toOrderHom k = (g ≫ tailMap n).toOrderHom 1 := by
        have key : ∀ l : Fin (n + 3), l ≠ 0 → (g ≫ tailMap n).toOrderHom l = 2 := fun l hl => by
          refine hθ' ((srcVertex i).succAbove l) ?_
          have hl' : l.val ≠ 0 := fun h => hl (Fin.ext h)
          rw [Fin.succAbove_of_le_castSucc _ _ (show 1 ≤ l.val by omega)]
          exact show 2 ≤ l.val + 1 by omega
        exact fun k hk => (key k hk).trans (key 1 Fin.zero_lt_one.ne').symm
      have hb := map_comp_eq_collapse (g ≫ tailMap n) hconst τ σ hσ
      rw [hb] at hσ ⊢
      rw [← hedge] at h₁
      exact h₁ n σ hσ rfl
  refine ⟨SSet.stdSimplex.δ (newVertex i) ≫ ψ, ?_, by rw [Category.assoc, hψp, hδv]⟩
  ext j y
  have hy : (SSet.stdSimplex.δ.{u} (newVertex i)).app j y.1 ∈ (facesIn.{u} (given i hi)).obj j :=
    Or.inl (δ_mem_hornWithout i (newVertex_ne_zero i hi) y)
  exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ j)
    ⟨_, facesIn_mono le_sup_left _ hy⟩).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ j) ⟨_, hy⟩)).trans (hφh j y hy)

end Tails

/-- An edge of an inner fibration is coCartesian if horns on it whose base is constant after the
first edge have fillers. -/
theorem isCoCartesianEdge_of_tails [InnerFibration p]
    (h : ∀ T : D _⦋2⦌, D.δ 2 T = p.app _ f → ∀ n, FillsHornsOver p f (D.map (tailMap n).op T)) :
    InfinityCat.IsCoCartesianEdge p f := by
  rw [← trivialFibrations_sliceMap_iff]
  refine leftFibrations_sliceMap.rlp_monomorphisms_of_fibres fun t n u hu =>
    exists_lift_sliceMap (SSet.const t) u (hu.trans (comp_const _ _).symm) ?_
  let b := (pullback.snd (vertexMap p f) (sourceMap p f)).app _ t
  have hb : D.δ 2 (leg₁ _ b : D _⦋2⦌) = p.app _ f := by
    refine Eq.trans ?_ ((map_firstEdge_leg₁ _ b).trans (Equiv.apply_symm_apply _ _))
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋2⦌ => D.map g.op (leg₁ _ b)) (SimplexCategory.Hom.ext_one_left
      (SimplexCategory.δ 2) (firstEdge 0) rfl rfl)
  have e : (pullback.snd (vertexMap p f) (sourceMap p f)).app _
      (SSet.yonedaEquiv (SSet.const t : (Δ[n] : SSet.{u}) ⟶ _)) =
        (SSet.sliceUnder _).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op b := by
    have ht : SSet.yonedaEquiv (SSet.const t : (Δ[n] : SSet.{u}) ⟶ _) =
        (pullback (vertexMap p f) (sourceMap p f)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op t := rfl
    rw [ht]
    exact NatTrans.naturality_apply (pullback.snd (vertexMap p f) (sourceMap p f)) _ t
  rw [e, leg₁_map]
  exact h (leg₁ _ b) hb n

/-- **An edge of an inner fibration is coCartesian** if for every triangle of the base on its image
there is a triangle on it whose other two edges fill horns over their images. -/
theorem isCoCartesianEdge_of_triangles [InnerFibration p]
    (h : ∀ T : D _⦋2⦌, D.δ 2 T = p.app _ f → ∃ t : C _⦋2⦌, C.δ 2 t = f ∧ p.app _ t = T ∧
      InfinityCat.FillsHornsOverEdge p (C.δ 0 t) ∧ InfinityCat.FillsHornsOverEdge p (C.δ 1 t)) :
    InfinityCat.IsCoCartesianEdge p f :=
  isCoCartesianEdge_of_tails fun T hT n => by
    obtain ⟨t, rfl, rfl, h₀, h₁⟩ := h T hT
    exact fillsHornsOver_tail inferInstance t h₀ h₁ n

/-- **A map over the base from a coCartesian fibration to an inner fibration keeps coCartesian
edges** if it carries them to edges that fill horns over their images. -/
theorem isCoCartesianEdge_app {X Y : SSet.{u}} {B : Type u} [Category.{0} B] {q : X ⟶ nerve B}
    {p : Y ⟶ nerve B} [InnerFibration p] (hq : InfinityCat.IsCoCartesianFibration q)
    {r : X ⟶ Y} (hr : r ≫ p = q)
    (hfill : ∀ e, InfinityCat.IsCoCartesianEdge q e → InfinityCat.FillsHornsOverEdge p (r.app _ e))
    {e : X _⦋1⦌} (he : InfinityCat.IsCoCartesianEdge q e) :
    InfinityCat.IsCoCartesianEdge p (r.app _ e) := by
  have hrp : ∀ {m : ℕ} (x : X _⦋m⦌), p.app _ (r.app _ x) = q.app _ x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hr _) x
  have := hq.1
  refine isCoCartesianEdge_of_triangles fun T hT => ?_
  rw [hrp] at hT
  obtain ⟨e', he'₁, he'T, he'⟩ := hq.2 (X.δ 0 e) ((nerve B).δ 0 T) (by
    rw [δ_naturality_apply, ← hT]
    exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T |>.symm)
  obtain ⟨t, ht₂, ht₀, htT⟩ := InfinityCat.exists_triangle_over q e e' he'₁.symm T hT he'T.symm
  refine ⟨r.app _ t, ?_, (hrp t).trans htT, ?_, ?_⟩
  · rw [← δ_naturality_apply, ht₂]
  · rw [← δ_naturality_apply, ht₀]
    exact hfill _ he'
  · rw [← δ_naturality_apply]
    exact hfill _ (InfinityCat.IsCoCartesianEdge.comp_triangle hq.1 t (ht₂.symm ▸ he)
      (ht₀.symm ▸ he'))

end SatakeTheory.DisjointAction
