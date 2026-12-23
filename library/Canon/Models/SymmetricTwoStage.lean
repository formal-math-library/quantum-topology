import Canon.AlgebraicTopology.Spectrum.Symmetric.Simplicial

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology OnePoint
open Opposite

noncomputable section

namespace SymmetricSpectrum.TwoStage

open Simplicial in
/-- Every point of `|X|` is the image of a point of `|Δ[n]|` under `|x|` for some simplex `x`. -/
theorem exists_simplex (X : SSet.{0}) (p : |X|) :
    ∃ (n : SimplexCategory) (x : X.obj (op n)) (q : |SSet.stdSimplex.obj n|),
      (SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom q = p := by
  have h := isColimitOfPreserves (SSet.toTop ⋙ forget TopCat)
    (Presheaf.colimitOfRepresentable.{0} X)
  obtain ⟨j, q, hq⟩ := Types.jointly_surjective_of_isColimit h p
  exact ⟨j.unop.1.unop, j.unop.2, q, hq⟩

open Simplicial in
/-- A map of realizations of a simplex of `Δ[1]`, read in the topological `1`-simplex. -/
theorem toTopHomeo_yonedaEquiv_symm {k : SimplexCategory} (s : (Δ[1] : SSet.{0}).obj (op k))
    (q : |SSet.stdSimplex.obj k|) :
    SimplexCategory.toTopHomeo ⦋1⦌ ((SSet.toTop.map (SSet.yonedaEquiv.symm s)).hom q) =
      _root_.stdSimplex.map (SSet.stdSimplex.objEquiv s) (SimplexCategory.toTopHomeo k q) := by
  have : SSet.yonedaEquiv.symm s = SSet.stdSimplex.map (SSet.stdSimplex.objEquiv s) :=
    SSet.yonedaEquiv.symm_apply_eq.2 (SSet.yonedaEquiv_map _).symm
  rw [this]
  exact SimplexCategory.toTopHomeo_naturality_apply _ _

open Simplicial in
/-- A constant map of finite types sends every point of the simplex to the vertex. -/
theorem stdSimplex_map_const {ι : Type} [Fintype ι] (f : ι → Fin 2) (c : Fin 2)
    (hf : ∀ i, f i = c) (x : _root_.stdSimplex ℝ ι) :
    _root_.stdSimplex.map f x = _root_.stdSimplex.vertex c := by
  ext j
  simp only [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    _root_.stdSimplex.vertex_coe]
  by_cases hj : j = c
  · subst hj
    rw [Pi.single_eq_same, ← _root_.stdSimplex.sum_eq_one x]
    exact Finset.sum_congr (Finset.filter_true_of_mem fun i _ => hf i) fun _ _ => rfl
  · rw [Pi.single_eq_of_ne hj, Finset.sum_eq_zero]
    intro i hi
    exact absurd ((Finset.mem_filter.1 hi).2.symm.trans (hf i)) hj

open Simplicial in
/-- A non-surjective map to `Fin 2` is constant. -/
theorem eq_const_of_not_surjective {ι : Type} (f : ι → Fin 2) (hf : ¬ Function.Surjective f)
    (i₀ : ι) : ∀ i, f i = f i₀ := by
  intro i
  by_contra h
  refine hf fun c => ?_
  have key : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
  rcases key _ _ c h with rfl | rfl
  exacts [⟨i, rfl⟩, ⟨i₀, rfl⟩]

open Simplicial in
/-- The unique map to `Δ[0]`. -/
abbrev toPt (X : SSet.{0}) : X ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from X

open Simplicial in
/-- The simplicial circle `S¹ = Δ[1]/∂Δ[1]`, the pushout of `∂Δ[1] ↪ Δ[1]` along
`∂Δ[1] → Δ[0]`. -/
abbrev circle : SSet.{0} := pushout (SSet.boundary.{0} 1).ι (toPt (SSet.boundary.{0} 1).toSSet)

open Simplicial in
/-- The vertex `c` of `∂Δ[1]` (a `0`-simplex of `S⁰`). -/
def vert (c : Fin 2) : (SSet.boundary.{0} 1).toSSet.obj (op ⦋0⦌) :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm c, by rw [SSet.boundary_obj_eq_univ 0 1]; trivial⟩

open Simplicial in
/-- The pointwise minimum `Δ[1] ⊗ Δ[1] → Δ[1]` of two monotone maps `[k] → [1]`. -/
def minMap : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ((SSet.stdSimplex.objEquiv x.1).toOrderHom ⊓ (SSet.stdSimplex.objEquiv x.2).toOrderHom))
  naturality _ _ _ := rfl

open Simplicial in
/-- The minimum map reads, on vertices, as the minimum of the two vertex maps. -/
theorem asOrderHom_minMap {k : SimplexCategoryᵒᵖ} (x : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj k)
    (i : Fin (k.unop.len + 1)) : SSet.stdSimplex.asOrderHom (minMap.app k x) i =
      SSet.stdSimplex.asOrderHom x.1 i ⊓ SSet.stdSimplex.asOrderHom x.2 i := rfl

open Simplicial in
/-- The minimum with a simplex at the vertex `0` lies in `∂Δ[1]`. -/
theorem minMap_mem_of_left {k : SimplexCategoryᵒᵖ} (x : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj k)
    (h : ∀ i, SSet.stdSimplex.asOrderHom x.1 i = 0) :
    minMap.app k x ∈ (SSet.boundary.{0} 1).obj k :=
  fun hs => by
    obtain ⟨i, hi⟩ := hs 1
    rw [asOrderHom_minMap, h i, min_eq_left (Fin.zero_le _)] at hi
    exact absurd hi (by decide)

open Simplicial in
/-- The minimum with the top vertex of `[1]` is the identity. -/
theorem min_one (a : Fin 2) : min a 1 = a := by decide +revert

open Simplicial in
/-- The minimum of two simplices of `∂Δ[1]` lies in `∂Δ[1]`. -/
theorem minMap_mem_of_right {k : SimplexCategoryᵒᵖ} (x : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).obj k)
    (h₁ : x.1 ∈ (SSet.boundary.{0} 1).obj k) (h₂ : x.2 ∈ (SSet.boundary.{0} 1).obj k) :
    minMap.app k x ∈ (SSet.boundary.{0} 1).obj k := by
  have hc := eq_const_of_not_surjective _ h₂ 0
  intro hs
  obtain ⟨c, hc'⟩ : ∃ c, SSet.stdSimplex.asOrderHom x.2 0 = c := ⟨_, rfl⟩
  rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl
  · obtain ⟨i, hi⟩ := hs 1
    rw [asOrderHom_minMap, hc i, hc', min_eq_right (Fin.zero_le _)] at hi
    exact absurd hi (by decide)
  · refine h₁ fun d => ?_
    obtain ⟨i, hi⟩ := hs d
    rw [asOrderHom_minMap, hc i, hc', min_one] at hi
    exact ⟨i, hi⟩

open Simplicial in
/-- Any two simplices of `Δ[0]` of the same dimension agree. -/
theorem pt_eq {k : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{0}).obj k) : a = b :=
  SSet.stdSimplex.objEquiv.injective (by ext; simp only [Fin.val_eq_zero])

open Simplicial in
/-- `∂Δ[1]` collapses to the basepoint of `S¹`. -/
theorem inl_app_eq {k : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{0}).obj k)
    (hs : s ∈ (SSet.boundary.{0} 1).obj k) (y : (Δ[0] : SSet.{0}).obj k) :
    (pushout.inl _ _ : Δ[1] ⟶ circle).app k s = (pushout.inr _ _ : Δ[0] ⟶ circle).app k y := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pushout.condition (f := (SSet.boundary.{0} 1).ι) (g := toPt _)) k)
    (⟨s, hs⟩ : (SSet.boundary.{0} 1).toSSet.obj k)
  refine h.trans (congrArg _ (pt_eq _ _))

open Simplicial in
/-- The `0`-th structure map `S⁰ ∧ S¹ → S¹`, `(b, s) ↦ [min (b, s)]`. -/
def sigmaZero : (SSet.boundary.{0} 1).toSSet ⊗ Δ[1] ⟶ circle :=
  ((SSet.boundary.{0} 1).ι ▷ Δ[1]) ≫ minMap ≫ pushout.inl _ _

open Simplicial in
/-- The basepoint `0` of `S⁰ = ∂Δ[1]`. -/
def baseZero : 𝟙_ SSet.{0} ⟶ (SSet.boundary.{0} 1).toSSet :=
  toPt _ ≫ SSet.yonedaEquiv.symm (vert 0)

open Simplicial in
/-- Every simplex of the basepoint of `S⁰` sits at the vertex `0`. -/
theorem baseZero_app {k : SimplexCategoryᵒᵖ} (y : (𝟙_ SSet.{0}).obj k)
    (i : Fin (k.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom ((SSet.boundary.{0} 1).ι.app k (baseZero.app k y)) i = 0 := rfl

/-- The levels `S⁰, S¹, ∗, ∗, …`. -/
def levels : ℕ → SSet.{0}
  | 0 => (SSet.boundary.{0} 1).toSSet
  | 1 => circle
  | _ + 2 => SSet.stdSimplex.obj (SimplexCategory.mk 0)

/-- The basepoints of the levels `S⁰, S¹, ∗, ∗, …`. -/
def levelBase : ∀ n, 𝟙_ SSet.{0} ⟶ levels n
  | 0 => baseZero
  | 1 => toPt _ ≫ pushout.inr _ _
  | _ + 2 => toPt _

/-- The structure maps `σ₀ = sigmaZero : S⁰ ∧ S¹ → S¹`, then the maps to `∗`. -/
def levelσ : ∀ n, levels n ⊗ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ levels (n + 1)
  | 0 => sigmaZero
  | 1 => toPt _
  | _ + 2 => toPt _

/-- The symmetric spectrum of simplicial sets `Y`: `Y₀ = ∂Δ[1] = S⁰`, `Y₁ = Δ[1]/∂Δ[1] = S¹`,
`Yₙ = ∗` for `n ≥ 2`, trivial symmetric group actions, and `σ₀ : S⁰ ∧ S¹ → S¹` the canonical
identification (modelled on the first two levels of `𝕊`, Schwede Example 1.8; 
not compiled). -/
def twoStage : SSet.SymmetricSpectrum.{0} where
  X := levels
  base := levelBase
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ := levelσ
  σ_base
    | 0 => by
      ext k x
      exact inl_app_eq _ (minMap_mem_of_left _ (baseZero_app x.1)) _
    | 1 => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    | _ + 2 => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  σ_boundary
    | 0 => by
      ext k x
      exact inl_app_eq _ (minMap_mem_of_right _ x.1.2 x.2.2) _
    | 1 => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    | _ + 2 => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  equivariant n m γ τ k x v := by
    match m with
    | 0 => rfl
    | 1 =>
      show SSet.SymmetricSpectrum.iterStructureMap levelσ n k 1 x (fun i => v (τ.symm i)) =
        SSet.SymmetricSpectrum.iterStructureMap levelσ n k 1 x v
      rw [Subsingleton.elim τ 1]
      rfl
    | _ + 2 => exact pt_eq _ _

/-- The two-point sphere `S⁰` is discrete. -/
scoped instance : DiscreteTopology (sphere 0) := by
  have : Finite (sphere 0) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
  infer_instance

/-- The levels `S⁰, S¹, ∗, ∗, …` of the topological spectrum. -/
def topLevels : ℕ → TopCat.{0}
  | 0 => TopCat.of (sphere 0)
  | 1 => TopCat.of (sphere 1)
  | _ + 2 => TopCat.of PUnit

/-- The levels `S⁰, S¹, ∗, ∗, …` are Hausdorff. -/
scoped instance t2Space_topLevels : ∀ n, T2Space (topLevels n)
  | 0 => inferInstanceAs (T2Space (sphere 0))
  | 1 => inferInstanceAs (T2Space (sphere 1))
  | _ + 2 => inferInstanceAs (T2Space PUnit)

/-- The levels `S⁰, S¹, ∗, ∗, …` are compactly generated. -/
scoped instance compactlyGenerated_topLevels : ∀ n, CompactlyGeneratedSpace (topLevels n)
  | 0 => inferInstanceAs (CompactlyGeneratedSpace (sphere 0))
  | 1 => inferInstanceAs (CompactlyGeneratedSpace (sphere 1))
  | _ + 2 => inferInstanceAs (CompactlyGeneratedSpace PUnit)

/-- The structure map `S¹ × S⁰ → S¹`, `(t, x) ↦ x ∧ t`: `t` on the non-base point, `∞` else. -/
def smashZero (t : sphere 1) (x : sphere 0) : sphere 1 := Option.elim x ∞ fun _ => t

/-- The structure map `(t, x) ↦ x ∧ t` is continuous. -/
theorem continuous_smashZero : Continuous fun p : sphere 1 × sphere 0 => smashZero p.1 p.2 :=
  continuous_prod_of_discrete_right.2 fun x => by
    cases x with
    | none => exact continuous_const
    | some _ => exact continuous_id

/-- The symmetric spectrum of spaces `S⁰, S¹, ∗, ∗, …` (modelled on the first two levels of `𝕊`,
Schwede Example 1.8; the comparison is not proved here), with trivial symmetric group actions and
`σ₀(x, t) = x ∧ t`. -/
def twoStageTop : _root_.SymmetricSpectrum.{0} where
  X n := topLevels n
  cg n := compactlyGenerated_topLevels n
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base
    | 0 => (∞ : sphere 0)
    | 1 => (∞ : sphere 1)
    | _ + 2 => PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  σ
    | 0 => fun x t => smashZero t x
    | 1 => fun _ _ => PUnit.unit
    | _ + 2 => fun _ _ => PUnit.unit
  kcont_σ
    | 0 => Continuous.continuousGeneratedBy (continuous_smashZero.comp continuous_swap)
    | 1 => Continuous.continuousGeneratedBy continuous_const
    | _ + 2 => Continuous.continuousGeneratedBy continuous_const
  σ_base
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  σ_infty
    | 0, x => by cases x <;> rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  equivariant n m γ τ x p := by
    match m with
    | 0 => cases p <;> rfl
    | 1 =>
      obtain rfl := Subsingleton.elim τ 1
      rw [map_one]
      rfl
    | _ + 2 => rfl

open Simplicial in
/-- The map `|∂Δ[1]| → |Δ[1]| ≅ Δ¹`. -/
def e0 (p : |(SSet.boundary.{0} 1).toSSet|) : _root_.stdSimplex ℝ (Fin 2) :=
  SimplexCategory.toTopHomeo ⦋1⦌ ((SSet.toTop.map (SSet.boundary.{0} 1).ι).hom p)

open Simplicial in
/-- The map `|∂Δ[1]| → Δ¹` is continuous. -/
theorem continuous_e0 : Continuous e0 :=
  (SimplexCategory.toTopHomeo ⦋1⦌).continuous.comp (SSet.toTop.map _).hom.continuous

open Simplicial in
/-- A realized simplex of `∂Δ[1]` lands in `Δ¹` at the vertex it starts from. -/
theorem e0_yonedaEquiv_symm {k : SimplexCategory} (b : (SSet.boundary.{0} 1).toSSet.obj (op k))
    (q : |SSet.stdSimplex.obj k|) :
    e0 ((SSet.toTop.map (SSet.yonedaEquiv.symm b)).hom q) =
      _root_.stdSimplex.vertex (SSet.stdSimplex.asOrderHom b.1 0) := by
  unfold e0
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp,
    toTopHomeo_yonedaEquiv_symm]
  exact stdSimplex_map_const _ _ (eq_const_of_not_surjective _ b.2 0) _

open Simplicial in
/-- Every point of `|∂Δ[1]|` lands in `Δ¹` at one of the two vertices. -/
theorem e0_mem (p : |(SSet.boundary.{0} 1).toSSet|) :
    e0 p = _root_.stdSimplex.vertex 0 ∨ e0 p = _root_.stdSimplex.vertex 1 := by
  obtain ⟨k, b, q, rfl⟩ := exists_simplex _ p
  rw [e0_yonedaEquiv_symm]
  rcases Fin.exists_fin_two.1 ⟨SSet.stdSimplex.asOrderHom b.1 0, rfl⟩ with h | h <;>
    simp only [h, true_or, or_true]

open Simplicial in
/-- The vertex `c` of `|∂Δ[1]|`. -/
def vertPt (c : Fin 2) : |(SSet.boundary.{0} 1).toSSet| :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm (vert c))).hom default

/-- The vertex `c` of `|∂Δ[1]|` lands at the vertex `c` of `Δ¹`. -/
theorem e0_vertPt (c : Fin 2) : e0 (vertPt c) = _root_.stdSimplex.vertex c :=
  e0_yonedaEquiv_symm _ _

open Simplicial in
/-- A realized simplex of `∂Δ[1]` is constant at the vertex it starts from. -/
theorem vertPt_eq {k : SimplexCategory} (b : (SSet.boundary.{0} 1).toSSet.obj (op k))
    (q : |SSet.stdSimplex.obj k|) :
    (SSet.toTop.map (SSet.yonedaEquiv.symm b)).hom q =
      vertPt (SSet.stdSimplex.asOrderHom b.1 0) := by
  have hb : b = (SSet.boundary.{0} 1).toSSet.map (SimplexCategory.const k ⦋0⦌ 0).op
      (vert (SSet.stdSimplex.asOrderHom b.1 0)) := by
    apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    exact eq_const_of_not_surjective _ b.2 0 i
  rw [hb, ← SSet.yonedaEquiv_symm_naturality_left, Functor.map_comp, ConcreteCategory.comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)

open Simplicial in
/-- `|∂Δ[1]| → S⁰`: the base vertex `0` to `∞`, the vertex `1` to the other point. -/
def h0Fun (p : |(SSet.boundary.{0} 1).toSSet|) : sphere 0 :=
  if (e0 p : Fin 2 → ℝ) 1 = 0 then ∞ else ((0 : Fin 0 → ℝ) : sphere 0)

/-- The vertex `0` of `|∂Δ[1]|` goes to the basepoint `∞` of `S⁰`. -/
theorem h0Fun_vertPt_zero : h0Fun (vertPt 0) = ∞ := by
  rw [h0Fun, e0_vertPt, if_pos]; rfl

/-- The vertex `1` of `|∂Δ[1]|` goes to the non-base point of `S⁰`. -/
theorem h0Fun_vertPt_one : h0Fun (vertPt 1) = ((0 : Fin 0 → ℝ) : sphere 0) := by
  rw [h0Fun, e0_vertPt, if_neg]
  simp only [Fin.isValue, _root_.stdSimplex.vertex_coe, Pi.single_eq_same, one_ne_zero,
    not_false_eq_true]

/-- The map `|∂Δ[1]| → S⁰` is continuous. -/
theorem continuous_h0Fun : Continuous h0Fun := by
  let F : ({_root_.stdSimplex.vertex 0, _root_.stdSimplex.vertex 1} :
      Set (_root_.stdSimplex ℝ (Fin 2))) → sphere 0 :=
    fun v => if (v.1 : Fin 2 → ℝ) 1 = 0 then ∞ else ((0 : Fin 0 → ℝ) : sphere 0)
  exact (continuous_of_discreteTopology (f := F)).comp (continuous_e0.subtype_mk e0_mem)

open Simplicial in
/-- The level homeomorphism `|S⁰| = |∂Δ[1]| ≃ₜ S⁰`. -/
def h0 : |(SSet.boundary.{0} 1).toSSet| ≃ₜ sphere 0 where
  toFun := h0Fun
  invFun x := Option.elim x (vertPt 0) fun _ => vertPt 1
  left_inv p := by
    obtain ⟨k, b, q, rfl⟩ := exists_simplex _ p
    rw [vertPt_eq]
    rcases Fin.exists_fin_two.1 ⟨SSet.stdSimplex.asOrderHom b.1 0, rfl⟩ with h | h <;>
      rw [h]
    · rw [h0Fun_vertPt_zero]; rfl
    · rw [h0Fun_vertPt_one]; rfl
  right_inv x := by
    cases x with
    | none => exact h0Fun_vertPt_zero
    | some v => exact h0Fun_vertPt_one.trans (congrArg Option.some (Subsingleton.elim _ _))
  continuous_toFun := continuous_h0Fun
  continuous_invFun := continuous_of_discreteTopology

/-- The collapsed set `∂Δ¹ = {p | ¬ (0 < p₀ ∧ 0 < p₁)}`. -/
def bdry : Set (_root_.stdSimplex ℝ (Fin 2)) := {p | ¬(0 < p.1 0 ∧ 0 < p.1 1)}

/-- The map `Δ¹ → S¹` identifies only the two endpoints. -/
theorem circleToSphere_eq_iff (x y : _root_.stdSimplex ℝ (Fin 2))
    (h : circleToSphere x = circleToSphere y) : x = y ∨ x ∈ bdry ∧ y ∈ bdry :=
  Quotient.exact (circleHomeomorph.injective h)

/-- A point of `∂Δ¹` is one of the two vertices. -/
theorem vertex_of_mem_bdry (x : _root_.stdSimplex ℝ (Fin 2)) (hx : x ∈ bdry) :
    x = _root_.stdSimplex.vertex 0 ∨ x = _root_.stdSimplex.vertex 1 := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have hs : x.1 0 + x.1 1 = 1 := by
    have := x.2.2
    simpa only [Fin.sum_univ_two] using this
  by_cases ha : 0 < x.1 0
  · have hb : x.1 1 = 0 := by
      by_contra hb
      exact hx ⟨ha, lt_of_le_of_ne h1 (Ne.symm hb)⟩
    left
    apply Subtype.ext
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.single_eq_same, hb,
      ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne]
    linarith
  · have ha' : x.1 0 = 0 := le_antisymm (not_lt.1 ha) h0
    right
    apply Subtype.ext
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.single_eq_same, ha',
      ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne]
    linarith

/-- Both vertices of `Δ¹` lie in `∂Δ¹`. -/
theorem vertex_mem_bdry (c : Fin 2) : _root_.stdSimplex.vertex c ∈ bdry := by
  rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl <;>
    simp only [bdry, Fin.isValue, not_and, not_lt, Set.mem_ofPred_eq, Pi.single_eq_same,
      zero_lt_one, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
      Std.le_refl, imp_self, lt_self_iff_false, IsEmpty.forall_iff]

/-- The map `Δ¹ → S¹` sends `∂Δ¹` to `∞`. -/
theorem circleToSphere_of_mem_bdry (x : _root_.stdSimplex ℝ (Fin 2)) (hx : x ∈ bdry) :
    circleToSphere x = ∞ :=
  dif_neg hx

/-- The map `Δ¹ → S¹` is continuous. -/
theorem continuous_circleToSphere : Continuous circleToSphere :=
  circleHomeomorph.continuous.comp continuous_quotient_mk'

open Simplicial in
/-- The map `|Δ[1]| ≅ Δ¹ → S¹`, the preferred map `t` of (0.1). -/
def tMap : |(Δ[1] : SSet.{0})| ⟶ TopCat.of (sphere 1) :=
  TopCat.ofHom ⟨fun a => circleToSphere (SimplexCategory.toTopHomeo ⦋1⦌ a),
    continuous_circleToSphere.comp (SimplexCategory.toTopHomeo ⦋1⦌).continuous⟩

open Simplicial in
/-- The map `t` is constant at `∞` on `|∂Δ[1]|`. -/
theorem tMap_w : SSet.toTop.map (SSet.boundary.{0} 1).ι ≫ tMap =
    SSet.toTop.map (toPt _) ≫ TopCat.ofHom (ContinuousMap.const _ (∞ : sphere 1)) := by
  ext p
  exact circleToSphere_of_mem_bdry (e0 p) ((e0_mem p).elim (fun h => h ▸ vertex_mem_bdry 0)
    fun h => h ▸ vertex_mem_bdry 1)

open Simplicial in
/-- `|S¹|` is the pushout of `|Δ[1]| ← |∂Δ[1]| → |Δ[0]|`. -/
def circleIsColimit := isColimitPushoutCoconeMapOfIsColimit SSet.toTop.{0}
  (pushout.condition (f := (SSet.boundary.{0} 1).ι) (g := toPt _)) (pushoutIsPushout _ _)

open Simplicial in
/-- `|S¹| → S¹`, induced by `t` on `|Δ[1]|` and `∞` on `|Δ[0]|`. -/
def h1Hom : |circle| ⟶ TopCat.of (sphere 1) :=
  PushoutCocone.IsColimit.desc circleIsColimit tMap
    (TopCat.ofHom (ContinuousMap.const _ (∞ : sphere 1))) tMap_w

open Simplicial in
/-- On the image of `|Δ[1]|`, the map `|S¹| → S¹` is `t`. -/
theorem h1Hom_inl (a : |(Δ[1] : SSet.{0})|) :
    h1Hom ((SSet.toTop.map (pushout.inl _ _)).hom a) =
      circleToSphere (SimplexCategory.toTopHomeo ⦋1⦌ a) := by
  rw [← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom
    (PushoutCocone.IsColimit.inl_desc circleIsColimit tMap _ tMap_w) a

open Simplicial in
/-- The realized basepoint of the simplicial circle goes to `∞`. -/
theorem h1Hom_inr (b : |(Δ[0] : SSet.{0})|) :
    h1Hom ((SSet.toTop.map (pushout.inr _ _)).hom b) = ∞ := by
  rw [← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom
    (PushoutCocone.IsColimit.inr_desc circleIsColimit tMap _ tMap_w) b

open Simplicial in
/-- Every point of `|S¹|` comes from `|Δ[1]|` or from the basepoint. -/
theorem circle_cases (p : |circle|) :
    (∃ a, (SSet.toTop.map (pushout.inl _ _)).hom a = p) ∨
      ∃ b, (SSet.toTop.map (pushout.inr _ _)).hom b = p := by
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (SSet.toTop.{0} ⋙ forget TopCat) (pushoutIsPushout
      (SSet.boundary.{0} 1).ι (toPt _))) p
  rcases j with _ | _ | _
  · refine Or.inl ⟨(SSet.toTop.map (SSet.boundary.{0} 1).ι).hom y, ?_⟩
    rw [← hy]
    change _ = (SSet.toTop.map ((SSet.boundary.{0} 1).ι ≫ pushout.inl _ _)).hom y
    rw [Functor.map_comp]
    rfl
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

open Simplicial in
/-- A point of `|Δ[1]|` over `∂Δ¹` is identified with the basepoint in `|S¹|`. -/
theorem inl_eq_inr_of_mem_bdry (a : |(Δ[1] : SSet.{0})|)
    (ha : SimplexCategory.toTopHomeo ⦋1⦌ a ∈ bdry) (b : |(Δ[0] : SSet.{0})|) :
    (SSet.toTop.map (pushout.inl _ _ : Δ[1] ⟶ circle)).hom a =
      (SSet.toTop.map (pushout.inr _ _ : Δ[0] ⟶ circle)).hom b := by
  obtain ⟨c, hc⟩ : ∃ c, SimplexCategory.toTopHomeo ⦋1⦌ a = _root_.stdSimplex.vertex c :=
    (vertex_of_mem_bdry _ ha).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have : a = (SSet.toTop.map (SSet.boundary.{0} 1).ι).hom (vertPt c) :=
    (SimplexCategory.toTopHomeo ⦋1⦌).injective (hc.trans (e0_vertPt c).symm)
  rw [this, ← ConcreteCategory.comp_apply, ← Functor.map_comp, pushout.condition,
    Functor.map_comp, ConcreteCategory.comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)

open Simplicial in
/-- The map `|S¹| → S¹` is injective. -/
theorem h1Hom_injective : Function.Injective h1Hom := by
  intro p p' h
  rcases circle_cases p with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases circle_cases p' with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · rw [h1Hom_inl, h1Hom_inl] at h
    rcases circleToSphere_eq_iff _ _ h with h' | ⟨h₁, h₂⟩
    · rw [(SimplexCategory.toTopHomeo ⦋1⦌).injective h']
    · rw [inl_eq_inr_of_mem_bdry _ h₁ default, inl_eq_inr_of_mem_bdry _ h₂ default]
  · rw [h1Hom_inl, h1Hom_inr, ← circleToSphere_of_mem_bdry _ (vertex_mem_bdry 0)] at h
    rcases circleToSphere_eq_iff _ _ h with h' | ⟨h₁, -⟩
    · exact inl_eq_inr_of_mem_bdry _ (h' ▸ vertex_mem_bdry 0) _
    · exact inl_eq_inr_of_mem_bdry _ h₁ _
  · rw [h1Hom_inl, h1Hom_inr, ← circleToSphere_of_mem_bdry _ (vertex_mem_bdry 0)] at h
    rcases circleToSphere_eq_iff _ _ h.symm with h' | ⟨h₁, -⟩
    · exact (inl_eq_inr_of_mem_bdry _ (h' ▸ vertex_mem_bdry 0) _).symm
    · exact (inl_eq_inr_of_mem_bdry _ h₁ _).symm
  · exact congrArg _ (Subsingleton.elim _ _)

open Simplicial in
/-- The map `|S¹| → S¹` is surjective. -/
theorem h1Hom_surjective : Function.Surjective h1Hom := by
  intro y
  obtain ⟨z, rfl⟩ := circleHomeomorph.surjective y
  induction z using Quotient.inductionOn with
  | h x =>
    refine ⟨(SSet.toTop.map (pushout.inl _ _)).hom ((SimplexCategory.toTopHomeo ⦋1⦌).symm x), ?_⟩
    rw [h1Hom_inl, Homeomorph.apply_symm_apply]
    rfl

open Simplicial in
/-- The realized simplicial circle is compact. -/
scoped instance : CompactSpace |circle| := by
  have : CompactSpace |(Δ[1] : SSet.{0})| := (SimplexCategory.toTopHomeo ⦋1⦌).symm.compactSpace
  refine ⟨?_⟩
  have hu : (Set.univ : Set |circle|) =
      Set.range (SSet.toTop.map (pushout.inl _ _ : Δ[1] ⟶ circle)).hom ∪
        Set.range (SSet.toTop.map (pushout.inr _ _ : Δ[0] ⟶ circle)).hom := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    exact circle_cases p
  rw [hu]
  exact (isCompact_range (ContinuousMap.continuous _)).union
    (isCompact_range (ContinuousMap.continuous _))

open Simplicial in
/-- The level homeomorphism `|S¹| = |Δ[1]/∂Δ[1]| ≃ₜ S¹` induced by `t`. -/
def h1 : |circle| ≃ₜ sphere 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective h1Hom ⟨h1Hom_injective, h1Hom_surjective⟩) h1Hom.hom.continuous

open Simplicial in
/-- The realized `σ₀` reads through the level homeomorphisms as `(x, t) ↦ x ∧ t`. -/
theorem sigmaZero_compat (p : |(SSet.boundary.{0} 1).toSSet ⊗ Δ[1]|) :
    h1 ((SSet.toTop.map sigmaZero).hom p) = smashZero
      (circleToSphere (SimplexCategory.toTopHomeo ⦋1⦌ ((SSet.toTop.map (snd _ _)).hom p)))
      (h0 ((SSet.toTop.map (fst _ _)).hom p)) := by
  obtain ⟨k, x, q, rfl⟩ := exists_simplex _ p
  have e1 : (SSet.toTop.map sigmaZero).hom ((SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom q) =
      (SSet.toTop.map (pushout.inl _ _)).hom ((SSet.toTop.map
        (SSet.yonedaEquiv.symm (minMap.app _ ⟨x.1.1, x.2⟩))).hom q) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  have e2 : (SSet.toTop.map (fst _ _)).hom ((SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom q) =
      (SSet.toTop.map (SSet.yonedaEquiv.symm x.1)).hom q := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  have e3 : (SSet.toTop.map (snd _ _)).hom ((SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom q) =
      (SSet.toTop.map (SSet.yonedaEquiv.symm x.2)).hom q := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  rw [e1, e2, e3, vertPt_eq]
  refine (h1Hom_inl _).trans ?_
  rw [toTopHomeo_yonedaEquiv_symm, toTopHomeo_yonedaEquiv_symm]
  have hc := eq_const_of_not_surjective _ x.1.2 0
  rcases Fin.exists_fin_two.1 ⟨SSet.stdSimplex.asOrderHom x.1.1 0, rfl⟩ with h | h
  · rw [h]
    change _ = smashZero _ (h0Fun (vertPt 0))
    rw [h0Fun_vertPt_zero, stdSimplex_map_const _ 0 fun i => ?_]
    · exact circleToSphere_of_mem_bdry _ (vertex_mem_bdry 0)
    · change SSet.stdSimplex.asOrderHom x.1.1 i ⊓ _ = 0
      rw [hc i, h]
      exact min_eq_left (Fin.zero_le _)
  · rw [h]
    change _ = smashZero _ (h0Fun (vertPt 1))
    rw [h0Fun_vertPt_one]
    refine congrArg (fun f => circleToSphere (_root_.stdSimplex.map f _)) (funext fun i => ?_)
    change SSet.stdSimplex.asOrderHom x.1.1 i ⊓ _ = _
    rw [hc i, h]
    exact min_eq_right (Fin.le_last _)

open Simplicial in
/-- The inclusion `Δ[1] → S⁰ × Δ[1]` at the non-base vertex `1` of `S⁰ = ∂Δ[1]`. -/
def vertOneIncl : (Δ[1] : SSet.{0}) ⟶ (SSet.boundary.{0} 1).toSSet ⊗ Δ[1] :=
  lift (toPt _ ≫ SSet.yonedaEquiv.symm (vert 1)) (𝟙 _)

open Simplicial in
/-- On the non-base vertex of `S⁰`, the structure map `σ₀` is the quotient map `Δ[1] → S¹`. -/
theorem vertOneIncl_sigmaZero : vertOneIncl ≫ sigmaZero = pushout.inl _ _ := by
  have h : vertOneIncl ≫ ((SSet.boundary.{0} 1).ι ▷ Δ[1]) ≫ minMap = 𝟙 _ := by
    ext k s
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    exact min_eq_right (Fin.le_last _)
  rw [sigmaZero, ← Category.assoc ((SSet.boundary.{0} 1).ι ▷ Δ[1]), ← Category.assoc, h,
    Category.id_comp]

open Simplicial in
/-- `|Δ[0]| ≃ₜ ∗`. -/
def ptHomeo : |(Δ[0] : SSet.{0})| ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := default
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- The level homeomorphisms `|∂Δ[1]| ≅ S⁰`, `|Δ[1]/∂Δ[1]| ≅ S¹`, `|∗| ≅ ∗`. -/
def twoStageLevelHomeo : ∀ n, SSet.toTop.obj (twoStage.X n) ≃ₜ twoStageTop.X n
  | 0 => h0
  | 1 => h1
  | _ + 2 => ptHomeo

/-- The levels of the adjoint `Y → S|Y|`: the unit, then `S` of the level homeomorphism. -/
def unitApp (n : ℕ) : twoStage.X n ⟶ TopCat.toSSet.obj (TopCat.of (twoStageTop.X n)) :=
  sSetTopAdj.unit.app (twoStage.X n) ≫ TopCat.toSSet.map
    (TopCat.ofHom (twoStageLevelHomeo n : C(SSet.toTop.obj (twoStage.X n), twoStageTop.X n)))

open Simplicial in
/-- `σ₀` on singular simplices: `h₁(|σ₀(y, t)|(p)) = h₀(|y|(p)) ∧ t(|t|(p))`. -/
theorem sigmaZero_simplex (k : SimplexCategoryᵒᵖ) (y : (levels 0).obj k)
    (t : (Δ[1] : SSet.{0}).obj k) (p : _root_.stdSimplex ℝ (Fin (k.unop.len + 1))) :
    h1 ((SSet.toTop.map (SSet.yonedaEquiv.symm (sigmaZero.app k (y, t))))
        ((SimplexCategory.toTopHomeo k.unop).symm p)) =
      smashZero (circleToSphere (_root_.stdSimplex.map (SSet.stdSimplex.asOrderHom t) p))
        (h0 ((SSet.toTop.map (SSet.yonedaEquiv.symm y))
          ((SimplexCategory.toTopHomeo k.unop).symm p))) := by
  have e1 : SSet.yonedaEquiv.symm (sigmaZero.app k (y, t)) =
      SSet.yonedaEquiv.symm ((y, t) : ((SSet.boundary.{0} 1).toSSet ⊗ Δ[1]).obj k) ≫ sigmaZero :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have e2 : SSet.yonedaEquiv.symm
      ((y, t) : ((SSet.boundary.{0} 1).toSSet ⊗ Δ[1]).obj k) ≫ fst _ _ =
      SSet.yonedaEquiv.symm y := SSet.yonedaEquiv_symm_comp _ _
  have e3 : SSet.yonedaEquiv.symm
      ((y, t) : ((SSet.boundary.{0} 1).toSSet ⊗ Δ[1]).obj k) ≫ snd _ _ =
      SSet.yonedaEquiv.symm t := SSet.yonedaEquiv_symm_comp _ _
  rw [e1, Functor.map_comp, ConcreteCategory.comp_apply, sigmaZero_compat,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, e2, e3, toTopHomeo_yonedaEquiv_symm, Homeomorph.apply_symm_apply]
  rfl

/-- The adjoint `Y → S|Y|` of the level homeomorphisms, a morphism of symmetric spectra. -/
def unitHom :
    SSet.SymmetricSpectrum.Hom twoStage (_root_.SymmetricSpectrum.sing twoStageTop) where
  app := unitApp
  base
    | 0 => by
      ext k u
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext p
      exact (congrArg h0Fun ((vertPt_eq (k := k.unop) _ _).trans
        (congrArg vertPt (baseZero_app u 0)))).trans h0Fun_vertPt_zero
    | 1 => by
      ext k u
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext p
      show h1 ((SSet.toTop.map (SSet.yonedaEquiv.symm ((pushout.inr _ _ :
        SSet.stdSimplex.obj (SimplexCategory.mk 0) ⟶ circle).app k ((toPt _).app k u))))
        ((SimplexCategory.toTopHomeo k.unop).symm p)) = ∞
      rw [← SSet.yonedaEquiv_symm_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      exact h1Hom_inr _
    | _ + 2 => by
      ext k u
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext p
      rfl
  act n γ := by
    ext k u
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    rfl
  σ
    | 0 => by
      ext k ⟨y, t⟩
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext p
      exact sigmaZero_simplex k y t p
    | 1 => by
      ext k u
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext p
      rfl
    | _ + 2 => by
      ext k u
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext p
      rfl

/-- The point symmetric spectrum of simplicial sets: every level `Δ[0]`, trivial actions, and the
unique structure maps. -/
def pointSpectrum : SSet.SymmetricSpectrum.{0} where
  X _ := SSet.stdSimplex.obj (SimplexCategory.mk 0)
  base _ := toPt _
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := toPt _
  σ_base _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  σ_boundary _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  equivariant _ _ _ _ _ _ _ := pt_eq _ _

/-- The point symmetric spectrum of spaces: every level `∗`. -/
def pointTop : _root_.SymmetricSpectrum.{0} where
  X _ := PUnit
  cg _ := inferInstanceAs (CompactlyGeneratedSpace PUnit)
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base _ := PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := PUnit.unit
  kcont_σ _ := Continuous.continuousGeneratedBy continuous_const
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant _ _ _ _ _ _ := rfl

/-- The level homeomorphisms `|Δ[0]| ≃ₜ ∗` of the point spectrum. -/
def pointLevelHomeo (n : ℕ) : SSet.toTop.obj (pointSpectrum.X n) ≃ₜ pointTop.X n := ptHomeo

/-- The adjoint `∗ → S(∗)` of the level homeomorphisms `|Δ[0]| ≃ₜ ∗`, a morphism of symmetric
spectra. -/
def pointUnitHom :
    SSet.SymmetricSpectrum.Hom pointSpectrum (_root_.SymmetricSpectrum.sing pointTop) where
  app n := sSetTopAdj.unit.app (pointSpectrum.X n) ≫ TopCat.toSSet.map
    (TopCat.ofHom (pointLevelHomeo n : C(SSet.toTop.obj (pointSpectrum.X n), pointTop.X n)))
  base _ := by
    ext k u
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    rfl
  act _ _ := by
    ext k u
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    rfl
  σ _ := by
    ext k u
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    rfl

end SymmetricSpectrum.TwoStage
