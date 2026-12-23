import Canon.Topology.Homotopy.LiftingFunction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Topology.Category.TopCat.Basic

open CategoryTheory unitInterval

namespace Canon.Models.PathLifting

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The value at time `t` and parameter `s` of `e` followed by `f` restricted to `[0, t]`:
with `u = s (1 + t)`, it is `e u` for `u ≤ 1` and `f (u - 1)` otherwise. -/
noncomputable def concatFun (e f : C(I, Y)) (t s : I) : Y :=
  if (s : ℝ) * (1 + t) ≤ 1 then e (Set.projIcc 0 1 zero_le_one ((s : ℝ) * (1 + t)))
  else f (Set.projIcc 0 1 zero_le_one ((s : ℝ) * (1 + t) - 1))

/-- The fibre product `Γ(p)` of the end point map `p e = e 1` of `C(I, Y)`. -/
abbrev Gamma (Y : Type*) [TopologicalSpace Y] :=
  {ef : C(I, Y) × C(I, Y) // (⟨fun e ↦ e 1, continuous_eval_const 1⟩ : C(C(I, Y), Y)) ef.1 =
    ef.2 0}

/-- `λ(e, f)(t)(s)` as a continuous function of `((e, f), t, s)`. -/
noncomputable def liftMap (Y : Type*) [TopologicalSpace Y] : C((Gamma Y × I) × I, Y) where
  toFun x := concatFun x.1.1.1.1 x.1.1.1.2 x.1.2 x.2
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))).prodMk
          ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)))
    · exact continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))).prodMk
          ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)))
    · intro x hx
      simp only [hx, sub_self]
      rw [Set.projIcc_right, Set.projIcc_left]
      exact x.1.1.2

/-- A lifting function of May's kind (formula ours) for the end point map `p e = e 1` of the free
path space `C(I, Y)`: `λ(e, f)(t)` is `e` followed by `f` restricted to `[0, t]`. -/
noncomputable def pathLift (Y : Type*) [TopologicalSpace Y] :
    ContinuousMap.LiftingFunction (⟨fun e ↦ e 1, continuous_eval_const 1⟩ : C(C(I, Y), Y)) where
  lift := (liftMap Y).curry.curry
  lift_zero ef := by
    ext s
    change concatFun _ _ 0 s = _
    have h : (s : ℝ) * (1 + ((0 : I) : ℝ)) = s := by rw [Set.Icc.coe_zero, add_zero, mul_one]
    simp only [concatFun, h, s.2.2, if_true, Set.projIcc_val]
  comp_lift ef := by
    ext t
    change concatFun _ _ t 1 = _
    simp only [concatFun, Set.Icc.coe_one, one_mul]
    split_ifs with h
    · have ht : t = 0 := Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [t.2.1])
      subst ht
      simp only [Set.Icc.coe_zero, add_zero, Set.projIcc_right]
      exact ef.2
    · simp only [add_sub_cancel_left, Set.projIcc_val]

/-- `λ(e, f)(t)(s)` of `pathLift` is `concatFun e f t s`. -/
theorem pathLift_apply (ef : Gamma Y) (t s : I) :
    (pathLift Y).lift ef t s = concatFun ef.1.1 ef.1.2 t s := rfl

/-- The path space lifting function commutes with postcomposition by a map `g`. -/
theorem pathLift_comp (g : C(Y, Z)) (e f : C(I, Y)) (h : e 1 = f 0) (h' : g (e 1) = g (f 0)) :
    (pathLift Z).lift ⟨(g.comp e, g.comp f), h'⟩ =
      (⟨fun k ↦ g.comp k, ContinuousMap.continuous_postcomp _⟩ : C(C(I, Y), C(I, Z))).comp
        ((pathLift Y).lift ⟨(e, f), h⟩) := by
  ext t s
  change concatFun _ _ t s = g (concatFun _ _ t s)
  unfold concatFun
  split_ifs <;> rfl

/-- `λ(e, f)(1)` is the standard product `e.trans f` of paths, as May notes of his `λ`. -/
theorem pathLift_one (e f : C(I, Y)) (h : e 1 = f 0) (s : I) :
    (pathLift Y).lift ⟨(e, f), h⟩ 1 s =
      ((⟨e, rfl, rfl⟩ : Path (e 0) (e 1)).trans (⟨f, h.symm, rfl⟩ : Path (e 1) (f 1))) s := by
  rw [pathLift_apply, Path.trans_apply]
  simp only [concatFun, Set.Icc.coe_one]
  split_ifs with h₁ h₂ h₂
  · exact congrArg e (Subtype.ext (by rw [Set.projIcc_of_mem _ ⟨by nlinarith [s.2.1], h₁⟩]; ring))
  · exact absurd (by linarith) h₂
  · exact absurd (by linarith) h₁
  · exact congrArg f (Subtype.ext (by
      rw [Set.projIcc_of_mem _ ⟨by linarith, by linarith [s.2.2]⟩]; ring))

/-- The simplicial space `n ↦ I^{n+1}`: a simplicial operator `θ : ⦋m⦌ ⟶ ⦋n⦌` sends `x` to
`x ∘ θ` (faces forget a coordinate, degeneracies repeat one). -/
def cechI : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (Fin (n.unop.len + 1) → I)
  map θ := TopCat.ofHom ⟨fun x ↦ x ∘ θ.unop.toOrderHom, by fun_prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The path `t ↦ t` from `0` to `1` in `I^1`. -/
def fPath : Path (fun _ : Fin 1 ↦ (0 : I)) (fun _ ↦ 1) where
  toFun t _ := t
  continuous_toFun := by fun_prop
  source' := rfl
  target' := rfl

/-- The loop `f · f⁻¹` at `0` in `I^1`, spread to the constant tuples of `I^{i+1}`. -/
noncomputable def loopAt (i : ℕ) : C(I, Fin (i + 1) → I) :=
  ⟨fun s _ ↦ (fPath.trans fPath.symm) s 0, by fun_prop⟩

/-- The loop `loopAt i` starts at the zero tuple. -/
theorem loopAt_zero (i : ℕ) : loopAt i 0 = fun _ ↦ 0 := by
  funext k
  exact congrFun (fPath.trans fPath.symm).source 0

/-- Mathlib's associator reparametrisation `transAssocReparamAux` (`(p·q)·r = (p·(q·r)) ∘ φ₀`)
at `0`, the identity at `1`. -/
noncomputable def reparamAt : Fin 2 → C(I, I) :=
  ![⟨fun t ↦ ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩,
    by fun_prop⟩, ContinuousMap.id I]

/-- Each `reparamAt j` fixes `1`. -/
theorem reparamAt_one (j : Fin 2) : reparamAt j 1 = 1 := by
  fin_cases j
  · exact Subtype.ext Path.Homotopy.transAssocReparamAux_one
  · rfl

/-- Coordinate `k` of a path in `I^{i+1}` reparametrised by `reparamAt (a k)`. -/
noncomputable def coordReparam {i : ℕ} (a : Fin (i + 1) → Fin 2) :
    C(C(I, Fin (i + 1) → I), C(I, Fin (i + 1) → I)) :=
  ContinuousMap.curry ⟨fun ws k ↦ ws.1 (reparamAt (a k) ws.2) k, continuous_pi fun k ↦
    (continuous_apply k).comp (continuous_eval.comp
      (continuous_fst.prodMk ((reparamAt (a k)).continuous.comp continuous_snd)))⟩

/-- The fibre of the end point map of `C(I, I^{i+1})` over the zero tuple. -/
abbrev Fibre (i : ℕ) := {e : C(I, Fin (i + 1) → I) // e 1 = fun _ ↦ 0}

/-- The component at the `i`-simplex `a` of `Δ[1]` of a homotopy (not May's) between the two ends
of Definition 12.5(i) for `f · f⁻¹`: transport `e ↦ λ(e, f · f⁻¹)(1)`, then coordinate `k`
reparametrised by Mathlib's associator `transAssocReparamAux` if `a k = 0`. -/
noncomputable def homotopyMap (i : ℕ) (a : Fin (i + 1) → Fin 2) :
    C(Fibre i, C(I, Fin (i + 1) → I)) :=
  (coordReparam a).comp ((⟨fun w ↦ w 1, continuous_eval_const 1⟩ :
    C(C(I, C(I, Fin (i + 1) → I)), C(I, Fin (i + 1) → I))).comp ((pathLift _).lift.comp
      ⟨fun e ↦ ⟨(e.1, loopAt i), e.2.trans (loopAt_zero i).symm⟩,
        (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩))

/-- `homotopyMap` lands in the fibre over the zero tuple. -/
theorem homotopyMap_one (i : ℕ) (a : Fin (i + 1) → Fin 2) (e : Fibre i) :
    homotopyMap i a e 1 = fun _ ↦ 0 := by
  funext k
  change (pathLift (Fin (i + 1) → I)).lift _ 1 (reparamAt (a k) 1) k = 0
  rw [reparamAt_one]
  have := DFunLike.congr_fun ((pathLift (Fin (i + 1) → I)).comp_lift
    ⟨(e.1, loopAt i), e.2.trans (loopAt_zero i).symm⟩) 1
  exact (congrFun this k).trans (congrFun (fPath.trans fPath.symm).target 0)

/-- `homotopyMap` commutes with reindexing coordinates along any `ρ : Fin (m+1) → Fin (n+1)`. -/
theorem homotopyMap_reindex {m n : ℕ} (ρ : Fin (m + 1) → Fin (n + 1)) (a : Fin (n + 1) → Fin 2)
    (e : Fibre n) (he : ((⟨fun x ↦ x ∘ ρ, by fun_prop⟩ : C(Fin (n + 1) → I, Fin (m + 1) → I)).comp
      e.1) 1 = fun _ ↦ 0) :
    homotopyMap m (a ∘ ρ) ⟨_, he⟩ = (⟨fun x ↦ x ∘ ρ, by fun_prop⟩ : C(Fin (n + 1) → I,
      Fin (m + 1) → I)).comp (homotopyMap n a e) := by
  refine ContinuousMap.ext fun s ↦ funext fun k ↦ ?_
  change concatFun (Y := Fin (m + 1) → I) _ _ 1 (reparamAt (a (ρ k)) s) k =
    concatFun (Y := Fin (n + 1) → I) _ _ 1 (reparamAt (a (ρ k)) s) (ρ k)
  unfold concatFun
  split_ifs <;> rfl

/-- Concatenations of pointwise equal paths are pointwise equal. -/
theorem trans_congr {x x' y y' z z' : Y} (p : Path x y) (p' : Path x' y') (q : Path y z)
    (q' : Path y' z') (hp : ∀ t, p t = p' t) (hq : ∀ t, q t = q' t) (t : I) :
    (p.trans q) t = (p'.trans q') t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-- At the vertex `1` of `Δ[1]`, `homotopyMap` is the transport `e ↦ λ(e, γ(f · f⁻¹))(1)`, where
`γ` reindexes coordinates along `ρ`. -/
theorem homotopyMap_const_one (i : ℕ) (ρ : Fin (i + 1) → Fin 1)
    (hρ : Continuous fun x : Fin 1 → I ↦ x ∘ ρ) (e : Fibre i) (h : e.1 1 =
      ((fPath.trans fPath.symm).map hρ) 0) :
    homotopyMap i (fun _ ↦ 1) e =
      (pathLift _).lift ⟨(e.1, ((fPath.trans fPath.symm).map hρ).toContinuousMap), h⟩ 1 := by
  refine ContinuousMap.ext fun s ↦ funext fun k ↦ ?_
  change concatFun (Y := Fin (i + 1) → I) _ _ 1 s k = concatFun (Y := Fin (i + 1) → I) _ _ 1 s k
  unfold concatFun
  split_ifs
  · rfl
  · exact congrArg (fun j ↦ (fPath.trans fPath.symm)
      (Set.projIcc 0 1 zero_le_one ((s : ℝ) * (1 + ((1 : I) : ℝ)) - 1)) j) (Subsingleton.elim _ _)

/-- At the vertex `0` of `Δ[1]`, `homotopyMap` is the composite transport
`e ↦ λ(λ(e, γf)(1), γf⁻¹)(1)`, where `γ` reindexes coordinates along `ρ`: Mathlib's associator turns
`e · (f · f⁻¹)` into `(e · f) · f⁻¹`. -/
theorem homotopyMap_const_zero (i : ℕ) (ρ : Fin (i + 1) → Fin 1)
    (hρ : Continuous fun x : Fin 1 → I ↦ x ∘ ρ) (e : Fibre i) (h₁ : e.1 1 = (fPath.map hρ) 0)
    (h₂ : (pathLift _).lift ⟨(e.1, (fPath.map hρ).toContinuousMap), h₁⟩ 1 1 =
      (fPath.symm.map hρ) 0) :
    homotopyMap i (fun _ ↦ 0) e =
      (pathLift _).lift ⟨((pathLift _).lift ⟨(e.1, (fPath.map hρ).toContinuousMap), h₁⟩ 1,
        (fPath.symm.map hρ).toContinuousMap), h₂⟩ 1 := by
  let E : Path (e.1 0) (e.1 1) := ⟨e.1, rfl, rfl⟩
  let F : Path (e.1 1) (fun _ ↦ (1 : I)) := ⟨(fPath.map hρ).toContinuousMap, h₁.symm, rfl⟩
  let G : Path (fun _ : Fin (i + 1) ↦ (1 : I)) (fun _ ↦ 0) := fPath.symm.map hρ
  have hL : ∀ s, loopAt i s = (F.trans G) s := fun s ↦ by
    funext k
    simp only [loopAt, Path.trans_apply, ContinuousMap.coe_mk]
    split_ifs <;> rfl
  have hw₁ : (pathLift _).lift ⟨(e.1, (fPath.map hρ).toContinuousMap), h₁⟩ 1 =
      (E.trans F).toContinuousMap := ContinuousMap.ext fun s ↦ pathLift_one _ _ h₁ s
  refine ContinuousMap.ext fun s ↦ ?_
  have hr := congrArg (fun γ : Path (e.1 0) (fun _ ↦ (0 : I)) ↦ γ s)
    (Path.Homotopy.trans_assoc_reparam E F G)
  simp only [Path.coe_reparam, Function.comp_apply] at hr
  change (pathLift _).lift _ 1 (reparamAt 0 s) = concatFun
    ((pathLift _).lift ⟨(e.1, (fPath.map hρ).toContinuousMap), h₁⟩ 1) G.toContinuousMap 1 s
  rw [pathLift_one, hw₁]
  have key := pathLift_one (E.trans F).toContinuousMap G.toContinuousMap
    ((E.trans F).target.trans G.source.symm) s
  rw [show concatFun (E.trans F).toContinuousMap G.toContinuousMap 1 s = _ from key]
  refine Eq.trans ?_ (Eq.trans hr.symm ?_)
  · exact trans_congr _ E _ (F.trans G) (fun _ ↦ rfl) hL _
  · exact trans_congr _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) _

/-- The constant path at the zero tuple of `I^1`, a point of the fibre over `0`. -/
def constZero : Fibre 0 := ⟨ContinuousMap.const I (fun _ ↦ 0), rfl⟩

/-- The two ends of `homotopyMap` differ: at time `1/2` the end at the vertex `1` of `Δ[1]` is
still at `0`, while the end at the vertex `0` has reached `1`. -/
theorem homotopyMap_zero_ne_one :
    homotopyMap 0 (fun _ ↦ 0) constZero ≠ homotopyMap 0 (fun _ ↦ 1) constZero := by
  intro h
  have h' := congrArg Subtype.val
    (congrFun (DFunLike.congr_fun h ⟨1 / 2, by norm_num, by norm_num⟩) 0)
  have hφ : reparamAt 0 ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨3 / 4, by norm_num, by norm_num⟩ :=
    Subtype.ext (by norm_num [reparamAt, Path.Homotopy.transAssocReparamAux])
  change (concatFun (Y := Fin 1 → I) constZero.1 (loopAt 0) 1
      (reparamAt 0 ⟨1 / 2, by norm_num, by norm_num⟩) 0 : ℝ) =
    concatFun (Y := Fin 1 → I) constZero.1 (loopAt 0) 1 ⟨1 / 2, by norm_num, by norm_num⟩ 0 at h'
  rw [hφ] at h'
  have h₁ : ¬ ((3 / 4 : ℝ) * (1 + ((1 : I) : ℝ)) ≤ 1) := by norm_num
  have h₂ : (1 / 2 : ℝ) * (1 + ((1 : I) : ℝ)) ≤ 1 := by norm_num
  have h₃ : Set.projIcc (0 : ℝ) 1 zero_le_one (3 / 4 * (1 + ((1 : I) : ℝ)) - 1) =
      (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
    Subtype.ext (by norm_num [Set.projIcc])
  simp only [concatFun, h₁, h₂, if_true, if_false, h₃] at h'
  change (((fPath.trans fPath.symm) (⟨1 / 2, by norm_num, by norm_num⟩ : I) 0 : I) : ℝ) =
    ((0 : I) : ℝ) at h'
  rw [Path.trans_apply, dif_pos (by norm_num)] at h'
  change (2 : ℝ) * (1 / 2) = ((0 : I) : ℝ) at h'
  norm_num at h'

/-- The path in `I^{i+1}` from `e 1` whose coordinate `k` at time `s` is `e(1)_k + 2s` clamped to
`[0, 1]`: from a tuple of `0`s and `1`s it runs each coordinate at `0` up to `1` by time `1/2`
and keeps each coordinate at `1` fixed. -/
noncomputable def stepPath (i : ℕ) : C(C(I, Fin (i + 1) → I), C(I, Fin (i + 1) → I)) :=
  ContinuousMap.curry ⟨fun ws k ↦ Set.projIcc 0 1 zero_le_one ((ws.1 1 k : ℝ) + 2 * ws.2),
    continuous_pi fun k ↦ (continuous_projIcc (h := zero_le_one)).comp
      ((continuous_subtype_val.comp ((continuous_apply k).comp
        ((continuous_eval_const 1).comp continuous_fst))).add
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))⟩

/-- `stepPath i e` starts at `e 1`. -/
theorem stepPath_zero (i : ℕ) (e : C(I, Fin (i + 1) → I)) : stepPath i e 0 = e 1 :=
  funext fun k ↦ by
    change Set.projIcc 0 1 zero_le_one ((e 1 k : ℝ) + 2 * ((0 : I) : ℝ)) = e 1 k
    rw [Set.Icc.coe_zero, mul_zero, add_zero, Set.projIcc_val]

/-- `stepPath i e` ends at the tuple of `1`s. -/
theorem stepPath_one (i : ℕ) (e : C(I, Fin (i + 1) → I)) : stepPath i e 1 = fun _ ↦ 1 :=
  funext fun k ↦ by
    change Set.projIcc 0 1 zero_le_one ((e 1 k : ℝ) + 2 * ((1 : I) : ℝ)) = 1
    rw [Set.Icc.coe_one]
    exact Set.projIcc_of_right_le _ (by linarith [(e 1 k).2.1])

/-- The component at the `i`-simplex `a` of `Δ[1]` of a homotopy (ours, not May's): transport
`e ↦ λ(e, stepPath i e)(1)`, then coordinate `k` reparametrised by Mathlib's associator
`transAssocReparamAux` if `a k = 0`. -/
noncomputable def stepHomotopyMap (i : ℕ) (a : Fin (i + 1) → Fin 2) :
    C(C(I, Fin (i + 1) → I), C(I, Fin (i + 1) → I)) :=
  (coordReparam a).comp ((⟨fun w ↦ w 1, continuous_eval_const 1⟩ :
    C(C(I, C(I, Fin (i + 1) → I)), C(I, Fin (i + 1) → I))).comp ((pathLift _).lift.comp
      ⟨fun e ↦ ⟨(e, stepPath i e), (stepPath_zero i e).symm⟩,
        (continuous_id.prodMk (stepPath i).continuous).subtype_mk _⟩))

/-- `stepHomotopyMap` ends at the tuple of `1`s. -/
theorem stepHomotopyMap_one (i : ℕ) (a : Fin (i + 1) → Fin 2) (e : C(I, Fin (i + 1) → I)) :
    stepHomotopyMap i a e 1 = fun _ ↦ 1 := by
  funext k
  change (pathLift (Fin (i + 1) → I)).lift _ 1 (reparamAt (a k) 1) k = 1
  rw [reparamAt_one]
  have := DFunLike.congr_fun ((pathLift (Fin (i + 1) → I)).comp_lift
    ⟨(e, stepPath i e), (stepPath_zero i e).symm⟩) 1
  exact (congrFun this k).trans (congrFun (stepPath_one i e) k)

/-- `stepHomotopyMap` commutes with reindexing coordinates along any
`ρ : Fin (m+1) → Fin (n+1)`. -/
theorem stepHomotopyMap_reindex {m n : ℕ} (ρ : Fin (m + 1) → Fin (n + 1))
    (a : Fin (n + 1) → Fin 2) (e : C(I, Fin (n + 1) → I)) :
    stepHomotopyMap m (a ∘ ρ)
        ((⟨fun x ↦ x ∘ ρ, by fun_prop⟩ : C(Fin (n + 1) → I, Fin (m + 1) → I)).comp e) =
      (⟨fun x ↦ x ∘ ρ, by fun_prop⟩ : C(Fin (n + 1) → I, Fin (m + 1) → I)).comp
        (stepHomotopyMap n a e) := by
  refine ContinuousMap.ext fun s ↦ funext fun k ↦ ?_
  change concatFun (Y := Fin (m + 1) → I) _ _ 1 (reparamAt (a (ρ k)) s) k =
    concatFun (Y := Fin (n + 1) → I) _ _ 1 (reparamAt (a (ρ k)) s) (ρ k)
  unfold concatFun
  split_ifs <;> rfl

/-- The two ends of `stepHomotopyMap` differ at the constant path at `0` of `I^1`: at time `1/2`
the end at the vertex `1` of `Δ[1]` is still at `0`, while the end at the vertex `0` has
reached `1`. -/
theorem stepHomotopyMap_zero_ne_one :
    stepHomotopyMap 0 (fun _ ↦ 0) constZero.1 ≠ stepHomotopyMap 0 (fun _ ↦ 1) constZero.1 := by
  intro h
  have h' := congrArg Subtype.val
    (congrFun (DFunLike.congr_fun h ⟨1 / 2, by norm_num, by norm_num⟩) 0)
  have hφ : reparamAt 0 ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨3 / 4, by norm_num, by norm_num⟩ :=
    Subtype.ext (by norm_num [reparamAt, Path.Homotopy.transAssocReparamAux])
  change (concatFun (Y := Fin 1 → I) constZero.1 (stepPath 0 constZero.1) 1
      (reparamAt 0 ⟨1 / 2, by norm_num, by norm_num⟩) 0 : ℝ) =
    concatFun (Y := Fin 1 → I) constZero.1 (stepPath 0 constZero.1) 1
      ⟨1 / 2, by norm_num, by norm_num⟩ 0 at h'
  rw [hφ] at h'
  have h₁ : ¬ ((3 / 4 : ℝ) * (1 + ((1 : I) : ℝ)) ≤ 1) := by norm_num
  have h₂ : (1 / 2 : ℝ) * (1 + ((1 : I) : ℝ)) ≤ 1 := by norm_num
  have h₃ : Set.projIcc (0 : ℝ) 1 zero_le_one (3 / 4 * (1 + ((1 : I) : ℝ)) - 1) =
      (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
    Subtype.ext (by norm_num [Set.projIcc])
  simp only [concatFun, h₁, h₂, if_true, if_false, h₃] at h'
  change ((Set.projIcc 0 1 zero_le_one (((0 : I) : ℝ) + 2 * (1 / 2 : ℝ)) : Set.Icc (0 : ℝ) 1) :
    ℝ) = ((0 : I) : ℝ) at h'
  rw [Set.Icc.coe_zero, Set.projIcc_of_right_le _ (by norm_num)] at h'
  norm_num at h'

/-- The path `t ↦ (t, 1)` in `I^2`, from `(0, 1)` to `(1, 1)`. -/
def edgePath : Path (![0, 1] : Fin 2 → I) (fun _ ↦ 1) where
  toFun t := ![t, 1]
  continuous_toFun := continuous_pi fun k ↦ by
    fin_cases k
    · exact continuous_id
    · exact continuous_const
  source' := funext fun k ↦ by fin_cases k <;> rfl
  target' := funext fun k ↦ by fin_cases k <;> rfl

/-- On a path `e` ending at `(0, 1) ∘ ρ`, `stepPath i e` is the path `edgePath` followed by the
constant path at `(1, 1)`, both with coordinates reindexed along `ρ`. -/
theorem stepPath_apply_eq (i : ℕ) (e : C(I, Fin (i + 1) → I)) (ρ : Fin (i + 1) → Fin 2)
    (hρ : Continuous fun x : Fin 2 → I ↦ x ∘ ρ) (h : e 1 = (![0, 1] : Fin 2 → I) ∘ ρ) (s : I) :
    stepPath i e s = ((edgePath.trans (Path.refl _)).map hρ) s := by
  funext k
  have hk : e 1 k = (![0, 1] : Fin 2 → I) (ρ k) := congrFun h k
  change Set.projIcc 0 1 zero_le_one ((e 1 k : ℝ) + 2 * s) =
    (edgePath.trans (Path.refl _)) s (ρ k)
  rw [Path.trans_apply, hk]
  generalize ρ k = j
  split_ifs with hs
  · fin_cases j
    · apply Subtype.ext
      change ((Set.projIcc 0 1 zero_le_one (((0 : I) : ℝ) + 2 * s) : Set.Icc (0 : ℝ) 1) : ℝ) =
        2 * (s : ℝ)
      rw [Set.Icc.coe_zero, zero_add, Set.projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith⟩]
    · change Set.projIcc 0 1 zero_le_one (((1 : I) : ℝ) + 2 * s) = 1
      rw [Set.Icc.coe_one]
      exact Set.projIcc_of_right_le _ (by linarith [s.2.1])
  · change Set.projIcc 0 1 zero_le_one (((![0, 1] : Fin 2 → I) j : ℝ) + 2 * s) = 1
    exact Set.projIcc_of_right_le _ (by linarith [((![0, 1] : Fin 2 → I) j).2.1, not_le.mp hs])

/-- At the vertex `1` of `Δ[1]`, `stepHomotopyMap` is the transport
`e ↦ λ(e, γ(edgePath · 1))(1)`, where `γ` reindexes coordinates along `ρ`. -/
theorem stepHomotopyMap_const_one (i : ℕ) (ρ : Fin (i + 1) → Fin 2)
    (hρ : Continuous fun x : Fin 2 → I ↦ x ∘ ρ) (e : C(I, Fin (i + 1) → I))
    (h : e 1 = ((edgePath.trans (Path.refl _)).map hρ) 0) :
    stepHomotopyMap i (fun _ ↦ 1) e =
      (pathLift _).lift ⟨(e, ((edgePath.trans (Path.refl _)).map hρ).toContinuousMap), h⟩ 1 := by
  have hS : stepPath i e = ((edgePath.trans (Path.refl _)).map hρ).toContinuousMap :=
    ContinuousMap.ext (stepPath_apply_eq i e ρ hρ
      (h.trans ((edgePath.trans (Path.refl _)).map hρ).source))
  refine ContinuousMap.ext fun s ↦ funext fun k ↦ ?_
  change concatFun (Y := Fin (i + 1) → I) e (stepPath i e) 1 s k =
    concatFun (Y := Fin (i + 1) → I) e _ 1 s k
  rw [hS]

/-- At the vertex `0` of `Δ[1]`, `stepHomotopyMap` is the composite transport
`e ↦ λ(λ(e, γ edgePath)(1), γ 1)(1)`, where `γ` reindexes coordinates along `ρ`: Mathlib's
associator turns `e · (edgePath · 1)` into `(e · edgePath) · 1`. -/
theorem stepHomotopyMap_const_zero (i : ℕ) (ρ : Fin (i + 1) → Fin 2)
    (hρ : Continuous fun x : Fin 2 → I ↦ x ∘ ρ) (e : C(I, Fin (i + 1) → I))
    (h₁ : e 1 = (edgePath.map hρ) 0)
    (h₂ : (pathLift _).lift ⟨(e, (edgePath.map hρ).toContinuousMap), h₁⟩ 1 1 =
      ((Path.refl (fun _ : Fin 2 ↦ (1 : I))).map hρ) 0) :
    stepHomotopyMap i (fun _ ↦ 0) e =
      (pathLift _).lift ⟨((pathLift _).lift ⟨(e, (edgePath.map hρ).toContinuousMap), h₁⟩ 1,
        ((Path.refl (fun _ : Fin 2 ↦ (1 : I))).map hρ).toContinuousMap), h₂⟩ 1 := by
  let E : Path (e 0) (e 1) := ⟨e, rfl, rfl⟩
  let F : Path (e 1) (fun _ ↦ (1 : I)) := ⟨(edgePath.map hρ).toContinuousMap, h₁.symm,
    (edgePath.map hρ).target⟩
  let G : Path (fun _ : Fin (i + 1) ↦ (1 : I)) (fun _ ↦ 1) :=
    (Path.refl (fun _ : Fin 2 ↦ (1 : I))).map hρ
  have hL : ∀ s, stepPath i e s = (F.trans G) s := fun s ↦ by
    rw [stepPath_apply_eq i e ρ hρ (h₁.trans (edgePath.map hρ).source) s, Path.map_trans]
    exact trans_congr _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) s
  have hw₁ : (pathLift _).lift ⟨(e, (edgePath.map hρ).toContinuousMap), h₁⟩ 1 =
      (E.trans F).toContinuousMap := ContinuousMap.ext fun s ↦ pathLift_one _ _ h₁ s
  refine ContinuousMap.ext fun s ↦ ?_
  have hr := congrArg (fun γ : Path (e 0) (fun _ ↦ (1 : I)) ↦ γ s)
    (Path.Homotopy.trans_assoc_reparam E F G)
  simp only [Path.coe_reparam, Function.comp_apply] at hr
  change (pathLift _).lift _ 1 (reparamAt 0 s) = concatFun
    ((pathLift _).lift ⟨(e, (edgePath.map hρ).toContinuousMap), h₁⟩ 1) G.toContinuousMap 1 s
  rw [pathLift_one, hw₁]
  have key := pathLift_one (E.trans F).toContinuousMap G.toContinuousMap
    ((E.trans F).target.trans G.source.symm) s
  rw [show concatFun (E.trans F).toContinuousMap G.toContinuousMap 1 s = _ from key]
  refine Eq.trans ?_ (Eq.trans hr.symm ?_)
  · exact trans_congr _ E _ (F.trans G) (fun _ ↦ rfl) hL _
  · exact trans_congr _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) _

end Canon.Models.PathLifting
