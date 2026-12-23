/-
The simplicial monoid of embeddings of the unit interval is contractible.
-/
import Canon.StatementNotions.OneBall
import Canon.StatementNotions.SimplicialMonoidChains
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The embeddings of the unit interval are contractible

Every increasing embedding `f` of the unit interval in itself is joined to the identity by the
embeddings that send `x` to the point nearest to `f x` at distance at most `t` from `x`.

## Main definitions

* `PLBlob.embeddingsContraction T`: the simplicial monoid of embeddings that fix the points of `T`
  contracts to its unit.
-/

open CategoryTheory Set Simplicial
open StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace PLBlob

/-- A continuous map that agrees at every point with one of two piecewise-linear maps is piecewise
linear. -/
theorem IsPL.of_eq_or {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {P : Set V} {Q R S : Set W} {f : P → Q} {g : P → R} {h : P → S}
    (hf : IsPL f) (hg : IsPL g) (hc : Continuous h)
    (H : ∀ x, (h x : W) = f x ∨ (h x : W) = g x) : IsPL h := by
  classical
  refine isPL_iff.2 ⟨hc, fun x => ?_⟩
  obtain ⟨u, hu, A, hA⟩ := (isPL_iff.1 hf).2 x
  obtain ⟨v, hv, B, hB⟩ := (isPL_iff.1 hg).2 x
  refine ⟨u ∩ v, Filter.inter_mem hu hv, A ∪ B, fun y hy => ?_⟩
  obtain h | h := H y
  · obtain ⟨a, ha, h'⟩ := hA y hy.1
    exact ⟨a, Finset.mem_union_left B ha, h.trans h'⟩
  · obtain ⟨b, hb, h'⟩ := hB y hy.2
    exact ⟨b, Finset.mem_union_right A hb, h.trans h'⟩

section Clamp

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {P : Set U} {T : Set (Icc (0 : ℝ) 1)}

/-- The maps that send `x` to the point nearest to `F p x` at distance at most `t p` from `x`. -/
def clamp (t : P → Icc (0 : ℝ) 1) (F : P → Function.End (Icc (0 : ℝ) 1)) (p : P) :
    Function.End (Icc (0 : ℝ) 1) := fun x =>
  ⟨max (x - t p) (min (F p x) (x + t p)),
    le_max_of_le_right (le_min (F p x).2.1 (add_nonneg x.2.1 (t p).2.1)),
    max_le ((sub_le_self _ (t p).2.1).trans x.2.2) ((min_le_left _ _).trans (F p x).2.2)⟩

theorem clamp_mem {t : P → Icc (0 : ℝ) 1} (ht : IsPL t) {F : P → Function.End (Icc (0 : ℝ) 1)}
    (hF : F ∈ embeddingFamilies P T) : clamp t F ∈ embeddingFamilies P T := by
  refine ⟨?_, fun p x y hxy => ?_, fun p x hx => Subtype.ext ?_⟩
  · have hx : IsPL fun z : (P ×ˢ Icc (0 : ℝ) 1 : Set (U × ℝ)) => (⟨z.1.2, z.2.2⟩ : Icc (0 : ℝ) 1) :=
      isPL_prod_snd
    have ht' : IsPL fun z : (P ×ˢ Icc (0 : ℝ) 1 : Set (U × ℝ)) => t ⟨z.1.1, z.2.1⟩ :=
      ht.comp isPL_prod_fst
    have hadd : IsPL fun z : (P ×ˢ Icc (0 : ℝ) 1 : Set (U × ℝ)) =>
        (⟨z.1.2 + t ⟨z.1.1, z.2.1⟩, mem_univ _⟩ : (univ : Set ℝ)) :=
      (isPL_of_affine (P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Q := univ)
        (f := fun z => ⟨z.1.1 + z.1.2, mem_univ _⟩) (by fun_prop)
        (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap fun _ => rfl).comp (hx.prodMk ht')
    have hsub : IsPL fun z : (P ×ˢ Icc (0 : ℝ) 1 : Set (U × ℝ)) =>
        (⟨z.1.2 - t ⟨z.1.1, z.2.1⟩, mem_univ _⟩ : (univ : Set ℝ)) :=
      (isPL_of_affine (P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Q := univ)
        (f := fun z => ⟨z.1.1 - z.1.2, mem_univ _⟩) (by fun_prop)
        (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap fun _ => rfl).comp (hx.prodMk ht')
    have hmin : IsPL fun z : (P ×ˢ Icc (0 : ℝ) 1 : Set (U × ℝ)) =>
        (⟨min (F ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩ : ℝ) (z.1.2 + t ⟨z.1.1, z.2.1⟩), mem_univ _⟩ :
          (univ : Set ℝ)) :=
      .of_eq_or hF.1 hadd ((hF.1.continuous.subtype_val.min
        hadd.continuous.subtype_val).subtype_mk _) fun _ => min_choice _ _
    exact .of_eq_or hsub hmin ((hsub.continuous.subtype_val.max
      hmin.continuous.subtype_val).subtype_mk _) fun _ => max_choice _ _
  · exact max_lt_max (sub_lt_sub_right (Subtype.coe_lt_coe.2 hxy) _) (min_lt_min (hF.2.1 p hxy)
      (add_lt_add_left (Subtype.coe_lt_coe.2 hxy) _))
  · change max ((x : ℝ) - t p) (min (F p x : ℝ) (x + t p)) = x
    rw [hF.2.2 p x hx, min_eq_left (le_add_of_nonneg_right (t p).2.1),
      max_eq_right (sub_le_self _ (t p).2.1)]

end Clamp

section Homotopy

/-- The map from the standard simplex to the unit interval given by a simplex of `Δ[1]`. -/
def height {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{w}).obj n)
    (p : stdSimplex ℝ (Fin (n.unop.len + 1))) : Icc (0 : ℝ) 1 :=
  ⟨stdSimplex.map (SSet.stdSimplex.objEquiv s).toOrderHom p 1, stdSimplex.zero_le _ _,
    stdSimplex.le_one _ _⟩

theorem isPL_height {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{w}).obj n) : IsPL (height s) :=
  (isPL_of_affine (P := stdSimplex ℝ (Fin 2)) (Q := Icc (0 : ℝ) 1)
    (f := fun q => ⟨q 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩)
    (((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).subtype_mk _)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).toAffineMap fun _ => rfl).comp
      (isPL_stdSimplex_map _)

theorem height_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (s : (Δ[1] : SSet.{w}).obj m)
    (p : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    height ((Δ[1] : SSet.{w}).map θ s) p = height s (stdSimplex.map θ.unop.toOrderHom p) :=
  Subtype.ext (congrFun (congrArg Subtype.val (stdSimplex.map_comp_apply θ.unop.toOrderHom
    (SSet.stdSimplex.objEquiv s).toOrderHom p)) 1).symm

theorem height_const {n : SimplexCategoryᵒᵖ} (i : Fin 2)
    (p : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (height ((Δ[1] : SSet.{w}).map (n.unop.const ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm i)) p : ℝ) = Pi.single (M := fun _ => ℝ) i 1 1 := by
  rw [height_map, Subsingleton.elim (stdSimplex.map _ p) (stdSimplex.vertex (0 : Fin 1))]
  exact congrArg (fun q : stdSimplex ℝ (Fin 2) => q 1) (stdSimplex.map_vertex _ (0 : Fin 1))

variable (T : Set (Icc (0 : ℝ) 1))

/-- The simplicial monoid of embeddings of the unit interval that fix the points of `T` contracts to
its unit. -/
def embeddingsContraction :
    SSet.Homotopy (SSet.const (ULift.up 1)) (𝟙 (simplices.{0, w}.obj (embeddings T))) where
  h :=
    { app n := TypeCat.ofHom fun x => ULift.up ⟨clamp (height x.2) x.1.down.1,
        clamp_mem (isPL_height x.2) x.1.down.2⟩
      naturality m n θ := by
        ext x
        refine ULift.ext _ _ (Subtype.ext (funext fun p => funext fun y => Subtype.ext ?_))
        exact congrArg (fun t : ℝ => max (y - t) (min _ (y + t)))
          (congrArg Subtype.val (height_map θ x.2 p)) }
  h₀ := by
    ext n x
    refine ULift.ext _ _ (Subtype.ext (funext fun p => funext fun y => Subtype.ext ?_))
    refine (congrArg (fun t : ℝ => max (y - t) (min (x.down.1 p y : ℝ) (y + t)))
      (height_const 0 p)).trans ?_
    rw [Pi.single_eq_of_ne one_ne_zero, sub_zero, add_zero, max_eq_left (min_le_right _ _)]
    rfl
  h₁ := by
    ext n x
    refine ULift.ext _ _ (Subtype.ext (funext fun p => funext fun y => Subtype.ext ?_))
    refine (congrArg (fun t : ℝ => max (y - t) (min (x.down.1 p y : ℝ) (y + t)))
      (height_const 1 p)).trans ?_
    have := (x.down.1 p y).2
    rw [Pi.single_eq_same, min_eq_left (this.2.trans (le_add_of_nonneg_left y.2.1)),
      max_eq_right ((sub_nonpos.2 y.2.2).trans this.1)]
    rfl
  rel := by
    ext n x
    exact x.1.2.elim

end Homotopy

end PLBlob

end
