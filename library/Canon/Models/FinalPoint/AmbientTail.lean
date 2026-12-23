import Canon.Models.FinalPoint.HomSpaceFull

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory MonoidalClosed

noncomputable section

namespace SSet

open SSet

/-- The ambient `S^{Δ¹}`. -/
abbrev Arr : SSet.{u + 1} := (ihom Δ[1]).obj Spc.{u}

/-- The map `Δⁿ ⟶ (S^{Δ¹})^{Δ¹}` of an `n`-simplex of `Map_{S^{Δ¹}}(x, y)`. -/
abbrev curry2 {x y : Arr.{u} _⦋0⦌} {n : ℕ} (c : (homSpace Arr.{u} x y) _⦋n⦌) :
    Δ[n] ⟶ (ihom Δ[1]).obj Arr.{u} :=
  yonedaEquiv.symm c ≫ homFst Arr.{u} x y

/-- The value in `S` of the twice uncurried map of `c` at a simplex `q = (s, (t, e))`. -/
def V {x y : Arr.{u} _⦋0⦌} {n : ℕ} (c : (homSpace Arr.{u} x y) _⦋n⦌) {m : ℕ}
    (q : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}) _⦋m⦌) : Spc.{u} _⦋m⦌ :=
  (uncurry (uncurry (curry2 c))).app _ q

/-- P1 one dimension up: a simplex of `Map_{S^{Δ¹}}(x, y)` is determined by its values `V`. -/
theorem homSpaceSimplexExt2 {x y : Arr.{u} _⦋0⦌} {n : ℕ} (a b : (homSpace Arr.{u} x y) _⦋n⦌)
    (h : ∀ (m : ℕ) (q : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}) _⦋m⦌), V a q = V b q) : a = b := by
  apply yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  apply uncurry_injective
  ext ⟨k⟩ q
  induction k using SimplexCategory.rec with
  | _ m => exact h m q

/-- `V` is natural in the simplex `q`. -/
theorem V_map {x y : Arr.{u} _⦋0⦌} {n : ℕ} (c : (homSpace Arr.{u} x y) _⦋n⦌) {m m' : ℕ}
    (f : ⦋m'⦌ ⟶ ⦋m⦌) (q : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}) _⦋m⦌) :
    V c ((Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}).map f.op q) = Spc.{u}.map f.op (V c q) :=
  congrArg (fun φ => φ q) ((uncurry (uncurry (curry2 c))).naturality f.op)

/-- `V c q` is the evaluation at `q.1` of the once uncurried map at `q.2`. -/
theorem V_eq {x y : Arr.{u} _⦋0⦌} {n : ℕ} (c : (homSpace Arr.{u} x y) _⦋n⦌) {m : ℕ}
    (q : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}) _⦋m⦌) :
    V c q = ((ihom.ev Δ[1]).app Spc.{u}).app _ (q.1, (uncurry (curry2 c)).app _ q.2) := by
  unfold V
  rw [uncurry_eq]
  rfl

/-- An uncurried map at a simplex `(s, e)` with `s` constant at `i` is the evaluation at `i`. -/
theorem uncurry_of_const {Y : SSet.{u + 1}} {n : ℕ} (g : Δ[n] ⟶ (ihom Δ[1]).obj Y) {m : ℕ}
    (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) (i : Fin 2) (hq : ∀ j, sVal q j = i) :
    (uncurry g).app _ q = (evalAt Y (stdSimplex.obj₀Equiv.symm i)).app _ (g.app _ q.2) := by
  have h1 : q.1 = (const (stdSimplex.obj₀Equiv.symm i) : Δ[n] ⟶ Δ[1]).app _ q.2 :=
    DFunLike.ext (F := Δ[1] _⦋m⦌) _ _ fun j => hq j
  rw [uncurry_eq]
  change ((ihom.ev Δ[1]).app Y).app _ ((Δ[1] ◁ g).app _ q) =
    ((ihom.ev Δ[1]).app Y).app _ ((lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)).app _
      (g.app _ q.2))
  congr 1
  exact Prod.ext h1 rfl

/-- An element of `Fin 2` other than `1` is `0`. -/
theorem fin_two_eq_zero_of_ne_one (a : Fin 2) (h : a ≠ 1) : a = 0 :=
  match a, h with
  | 0, _ => rfl
  | 1, h => (h rfl).elim

variable {x : Arr.{u} _⦋0⦌} {n : ℕ}

/-- P2 one dimension up, the head: where `t ≡ 0`, the once uncurried map is `x`, degenerated. -/
theorem V_head (c : (homSpace Arr.{u} x idPt.{u}) _⦋n⦌) {m : ℕ}
    (z : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) (hz : ∀ j, sVal z j = 0) :
    (uncurry (curry2 c)).app _ z = (const x : Δ[n] ⟶ Arr.{u}).app _ z.2 := by
  rw [uncurry_of_const _ z 0 hz]
  have e : curry2 c ≫ evalAt Arr.{u} (stdSimplex.obj₀Equiv.symm 0) = const x := by
    rw [Category.assoc, homFst_evalAt_zero, comp_const]
  exact congrArg (fun φ => φ.app _ z.2) e

/-- The value of `V c` at a vertex `(s, (1, e))` is `Δ⁰`. -/
theorem V_vertex (c : (homSpace Arr.{u} x idPt.{u}) _⦋n⦌)
    (z : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}) _⦋0⦌) (hz : stdSimplex.obj₀Equiv z.2.1 = 1) :
    V c z = pt.{u} := by
  obtain ⟨s, t, e⟩ := z
  obtain rfl : t = stdSimplex.obj₀Equiv.symm 1 := by
    rw [← hz]
    exact (stdSimplex.obj₀Equiv.symm_apply_apply t).symm
  have e1 : curry2 c ≫ evalAt Arr.{u} (stdSimplex.obj₀Equiv.symm 1) = const idPt.{u} := by
    rw [Category.assoc, homFst_evalAt_one, comp_const]
  refine (uncurry_app_vertex (uncurry (curry2 c)) s _).trans ?_
  refine (congrArg ((evalAt Spc.{u} s).app _) (uncurry_app_vertex (curry2 c) _ e)).trans ?_
  change (evalAt Spc.{u} s).app _ ((curry2 c ≫ evalAt Arr.{u} _).app _ e) = pt.{u}
  rw [e1, FinalPoint.const_app_zero, evalAt_idPt]

/-- P2 one dimension up, the tail: where `t = 1`, the object of `V c q` is `Δ⁰`. -/
theorem V_tail_obj (c : (homSpace Arr.{u} x idPt.{u}) _⦋n⦌) {m : ℕ}
    (q : (Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}) _⦋m⦌) (j : Fin (m + 1)) (hj : sVal q.2 j = 1) :
    (V c q).obj ⟨⟨j⟩⟩ = ptK.{u} := by
  have e := V_map c (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) q
  rw [V_vertex c ((Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}).map
    (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op q) hj] at e
  exact (congrArg (fun A => A.obj ⟨⟨0⟩⟩) e).symm

/-- A3's core: `Map_{S^{Δ¹}}(x, id_{Δ⁰})` has at most one simplex in each degree, for every `x`. -/
theorem ambientSubsingleton (x : Arr.{u} _⦋0⦌) (n : ℕ) :
    Subsingleton ((homSpace Arr.{u} x idPt.{u}) _⦋n⦌) :=
  ⟨fun a b => homSpaceSimplexExt2 a b fun m q => by
    obtain ⟨k, hk, hs⟩ := sVal_tail q.2
    refine tailExt m k hk _ _ (fun j hj => ⟨V_tail_obj a q j ((hs j).2 hj),
      V_tail_obj b q j ((hs j).2 hj)⟩) fun k' h hk' => ?_
    have hz : ∀ j, sVal ((Δ[1] ⊗ (Δ[1] ⊗ Δ[n]) : SSet.{u + 1}).map (initSeg h).op q).2 j = 0 :=
      fun j => fin_two_eq_zero_of_ne_one _ fun h1 => by
        have := (hs (Fin.castLE (Nat.succ_le_succ h) j)).1 h1
        have hj := j.isLt
        simp only [Fin.val_castLE] at this
        omega
    rw [← V_map, ← V_map, V_eq, V_eq, V_head a _ hz, V_head b _ hz]⟩

end SSet
