import Canon.Lemmas.Supplements.CobordismAction.CubicPlanes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.ChainUnits
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SnakeSlabs

/-!
# A disc and a saddle that cancel

The surfaces over a cubic function, times a line, are cells in the plane of the first two directions
of framed bordisms.  Four cuts around the minimum and the maximum of the function give a
configuration of two slabs that cancel.

## Main definitions

* `Supplements.CubicPlane.cell`, `Supplements.CubicPlane.point`: the cells.
* `Supplements.CubicPlane.path`: the edge of cells when the coefficients move.

## Main results

* `Supplements.FlatTuple.IsIdle.first`, `Supplements.FlatTuple.IsIdle.second`: flat bordisms
  that idle.
* `Supplements.CubicPlane.isConfiguration`: the slabs that cancel.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord HigherFusion
open CobordismSingularities
open SimplexCategory (δ)
open scoped ContDiff

noncomputable section

namespace Supplements

variable {q : SimplexCategory} {a : ℕ}

/-- The numbers of intervals of a cell. -/
abbrev labelLength (q : SimplexCategory) (m n : ℕ) : Fin 3 → ℕ := fun i =>
  ((FusionFieldTheory.appendIndex (n := 2) q).obj ((cellIndexFunctor 1 2).obj (⦋m⦌, ⦋n⦌)) i).len

/-- Flat bordisms whose last two times are independent everywhere are idle in the second
direction. -/
theorem FlatTuple.IsIdle.second {J : Cell} {r : ℕ} {X : FlatTuple J 1 (labelLength q a 1) 0 r}
    (hX : X.IsIdle 1) :
    CobordismSingularities.IsIdle (labelPlane q (PBordFrGamma 3 3) _⦋a⦌) X.framed := by
  let Y := labelPlane q (PBordFrGamma 3 3) _⦋a⦌
  let t : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  obtain ⟨p, hp₀, hp₁⟩ := X.exists_edge (fun i => ((FusionFieldTheory.appendIndex (n := 2) q).map
    ((cellIndexFunctor 1 2).map ((𝟙 ⦋a⦌, t) : (⦋a⦌, ⦋1⦌) ⟶ (⦋a⦌, ⦋1⦌))) i).toOrderHom)
    fun i => match i with
      | 0 => .inl rfl
      | 1 => .inr hX
      | 2 => .inl rfl
  refine ⟨(Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (.op ⦋0⦌) X.framed, ?_⟩
  have h := π₀_mk_eq_of_path
    (P := .op ((FusionFieldTheory.appendIndex (n := 2) q).obj ((cellIndexFunctor 1 2).obj
      (⦋a⦌, ⦋1⦌)))) p
  rw [hp₀, hp₁] at h
  exact h.trans (congrArg SSet.π₀.mk (congrArg (fun f => f.app (.op ⦋0⦌) X.framed)
    (Y.map_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SimplexCategory.σ (0 : Fin 1)).op)))

/-- Flat bordisms whose times are independent everywhere are idle in the first direction. -/
theorem FlatTuple.IsIdle.first {J : Cell} {r : ℕ} {X : FlatTuple J 1 (labelLength q 1 0) 0 r}
    (hX : X.IsIdle 0) : CobordismSingularities.IsIdle
      (labelPlane q (PBordFrGamma 3 3) ⋙ (evaluation _ _).obj (.op ⦋0⦌)) X.framed := by
  let Y := labelPlane q (PBordFrGamma 3 3) ⋙ (evaluation _ _).obj (.op ⦋0⦌)
  let t : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  obtain ⟨p, hp₀, hp₁⟩ := X.exists_edge (fun i => ((FusionFieldTheory.appendIndex (n := 2) q).map
    ((cellIndexFunctor 1 2).map ((t, 𝟙 ⦋0⦌) : (⦋1⦌, ⦋0⦌) ⟶ (⦋1⦌, ⦋0⦌))) i).toOrderHom)
    fun i => match i with
      | 0 => .inr hX
      | 1 => .inl rfl
      | 2 => .inl rfl
  refine ⟨(Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (.op ⦋0⦌) X.framed, ?_⟩
  have h := π₀_mk_eq_of_path
    (P := .op ((FusionFieldTheory.appendIndex (n := 2) q).obj ((cellIndexFunctor 1 2).obj
      (⦋1⦌, ⦋0⦌)))) p
  rw [hp₀, hp₁] at h
  exact h.trans (congrArg SSet.π₀.mk (congrArg (fun f => f.app (.op ⦋0⦌) X.framed)
    (Y.map_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SimplexCategory.σ (0 : Fin 1)).op)))

namespace CubicPlane

variable {k l l' m n m' n' : ℕ} {α : Fin (m + 1) →o Fin 5} {β : Fin (n + 1) →o Fin 3}
  {γ : Fin (q.len + 1) →o Fin (k + 1)}

/-- Selected cuts of all directions. -/
def selection (α : Fin (m + 1) →o Fin 5) (β : Fin (n + 1) →o Fin 3)
    (γ : Fin (q.len + 1) →o Fin (k + 1)) (i : Fin 3) :
    Fin (labelLength q m n i + 1) →o Fin (length k i + 1) :=
  match i with
  | 0 => α
  | 1 => β
  | 2 => γ

section Cell

variable {c b : (Fin (l + 1) → ℝ) → ℝ} (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ b)
  (h : ∀ s, IsSelection (c s) (b s) α β)

/-- The surfaces as cells. -/
def cell (γ : Fin (q.len + 1) →o Fin (k + 1)) :
    ((labelPlane q (PBordFrGamma 3 3) _⦋m⦌) _⦋n⦌) _⦋l⦌ :=
  plane (k := labelLength q m n) (g := selection α β γ) hc hb h

/-- The faces of the first direction. -/
theorem cell_first (f : ⦋m'⦌ ⟶ ⦋m⦌) {α' : Fin (m' + 1) →o Fin 5}
    (h' : ∀ s, IsSelection (c s) (b s) α' β) (e : ∀ j, α (f.toOrderHom j) = α' j) :
    (((labelPlane q (PBordFrGamma 3 3)).map f.op).app (op ⦋n⦌)).app (op ⦋l⦌) (cell hc hb h γ) =
      cell hc hb h' γ :=
  plane_reindex (k := labelLength q m n) (k' := labelLength q m' n) (g := selection α β γ)
    (g' := selection α' β γ) hc hb h _ h' fun i => match i with
      | 0 => OrderHom.ext _ _ (funext e)
      | 1 => rfl
      | 2 => rfl

/-- The faces of the second direction. -/
theorem cell_second (f : ⦋n'⦌ ⟶ ⦋n⦌) {β' : Fin (n' + 1) →o Fin 3}
    (h' : ∀ s, IsSelection (c s) (b s) α β') (e : ∀ j, β (f.toOrderHom j) = β' j) :
    ((labelPlane q (PBordFrGamma 3 3) _⦋m⦌).map f.op).app (op ⦋l⦌) (cell hc hb h γ) =
      cell hc hb h' γ :=
  plane_reindex (k := labelLength q m n) (k' := labelLength q m n') (g := selection α β γ)
    (g' := selection α β' γ) hc hb h _ h' fun i => match i with
      | 0 => rfl
      | 1 => OrderHom.ext _ _ (funext e)
      | 2 => rfl

/-- Restriction of the parameters. -/
theorem cell_spatial (f : ⦋l'⦌ ⟶ ⦋l⦌) {c' b' : (Fin (l' + 1) → ℝ) → ℝ} (hc' : ContDiff ℝ ∞ c')
    (hb' : ContDiff ℝ ∞ b') (h' : ∀ s, IsSelection (c' s) (b' s) α β)
    (e : ∀ s : ExtSimplex l', c (ExtSimplex.map f.toOrderHom s).1 = c' s.1)
    (e' : ∀ s : ExtSimplex l', b (ExtSimplex.map f.toOrderHom s).1 = b' s.1) :
    ((labelPlane q (PBordFrGamma 3 3) _⦋m⦌) _⦋n⦌).map f.op (cell hc hb h γ) = cell hc' hb' h' γ :=
  plane_spatial (k := labelLength q m n) (g := selection α β γ) hc hb h f.toOrderHom hc' hb' h' e e'

end Cell

section Point

variable {c b : ℝ} (h : IsSelection c b α β)

/-- The surface over one function. -/
def point (γ : Fin (q.len + 1) →o Fin (k + 1)) :
    ((labelPlane q (PBordFrGamma 3 3) _⦋m⦌) _⦋n⦌) _⦋0⦌ :=
  cell contDiff_const contDiff_const (fun _ => h) γ

/-- The faces of the first direction. -/
theorem point_first (f : ⦋m'⦌ ⟶ ⦋m⦌) {α' : Fin (m' + 1) →o Fin 5} (h' : IsSelection c b α' β)
    (e : ∀ j, α (f.toOrderHom j) = α' j) :
    (((labelPlane q (PBordFrGamma 3 3)).map f.op).app (op ⦋n⦌)).app (op ⦋0⦌) (point h γ) =
      point h' γ :=
  cell_first _ _ _ f _ e

/-- The faces of the second direction. -/
theorem point_second (f : ⦋n'⦌ ⟶ ⦋n⦌) {β' : Fin (n' + 1) →o Fin 3} (h' : IsSelection c b α β')
    (e : ∀ j, β (f.toOrderHom j) = β' j) :
    ((labelPlane q (PBordFrGamma 3 3) _⦋m⦌).map f.op).app (op ⦋0⦌) (point h γ) = point h' γ :=
  cell_second _ _ _ f _ e

/-- Without critical points over the box the surface idles in the second direction. -/
theorem isIdle_second {β : Fin (1 + 1) →o Fin 3} (h : IsSelection c b α β)
    (h₁ : Misses c b (crossing (α 0) (α (Fin.last _)) ∩ critical c b) (β 0) (β (Fin.last _))) :
    IsIdle (labelPlane q (PBordFrGamma 3 3) _⦋m⦌) (point h γ) :=
  (isIdle_one (k := labelLength q m 1) (g := selection α β γ) contDiff_const contDiff_const
    (fun _ => h) fun _ => h₁).second

/-- Where the function takes no values in the box the surface idles in the first direction. -/
theorem isIdle_first {α : Fin (1 + 1) →o Fin 5} {β : Fin (0 + 1) →o Fin 3}
    (h : IsSelection c b α β)
    (h₁ : Misses c b (crossing (α 0) (α (Fin.last _))) (β 0) (β (Fin.last _))) :
    IsIdle (labelPlane q (PBordFrGamma 3 3) ⋙ (evaluation _ _).obj (op ⦋0⦌)) (point h γ) :=
  (isIdle_zero (k := labelLength q 1 0) (g := selection α β γ) contDiff_const contDiff_const
    (fun _ => h) fun _ => h₁).first

end Point

section Path

variable {c b c' b' : ℝ}

/-- A coefficient that moves from one value to another. -/
def between (x y : ℝ) (s : Fin (1 + 1) → ℝ) : ℝ :=
  x + Real.smoothTransition (s 1) * (y - x)

/-- The coefficient is smooth. -/
theorem contDiff_between (x y : ℝ) : ContDiff ℝ ∞ (between x y) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul
    contDiff_const)

/-- The first value. -/
theorem between_zero (x y : ℝ) (s : ExtSimplex 0) :
    between x y (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom s).1 = x := by
  have h : (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom s).1 1 = 0 := by
    have : ∀ i : Fin 1, (SimplexCategory.δ (1 : Fin 2)).toOrderHom i ≠ 1 := by decide
    simp [ExtSimplex.map, ExtSimplex.pushforward, this]
  rw [between, h, Real.smoothTransition.zero, zero_mul, add_zero]

/-- The second value. -/
theorem between_one (x y : ℝ) (s : ExtSimplex 0) :
    between x y (ExtSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom s).1 = y := by
  have h : (ExtSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom s).1 1 = 1 := by
    have : ∀ i : Fin 1, (SimplexCategory.δ (0 : Fin 2)).toOrderHom i = 1 := by decide
    simpa [ExtSimplex.map, ExtSimplex.pushforward, this] using s.2
  rw [between, h, Real.smoothTransition.one, one_mul, add_sub_cancel]

/-- All coefficients between two pairs of coefficients have the selected cuts. -/
def AreSelections (c b c' b' : ℝ) (α : Fin (m + 1) →o Fin 5) (β : Fin (n + 1) →o Fin 3) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSelection (c + t * (c' - c)) (b + t * (b' - b)) α β

/-- The selected cuts along a path. -/
theorem AreSelections.between (h : AreSelections c b c' b' α β) (s : Fin (1 + 1) → ℝ) :
    IsSelection (between c c' s) (between b b' s) α β :=
  h _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The path of surfaces when the coefficients move. -/
def path (h : AreSelections c b c' b' α β) (h₀ : IsSelection c b α β) (h₁ : IsSelection c' b' α β)
    (γ : Fin (q.len + 1) →o Fin (k + 1)) : SSet.Edge (point h₀ γ) (point h₁ γ) :=
  .mk (cell (contDiff_between c c') (contDiff_between b b') h.between γ)
    (cell_spatial _ _ _ (SimplexCategory.δ (1 : Fin 2)) _ _ _ (between_zero c c')
      (between_zero b b'))
    (cell_spatial _ _ _ (SimplexCategory.δ (0 : Fin 2)) _ _ _ (between_one c c')
      (between_one b b'))

end Path

section Configuration

/-- Increasing numbers. -/
def cuts (f : Fin m → Fin n) (h : Monotone f := by decide) : Fin m →o Fin n :=
  ⟨f, h⟩

/-- Three of four cuts, the first and the last among them. -/
abbrev three (p : Fin 4) : ⦋2⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.mkOfLeComp (n := 3) 0 (max 0 p) (max (max 0 p) 3) (le_max_left _ _)
    (le_max_left _ _)

/-- The first and the last of four cuts. -/
abbrev outer : ⦋1⦌ ⟶ ⦋3⦌ :=
  SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)

/-- The outer cuts among three. -/
theorem δ_comp_three (p : Fin 4) : δ (1 : Fin 3) ≫ three p = outer := by
  revert p
  decide

variable {c b b' : ℝ} {α : Fin (3 + 1) →o Fin 5} {p r : Fin 4} {i j : Fin 3}

/-- **Four cuts give a configuration** when the parts between some of them idle. -/
theorem isConfiguration (hz : IsSelection c b α (cuts ![1]))
    (hU : IsSelection c b (α.comp (three p).toOrderHom) (cuts ![0, 1]))
    (hV : IsSelection c b (α.comp (three r).toOrderHom) (cuts ![1, 2]))
    (hs : IsSelection c b (α.comp outer.toOrderHom) (cuts ![0, 1, 2]))
    (hl : AreSelections c b c b' (α.comp outer.toOrderHom) (cuts ![0, 2]))
    (hl' : IsSelection c b' (α.comp outer.toOrderHom) (cuts ![0, 2]))
    (h₀ : Misses c b' (critical c b') 0 2)
    (h₁ : Misses c b (crossing (α ((δ i ≫ three p).toOrderHom 0))
      (α ((δ i ≫ three p).toOrderHom 1)) ∩ critical c b) 0 1)
    (h₂ : Misses c b (crossing (α ((δ j ≫ three r).toOrderHom 0))
      (α ((δ j ≫ three r).toOrderHom 1)) ∩ critical c b) 1 2)
    (h₃ : Misses c b (crossing (α ((δ j ≫ three p).toOrderHom 0))
      (α ((δ j ≫ three p).toOrderHom 1))) 0 0)
    (h₄ : Misses c b (crossing (α ((δ i ≫ three r).toOrderHom 0))
      (α ((δ i ≫ three r).toOrderHom 1))) 2 2) :
    IsConfiguration p r i j (point hz γ) (point hU γ) (point hV γ) (point hs γ) := by
  have key : ∀ {p : Fin 4} {β : Fin (1 + 1) →o Fin 3},
      IsSelection c b (α.comp (three p).toOrderHom) β →
        IsSelection c b (α.comp outer.toOrderHom) β :=
    fun {p _} h => δ_comp_three p ▸ h.comp (δ (1 : Fin 3)).toOrderHom OrderHom.id
  have e : ∀ p x, α ((three p).toOrderHom ((δ (1 : Fin 3)).toOrderHom x)) =
      α (outer.toOrderHom x) := fun p x =>
    congrArg (fun f => α (f.toOrderHom x)) (δ_comp_three p)
  have hs' := hs.comp OrderHom.id (δ (1 : Fin 3)).toOrderHom
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (point_second hU _ (hz.comp (three p).toOrderHom OrderHom.id) (by decide)).trans
      (point_first hz _ _ fun _ => rfl).symm
  · exact (point_second hV _ (hz.comp (three r).toOrderHom OrderHom.id) (by decide)).trans
      (point_first hz _ _ fun _ => rfl).symm
  · exact (point_second hs _ (key hU) (by decide)).trans (point_first hU _ (key hU) (e p)).symm
  · exact (point_second hs _ (key hV) (by decide)).trans (point_first hV _ (key hV) (e r)).symm
  · have h₀₂ : IsSelection c b (α.comp outer.toOrderHom) (cuts ![0, 2]) := by
      simpa using hl 0 ⟨le_rfl, zero_le_one⟩
    refine (congrArg (IsIdle _) (point_second hs _ h₀₂ (by decide))).mpr ?_
    obtain ⟨x, hx⟩ := isIdle_second (q := q) (γ := γ) hl'
      (h₀.mono Set.inter_subset_right le_rfl le_rfl)
    exact ⟨x, (SSet.π₀.sound (path hl h₀₂ hl' γ)).trans hx⟩
  · have h := hU.comp (δ i).toOrderHom OrderHom.id
    exact (congrArg (IsIdle _) (point_first hU _ h fun _ => rfl)).mpr (isIdle_second h h₁)
  · have h := hV.comp (δ j).toOrderHom OrderHom.id
    exact (congrArg (IsIdle _) (point_first hV _ h fun _ => rfl)).mpr (isIdle_second h h₂)
  · have h := hU.comp OrderHom.id (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom
    have h' := h.comp (δ j).toOrderHom OrderHom.id
    exact (congrArg (IsIdle _) ((congrArg (levelMap _) (point_second hU _ h fun _ => rfl)).trans
      (point_first h _ h' fun _ => rfl))).mpr (isIdle_first h' h₃)
  · have h := hV.comp OrderHom.id (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom
    have h' := h.comp (δ i).toOrderHom OrderHom.id
    exact (congrArg (IsIdle _) ((congrArg (levelMap _) (point_second hV _ h fun _ => rfl)).trans
      (point_first h _ h' fun _ => rfl))).mpr (isIdle_first h' h₄)

end Configuration

end CubicPlane

end Supplements
