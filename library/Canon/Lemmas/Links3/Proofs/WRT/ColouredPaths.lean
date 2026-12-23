import Canon.Bridge.Proofs.GilmerMasbaum.LollipopCount
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DrawnGraph
import Canon.Lemmas.Links3.Proofs.WRT.TreeColourings
import Canon.WRT.LollipopTree

/-!
# Coloured paths are colourings of a chain of petals

`Canon.BHMVPlanar.ColouredPath k m g` colours `g` petals below `m` and a path of `2 g` steps from
`0` to `0` at level `k`, a petal being passed in two steps. These are the colours of the edges of a
graph, the chain of petals: the path, and for each petal an edge that joins two vertices of the
path.

## Main results

* `exists_equiv_petalColourings`: the coloured paths are the colourings `WRT.colourings` of the
  chain of petals at the even level `2 (k + 2)` of the `SU(2)` theory, with colours below `m` on the
  petals.
* `exists_equiv_colourings`: for `m = k + 1` they are all these colourings.
* `exists_equiv_lollipopColourings`: at the odd level `2 m + 1` of the `SO(3)` theory they
  correspond to the small colourings `WRT.lollipopColourings` of any lollipop tree without marked
  points, with the same colours on the petals as on the loops.
-/

open Finset
open Canon.TL (truncatedCG colourPaths)
open Canon.BHMVPlanar (ColouredPath TreeColouring loopsExt)
open scoped Manifold ContDiff

namespace Published3.Links.ColouredPaths

/-- The three edges at the vertex `v` of the chain of petals: the two edges of the path at `v` and,
between them, the petal that begins or ends there. -/
def ends (g : ℕ) (v : Fin (2 * g)) : Fin 3 → Fin g ⊕ Fin (2 * g + 1) :=
  ![.inr v.castSucc, .inl ⟨v / 2, by omega⟩, .inr v.succ]

/-- The edges of the chain of petals at its two ends. -/
def leg (g : ℕ) (x : Bool) : Fin g ⊕ Fin (2 * g + 1) :=
  .inr (if x then Fin.last (2 * g) else 0)

/-- **Coloured paths**: the coloured paths at level `k` with petals below `m` are the colourings of
the chain of petals at the level `2 (k + 2)` with the colour `0` at both ends and colours below `m`
on the petals. -/
theorem exists_equiv_petalColourings (k m g : ℕ) :
    ∃ e : ColouredPath k m g ≃
        {σ ∈ WRT.colourings (2 * (k + 2)) (ends g) (leg g) 0 | ∀ i, σ (.inl i) < m},
      ∀ x, (e x).1 = Sum.elim (fun i => (x.1.1 i : ℕ)) fun t => (x.1.2 t : ℕ) := by
  have hN : WRT.colourLevel (2 * (k + 2)) = k + 2 := by
    rw [WRT.colourLevel, if_neg (by simp), Nat.mul_div_cancel_left _ two_pos]
  have hmem (a : Fin g → Fin m) (p : Fin (2 * g + 1) → Fin (k + 1)) :
      Sum.elim (fun i => (a i : ℕ)) (fun t => (p t : ℕ)) ∈
          WRT.colourings (2 * (k + 2)) (ends g) (leg g) 0 ↔
        p ∈ colourPaths k (fun t : Fin (2 * g) => (a ⟨(t : ℕ) / 2, by omega⟩ : ℕ)) 0 := by
    have hp (t) : (p t : ℕ) ≤ k := Nat.le_of_lt_succ (p t).isLt
    rw [WRT.colourings, hN, colourPaths, mem_filter]
    constructor
    · rintro ⟨-, hv, hl⟩
      exact ⟨mem_univ _, hl false, hl true, fun t =>
        (TreeColourings.admissible_iff.1 (hv t)).2.2.2⟩
    · rintro ⟨-, h₀, h₁, hv⟩
      -- the colour of a petal occurs in the product of colours up to `k`
      have ha (i) : (a i : ℕ) ≤ k := by
        have h := hv ⟨2 * i, by omega⟩
        simp only [Nat.mul_div_cancel_left _ two_pos, Fin.eta, truncatedCG] at h
        split_ifs at h
        omega
      refine ⟨fun e => ⟨?_, fun h => absurd h (by simp)⟩, fun v =>
        TreeColourings.admissible_iff.2 ⟨hp _, ha _, hp _, hv v⟩, fun x => ?_⟩
      · exact Nat.add_le_add_right (by cases e; exacts [ha _, hp _]) 2
      · cases x
        exacts [h₀, h₁]
  have hle {σ} (hσ : σ ∈ WRT.colourings (2 * (k + 2)) (ends g) (leg g) 0) (e) : σ e < k + 1 := by
    have := (hσ.1 e).1
    rw [hN] at this
    omega
  exact ⟨{
    toFun x := ⟨_, (hmem x.1.1 x.1.2).2 x.2, fun i => (x.1.1 i).isLt⟩
    invFun σ := ⟨(fun i => ⟨σ.1 (.inl i), σ.2.2 i⟩, fun t => ⟨σ.1 (.inr t), hle σ.2.1 _⟩), by
      refine (hmem _ _).1 ?_
      convert σ.2.1 using 1
      exact Sum.elim_comp_inl_inr σ.1⟩
    left_inv x := rfl
    right_inv σ := Subtype.ext (Sum.elim_comp_inl_inr σ.1) }, fun x => rfl⟩

/-- **Coloured paths at an even level**: if the petals may have all colours at level `k`, the
coloured paths are all the colourings of the chain of petals at the level `2 (k + 2)` with the
colour `0` at both ends. -/
theorem exists_equiv_colourings (k g : ℕ) :
    ∃ e : ColouredPath k (k + 1) g ≃ WRT.colourings (2 * (k + 2)) (ends g) (leg g) 0,
      ∀ x, (e x).1 = Sum.elim (fun i => (x.1.1 i : ℕ)) fun t => (x.1.2 t : ℕ) := by
  obtain ⟨e, he⟩ := exists_equiv_petalColourings k (k + 1) g
  refine ⟨e.trans (Equiv.setCongr (Set.sep_eq_self_iff_mem_true.2 fun σ hσ i => ?_)), he⟩
  have := (hσ.1 (.inl i)).1
  rw [WRT.colourLevel, if_neg (by simp), Nat.mul_div_cancel_left _ two_pos] at this
  omega

/-- The colours of a row, continued by zeros. -/
def extend {g k : ℕ} (s : Fin g → Fin (k + 1)) (t : ℕ) : ℕ :=
  if h : t < g then (s ⟨t, h⟩ : ℕ) else 0

/-- For given colours `a` of the loops there are as many coloured trees of a bracketing as coloured
paths through petals of these colours. -/
theorem nonempty_fibre_equiv {τ : Canon.Bracketing} {m g : ℕ} (hτ : τ.size = g)
    (a : Fin g → Fin m) :
    Nonempty ({x : TreeColouring τ m g // x.1.1 = a} ≃
      {x : ColouredPath (2 * m - 1) m g // x.1.1 = a}) := by
  classical
  set k := 2 * m - 1 with hk
  have ha (j) : (a j : ℕ) ≤ k := by have := (a j).isLt; omega
  have hle {b s : ℕ} (h : truncatedCG k b b s = 1) : s < k + 1 := by
    rw [truncatedCG] at h
    split_ifs at h with h'
    omega
  -- a coloured tree is its sticks and a colouring of the bracketing with these sticks
  let P : Finset (Σ _ : Fin g → Fin (k + 1), Canon.ColourTree) :=
    (univ.filter fun s => ∀ j, truncatedCG k (a j) (a j) (s j) = 1).sigma
      fun s => τ.colourings k (extend s) 0
  let e₁ : {x : TreeColouring τ m g // x.1.1 = a} ≃ P :=
    { toFun x := ⟨⟨fun j => ⟨x.1.1.2.leafColour j, hle (x.1.2.2 j j.isLt)⟩, x.1.1.2⟩, by
        obtain ⟨h₁, h₂, h₃, -⟩ := Canon.Bracketing.mem_colourings.1 x.1.2.1
        refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, fun j => ?_⟩,
          Canon.Bracketing.mem_colourings.2 ⟨h₁, h₂, h₃, fun t ht => ?_⟩⟩
        · have := x.1.2.2 j j.isLt
          rwa [x.2, loopsExt, dif_pos j.isLt] at this
        · rw [extend, dif_pos (hτ ▸ ht)]⟩
      invFun y := ⟨⟨(a, y.1.2), by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := Canon.Bracketing.mem_colourings.1 (mem_sigma.1 y.2).2
        refine ⟨Canon.Bracketing.mem_colourings.2 ⟨h₁, h₂, h₃, fun t ht => rfl⟩, fun t ht => ?_⟩
        rw [loopsExt, dif_pos ht, h₄ t (hτ ▸ ht), extend, dif_pos ht]
        exact (mem_filter.1 (mem_sigma.1 y.2).1).2 ⟨t, ht⟩⟩, rfl⟩
      left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl))
      right_inv y := by
        obtain ⟨-, -, -, h₄⟩ := Canon.Bracketing.mem_colourings.1 (mem_sigma.1 y.2).2
        refine Subtype.ext (Sigma.ext (funext fun j => Fin.ext ?_) HEq.rfl)
        exact (h₄ j (hτ ▸ j.isLt)).trans (by rw [extend, dif_pos j.isLt]) }
  let e₂ : {x : ColouredPath k m g // x.1.1 = a} ≃
      colourPaths k (fun t : Fin (2 * g) => (a ⟨(t : ℕ) / 2, by omega⟩ : ℕ)) 0 :=
    { toFun x := ⟨x.1.1.2, by
        obtain ⟨⟨⟨b, p⟩, h⟩, rfl⟩ := x
        exact h⟩
      invFun y := ⟨⟨(a, y.1), y.2⟩, rfl⟩
      left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl))
      right_inv y := rfl }
  refine ⟨(e₁.trans (Fintype.equivOfCardEq ?_)).trans e₂.symm⟩
  have hprod (s : Fin g → Fin (k + 1)) : ∏ j, truncatedCG k (a j) (a j) (s j) =
      if ∀ j, truncatedCG k (a j) (a j) (s j) = 1 then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun j _ => h j
    · obtain ⟨j, hj⟩ := not_forall.1 h
      refine prod_eq_zero (mem_univ j) ?_
      have := Canon.TL.truncatedCG_le_one k (a j) (a j) (s j)
      omega
  rw [Fintype.card_coe, Fintype.card_coe, card_sigma,
    ← Canon.TL.petalMultiplicity_eq_card_colourPaths (fun j => (a j : ℕ)) k.zero_le,
    ← Canon.TL.sum_prod_mul_card_colourPaths_eq_petalMultiplicity _ ha 0 k.zero_le]
  simp only [hprod, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_congr rfl fun s _ => ?_
  subst hτ
  rw [Canon.Bracketing.card_colourings τ _ k.zero_le]
  simp only [extend, Fin.is_lt, dif_pos, Fin.eta]

/-- **Coloured paths at an odd level**: at the level `2 m + 1` the coloured paths correspond one to
one to the small colourings of a lollipop tree without marked points, the colours of the petals
being those of the loops, in some order of the loops. -/
theorem exists_equiv_lollipopColourings {F : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) {g nV nE m : ℕ} {G : Skein.StripGraph F nV nE}
    {loop : Fin g → Fin nE} (hG : WRT.IsLollipopTree G loop)
    (hc : ∀ v, (G.halfEdges v).card ≠ 1) (hm : 1 ≤ m) :
    ∃ (π : Fin g ≃ Fin g)
      (e : ColouredPath (2 * m - 1) m g ≃ WRT.lollipopColourings G loop (2 * m + 1)),
      ∀ x t, (e x).1 (loop (π t)) = x.1.1 t := by
  have hG' := hG.closed hc
  obtain ⟨τ, π, E, hτ, hE⟩ : ∃ (τ : Canon.Bracketing) (π : Fin g ≃ Fin g)
      (E : WRT.lollipopColourings G loop (2 * m + 1) ≃ TreeColouring τ m g),
      τ.size = g ∧ ∀ σ t, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t)) := by
    rcases hG'.2.2.2.2 with ⟨rfl, -, -⟩ | ⟨hg, -⟩
    · obtain ⟨E, hE⟩ := WRT.exists_treeColourings_one (m := m) hG'.2.2 rfl
      exact ⟨.leaf, Equiv.refl _, E, rfl, fun σ t => by
        rw [Subsingleton.elim t 0]; exact (hE σ).1⟩
    · obtain ⟨-, -, slot, L, R, π, -, -, -, -, -, -, hI, hL, hR, hLR, -, -, hπ, -⟩ :=
        Canon.BHMVPlanar.exists_drawnGraph hg hG' o
      obtain ⟨E, hE⟩ := hI.exists_treeColourings hG'.2.2 hm rfl hL hR hLR hπ
      refine ⟨_, π, E, ?_, fun σ => (hE σ).1⟩
      have := congrArg List.length hπ
      rw [List.length_append, List.length_ofFn] at this
      rwa [Canon.Bracketing.size, Canon.EdgeTree.size_shape, Canon.EdgeTree.size_shape]
  have f := fun a : Fin g → Fin m => (nonempty_fibre_equiv hτ a).some
  let φ : ColouredPath (2 * m - 1) m g ≃ TreeColouring τ m g :=
    (Equiv.sigmaFiberEquiv fun x : ColouredPath (2 * m - 1) m g => x.1.1).symm.trans
      ((Equiv.sigmaCongrRight fun a => (f a).symm).trans
        (Equiv.sigmaFiberEquiv fun x : TreeColouring τ m g => x.1.1))
  have hφ (x) : (φ x).1.1 = x.1.1 := ((f x.1.1).symm ⟨x, rfl⟩).2
  exact ⟨π, φ.trans E.symm, fun x t => by
    rw [Equiv.trans_apply, ← hE, Equiv.apply_symm_apply, hφ]⟩

end Published3.Links.ColouredPaths
