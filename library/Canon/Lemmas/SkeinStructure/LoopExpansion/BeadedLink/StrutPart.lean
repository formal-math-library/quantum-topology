/-
The struts among the connected marked diagrams of degree one.
-/
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.ConnectedPart
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.Unsymmetrise
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Propagator
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.RingStruts
import Mathlib.Data.Matrix.Basis

/-!
# The linking matrix of the marked struts

The mark of one half of an edge moves to the other half with `x` changed into `-x`, also in the
spaces of diagrams.  So the connected diagrams of degree one with marks `p (e ^ x)` and no vertex
are struts marked on one end, and a combination of them is half the sum of struts with the entries
of a Hermitian matrix of Laurent polynomials.

## Main definitions

* `SkeinStructure.LoopExpansion.strutExpand k i j`: the series of a strut marked on one end.
* `SkeinStructure.LoopExpansion.vertexMarkedSpan k κ M δ`: connected diagrams with a vertex.

## Main results

* `SkeinStructure.LoopExpansion.Beads.expand_mergeMark`: moving a mark.
* `SkeinStructure.LoopExpansion.exists_hermitian_strutExpand`: the matrix.
* `SkeinStructure.LoopExpansion.eval_one_eq_zero_of_chordCount`: its value at `1`.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

open Beads
open Jacobi.TangleSpace (chordFeet)

namespace Beads

variable {S : Type} (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ) (h₀ : HalfEdge D.V D.L)

/-- The new vertices on the other half of the edge of `h₀`. -/
def movedBeads : List (attach D n).V :=
  ((Finset.univ : Finset (Bead n)).filter fun β => β.1 = D.graph.pair h₀).toList.map Sum.inr

/-- There is one for each leg. -/
theorem length_movedBeads : (movedBeads D n h₀).length = n (D.graph.pair h₀) := by
  refine (List.length_map ..).trans ((Finset.length_toList _).trans ?_)
  refine (Finset.card_bij' (t := (Finset.univ : Finset (Fin (n (D.graph.pair h₀)))))
    (fun (β : Bead n) hβ => Fin.cast (show n β.1 = n (D.graph.pair h₀) from
      congrArg n (Finset.mem_filter.1 hβ).2) β.2)
    (fun i _ => (⟨D.graph.pair h₀, i⟩ : Bead n)) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) (fun β hβ => ?_) fun _ _ => rfl).trans
      (Finset.card_fin _)
  obtain ⟨x, i⟩ := β
  have h : x = D.graph.pair h₀ := (Finset.mem_filter.1 hβ).2
  subst h
  rfl

/-- Reversing at the moved vertices is turning as the moved half turns. -/
theorem flipPerm_movedBeads (x : BeadedHalfEdge n) :
    (attach D n).flipPerm (movedBeads D n h₀) x =
      slotsPerm (D.L ⊕ Bead n) (mergeTurn (G := D.graph) n h₀) x := by
  rcases x with ⟨v | β, j⟩ | l
  · exact TangleDiagram.flipPerm_inl_of_notMem (attach D n)
      (fun h => by obtain ⟨_, -, e⟩ := List.mem_map.1 h; cases e) j
  · by_cases hβ : β.1 = D.graph.pair h₀
    · refine (TangleDiagram.flipPerm_inl (attach D n)
        ((Finset.nodup_toList _).map Sum.inr_injective) (List.mem_map_of_mem
          (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hβ⟩))) j).trans ?_
      simp [mergeTurn, hβ]
      rfl
    · refine (TangleDiagram.flipPerm_inl_of_notMem (attach D n) (fun h => ?_) j).trans ?_
      · obtain ⟨γ, hγ, e⟩ := List.mem_map.1 h
        cases e
        exact hβ (Finset.mem_filter.1 (Finset.mem_toList.1 hγ)).2
      · simp [mergeTurn, hβ]
        rfl
  · exact TangleDiagram.flipPerm_inr (attach D n) _ l

/-- With the orders reversed at the moved vertices it is the diagram with the legs moved. -/
theorem iso_flip_attach (κ : S → SiteKind) :
    TangleDiagram.Iso (withColour κ) ((attach D n).flip (movedBeads D n h₀))
      (attach D (mergeCount D.graph n h₀)) := by
  classical
  let φ := Equiv.ofBijective _ (bijective_mergeBead (G := D.graph) n h₀)
  refine TangleDiagram.Iso.of_pair (D := (attach D n).flip (movedBeads D n h₀))
    (E := attach D (mergeCount D.graph n h₀)) ((Equiv.refl D.V).sumCongr φ)
    ((Equiv.refl D.L).sumCongr φ) (fun x => ?_) fun s => ?_
  · obtain ⟨y, rfl⟩ : ∃ y, (attach D n).flipPerm (movedBeads D n h₀) y = x :=
      ((attach D n).flipPerm _).surjective x
    have hΘ : ∀ z : BeadedHalfEdge n, halfEdgeEquiv ((Equiv.refl D.V).sumCongr φ)
        ((Equiv.refl D.L).sumCongr φ) ((attach D n).flipPerm (movedBeads D n h₀) z) =
          mergeHalf (G := D.graph) n h₀ z := fun z => by
      refine (congrArg (halfEdgeEquiv _ _) (flipPerm_movedBeads D n h₀ z)).trans ?_
      rcases z with ⟨v | β, j⟩ | (l | β) <;> rfl
    change (attachGraph D.graph (mergeCount D.graph n h₀)).pair (halfEdgeEquiv _ _ _) =
      halfEdgeEquiv _ _ (((attach D n).graph.conj ((attach D n).flipPerm _)).pair _)
    rw [show ((attach D n).graph.conj ((attach D n).flipPerm (movedBeads D n h₀))).pair
        ((attach D n).flipPerm (movedBeads D n h₀) y) =
        (attach D n).flipPerm (movedBeads D n h₀) ((attachGraph D.graph n).pair y) from
      Diagram.map_pair_apply _ _ y]
    refine ((congrArg _ (hΘ y)).trans ?_).trans (hΘ _).symm
    exact (DFunLike.congr_fun (congrArg Diagram.pair (attachGraph_mergeCount n h₀)) _).trans
      (Diagram.map_pair_apply _ _ y)
  · cases s with
    | none =>
      refine (List.perm_ext_iff_of_nodup ((attach D (mergeCount D.graph n h₀)).legs_nodup none)
        (((attach D n).legs_nodup none).map (Equiv.injective _))).2 fun a => ?_
      constructor <;> intro ha
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
        exact List.mem_map.2 ⟨Sum.inr (φ.symm b),
          List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _)),
          congrArg Sum.inr (φ.apply_symm_apply b)⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        obtain ⟨β, -, rfl⟩ := List.mem_map.1 hb
        exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _))
    | some s => exact SiteKind.SameLegs.of_eq _ (List.map_map (g := (Equiv.refl D.L).sumCongr φ)
        (f := Sum.inl) (l := D.legs s)).symm

variable {k : Type*} [CommRing k] (κ : S → SiteKind)

/-- One sign for each leg moved to the other half. -/
theorem term_mergeCount :
    term k κ D (mergeCount D.graph n h₀) =
      (-1 : k) ^ n (D.graph.pair h₀) • term k κ D n := by
  refine (TangleSpace.of_iso (iso_flip_attach D n h₀ κ)).trans ?_
  rw [TangleSpace.of_flip, length_movedBeads, ← Int.cast_smul_eq_zsmul k, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  rfl

/-- **A mark moves to the other half of its edge** with `x` changed into `-x`. -/
theorem expand_mergeMark (f : HalfEdge D.V D.L → PowerSeries k) :
    expand k κ D (mergeMark D.graph f h₀) = expand k κ D f := by
  funext d
  rcases lt_or_ge d D.degree with hd | hd
  · rw [expand_eq_zero_of_lt k κ _ _ hd, expand_eq_zero_of_lt k κ _ _ hd]
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hset : degreeSet D (D.degree + N) =
      (Fintype.piFinset fun _ : HalfEdge D.V D.L => Finset.range (N + 1)).filter
        fun n => ∑ h, n h = N := by
    ext n
    rw [mem_degreeSet, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun h => ⟨fun x => Finset.mem_range.2 ?_, by omega⟩, fun h => by rw [h.2]⟩
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ x)
    omega
  rw [expand, expand, hset]
  exact sum_mergeMark (fun n => term k κ D n) h₀ (fun n => term_mergeCount D n h₀ κ) f N

end Beads

variable (k : Type*) [CommRing k] {m : ℕ}

/-- One strut between two rings. -/
abbrev ringStrut (i j : Fin m) : TangleDiagram (Fin m) :=
  strutsBeside (TangleDiagram.empty (Fin m)) fun _ : Fin 1 => (i, j)

/-- The first end of the strut. -/
abbrev strutEnd (i j : Fin m) : HalfEdge (ringStrut i j).V (ringStrut i j).L :=
  Sum.inr (Sum.inr (0, false))

/-- The series of a strut between two rings marked on the first end. -/
def strutExpand (i j : Fin m) :
    PowerSeries k →ₗ[k] ℕ → TangleSpace k (withColour fun _ : Fin m => SiteKind.asterisk) where
  toFun s := expand k _ (ringStrut i j) (Function.update (fun _ => 1) (strutEnd i j) s)
  map_add' a b := funext fun d => expand_update_add k _ _ _ _ a b d
  map_smul' c a := funext fun d => expand_update_smul k _ _ _ _ c a d

/-- The span of the series of connected diagrams with a vertex. -/
def vertexMarkedSpan {S : Type} (κ : S → SiteKind) (M : Set (PowerSeries k)) (δ : ℕ) :
    Submodule k (ℕ → TangleSpace k (withColour κ)) :=
  Submodule.span k {F | ∃ (D : TangleDiagram S) (f : HalfEdge D.V D.L → PowerSeries k),
    D.graph.Connected ∧ D.degree = δ ∧ 0 < Fintype.card D.V ∧ (∀ h, f h ∈ M) ∧
      F = expand k κ D f}

/-- The half-edges of a strut are its two ends. -/
theorem eq_strutEnd_or {i j : Fin m} (x : HalfEdge (ringStrut i j).V (ringStrut i j).L) :
    x = strutEnd i j ∨ x = Sum.inr (Sum.inr (0, true)) := by
  rcases x with ⟨v, -⟩ | l | ⟨u, e⟩
  · exact v.elim
  · exact l.elim
  · obtain rfl := Subsingleton.elim u 0
    cases e
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The second end of the strut. -/
abbrev strutFoot (i j : Fin m) : HalfEdge (ringStrut i j).V (ringStrut i j).L :=
  Sum.inr (Sum.inr (0, true))

/-- The two ends differ. -/
theorem strutFoot_ne (i j : Fin m) : strutFoot i j ≠ strutEnd i j := fun e =>
  Bool.false_ne_true
    (congrArg Prod.snd
      (Sum.inr_injective (Sum.inr_injective e) : ((0 : Fin 1), true) = (0, false))).symm

/-- A leg is listed at its site alone. -/
theorem mem_legs_iff_site {S : Type} (D : TangleDiagram S) (l : D.L) (s : S) :
    l ∈ D.legs s ↔ D.site l = s :=
  ⟨fun h => D.site_eq_of_mem h, fun h => h ▸ D.mem_legs_site l⟩

variable {k}

/-- A strut with two marks is a strut marked on the first end. -/
theorem expand_ringStrut {i j : Fin m} (f : HalfEdge (ringStrut i j).V (ringStrut i j).L →
    PowerSeries k) :
    expand k (fun _ => SiteKind.asterisk) (ringStrut i j) f =
      strutExpand k i j
        (f (strutEnd i j) * PowerSeries.rescale (-1) (f (strutFoot i j))) := by
  rw [← Beads.expand_mergeMark (ringStrut i j) (strutEnd i j)]
  refine congrArg (expand k _ (ringStrut i j)) (funext fun x => ?_)
  obtain ⟨h0, h1, -⟩ := mergeMark_values (strutEnd i j) (ringStrut i j).graph f
  have hp : (ringStrut i j).graph.pair (strutEnd i j) = strutFoot i j := rfl
  rcases eq_strutEnd_or x with rfl | rfl
  · refine (h0.trans (congrArg (fun z => f _ * PowerSeries.rescale (-1) (f z)) hp)).trans ?_
    exact (Function.update_self (β := fun _ => PowerSeries k) (strutEnd i j) _ _).symm
  · refine (congrArg _ hp.symm).trans (h1.trans ?_)
    exact (Function.update_of_ne (strutFoot_ne i j) _ fun _ => (1 : PowerSeries k)).symm

/-- The two directions of a strut: `x` changes into `-x`. -/
theorem strutExpand_swap (i j : Fin m) (s : PowerSeries k) :
    strutExpand k j i s = strutExpand k i j (PowerSeries.rescale (-1) s) := by
  let f : HalfEdge (ringStrut i j).V (ringStrut i j).L → PowerSeries k :=
    Function.update (fun _ => 1) (strutFoot i j) s
  have h := expand_ringStrut f
  rw [show f (strutEnd i j) = 1 from Function.update_of_ne (strutFoot_ne i j).symm _ _,
    show f (strutFoot i j) = s from Function.update_self _ _ _, one_mul] at h
  rw [← h]
  let g : (ringStrut j i).L ≃ (ringStrut i j).L :=
    (Equiv.refl Empty).sumCongr ((Equiv.refl (Fin 1)).prodCongr (Equiv.swap false true))
  have hG : (ringStrut i j).graph =
      (ringStrut j i).graph.map (isoEquiv (Equiv.refl Empty) g) := by
    refine Diagram.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (isoEquiv (Equiv.refl Empty) g).surjective x
    refine Eq.trans ?_ (Diagram.map_pair_apply _ _ y).symm
    rcases y with ⟨v, -⟩ | l | ⟨u, e⟩
    · exact v.elim
    · exact l.elim
    · cases e <;> rfl
  have hl : ∀ t, SiteKind.asterisk.SameLegs ((ringStrut i j).legs t)
      (((ringStrut j i).legs t).map g) := fun t => by
    refine (List.perm_ext_iff_of_nodup ((ringStrut i j).legs_nodup t)
      (((ringStrut j i).legs_nodup t).map g.injective)).2 fun a => ?_
    obtain ⟨b, rfl⟩ := g.surjective a
    rw [List.mem_map_of_injective g.injective]
    rw [mem_legs_iff_site, mem_legs_iff_site, site_strutsBeside, site_strutsBeside]
    rcases b with l | ⟨u, e⟩
    · exact l.elim
    · cases e <;> exact Iff.rfl
  funext d
  refine Eq.trans ?_ (expand_iso (κ := fun _ : Fin m => SiteKind.asterisk) (k := k)
    (Equiv.refl Empty) g hG hl rfl f d)
  refine congrFun (congrArg (expand k _ (ringStrut j i)) (funext fun x => ?_)) d
  rcases eq_strutEnd_or x with rfl | rfl <;> rfl

/-- A connected diagram of degree one without vertices is a strut. -/
theorem exists_expand_eq_strutExpand {D : TangleDiagram (Fin m)}
    (h1 : D.degree = 1) (hV : Fintype.card D.V = 0) (f : HalfEdge D.V D.L → PowerSeries k) :
    ∃ i j x y, expand k (fun _ => SiteKind.asterisk) D f =
      strutExpand k i j (f x * PowerSeries.rescale (-1) (f y)) := by
  have hVe : IsEmpty D.V := Fintype.card_eq_zero_iff.1 hV
  have hL : Fintype.card D.L = 2 := by
    have h2 := D.two_dvd_card
    rw [TangleDiagram.degree] at h1
    omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 (hL.symm ▸ Nat.two_pos)
  obtain ⟨b, hb⟩ : ∃ b, D.graph.pair (Sum.inr a) = Sum.inr b := by
    rcases D.graph.pair (Sum.inr a) with ⟨v, -⟩ | b
    · exact isEmptyElim v
    · exact ⟨b, rfl⟩
  have hab : b ≠ a := fun e => D.graph.pair_ne (Sum.inr a) (hb.trans (congrArg Sum.inr e))
  have hba : D.graph.pair (Sum.inr b) = Sum.inr a := by rw [← hb, D.graph.pair_pair]
  let T := ringStrut (D.site a) (D.site b)
  let g₀ : T.L → D.L := Sum.elim (fun x => x.elim) fun z => cond z.2 b a
  have hg : Function.Bijective g₀ := by
    refine (Fintype.bijective_iff_injective_and_card g₀).2 ⟨?_, ?_⟩
    · rintro (x | ⟨u, e⟩) (x' | ⟨u', e'⟩) h <;> first | exact x.elim | exact x'.elim | skip
      obtain rfl := Subsingleton.elim u u'
      cases e <;> cases e' <;> first | rfl | exact absurd h hab | exact absurd h hab.symm
    · rw [hL]
      rfl
  let g : T.L ≃ D.L := Equiv.ofBijective g₀ hg
  let e : Empty ≃ D.V := Equiv.equivOfIsEmpty _ _
  have hG : D.graph = T.graph.map (isoEquiv e g) := by
    refine Diagram.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (isoEquiv e g).surjective x
    refine Eq.trans ?_ (Diagram.map_pair_apply _ _ y).symm
    rcases eq_strutEnd_or y with rfl | rfl
    · exact hb
    · exact hba
  have hl : ∀ t, SiteKind.asterisk.SameLegs (D.legs t) ((T.legs t).map g) := fun t => by
    refine (List.perm_ext_iff_of_nodup (D.legs_nodup t)
      ((T.legs_nodup t).map g.injective)).2 fun z => ?_
    obtain ⟨z, rfl⟩ := g.surjective z
    rw [List.mem_map_of_injective g.injective]
    have hs : D.site (g z) = T.site z := by
      rw [site_strutsBeside]
      rcases z with x | ⟨u, e⟩
      · exact x.elim
      · cases e <;> rfl
    rw [mem_legs_iff_site, mem_legs_iff_site, hs]
  refine ⟨D.site a, D.site b, Sum.inr a, Sum.inr b, ?_⟩
  funext d
  rw [← expand_iso (κ := fun _ : Fin m => SiteKind.asterisk) (k := k) e g hG hl
    (congrArg₂ (fun p q => (p + q) / 2)
      (Fintype.card_congr (show T.V ≃ D.V from e)) (Fintype.card_congr g)) f d]
  exact congrFun (expand_ringStrut fun h => f (isoEquiv e g h)) d

/-- **Marked struts have a Hermitian matrix.** A combination of connected diagrams of degree one
with marks `p (e ^ x)` is half the sum of the struts with the entries of a Hermitian matrix, plus
diagrams with vertices. -/
theorem exists_hermitian_strutExpand {y : ℕ → TangleSpace ℚ (withColour fun _ : Fin m =>
      SiteKind.asterisk)}
    (hy : y ∈ connectedMarkedSpan ℚ (fun _ => SiteKind.asterisk) (Set.range expHom) 1) :
    ∃ (W : Matrix (Fin m) (Fin m) (LaurentPolynomial ℚ))
      (r : ℕ → TangleSpace ℚ (withColour fun _ : Fin m => SiteKind.asterisk)),
      (∀ i j, LaurentPolynomial.invert (W i j) = W j i) ∧
      r ∈ vertexMarkedSpan ℚ (fun _ => SiteKind.asterisk) (Set.range expHom) 1 ∧
      y = (2⁻¹ : ℚ) • ∑ i, ∑ j, strutExpand ℚ i j (expHom (W i j)) + r := by
  classical
  induction hy using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨D, f, hc, hd, hf, rfl⟩ := hF
    by_cases hV : Fintype.card D.V = 0
    · obtain ⟨a, b, x, z, h⟩ := exists_expand_eq_strutExpand hd hV f
      obtain ⟨p, hp⟩ := hf x
      obtain ⟨q, hq⟩ := hf z
      rw [← hp, ← hq, rescale_expHom, ← map_mul] at h
      set s := p * LaurentPolynomial.invert q
      have hT : ∀ (a b i j : Fin m) (t : LaurentPolynomial ℚ),
          LaurentPolynomial.invert (Matrix.single a b t i j) =
            Matrix.single b a (LaurentPolynomial.invert t) j i := fun a b i j t => by
        simp only [Matrix.single_apply]
        split_ifs with h1 h2 h2 <;> simp_all
      have hS : ∀ (a b : Fin m) (t : LaurentPolynomial ℚ),
          ∑ i, ∑ j, strutExpand ℚ i j (expHom (Matrix.single a b t i j)) =
            strutExpand ℚ a b (expHom t) := fun a b t => by
        rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;>
          simp +contextual [Matrix.single_apply, eq_comm]
      have hi : LaurentPolynomial.invert (LaurentPolynomial.invert s) = s :=
        LaurentPolynomial.involutive_invert s
      refine ⟨Matrix.single a b s + Matrix.single b a (LaurentPolynomial.invert s), 0,
        fun i j => ?_, Submodule.zero_mem _, ?_⟩
      · rw [Matrix.add_apply, Matrix.add_apply, map_add, hT, hT, hi, add_comm]
      · rw [h, add_zero]
        simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
        rw [hS, hS, strutExpand_swap a b, rescale_expHom, hi, ← two_smul ℚ (strutExpand ℚ a b _),
          smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · exact ⟨0, _, fun i j => map_zero _,
        Submodule.subset_span ⟨D, f, hc, hd, Nat.pos_of_ne_zero hV, hf, rfl⟩, by simp⟩
  | zero => exact ⟨0, 0, fun i j => map_zero _, Submodule.zero_mem _, by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨W, r, hW, hr, rfl⟩ := hF
    obtain ⟨W', r', hW', hr', rfl⟩ := hG
    refine ⟨W + W', r + r', fun i j => by simp [hW, hW'], Submodule.add_mem _ hr hr', ?_⟩
    simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib, smul_add]
    abel
  | smul c F _ hF =>
    obtain ⟨W, r, hW, hr, rfl⟩ := hF
    refine ⟨fun i j => LaurentPolynomial.C c * W i j, c • r, fun i j => by simp [hW],
      Submodule.smul_mem _ c hr, ?_⟩
    rw [smul_add, smul_comm, Finset.smul_sum]
    refine congrArg (· + c • r) (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, map_mul, LaurentPolynomial.eval₂_C, Algebra.smul_def]

/-- In the degree of the diagram only the diagram without new legs is left. -/
theorem expand_degree {S : Type} {k : Type*} [CommRing k] (κ : S → SiteKind) (D : TangleDiagram S)
    (f : HalfEdge D.V D.L → PowerSeries k) :
    expand k κ D f D.degree = (∏ h, PowerSeries.coeff 0 (f h)) • term k κ D 0 := by
  refine Finset.sum_eq_single 0 (fun n hn hne => absurd (funext fun x => ?_) hne)
    (fun h => absurd (mem_degreeSet.2 (by simp)) h)
  have h1 := mem_degreeSet.1 hn
  have h2 := Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ x)
  simp only [Pi.zero_apply]
  omega

/-- A chord determines its feet. -/
theorem chordFeet_eq_iff {S : Type} [DecidableEq S] {i j a b : S} :
    chordFeet i j = chordFeet a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hi := congrFun h i
    simp only [chordFeet, if_true] at hi
    have key : ∀ x y : S, ((fun t => if t = x then 1 else 0 : S → ℕ) = fun t =>
        if t = y then 1 else 0) → x = y := fun x y e => by simpa using congrFun e x
    by_cases ha : i = a
    · subst ha
      exact Or.inl ⟨rfl, key _ _ (funext fun t => Nat.add_left_cancel (congrFun h t))⟩
    · rw [if_neg ha, zero_add] at hi
      by_cases hb : i = b
      · subst hb
        exact Or.inr ⟨rfl, key _ _ (funext fun t =>
          Nat.add_left_cancel ((congrFun h t).trans (add_comm _ _)))⟩
      · rw [if_neg hb] at hi
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact funext fun t => add_comm _ _

/-- In degree one a marked strut has the constant term of its mark on its two sites. -/
theorem chordCount_strutExpand_one (i j a b : Fin m) (s : PowerSeries ℚ) :
    TangleSpace.chordCount ℚ (withColour fun _ : Fin m => SiteKind.asterisk) (some a) (some b)
        (strutExpand ℚ i j s 1) =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then PowerSeries.coeff 0 s else 0 := by
  classical
  have hd : (ringStrut i j).degree = 1 := by
    change (Fintype.card Empty + Fintype.card (Empty ⊕ Fin 1 × Bool)) / 2 = 1
    simp
  have hV : Fintype.card (attach (ringStrut i j) 0).V = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => Sum.elim (fun v : Empty => v.elim) (fun β => Fin.elim0 β.2) x⟩
  have hn : (attach (ringStrut i j) 0).numLegs = chordFeet (some i) (some j) := by
    funext t
    cases t with
    | none =>
      rw [numLegs_attach_none]
      simp [chordFeet]
    | some t =>
      rw [numLegs_attach_some, numLegs_eq_card_filter, site_strutsBeside]
      change ((Finset.univ : Finset (Empty ⊕ Fin 1 × Bool)).filter fun x =>
        Sum.elim (fun e : Empty => e.elim) (endColour fun _ : Fin 1 => (i, j)) x = t).card = _
      rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_empty, zero_add,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]
      simp [chordFeet, endColour, eq_comm, add_comm]
      congr 1
  change TangleSpace.chordCount ℚ _ _ _ (expand ℚ _ (ringStrut i j)
    (Function.update (fun _ => 1) (strutEnd i j) s) 1) = _
  rw [← hd, expand_degree, map_smul, Beads.term, TangleSpace.chordCount_of, hn,
    Finset.prod_eq_single (strutEnd i j) (fun x _ hx => by
      rw [Function.update_of_ne hx, PowerSeries.coeff_one, if_pos rfl]) (by simp),
    Function.update_self]
  simp [hV, chordFeet_eq_iff]

/-- A diagram with a vertex has no coefficient of a chord. -/
theorem chordCount_of_mem_vertexMarkedSpan {κ : Fin m → SiteKind} {M : Set (PowerSeries ℚ)}
    {δ : ℕ} {r : ℕ → TangleSpace ℚ (withColour κ)} (hr : r ∈ vertexMarkedSpan ℚ κ M δ)
    (a b : Option (Fin m)) (d : ℕ) : TangleSpace.chordCount ℚ _ a b (r d) = 0 := by
  refine Submodule.span_induction (p := fun r _ => TangleSpace.chordCount ℚ _ a b (r d) = 0)
    ?_ (map_zero _) (fun x y _ _ hx hy => by rw [Pi.add_apply, map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [Pi.smul_apply, map_smul, hx, smul_zero]) hr
  rintro _ ⟨D, f, -, -, hV, -, rfl⟩
  rw [expand, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [map_smul, Beads.term, TangleSpace.chordCount_of, if_neg, smul_zero]
  rintro ⟨h, -⟩
  have : Fintype.card (D.V ⊕ Bead n) = 0 := h
  rw [Fintype.card_sum] at this
  omega

/-- **The matrix vanishes at `1` when no chord has a coefficient.** -/
theorem eval_one_eq_zero_of_chordCount
    {W : Matrix (Fin m) (Fin m) (LaurentPolynomial ℚ)}
    {y r : ℕ → TangleSpace ℚ (withColour fun _ : Fin m => SiteKind.asterisk)}
    {M : Set (PowerSeries ℚ)}
    (hW : ∀ i j, LaurentPolynomial.invert (W i j) = W j i)
    (hr : r ∈ vertexMarkedSpan ℚ (fun _ => SiteKind.asterisk) M 1)
    (hy : y = (2⁻¹ : ℚ) • ∑ i, ∑ j, strutExpand ℚ i j (expHom (W i j)) + r)
    (h : ∀ a b, TangleSpace.chordCount ℚ _ (some a) (some b) (y 1) = 0) (a b : Fin m) :
    LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (W a b) = 0 := by
  have hc : ∀ p, PowerSeries.coeff 0 (expHom p) =
      LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 p := fun p =>
    (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_expHom p)
  have hs : LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (W b a) =
      LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (W a b) := by
    rw [← hc, ← hc, ← hW a b, ← rescale_expHom, PowerSeries.coeff_rescale, pow_zero, one_mul]
  have h' := h a b
  simp only [hy, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, map_add, map_smul, map_sum,
    chordCount_strutExpand_one, chordCount_of_mem_vertexMarkedSpan hr, add_zero, hc,
    smul_eq_mul, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h'
  rw [← Fintype.sum_prod_type'] at h'
  rw [← Finset.sum_filter] at h'
  have hset : ((Finset.univ : Finset (Fin m × Fin m)).filter fun x =>
      (x.1 = a ∧ x.2 = b) ∨ (x.1 = b ∧ x.2 = a)) = {(a, b), (b, a)} := by
    ext ⟨i, j⟩
    simp
  rw [hset] at h'
  by_cases hab : a = b
  · subst hab
    simpa using h'
  · rw [Finset.sum_pair (by simp [hab]), hs, ← two_mul, mul_eq_zero] at h'
    exact h'.resolve_left two_ne_zero

end SkeinStructure.LoopExpansion

end
