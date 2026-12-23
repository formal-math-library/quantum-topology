import Canon.Other.Proofs.Lemmas.Analysis.MonotoneInterpolation
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# A bar with one more slot

A bar that a component crosses upright at one place besides its slots is, after a change of the
parameter along it, a bar with one more slot and no meetings.

## Main definitions

* `Canon.SlabTangle.MoveData.extend`: data with one more slot.

## Main results

* `Canon.SlabTangle.exists_slot_reparam`
* `Canon.SlabTangle.BarFamily.exists_extend`
* `Canon.SlabTangle.BarFamily.exists_upright_room`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- Data on one more slot, at the position `k` on the component `c`; of it only the slots count. -/
def MoveData.extend (d : MoveData n h N) (k : Fin (N + 3)) (c : Fin n ⊕ Fin h) :
    MoveData n h (N + 1) where
  word := BraidWord.brunnianWord (N + 1)
  isTreeWord := Or.inl (BraidWord.isTreeWord_brunnianWord _)
  colour := Fin.insertNth (α := fun _ => Fin n ⊕ Fin h) k c d.colour
  exists_inl :=
    let ⟨p, i, hp⟩ := d.exists_inl
    ⟨k.succAbove p, i, by rwa [Fin.insertNth_apply_succAbove]⟩
  le _ _ := false

/-- An increasing change of the parameter keeps an embedding positive. -/
theorem isPositiveEmbedding_comp_reparam {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ x, 0 < deriv g x) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ BraidWord.coordMap g id) := by
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (he.2.1.comp (BraidWord.contDiff_coordMap hg contDiff_id).contMDiff)
    (he.1.injective.comp (BraidWord.coordMap_injective
      (strictMono_of_deriv_pos hg').injective injective_id))
    (he.isOrientationPreserving.comp
      (BraidWord.isOrientationPreserving_coordMap (b := id) hg contDiff_id fun x => by
        simpa using hg' (x 0))
      (he.2.1.mdifferentiable (by simp))
      ((BraidWord.contDiff_coordMap hg contDiff_id).contMDiff.mdifferentiable (by simp)))

/-- A point of the bar off the middles of the slots is a new slot, after a change of the parameter
with an inverse. -/
theorem exists_slot_reparam {x₀ : ℝ} (hx : x₀ ∈ Ioo (0 : ℝ) (N + 2 + 1))
    (hxp : ∀ p : Fin (N + 2), x₀ ≠ (p : ℕ) + 1) :
    ∃ (k : Fin (N + 3)) (g f : ℝ → ℝ), ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
      (∃ R, ∀ x, R ≤ x → g x = x ∧ f x = x) ∧ ContDiff ℝ ∞ f ∧ StrictMono f ∧
      LeftInverse f g ∧ RightInverse f g ∧ g 0 = 0 ∧ g (N + 4) = N + 3 ∧
      g ((k : ℕ) + 1) = x₀ ∧
      ∀ p : Fin (N + 2), g ((k.succAbove p : ℕ) + 1) = (p : ℕ) + 1 := by
  obtain ⟨h0, h3⟩ := hx
  have hk0 : (⌊x₀⌋₊ : ℝ) ≤ x₀ := Nat.floor_le h0.le
  have hk1 : x₀ < ⌊x₀⌋₊ + 1 := Nat.lt_floor_add_one x₀
  have hk : ⌊x₀⌋₊ < N + 3 := by
    have : (⌊x₀⌋₊ : ℝ) < (N + 3 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  set k : Fin (N + 3) := ⟨⌊x₀⌋₊, hk⟩
  have hkne : ∀ j : ℕ, 1 ≤ j → j ≤ N + 2 → x₀ ≠ j := fun j h1 h2 e => by
    refine hxp ⟨j - 1, by omega⟩ ?_
    rw [e, Nat.cast_sub h1]
    simp
  set val : Fin (N + 5) → ℝ := fun i =>
    if (i : ℕ) ≤ k then (i : ℕ) else if (i : ℕ) = k + 1 then x₀ else ((i : ℕ) : ℝ) - 1
  have hmono : ∀ i j : Fin (N + 5), (i : ℕ) < j → val i < val j := by
    intro i j hij
    have hj := j.isLt
    simp only [val]
    split_ifs with a b c d e f
    · exact_mod_cast hij
    · have hle : ((i : ℕ) : ℝ) ≤ (⌊x₀⌋₊ : ℝ) := by exact_mod_cast a
      refine (hle.trans hk0).lt_of_ne fun he => ?_
      rcases Nat.eq_zero_or_pos i with h' | h'
      · rw [h', Nat.cast_zero] at he
        linarith
      · exact hkne i h' (by simp only [k] at a; omega) he.symm
    · have hle : ((i : ℕ) : ℝ) + 2 ≤ (j : ℕ) := by
        exact_mod_cast (show (i : ℕ) + 2 ≤ j by omega)
      linarith
    · omega
    · omega
    · have hle : (⌊x₀⌋₊ : ℝ) + 2 ≤ (j : ℕ) := by
        exact_mod_cast (show ⌊x₀⌋₊ + 2 ≤ (j : ℕ) by simp only [k] at *; omega)
      linarith
    · omega
    · omega
    · have hle : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
      linarith
  obtain ⟨g, hg, hg', ⟨R, hR⟩, hgv⟩ :=
    exists_deriv_pos_interpolation (Finset.univ : Finset (Fin (N + 5))) (fun i => ((i : ℕ) : ℝ))
      val (fun i _ j _ hij => hmono i j (by exact_mod_cast hij))
      fun i _ j _ hij => congrArg val (Fin.ext (by exact_mod_cast hij))
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hgs : Surjective g := hg.continuous.surjective
    (tendsto_id.congr' ((eventually_ge_atTop R).mono fun t ht =>
      (hR t (ht.trans (le_abs_self _))).symm))
    (tendsto_id.congr' ((eventually_le_atBot (-R)).mono fun t ht =>
      (hR t ((le_neg.1 ht).trans (neg_le_abs _))).symm))
  set G := (hgm.orderIsoOfSurjective g hgs).toHomeomorph
  have hG : ∀ x, g (G.symm x) = x := G.apply_symm_apply
  have hG' : ∀ x, G.symm (g x) = x := G.symm_apply_apply
  refine ⟨k, g, G.symm, hg, hg', ⟨R, fun x hx' => ?_⟩,
    G.contDiff_symm_deriv (f' := deriv g) (fun x => (hg' x).ne')
      (fun x => (hg.differentiable (by simp) x).hasDerivAt) hg,
    fun x y hxy => hgm.lt_iff_lt.1 (by rwa [hG, hG]), hG', hG, ?_, ?_, ?_, fun p => ?_⟩
  · have e : g x = x := hR x (hx'.trans (le_abs_self _))
    exact ⟨e, by conv_lhs => rw [← e, hG']⟩
  · simpa [val] using hgv ⟨0, by omega⟩ (Finset.mem_univ _)
  · have h := hgv ⟨N + 4, by omega⟩ (Finset.mem_univ _)
    have a₁ : ¬(N + 4 ≤ (k : ℕ)) := by omega
    have a₂ : ¬(N + 4 = (k : ℕ) + 1) := by omega
    simp only [val, if_neg a₁, if_neg a₂] at h
    push_cast at h ⊢
    rw [h]
    ring
  · have h := hgv ⟨(k : ℕ) + 1, by omega⟩ (Finset.mem_univ _)
    simpa [val] using h
  · have hp := p.isLt
    have h := hgv ⟨(k.succAbove p : ℕ) + 1, by omega⟩ (Finset.mem_univ _)
    push_cast at h
    rw [h]
    simp only [val, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    by_cases hpk : (p : ℕ) < k
    · simp [hpk, show (p : ℕ) + 1 ≤ k by omega]
    · simp [hpk, show ¬(p : ℕ) + 1 + 1 ≤ k by omega, show (p : ℕ) + 1 ≠ k by omega]

namespace BarFamily

variable {d : MoveData n h N} (F : BarFamily d) {s : ℝ} {x₀ t₀ : ℝ} {c : Fin n ⊕ Fin h}

/-- A bar crossed upright at the parameter `x₀` is, at that time, a bar with one more slot and no
meetings. -/
theorem exists_extend (hone : ∀ r ∈ F.meetings, r.1 = s → r.2.1 = x₀)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (he₀ : (F.tangle s).component c t₀ = F.chart s (barPoint x₀))
    (hup : ∃ ε > (0 : ℝ), ∀ z, |z - 1 / 2| < ε → ∃ t ∈ Ioo (0 : ℝ) 1,
      (F.tangle s).component c t = F.chart s !₂[x₀, 0, z])
    {k : Fin (N + 3)} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ x, 0 < deriv g x)
    (hg0 : g 0 = 0) (hgN : g (N + 4) = N + 3)
    (hgk : g ((k : ℕ) + 1) = x₀)
    (hgp : ∀ p : Fin (N + 2), g ((k.succAbove p : ℕ) + 1) = (p : ℕ) + 1) :
    ∃ G : BarFamily (d.extend k c), (∀ u, G.tangle u = F.tangle s) ∧
      (∀ u, G.chart u = F.chart s ∘ BraidWord.coordMap g id) ∧ G.meetings = ∅ := by
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hI : ∀ x ∈ Icc (0 : ℝ) ((N + 1 : ℕ) + 2 + 1), g x ∈ Icc (0 : ℝ) (N + 2 + 1) :=
    fun x ⟨h₁, h₂⟩ => by
    push_cast at h₂
    have a := hmono.monotone h₁
    have b := hmono.monotone (show x ≤ (N : ℝ) + 4 by linarith)
    rw [hg0] at a
    rw [hgN] at b
    exact ⟨a, by linarith⟩
  have hbar : ∀ x, BraidWord.coordMap g id (barPoint x) = barPoint (g x) := fun x => by
    simp [BraidWord.coordMap, barPoint]
  have hlast : ∀ q : Fin (N + 3), ∀ z, BraidWord.coordMap g id !₂[((q : ℕ) : ℝ) + 1, 0, z] =
      !₂[g ((q : ℕ) + 1), 0, z] := fun q z => by simp [BraidWord.coordMap]
  obtain ⟨ε, hε, hstr⟩ := F.straight
  obtain ⟨ε', hε', hup⟩ := hup
  let G : BarFamily (d.extend k c) :=
    { tangle := fun _ => F.tangle s
      chart := fun _ => F.chart s ∘ BraidWord.coordMap g id
      root := Fin.insertNth (α := fun _ => ℝ → ℝ) k (fun _ => t₀) fun p _ => F.root p s
      smooth_tangle := fun i => ((F.tangle s).smooth i).comp contDiff_snd
      vertical := let ⟨δ, hδ, hv⟩ := F.vertical; ⟨δ, hδ, fun _ => hv s⟩
      smooth_chart := (F.smooth_chart.comp (contDiff_prodMk_right s)).comp
        ((BraidWord.contDiff_coordMap hg contDiff_id).comp contDiff_snd)
      smooth_root := fun q => by
        rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨p, rfl⟩ <;>
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] <;>
          exact contDiff_const
      isPositiveEmbedding := fun _ =>
        isPositiveEmbedding_comp_reparam (F.isPositiveEmbedding s) hg hg'
      mem_slab := fun _ x hx => by
        rw [comp_apply, hbar]
        exact F.mem_slab s _ (hI x hx)
      root_mem := fun q _ => by
        rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨p, rfl⟩ <;>
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        exacts [ht₀, F.root_mem p s]
      root_eq := fun q _ => by
        rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨p, rfl⟩ <;>
          simp only [MoveData.extend, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
            comp_apply, hbar]
        · rw [hgk, he₀]
        · rw [hgp, F.root_eq]
      straight := by
        refine ⟨min ε ε', lt_min hε hε', fun q _ z hz => ?_⟩
        rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨p, rfl⟩ <;>
          simp only [MoveData.extend, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
            comp_apply, hlast]
        · rw [hgk]
          exact hup z (hz.trans_le (min_le_right _ _))
        · rw [hgp]
          exact hstr p s z (hz.trans_le (min_le_left _ _)) }
  refine ⟨G, fun _ => rfl, fun _ => rfl, eq_empty_of_forall_notMem fun r ⟨hr, htr, hrp, he⟩ => ?_⟩
  simp only [G, comp_apply, hbar] at he
  have hr' := hI _ hr
  have hne : g r.2.1 ≠ x₀ := fun e => by
    exact hrp k (hmono.injective (by rw [hgk, e]))
  refine hne (hone (s, g r.2.1, r.2.2.1, r.2.2.2) ⟨hr', htr, fun p e => ?_, he⟩ rfl)
  exact hrp (k.succAbove p) (hmono.injective ((hgp p).trans e.symm).symm)

/-- Round a bar crossed upright at `x₀` there is room in which the components run only in the
vertical lines over the middles of the slots and over `x₀`. -/
theorem exists_upright_room (hone : ∀ r ∈ F.meetings, r.1 = s → r.2.1 = x₀)
    (hx : x₀ ∈ Ioo (0 : ℝ) (N + 2 + 1)) (hxp : ∀ p : Fin (N + 2), x₀ ≠ (p : ℕ) + 1)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (he₀ : (F.tangle s).component c t₀ = F.chart s (barPoint x₀))
    (hup : ∃ ε > (0 : ℝ), ∀ z, |z - 1 / 2| < ε → ∃ t ∈ Ioo (0 : ℝ) 1,
      (F.tangle s).component c t = F.chart s !₂[x₀, 0, z]) :
    ∃ η > (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), ∀ v, |v| < η →
      F.chart s !₂[x, v, 1 / 2] 2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, F.chart s !₂[x, v, 1 / 2] = (F.tangle s).component k t →
        v = 0 ∧ (x = x₀ ∨ ∃ p : Fin (N + 2), x = (p : ℕ) + 1) := by
  obtain ⟨k, g, f, hg, hg', -, -, hfm, hfg, hgf, hg0, hgN, hgk, hgp⟩ :=
    exists_slot_reparam hx hxp
  obtain ⟨G, hGt, hGc, hGm⟩ :=
    F.exists_extend hone ht₀ he₀ hup hg hg' hg0 hgN hgk hgp
  obtain ⟨η, hη, hroom⟩ := G.exists_room (a := 0) (b := 0) fun q hq => by simp [hGm] at hq
  have hI : ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), f x ∈ Icc (0 : ℝ) ((N + 1 : ℕ) + 2 + 1) :=
    fun x ⟨h₁, h₂⟩ => by
    have a := hfm.monotone h₁
    have b := hfm.monotone h₂
    rw [show f 0 = 0 by conv_lhs => rw [← hg0, hfg]] at a
    rw [show f ((N : ℝ) + 2 + 1) = N + 4 by
      rw [show (N : ℝ) + 2 + 1 = g (N + 4) by rw [hgN]; ring, hfg]] at b
    exact ⟨a, by push_cast; linarith⟩
  refine ⟨η, hη, fun x hx v hv => ?_⟩
  obtain ⟨hs, hmeet, -⟩ :=
    hroom 0 (by simp) (f x) (hI x hx) v (1 / 2) hv (by simpa using hη)
  have e : G.chart 0 !₂[f x, v, 1 / 2] = F.chart s !₂[x, v, 1 / 2] := by
    simp [hGc, BraidWord.coordMap, hgf x]
  rw [e] at hs hmeet
  refine ⟨⟨hη.trans hs.1, hs.2.trans (by linarith)⟩, fun l t ht he => ?_⟩
  obtain ⟨q, -, hq, hv0⟩ := hmeet l t ht (by rw [hGt]; exact he)
  refine ⟨hv0, ?_⟩
  rw [← hgf x, hq]
  rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨p, rfl⟩
  exacts [.inl hgk, .inr ⟨p, hgp p⟩]

end BarFamily

end Canon.SlabTangle
