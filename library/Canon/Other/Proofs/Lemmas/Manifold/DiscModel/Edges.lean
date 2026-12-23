import Canon.Other.Proofs.Lemmas.Manifold.Boundary.ArcParam
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Sort

/-!
# The boundary edges of a parametrised disc

When the closed disc parametrises a marked surface with all its marked points on the boundary, the
circle less the marked points is made of finitely many arcs, each of which is an ideal arc.

## Main results

* `Canon.MarkedSurface.exists_boundaryArcs`
-/

noncomputable section

open Set Metric Function
open scoped Manifold Real

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The boundary less the marked points of a parametrised disc is covered by finitely many ideal
arcs with disjoint open parts. -/
theorem exists_boundaryArcs {H : ℂ → S.carrier} (hc : ContinuousOn H (closedBall 0 1))
    (hbij : BijOn H (closedBall 0 1) univ)
    (hb : ∀ z ∈ closedBall (0 : ℂ) 1, H z ∈ S.boundary ↔ ‖z‖ = 1) (hM : S.BoundaryMarked)
    (hne : S.marked.Nonempty) :
    ∃ (n : ℕ) (a : Fin n → IdealArc S), (∀ i, (a i).IsBoundary) ∧
      Pairwise (fun i j => Disjoint (a i).inner (a j).inner) ∧
      S.boundary \ S.marked ⊆ ⋃ i, (a i).inner := by
  classical
  set ex : ℝ → ℂ := fun θ => (Circle.exp θ : ℂ)
  have hexc : ∀ θ, ex θ ∈ closedBall (0 : ℂ) 1 := fun θ => by simp [ex]
  have hexb : ∀ θ, H (ex θ) ∈ S.boundary := fun θ => (hb _ (hexc θ)).2 (Circle.norm_coe _)
  choose ζ hζ hζp using fun p : S.carrier => hbij.surjOn (mem_univ p)
  have harg : ∀ p ∈ S.boundary, ex (Complex.arg (ζ p)) = ζ p := fun p hp => by
    have h := Complex.norm_mul_exp_arg_mul_I (ζ p)
    rw [(hb _ (hζ p)).1 (by rw [hζp]; exact hp)] at h
    simpa [ex] using h
  set A : Finset ℝ := S.marked.image fun p => Complex.arg (ζ p)
  have hn : 0 < A.card := Finset.card_pos.2 (hne.image _)
  set f := A.orderEmbOfFin (rfl : A.card = A.card)
  have hfA : ∀ j, ∃ p ∈ S.marked, Complex.arg (ζ p) = f j := fun j =>
    Finset.mem_image.1 (A.orderEmbOfFin_mem rfl j)
  have hAf : ∀ p ∈ S.marked, ∃ j, f j = Complex.arg (ζ p) := fun p hp => by
    have h : (Complex.arg (ζ p)) ∈ range f := by
      rw [A.range_orderEmbOfFin rfl]
      exact Finset.mem_image_of_mem _ hp
    exact h
  set base := f ⟨0, hn⟩
  set top := base + 2 * π
  have hfI : ∀ j, f j ∈ Ico base top := fun j => by
    refine ⟨f.monotone (Nat.zero_le _), ?_⟩
    obtain ⟨p, -, hp⟩ := hfA j
    obtain ⟨q, -, hq⟩ := hfA ⟨0, hn⟩
    show f j < f _ + 2 * π
    linarith [Complex.arg_le_pi (ζ p), Complex.neg_pi_lt_arg (ζ q)]
  have hexInj : InjOn ex (Ico base top) := fun x hx y hy h =>
    Circle.exp_injOn_Ico (a := base) (b := top) (by simp [top]) hx hy (Subtype.ext h)
  have hmk : ∀ j, H (ex (f j)) ∈ S.marked := fun j => by
    obtain ⟨p, hp, hpj⟩ := hfA j
    rw [← hpj, harg p (hM hp), hζp]
    exact hp
  have hper : ex top = ex base := congrArg Subtype.val (Circle.periodic_exp base)
  have hkey : ∀ θ ∈ Ico base top, H (ex θ) ∈ S.marked → ∃ j, f j = θ := fun θ hθ hm => by
    obtain ⟨j, hj⟩ := hAf _ hm
    refine ⟨j, hexInj (hfI j) hθ ?_⟩
    rw [hj, harg _ (hexb θ)]
    exact hbij.injOn (hζ _) (hexc θ) (hζp _)
  let nxt : Fin A.card → ℝ := fun i => if h : (i : ℕ) + 1 < A.card then f ⟨i + 1, h⟩ else top
  have hlt : ∀ i, f i < nxt i ∧ nxt i ≤ top := fun i => by
    simp only [nxt]
    split_ifs with h
    · exact ⟨f.strictMono (Nat.lt_succ_self _), (hfI _).2.le⟩
    · exact ⟨(hfI i).2, le_rfl⟩
  have hnext : ∀ i j, i < j → nxt i ≤ f j := fun i j hij => by
    have h : (i : ℕ) + 1 < A.card := lt_of_le_of_lt hij j.2
    simp only [nxt, dif_pos h]
    exact f.monotone hij
  have hmem : ∀ i, ∀ θ ∈ Ioo (f i) (nxt i), θ ∈ Ico base top := fun i θ hθ =>
    ⟨(hfI i).1.trans hθ.1.le, hθ.2.trans_le (hlt i).2⟩
  have hgap : ∀ i, ∀ θ ∈ Ioo (f i) (nxt i), H (ex θ) ∉ S.marked := fun i θ hθ hm => by
    obtain ⟨j, rfl⟩ := hkey θ (hmem i θ hθ) hm
    exact absurd (hnext i j (f.lt_iff_lt.1 hθ.1)) (not_le.2 hθ.2)
  set par : Fin A.card → ℝ → ℝ := fun i t => f i + t * (nxt i - f i)
  have hpar : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, par i t ∈ Ioo (f i) (nxt i) := fun i t ht =>
    ⟨by simp only [par]; nlinarith [ht.1, (hlt i).1],
      by simp only [par]; nlinarith [ht.2, (hlt i).1]⟩
  have hsurj : ∀ i, par i '' Ioo 0 1 = Ioo (f i) (nxt i) := fun i => by
    refine subset_antisymm (image_subset_iff.2 (hpar i)) fun θ hθ =>
      ⟨(θ - f i) / (nxt i - f i), ⟨div_pos (by linarith [hθ.1]) (by linarith [(hlt i).1]),
        (div_lt_one (by linarith [(hlt i).1])).2 (by linarith [hθ.2])⟩, ?_⟩
    simp only [par]
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 (hlt i).1.ne'), add_sub_cancel]
  have hexist : ∀ i, ∃ a : IdealArc S, a.inner = (H ∘ ex) '' Ioo (f i) (nxt i) := fun i => by
    obtain ⟨a, ha, -, -⟩ := exists_idealArc_of_boundary_path
      (γ := fun t => H (ex (par i t)))
      (hc.comp (by fun_prop) fun t _ => hexc _)
      (by simpa [par] using hmk i)
      (by
        have : par i 1 = nxt i := by simp [par]
        rw [this]
        simp only [nxt]
        split_ifs with h
        exacts [hmk _, hper ▸ hmk _])
      (fun s hs t ht h => by
        have e := hexInj (hmem i _ (hpar i s hs)) (hmem i _ (hpar i t ht))
          (hbij.injOn (hexc _) (hexc _) h)
        exact mul_right_cancel₀ (sub_ne_zero.2 (hlt i).1.ne') (add_left_cancel e))
      fun t ht => ⟨hexb _, hgap i _ (hpar i t ht)⟩
    refine ⟨a, ha.trans ?_⟩
    rw [← hsurj, image_image]
    rfl
  choose a ha using hexist
  refine ⟨A.card, a, fun i => ?_, fun i j hij => ?_, fun x hx => ?_⟩
  · rw [IdealArc.IsBoundary, ha]
    rintro _ ⟨θ, -, rfl⟩
    exact hexb θ
  · simp only [ha, Set.disjoint_left]
    rintro _ ⟨θ, hθ, rfl⟩ ⟨θ', hθ', h⟩
    obtain rfl := hexInj (hmem j _ hθ') (hmem i _ hθ) (hbij.injOn (hexc _) (hexc _) h)
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact absurd (hnext i j h') (not_le.2 (hθ'.1.trans hθ.2))
    · exact absurd (hnext j i h') (not_le.2 (hθ.1.trans hθ'.2))
  · set θ := toIcoMod Real.two_pi_pos base (Complex.arg (ζ x))
    have hθ : θ ∈ Ico base top := toIcoMod_mem_Ico _ _ _
    have hex : H (ex θ) = x := by
      have h : ex θ = ζ x := by
        rw [← harg x hx.1]
        exact congrArg Subtype.val (Circle.periodic_exp.sub_zsmul_eq _)
      rw [h, hζp]
    obtain ⟨i, hi, hmax⟩ : ∃ i, f i ≤ θ ∧ ∀ j, f j ≤ θ → j ≤ i := by
      have hs : (Finset.univ.filter fun j => f j ≤ θ).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hθ.1⟩⟩
      exact ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hs)).2,
        fun j hj => Finset.le_max' _ _ (by simpa using hj)⟩
    refine mem_iUnion.2 ⟨i, (ha i).symm ▸ ⟨θ, ⟨hi.lt_of_ne fun e => hx.2 ?_, ?_⟩, hex⟩⟩
    · rw [← hex, ← e]
      exact hmk i
    · simp only [nxt]
      split_ifs with h
      · exact lt_of_not_ge fun h' => absurd (hmax _ h') (by simp [Fin.le_def])
      · exact hθ.2

end Canon.MarkedSurface

end
