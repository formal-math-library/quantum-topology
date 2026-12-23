import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Column
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.ColumnDescent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.ColumnPatch
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.OneLine

/-!
# No column is negative on all its lines

At a least frame, if pieces free of lines have no pockets without discs and below each arc at a
level that leaves the boxes lies a suture outside them, no column of slide charts has pockets at
all its lines just below a level: the column would lower the frame.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_not_pocket`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P}
  {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}

/-- **No column is negative on all its lines**, if pieces free of lines have no pockets without
discs and below each arc at a level that leaves the boxes lies a suture outside them. -/
theorem IsSlid.exists_not_pocket (h : S.IsSlid F₂ G σ ψ φ) (hret : S.NoReturn)
    (hleast : F.IsLeast φ) (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) (hn : P.HasNormalRim φ)
    (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hlab : Finset.univ.val.map F₂.label = Finset.univ.val.map F.label)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hslopes : ∀ b, (S.slopes b).Nonempty)
    (hcollar : ∀ b, ∃ m₀ H, F.IsSquareCollar φ (S.baseSquare b)
      (S.chart b '' {p | p.1.im = 0 ∧ p.1.re ∈ Icc 1 (S.reach b) ∧ p.2 = S.arc b p.1.re})
      (S.belowTop b m₀ ∪ S.topArc b m₀) (S.topArc b m₀) H)
    (hlit : ∀ y, (∀ b, ∀ m ∈ S.slopes b, ∀ x ∈ Ioo 0 (S.top b), x ∉ S.levels b →
      S.point b m (5 / 2, x) ∉ F₂.openPiece φ y) →
      ∀ (s τ : ℝ) (R : Set N), F₂.IsPocket φ y s τ R →
        ¬ Disjoint R (discSet P F₂.core F₂.disc))
    (hbelow : ∀ b, ∀ m ∈ S.slopes b, ∀ l ∈ S.levels b,
      ((S.levelArc F₂ φ b m l ∩ P.edge) \ S.boxes).Nonempty →
      ((S.belowSide F₂ φ b m l ∩ P.sutures) \ S.boxes).Nonempty)
    {b : S.Index} {x₀ hi : ℝ}
    (hgap : 0 < x₀ ∧ x₀ < hi ∧ hi ∈ S.levels b ∧ ∀ x ∈ S.levels b, x ∉ Ico x₀ hi) :
    ∃ m ∈ S.slopes b, ∀ (s τ : ℝ) (R : Set N),
      ¬ F₂.IsPocket φ (S.point b m (5 / 2, x₀)) s τ R := by
  by_contra! hall
  obtain ⟨b, x, hi, s, τ, R, hgap, hR⟩ :=
    h.exists_own_column hN hm hE hchild hplanar hret hgap hall
  obtain ⟨hx, hxhi, hhi, hlev⟩ := hgap
  have hxI : x ∈ Ioo 0 (S.top b) :=
    ⟨hx, hxhi.trans_le ((S.isSlideChart b).top_mem.2 hi hhi).2.1⟩
  have hxl : x ∉ S.levels b := fun hL => hlev x hL ⟨le_rfl, hxhi⟩
  have hone : ∀ m ∈ S.slopes b, ∀ m' ∈ S.slopes b, m' ≠ m →
      S.point b m' (5 / 2, x) ∉ F₂.openPiece φ (S.point b m (5 / 2, x)) := fun m hm m' hm' =>
    h.openPiece_ne_of_forall_isPocket hxI hxl (fun e he => ⟨_, _, _, (hR e he).1⟩) hm hm'
  have hown : ∀ m ∈ S.slopes b, ∀ b', ∀ m' ∈ S.slopes b', ∀ y ∈ Ioo 0 (S.top b'),
      y ∉ S.levels b' → S.point b' m' (5 / 2, y) ∈ closure (R m) →
      b' = b ∧ ∀ l ∈ S.levels b', l ∉ Ioo (min y x) (max y x) := by
    intro m hm b' m' hm' y hy hyl hmem
    obtain ⟨rfl, hy'⟩ := (hR m hm).2 b' m' hm' y hy hyl hmem
    exact ⟨rfl, hy'⟩
  obtain ⟨F', hF'⟩ := h.exists_leadingLT_of_column h.isSheet hN hm hP hne hE hchild hinc hlab
    hplanar hret hslopes ⟨hx, hxhi, hhi, hlev⟩ (fun m hm => (hR m hm).1) hone
    (fun m hm₁ => h.closure_pocket_inter_discSet_subset hN hm hE hchild hlit hm₁ hxI hxl
      (hR m hm₁).1 (hown m hm₁))
    (fun m hm₁ => h.patch_inter_discSet_subset hm₁ hxI hxl (hR m hm₁).1 (hone m hm₁) (hown m hm₁)
      hleast hN hm hP hne hE hinc hslopes hplanar hcollar hret hn hchild hhi hxhi
      fun k hk => hlev k hk)
    (fun m hm => hbelow b m hm hi hhi)
  exact hleast.not_lower F' hF'

end Canon.Sutured.Frame.Slides

end
