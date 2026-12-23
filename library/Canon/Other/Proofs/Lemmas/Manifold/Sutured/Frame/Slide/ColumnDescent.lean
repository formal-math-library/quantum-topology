import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.LevelSides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.PocketColumn

/-!
# Columns of negative lines

A pocket of a line that holds a line of another column holds all its column. These lines have
pockets inside, with fewer pieces. So if some column is negative on all lines, so is one whose
pockets hold no line of another.

## Main results

* `Canon.Sutured.Frame.Slides.IsSlid.exists_own_column`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.Slides

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {S : F.Slides φ} {F₂ : Frame O P}
  {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {σ : Fin F₂.card ≃ Fin F.card} {ψ : N → ℝ}

omit [SigmaCompactSpace N] in
/-- A pocket that holds a point of a line of another column holds all the column at its height. -/
private theorem IsSlid.column_subset (h : S.IsSlid F₂ G σ ψ φ)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hret : S.NoReturn) {b b' : S.Index} {m m' x₀ x s τ : ℝ} {R : Set N}
    (hm : m ∈ S.slopes b) (hx₀ : x₀ ∈ Ioo 0 (S.top b))
    (hR : F₂.IsPocket φ (S.point b m (5 / 2, x₀)) s τ R) (hm' : m' ∈ S.slopes b')
    (hx : x ∈ Ioo 0 (S.top b')) (hxl : x ∉ S.levels b')
    (hmem : S.point b' m' (5 / 2, x) ∈ closure R)
    (hother : ¬(b' = b ∧ ∀ l ∈ S.levels b, l ∉ Ioo (min x x₀) (max x x₀))) :
    ∀ n ∈ S.slopes b', S.point b' n (5 / 2, x) ∈ R := by
  have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2, (S.top_mem_Ioo b').2]⟩
  have hfree : ∀ n ∈ S.slopes b',
      S.point b' n (5 / 2, x) ∉ F₂.openPiece φ (S.point b m (5 / 2, x₀)) := fun n hn hmem' => by
    obtain ⟨hb, hiff⟩ := h.eq_of_point_mem_openPiece hplanar hret hm hn hx₀ hx1 hmem'
    refine hother ⟨hb, fun l hl hlm => ?_⟩
    rcases le_total x x₀ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hlm
      exact ((hiff l hl).2 hlm.1).not_gt hlm.2
    · rw [min_eq_right hle, max_eq_left hle] at hlm
      exact ((hiff l hl).1 hlm.1).not_gt hlm.2
  have hcut := h.point_mem_openCut hm' ⟨hx.1, hx1.2⟩ hxl
  have hmR : S.point b' m' (5 / 2, x) ∈ R :=
    (hR.closure_inter_openCut h.isSheet.contMDiff.continuous ⟨hmem, hcut.2⟩).resolve_right
      (hfree m' hm')
  exact fun n hn => h.point_mem_pocket hn hm' hx hxl hR hfree hmR

/-- If some column is negative on all lines, so is one whose pockets hold no line of another. -/
theorem IsSlid.exists_own_column [SimplyConnectedSpace N] (h : S.IsSlid F₂ G σ ψ φ)
    (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge) (hchild : ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.sutures.Nonempty)
    (hplanar : ∀ b, ∀ z ∈ S.baseSquare b, φ z = 1 →
      (connectedComponentIn (S.baseSquare b ∩ φ ⁻¹' {1}) z ∩ P.edge).Nonempty)
    (hret : S.NoReturn) {b : S.Index} {x₀ hi : ℝ}
    (hgap : 0 < x₀ ∧ x₀ < hi ∧ hi ∈ S.levels b ∧ ∀ x ∈ S.levels b, x ∉ Ico x₀ hi)
    (hall : ∀ m ∈ S.slopes b, ∃ (s τ : ℝ) (R : Set N),
      F₂.IsPocket φ (S.point b m (5 / 2, x₀)) s τ R) :
    ∃ (b' : S.Index) (x₁ hi' : ℝ) (s τ : ℝ → ℝ) (R : ℝ → Set N),
      (0 < x₁ ∧ x₁ < hi' ∧ hi' ∈ S.levels b' ∧ ∀ x ∈ S.levels b', x ∉ Ico x₁ hi') ∧
      ∀ m ∈ S.slopes b', F₂.IsPocket φ (S.point b' m (5 / 2, x₁)) (s m) (τ m) (R m) ∧
        ∀ b'', ∀ m' ∈ S.slopes b'', ∀ x ∈ Ioo 0 (S.top b''), x ∉ S.levels b'' →
          S.point b'' m' (5 / 2, x) ∈ closure (R m) →
          b'' = b' ∧ ∀ l ∈ S.levels b', l ∉ Ioo (min x x₁) (max x x₁) := by
  set T := discSet P F₂.core F₂.disc ∩ P.openCut φ
  let pieces : Set N → ℕ := fun R => {C ∈ F₂.openPiece φ '' T | C ⊆ R}.ncard
  choose! s τ R hR using hall
  suffices key : ∀ (n : ℕ) (b : S.Index) (x₀ hi : ℝ) (s τ : ℝ → ℝ) (R : ℝ → Set N),
      (0 < x₀ ∧ x₀ < hi ∧ hi ∈ S.levels b ∧ ∀ x ∈ S.levels b, x ∉ Ico x₀ hi) →
      (∀ m ∈ S.slopes b,
        F₂.IsPocket φ (S.point b m (5 / 2, x₀)) (s m) (τ m) (R m) ∧ pieces (R m) ≤ n) → _ from
    key ((S.slopes b).sup fun m => pieces (R m)) b x₀ hi s τ R hgap fun m hm' =>
      ⟨hR m hm', Finset.le_sup (f := fun m => pieces (R m)) hm'⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b x₀ hi s τ R hgap hR
  by_cases hown : ∀ m ∈ S.slopes b, ∀ b'', ∀ m' ∈ S.slopes b'', ∀ x ∈ Ioo 0 (S.top b''),
      x ∉ S.levels b'' → S.point b'' m' (5 / 2, x) ∈ closure (R m) →
      b'' = b ∧ ∀ l ∈ S.levels b, l ∉ Ioo (min x x₀) (max x x₀)
  · exact ⟨b, x₀, hi, s, τ, R, hgap, fun m hm' => ⟨(hR m hm').1, hown m hm'⟩⟩
  push Not at hown
  obtain ⟨m, hm', b', m', hm'', x, hx, hxl, hmem, hother⟩ := hown
  have hx₀ : x₀ ∈ Ioo 0 (S.top b) :=
    ⟨hgap.1, hgap.2.1.trans_le ((S.isSlideChart b).top_mem.2 hi hgap.2.2.1).2.1⟩
  have hcol := h.column_subset hplanar hret hm' hx₀ (hR m hm').1 hm'' hx hxl hmem
    fun ⟨hb, hl⟩ => by obtain ⟨l, hl₁, hl₂⟩ := hother hb; exact hl l hl₁ hl₂
  have hx1 : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, (S.top_mem_Ioo b').2]⟩
  have hnew : ∀ k ∈ S.slopes b', ∃ s' τ' R',
      F₂.IsPocket φ (S.point b' k (5 / 2, x)) s' τ' R' ∧ pieces R' < pieces (R m) := fun k hk => by
    obtain ⟨s', τ', R', hR', -, -, hlt⟩ :=
      h.isTransversal.exists_smaller_pocket h.isSheet hN hm hE hchild
      (hR m hm').1 (hcol k hk) (h.point_mem_openCut hk hx1 hxl).1
    exact ⟨s', τ', R', hR', hlt⟩
  choose! s' τ' R' hR' using hnew
  obtain ⟨hi', hhi', hmin⟩ := ((S.levels b').filter (x < ·)).exists_min_image id
    ⟨S.top b', Finset.mem_filter.2 ⟨(S.isSlideChart b').top_mem.1, hx.2⟩⟩
  obtain ⟨hhi, hxhi⟩ := Finset.mem_filter.1 hhi'
  refine ih (pieces (R m) - 1) ?_ b' x hi' s' τ' R'
    ⟨hx.1, hxhi, hhi, fun l hl hlx => (hmin l (Finset.mem_filter.2
      ⟨hl, hlx.1.lt_of_ne fun he => hxl (he ▸ hl)⟩)).not_gt hlx.2⟩
    fun k hk => ⟨(hR' k hk).1, Nat.le_sub_one_of_lt (hR' k hk).2⟩
  have := (hR m hm').2
  have := (hR' m' hm'').2
  omega

end Canon.Sutured.Frame.Slides

end
