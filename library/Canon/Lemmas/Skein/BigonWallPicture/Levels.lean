/-
The levels of a picture of legs and a middle part at a wall of the box.
-/
import Canon.Lemmas.Skein.BigonWallPicture.Legs
import Canon.Lemmas.Tangle.CurveLevels

/-!
# The levels of a picture of legs and a middle part

Near a wall of the box the pictures of the boundary relators are legs and one more piece between
two of them: a turn, or two legs which cross.  This file reads the levels of a tangle whose
image is, near a level, the legs over a list `E₀ ++ E₁` and a set `K` between the legs over
`E₀` and those over `E₁`.

* `TangleB.exists_isStrandWord_of_curveList`, `TangleB.exists_isLevelWord_of_curveList`: a level
  read from a list of curves over the height.
* `Skein.Bigon.exists_isLevelWord_of_legs_mid`: a level at which `K` is finitely many curves
  over the height is regular, and its word has the length of the number of legs and curves.
* `Skein.Bigon.exists_isStrandWord_of_legs_node`: at a level at which `K` lies over one point
  of the plane, the strands on the left of this point and on its right have words, of the
  lengths of `E₀` and `E₁`.
* `Skein.Bigon.exists_isLayerAt_of_legs_node`: if this point is a node of the diagram, the
  level reads as a slab.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- **A level read from a list of curves, in a window.**  The form of
`TangleB.exists_isStrandWord_of_curves` for a list of curves over the height. -/
theorem exists_isStrandWord_of_curveList (T : TangleB a c) {x₀ x₁ z : ℝ}
    (Γ : List (ℝ → ℝ × ℝ × ℝ)) (hγ : ∀ γ ∈ Γ, DifferentiableAt ℝ γ z)
    (hγz : ∀ γ ∈ Γ, ∀ᶠ z' in 𝓝 z, (γ z').2.2 = z')
    (hmem : ∀ γ ∈ Γ, ∀ᶠ z' in 𝓝 z, γ z' ∈ T.carrier)
    (hwin : ∀ γ ∈ Γ, x₀ < (γ z).1 ∧ (γ z).1 < x₁)
    (hcar : ∀ q ∈ T.carrier, q.2.2 = z → x₀ < q.1 → q.1 < x₁ → ∃ γ ∈ Γ, q = γ z)
    (hord : Γ.Pairwise fun γ γ' => (γ z).1 < (γ' z).1) :
    ∃ l : List Bool, l.length = Γ.length ∧ T.IsStrandWord x₀ x₁ z l := by
  refine T.exists_isStrandWord_of_curves (fun k : Fin Γ.length => Γ.get k)
    (fun k => hγ _ (List.get_mem _ _)) (fun k => hγz _ (List.get_mem _ _))
    (fun k => hmem _ (List.get_mem _ _)) (fun k => hwin _ (List.get_mem _ _)) ?_ ?_
  · intro q hq hz h0 h1
    obtain ⟨γ, hγ', rfl⟩ := hcar q hq hz h0 h1
    obtain ⟨k, hk⟩ := List.get_of_mem hγ'
    exact ⟨k, by rw [hk]⟩
  · intro i j hij
    exact List.pairwise_iff_get.1 hord i j hij

/-- **A level read from a list of curves.**  The form of `TangleB.exists_isLevelWord_of_curves`
for a list of curves over the height. -/
theorem exists_isLevelWord_of_curveList (T : TangleB a c) {z : ℝ}
    (Γ : List (ℝ → ℝ × ℝ × ℝ)) (hγ : ∀ γ ∈ Γ, DifferentiableAt ℝ γ z)
    (hγz : ∀ γ ∈ Γ, ∀ᶠ z' in 𝓝 z, (γ z').2.2 = z')
    (hmem : ∀ γ ∈ Γ, ∀ᶠ z' in 𝓝 z, γ z' ∈ T.carrier)
    (hcar : ∀ q ∈ T.carrier, q.2.2 = z → ∃ γ ∈ Γ, q = γ z)
    (hord : Γ.Pairwise fun γ γ' => (γ z).1 < (γ' z).1) :
    ∃ l : List Bool, l.length = Γ.length ∧ T.IsLevelWord 0 T.width z l := by
  refine T.exists_isLevelWord_of_curves (fun k : Fin Γ.length => Γ.get k)
    (fun k => hγ _ (List.get_mem _ _)) (fun k => hγz _ (List.get_mem _ _))
    (fun k => hmem _ (List.get_mem _ _)) ?_ ?_
  · intro q hq hz
    obtain ⟨γ, hγ', rfl⟩ := hcar q hq hz
    obtain ⟨k, hk⟩ := List.get_of_mem hγ'
    exact ⟨k, by rw [hk]⟩
  · intro i j hij
    exact List.pairwise_iff_get.1 hord i j hij

end TangleB

namespace Skein.Bigon

variable {a c : ℕ}

/-- **A regular level of legs and a middle group of curves.**  Let the image of the tangle `T`
be, near the level `z`, the legs over `E₀ ++ E₁` and a set `K` which at this level is the
curves of the list `mid`, in order and between the legs over `E₀` and those over `E₁`.  Then
the level `z` is regular and reads a word of the length of the number of legs and curves. -/
theorem exists_isLevelWord_of_legs_mid {T : TangleB a c} {E₀ E₁ : List (ℝ × ℝ)}
    {K : Set (ℝ × ℝ × ℝ)} {mid : List (ℝ → ℝ × ℝ × ℝ)} {z : ℝ} (hE : IsOrdered (E₀ ++ E₁))
    (hcar : ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ K))
    (hd : ∀ γ ∈ mid, DifferentiableAt ℝ γ z) (hγz : ∀ γ ∈ mid, ∀ᶠ z' in 𝓝 z, (γ z').2.2 = z')
    (hK : ∀ γ ∈ mid, ∀ᶠ z' in 𝓝 z, γ z' ∈ K) (hKz : ∀ p ∈ K, p.2.2 = z → ∃ γ ∈ mid, p = γ z)
    (hord : mid.Pairwise fun γ γ' => (γ z).1 < (γ' z).1)
    (hl : ∀ e ∈ E₀, ∀ γ ∈ mid, (legPt e z).1 < (γ z).1)
    (hr : ∀ e ∈ E₁, ∀ γ ∈ mid, (γ z).1 < (legPt e z).1) :
    ∃ l, l.length = E₀.length + mid.length + E₁.length ∧ T.IsLevelWord 0 T.width z l := by
  have hE' := List.pairwise_append.1 hE
  have hleg : ∀ e ∈ E₀ ++ E₁, ∀ᶠ z' in 𝓝 z, legPt e z' ∈ T.carrier := fun e he => by
    filter_upwards [hcar] with z' hz'
    exact (hz' _ rfl).2 (Or.inl (legPt_mem_legs he z'))
  have h1 : ∀ γ ∈ E₀.map legPt ++ (mid ++ E₁.map legPt), DifferentiableAt ℝ γ z := by
    intro γ hγ
    rcases List.mem_append.1 hγ with h | h
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
      exact (contDiff_legPt e).differentiable (by simp) z
    rcases List.mem_append.1 h with h | h
    · exact hd γ h
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
      exact (contDiff_legPt e).differentiable (by simp) z
  have h2 : ∀ γ ∈ E₀.map legPt ++ (mid ++ E₁.map legPt), ∀ᶠ z' in 𝓝 z, (γ z').2.2 = z' := by
    intro γ hγ
    rcases List.mem_append.1 hγ with h | h
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
      exact Eventually.of_forall fun _ => rfl
    rcases List.mem_append.1 h with h | h
    · exact hγz γ h
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
      exact Eventually.of_forall fun _ => rfl
  have h3 : ∀ γ ∈ E₀.map legPt ++ (mid ++ E₁.map legPt), ∀ᶠ z' in 𝓝 z, γ z' ∈ T.carrier := by
    intro γ hγ
    rcases List.mem_append.1 hγ with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact hleg e (List.mem_append_left _ he)
    rcases List.mem_append.1 h with h | h
    · filter_upwards [hcar, hγz γ h, hK γ h] with z' hz' h1 h2
      exact (hz' _ h1).2 (Or.inr h2)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact hleg e (List.mem_append_right _ he)
  have h4 : ∀ q ∈ T.carrier, q.2.2 = z →
      ∃ γ ∈ E₀.map legPt ++ (mid ++ E₁.map legPt), q = γ z := by
    intro q hq hz
    rcases (hcar.self_of_nhds q hz).1 hq with ⟨e, he, hqe⟩ | hqK
    · rw [hz] at hqe
      rcases List.mem_append.1 he with he | he
      · exact ⟨legPt e, List.mem_append_left _ (List.mem_map_of_mem he), hqe⟩
      · exact ⟨legPt e, List.mem_append_right _ (List.mem_append_right _
          (List.mem_map_of_mem he)), hqe⟩
    · obtain ⟨γ, hγ, hqγ⟩ := hKz q hqK hz
      exact ⟨γ, List.mem_append_right _ (List.mem_append_left _ hγ), hqγ⟩
  have h5 : (E₀.map legPt ++ (mid ++ E₁.map legPt)).Pairwise
      fun γ γ' => (γ z).1 < (γ' z).1 := by
    refine List.pairwise_append.2 ⟨IsOrdered.pairwise_legPt hE'.1 z,
      List.pairwise_append.2 ⟨hord, IsOrdered.pairwise_legPt hE'.2.1 z, ?_⟩, ?_⟩
    · intro γ hγ γ' hγ'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hγ'
      exact hr e he γ hγ
    · intro γ hγ γ' hγ'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hγ
      rcases List.mem_append.1 hγ' with h | h
      · exact hl e he γ' h
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
        exact legPt_fst_lt (hE'.2.2 e he e' he').1 (hE'.2.2 e he e' he').2 z
  obtain ⟨l, hlen, hw⟩ := T.exists_isLevelWord_of_curveList _ h1 h2 h3 h4 h5
  exact ⟨l, by simp [hlen, add_assoc], hw⟩

/-- **The two sides of a node among legs.**  Let the image of the tangle `T` be, near the level
`z`, the legs over `E₀ ++ E₁` and a set `K` which at this level lies over the abscissa `x`,
on the right of the legs over `E₀` and on the left of those over `E₁`.  Then the strands of the
level on the left of `x` have a word of the length of `E₀`, and those on its right have a word
of the length of `E₁`. -/
theorem exists_isStrandWord_of_legs_node {T : TangleB a c} {E₀ E₁ : List (ℝ × ℝ)}
    {K : Set (ℝ × ℝ × ℝ)} {z x : ℝ} (hE : IsOrdered (E₀ ++ E₁))
    (hcar : ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ K))
    (hl : ∀ e ∈ E₀, (legPt e z).1 < x) (hr : ∀ e ∈ E₁, x < (legPt e z).1)
    (hK : ∀ p ∈ K, p.2.2 = z → p.1 = x) :
    ∃ L R, L.length = E₀.length ∧ R.length = E₁.length ∧ T.IsStrandWord 0 x z L ∧
      T.IsStrandWord x T.width z R := by
  have hE' := List.pairwise_append.1 hE
  have hleg : ∀ e ∈ E₀ ++ E₁, ∀ᶠ z' in 𝓝 z, legPt e z' ∈ T.carrier := fun e he => by
    filter_upwards [hcar] with z' hz'
    exact (hz' _ rfl).2 (Or.inl (legPt_mem_legs he z'))
  have hbox : ∀ e ∈ E₀ ++ E₁, 0 < (legPt e z).1 ∧ (legPt e z).1 < T.width := fun e he => by
    obtain ⟨j, hj, e'⟩ := (T.carrier_eq_image_jets ▸ (hleg e he).self_of_nhds :
      legPt e z ∈ Prod.fst '' T.jets)
    rw [← e']
    exact T.fst_mem_Ioo_of_mem_jets hj
  have hpt : ∀ q ∈ T.carrier, q.2.2 = z → q.1 ≠ x → ∃ e ∈ E₀ ++ E₁, q = legPt e z := by
    intro q hq hz hx
    rcases (hcar.self_of_nhds q hz).1 hq with ⟨e, he, hqe⟩ | hqK
    · exact ⟨e, he, hz ▸ hqe⟩
    · exact absurd (hK q hqK hz) hx
  obtain ⟨L, hL, hLw⟩ := T.exists_isStrandWord_of_curveList (x₀ := 0) (x₁ := x) (z := z)
    (E₀.map legPt)
    (fun γ hγ => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hγ
      exact (contDiff_legPt e).differentiable (by simp) z)
    (fun γ hγ => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hγ
      exact Eventually.of_forall fun _ => rfl)
    (fun γ hγ => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hγ
      exact hleg e (List.mem_append_left _ he))
    (fun γ hγ => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hγ
      exact ⟨(hbox e (List.mem_append_left _ he)).1, hl e he⟩)
    (fun q hq hz h0 h1 => by
      obtain ⟨e, he, rfl⟩ := hpt q hq hz h1.ne
      rcases List.mem_append.1 he with he | he
      · exact ⟨legPt e, List.mem_map_of_mem he, rfl⟩
      · exact absurd h1 (hr e he).not_gt)
    (IsOrdered.pairwise_legPt hE'.1 z)
  obtain ⟨R, hR, hRw⟩ := T.exists_isStrandWord_of_curveList (x₀ := x) (x₁ := T.width) (z := z)
    (E₁.map legPt)
    (fun γ hγ => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hγ
      exact (contDiff_legPt e).differentiable (by simp) z)
    (fun γ hγ => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hγ
      exact Eventually.of_forall fun _ => rfl)
    (fun γ hγ => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hγ
      exact hleg e (List.mem_append_right _ he))
    (fun γ hγ => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hγ
      exact ⟨hr e he, (hbox e (List.mem_append_right _ he)).2⟩)
    (fun q hq hz h0 h1 => by
      obtain ⟨e, he, rfl⟩ := hpt q hq hz h0.ne'
      rcases List.mem_append.1 he with he | he
      · exact absurd h0 (hl e he).not_gt
      · exact ⟨legPt e, List.mem_map_of_mem he, rfl⟩)
    (IsOrdered.pairwise_legPt hE'.2.1 z)
  exact ⟨L, R, by simpa using hL, by simpa using hR, hLw, hRw⟩

/-- **A level of legs with one node.**  In the situation of
`Skein.Bigon.exists_isStrandWord_of_legs_node`, if the point `(x, z)` of the plane is a node of
kind `g` of the diagram, then the level `z` reads as a slab with the generator `g`, with as
many strands on its left as `E₀` has points and as many on its right as `E₁`. -/
theorem exists_isLayerAt_of_legs_node {T : TangleB a c} {E₀ E₁ : List (ℝ × ℝ)}
    {K : Set (ℝ × ℝ × ℝ)} {z x : ℝ} {g : Gen TangleB.RibbonCat.sig}
    (hE : IsOrdered (E₀ ++ E₁))
    (hcar : ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ K))
    (hl : ∀ e ∈ E₀, (legPt e z).1 < x) (hr : ∀ e ∈ E₁, x < (legPt e z).1)
    (hK : ∀ p ∈ K, p.2.2 = z → p.1 = x) (hx0 : 0 < x) (hx1 : x < T.width)
    (hg : T.IsNode (x, z) g) :
    ∃ L R, L.length = E₀.length ∧ R.length = E₁.length ∧ T.IsLayerAt 0 T.width z ⟨L, g, R⟩ := by
  obtain ⟨L, R, hL, hR, hLw, hRw⟩ := exists_isStrandWord_of_legs_node hE hcar hl hr hK
  exact ⟨L, R, hL, hR, T.isClearLevel_zero_width z, x, hx0, hx1, hg, hLw, hRw⟩

end Skein.Bigon
