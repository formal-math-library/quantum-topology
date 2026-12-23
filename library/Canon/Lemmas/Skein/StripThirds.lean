/-
The cut of the strip into three strips along two vertical lines.
-/
import Canon.Skein.Splitting
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.StripJointTransverse

/-!
# Three strips glued to one

The maps `(x, y) ↦ ((x + i) / 3, y)`, `i = 0, 1, 2`, of the strip `[0, 1] × ℝ` onto its three
thirds cut the strip along the two vertical lines `x = 1 / 3` and `x = 2 / 3`: a family of cuts
(`Skein.IsCutFamily`) with two different cuts.

## Main definitions and results

* `Skein.isCutFamily_of_isClosedEmbedding`: finitely many closed embeddings that cover a surface
  and overlap only in boundary points cut the surface.
* `Skein.Bigon.stripThird`: the map of the strip onto its `i`-th third.
* `Skein.Bigon.isCutFamily_stripThird`: the three maps cut the strip.
* `Skein.Bigon.stripThird_image_connectedComponentIn`,
  `Skein.Bigon.exists_stripThird_image_eq_vLine`: the cuts are the vertical lines at `1 / 3` and
  `2 / 3`.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [TopologicalSpace S₀] [ChartedSpace H S₀]

/-- Finitely many closed embeddings of a surface `S₀` into a surface `S` that cover `S`, two
different ones overlapping only in images of boundary points, cut `S` into copies of `S₀`. -/
theorem isCutFamily_of_isClosedEmbedding {F : Type*} [Finite F] {χ : F → S₀ → S}
    (hemb : ∀ f, Topology.IsClosedEmbedding (χ f)) (hcov : ∀ s, ∃ f x, χ f x = s)
    (hb : ∀ f g x y, f ≠ g → χ f x = χ g y → x ∈ I.boundary S₀ ∧ y ∈ I.boundary S₀) :
    IsCutFamily I χ := by
  refine ⟨?_, fun f g x y h => ?_⟩
  · refine IsClosedMap.isQuotientMap ?_ ?_ ?_
    · intro C hC
      have hC' := isClosed_sigma_iff.1 hC
      have himg : Sigma.uncurry χ '' C = ⋃ f, χ f '' (Sigma.mk (β := fun _ : F => S₀) f ⁻¹' C) := by
        ext z
        simp only [mem_image, mem_iUnion, mem_preimage]
        constructor
        · rintro ⟨⟨f, x⟩, hx, rfl⟩
          exact ⟨f, x, hx, rfl⟩
        · rintro ⟨f, x, hx, rfl⟩
          exact ⟨⟨f, x⟩, hx, rfl⟩
      rw [himg]
      exact isClosed_iUnion_of_finite fun f => (hemb f).isClosedMap _ (hC' f)
    · exact continuous_sigma fun f => (hemb f).continuous
    · intro s
      obtain ⟨f, x, h⟩ := hcov s
      exact ⟨⟨f, x⟩, h⟩
  · by_cases hfg : f = g
    · subst hfg
      exact Or.inl ⟨rfl, (hemb f).injective h⟩
    · exact Or.inr (hb f g x y hfg h)

end Embeddings

namespace Bigon

/-- The index of a third of the strip, as a real number, is at most `2`. -/
theorem fin_three_cast_le (i : Fin 3) : ((i : ℕ) : ℝ) ≤ 2 := by
  exact_mod_cast Nat.le_of_lt_succ i.2

/-- The map of the strip `[0, 1] × ℝ` onto its `i`-th third `[i / 3, (i + 1) / 3] × ℝ`:
`(x, y) ↦ ((x + i) / 3, y)`. -/
noncomputable def stripThird (i : Fin 3) (z : Icc (0 : ℝ) 1 × ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (⟨((z.1 : ℝ) + (i : ℕ)) / 3, by
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := fin_three_cast_le i
    constructor <;> linarith [z.1.2.1, z.1.2.2]⟩, z.2)

/-- The first coordinate of a point of the `i`-th third. -/
theorem stripThird_fst (i : Fin 3) (z : Icc (0 : ℝ) 1 × ℝ) :
    ((stripThird i z).1 : ℝ) = ((z.1 : ℝ) + (i : ℕ)) / 3 :=
  rfl

/-- The second coordinate of a point of the `i`-th third. -/
theorem stripThird_snd (i : Fin 3) (z : Icc (0 : ℝ) 1 × ℝ) : (stripThird i z).2 = z.2 :=
  rfl

/-- The map of the strip onto its `i`-th third is a closed embedding. -/
theorem isClosedEmbedding_stripThird (i : Fin 3) : Topology.IsClosedEmbedding (stripThird i) := by
  have hmem : ∀ t : Icc (0 : ℝ) 1, ((t : ℝ) + (i : ℕ)) / 3 ∈ Icc (0 : ℝ) 1 := fun t => by
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 := fin_three_cast_le i
    constructor <;> linarith [t.2.1, t.2.2]
  have hf : Continuous (fun t : Icc (0 : ℝ) 1 =>
      (⟨((t : ℝ) + (i : ℕ)) / 3, hmem t⟩ : Icc (0 : ℝ) 1)) :=
    Continuous.subtype_mk (by fun_prop) _
  have hinj : Function.Injective (fun t : Icc (0 : ℝ) 1 =>
      (⟨((t : ℝ) + (i : ℕ)) / 3, hmem t⟩ : Icc (0 : ℝ) 1)) := by
    intro s t h
    have e := congrArg Subtype.val h
    simp only at e
    exact Subtype.ext (by linarith)
  exact (hf.isClosedEmbedding hinj).prodMap (Homeomorph.refl ℝ).isClosedEmbedding

/-- The three thirds cover the strip. -/
theorem exists_stripThird_eq (z : Icc (0 : ℝ) 1 × ℝ) : ∃ i w, stripThird i w = z := by
  obtain ⟨⟨x, hx0, hx1⟩, y⟩ := z
  by_cases h1 : x ≤ 1 / 3
  · refine ⟨0, (⟨3 * x, by constructor <;> linarith⟩, y), Prod.ext (Subtype.ext ?_) rfl⟩
    simp [stripThird]
  · by_cases h2 : x ≤ 2 / 3
    · refine ⟨1, (⟨3 * x - 1, by constructor <;> linarith⟩, y), Prod.ext (Subtype.ext ?_) rfl⟩
      simp [stripThird]
    · refine ⟨2, (⟨3 * x - 2, by constructor <;> linarith⟩, y), Prod.ext (Subtype.ext ?_) rfl⟩
      simp [stripThird]

/-- Two different thirds of the strip meet only along boundary lines of the two copies. -/
theorem mem_boundary_of_stripThird_eq {i j : Fin 3} (hij : i ≠ j) {z w : Icc (0 : ℝ) 1 × ℝ}
    (h : stripThird i z = stripThird j w) :
    z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
      w ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
  have e : ((z.1 : ℝ) + (i : ℕ)) / 3 = ((w.1 : ℝ) + (j : ℕ)) / 3 :=
    congrArg (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) h
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h' => hij (Fin.ext h')
  rw [mem_boundary_strip_iff, mem_boundary_strip_iff]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
    exact ⟨Or.inr (by linarith [z.1.2.2, w.1.2.1]), Or.inl (by linarith [z.1.2.2, w.1.2.1])⟩
  · have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hlt
    exact ⟨Or.inl (by linarith [z.1.2.1, w.1.2.2]), Or.inr (by linarith [z.1.2.1, w.1.2.2])⟩

/-- **Three strips glued to one.**  The maps of the strip onto its three thirds cut the strip
along the vertical lines `x = 1 / 3` and `x = 2 / 3`. -/
theorem isCutFamily_stripThird : IsCutFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) stripThird :=
  isCutFamily_of_isClosedEmbedding isClosedEmbedding_stripThird exists_stripThird_eq
    fun _ _ _ _ hij h => mem_boundary_of_stripThird_eq hij h

/-- The image of a vertical line of the strip under the map onto the `i`-th third. -/
theorem stripThird_image_vLine (i : Fin 3) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    stripThird i '' vLine a = vLine ((a + (i : ℕ)) / 3) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    show ((w.1 : ℝ) + (i : ℕ)) / 3 = (a + (i : ℕ)) / 3
    rw [show (w.1 : ℝ) = a from hw]
  · intro hz
    refine ⟨(⟨a, ha⟩, z.2), rfl, Prod.ext (Subtype.ext ?_) rfl⟩
    exact (show (z.1 : ℝ) = (a + (i : ℕ)) / 3 from hz).symm

/-- The image of a boundary line of the strip under the map onto the `i`-th third is the vertical
line through the image of any of its points. -/
theorem stripThird_image_connectedComponentIn_eq (i : Fin 3) {x : Icc (0 : ℝ) 1 × ℝ}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    stripThird i ''
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x =
      vLine (((x.1 : ℝ) + (i : ℕ)) / 3) := by
  rw [connectedComponentIn_boundary_strip hx]
  exact stripThird_image_vLine i x.1.2

/-- **The cuts of the three thirds of the strip.**  A boundary line of the strip which the map
onto a third does not send to the boundary is sent to the vertical line `x = 1 / 3` or to the
vertical line `x = 2 / 3`. -/
theorem stripThird_image_connectedComponentIn (i : Fin 3) {x : Icc (0 : ℝ) 1 × ℝ}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hi : stripThird i x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    stripThird i ''
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x =
          vLine (1 / 3) ∨
      stripThird i ''
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x =
          vLine (2 / 3) := by
  rw [stripThird_image_connectedComponentIn_eq i hx]
  have hx' := (mem_boundary_strip_iff x).1 hx
  rw [mem_boundary_strip_iff, stripThird_fst] at hi
  have hcases : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by
    have := i.2
    omega
  rcases hx' with h | h <;> rcases hcases with h' | h' | h'
  · exact absurd (Or.inl (by rw [h, h']; norm_num)) hi
  · left
    rw [h, h']
    norm_num
  · right
    rw [h, h']
    norm_num
  · left
    rw [h, h']
    norm_num
  · right
    rw [h, h']
    norm_num
  · exact absurd (Or.inr (by rw [h, h']; norm_num)) hi

/-- **Both lines are cuts.**  The first two thirds of the strip send the right boundary line of
the strip, which is not sent to the boundary, onto the vertical lines `x = 1 / 3` and
`x = 2 / 3`. -/
theorem exists_stripThird_image_eq_vLine {i : Fin 3} (hi : (i : ℕ) ≤ 1) :
    ∃ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      stripThird i x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
      stripThird i ''
          connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x =
        vLine ((1 + ((i : ℕ) : ℝ)) / 3) := by
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hi
  have hx : ((⟨1, right_mem_Icc.2 zero_le_one⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 (Or.inr rfl)
  refine ⟨_, hx, ?_, stripThird_image_connectedComponentIn_eq i hx⟩
  rw [mem_boundary_strip_iff, stripThird_fst]
  show ¬ (((1 : ℝ) + (i : ℕ)) / 3 = 0 ∨ ((1 : ℝ) + (i : ℕ)) / 3 = 1)
  rintro (h | h) <;> linarith

end Bigon

end Skein
