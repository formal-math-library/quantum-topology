/-
Attaching links in the four-sphere and in products of two spheres.
-/
import Canon.Lemmas.Published5.SphereSquareTubes
import Canon.Published5.Cerf.AttachingLink

/-!
# Examples of attaching links

The level of a Morse function on `S² × S²` about its lowest point, with solid tori about the
attaching circles of the two critical points of index two, and levels without solid tori in the
four-sphere and, with a handle of index one below it, in `S¹ × S³`.

## Main definitions

* `Published5.levelLink`: a level of a Morse function, with given solid tori.
* `Published5.SphereSquare.link`: the attaching link in `S² × S²`.
* `Published5.SphereLink.link`: the empty attaching link in `S⁴`.
* `Published5.OneHandleLink.link`: the empty attaching links in `S¹ × S³`.
-/

open Set Metric Export.Manifold Manifold Manifold.HandleModels Published5.Cerf
open scoped Manifold ContDiff

noncomputable section

namespace Published5

/-- The attaching link in a level of a Morse function on a closed manifold with given solid tori.
The critical points below the level have index at most one. -/
def levelLink {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]
    [IsManifold (𝓡 4) ∞ M] [CompactSpace M] {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x}
    (hpg : IsPseudoGradient 4 f X) {c : ℝ} (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c)
    (hi : ∀ p, IsCriticalPoint (𝓡 4) f p → f p < c → morseIndexB (𝓡 4) f p ≤ 1) {n : ℕ}
    {T : Fin n → ℝ × ℂ → M} (hT : IsTubeFamily (fun x => f x - c) T) : AttachingLink M where
  cut x := f x - c
  contMDiff_cut := hpg.isMorseFunction.contMDiff.sub contMDiff_const
  isRegularValue_cut := isRegularValue_sub_const hpg hc
  isCompact_nonpos := (isClosed_le (hpg.isMorseFunction.contMDiff.continuous.sub
    continuous_const) continuous_const).isCompact
  isNondegenerate_of_neg p hp _ := (isNondegenerateCriticalPointB_sub_const c).2
    (hpg.isMorseFunction.nondegenerate p ((isCriticalPoint_sub_const c).1 hp))
  index_le_one_of_neg p hp h := (morseIndexB_sub_const c).trans_le
    (hi p ((isCriticalPoint_sub_const c).1 hp) (sub_neg.1 h))
  numTubes := n
  tube := T
  isTubeFamily := hT

namespace SphereSquare

variable (v₁ v₂ : Sn 2)

/-- The two solid tori parametrise disjoint solid tori in the level. -/
theorem isTubeFamily_tube : IsTubeFamily (fun x => height v₁ v₂ x - 239 / 8)
    fun i => tube v₁ v₂ (finTwoEquiv i) := by
  refine ⟨fun i => contMDiff_tube v₁ v₂ _, fun i => tube_add_two_pi v₁ v₂ _, fun i p => ?_,
    fun i t w hw => mfderiv_tube_injective v₁ v₂ _ t w hw, fun i j s t w w' hw hw' h => ?_⟩
  · simp only [height_tube, sub_self]
  · have hij : i = j := finTwoEquiv.injective (eq_of_tube_eq v₁ v₂ h)
    subst hij
    exact ⟨rfl, tube_injective v₁ v₂ _ hw hw' h⟩

/-- The attaching link in the product of two spheres: in the three-sphere that bounds a ball about
the lowest point, with the attaching regions of two 2-handles. -/
def link : AttachingLink SphereSquare where
  cut x := height v₁ v₂ x - 239 / 8
  contMDiff_cut := (contMDiff_height v₁ v₂).sub contMDiff_const
  isRegularValue_cut := isRegularValue_height_sub v₁ v₂ (by norm_num)
  isCompact_nonpos := isCompact_height_sub_nonpos v₁ v₂ _
  isNondegenerate_of_neg := isNondegenerate_height_sub v₁ v₂ _
  index_le_one_of_neg := morseIndexB_height_sub_le_one v₁ v₂ (by norm_num)
  numTubes := 2
  tube i := tube v₁ v₂ (finTwoEquiv i)
  isTubeFamily := isTubeFamily_tube v₁ v₂

end SphereSquare

namespace SphereLink

variable (v : S4)

theorem isCriticalPoint_iff {x : S4} :
    IsCriticalPoint (𝓡 4) (sphereFun v 30) x ↔ x = v ∨ x = -v := by
  obtain ⟨hpg, hz, -⟩ := sphere_pseudoGradient v
  have hz' : sphereField v x = 0 ↔ x = v ∨ x = -v := Set.ext_iff.1 hz x
  rw [← hz']
  refine ⟨fun h => hpg.eq_zero x h, fun h => ?_⟩
  by_contra hn
  have h' := hpg.pos x hn
  rw [h, map_zero] at h'
  exact lt_irrefl _ h'

/-- The critical values are `0` and `30`. -/
theorem sphereFun_ne {c : ℝ} (hc : c ≠ 0 ∧ c ≠ 30) (p : S4)
    (hp : IsCriticalPoint (𝓡 4) (sphereFun v 30) p) : sphereFun v 30 p ≠ c := by
  rcases (isCriticalPoint_iff v).1 hp with rfl | rfl
  · rw [sphereFun_self]
    exact hc.2.symm
  · rw [sphereFun_neg]
    exact hc.1.symm

/-- The empty attaching link in the four-sphere, in the three-sphere half way up. -/
def link : AttachingLink S4 :=
  levelLink (sphere_pseudoGradient v).1 (c := 15) (sphereFun_ne v (by norm_num))
    (fun p hp h => by
      rcases (isCriticalPoint_iff v).1 hp with rfl | rfl
      · norm_num at h
      · rw [(sphere_pseudoGradient v).2.2.2]
        exact zero_le_one) (n := 0) (T := fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The four-sphere with this function has no critical point of index two. -/
theorem isEmpty_index_two :
    IsEmpty {q // IsCriticalPoint (𝓡 4) (sphereFun v 30) q ∧
      morseIndexB (𝓡 4) (sphereFun v 30) q = 2} := by
  obtain ⟨-, -, h4, h0⟩ := sphere_pseudoGradient v
  refine ⟨fun ⟨q, hq, hi⟩ => ?_⟩
  rcases (isCriticalPoint_iff v).1 hq with rfl | rfl
  · rw [h4] at hi
    norm_num at hi
  · rw [h0] at hi
    norm_num at hi

end SphereLink

namespace OneHandleLink

variable (v₁ : Sn 1) (v₃ : Sn 3)

theorem isCriticalPoint_iff {p : S1S3} :
    IsCriticalPoint (𝓡 4) (prodFun v₁ v₃) p ↔ (p.1 = v₁ ∨ p.1 = -v₁) ∧ (p.2 = v₃ ∨ p.2 = -v₃) := by
  obtain ⟨hpg, hz, -⟩ := prod_pseudoGradient v₁ v₃
  have hz' : prodField v₁ v₃ p = 0 ↔ _ := Set.ext_iff.1 hz p
  refine ⟨fun h => hz'.1 (hpg.eq_zero p h), fun h => ?_⟩
  by_contra hn
  have h' := hpg.pos p hn
  rw [hz'.2 h, map_zero] at h'
  exact lt_irrefl _ h'

/-- The critical points of index at most one are the lowest ones. -/
theorem cases_of_isCriticalPoint {p : S1S3} (hp : IsCriticalPoint (𝓡 4) (prodFun v₁ v₃) p) :
    (morseIndexB (𝓡 4) (prodFun v₁ v₃) p ≤ 1 ∧ prodFun v₁ v₃ p ≤ 30) ∨ 60 ≤ prodFun v₁ v₃ p := by
  obtain ⟨-, -, h0, h1, -⟩ := prod_pseudoGradient v₁ v₃
  obtain ⟨p₁, p₃⟩ := p
  obtain ⟨hp1 | hp1, hp3 | hp3⟩ := (isCriticalPoint_iff v₁ v₃).1 hp <;> dsimp only at hp1 hp3 <;>
    subst hp1 hp3
  · exact Or.inr (by norm_num [prodFun])
  · exact Or.inl ⟨h1.le, by simp [prodFun]⟩
  · exact Or.inr (by simp [prodFun])
  · exact Or.inl ⟨h0.trans_le zero_le_one, by simp [prodFun]⟩

/-- The empty attaching links in `S¹ × S³` with the union `S¹ × B³` of a 0-handle and a 1-handle
below the level. -/
def link {c : ℝ} (hc : 30 < c ∧ c < 60) : AttachingLink S1S3 :=
  levelLink (prod_pseudoGradient v₁ v₃).1 (c := c)
    (fun p hp h => by
      rcases cases_of_isCriticalPoint v₁ v₃ hp with ⟨-, h'⟩ | h' <;> linarith)
    (fun p hp h => by
      rcases cases_of_isCriticalPoint v₁ v₃ hp with ⟨h', -⟩ | h'
      · exact h'
      · linarith) (n := 0) (T := fun i => i.elim0)
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end OneHandleLink

end Published5
