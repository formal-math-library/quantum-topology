/-
The colouring of legs given by a colouring of a projection.
-/
import Canon.Lemmas.SurfaceKnot.GermMeridian
import Canon.Lemmas.SurfaceKnot.GermDetour

/-!
# From a colouring of a projection to a colouring of legs

The carried colours make a colouring of the surface, in which every point has the colour given by
the colouring of the projection.

## Main results

* `SurfaceKnot.Family.IsGermColouring.exists_colouring`: the colouring.
-/

noncomputable section

open Set Filter Topology Quandles unitInterval
open IsLocalCocycle (Follows)

namespace SurfaceKnot

/-- A concatenation on its first half. -/
theorem path_trans_of_le {Z : Type*} [TopologicalSpace Z] {x y z : Z} {α : Path x y}
    {β : Path y z} {s : I} (hs : (s : ℝ) ≤ 1 / 2) :
    (α.trans β) s = α ⟨2 * (s : ℝ), by linarith [s.2.1], by linarith⟩ := by
  rw [Path.trans_apply, dif_pos hs]

/-- A concatenation on its second half. -/
theorem path_trans_of_ge {Z : Type*} [TopologicalSpace Z] {x y z : Z} {α : Path x y}
    {β : Path y z} {s : I} (hs : 1 / 2 ≤ (s : ℝ)) :
    (α.trans β) s = β ⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.2.2]⟩ := by
  rw [Path.trans_apply]
  split_ifs with h
  · have hval : (s : ℝ) = 1 / 2 := le_antisymm h hs
    exact ((congrArg α (Subtype.ext (show 2 * (s : ℝ) = 1 by linarith))).trans α.target).trans
      ((congrArg β (Subtype.ext (show 2 * (s : ℝ) - 1 = 0 by linarith))).trans β.source).symm
  · rfl

namespace Family

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  {e : Family A} {t R : ℝ} {X : Type*} [Quandle X] [Nonempty X] {c : M → X}
  {φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X}
  (hφ : e.IsGermCocycle t c φ) (hc : e.IsGermColouring t c) (h : e.IsRegularAt t)
  (hfin : {b | ¬ e.IsImmersedAt t b}.Finite)

include hφ hc h hfin in
/-- The carried colours obey the meridian rule at a disc in a seed at which the rule holds. -/
theorem IsGermCocycle.legValue_meridian {U : Set E4} {V : ↥(e.surface t)ᶜ → X}
    (hV : e.IsSeed t c φ U V) {a : M} {u : E4} {ε : ℝ}
    (hdisc : e.IsDisc t U (e.toFun t a) u (e.meridianPartner t a u) ε)
    (hrule : e.DiscRule t φ V (e.toFun t a) u (e.meridianPartner t a u) ε)
    ⦃p q : E4⦄ (α : Path p (e.toFun t a + ε • u)) (β : Path (e.toFun t a + ε • u) q)
    (h₁ : IsLeg (e.surface t) R (α.trans β).toContinuousMap)
    (h₂ : IsLeg (e.surface t) R (α.trans ((e.meridian t a u ε).trans β)).toContinuousMap)
    (h₃ : IsLeg (e.surface t) R
      ((Path.segment (e.toFun t a) (e.toFun t a + ε • u)).trans β).toContinuousMap) :
    e.legValue t c φ ⟨_, h₂⟩ = e.legValue t c φ ⟨_, h₃⟩ ◃ e.legValue t c φ ⟨_, h₁⟩ := by
  set γ₁ : Leg (e.surface t) R := ⟨_, h₁⟩
  set γ₂ : Leg (e.surface t) R := ⟨_, h₂⟩
  set γ₃ : Leg (e.surface t) R := ⟨_, h₃⟩
  set mer := e.meridian t a u ε
  set seg := Path.segment (e.toFun t a) (e.toFun t a + ε • u)
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : half ≠ 0 := fun h0 => by simpa [half] using congrArg Subtype.val h0
  -- a seed at the start of the common part
  obtain ⟨a₁, ha₁⟩ := (h₁.trans_parts).1
  obtain ⟨U₁, V₁, hV₁, haU₁⟩ := hφ.exists_isSeed hc h hfin a₁
  obtain ⟨μ, hμ, hμU⟩ := exists_ne_zero_forall_le
    ((α.continuous.tendsto 0).eventually (hV₁.isOpen.mem_nhds (show α 0 ∈ U₁ by
      rw [α.source, ← ha₁]; exact haU₁)))
  let κ : I := ⟨(μ : ℝ) / 2, by linarith [μ.2.1], by linarith [μ.2.2]⟩
  have hκ : κ ≠ 0 := fun h0 => hμ (Subtype.ext (by simpa [κ] using congrArg Subtype.val h0))
  have hκhalf : κ ≤ half := show (μ : ℝ) / 2 ≤ 1 / 2 by linarith [μ.2.2]
  have hαU : ∀ s : I, s ≤ κ → ∀ {z : E4} (β' : Path (e.toFun t a + ε • u) z),
      (α.trans β') s ∈ U₁ := fun s hs z β' => by
    have hs' : (s : ℝ) ≤ μ / 2 := hs
    rw [path_trans_of_le (show (s : ℝ) ≤ 1 / 2 by linarith [μ.2.2])]
    exact hμU _ (show 2 * (s : ℝ) ≤ μ by linarith)
  obtain ⟨ν₁, hν₁, hν₁0⟩ := hφ.isLocalCocycle.exists_follows (γ₁.continuous_tail κ hκ)
    (V₁ (γ₁.tail κ hκ 0))
  obtain ⟨ν₂, hν₂, hν₂0⟩ := hφ.isLocalCocycle.exists_follows (γ₂.continuous_tail κ hκ)
    (V₁ (γ₂.tail κ hκ 0))
  obtain ⟨ν₃, hν₃, hν₃0⟩ := hφ.isLocalCocycle.exists_follows (γ₃.continuous_tail half hhalf)
    (V (γ₃.tail half hhalf 0))
  have hsegU : ∀ s : I, s ≤ half → (seg.trans β) s ∈ U := fun s hs => by
    rw [path_trans_of_le (show (s : ℝ) ≤ 1 / 2 from hs), Path.segment_apply,
      AffineMap.lineMap_apply_module]
    have h' := (hdisc.2 (2 * (s : ℝ) * ε) 0 (by
      have h1 : 2 * (s : ℝ) ≤ 1 := by have : (s : ℝ) ≤ 1 / 2 := hs; linarith
      nlinarith [mul_le_of_le_one_left hdisc.1.le h1, mul_nonneg s.2.1 hdisc.1.le])).1
    convert h' using 1
    simp only [zero_smul, add_zero, mul_smul]
    module
  rw [hφ.legValue_eq hc h hfin ⟨U₁, V₁, hV₁, κ, hκ, fun s hs => hαU s hs β, ν₁, hν₁, hν₁0, rfl⟩,
    hφ.legValue_eq hc h hfin ⟨U₁, V₁, hV₁, κ, hκ, fun s hs => hαU s hs _, ν₂, hν₂, hν₂0, rfl⟩,
    hφ.legValue_eq hc h hfin ⟨U, V, hV, half, hhalf, hsegU, ν₃, hν₃, hν₃0, rfl⟩]
  -- the first halves
  let f₁ : I → I := fun s => ⟨(s : ℝ) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  let f₂ : I → I := fun s => ⟨1 / 2 + (s : ℝ) / 4, by linarith [s.2.1], by linarith [s.2.2]⟩
  let f₃ : I → I := fun s => ⟨3 / 4 + (s : ℝ) / 4, by linarith [s.2.1], by linarith [s.2.2]⟩
  let f₄ : I → I := fun s => ⟨1 / 2 + (s : ℝ) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  have hf₁ : Continuous f₁ := by fun_prop
  have hf₂ : Continuous f₂ := by fun_prop
  have hf₃ : Continuous f₃ := by fun_prop
  have hf₄ : Continuous f₄ := by fun_prop
  have hmax : ∀ (s : I), 1 / 2 ≤ (s : ℝ) → max κ s = s ∧ max half s = s := fun s hs =>
    ⟨max_eq_right (hκhalf.trans hs), max_eq_right hs⟩
  have hA : γ₁.tail κ hκ ∘ f₁ = γ₂.tail κ hκ ∘ f₁ := funext fun s => Subtype.ext (by
    show (α.trans β) (max κ (f₁ s)) = (α.trans (mer.trans β)) (max κ (f₁ s))
    have hle : ((max κ (f₁ s) : I) : ℝ) ≤ 1 / 2 :=
      max_le hκhalf (show f₁ s ≤ half by show (s : ℝ) / 2 ≤ 1 / 2; linarith [s.2.2])
    rw [path_trans_of_le hle, path_trans_of_le hle])
  have htail0 : γ₁.tail κ hκ 0 = γ₂.tail κ hκ 0 := by
    have := congrFun hA 0
    rwa [show Function.comp (γ₁.tail κ hκ) f₁ 0 = γ₁.tail κ hκ 0 by simp [f₁],
      show Function.comp (γ₂.tail κ hκ) f₁ 0 = γ₂.tail κ hκ 0 by simp [f₁]] at this
  have hx := congrFun ((hA ▸ hν₁.comp hf₁).eq (hν₂.comp hf₁) (s₀ := 0) (by
    simp [f₁, hν₁0, hν₂0, htail0])) 1
  have hhalf' : f₁ 1 = half := Subtype.ext (by simp [f₁, half])
  simp only [Function.comp_apply, hhalf'] at hx
  -- the radius
  have hy : ν₃ half = V (γ₃.tail half hhalf 0) := by
    have hmin : Continuous fun s : I => min half s := continuous_const.min continuous_id
    have := congrFun ((hν₃.comp hmin).eq (hV.follows_comp
      ((γ₃.continuous_tail half hhalf).comp hmin)
      fun s => hsegU _ (max_le le_rfl (min_le_left _ _))) (s₀ := 0) (by simp [hν₃0])) 1
    simpa [min_eq_left (show half ≤ 1 from half.2.2), Leg.tail] using this
  -- the circle
  have hcirc : ∀ s, (γ₂.tail κ hκ (f₂ s)).1 = mer s := fun s => by
    have h2 : 1 / 2 ≤ ((f₂ s : I) : ℝ) := by show (1 : ℝ) / 2 ≤ 1 / 2 + s / 4; linarith [s.2.1]
    show (α.trans (mer.trans β)) (max κ (f₂ s)) = _
    rw [(hmax _ h2).1, path_trans_of_ge h2,
      path_trans_of_le (show 2 * ((f₂ s : I) : ℝ) - 1 ≤ 1 / 2 by
        show 2 * (1 / 2 + (s : ℝ) / 4) - 1 ≤ 1 / 2; linarith [s.2.2])]
    exact congrArg _ (Subtype.ext (by show 2 * (2 * (1 / 2 + (s : ℝ) / 4) - 1) = s; ring))
  have hloop := hrule _ hcirc _ (hν₂.comp hf₂)
  have e20 : f₂ 0 = half := Subtype.ext (by simp [f₂, half])
  have e21 : f₂ 1 = f₃ 0 := Subtype.ext (by simp [f₂, f₃]; norm_num)
  simp only [Function.comp_apply, e20, e21] at hloop
  have hbase : γ₂.tail κ hκ half = γ₃.tail half hhalf 0 := Subtype.ext (by
    have h1 := hcirc 0
    rw [e20] at h1
    rw [h1, mer.source]
    show _ = (seg.trans β) (max half 0)
    rw [max_eq_left (show 0 ≤ half from half.2.1), path_trans_of_le (show (half : ℝ) ≤ 1 / 2 from le_rfl)]
    exact seg.target.symm.trans (congrArg seg (Subtype.ext (by simp [half]))))
  rw [hbase, ← hy, ← hx] at hloop
  -- the common end
  have hβ : ∀ {z w : E4} (α' : Path z w) (β' : Path w q) (s : I),
      (α'.trans β') (f₄ s) = β' s := fun α' β' s => by
    rw [path_trans_of_ge (show 1 / 2 ≤ ((f₄ s : I) : ℝ) by
      show (1 : ℝ) / 2 ≤ 1 / 2 + s / 2; linarith [s.2.1])]
    exact congrArg _ (Subtype.ext (by show 2 * (1 / 2 + (s : ℝ) / 2) - 1 = s; ring))
  have hf4 : ∀ s, 1 / 2 ≤ ((f₄ s : I) : ℝ) := fun s => by
    show (1 : ℝ) / 2 ≤ 1 / 2 + s / 2; linarith [s.2.1]
  have E₁ : γ₁.tail κ hκ ∘ f₄ = γ₃.tail half hhalf ∘ f₄ := funext fun s => Subtype.ext (by
    show (α.trans β) (max κ (f₄ s)) = (seg.trans β) (max half (f₄ s))
    rw [(hmax _ (hf4 s)).1, (hmax _ (hf4 s)).2, hβ, hβ])
  have E₂ : γ₂.tail κ hκ ∘ f₃ = γ₃.tail half hhalf ∘ f₄ := funext fun s => Subtype.ext (by
    show (α.trans (mer.trans β)) (max κ (f₃ s)) = (seg.trans β) (max half (f₄ s))
    have h3 : 1 / 2 ≤ ((f₃ s : I) : ℝ) := by show (1 : ℝ) / 2 ≤ 3 / 4 + s / 4; linarith [s.2.1]
    have h3' : 1 / 2 ≤ 2 * ((f₃ s : I) : ℝ) - 1 := by
      show (1 : ℝ) / 2 ≤ 2 * (3 / 4 + s / 4) - 1; linarith [s.2.1]
    rw [(hmax _ h3).1, (hmax _ (hf4 s)).2, hβ, path_trans_of_ge h3, path_trans_of_ge h3']
    exact congrArg _ (Subtype.ext (by show 2 * (2 * (3 / 4 + (s : ℝ) / 4) - 1) - 1 = s; ring)))
  have e40 : f₄ 0 = half := Subtype.ext (by simp [f₄, half])
  have hend := congrFun ((E₂ ▸ hν₂.comp hf₃).eq
    ((hν₃.comp hf₄).act (E₁ ▸ hν₁.comp hf₄)) (s₀ := 0) (by simpa [e40] using hloop)) 1
  have e31 : f₃ 1 = 1 := Subtype.ext (by simp [f₃]; norm_num)
  have e41 : f₄ 1 = 1 := Subtype.ext (by simp [f₄]; norm_num)
  simpa [e31, e41] using hend

include hc h hfin in
/-- **A colouring of a projection comes from a colouring of the surface.** -/
theorem IsGermColouring.exists_colouring (hR : ∀ a, e.level t a ≤ R) :
    ∃ K : e.Colouring t R X, ∀ a, K.HasColour a (c a) := by
  obtain ⟨φ, hφ⟩ := hc.exists_isGermCocycle h hfin
  refine ⟨⟨e.legValue t c φ, fun γ γ' hj => hφ.legValue_eq_of_joined hc h hfin hR hj,
    fun a u hu => ?_⟩, fun a => hφ.eventually_legValue_detour hc h hfin hR a⟩
  obtain ⟨U, V, hV, haU⟩ := hφ.exists_isSeed hc h hfin a
  set v := e.meridianPartner t a u
  have hpos : 0 < e.frameDet t a u v := frameDet_meridianPartner_pos hu
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    Filter.eventually_prod_iff.1 (eventually_isDisc hpos.ne' hV.isOpen haU)
  filter_upwards [hφ.eventually_discRule hc h hfin hV haU hpos, hQ] with ε hrule hεQ
  exact hφ.legValue_meridian hc h hfin hV (hPQ hP.self_of_nhds hεQ) hrule

end Family

end SurfaceKnot
