/-
The stages of the twist of a middle level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StripChange
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TwistWord

/-!
# The stages of the twist

The isotopy of a middle level to the standard level keeps the letters of the quarters, and so does
its inverse. Blocks with the ends `0` and `i` exchanged and half a turn of the fibre have the
standard level of the other ends, and the identity of this level exchanges the quarters as the
swap does; so does the relabelling of turned swapped blocks.

## Main results

* `Manifold3.SeifertBlocks.exists_middle_stage`
* `Manifold3.SeifertBlocks.exists_swap_stage`
* `Manifold3.SeifertBlocks.exists_relabel_stage`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Quarters

/-- The coefficients are kept by a map that keeps quarters and corners. -/
theorem mapHom_keep {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (Q : Quarters X)
    (T : Quarters Y) (f : C(X, Y)) (h0 : f (Q.corner 0) ∈ T.base)
    (hq : ∀ s t, Set.MapsTo f (Q.quarter s t) (T.quarter s t))
    (hc : ∀ c, f (Q.corner c) = T.corner c) :
    Q.letters.MapsTo (Q.mapHom T f h0) T.letters.U T.letters.V T.letters.S T.letters.N := by
  have h := Q.mapHom_coef_of_mapsTo T f h0 (π := fun s t => (s, t)) (κ := id) hq hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (h _ _ _).trans ?_ <;>
    simp only [id_eq, letters, T.coef_base, T.coef_corner_zero] <;> group

/-- A stage that keeps the letters may go first. -/
theorem Letters.MapsTo.comp_keep {G G' H : Type*} [Group G] [Group G'] [Group H] {L : Letters G}
    {L' : Letters G'} {κ : G →* G'} {ψ : G' →* H} {u v s n : H}
    (h : L'.MapsTo ψ u v s n) (hκ : L.MapsTo κ L'.U L'.V L'.S L'.N) :
    L.MapsTo (ψ.comp κ) u v s n := by
  obtain ⟨a, b, c, d⟩ := hκ
  exact ⟨by rw [MonoidHom.comp_apply, a]; exact h.1, by rw [MonoidHom.comp_apply, b]; exact h.2.1,
    by rw [MonoidHom.comp_apply, c]; exact h.2.2.1,
    by rw [MonoidHom.comp_apply, d]; exact h.2.2.2⟩

end Manifold3.SeifertIsotopy.Quarters

namespace Manifold3.SeifertBlocks

open scoped Real ComplexConjugate
open SeifertIsotopy SeifertIsotopy.Blowup

/-- The arguments of two turns add up to that of their sum, up to whole turns. -/
theorem exists_arg_turnMap_add (m n : Fin 3 → ℤ) {z : ℂ} (hz : z ∈ domain) :
    ∃ k : ℤ, Complex.arg (turnMap (m + n) z) =
      Complex.arg (turnMap m z) + Complex.arg (turnMap n z) + k * (2 * π) := by
  have h : turnMap (m + n) z = turnMap m z * turnMap n z := by
    simp only [turnMap, Pi.add_apply, zpow_add₀ (hubOne_ne_zero hz), zpow_add₀ (hubTwo_ne_zero hz)]
    ring
  have ha := Complex.arg_mul_coe_angle (turnMap_ne_zero m hz) (turnMap_ne_zero n hz)
  rw [← h, ← Real.Angle.coe_add] at ha
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  exact ⟨k, by linarith⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b α' β' a' b' α'' a'' : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (B' : SeifertBlocks o α' β' a' b') {ε : ℝ}

/-- Blocks turned twice are blocks turned by the sum. -/
theorem pants_resected_resected (B₁ : SeifertBlocks o α' β a' b)
    (B₂ : SeifertBlocks o α'' β a'' b) {m n : Fin 3 → ℤ}
    (h₁ : ∀ φ, ∀ z ∈ domain, B₁.pants (φ, z) = B.pants (φ + Complex.arg (turnMap n z), z))
    (h₂ : ∀ φ, ∀ z ∈ domain, B₂.pants (φ, z) = B₁.pants (φ + Complex.arg (turnMap m z), z))
    (φ : ℝ) {z : ℂ} (hz : z ∈ domain) :
    B₂.pants (φ, z) = B.pants (φ + Complex.arg (turnMap (n + m) z), z) := by
  obtain ⟨k, hk⟩ := exists_arg_turnMap_add n m hz
  rw [h₂ _ z hz, h₁ _ z hz, hk,
    show φ + (Complex.arg (turnMap n z) + Complex.arg (turnMap m z) + k * (2 * π)) =
      φ + Complex.arg (turnMap m z) + Complex.arg (turnMap n z) + k * (2 * π) by ring,
    B.pants_add_two_pi hz]

/-- **The middle stage.** An isotopy carries the middle level to the standard level, and the maps
of the levels both ways keep the letters of their quarters. -/
theorem exists_middle_stage [T2Space M] (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (Sweep.profile ε)) {u : ℝ} (hu : u ≤ -4) :
    ∃ (k : M ≃ₜ M) (e : B.height ε ⁻¹' {midValue} ≃ₜ B.stdLevel u {0})
      (Q : Quarters (B.height ε ⁻¹' {midValue})) (Qs : Quarters (B.stdLevel u {0}))
      (h₁ : e (Q.corner 0) ∈ Qs.base) (h₂ : e.symm (Qs.corner 0) ∈ Q.base),
      Homeomorph.IsotopicThrough ⊤ k 1 ∧
      k '' (B.height ε ⁻¹' Iic midValue) = B.stdSide u {0} 1 ∧
      k '' (B.height ε ⁻¹' Ici midValue) = B.stdSide u {0}ᶜ (-1) ∧
      (∀ x, (e x : M) = k x) ∧ B.IsLevelQuarters hg Q ∧
      (∀ s t, Qs.quarter s t = B.signQuarter (B.stdLevel u {0}) s t) ∧
      (∀ c, (Qs.corner c : M) = B.pants (cornerPoint u {0} c)) ∧
      Q.letters.MapsTo (Q.mapHom Qs (e : C(_, _)) h₁) Qs.letters.U Qs.letters.V Qs.letters.S
        Qs.letters.N ∧
      Qs.letters.MapsTo (Qs.mapHom Q (e.symm : C(_, _)) h₂) Q.letters.U Q.letters.V Q.letters.S
        Q.letters.N := by
  obtain ⟨k, e, Qs, hk, hlo, hhi, he, hQ, hQc, hlev⟩ := B.exists_levelQuarters hg hε hε' hu
  have hc : ∀ c, e ((Qs.pullback e).corner c) = Qs.corner c := fun c => e.apply_symm_apply _
  have hc' : ∀ c, e.symm (Qs.corner c) = (Qs.pullback e).corner c := fun c => rfl
  refine ⟨k, e, Qs.pullback e, Qs, by rw [hc]; exact Qs.corner_mem _ _ _,
    by rw [hc']; exact (Qs.pullback e).corner_mem _ _ _, hk, hlo, hhi, he, hlev, hQ, hQc, ?_, ?_⟩
  · exact Quarters.mapHom_keep _ _ _ _ (fun s t x hx => hx) hc
  · refine Quarters.mapHom_keep _ _ _ _ (fun s t x hx => ?_) hc'
    show e (e.symm x) ∈ Qs.quarter s t
    rwa [e.apply_symm_apply]

variable {σ : ℂ → ℂ} {i : Fin 3} {u₀ : ℝ} {s : Fin 3 → ℤ} (hi : i ≠ 0)
  (hσ : ContinuousOn σ domain) (hσb : BijOn σ domain domain)
  (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z))
  (hσr : ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 i j) u (χ + s j * π))

theorem swapCorner_swapCorner {i : Fin 3} (c : Fin 6) : swapCorner i (swapCorner i c) = c := by
  unfold swapCorner
  split_ifs <;> fin_cases c <;> rfl

theorem compl_image_swap_singleton (i : Fin 3) :
    (Equiv.swap 0 i '' ({0} : Set (Fin 3)))ᶜ = ({i} : Set (Fin 3))ᶜ := by
  rw [image_singleton, Equiv.swap_apply_left]

include hi hσ hσb hσc hσr in
/-- **The swap stage.** In blocks with the ends exchanged and half a turn of the fibre the standard
level of the bottom is that of the other two ends, and the identity exchanges the quarters. -/
theorem exists_swap_stage {u : ℝ} (hu : u ≤ -2) (hu₀ : u ≤ u₀)
    (hpants : ∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ + π, σ z))
    (hcore : ∀ j, ∃ d : ℝ, ∀ t, B'.torus j (t, 0) = B.torus (Equiv.swap 0 i j) (t + d, 0))
    {T : Quarters (B.stdLevel u ({i} : Set (Fin 3))ᶜ)} {Q : Quarters (B'.stdLevel u {0})}
    (hT : ∀ p q, T.quarter p q = B.signQuarter (B.stdLevel u ({i} : Set (Fin 3))ᶜ) p q)
    (hTc : ∀ c, (T.corner c : M) = B.pants (cornerPoint u ({i} : Set (Fin 3))ᶜ c))
    (hQ : ∀ p q, Q.quarter p q = B'.signQuarter (B'.stdLevel u {0}) p q)
    (hQc : ∀ c, (Q.corner c : M) = B'.pants (cornerPoint u {0} c)) :
    ∃ f : C(B.stdLevel u ({i} : Set (Fin 3))ᶜ, B'.stdLevel u {0}), (∀ x, (f x : M) = x) ∧
      (∀ S h, B'.stdSide u S h = B.stdSide u (Equiv.swap 0 i '' S) (-h)) ∧
      (∀ p q, Set.MapsTo f (T.quarter p q) (Q.quarter (!p) (!q))) ∧
      ∀ c, f (T.corner c) = Q.corner (swapCorner i c) := by
  have hside : ∀ S h, B'.stdSide u S h = B.stdSide u (Equiv.swap 0 i '' S) (-h) := fun S h =>
    (B.stdSide_eq_of_swap B' (Equiv.swap (0 : Fin 3) i).surjective hσb hσr (h₀ := 1)
      (fun φ z hz => by rw [hpants φ z hz]; simp) hcore hu hu₀ S h).trans
        (by rw [zpow_one, neg_one_mul])
  have hlev : B.stdLevel u ({i} : Set (Fin 3))ᶜ = B'.stdLevel u {0} := by
    rw [stdLevel, stdLevel, hside, hside, image_compl_eq (Equiv.swap (0 : Fin 3) i).bijective,
      image_singleton, Equiv.swap_apply_left, neg_neg, compl_compl, inter_comm]
  refine ⟨⟨fun x => ⟨x, hlev ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl, hside,
    fun p q x hx => ?_, fun c => ?_⟩
  · rw [hT] at hx
    rw [hQ]
    obtain ⟨⟨φ, z⟩, ⟨hz, hp, hq⟩, he⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hσb.surjOn hz
    refine ⟨(φ - π, w), ⟨hw, ?_, ?_⟩, ?_⟩
    · show 0 ≤ _ * Real.sin (φ - π)
      rw [Real.sin_sub_pi]
      cases p <;> simp [boolSign] at hp ⊢ <;> linarith
    · have h1 := swap_im_nonpos_iff hi hσ hσb hσc hσr hw
      have h2 := swap_im_nonneg_iff hi hσ hσb hσc hσr hw
      cases q <;> simp [boolSign] at hq ⊢
      exacts [h1.1 hq, h2.1 hq]
    · rw [hpants _ w hw, sub_add_cancel]
      exact he
  · refine Subtype.ext ?_
    show (T.corner c : M) = Q.corner (swapCorner i c)
    set d := cornerPoint u ({0} : Set (Fin 3)) (swapCorner i c) with hd
    rw [hTc, hQc, ← hd, ← Prod.mk.eta (p := d),
      hpants d.1 d.2 (ring_mem_domain _ _ _), hd,
      B.pants_cornerPoint_swap hi hσ hσb hσc hσr hu₀, compl_image_swap_singleton,
      swapCorner_swapCorner]

include hi hσ hσb hσc hσr in
/-- **The relabelling stage.** -/
theorem exists_relabel_stage [T2Space M] {μ δ : Fin 3 → ℤ}
    (hwind : ∀ j, j ≠ 0 → turnWinding μ j + turnWinding δ (Equiv.swap 0 i j) = 0)
    (hpants : ∀ φ, ∀ z ∈ domain, B'.pants (φ, z) =
      B.pants (φ + Complex.arg (turnMap μ z) + π + Complex.arg (turnMap δ (σ z)), σ z))
    (hcore : ∀ j, ∃ d : ℝ, ∀ t, B'.torus j (t, 0) = B.torus (Equiv.swap 0 i j) (t + d, 0))
    {u : ℝ} (hu : u ≤ -2) (hu₀ : u ≤ u₀)
    {Q : Quarters (B'.stdLevel u {0})} {T : Quarters (B.stdLevel u ({i} : Set (Fin 3))ᶜ)}
    (hQ : ∀ p q, Q.quarter p q = B'.signQuarter (B'.stdLevel u {0}) p q)
    (hQc : ∀ c, (Q.corner c : M) = B'.pants (cornerPoint u {0} c))
    (hT : ∀ p q, T.quarter p q = B.signQuarter (B.stdLevel u ({i} : Set (Fin 3))ᶜ) p q)
    (hTc : ∀ c, (T.corner c : M) = B.pants (cornerPoint u ({i} : Set (Fin 3))ᶜ c)) :
    ∃ (k : M ≃ₜ M) (f : C(B'.stdLevel u {0}, B.stdLevel u ({i} : Set (Fin 3))ᶜ)),
      Homeomorph.IsotopicThrough ⊤ k 1 ∧ (∀ x, (f x : M) = k x) ∧
      (∀ S h, k '' B'.stdSide u S h = B.stdSide u (Equiv.swap 0 i '' S) (-h)) ∧
      (∀ p q, Set.MapsTo f (Q.quarter p q) (T.quarter (!p) (!q))) ∧
      ∀ c, f (Q.corner c) = T.corner (swapCorner i c) := by
  obtain ⟨k, hk, hside, hmid⟩ := B.exists_relabel B' hσ hσb hσc hσr hwind hpants hcore hu hu₀
  have himg : k '' B'.stdLevel u {0} = B.stdLevel u ({i} : Set (Fin 3))ᶜ := by
    rw [stdLevel, stdLevel, image_inter k.injective, hside, hside,
      image_compl_eq (Equiv.swap (0 : Fin 3) i).bijective, image_singleton, Equiv.swap_apply_left,
      neg_neg, compl_compl, inter_comm]
  let f : C(B'.stdLevel u {0}, B.stdLevel u ({i} : Set (Fin 3))ᶜ) :=
    ⟨fun x => ⟨k x, himg ▸ mem_image_of_mem k x.2⟩,
      (k.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : ∀ φ, ∀ z ∈ middleRegion u, ∀ x : B'.stdLevel u {0}, (x : M) = B'.pants (φ, z) →
      (f x : M) = B.pants (φ + π, σ z) := fun φ z hz x hx => by
    show k x = _
    rw [hx]
    exact hmid φ z hz
  refine ⟨k, f, hk, fun _ => rfl, hside, fun p q => ?_, fun c => Subtype.ext ?_⟩
  · rw [hQ, hT]
    exact B.mapsTo_signQuarter_swap hi hσ hσb hσc hσr B' hu f hf p q
  · rw [hf (cornerPoint u {0} c).1 (cornerPoint u {0} c).2
        (onStdLevel_cornerPoint hu ({0} : Set (Fin 3)) c).2.1 _ (hQc c), hTc,
      B.pants_cornerPoint_swap hi hσ hσb hσc hσr hu₀, compl_image_swap_singleton]

end Manifold3.SeifertBlocks

end
