/-
The switch of the bottom with a top end, on the letters of the middle levels.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.WallTurn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TwistBlocks

/-!
# The switch on the letters

Let the gluings of the bottom and of the top end `r` be units and exchange the two ends. An
isotopy carries the middle level of the new blocks onto that of the old ones, lower side on lower
side: through the standard level of `r`, the absorption of the bottom, and that of `r` undone. On
the letters of the level it is an explicit substitution up to one conjugation.

## Main results

* `Manifold3.SeifertBlocks.exists_switch_letters`
-/

open Set Function Topology
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Quarters

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b α' β' a' b' : Fin 3 → ℤ} (B : SeifertBlocks o α β a b)
  (B' : SeifertBlocks o α' β' a' b') {r : Fin 3} {σ : ℂ → ℂ} {u₀ : ℝ} {s : Fin 3 → ℤ}

omit [T2Space M] in
/-- **The identity of the standard level of an exchanged end** keeps the half of the fibre and
exchanges the signs of the pants. -/
theorem exists_plain_swap_stage (hr : r ≠ 0) (hσ : ContinuousOn σ domain)
    (hσb : BijOn σ domain domain) (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z))
    (hσr : ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 r j) u (χ + s j * π))
    {u : ℝ} (hu : u ≤ -2) (hu₀ : u ≤ u₀)
    (hpants : ∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ, σ z))
    (hcore : ∀ j, ∃ d : ℝ, ∀ t, B'.torus j (t, 0) = B.torus (Equiv.swap 0 r j) (t + d, 0))
    {Q : Quarters (B'.stdLevel u {0})} {T : Quarters (B.stdLevel u ({r} : Set (Fin 3)))}
    (hQ : ∀ p q, Q.quarter p q = B'.signQuarter (B'.stdLevel u {0}) p q)
    (hQc : ∀ c, (Q.corner c : M) = B'.pants (cornerPoint u {0} c))
    (hT : ∀ p q, T.quarter p q = B.signQuarter (B.stdLevel u ({r} : Set (Fin 3))) p q)
    (hTc : ∀ c, (T.corner c : M) = B.pants (cornerPoint u ({r} : Set (Fin 3)) c)) :
    ∃ f : C(B'.stdLevel u {0}, B.stdLevel u ({r} : Set (Fin 3))), (∀ x, (f x : M) = x) ∧
      (∀ S h, B'.stdSide u S h = B.stdSide u (Equiv.swap 0 r '' S) h) ∧
      (∀ p q, Set.MapsTo f (Q.quarter p q) (T.quarter p (!q))) ∧
      ∀ c, f (Q.corner c) = T.corner (swapCorner r c) := by
  have hside : ∀ S h, B'.stdSide u S h = B.stdSide u (Equiv.swap 0 r '' S) h := fun S h =>
    (B.stdSide_eq_of_swap B' (Equiv.swap (0 : Fin 3) r).surjective hσb hσr (h₀ := 0)
      (fun φ z hz => by rw [hpants φ z hz]; simp) hcore hu hu₀ S h).trans
        (by rw [zpow_zero, one_mul])
  have hlev : B'.stdLevel u {0} = B.stdLevel u {r} := by
    rw [stdLevel, stdLevel, hside, hside, image_compl_eq (Equiv.swap (0 : Fin 3) r).bijective,
      image_singleton, Equiv.swap_apply_left]
  refine ⟨⟨fun x => ⟨x, hlev ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl, hside,
    fun p q x hx => ?_, fun c => Subtype.ext ?_⟩
  · rw [hQ] at hx
    rw [hT]
    obtain ⟨⟨φ, z⟩, ⟨hz, hp, hq⟩, he⟩ := hx
    refine ⟨(φ, σ z), ⟨hσb.mapsTo hz, hp, ?_⟩, (hpants φ z hz).symm.trans he⟩
    have h1 := swap_im_nonpos_iff hr hσ hσb hσc hσr hz
    have h2 := swap_im_nonneg_iff hr hσ hσb hσc hσr hz
    cases q <;> simp [boolSign] at hq ⊢
    exacts [h2.2 hq, h1.2 hq]
  · show (Q.corner c : M) = T.corner (swapCorner r c)
    rw [hQc, hTc]
    refine (hpants (cornerPoint u ({0} : Set (Fin 3)) c).1 (cornerPoint u ({0} : Set (Fin 3)) c).2
      (ring_mem_domain _ _ _)).trans ?_
    obtain ⟨hz, -⟩ := (B.pants_eq_iff _ _ _ _ (hσb.mapsTo (ring_mem_domain _ _ _))
      (ring_mem_domain _ _ _)).1
      (B.pants_cornerPoint_swap hr hσ hσb hσc hσr hu₀ ({0} : Set (Fin 3)) c)
    refine (B.pants_eq_iff _ _ _ _ (hσb.mapsTo (ring_mem_domain _ _ _))
      (ring_mem_domain _ _ _)).2 ⟨hz, 0, ?_⟩
    have hiff : Equiv.swap 0 r (cornerWall c) = r ↔ cornerWall c = 0 := by
      conv_lhs => rhs; rw [← Equiv.swap_apply_left (0 : Fin 3) r]
      exact (Equiv.swap (0 : Fin 3) r).injective.eq_iff
    simp only [cornerPoint, cornerWall_swapCorner hr, wallPhase, mem_singleton_iff, hiff]
    push_cast
    ring

/-- **The switch on the letters.** Blocks `B'` with the ends `0` and `r` of `B` exchanged have a
middle level that an isotopy carries onto that of `B` with its sides, and on the letters it is the
given substitution up to one conjugation. -/
theorem exists_switch_letters (hr : r ≠ 0) (hσ : ContinuousOn σ domain)
    (hσb : BijOn σ domain domain) (hσc : ∀ z ∈ domain, σ (conj z) = conj (σ z))
    (hσr : ∀ j, ∀ u ≤ u₀, ∀ χ, σ (ring j u χ) = ring (Equiv.swap 0 r j) u (χ + s j * π))
    (hpants : ∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ, σ z))
    (hcore : ∀ j, ∃ d : ℝ, ∀ t, B'.torus j (t, 0) = B.torus (Equiv.swap 0 r j) (t + d, 0))
    (h0 : α 0 = 1 ∨ α 0 = -1) (hαr : α r = 1 ∨ α r = -1) {ε ε' : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε)) (hε' : 0 < ε')
    (hε8' : ε' ≤ 1 / 8) (hg' : IsSaddleProfile (Sweep.profile ε')) :
    ∃ (k : M ≃ₜ M) (f : C(↥(B'.height ε' ⁻¹' {midValue}), ↥(B.height ε ⁻¹' {midValue})))
      (Q' : Quarters ↥(B'.height ε' ⁻¹' {midValue}))
      (Q : Quarters ↥(B.height ε ⁻¹' {midValue}))
      (φ : FundamentalGroup _ (Q'.corner 0) →* FundamentalGroup _ (Q.corner 0)),
      Homeomorph.IsotopicThrough ⊤ k 1 ∧
      k '' (B'.height ε' ⁻¹' Iic midValue) = B.height ε ⁻¹' Iic midValue ∧
      k '' (B'.height ε' ⁻¹' Ici midValue) = B.height ε ⁻¹' Ici midValue ∧
      (∀ x, (f x : M) = k x) ∧ B'.IsLevelQuarters hg' Q' ∧ B.IsLevelQuarters hg Q ∧
      IsInducedHom f φ ∧ ∃ K : FundamentalGroup _ (Q.corner 0),
        (r = 2 →
          φ Q'.letters.U = K * ((Q.letters.S⁻¹ * Q.letters.N) ^ (α r * β r) * Q.letters.V⁻¹ *
            Q.letters.U) * K⁻¹ ∧
          φ Q'.letters.V = K * ((Q.letters.S⁻¹ * Q.letters.N)⁻¹ *
            (Q.letters.S⁻¹ * Q.letters.N) ^ (α r * β r) * Q.letters.V⁻¹ *
            Q.letters.S ^ (α 0 * β 0) * (Q.letters.S⁻¹ * Q.letters.N)) * K⁻¹ ∧
          φ Q'.letters.S = K * (Q.letters.S⁻¹ * Q.letters.N) * K⁻¹) ∧
        (r = 1 →
          φ Q'.letters.U = K * (Q.letters.N ^ (-(α r * β r)) * Q.letters.U⁻¹ *
            Q.letters.S ^ (α 0 * β 0)) * K⁻¹ ∧
          φ Q'.letters.V = K * (Q.letters.N ^ (-(α r * β r)) * Q.letters.U⁻¹ * Q.letters.S *
            Q.letters.V * Q.letters.S⁻¹) * K⁻¹ ∧
          φ Q'.letters.S = K * Q.letters.N⁻¹ * K⁻¹) := by
  set u := min u₀ (-4)
  have hu₀ : u ≤ u₀ := min_le_left _ _
  have hu4 : u ≤ -4 := min_le_right _ _
  have hu : u ≤ -2 := by linarith
  obtain ⟨k', e', Q', S', h₁', -, hk', hlo', hhi', he', hlev', hS', hS'c, hmap', -⟩ :=
    B'.exists_middle_stage hε' hε8' hg' hu4
  obtain ⟨k, e, Q, S₀, -, h₂, hk, hlo, hhi, he, hlev, hS₀, hS₀c, -, hmap⟩ :=
    B.exists_middle_stage hε hε8 hg hu4
  obtain ⟨T, hT, hTc⟩ := B.exists_stdQuarters hu ({r} : Set (Fin 3))
  set S₂ : Set (Fin 3) := insert r {0} with hS₂
  obtain ⟨T₂, hT₂, hT₂c⟩ := B.exists_stdQuarters hu S₂
  obtain ⟨fs, hfs, hside, hquart, hcorn⟩ :=
    B.exists_plain_swap_stage B' hr hσ hσb hσc hσr hu hu₀ hpants hcore hS' hS'c hT hTc
  have hins : insert (0 : Fin 3) ({r} : Set (Fin 3)) = S₂ := by rw [hS₂, Set.pair_comm]
  obtain ⟨m0, hm0, hm01, hm02, hm0L, hm0W, -⟩ :=
    B.exists_stage_absorb_level h0 hu4 (S := ({r} : Set (Fin 3))) (q := 0) (by simpa using hr.symm)
  rw [hins] at hm01 hm02 hm0L
  obtain ⟨mr, hmr, hmr1, hmr2, hmrL, -, hmrW⟩ :=
    B.exists_stage_absorb_level hαr hu4 (S := ({0} : Set (Fin 3))) (q := r) (by simpa using hr)
  rw [← hS₂] at hmr1 hmr2 hmrL hmrW
  let f0 : C(B.stdLevel u ({r} : Set (Fin 3)), B.stdLevel u S₂) :=
    ⟨fun x => ⟨m0 x, hm0L.le (mem_image_of_mem _ x.2)⟩,
      (m0.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hinv : ⇑mr.symm '' B.stdLevel u S₂ = B.stdLevel u {0} := by
    rw [← hmrL]
    exact mr.toEquiv.symm_image_image _
  let fr : C(B.stdLevel u S₂, B.stdLevel u {0}) :=
    ⟨fun x => ⟨mr.symm x, hinv.le (mem_image_of_mem _ x.2)⟩,
      (mr.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hS0 : ∀ l, l ≠ (0 : Fin 3) → (l ∈ S₂ ↔ l ∈ ({r} : Set (Fin 3))) := fun l hl => by
    simp [hS₂, hl]
  have hS0q : (0 : Fin 3) ∈ S₂ ↔ (0 : Fin 3) ∉ ({r} : Set (Fin 3)) := by simp [hS₂, hr.symm]
  have hSr : ∀ l, l ≠ r → (l ∈ ({0} : Set (Fin 3)) ↔ l ∈ S₂) := fun l hl => by simp [hS₂, hl]
  have hSrq : r ∈ ({0} : Set (Fin 3)) ↔ r ∉ S₂ := by simp [hS₂, hr]
  have g0 : f0 (T.corner 0) ∈ T₂.base :=
    hm0W.map_corner_mem_base B hu hS0 hS0q hTc hT₂c f0 (fun _ => rfl) 0
  have gr : fr (T₂.corner 0) ∈ S₀.base :=
    hmrW.map_corner_mem_base B hu hSr hSrq hT₂c hS₀c fr (fun _ => rfl) 0
  have gs : fs (S'.corner 0) ∈ T.base := hcorn 0 ▸ T.corner_mem _ _ _
  obtain ⟨K₀, hA₀⟩ := hm0W.exists_mapHom_coef B hu hS0 hS0q hT hTc hT₂ hT₂c f0 (fun _ => rfl) g0
    (k := 0) rfl
  refine ⟨k⁻¹ * (mr⁻¹ * (m0 * k')),
    (e.symm : C(_, _)).comp (fr.comp (f0.comp (fs.comp (e' : C(_, _))))), Q', Q,
    (S₀.mapHom Q (e.symm : C(_, _)) h₂).comp ((T₂.mapHom S₀ fr gr).comp
      ((T.mapHom T₂ f0 g0).comp ((S'.mapHom T fs gs).comp
        (Q'.mapHom S' (e' : C(_, _)) h₁')))),
    hk.inv_one.mul_one (hmr.inv_one.mul_one (hm0.mul_one hk')), ?_, ?_, fun x => ?_, hlev', hlev,
    (S₀.isInducedHom_mapHom Q (e.symm : C(_, _)) h₂).comp
      ((T₂.isInducedHom_mapHom S₀ fr gr).comp ((T.isInducedHom_mapHom T₂ f0 g0).comp
        ((S'.isInducedHom_mapHom T fs gs).comp
          (Q'.isInducedHom_mapHom S' (e' : C(_, _)) h₁')))), ?_⟩
  · simp only [show ∀ a b : M ≃ₜ M, ⇑(a * b) = a ∘ b from fun a b => rfl, image_comp]
    rw [hlo', hside, image_singleton, Equiv.swap_apply_left, hm01, image_inv_eq hmr1,
      image_inv_eq hlo]
  · simp only [show ∀ a b : M ≃ₜ M, ⇑(a * b) = a ∘ b from fun a b => rfl, image_comp]
    rw [hhi', hside, image_compl_eq (Equiv.swap (0 : Fin 3) r).bijective, image_singleton,
      Equiv.swap_apply_left, hm02, image_inv_eq hmr2, image_inv_eq hhi]
  · show (e.symm (fr (f0 (fs (e' x)))) : M) = k⁻¹ (mr⁻¹ (m0 (k' (x : M))))
    rw [coe_symm_eq e k he]
    show k⁻¹ (mr.symm (m0 (fs (e' x)))) = _
    rw [hfs, he']
    rfl
  obtain ⟨u', v', s', n'⟩ := hmap
  obtain ⟨U', V', S1', -⟩ := hmap'
  have hsw :=
    @Quarters.mapHom_coef_of_mapsTo _ _ _ _ S' T fs gs (fun p q => (p, !q)) hquart _ hcorn
  obtain ⟨-, ⟨r2, r3, r5⟩, ⟨f1, -, f3, f4, f5⟩, -⟩ := T.coef_table
  obtain ⟨-, ⟨c2, c3, c5⟩, -, -⟩ := S₀.coef_table
  have hmemr : r ∈ S₂ := mem_insert _ _
  obtain rfl | rfl : r = 2 ∨ r = 1 := by fin_cases r <;> simp at hr ⊢
  · obtain ⟨K₁, hA₁⟩ := hmrW.exists_mapHom_coef B hu hSr hSrq hT₂ hT₂c hS₀ hS₀c fr
      (fun _ => rfl) gr (k := 1) rfl
    refine ⟨S₀.mapHom Q (e.symm : C(_, _)) h₂ (T₂.mapHom S₀ fr gr K₀ * K₁),
      fun _ => ⟨?_, ?_, ?_⟩, fun h => absurd h (by decide)⟩
    all_goals
      simp only [MonoidHom.comp_apply, U', V', S1']
      simp only [letters, hsw, swapCorner, show (2 : Fin 3) ≠ 1 by decide, if_false, Bool.not_true,
        Bool.not_false, Matrix.cons_val, r2, r3, f1, f3, f4,
        T.coef_base, map_mul, map_inv, hA₀, wallStart, wallEnd, cornerWall,
        T₂.coef_corner_zero, mem_singleton_iff, show (0 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide, Bool.true_eq_false,
        and_false, false_and, and_self, if_true, if_false, mul_one, one_mul, inv_one]
      simp only [map_mul, map_inv, map_zpow, hA₁, wallStart, wallEnd, cornerWall, Matrix.cons_val,
        c2, c3, show (0 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, Bool.true_eq_false,
        and_false, and_self, if_true, if_false, if_pos hmemr, mul_one, one_mul]
      simp only [letters] at u' v' s' n'
      simp only [u', v', s', n', conj_zpow]
      group
  · obtain ⟨K₁, hA₁⟩ := hmrW.exists_mapHom_coef B hu hSr hSrq hT₂ hT₂c hS₀ hS₀c fr
      (fun _ => rfl) gr (k := 2) rfl
    refine ⟨S₀.mapHom Q (e.symm : C(_, _)) h₂ (T₂.mapHom S₀ fr gr K₀ * K₁),
      fun h => absurd h (by decide), fun _ => ⟨?_, ?_, ?_⟩⟩
    all_goals
      simp only [MonoidHom.comp_apply, U', V', S1']
      simp only [letters, hsw, swapCorner, if_true, Bool.not_true, Bool.not_false, Matrix.cons_val,
        r3, r5, f3, f5, T.coef_corner_zero, T.coef_base, map_mul,
        map_inv, hA₀, wallStart, wallEnd, cornerWall, T₂.coef_corner_zero, mem_singleton_iff,
        show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, Bool.true_eq_false, and_false, false_and, and_self, if_true,
        if_false, mul_one, one_mul, inv_one]
      simp only [map_mul, map_inv, map_zpow, hA₁, wallStart, wallEnd, cornerWall, Matrix.cons_val,
        c5, show (2 : Fin 3) ≠ 1 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (0 : Fin 3) ≠ 1 by decide, Bool.true_eq_false,
        and_false, false_and, and_self, if_true, if_false, if_pos hmemr, mul_one, one_mul]
      simp only [letters] at u' v' s' n'
      simp only [u', v', s', n', conj_zpow]
      group

end Manifold3.SeifertBlocks

end
