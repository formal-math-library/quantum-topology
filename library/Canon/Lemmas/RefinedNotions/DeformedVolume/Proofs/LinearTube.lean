/-
The end of a tube in the coordinates of the cusp.
-/
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.EndMatching
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.KnotCusp

/-!
# Straight tubes

The coordinates of a cusp of a complete hyperbolic structure are those of a torus end.  Every torus
end at the cusp has them too, after a homeomorphism of the space.

## Main results

* `RefinedNotions.exists_linearEnd`: the end with the coordinates of the cusp.
* `RefinedNotions.exists_homeomorph_linear`: the homeomorphism that makes an end straight.
* `RefinedNotions.exists_homeomorph_turn`: the tori of an end can be turned.
-/

noncomputable section

open Set Filter Function Topology Manifold3 Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups

namespace RefinedNotions

/-- A periodic function of two variables is a function on the torus. -/
theorem exists_torus_lift {d : ℝ × ℝ → ℝ} (hd : Continuous d)
    (hper : ∀ (p q : ℤ) (x y : ℝ), d (x + p, y + q) = d (x, y)) :
    ∃ D : C(Circle × Circle, ℝ), ∀ x y : ℝ,
      D (Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)) = d (x, y) := by
  have hq := Circle.isOpenQuotientMap_exp_two_pi_mul.prodMap
    Circle.isOpenQuotientMap_exp_two_pi_mul
  have hx : ∀ x y : ℝ, Circle.exp (2 * Real.pi * x) = Circle.exp (2 * Real.pi * y) →
      ∃ m : ℤ, x = y + m := fun x y h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)⟩
  let π : C(ℝ × ℝ, Circle × Circle) := ⟨_, hq.continuous⟩
  have hf : Function.FactorsThrough (⟨d, hd⟩ : C(ℝ × ℝ, ℝ)) π := fun u v huv => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 huv
    obtain ⟨m, hm⟩ := hx _ _ h1
    obtain ⟨n, hn⟩ := hx _ _ h2
    have : u = (v.1 + m, v.2 + n) := Prod.ext hm hn
    rw [this]
    exact hper m n _ _
  exact ⟨(show IsQuotientMap π from hq.isQuotientMap).lift _ hf, fun x y =>
    DFunLike.congr_fun ((show IsQuotientMap π from hq.isQuotientMap).lift_comp _ hf) (x, y)⟩

/-- The coordinates of a lattice of the plane. -/
theorem exists_latticeCoords {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ x y : ℝ, A (x, y) = x * a + y * b := by
  let f : ℝ × ℝ →ₗ[ℝ] ℂ := (LinearMap.toSpanSingleton ℝ ℂ a).coprod (.toSpanSingleton ℝ ℂ b)
  have hf : ∀ x y : ℝ, f (x, y) = x * a + y * b := fun x y => by simp [f]
  have hinj : Injective f := (injective_iff_map_eq_zero f).2 fun ⟨x, y⟩ h => by
    obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 hab x y (by
      rw [Complex.real_smul, Complex.real_smul, ← hf, h])
    rfl
  exact ⟨(f.linearEquivOfInjective hinj (by simp)).toContinuousLinearEquiv, hf⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {M L : S.Γ} {g : SL(2, ℂ)}
  {a b : ℂ} {e : (Circle × Circle) × ℝ → X}

/-- **The coordinates of a cusp are those of a torus end.** -/
theorem exists_linearEnd [T2Space X] (hab : LinearIndependent ℝ ![a, b])
    (hM : ∀ p, M.1 (g • p) = g • UpperHalfSpace.shift a p)
    (hL : ∀ p, L.1 (g • p) = g • UpperHalfSpace.shift b p)
    (hsep : ∀ γ ∈ S.Γ, (γ '' closedHoroball g ∩ closedHoroball g).Nonempty →
      γ ∈ Subgroup.closure {M.1, L.1}) :
    ∃ E : (Circle × Circle) × ℝ → X, IsTorusEnd E ∧
      (∀ x y t : ℝ, E ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t) =
        S.proj (g • UpperHalfSpace.mk (x * a + y * b) (Real.exp (Real.exp t)) (Real.exp_pos _))) ∧
      ∀ t, E '' {q | t < q.2} = S.deepCusp g (Real.exp (Real.exp t)) := by
  obtain ⟨G, hG, -, hGe⟩ := exists_isClosedEmbedding_torus_prod_Ici M.2 L.2 hM hL hab
    fun p q hp hq hpq => by
      obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hpq
      obtain ⟨m, n, hmn⟩ := exists_int_shift_of_mem_closure hM hL
        (hsep γ hγ ⟨g • q, ⟨g • p, ⟨p, hp, rfl⟩, hγp⟩, ⟨q, hq, rfl⟩⟩)
      have : UpperHalfSpace.shift (m * a + n * b) p = q :=
        smul_left_cancel g ((hmn p).symm.trans hγp)
      exact ⟨m, n, this ▸ rfl, this ▸ rfl⟩
  obtain ⟨A, hA⟩ := exists_latticeCoords hab
  have h1 : ∀ t : ℝ, 1 < Real.exp (Real.exp t) := fun t => Real.one_lt_exp_iff.2 (Real.exp_pos t)
  have hlog : ∀ {h : ℝ}, 1 < h → Real.exp (Real.exp (Real.log (Real.log h))) = h := fun {h} hh => by
    rw [Real.exp_log (Real.log_pos hh), Real.exp_log (one_pos.trans hh)]
  let P : (Circle × Circle) × ℝ → Circle × Circle × Ici (1 : ℝ) := fun q =>
    (q.1.1, q.1.2, ⟨Real.exp (Real.exp q.2), (h1 q.2).le⟩)
  let E : (Circle × Circle) × ℝ → X := G ∘ P
  have hEe : ∀ x y t : ℝ, E ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t) =
      S.proj (g • UpperHalfSpace.mk (x * a + y * b) (Real.exp (Real.exp t)) (Real.exp_pos _)) :=
    fun x y t => hGe x y _
  have himage : ∀ t, E '' {q | t < q.2} = S.deepCusp g (Real.exp (Real.exp t)) := fun t => by
    ext x
    constructor
    · rintro ⟨⟨⟨z, w⟩, s⟩, hs, rfl⟩
      obtain ⟨x, rfl⟩ := Circle.isOpenQuotientMap_exp_two_pi_mul.surjective z
      obtain ⟨y, rfl⟩ := Circle.isOpenQuotientMap_exp_two_pi_mul.surjective w
      exact ⟨_, ⟨_, Real.exp_lt_exp.2 (Real.exp_lt_exp.2 hs), rfl⟩, (hEe x y s).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp' : Real.exp (Real.exp t) < p.t := hp
      have hlp := hlog ((h1 t).trans hp')
      refine ⟨((Circle.exp (2 * Real.pi * (A.symm p.z).1),
        Circle.exp (2 * Real.pi * (A.symm p.z).2)), Real.log (Real.log p.t)), ?_, ?_⟩
      · exact Real.exp_lt_exp.1 (Real.exp_lt_exp.1 (hlp.symm ▸ hp'))
      · rw [hEe]
        exact congrArg (fun q => S.proj (g • q)) (UpperHalfSpace.ext
          ((hA _ _).symm.trans (A.apply_symm_apply p.z)) hlp)
  have hP : IsEmbedding P := by
    let σ : (Circle × Circle) × ℝ ≃ₜ Circle × Circle × ℝ := Homeomorph.prodAssoc _ _ _
    have hQ : IsOpenEmbedding (Prod.map id (Prod.map id fun t : ℝ => Real.exp (Real.exp t)) ∘ σ) :=
      (IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap
        (Real.isOpenEmbedding_exp.comp Real.isOpenEmbedding_exp))).comp σ.isOpenEmbedding
    exact IsEmbedding.of_comp (g := Prod.map id (Prod.map id Subtype.val)) (by fun_prop)
      (by fun_prop) hQ.isEmbedding
  refine ⟨E, ⟨⟨hG.isEmbedding.comp hP, ?_⟩, fun t => ?_⟩, hEe, himage⟩
  · have : range E = ⋃ t, E '' {q | t < q.2} := by
      rw [← image_iUnion, ← image_univ]
      exact congrArg (E '' ·)
        (eq_univ_of_forall fun q => mem_iUnion.2 ⟨q.2 - 1, sub_one_lt q.2⟩).symm
    rw [this]
    exact isOpen_iUnion fun t => himage t ▸ S.isOpen_deepCusp g _
  · have : E '' {q | t ≤ q.2} = G '' {p | Real.exp (Real.exp t) ≤ p.2.2} := by
      rw [image_comp]
      refine congrArg (G '' ·) (Subset.antisymm ?_ fun p hp => ?_)
      · rintro _ ⟨q, hq, rfl⟩
        exact Real.exp_le_exp.2 (Real.exp_le_exp.2 hq)
      · have hp' : Real.exp (Real.exp t) ≤ p.2.2 := hp
        have hlp := hlog ((h1 t).trans_le hp')
        refine ⟨((p.1, p.2.1), Real.log (Real.log p.2.2)), ?_, Prod.ext rfl (Prod.ext rfl
          (Subtype.ext hlp))⟩
        exact Real.exp_le_exp.1 (Real.exp_le_exp.1 (hlp.symm ▸ hp'))
    rw [this]
    exact hG.isClosedMap _ (isClosed_le continuous_const (by fun_prop))

/-- **A torus end at a cusp is straight after a homeomorphism of the space.** -/
theorem exists_homeomorph_linear [T2Space X] (hab : LinearIndependent ℝ ![a, b])
    (hM : ∀ p, M.1 (g • p) = g • UpperHalfSpace.shift a p)
    (hL : ∀ p, L.1 (g • p) = g • UpperHalfSpace.shift b p)
    (hsep : ∀ γ ∈ S.Γ, (γ '' closedHoroball g ∩ closedHoroball g).Nonempty →
      γ ∈ Subgroup.closure {M.1, L.1}) (he : IsTorusEnd e) (hge : S.IsEndAtCusp g e)
    {F : C(ℝ × ℝ × ℝ, UpperHalfSpace)} {t₀ : ℝ}
    (hF : ∀ x y t : ℝ, S.proj (F (x, y, t)) =
      e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t₀ + Real.exp t))
    (hFe : ∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) = (M.1 ^ p * L.1 ^ q) (F (x, y, t)))
    (hFg : ∀ v, F v ∈ horoball g) :
    ∃ (Φ : X ≃ₜ X) (T : ℝ), 1 < T ∧ ∀ (x y t : ℝ) (h : 0 < t), T ≤ t →
      Φ (S.proj (g • UpperHalfSpace.mk (x * a + y * b) t h)) =
        e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)),
          Real.log (Real.log t)) := by
  obtain ⟨E, hE, hEe, himage⟩ := exists_linearEnd hab hM hL hsep
  obtain ⟨A, hA⟩ := exists_latticeCoords hab
  have h1 : ∀ t : ℝ, 1 < Real.exp (Real.exp t) := fun t => Real.one_lt_exp_iff.2 (Real.exp_pos t)
  have hlog : ∀ {h : ℝ}, 1 < h → Real.exp (Real.exp (Real.log (Real.log h))) = h := fun {h} hh => by
    rw [Real.exp_log (Real.log_pos hh), Real.exp_log (one_pos.trans hh)]
  obtain ⟨Φ, t₁, hΦ⟩ := exists_homeomorph_of_ends he hE
    (fun t => by
      rw [himage]
      exact hge.exists_end_subset _ (h1 t).le)
    (fun s => by
      obtain ⟨T, -, hT⟩ := hge.exists_cusp_subset s
      refine ⟨T, (himage T).subset.trans ((S.deepCusp_subset_deepCusp g ?_).trans hT)⟩
      linarith [Real.add_one_le_exp T, Real.add_one_le_exp (Real.exp T)])
    ⟨t₀ + 1, fun s hs => by
      have hs0 : 0 < s - t₀ := by linarith
      -- the lift at this level, in the coordinates of the cusp
      let P : ℝ × ℝ → UpperHalfSpace := fun v => g⁻¹ • F (v.1, v.2, Real.log (s - t₀))
      have hgP : ∀ v, g • P v = F (v.1, v.2, Real.log (s - t₀)) := fun v => smul_inv_smul g _
      have hPc : Continuous P := (continuous_const_smul g⁻¹).comp (by fun_prop)
      have hP1 : ∀ v, 1 < (P v).t := fun v => by
        obtain ⟨p, hp, hpv⟩ := hFg (v.1, v.2, Real.log (s - t₀))
        have : P v = p := by
          show g⁻¹ • F _ = p
          rw [← hpv, inv_smul_smul]
        exact this ▸ hp
      have hPs : ∀ (p q : ℤ) (x y : ℝ), P (x + p, y + q) =
          UpperHalfSpace.shift (p * a + q * b) (P (x, y)) := fun p q x y => by
        refine smul_left_cancel g ?_
        rw [hgP, hFe, ← zpow_mul_zpow_apply_smul hM hL, hgP]
      have hz : Continuous fun v => (P v).z := continuous_fst.comp (continuous_subtype_val.comp hPc)
      have ht : Continuous fun v => (P v).t := continuous_snd.comp (continuous_subtype_val.comp hPc)
      have hAs : ∀ (p q : ℤ) (x y : ℝ), A.symm (P (x + p, y + q)).z =
          ((A.symm (P (x, y)).z).1 + p, (A.symm (P (x, y)).z).2 + q) := fun p q x y => by
        have : (P (x + p, y + q)).z = (P (x, y)).z + A (p, q) := by
          rw [hPs, hA]
          push_cast
          rfl
        rw [this, map_add, A.symm_apply_apply]
        rfl
      obtain ⟨D₁, hD₁⟩ := exists_torus_lift (d := fun v => (A.symm (P v).z).1 - v.1)
        (by fun_prop) (fun p q x y => by
          rw [hAs]
          ring)
      obtain ⟨D₂, hD₂⟩ := exists_torus_lift (d := fun v => (A.symm (P v).z).2 - v.2)
        (by fun_prop) (fun p q x y => by
          rw [hAs]
          ring)
      obtain ⟨H, hH⟩ := exists_torus_lift (d := fun v => Real.log (Real.log (P v).t))
        ((ht.log fun v => (one_pos.trans (hP1 v)).ne').log fun v => (Real.log_pos (hP1 v)).ne')
        (fun p q x y => by
          rw [hPs]
          rfl)
      refine ⟨⟨fun z => ((z.1 * Circle.exp (2 * Real.pi * D₁ z),
        z.2 * Circle.exp (2 * Real.pi * D₂ z)), H z), by fun_prop⟩, fun z => ?_, ⟨{
          toFun := fun x => (x.2.1 * Circle.exp (2 * Real.pi * ((1 - (x.1 : ℝ)) * D₁ x.2)),
            x.2.2 * Circle.exp (2 * Real.pi * ((1 - (x.1 : ℝ)) * D₂ x.2)))
          continuous_toFun := by fun_prop
          map_zero_left := fun z => by simp
          map_one_left := fun z => by simp }⟩⟩
      obtain ⟨⟨x, y⟩, rfl⟩ := (Circle.isOpenQuotientMap_exp_two_pi_mul.prodMap
        Circle.isOpenQuotientMap_exp_two_pi_mul).surjective z
      have h2 : ∀ x d : ℝ, Circle.exp (2 * Real.pi * x) * Circle.exp (2 * Real.pi * (d - x)) =
          Circle.exp (2 * Real.pi * d) := fun x d => by
        rw [← Circle.exp_add]
        ring_nf
      rw [ContinuousMap.coe_mk, Prod.map_apply, hD₁, hD₂, hH, h2, h2, hEe]
      have h3 := hF x y (Real.log (s - t₀))
      rw [Real.exp_log hs0, add_sub_cancel] at h3
      rw [← h3, ← hgP (x, y)]
      exact congrArg (fun q => S.proj (g • q)) (UpperHalfSpace.ext
        ((hA _ _).symm.trans (A.apply_symm_apply (P (x, y)).z)) (hlog (hP1 (x, y))))⟩
  refine ⟨Φ, Real.exp (Real.exp t₁), h1 t₁, fun x y t h ht => ?_⟩
  have hlt := hlog ((h1 t₁).trans_le ht)
  rw [← hΦ _ _ (Real.exp_le_exp.1 (Real.exp_le_exp.1 (hlt.symm ▸ ht))), hEe]
  exact congrArg (fun q => Φ (S.proj (g • q))) (UpperHalfSpace.ext rfl hlt.symm)

/-- The levels of a torus end can be turned, from a level on. -/
theorem exists_homeomorph_turn (he : IsTorusEnd e) {t₀ : ℝ} (h₀ : 1 < t₀) {s₁ s₂ : ℝ → ℝ}
    (h₁ : Continuous s₁) (h₂ : Continuous s₂) (h₁₀ : s₁ t₀ = 0) (h₂₀ : s₂ t₀ = 0) :
    ∃ Ψ : X ≃ₜ X, ∀ z w t, t₀ ≤ t → Ψ (e ((z, w), Real.log (Real.log t))) =
      e ((z * Circle.exp (2 * Real.pi * s₁ t), w * Circle.exp (2 * Real.pi * s₂ t)),
        Real.log (Real.log t)) := by
  let h : ℝ → ℝ := fun s => max t₀ (Real.exp (Real.exp s))
  have hh : ∀ s, s ≤ Real.log (Real.log t₀) → h s = t₀ := fun s hs =>
    max_eq_left ((Real.le_log_iff_exp_le (one_pos.trans h₀)).1
      ((Real.le_log_iff_exp_le (Real.log_pos h₀)).1 hs))
  have hc : Continuous h := by fun_prop
  have hcancel : ∀ (z : Circle) (s : ℝ), z * Circle.exp s * Circle.exp (-s) = z ∧
      z * Circle.exp (-s) * Circle.exp s = z := fun z s => by
    constructor <;> rw [mul_assoc, ← Circle.exp_add] <;> simp
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_comp_end he
    { toFun := fun q => ((q.1.1 * Circle.exp (2 * Real.pi * s₁ (h q.2)),
        q.1.2 * Circle.exp (2 * Real.pi * s₂ (h q.2))), q.2)
      invFun := fun q => ((q.1.1 * Circle.exp (-(2 * Real.pi * s₁ (h q.2))),
        q.1.2 * Circle.exp (-(2 * Real.pi * s₂ (h q.2)))), q.2)
      left_inv := fun q => Prod.ext (Prod.ext (hcancel _ _).1 (hcancel _ _).1) rfl
      right_inv := fun q => Prod.ext (Prod.ext (hcancel _ _).2 (hcancel _ _).2) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } (c := Real.log (Real.log t₀)) fun q hq => by
      show ((q.1.1 * Circle.exp (2 * Real.pi * s₁ (h q.2)),
        q.1.2 * Circle.exp (2 * Real.pi * s₂ (h q.2))), q.2) = q
      rw [hh _ hq, h₁₀, h₂₀, mul_zero, Circle.exp_zero, mul_one, mul_one]
  refine ⟨Ψ, fun z w t ht => (hΨ _).trans ?_⟩
  have h1 : h (Real.log (Real.log t)) = t := by
    show max _ _ = _
    rw [Real.exp_log (Real.log_pos (h₀.trans_le ht)), Real.exp_log (one_pos.trans (h₀.trans_le ht)),
      max_eq_right ht]
  show e ((z * Circle.exp (2 * Real.pi * s₁ (h _)), w * Circle.exp (2 * Real.pi * s₂ (h _))), _) = _
  rw [h1]

end RefinedNotions
