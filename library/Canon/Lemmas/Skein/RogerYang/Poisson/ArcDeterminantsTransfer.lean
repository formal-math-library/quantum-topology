/-
One uniformisation of a decorated point gives the determinants of arcs in all of them.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.ArcDeterminants

/-!
# Changing the uniformisation of the values of arcs

Two uniformisations of one point of Teichmüller space differ by an isometry of the plane over a
homeomorphism isotopic to the identity.  A lift of the latter that keeps the cusps carries lifts
of an arc to lifts of the same arc with the same ends, and the isometry keeps the determinants
of the horocycle vectors, as the heights of all points determine them up to sign.

## Main statements

* `Skein.RogerYang.Poisson.abs_vecDet_le_of_horoHeight`: the heights bound the determinant.
* `Skein.RogerYang.Poisson.HasArcDeterminants.of_exists`: one uniformisation is enough.
-/

open scoped Manifold ContDiff Topology MatrixGroups
open Set Filter UpperHalfPlane Teichmuller

noncomputable section

namespace Skein.RogerYang.Poisson

/-- If a map of the plane carries the heights for two vectors, one of them in the coordinate `g`,
to the heights for two other vectors, then the determinant does not grow. -/
theorem abs_vecDet_le_of_horoHeight {u v u' v' : ℝ × ℝ} {g : SL(2, ℝ)} {t : ℝ}
    (hg : u = mobVec g (t, 0)) (f : ℍ → ℍ) (hu : ∀ z, horoHeight (f z) u' = horoHeight z u)
    (hv : ∀ z, horoHeight (f z) v' = horoHeight z v) : |vecDet u' v'| ≤ |vecDet u v| := by
  set b := mobVec g⁻¹ v with hb
  have hgb : v = mobVec g b := by rw [hb, ← mobVec_mul, mul_inv_cancel, mobVec_one]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, b.2 ≠ 0 → b.1 - a * b.2 = 0 :=
    ⟨b.1 / b.2, fun h => by field_simp; ring⟩
  -- along the vertical line over `a` the pairing tends to zero
  have key : ∀ y : ℝ, 0 < y →
      vecDet u' v' ^ 2 ≤ vecDet u v ^ 2 + (t * (b.1 - a * b.2) / y) ^ 2 := fun y hy => by
    have e := horoHeight_mul_horoHeight (f (g • ⟨⟨a, y⟩, hy⟩)) u' v'
    rw [hu, hv, horoHeight_mul_horoHeight, hg, hgb, horoPair_smul] at e
    have e' : horoPair ⟨⟨a, y⟩, hy⟩ (t, 0) b = t * (b.1 - a * b.2) / y := by
      simp [horoPair]
    rw [hg, hgb, ← e', e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine sq_le_sq.1 (ge_of_tendsto ?_ (eventually_atTop.2
    ⟨1, fun y hy => key y (one_pos.trans_le hy)⟩))
  simpa using ((tendsto_const_nhds.div_atTop tendsto_id).pow 2).const_add (vecDet u v ^ 2)

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {x : DecoratedSpace ι} {W : Link (range ι)ᶜ → ℂ} {genus n : ℕ}

/-- **One uniformisation is enough for the determinants of arcs.**  If the value of every single
band is the determinant at the ends of a lift for one uniformisation of the point, then it is so
for all of them. -/
theorem HasArcDeterminants.of_exists (hS : Surface.IsPuncturedSurface ι genus n)
    (h : ∃ (p : ℍ → S) (hpA : IsFiniteAreaUniformization p),
      FiniteAreaSpace.mk p hpA = x.forget ∧
      ∀ (L : Link (range ι)ᶜ) (β : ℝ × ℝ → Sbar × ℝ),
        IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β) →
        L.1 = bandSystemSet Fin.elim0 (fun _ : Fin 1 => β) →
        ∀ (σ : ℝ → ℝ) (l : C(ℝ, ℍ)) (q q' : Puncture ι) (a b : SL(2, ℝ)),
          Continuous σ → (∀ t, σ t ∈ Ioo (0 : ℝ) 1) →
          Tendsto σ atBot (𝓝[>] 0) → Tendsto σ atTop (𝓝[<] 1) →
          (∀ t, ι (p (l t)) = (β (σ t, 0)).1) →
          IsCuspCoordinate ι p q a → IsCuspCoordinate ι p q' b →
          Tendsto (fun t => a⁻¹ • l t) atBot atImInfty →
          Tendsto (fun t => b⁻¹ • l t) atTop atImInfty →
          ‖W L‖ = |vecDet (Classical.cuspVec a (x.horocycleLength q))
            (Classical.cuspVec b (x.horocycleLength q'))|) :
    HasArcDeterminants x W := by
  obtain ⟨p₀, hp₀, hx₀, h₀⟩ := h
  intro L β hβ hL p hp hx σ hσ hσI hσ₀ hσ₁ l hl q q' g g' hg hg' hlg hlg'
  obtain ⟨k, f, hk, hkf⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (hx.trans hx₀.symm)
  have hfp : ∀ z, p₀ (f z) = k (p z) := fun z => (congrFun hkf z).symm
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp₀
  obtain ⟨F, hFp, -, hFkeep⟩ := hΔ.exists_lift_of_isotopicB hS (isotopicB_symm_refl hk)
  obtain ⟨a, ha, hima⟩ := hg.exists_of_isometry hS hk f.isometry hfp
  obtain ⟨b, hb, himb⟩ := hg'.exists_of_isometry hS hk f.isometry hfp
  have hmove : ∀ {c c' : SL(2, ℝ)} {q : Puncture ι} {K : Filter ℝ}, IsCuspCoordinate ι p₀ q c →
      (∀ u : ℍ, (c⁻¹ • f u).im = (c'⁻¹ • u).im) →
      Tendsto (fun t => c'⁻¹ • l t) K atImInfty →
      Tendsto (fun t => c⁻¹ • F (f (l t))) K atImInfty := fun {c c' q K} hc hm ht =>
    tendsto_smul_of_keeps (hFkeep q.1 q.2 c (hc.isCuspChart hΔ hS hp₀))
      (atImInfty_basis.tendsto_right_iff.2 fun A _ =>
        (atImInfty_basis.tendsto_right_iff.1 ht A trivial).mono fun t h' => by
          simpa [hm] using h')
  rw [h₀ L β hβ hL σ ⟨fun t => F (f (l t)), F.continuous.comp (f.continuous.comp l.continuous)⟩
    q q' a b hσ hσI hσ₀ hσ₁
    (fun t => by simpa [hFp, hfp] using hl t) ha hb (hmove ha hima hlg) (hmove hb himb hlg')]
  -- the isometry carries the heights of the vectors, so it keeps their determinant
  have hq := (x.horocycleLength q).2
  have hq' := (x.horocycleLength q').2
  have ea : ∀ z, horoHeight (f z) (Classical.cuspVec a (x.horocycleLength q)) =
      horoHeight z (Classical.cuspVec g (x.horocycleLength q)) := fun z => by
    rw [Classical.horoHeight_cuspVec a hq, Classical.horoHeight_cuspVec g hq, hima]
  have eb : ∀ z, horoHeight (f z) (Classical.cuspVec b (x.horocycleLength q')) =
      horoHeight z (Classical.cuspVec g' (x.horocycleLength q')) := fun z => by
    rw [Classical.horoHeight_cuspVec b hq', Classical.horoHeight_cuspVec g' hq', himb]
  exact le_antisymm (abs_vecDet_le_of_horoHeight (g := g) rfl f ea eb)
    (abs_vecDet_le_of_horoHeight (g := a) rfl f.symm
      (fun z => by rw [← ea, f.apply_symm_apply])
      fun z => by rw [← eb, f.apply_symm_apply])

end Skein.RogerYang.Poisson
