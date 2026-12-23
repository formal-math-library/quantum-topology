/-
The absolute value of the value of an arc from any lift and coordinates at its ends.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcMagnitude

/-!
# The value of an arc from a lift

The value of an arc, with or without crossings, has the absolute value of the determinant of the
horocycle vectors at the cusps into which the two ends of any lift of its core run.

## Main statements

* `Skein.RogerYang.Classical.norm_arcBandValue_eq_of_lift`: the absolute value.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {genus n : ℕ}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- **The absolute value of the value of an arc.**  If `l` lifts the core of the band `β`, read
along `σ`, and rises at its two ends in the cusp coordinates `g` and `g'`, the value of `β` has
the absolute value of the determinant of the two horocycle vectors. -/
theorem norm_arcBandValue_eq_of_lift (hS : Surface.IsPuncturedSurface ι genus n)
    (hΓ : IsSpinGroup ι j N p Γ)
    (hj : ∀ z, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j z))
    (hN : ∀ z, N z ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j z))
    {h : Puncture ι → ℝ} {E : ∀ v, EndModel ι j N p Γ v (h v)} {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β))
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hσI : ∀ t, σ t ∈ Ioo (0 : ℝ) 1)
    (hσ₀ : Tendsto σ atBot (𝓝[>] 0)) (hσ₁ : Tendsto σ atTop (𝓝[<] 1))
    {l : C(ℝ, ℍ)} (hl : ∀ t, ι (p (l t)) = (β (σ t, 0)).1) {q q' : Puncture ι}
    {g g' : SL(2, ℝ)} (hg : IsCuspCoordinate ι p q g) (hg' : IsCuspCoordinate ι p q' g')
    (h₀ : Tendsto (fun t => g⁻¹ • l t) atBot atImInfty)
    (h₁ : Tendsto (fun t => g'⁻¹ • l t) atTop atImInfty) :
    ‖arcBandValue E β‖ = |vecDet (cuspVec g (h q)) (cuspVec g' (h q'))| := by
  have hι := hS.2.1.isEmbedding
  have hU := hΓ.isUniformization
  obtain ⟨u, hu⟩ := exists_isArcData (E := E) hι hS.2.2.1 hΓ hβ
  rw [arcBandValue_eq hΓ hι.injective hj hN hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_intCast]
  rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (Units.isUnit _), Int.cast_one, one_mul]
  obtain ⟨α, v₀, v₁, a₀, a₁, -, -, hα, hp, ha₀, ha₁, hu₀, hu₁, hl₀, hl₁⟩ :=
    hu.exists_cuspCoordinates hU <|
      (continuous_fst.comp_continuousOn (hβ.isArcParam 0).contMDiffOn.continuousOn).comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht => core_mem_bandRect ht
  have hασ : Continuous fun t => α (σ t) := hα.comp_continuous hσ hσI
  obtain ⟨K, hK, hK0⟩ := (hU.2.2.2 (α (σ 0)) (l 0)).1
    (hι.injective ((hp _ (hσI 0)).trans (hl 0).symm))
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2
  have heq : ∀ t, K • α (σ t) = l t := fun t => congrFun
    (cov.eq_of_comp_eq (g₁ := fun s => K • α (σ s)) (g₂ := l)
      ((continuous_const_smul K).comp hασ) l.continuous
      (funext fun s => hι.injective (by
        simp only [Function.comp_apply]
        rw [hU.apply_smul hK, hl, hp _ (hσI s)])) 0 hK0) t
  have hK₀ : Tendsto (fun t => (K * a₀)⁻¹ • l t) atBot atImInfty :=
    (hl₀.comp hσ₀).congr fun t => by
      simp only [Function.comp_apply, ← heq, mul_inv_rev, mul_smul, inv_smul_smul]
  have hK₁ : Tendsto (fun t => (K * a₁)⁻¹ • l t) atTop atImInfty :=
    (hl₁.comp hσ₁).congr fun t => by
      simp only [Function.comp_apply, ← heq, mul_inv_rev, mul_smul, inv_smul_smul]
  -- coordinates in which one end rises are coordinates at one puncture, with one vector up to sign
  have hend : ∀ {F : Filter ℝ} [F.NeBot] {v w : Puncture ι} {a b : SL(2, ℝ)},
      IsCuspCoordinate ι p v a → IsCuspCoordinate ι p w b →
      Tendsto (fun t => a⁻¹ • l t) F atImInfty → Tendsto (fun t => b⁻¹ • l t) F atImInfty →
      cuspVec a (h v) = cuspVec b (h w) ∨ cuspVec a (h v) = -cuspVec b (h w) := by
    intro F _ v w a b ha hb hla hlb
    have hva : Tendsto (fun t => ι (p (l t))) F (𝓝 v.1) :=
      (ha.1.comp hla).congr fun t => by simp
    have hwb : Tendsto (fun t => ι (p (l t))) F (𝓝 w.1) :=
      (hb.1.comp hlb).congr fun t => by simp
    obtain rfl : v = w := Subtype.ext (tendsto_nhds_unique hva hwb)
    exact cuspVec_eq_or_neg ha hb
      (map_smul_atImInfty_eq (lower_left_eq_zero_of_tendsto hlb hla)) _
  have c₀ := hend hg (isCuspCoordinate_mul hU hK ha₀) h₀ hK₀
  have c₁ := hend hg' (isCuspCoordinate_mul hU hK ha₁) h₁ hK₁
  rw [cuspVec_mul] at c₀ c₁
  have hneg : ∀ X Y : ℝ × ℝ, vecDet (-X) Y = -vecDet X Y ∧ vecDet X (-Y) = -vecDet X Y :=
    fun X Y => by constructor <;> simp only [vecDet, Prod.fst_neg, Prod.snd_neg] <;> ring
  rcases c₀ with e | e <;> rcases c₁ with e' | e' <;> rw [e, e'] <;>
    rcases hu₀ with d | d <;> rcases hu₁ with d' | d' <;> rw [d, d'] <;>
    simp only [hneg, abs_neg, vecDet_mobVec, neg_neg]

end Skein.RogerYang.Classical

end
