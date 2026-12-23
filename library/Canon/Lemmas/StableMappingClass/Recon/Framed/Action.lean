/-
The torus acts continuously on the space of framed curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Unstable
import Canon.Lemmas.StableMappingClass.Recon.Framed.IsoLimit
import Canon.Lemmas.StableMappingClass.Recon.Framed.SliceOfData
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Framed
import Mathlib.Topology.CompactOpen

/-!
# Continuity of the scaling of vectors

A framed family and a ball of scalars near given ones make a framed family over the product of
the bases.  So scaling is continuous along every framed family, and the torus being locally
compact it acts continuously on the space of framed curves.

## Main definitions

* `StableMappingClass.Recon.Framing.prodScale`: a framing over the product of the base with a ball.

## Main results

* `StableMappingClass.Recon.Framing.continuous_smul_classMap`.
* `StableMappingClass.Recon.exists_framing_classMap_eq`: framed curves are in framed families.
* The instance `ContinuousSMul (Fin n → ℂˣ) (FramedModuli g n)`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ} {B : BallFamilyData g n d}

/-- A framing multiplied by scalars depending on a second parameter. -/
def Framing.prodScale (v : Framing B) {k : ℕ} (u : BallBase k → Fin n → ℂˣ) (hu : Continuous u) :
    Framing (B.prodBall k) where
  vector c j := u (baseSnd c) j * v.vector (baseFst c) j
  vector_ne c j := mul_ne_zero (u _ j).ne_zero (v.vector_ne _ j)
  continuous_vector j := by
    -- the vectors in the first factor
    have hF : Continuous fun c : BallBase (d + k) =>
        tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl (baseFst c))
          ⟨(B.curve (baseFst c)).mark j, (u (baseSnd c) j : ℂ) * v.vector (baseFst c) j⟩ := by
      refine continuous_iff_continuousAt.2 fun c => ?_
      exact v.tendsto_smul_vector j continuous_baseFst.continuousAt.tendsto
        (c := fun c => u (baseSnd c)) (hu.comp continuous_baseSnd).continuousAt.tendsto
    -- the vectors of the second factor are zero
    have hpt : Continuous fun c : BallBase (d + k) =>
        (⟨baseSnd c, (baseSnd c).2⟩ : ballOpens k) :=
      (continuous_subtype_val.comp continuous_baseSnd).subtype_mk _
    have hpair := ((contMDiff_equivTangentBundleProd_symm (n := 1)
        (I := 𝓘(ℂ, Fin (d + 1) → ℂ)) (M := B.total) (I' := 𝓘(ℂ, Fin k → ℂ))
        (M' := ballOpens k)).continuous.comp
      (hF.prodMk (((Bundle.contMDiff_zeroSection ℂ (TangentSpace 𝓘(ℂ, Fin k → ℂ) :
        ballOpens k → Type _) (n := 1) (IB := 𝓘(ℂ, Fin k → ℂ))
        (F := Fin k → ℂ)).continuous).comp hpt)))
    have := B.isManifold_prodTotal k
    have hT : ContMDiff (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ))
        𝓘(ℂ, Fin (d + k + 1) → ℂ) 1 (B.toProdTotal k) :=
      (B.contMDiff_toProdTotal k).1.of_le (by simp)
    refine ((hT.continuous_tangentMap le_rfl).comp hpair).congr fun c => ?_
    have hi := (B.isFibre_incl (baseFst c)).1
    have hp := B.mdifferentiable_prodPoint k (baseSnd c)
    change _ = tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + k + 1) → ℂ)
      ((B.prodPoint k · (baseSnd c)) ∘ B.incl (baseFst c))
      (⟨(B.curve (baseFst c)).mark j, (u (baseSnd c) j : ℂ) * v.vector (baseFst c) j⟩ :
        TangentBundle 𝓘(ℂ) (B.curve (baseFst c)).carrier)
    rw [tangentMap_comp_at _ (hp _) (hi _)]
    change _ = tangentMap 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + k + 1) → ℂ)
      (B.toProdTotal k ∘ fun x => (x, (⟨baseSnd c, (baseSnd c).2⟩ : ballOpens k))) _
    have hl : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ)
        (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ, Fin k → ℂ))
        (fun x : B.total => (x, (⟨baseSnd c, (baseSnd c).2⟩ : ballOpens k))) :=
      mdifferentiable_id.prodMk mdifferentiable_const
    rw [tangentMap_comp_at _ ((hT.mdifferentiable one_ne_zero) _) (hl _), tangentMap_prod_left]
    rfl

/-- Its classes. -/
theorem Framing.classMap_prodScale (v : Framing B) {k : ℕ} (u : BallBase k → Fin n → ℂˣ)
    (hu : Continuous u) (c : BallBase (d + k)) :
    (v.prodScale u hu).classMap c = u (baseSnd c) • v.classMap (baseFst c) :=
  rfl

/-- **Scaling is continuous along framed families.** -/
theorem Framing.continuous_smul_classMap (v : Framing B) :
    Continuous fun p : BallBase d × (Fin n → ℂˣ) => p.2 • v.classMap p.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨b₀, t₀⟩ => ?_
  have hne : ∀ (s : BallBase n) j, (1 : ℂ) + (s : Fin n → ℂ) j ≠ 0 := fun s j h => by
    have h1 := (norm_le_pi_norm (s : Fin n → ℂ) j).trans_lt (mem_ball_zero_iff.1 s.2)
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at h1
    exact lt_irrefl 1 h1
  set u : BallBase n → Fin n → ℂˣ := fun s j => t₀ j * Units.mk0 _ (hne s j) with hudef
  have hu : Continuous u := continuous_pi fun j =>
    continuous_const.mul (Units.isEmbedding_val₀.continuous_iff.2
      (continuous_const.add ((continuous_apply j).comp continuous_subtype_val)))
  set σ : (Fin n → ℂˣ) → Fin n → ℂ := fun t j => (t j : ℂ) / (t₀ j : ℂ) - 1
  have hσ : Continuous σ := continuous_pi fun j =>
    ((Units.continuous_val.comp (continuous_apply j)).div_const _).sub continuous_const
  set O : Set (BallBase d × (Fin n → ℂˣ)) := {p | σ p.2 ∈ ball (0 : Fin n → ℂ) 1}
  have hO : IsOpen O := isOpen_ball.preimage (hσ.comp continuous_snd)
  set c : O → BallBase (d + n) := fun p =>
    ⟨appendEquiv d n ((p.1.1 : Fin d → ℂ), σ p.1.2), appendEquiv_mem_ball.2 ⟨p.1.1.2, p.2⟩⟩
  have hc : Continuous c := ((appendEquiv d n).continuous.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hσ.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  have h : ContinuousOn (fun p : BallBase d × (Fin n → ℂˣ) => p.2 • v.classMap p.1) O := by
    refine continuousOn_iff_continuous_domRestrict.2
      (((FramedModuli.continuous_classMap (v.prodScale u hu)).comp hc).congr fun p => ?_)
    have hp := (appendEquiv d n).symm_apply_apply ((p.1.1 : Fin d → ℂ), σ p.1.2)
    have h1 : baseFst (c p) = p.1.1 := Subtype.ext (congrArg Prod.fst hp)
    have h2 : u (baseSnd (c p)) = p.1.2 := funext fun j => Units.ext (by
      have h2 : ((baseSnd (c p) : BallBase n) : Fin n → ℂ) = σ p.1.2 := congrArg Prod.snd hp
      simp only [hudef, Units.val_mul, Units.val_mk0, h2, σ]
      field_simp [(t₀ j).ne_zero]
      ring)
    simp only [comp_apply, Framing.classMap_prodScale, h1, h2, domRestrict_apply]
  exact h.continuousAt (hO.mem_nhds (show σ t₀ ∈ ball (0 : Fin n → ℂ) 1 by
    rw [show σ t₀ = 0 from funext fun j => by simp [σ, (t₀ j).ne_zero]]
    exact mem_ball_self one_pos))

/-- Every framed curve is in a framed family. -/
theorem exists_framing_classMap_eq (x : FramedModuli g n) :
    ∃ (d : ℕ) (B : BallFamilyData g n d) (v : Framing B) (b : BallBase d), v.classMap b = x := by
  induction x using Quotient.inductionOn with | h X => ?_
  have hg : 2 < 2 * g + n := not_le.1 fun h =>
    (isEmpty_moduli_of_le_two h).false (StableNodalCurve.Moduli.mk X.curve)
  obtain ⟨B, hB⟩ := hasRigidSlices hg X.curve X.nodes_eq
  obtain ⟨r, hr, hsub, v, -, hc, -⟩ :=
    exists_isHolomorphic_framing B (ballCentre _) 1 fun _ => one_ne_zero
  obtain ⟨t, ht⟩ := FramedModuli.exists_smul_eq_of_forget_eq
    (x := v.classMap (ballCentre _)) (y := FramedModuli.mk X) (by
      change StableNodalCurve.Moduli.mk (B.curve (ballShift hr hsub _)) = _
      rw [hc]
      exact Moduli.mk_eq_mk_iff.2 hB.centre)
  exact ⟨_, _, v.scale t, ballCentre _, ht⟩

/-- **The torus acts continuously.** -/
instance : ContinuousSMul (Fin n → ℂˣ) (FramedModuli g n) where
  continuous_smul := by
    have h (d : ℕ) (B : BallFamilyData g n d) (v : Framing B) :
        Continuous fun b => ContinuousMap.curry
          ⟨fun p : BallBase d × (Fin n → ℂˣ) => p.2 • v.classMap p.1,
            v.continuous_smul_classMap⟩ b :=
      (ContinuousMap.curry _).continuous
    have hcont : ∀ x : FramedModuli g n, Continuous fun t : Fin n → ℂˣ => t • x := fun x =>
      Quotient.inductionOn x fun X => by
        obtain ⟨d, B, v, b, hX⟩ := exists_framing_classMap_eq (FramedModuli.mk X)
        change Continuous fun t => t • FramedModuli.mk X
        exact hX ▸ v.continuous_smul_classMap.comp (continuous_const.prodMk continuous_id)
    let F : C(FramedModuli g n, C(Fin n → ℂˣ, FramedModuli g n)) :=
      ⟨fun x => ⟨fun t => t • x, hcont x⟩, FramedModuli.continuous_iff.2 fun d B v => h d B v⟩
    exact (ContinuousMap.continuous_uncurry_of_continuous F).comp continuous_swap

end StableMappingClass.Recon
