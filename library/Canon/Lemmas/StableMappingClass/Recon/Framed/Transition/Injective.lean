/-
Nearby points of nearby framed curves related by an isomorphism.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.IsoLimit
import Canon.Lemmas.StableMappingClass.Recon.Framed.Slice

/-!
# Local injectivity with one more point

Round a point fixed by no automorphism, two points of the total space of an injectively charted
framed family are equal when an isomorphism of their curves carries one to the other.  The classes
of a rigid slice at a curve without automorphisms are injective near the centre.

## Main results

* `StableMappingClass.Recon.IsRigidSlice.exists_injOn_mk`.
* `StableMappingClass.Recon.Framing.eventually_eq_of_iso`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- **The classes of a rigid slice at a curve without automorphisms** are injective near the
centre. -/
theorem IsRigidSlice.exists_injOn_mk {S : BallFamilyData g n d} {C : StableNodalCurve g n}
    (hS : IsRigidSlice S C)
    (haut : ∀ e, IsNodalIso (S.curve (ballCentre d)) (S.curve (ballCentre d)) e →
      ∀ x, e.toEquiv x = x) :
    ∃ V ∈ 𝓝 (ballCentre d), InjOn (fun b => StableNodalCurve.Moduli.mk (S.curve b)) V := by
  suffices h : ∀ᶠ p in 𝓝 (ballCentre d, ballCentre d),
      StableNodalCurve.Moduli.mk (S.curve p.1) = StableNodalCurve.Moduli.mk (S.curve p.2) →
        p.1 = p.2 by
    obtain ⟨V, hV, hVV⟩ := mem_nhds_prod_iff.1 h
    obtain ⟨V', hV', hVV'⟩ := hVV
    exact ⟨V ∩ V', inter_mem hV hV', fun a ha b hb hab => hVV' (mk_mem_prod ha.1 hb.2) hab⟩
  by_contra hbad
  obtain ⟨p, hp, hne⟩ := exists_seq_forall_of_frequently (not_eventually.1 hbad)
  choose heq hneq using fun k => Classical.not_imp.1 (hne k)
  choose e he using fun k => mk_eq_mk_iff.1 (heq k)
  have h1 : Tendsto (fun k => (p k).1) atTop (𝓝 (ballCentre d)) :=
    (continuous_fst.tendsto _).comp hp
  have h2 : Tendsto (fun k => (p k).2) atTop (𝓝 (ballCentre d)) :=
    (continuous_snd.tendsto _).comp hp
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := S.exists_subseq_tendsToMap S h1 h2 e he
  rw [show ⇑γ.toEquiv = id from funext (haut γ hγ)] at hl
  obtain ⟨k, hk⟩ := (hS.rigid _ _ (fun k => e (φ k)) (h1.comp hφ.tendsto_atTop)
    (h2.comp hφ.tendsto_atTop) (fun k => he _) hl).exists
  exact hneq _ hk.1

variable {B : BallFamilyData g n d}

/-- The parameters of converging points of the total space converge. -/
theorem BallFamilyData.tendsto_param {α : Type*} {l : Filter α} {b : α → BallBase d}
    {x : ∀ a, (B.curve (b a)).carrier} {b₀ : BallBase d} {x₀ : (B.curve b₀).carrier}
    (h : Tendsto (fun a => B.incl (b a) (x a)) l (𝓝 (B.incl b₀ x₀))) :
    Tendsto b l (𝓝 b₀) := by
  refine tendsto_subtype_rng.2 ?_
  have := (B.continuous_proj.tendsto _).comp h
  simpa only [comp_def, B.proj_incl] using this

/-- **Local injectivity with one more point.**  Round a point fixed by no automorphism, two points
related by an isomorphism of their curves are equal, the family being charted injectively. -/
theorem Framing.eventually_eq_of_iso (hn : 0 < n) (hg : 2 < 2 * g + n) (v : Framing B)
    {W : Set (BallBase d × (Fin n → ℂˣ))} (hW : IsOpen W)
    (hinj : InjOn (fun q => q.2 • v.classMap q.1) W) {b : BallBase d} {t : Fin n → ℂˣ}
    (hq : (b, t) ∈ W) {x : (B.curve b).carrier}
    (hfix : ∀ e, IsNodalIso (B.curve b) (B.curve b) e → e.toEquiv x = x →
      ∀ y, e.toEquiv y = y) :
    ∀ᶠ p in 𝓝 (B.incl b x, B.incl b x), ∀ b₁ x₁ b₂ x₂, B.incl b₁ x₁ = p.1 →
      B.incl b₂ x₂ = p.2 → ∀ e, IsNodalIso (B.curve b₁) (B.curve b₂) e → e.toEquiv x₁ = x₂ →
        p.1 = p.2 := by
  have : (𝓝 (B.incl b x)).IsCountablyGenerated := by
    rw [← (chartAt (Fin (d + 1) → ℂ) (B.incl b x)).symm_map_nhds_eq (mem_chart_source _ _)]
    infer_instance
  rw [nhds_prod_eq]
  by_contra hbad
  obtain ⟨p, hp, hne⟩ := exists_seq_forall_of_frequently (not_eventually.1 hbad)
  simp only [not_forall] at hne
  choose b₁ x₁ b₂ x₂ h₁ h₂ e he hex hpne using hne
  rw [← nhds_prod_eq] at hp
  have hp₁ : Tendsto (fun k => B.incl (b₁ k) (x₁ k)) atTop (𝓝 (B.incl b x)) := by
    simpa only [h₁, comp_def] using (continuous_fst.tendsto _).comp hp
  have hp₂ : Tendsto (fun k => B.incl (b₂ k) (x₂ k)) atTop (𝓝 (B.incl b x)) := by
    simpa only [h₂, comp_def] using (continuous_snd.tendsto _).comp hp
  obtain ⟨φ, hφ, γ, hγ, hl⟩ :=
    B.exists_subseq_tendsToMap B (B.tendsto_param hp₁) (B.tendsto_param hp₂) e he
  have hb₁ := (B.tendsto_param hp₁).comp hφ.tendsto_atTop
  have hb₂ := (B.tendsto_param hp₂).comp hφ.tendsto_atTop
  -- the limit fixes the point, so it is the identity
  have hγx : Tendsto (fun k => B.incl (b₂ (φ k)) (x₂ (φ k))) atTop
      (𝓝 (B.incl b (γ.toEquiv x))) := fun V hV => by
    obtain ⟨N, hN, hev⟩ := hl x V hV
    rw [mem_map]
    filter_upwards [hev, (hp₁.comp hφ.tendsto_atTop).eventually_mem hN] with k hk hkN
    change B.incl (b₂ (φ k)) (x₂ (φ k)) ∈ V
    rw [← hex (φ k)]
    exact hk _ hkN
  have hid : ⇑γ.toEquiv = id := funext (hfix γ hγ
    ((B.isFibre_incl b).2.1 (tendsto_nhds_unique hγx (hp₂.comp hφ.tendsto_atTop))))
  -- so it carries the vectors to factors near the given ones
  set c : ℕ → Fin n → ℂ := fun k j =>
    curveDeriv (e (φ k)).toEquiv ((B.curve (b₁ (φ k))).mark j)
      ((v.scale t).vector (b₁ (φ k)) j) / v.vector (b₂ (φ k)) j
  have hc0 : ∀ k j, c k j ≠ 0 := fun k j => div_ne_zero
    (curveDeriv_biholomorph_ne_zero _ _ ((v.scale t).vector_ne _ j)) (v.vector_ne _ j)
  set u : ℕ → Fin n → ℂˣ := fun k j => Units.mk0 (c k j) (hc0 k j)
  have hu : Tendsto u atTop (𝓝 t) := tendsto_pi_nhds.2 fun j => by
    refine Units.isEmbedding_val₀.tendsto_nhds_iff.2 ?_
    change Tendsto (fun k => c k j) atTop (𝓝 (t j : ℂ))
    have h2 := hl.tendsto_curveDeriv (x := fun k => (B.curve (b₁ (φ k))).mark j)
      (v := fun k => (v.scale t).vector (b₁ (φ k)) j) (v₀ := (v.scale t).vector b j)
      (x₀ := (B.curve b).mark j) (fun k => (e (φ k)).mdifferentiable_toFun)
      γ.mdifferentiable_toFun hb₁ hb₂ ((((v.scale t).continuous_vector j).tendsto b).comp hb₁)
    rw [hid, curveDeriv_id] at h2
    have hw₀ : (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j)
        (v.vector b j) : Fin (d + 1) → ℂ) ≠ 0 := fun h => v.vector_ne b j
      ((B.isFibre_incl b).2.2.1 _ (h.trans (map_zero _).symm))
    have hsm : ∀ (b : BallBase d) (a : ℂ),
        (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j) (a * v.vector b j) :
          Fin (d + 1) → ℂ) =
        a • (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j)
          (v.vector b j) : Fin (d + 1) → ℂ) := fun b a =>
      (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j)).map_smul a
        (v.vector b j)
    refine tendsto_of_smul_tangent (M := B.total) hw₀
      (((v.continuous_vector j).tendsto b).comp hb₂) ?_
    have e0 : ∀ k, tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl (b₂ (φ k)))
        ⟨(e (φ k)).toEquiv ((B.curve (b₁ (φ k))).mark j),
          curveDeriv (e (φ k)).toEquiv ((B.curve (b₁ (φ k))).mark j)
            ((v.scale t).vector (b₁ (φ k)) j)⟩ =
        tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl (b₂ (φ k)))
          ⟨(B.curve (b₂ (φ k))).mark j, c k j * v.vector (b₂ (φ k)) j⟩ := fun k =>
      congrArg _ (Bundle.TotalSpace.ext ((he (φ k)).2 j).symm
        (heq_of_eq (div_mul_cancel₀ _ (v.vector_ne _ j)).symm))
    have h3 := h2.congr e0
    simp only [tangentMap, id, ContinuousLinearMap.id_apply, hsm] at h3
    exact h3.trans (le_of_eq (congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq (hsm b (t j))))))
  obtain ⟨k, hk₁, hk₂⟩ := (((hb₁.prodMk_nhds tendsto_const_nhds).eventually_mem
    (hW.mem_nhds hq)).and ((hb₂.prodMk_nhds hu).eventually_mem (hW.mem_nhds hq))).exists
  have hf : IsFramedIso ((v.scale t).framedCurve (b₁ (φ k)))
      ((v.scale (u k)).framedCurve (b₂ (φ k))) (e (φ k)) :=
    ⟨he _, fun j => (div_mul_cancel₀ _ (v.vector_ne _ j)).symm⟩
  obtain ⟨hb, hu'⟩ := Prod.ext_iff.1 (hinj hk₁ hk₂ (FramedModuli.mk_eq_mk_iff.2 ⟨_, hf⟩))
  simp only at hb hu'
  refine hpne (φ k) ?_
  rw [← h₁, ← h₂, ← hex]
  have key : ∀ (b' : BallBase d) (_ : b₁ (φ k) = b') (f : RiemannSurface.Biholomorph
      (B.curve (b₁ (φ k))).carrier (B.curve b').carrier),
      IsFramedIso ((v.scale t).framedCurve (b₁ (φ k))) ((v.scale t).framedCurve b') f →
        ∀ y, B.incl (b₁ (φ k)) y = B.incl b' (f.toEquiv y) := by
    rintro b' rfl f hf y
    exact congrArg _ (hf.unique hn hg (isFramedIso_refl _) y).symm
  exact key _ hb _ (hu' ▸ hf) _

end StableMappingClass.Recon
