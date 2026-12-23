/-
A moving ribbon diagram over a surface, given by vectors in its bands.
-/
import Canon.Bridge.Proofs.CGP.Graph.ShearFamily
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.RibbonBand

/-!
# Moving ribbon diagrams given by vectors in their bands

The diagrams of a smooth family of ribbon diagrams over a surface, given by normals, can be given by
vectors in their bands, which depend smoothly on the time, after smooth changes of the parameters of
the coupons.

## Main results

* `Links5.SurfaceSkein.exists_shifts`: the changes of the parameters of the coupons.
* `Links5.SurfaceSkein.exists_isBanded_family`: the vectors in the bands.

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function Filter
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject)
open FurtherNotions FurtherNotions.SurfaceDeformation FurtherNotions.RibbonGraphB.SurfaceDiagram
open RibbonGraphB (SurfaceDiagram SurfaceBoundary IsOrientedAtlas spaceDeriv level outward det3
  legSign portAt shear unitSquare)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}
  {Γ : RibbonGraphB} {x : Γ.Colouring C} {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ}
  {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

/-- The differential of a coupon after a change of its parameters. -/
theorem spaceDeriv_plaque_shear (S : SurfaceDiagram U A B) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (c : Fin S.graph.coupons) (q v : ℝ × ℝ) : spaceDeriv (fun q => S.plaque c (shear g q)) q v =
      spaceDeriv (S.plaque c) (shear g q) (fderiv ℝ g q v, v.2) := by
  rw [← RibbonGraphB.fderiv_shear_apply hg]
  exact RibbonGraphB.spaceDeriv_comp (P := S.plaque c)
    (((S.plaque_contMDiff c).1.prodMk (S.plaque_contMDiff c).2.contMDiff).mdifferentiableAt
      (by simp)) ((RibbonGraphB.contDiff_shear hg).differentiable (by simp) q).hasFDerivAt v

/-- **Smooth changes of the parameters of the coupons of a moving diagram**, after which the ribbons
are attached at equidistant places, perpendicularly to the bases. -/
theorem exists_shifts [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ t, σ t ∈ Icc (0 : ℝ) 1) :
    ∃ g : Fin Γ.coupons → ℝ × ℝ × ℝ → ℝ, (∀ c, ContDiff ℝ ∞ (g c)) ∧ ∀ t,
      (∀ c, IsSideShift fun q => g c (t, q)) ∧ ∀ ℓ : Γ.Leg,
        g ℓ.coupon (t, portAt ℓ) ∈ Ioo (0 : ℝ) 1 ∧ γ (Γ.legEnd ℓ).1 (σ t, level (Γ.legEnd ℓ).2) =
          κ ℓ.coupon (σ t, shear (fun q => g ℓ.coupon (t, q)) (portAt ℓ)) ∧
        ∃ a : ℝ, 0 < a ∧ outward (Γ.dir (Γ.legEnd ℓ).1) •
            spaceDeriv (fun s => γ (Γ.legEnd ℓ).1 (σ t, s)) (level (Γ.legEnd ℓ).2) 1 =
          (legSign Γ ℓ * a) • spaceDeriv (fun q => κ ℓ.coupon (σ t, shear
            (fun q => g ℓ.coupon (t, q)) q)) (portAt ℓ) (0, 1) := by
  choose O β X k hO hβ h using exists_leg hs hS
  have hmono : ∀ t c b, StrictMono fun i => X ⟨c, b, i⟩ (σ t) := fun t c b => by
    obtain ⟨x', h1, h2, h3⟩ := exists_places (ofData _ (hS (σ t)))
    have h4 : ∀ ℓ, x' ℓ = X ℓ (σ t) := fun ℓ => by
      obtain ⟨-, -, -, h4, h5, -⟩ := h ℓ _ (hσ' t)
      exact injOn_base (ofData _ (hS (σ t))) ℓ.coupon ℓ.top (h1 ℓ) h4 ((h3 ℓ).1.symm.trans h5)
    exact fun i j hij => (h4 _).symm.trans_lt ((h2 c b hij).trans_eq (h4 _))
  have : ∀ c, ∃ G : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ t,
      (∀ v, G (t, 0, v) = 0 ∧ G (t, 1, v) = 1) ∧
      (∀ p ∈ unitSquare, 0 < fderiv ℝ (fun q => G (t, q)) p (1, 0)) ∧
      ∀ (b : Bool) (i : Fin (Γ.legs c b).length), G (t, portAt (Γ := Γ) ⟨c, b, i⟩) =
          X ⟨c, b, i⟩ (σ t) ∧
        fderiv ℝ (fun q => G (t, q)) (portAt (Γ := Γ) ⟨c, b, i⟩) (0, 1) = k ⟨c, b, i⟩ (σ t) := by
    intro c
    refine RibbonGraphB.exists_baseShearFamily (n := fun b => (Γ.legs c b).length)
      (fun b i => (portAt (Γ := Γ) ⟨c, b, i⟩).1) (fun b i t => X ⟨c, b, i⟩ (σ t))
      (fun b i t => k ⟨c, b, i⟩ (σ t)) (fun b i j hij => ?_) (fun t b => hmono t c b)
      (fun b i => RibbonGraphB.portAt_fst_mem _) (fun t b i => (h _ _ (hσ' t)).2.2.2.1)
      (fun b i => contDiff_iff_contDiffAt.2 fun t => ?_)
      fun b i => contDiff_iff_contDiffAt.2 fun t => ?_
    · have h : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
      exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)
    · exact (h _ _ (hσ' t)).2.1.comp t hσ.contDiffAt
    · exact (h _ _ (hσ' t)).2.2.1.comp t hσ.contDiffAt
  choose g hg hprop using this
  have hgt : ∀ t c, ContDiff ℝ ∞ fun q : ℝ × ℝ => g c (t, q) := fun t c =>
    (hg c).comp (contDiff_prodMk_right t)
  refine ⟨g, hg, fun t => ⟨fun c => ⟨hgt t c, (hprop c t).1, (hprop c t).2.1⟩, fun ℓ => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hprop ℓ.coupon t).2.2 ℓ.top ℓ.idx
  obtain ⟨-, -, -, h0, h3, -, a, ha, h4⟩ := h ℓ _ (hσ' t)
  have h5 : shear (fun q => g ℓ.coupon (t, q)) (portAt ℓ) = (X ℓ (σ t), level ℓ.top) :=
    Prod.ext h1 rfl
  refine ⟨h1 ▸ h0, h5 ▸ h3, a, ha, h4.trans (congrArg _ ?_)⟩
  refine Eq.trans ?_ (spaceDeriv_plaque_shear (ofData _ (hS (σ t))) (hgt t ℓ.coupon) ℓ.coupon
    (portAt ℓ) (0, 1)).symm
  rw [h5, ← h2]
  rfl

/-- **A moving ribbon diagram can be given by vectors in its bands**, smoothly in the time. -/
theorem exists_isBanded_family [T2Space M] (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y),
      S.data = dataAt x γ ν κ t) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ t, σ t ∈ Icc (0 : ℝ) 1) :
    ∃ (g : Fin Γ.coupons → ℝ × ℝ × ℝ → ℝ) (w : Fin Γ.ribbons → ℝ × ℝ → (ℝ × ℝ) × ℝ),
      (∀ c, ContDiff ℝ ∞ (g c)) ∧
      (∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞ fun p =>
        (⟨γ r (σ p.1, p.2), w r p⟩ : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))) ∧
      ∀ t, IsBanded (ofData _ (hS (σ t))) (fun c q => g c (t, q)) fun r s => w r (t, s) := by
  obtain ⟨g, hg, hg'⟩ := exists_shifts hs hS hσ hσ'
  choose v hv hvp hv' using exists_ribbonBand hs hS
  have hclock : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    (hσ.comp contDiff_fst).prodMk contDiff_snd
  have hleg : ∀ ℓ, Γ.annular (Γ.legEnd ℓ).1 = false := fun ℓ =>
    Bool.eq_false_iff.2 fun h => Γ.annular_not_leg _ _ _ _ h (Γ.legEnd_mem ℓ)
  refine ⟨g, fun r p => v r (σ p.1, p.2), hg, fun r => (hv r).comp hclock.contMDiff, fun t =>
    { shift := (hg' t).1
      smooth := fun r => (hv r).comp (contDiff_prodMk_right (σ t)).contMDiff
      periodic := fun r hr s => ?_
      det3_pos := fun r s hs => (hv' r _ (hσ' t)).1 s hs
      leg_base := fun ℓ => ((hg' t).2 ℓ).2.1
      leg_velocity := fun ℓ => ((hg' t).2 ℓ).2.2
      leg_band := fun ℓ => ?_
      bottom := fun b hb i hi => ((hv' b.1 _ (hσ' t)).2 hb.1 b.2).bottom hb i hi
      top := fun b hb i hi => ((hv' b.1 _ (hσ' t)).2 hb.1 b.2).top hb i hi }⟩
  · have := hvp r hr (σ t, s)
    rwa [Prod.mk_add_mk, add_zero] at this
  · obtain ⟨hy, hγ, -⟩ := (hg' t).2 ℓ
    have hpos := ((hg' t).1 ℓ.coupon).pos _ (RibbonGraphB.portAt_mem ℓ)
    refine ⟨_, inv_pos.2 hpos, (((hv' _ _ (hσ' t)).2 (hleg ℓ) (Γ.legEnd ℓ).2).leg ℓ rfl _ hy
      hγ).trans ?_⟩
    refine Eq.trans ?_ (congrArg _ (spaceDeriv_plaque_shear (ofData _ (hS (σ t)))
      ((hg' t).1 ℓ.coupon).contDiff ℓ.coupon (portAt ℓ) (1, 0)).symm)
    rw [← RibbonGraphB.spaceDeriv_smul]
    refine congrArg (spaceDeriv _ _) (Prod.ext ?_ (mul_zero _).symm)
    show -legSign Γ ℓ = -(legSign Γ ℓ * _⁻¹) * _
    rw [neg_mul, inv_mul_cancel_right₀ hpos.ne']

end Links5.SurfaceSkein

end
