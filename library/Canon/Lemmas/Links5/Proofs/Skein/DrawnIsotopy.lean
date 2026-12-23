/-
Deformations of diagrams inside a chart move the embedded graphs by isotopy.
-/
import Canon.Bridge.Proofs.CGP.Graph.Isotopy

/-!
# Deformations inside a chart

An embedding of an open set of space moves a closed diagram with support in this set onto a closed
embedded ribbon graph.  When the diagram is deformed inside the open set, the graphs at both ends
are isotopic.

## Main results

* `Links5.exists_isotopyStep_within`
-/

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff Topology

universe v u v' u'

noncomputable section

namespace Links5

open Canon (EmbeddedRibbonGraph ClosedEmbeddedRibbonGraph TangleEnd)
open RibbonGraphB RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
  {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}

/-- If a continuous family of maps of the plane sends the unit square into an open set at all times
in `[0, 1]`, there is a smooth map of the plane, the identity on the square, after which it sends
the whole plane there. -/
theorem exists_clamp_family {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Continuous f) (hN : IsOpen N)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, f (t, q) ∈ N) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ EqOn ρ id unitSquare ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, f (t, ρ q) ∈ N := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ unitSquare) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open (hN.preimage hf)
    fun p hp => h p.1 hp.1 p.2 hp.2
  obtain ⟨ρ, hρ, hρid, hρmem⟩ := TangleB.Curve.exists_contDiff_clamp hδ
  refine ⟨fun q => (ρ q.1, ρ q.2), (hρ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd),
    fun q hq => Prod.ext (hρid _ hq.1) (hρid _ hq.2), fun t ht q => hδU ?_⟩
  refine Metric.mem_cthickening_of_dist_le _
    (t, (projIcc (0 : ℝ) 1 zero_le_one (ρ q.1) : ℝ), (projIcc (0 : ℝ) 1 zero_le_one (ρ q.2) : ℝ))
    δ _ ⟨ht, Subtype.prop _, Subtype.prop _⟩ ?_
  have key : ∀ x : ℝ, x ∈ Icc (-δ) (1 + δ) →
      dist x (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ≤ δ := fun x hx => by
    rw [coe_projIcc, Real.dist_eq, abs_le]
    rcases le_total x 0 with h | h <;> rcases le_total x 1 with h' | h' <;>
      simp only [h, h', min_eq_left, min_eq_right, max_eq_left, max_eq_right, zero_le_one] <;>
      constructor <;> linarith [hx.1, hx.2]
  exact max_le ((dist_self t).trans_le hδ.le) (max_le (key _ (hρmem _)) (key _ (hρmem _)))

/-- **A deformation inside a chart is an isotopy of the embedded graphs.** -/
theorem exists_isotopyStep_within
    (G : Family (Boundary.empty : Boundary C) Boundary.empty univ)
    (Λ : G.graph.Labelling κ Coupon) (hψ : IsEmbeddingOn I ψ N)
    (hN : ∀ t, (G.diagram t (mem_univ t)).support ⊆ N) :
    ∃ (R₀ : (G.diagram 0 (mem_univ 0)).Realisation) (R₁ : (G.diagram 1 (mem_univ 1)).Realisation),
      ClosedEmbeddedRibbonGraph.IsotopyStep
        (R₀.embedded Λ hψ (hN 0) (not_isFree_empty _))
        (R₁.embedded Λ hψ (hN 1) (not_isFree_empty _)) := by
  obtain ⟨g, hgs, hg⟩ := G.exists_shearFamily
  obtain ⟨side, hside, hR⟩ := G.exists_sideFamily hgs hg
  choose R hRg hRs using hR
  have hS : ∀ r, ContDiff ℝ ∞ (G.strand r) := fun r =>
    contDiffOn_univ.1 (by simpa using G.strand_contDiffOn r)
  have hP : ∀ c, ContDiff ℝ ∞ (G.plaque c) := fun c =>
    contDiffOn_univ.1 (by simpa using G.plaque_contDiffOn c)
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hτ0 : τ 0 = 0 := Real.smoothTransition.zero
  have hτ1 : τ 1 = 1 := Real.smoothTransition.one
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  -- the strands
  let band : Fin G.graph.ribbons → ℝ × ℝ → TangentBundle I M := fun r p =>
    tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ ⟨G.strand r (τ p.1, dirParam (G.graph.dir r) p.2),
      side r (τ p.1, dirParam (G.graph.dir r) p.2)⟩
  have hband : ∀ r (J : Set ℝ), (G.graph.annular r = true ∨ J ⊆ Icc 0 1) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (band r) (univ ×ˢ J) := fun r J hJ => by
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (τ p.1, dirParam (G.graph.dir r) p.2) :=
      (hτ.comp contDiff_fst).prodMk ((contDiff_dirParam _).comp contDiff_snd)
    have h3 := ((hS r).comp hd).contMDiff.prodMk ((hside r).comp hd).contMDiff
    rw [chartedSpaceSelf_prod] at h3
    refine (Canon.EmbeddedRibbonGraph.contMDiffOn_tangentMap hψ.isOpen hψ.smooth).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h3).contMDiffOn fun p hp => ?_
    refine hN (τ p.1) ((G.diagram (τ p.1) (mem_univ _)).strand_mem_support_or r ?_)
    exact hJ.imp id fun h => dirParam_mem_Icc (h hp.2)
  have hbandR : ∀ s s', τ s = s' → ∀ r t, (R s').band I ψ r t = band r (s, t) := by
    rintro s _ rfl r t
    show tangentMap _ _ ψ ⟨G.strand r (τ s, dirParam _ t), (R (τ s)).side r (dirParam _ t)⟩ = _
    rw [hRs (τ s)]
    rfl
  -- the squares
  have hsh : ∀ t c, MapsTo (fun q : ℝ × ℝ => (g c (t, q), q.2)) unitSquare unitSquare :=
    fun t c => (bijOn_shear ((hg t).contDiff c) ((hg t).side c) ((hg t).pos c)).mapsTo
  choose ρ hρ hρid hρN using fun c => exists_clamp_family
    (f := fun p => G.plaque c (p.1, g c p, p.2.2))
    ((hP c).comp (contDiff_fst.prodMk ((hgs c).prodMk
      (contDiff_snd.comp contDiff_snd)))).continuous hψ.isOpen fun t _ q hq =>
        hN t (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ (hsh t c hq)⟩))
  let sq : Fin G.graph.coupons → ℝ × ℝ × ℝ → M := fun c p =>
    ψ (G.plaque c (τ p.1, g c (τ p.1, ρ c p.2), (ρ c p.2).2))
  have hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (sq c) := fun c => by
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (τ p.1, ρ c p.2) :=
      (hτ.comp contDiff_fst).prodMk ((hρ c).comp contDiff_snd)
    exact hψ.smooth.comp_contMDiff ((hP c).comp ((hτ.comp contDiff_fst).prodMk
      (((hgs c).comp hd).prodMk (contDiff_snd.comp ((hρ c).comp contDiff_snd))))).contMDiff
      fun p => hρN c _ (hτI p.1) _
  have hsqR : ∀ s s', τ s = s' → ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      (R s').coupon hψ (hN s') c q = sq c (s, q) := by
    rintro s _ rfl c q hq
    have hq' : q ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq
    rw [(R (τ s)).coupon_eq hψ _ c hq', hRg (τ s)]
    show _ = ψ (G.plaque c (τ s, g c (τ s, ρ c q), (ρ c q).2))
    rw [hρid c hq']
    rfl
  refine ⟨R 0, R 1, fun i => band (Realisation.loopIndex (G.diagram 0 (mem_univ 0)) i).1,
    fun i => band (Realisation.edgeIndex (G.diagram 0 (mem_univ 0)) i).1, sq,
    fun i => ?_, fun i => hband _ _ (Or.inr subset_rfl), hsq, fun s => ?_, fun i t => ?_,
    fun i t _ => ?_, fun c q hq => ?_, ?_⟩
  · rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact hband _ _ (Or.inl (Realisation.loopIndex (G.diagram 0 (mem_univ 0)) i).2)
  · exact ⟨(R (τ s)).embedded Λ hψ (hN _) (not_isFree_empty _), Equiv.refl _, Equiv.refl _,
      Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun i t => hbandR s _ rfl _ t,
      fun i t _ => hbandR s _ rfl _ t, hsqR s _ rfl⟩
  · exact (hbandR 0 0 hτ0 _ t).symm
  · exact (hbandR 0 0 hτ0 _ t).symm
  · exact (hsqR 0 0 hτ0 c q hq).symm
  · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun i t => hbandR 1 1 hτ1 _ t, fun i t _ => hbandR 1 1 hτ1 _ t,
      hsqR 1 1 hτ1⟩

end Links5

end
