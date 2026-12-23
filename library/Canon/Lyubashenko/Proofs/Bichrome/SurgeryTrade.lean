import Canon.Lyubashenko.Proofs.Bichrome.Presentations
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.AppendedCores

/-!
# Surgery on red cores

Let a framed link in space present a manifold and read a graph there, and let tubes miss the graph
and have cores that come from space off the link.  The link with these cores presents the surgery
along the tubes and reads the graph carried there.  So the normalised red value of the surgery is
a power of `D⁻¹` and of `dm / D` times that of the manifold with the cores added in red.

## Main results

* `Canon.RibbonValue.RedLaws.normalised_eq_of_surgeryTrade`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel
open EmbeddedRibbonGraph (IsCarriedBy)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N : ClosedOrientedManifold 3} {n : ℕ} {θ : Fin n → Circle × ℂ → M.carrier}
  {θ' : Fin n → Circle × ℂ → N.carrier} {φ : M.carrier → N.carrier}

/-- A link presenting `M` with cores that come from space off it reads after the surgery along
their tubes every graph that it read off them before. -/
theorem exists_isCarriedBy_appended
    (hgl : IsFramedSurgeryGluing M.orientation N.orientation θ θ' φ)
    {F T : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → M.carrier} (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents)
    (hcurve : ∀ i t, T.curve (e (.inl i)) t = F.curve i t)
    (hcore : ∀ j t, ψ (toSphereThree (T.curve (e (.inr j)) t)) = θ j (Link.tubeCover (t, 0)))
    {R : ClosedGraph C} (hR : Disjoint F.toLink.image R.1.image)
    {G : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M.carrier}
    (hc : IsCarriedBy (ψ ∘ toSphereThree) R.1 G)
    (hG : Disjoint G.image (⋃ j, coreCircle (θ j)))
    {Y : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) N.carrier} (hY : IsCarriedBy φ G Y) :
    Disjoint T.toLink.image R.1.image ∧ IsCarriedBy ((φ ∘ ψ) ∘ toSphereThree) R.1 Y := by
  have H := hgl.isSurgeryExchange
  have hcores : tubeCores (fun j => θ j ∘ Link.tubeCover) = ⋃ j, coreCircle (θ j) :=
    tubeCores_comp_tubeCover θ
  refine ⟨disjoint_left.2 fun x hx hxR => ?_, ?_⟩
  · obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i | j, rfl⟩ := e.surjective c
    · exact disjoint_left.1 hR (mem_iUnion.2 ⟨i, t, (hcurve i t).symm⟩) hxR
    · refine disjoint_left.1 hG (hc.image_eq.subset ⟨_, hxR, rfl⟩) ?_
      rw [← hcores]
      exact mem_iUnion.2 ⟨j, t, (hcore j t).symm⟩
  · refine IsCarriedBy.trans_of_contMDiffOn (f := ψ ∘ toSphereThree) (g := φ)
      (fun p hp => (g.isLocalDiffeomorphAt_comp_toSphereThree
        (disjoint_right.1 hR hp)).mdifferentiableAt (by simp))
      H.source_tubes.isCompact_tubeCores.isClosed.isOpen_compl
      (fun p hp hm => disjoint_left.1 hG hp (hcores ▸ hm))
      (fun p hp => (H.isLocalDiffeomorphAt p hp).contMDiffAt.contMDiffWithinAt)
      (fun p hp => (bijective_differential (H.isLocalDiffeomorphAt p
        fun hm => disjoint_left.1 hG hp (hcores ▸ hm)) (by simp)).injective) hc hY

namespace RedLaws

variable {k : Type w} [Field k] {Z : ClosedGraph C → k} {ρ : C} {Adm : ClosedGraph C → Prop}
  {dp dm : k}

/-- **Surgery on red cores.**  If `F` presents `M`, reads the graph `G` as `R` and has the cores
of the tubes in its exterior, and a surgery gluing of the surgery `N` along the tubes reads the
graph carried there, then the normalised value of the latter is `D⁻ⁿ (dm / D) ^ Δσ` times that of
`R` with the cores in red beside `F`; `T` is `F` with the cores appended. -/
theorem normalised_eq_of_surgeryTrade (hZ : RedLaws Z ρ Adm dp dm)
    (hgl : IsFramedSurgeryGluing M.orientation N.orientation θ θ' φ)
    {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hθ : ∀ j (t : ℝ), ∃ x ∉ F.toLink.image,
      ψ (toSphereThree x) = θ j (Link.tubeCover (t, 0)))
    {R : ClosedGraph C} (hR : Disjoint F.toFramedLink.image R.1.image) (hA : Adm R)
    {G : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M.carrier}
    (hc : IsCarriedBy (ψ ∘ toSphereThree) R.1 G)
    (hG : Disjoint G.image (⋃ j, coreCircle (θ j)))
    {Y : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) N.carrier} (hY : IsCarriedBy φ G Y)
    {F' : SpatialFramedLink} {τ' : Fin F'.numComponents → ℝ × ℂ → E3}
    {ψ' : SphereThree → N.carrier} {σ' : Fin F'.numComponents → ℝ × ℂ → N.carrier}
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing N.orientation τ' ψ' σ')
    {R' : ClosedGraph C} (hR' : Disjoint F'.toFramedLink.image R'.1.image)
    (hc' : IsCarriedBy (ψ' ∘ toSphereThree) R'.1 Y) {D : k} (hD : D * D = dp * dm) :
    ∃ (T : SpatialFramedLink) (e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents)
      (K : SpatialFramedLink) (eK : Fin n ≃ Fin K.numComponents)
      (hK : Disjoint K.toFramedLink.image R.1.image)
      (hF : Disjoint F.toFramedLink.image (redLoops ρ R K hK).1.image),
      (∀ i i', T.linkingMatrix (e (.inl i)) (e (.inl i')) = F.linkingMatrix i i') ∧
      (∀ u, hgl.link.isEmbeddedTubeFamily.values u ∈
        linkingRelation (T.linkingMatrix.submatrix e e)) ∧
      (∀ j t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        ⟨K.curve (eK j) t, K.framing (eK j) t⟩ =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩) ∧
      (D ^ (F'.numComponents + 1))⁻¹ * (dm / D) ^ ((F'.sigmaPos : ℤ) - F'.sigmaNeg) *
          Z (redLoops ρ R' F' hR') =
        (D ^ n)⁻¹ *
          (dm / D) ^ (((T.sigmaPos : ℤ) - T.sigmaNeg) - ((F.sigmaPos : ℤ) - F.sigmaNeg)) *
          ((D ^ (F.numComponents + 1))⁻¹ * (dm / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) *
            Z (redLoops ρ (redLoops ρ R K hK) F hF)) := by
  classical
  obtain ⟨τ₁, σ₁, hτ₁, g₁, hl₁⟩ := g.exists_oriented hτ
  let F₁ : SpatialFramedLink := ⟨F.toLink, Link.tubeVector τ₁, hτ₁.1.isFraming_tubeVector⟩
  have hF₁ : F₁.framingNumber = F.framingNumber := funext fun c =>
    SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ (hτ₁.hasPushOffLinking c)
  have hpos : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τ₁ i) p := fun i p =>
    PreservesOrientationAt.of_comp_left (g := toSphereThree)
      (preservesOrientationAt_toSphereThree _)
      ((hl₁.preservesOrientationAt_tubeCover i p).congr (Filter.Eventually.of_forall fun q =>
        congrArg toSphereThree (Link.onSolidTorus_tubeCover (hτ₁.1.periodic i) q).symm))
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((hτ₁.1.smooth i).differentiable (by simp) _).mdifferentiableAt
  obtain ⟨T, e, τT, σT, δ, -, hτT, gT, -, hblock, hTF, hTK, -, -, hvals⟩ :=
    SpatialFramedLink.exists_appendedCores hgl (F := F₁)
      (show F₁.toLink.HasTubeFramings τ₁ F₁.framingNumber by rw [hF₁]; exact hτ₁)
      (fun _ _ => rfl) hpos g₁ hθ
  have hcurve : ∀ i t, T.curve (e (.inl i)) t = F.curve i t := fun i t => (hTF i t).1
  have hcore : ∀ j t, ψ (toSphereThree (T.curve (e (.inr j)) t)) = θ j (Link.tubeCover (t, 0)) :=
    fun j t => congrArg Bundle.TotalSpace.proj (hTK j t)
  have hblock' : ∀ i i', T.linkingMatrix (e (.inl i)) (e (.inl i')) = F.linkingMatrix i i' :=
    fun i i' => (hblock i i').trans (by
      simp only [SpatialFramedLink.linkingMatrix, hF₁]
      rfl)
  have hnum : ∀ i, T.framingNumber (e (.inl i)) = F.framingNumber i := fun i => by
    simpa [SpatialFramedLink.linkingMatrix] using hblock' i i
  obtain ⟨hTR, hcT⟩ := exists_isCarriedBy_appended hgl g₁ e hcurve hcore
    (F.toFramedLink_image_eq ▸ hR) hc hG hY
  have hdT : Disjoint T.toFramedLink.image R.1.image := T.toFramedLink_image_eq ▸ hTR
  let f : Fin F.numComponents ↪ Fin T.numComponents :=
    ⟨fun i => e (.inl i), e.injective.comp Sum.inl_injective⟩
  let q : Fin n ↪ Fin T.numComponents :=
    ⟨fun j => e (.inr j), e.injective.comp Sum.inr_injective⟩
  let e₂ : Fin T.numComponents ≃ Fin n ⊕ Fin F.numComponents :=
    e.symm.trans (Equiv.sumComm _ _)
  obtain ⟨hK, hF₂, -, hsplit⟩ := hZ.split hA T.toFramedLink (T.selectComponents q).toFramedLink
    (T.selectComponents f).toFramedLink e₂ (fun a => by
      obtain ⟨i | j, rfl⟩ := e.surjective a
      · erw [show e₂ (e (.inl i)) = .inr i from congrArg Sum.swap (e.symm_apply_apply (.inl i))]
        rfl
      · erw [show e₂ (e (.inr j)) = .inl j from congrArg Sum.swap (e.symm_apply_apply (.inr j))]
        rfl) hdT
  let K := T.selectComponents q
  have hAK : Adm (redLoops ρ R K hK) := hZ.adm_withLoops _ hK hA
  have hF : Disjoint F.toFramedLink.image (redLoops ρ R K hK).1.image := by
    rw [F.toFramedLink_image_eq]
    rw [(T.selectComponents f).toFramedLink_image_eq] at hF₂
    refine hF₂.mono_left fun x hx => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, t, hcurve i t⟩
  refine ⟨T, e, K, Equiv.refl _, hK, hF, hblock', hvals, hTK, ?_⟩
  have hval : Z (redLoops ρ R T hdT) = Z (redLoops ρ (redLoops ρ R K hK) F hF) :=
    hsplit.trans (hZ.congr_framingNumber hAK (T.selectComponents f) F (Equiv.refl _)
      (fun i t => (hcurve i t).symm) (fun i => (hnum i).symm) hF₂ hF)
  rw [← hZ.normalised_eq_of_gluings hτT gT hτ' g' hA hdT hR' hcT hc' hD, hval,
    show T.numComponents = F.numComponents + n by simpa using (Fintype.card_congr e).symm]
  have hD0 : D ≠ 0 := fun h => mul_ne_zero hZ.dp_ne_zero hZ.dm_ne_zero (by rw [← hD, h, mul_zero])
  rw [show ((T.sigmaPos : ℤ) - T.sigmaNeg) =
      (((T.sigmaPos : ℤ) - T.sigmaNeg) - ((F.sigmaPos : ℤ) - F.sigmaNeg)) +
        ((F.sigmaPos : ℤ) - F.sigmaNeg) by ring,
    zpow_add₀ (div_ne_zero hZ.dm_ne_zero hD0), add_sub_cancel_right,
    show F.numComponents + n + 1 = n + (F.numComponents + 1) by ring, pow_add, mul_inv]
  ring

end RedLaws

end Canon.RibbonValue

end
