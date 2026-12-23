import Canon.Bridge.Proofs.SpinModular.Pair.DualReading
import Canon.Bridge.Proofs.SpinModular.Pair.NormalisationCancel
import Canon.Bridge.Proofs.SpinModular.Pair.ParallelCores
import Canon.Lyubashenko.Proofs.Bichrome.PairDeletion
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaDual
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedUnion
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores

/-!
# Two surgery presentations of one manifold with a graph give one normalised value

Let two framed links in space be glued onto one manifold and let graphs off them become one graph
there. The second link with the duals of the first presents the sphere. Evaluated beside red
meridians of the duals by the surgery formula, and with the duals deleted with their meridians,
it shows that the two values with red links, normalised by a root of the product of the two circle
factors, are equal.

## Main results

* `Canon.RibbonValue.RedLaws.normalised_eq_of_gluings`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.RibbonValue

open Skein.RibbonLevel
open EmbeddedRibbonGraph (IsCarriedBy)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace RedLaws

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {Z : ClosedGraph C → k} {ρ : C} {Adm : ClosedGraph C → Prop}
  {dp dm : k}

/-- Framing numbers are read from the curve and the field of the component. -/
private theorem framingNumber_of_eq {A B : SpatialFramedLink} {i : Fin A.numComponents}
    {j : Fin B.numComponents} (hc : A.curve i = B.curve j) (hf : A.framing i = B.framing j) :
    A.framingNumber i = B.framingNumber j := by
  have hp : ∀ ε, A.pushOff i ε = B.pushOff j ε := fun ε => funext fun t => by
    show A.curve i t + ε • A.framing i t = B.curve j t + ε • B.framing j t
    rw [hc, hf]
  simp only [SpatialFramedLink.framingNumber, hp, hc]

/-- Linking data of a dual presentation turn the formula with deleted duals into equal normalised
values. -/
private theorem normalised_eq (hZ : RedLaws Z ρ Adm dp dm) {F F' T : SpatialFramedLink}
    (e : Fin F'.numComponents ⊕ Fin F.numComponents ≃ Fin T.numComponents)
    (hdet : IsUnit T.linkingMatrix.det)
    (h₂ : ∀ i j, T.linkingMatrix (e (.inl i)) (e (.inl j)) = F'.linkingMatrix i j)
    (s : Fin F.numComponents → ℤˣ) (hs : ∀ i j, F.linkingMatrix i j =
      -(s i * s j : ℤ) * T.linkingMatrix⁻¹ (e (.inr i)) (e (.inr j)))
    {D : k} (hD : D * D = dp * dm) {x x' : k}
    (h : (dp * dm) ^ F.numComponents * x' = dp ^ T.sigmaPos * dm ^ T.sigmaNeg * x) :
    (D ^ (F.numComponents + 1))⁻¹ * (dm / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) * x =
      (D ^ (F'.numComponents + 1))⁻¹ * (dm / D) ^ ((F'.sigmaPos : ℤ) - F'.sigmaNeg) * x' := by
  obtain ⟨m, hF', hF, hp, hn⟩ :=
    IntegralForm.sigPos_sigNeg_eq_add_of_dual T.isSymm_linkingMatrix hdet e h₂ s hs
  rw [Fintype.card_fin] at hF hF'
  change F.sigmaPos + F.sigmaNeg + m = _ at hF
  change F'.sigmaPos + F'.sigmaNeg + m = _ at hF'
  change T.sigmaPos = F'.sigmaPos + F.sigmaNeg + m at hp
  change T.sigmaNeg = F'.sigmaNeg + F.sigmaPos + m at hn
  have hD0 : D ≠ 0 := fun e => mul_ne_zero hZ.dp_ne_zero hZ.dm_ne_zero (by rw [← hD, e, mul_zero])
  rw [← hF, ← hF']
  refine normalisation_cancel hD0 (div_ne_zero hZ.dm_ne_zero hD0) ?_
  have h1 : dp = D / (dm / D) := by
    rw [div_div_eq_mul_div, hD, mul_div_cancel_right₀ _ hZ.dm_ne_zero]
  have h2 : dm = dm / D * D := (div_mul_cancel₀ _ hD0).symm
  rw [hD, hF, h, hp, hn, ← h1, ← h2]

variable {M : ClosedOrientedManifold 3} {F F' : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
  {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M.carrier}
  {σ' : Fin F'.numComponents → ℝ × ℂ → M.carrier} {G G' : ClosedGraph C}
  {X : EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M.carrier}

/-- A graph with loops is carried into the sphere part by part. -/
private theorem isCarriedBy_withLoops_inSphere {f : E3 → SphereThree}
    (L L' : FramedLink (𝓡 3) E3) (c : Fin L.numComponents → C) (c' : Fin L'.numComponents → C)
    (hd : Disjoint L.image G'.1.image) (hd' : Disjoint L'.image G.1.image)
    (h₁ : IsCarriedBy f (L.toRibbonGraph (Coupon := CouponColour C) c).1
      ((L'.toRibbonGraph (Coupon := CouponColour C) c').1.map
        contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective))
    (h₂ : IsCarriedBy f G'.1 (inSphere G)) :
    IsCarriedBy f (withLoops G' L c hd).1 (inSphere (withLoops G L' c' hd')) := by
  have hdis := Set.disjoint_image_of_injective toSphereThree_injective
    (hd'.mono_left (FramedLink.image_toRibbonGraph (Coupon := CouponColour C) L' c').le)
  rw [← EmbeddedRibbonGraph.image_map _ contMDiff_toSphereThree toSphereThree_injective
    mfderiv_toSphereThree_injective, ← EmbeddedRibbonGraph.image_map _ contMDiff_toSphereThree
    toSphereThree_injective mfderiv_toSphereThree_injective] at hdis
  have h := h₁.union h₂ (hd.mono_left (FramedLink.image_toRibbonGraph L c).le) hdis
  refine cast (congrArg _ ?_) h
  exact (EmbeddedRibbonGraph.map_union _ _
    (hd'.mono_left (FramedLink.image_toRibbonGraph L' c').le) _ _ _ hdis).symm

/-- The duals are deleted with their meridians. -/
private theorem value_duals (hZ : RedLaws Z ρ Adm dp dm) {T : SpatialFramedLink}
    (eT : Fin F'.numComponents ⊕ Fin F.numComponents ≃ Fin T.numComponents)
    {τ₁ : Fin T.numComponents → ℝ × ℂ → E3} (hτ₁ : T.toLink.HasTubeFramings τ₁ T.framingNumber)
    (hcurve : ∀ i t, T.curve (eT (.inl i)) t = F'.curve i t)
    (hnum : ∀ i, T.framingNumber (eT (.inl i)) = F'.framingNumber i) (hA' : Adm G')
    (hsmall : ∀ c q, τ₁ c q ∉ G'.1.image) (hd' : Disjoint F'.toFramedLink.image G'.1.image)
    (hdm : Disjoint (meridians hτ₁.1 (fun j => eT (.inr j))
      (eT.injective.comp Sum.inr_injective)).toFramedLink.image G'.1.image)
    (hdT : Disjoint
      (⟨T.toLink, Link.tubeVector τ₁, hτ₁.1.isFraming_tubeVector⟩ :
        SpatialFramedLink).toFramedLink.image
      (redLoops ρ G' (meridians hτ₁.1 (fun j => eT (.inr j))
        (eT.injective.comp Sum.inr_injective)) hdm).1.image) :
    Z (redLoops ρ (redLoops ρ G' (meridians hτ₁.1 (fun j => eT (.inr j))
        (eT.injective.comp Sum.inr_injective)) hdm)
        ⟨T.toLink, Link.tubeVector τ₁, hτ₁.1.isFraming_tubeVector⟩ hdT) =
      (dp * dm) ^ F.numComponents * Z (redLoops ρ G' F' hd') := by
  let Tv : SpatialFramedLink := ⟨T.toLink, Link.tubeVector τ₁, hτ₁.1.isFraming_tubeVector⟩
  have hTv : Tv.framingNumber = T.framingNumber := funext fun c =>
    SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ (hτ₁.hasPushOffLinking c)
  have hιinj : Function.Injective fun j => eT (.inr j) := eT.injective.comp Sum.inr_injective
  let m : SpatialFramedLink := meridians hτ₁.1 (fun j => eT (.inr j)) hιinj
  have hmT : ∀ j t, m.curve j t ∉ T.toLink.image := fun j t hm => by
    obtain ⟨c, u, hu⟩ := mem_iUnion.1 hm
    rw [← hτ₁.1.core] at hu
    exact Circle.coe_ne_zero _ (hτ₁.1.eq_imp _ _ _ _ hu).2.1.symm
  have hG'T : ∀ x ∈ G'.1.image, x ∉ T.toLink.image := fun x hx hm => by
    obtain ⟨c, u, rfl⟩ := mem_iUnion.1 hm
    exact hsmall c (u, 0) ((hτ₁.1.core c u).symm ▸ hx)
  let R' : ClosedGraph C := redLoops ρ G' m hdm
  -- the meridians and the presentation as one link
  have hap : m.IsApart Tv := fun j c s t h => hmT j s (mem_iUnion.2 ⟨c, t, h.symm⟩)
  set U := m.join Tv hap
  have hcl : ∀ j, U.curve (Fin.castAdd _ j) = m.curve j :=
    fun j => SpatialFramedLink.join_curve_left hap j
  have hcr : ∀ c, U.curve (Fin.natAdd _ c) = Tv.curve c :=
    fun c => SpatialFramedLink.join_curve_right hap c
  have hnr : ∀ c, U.framingNumber (Fin.natAdd _ c) = T.framingNumber c := fun c =>
    (framingNumber_of_eq (hcr c) (SpatialFramedLink.join_framing_right hap c)).trans
      (congrFun hTv c)
  have hUd : Disjoint U.toFramedLink.image G'.1.image := by
    rw [U.toFramedLink_image_eq]
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    change Fin (m.numComponents + T.numComponents) at i
    induction i using Fin.addCases with
    | left j =>
      rw [hcl] at hx'
      exact hsmall _ _ hx'
    | right c =>
      rw [hcr] at hx'
      exact hG'T _ hx' (mem_iUnion.2 ⟨c, t, rfl⟩)
  have hjoin : Z (redLoops ρ G' U hUd) = Z (redLoops ρ R' Tv hdT) := by
    have hband : ∀ i, U.toFramedLink.band i =
        Sum.elim m.toFramedLink.band Tv.toFramedLink.band (finSumFinEquiv.symm i) := fun i => by
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      refine Eq.trans ?_ (congrArg (Sum.elim m.toFramedLink.band Tv.toFramedLink.band)
        (Equiv.symm_apply_apply _ i)).symm
      funext t
      rcases i with j | j
      · exact congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E3)) (congrFun (hcl j) t)
          (congrFun (SpatialFramedLink.join_framing_left hap j) t)
      · exact congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E3)) (congrFun (hcr j) t)
          (congrFun (SpatialFramedLink.join_framing_right hap j) t)
    obtain ⟨h₁, h₂, -, hval⟩ := hZ.split hA' U.toFramedLink m.toFramedLink Tv.toFramedLink
      finSumFinEquiv.symm hband hUd
    exact hval
  -- the duals are deleted with their meridians
  let f : Fin F'.numComponents ↪ Fin U.numComponents :=
    ⟨fun l => Fin.natAdd m.numComponents (eT (.inl l)),
      (Fin.natAdd_injective _ _).comp (eT.injective.comp Sum.inl_injective)⟩
  let p : Fin F.numComponents ⊕ Fin F.numComponents → Fin U.numComponents :=
    Sum.elim (fun j => Fin.natAdd m.numComponents (eT (.inr j)))
      fun j => Fin.castAdd T.numComponents j
  have hp : Function.Injective p := by
    refine ((Fin.natAdd_injective _ _).comp hιinj).sumElim (Fin.castAdd_injective _ _)
      fun j j' h => ?_
    have h' : m.numComponents + (eT (.inr j) : ℕ) = j' := congrArg Fin.val h
    have : (j' : ℕ) < m.numComponents := j'.isLt
    omega
  let q : Fin (F.numComponents + F.numComponents) ↪ Fin U.numComponents :=
    ⟨p ∘ finSumFinEquiv.symm, hp.comp finSumFinEquiv.symm.injective⟩
  have hne : ∀ l y, f l ≠ p y := by
    rintro l (j | j) h
    · exact Sum.inl_ne_inr (eT.injective (Fin.natAdd_injective _ _ h))
    · have h' : m.numComponents + (eT (.inl l) : ℕ) = j := congrArg Fin.val h
      have : (j : ℕ) < m.numComponents := j.isLt
      omega
  have hbij : Function.Bijective (Sum.elim f q) := by
    refine ⟨f.injective.sumElim q.injective fun l x => hne l _, fun i => ?_⟩
    change Fin (m.numComponents + T.numComponents) at i
    induction i using Fin.addCases with
    | left j => exact ⟨.inr (finSumFinEquiv (.inr j)),
        congrArg p (finSumFinEquiv.symm_apply_apply (.inr j))⟩
    | right c =>
      obtain ⟨l | j, rfl⟩ := eT.surjective c
      · exact ⟨.inl l, rfl⟩
      · exact ⟨.inr (finSumFinEquiv (.inl j)),
          congrArg p (finSumFinEquiv.symm_apply_apply (.inl j))⟩
  let e₂ : Fin U.numComponents ≃ Fin F'.numComponents ⊕ Fin (F.numComponents + F.numComponents) :=
    (Equiv.ofBijective _ hbij).symm
  obtain ⟨h₁, h₂, -, hval⟩ := hZ.split hA' U.toFramedLink (U.selectComponents f).toFramedLink
    (U.selectComponents q).toFramedLink e₂ (fun i => by
      obtain ⟨i, rfl⟩ := e₂.symm.surjective i
      refine Eq.trans ?_ (congrArg (Sum.elim (U.selectComponents f).toFramedLink.band
        (U.selectComponents q).toFramedLink.band) (e₂.apply_symm_apply i)).symm
      cases i <;> rfl) hUd
  have hq : ∀ x, q (finSumFinEquiv x) = p x := fun x => congrArg p (Equiv.symm_apply_apply _ x)
  have hdel : Z (redLoops ρ G' U hUd) =
      (dp * dm) ^ F.numComponents * Z (redLoops ρ G' (U.selectComponents f) h₁) := by
    refine hval.trans (hZ.value_meridianPairs hτ₁ (fun j => eT (.inr j)) hιinj
      (hZ.adm_withLoops _ h₁ hA') (fun j x hx => ?_) _ finSumFinEquiv (fun j t => ?_)
      (fun j => ?_) (fun j t => ?_) (fun j t => ?_) h₂)
    · rw [image_withLoops, (U.selectComponents f).toFramedLink_image_eq] at hx
      rcases hx with hx | hx
      · obtain ⟨l, t, hl⟩ := mem_iUnion.1 hx
        have hl' : T.curve (eT (.inl l)) t = τ₁ (eT (.inr j)) x :=
          (congrFun (hcr (eT (.inl l))) t).symm.trans hl
        rw [← hτ₁.1.core] at hl'
        exact Sum.inl_ne_inr (eT.injective (hτ₁.1.eq_imp _ _ _ _ hl').1)
      · exact hsmall _ _ hx
    · exact (congrArg (fun i => U.curve i t) (hq (.inl j))).trans (congrFun (hcr _) t)
    · exact (congrArg (fun i => U.framingNumber i) (hq (.inl j))).trans (hnr _)
    · exact (congrArg (fun i => U.curve i t) (hq (.inr j))).trans (congrFun (hcl _) t)
    · exact (congrArg (fun i => U.framing i t) (hq (.inr j))).trans
        (congrFun (SpatialFramedLink.join_framing_left hap j) t)
  have hleft : Z (redLoops ρ G' (U.selectComponents f) h₁) = Z (redLoops ρ G' F' hd') :=
    hZ.congr_framingNumber hA' (U.selectComponents f) F' (Equiv.refl _)
      (fun l t => (hcurve l t).symm.trans (congrFun (hcr (eT (.inl l))) t).symm)
      (fun l => (hnum l).symm.trans (hnr _).symm) h₁ hd'
  rw [← hleft, ← hdel, hjoin]

/-- The case in which the cores of the first gluing come from space off the second link. -/
private theorem normalised_eq_of_cores (hZ : RedLaws Z ρ Adm dp dm)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing M.orientation τ' ψ' σ')
    (hcores : ∀ i t, ∃ x ∉ F'.toLink.image, ψ' (toSphereThree x) = σ i (t, 0))
    (hA : Adm G) (hd : Disjoint F.toFramedLink.image G.1.image)
    (hd' : Disjoint F'.toFramedLink.image G'.1.image)
    (hc : IsCarriedBy (ψ ∘ toSphereThree) G.1 X) (hc' : IsCarriedBy (ψ' ∘ toSphereThree) G'.1 X)
    {D : k} (hD : D * D = dp * dm) :
    (D ^ (F.numComponents + 1))⁻¹ * (dm / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) *
        Z (redLoops ρ G F hd) =
      (D ^ (F'.numComponents + 1))⁻¹ * (dm / D) ^ ((F'.sigmaPos : ℤ) - F'.sigmaNeg) *
        Z (redLoops ρ G' F' hd') := by
  classical
  have hA' : Adm G' := hZ.adm_carried hc hc' hA
  obtain ⟨T, eT, τT, χ, σT, δ, δ₂, hδ, hδ₂, hτT, -, gT, hinl, hnum, hinr, -, hσr, hχ, hdet,
    sg, hsg⟩ := SpatialFramedLink.exists_dualPresentation hτ g hτ' g' hcores
  have hto := toSphereThree_injective
  have hcurveT : ∀ c u, T.curve c u = τT c (u, 0) := fun c u => (hτT.1.core c u).symm
  have hcurve : ∀ i t, T.curve (eT (.inl i)) t = F'.curve i t := fun i t => by
    rw [hcurveT, hinl, squeeze_zero, hτ'.1.core]
  have hdF : Disjoint F.toLink.image G.1.image := F.toFramedLink_image_eq ▸ hd
  have hdF' : Disjoint F'.toLink.image G'.1.image := F'.toFramedLink_image_eq ▸ hd'
  have hGF : ∀ x ∈ G.1.image, x ∉ F.toLink.image := fun x hx => disjoint_right.1 hdF hx
  have hGs : ∀ x ∈ G.1.image, toSphereThree x ∉ F.toLink.sphereImage := fun x hx hm =>
    hGF x hx (hto.mem_set_image.1 hm)
  -- the second graph avoids the presentation of the sphere
  have hG'T : ∀ x ∈ G'.1.image, x ∉ T.toLink.image := fun x hx hm => by
    obtain ⟨c, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨l | j, rfl⟩ := eT.surjective c
    · exact disjoint_right.1 hdF' hx
        (mem_iUnion.2 ⟨l, u, (hcurve l u).symm.trans hu⟩)
    · have h := hinr j (u, 0)
      rw [squeeze_zero, ← hcurveT, hu] at h
      have hX : ψ' (toSphereThree x) ∈ X.image := hc'.image_eq ▸ mem_image_of_mem _ hx
      rw [← hc.image_eq] at hX
      obtain ⟨y, hy, e⟩ := hX
      exact g.core_notMem j u ⟨_, hGs y hy, e.trans h⟩
  -- tubes of the presentation missing the second graph
  have hcoresT : tubeCores τT ⊆ G'.1.imageᶜ := fun x hx hm => by
    obtain ⟨c, u, rfl⟩ := mem_iUnion.1 hx
    exact hG'T _ hm (mem_iUnion.2 ⟨c, u, hcurveT c u⟩)
  obtain ⟨δ', hδ', hsmall⟩ := hτT.1.isTubeSystem.exists_shrink_subset
    G'.1.isCompact_image.isClosed.isOpen_compl hcoresT
  let τ₁ : Fin T.numComponents → ℝ × ℂ → E3 := fun c q => τT c (q.1, squeeze δ' q.2)
  have hτ₁ : T.toLink.HasTubeFramings τ₁ T.framingNumber := hτT.shrink fun _ => hδ'
  let σ₁ : Fin T.numComponents → ℝ × ℂ → SphereThree := fun c q => σT c (q.1, squeeze δ' q.2)
  have E : IsSurgeryExchange (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (fun c q => toSphereThree (τ₁ c q)) σ₁ χ := gT.isSurgeryExchange.shrink hδ'
  let θ : Fin F.numComponents → ℝ × ℂ → E3 :=
    fun j q => τ j (q.1, squeeze δ (squeeze δ' q.2))
  have hθ : F.toLink.HasTubeFramings θ F.framingNumber :=
    (hτ.shrink fun _ => hδ).shrink fun _ => hδ'
  have hσ₁ : ∀ j, σ₁ (eT (.inr j)) = toSphereThree ∘ θ j := fun j => funext fun q => hσr j _
  -- the comparison of exteriors carries the second graph to the first
  have hopenT : IsOpen T.toLink.imageᶜ := T.toLink.isCompact_image.isClosed.isOpen_compl
  have houtT : ∀ x ∉ T.toLink.image, toSphereThree x ∉ T.toLink.sphereImage :=
    fun x hx hm => hx (hto.mem_set_image.1 hm)
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have hcar : IsCarriedBy (χ ∘ toSphereThree) G'.1 (inSphere G) := by
    refine IsCarriedBy.of_comp (f := ψ) (V := F.toLink.sphereImageᶜ)
      ((F.toLink.isCompact_image.image continuous_toSphereThree).isClosed.isOpen_compl)
      g.exterior_injective g.exterior_localDiffeomorph ?_ (fun x hx => ⟨?_, ?_⟩) hc'
      (hc.map_source contMDiff_toSphereThree toSphereThree_injective
        mfderiv_toSphereThree_injective fun x hx =>
          (g.exterior_localDiffeomorph _ (hGs x hx)).mdifferentiableAt (by simp))
    · show (inSphere G).image ⊆ _
      rw [inSphere, G.1.image_map]
      rintro _ ⟨x, hx, rfl⟩
      exact hGs x hx
    · exact ((gT.exterior_localDiffeomorph _ (houtT x (hG'T x hx))).mdifferentiableAt
        (by simp)).comp x (contMDiff_toSphereThree.mdifferentiable (by simp) x)
    · exact eventually_of_mem (hopenT.mem_nhds (hG'T x hx)) fun z hz => (hχ _ (houtT z hz)).2
  have hθG : ∀ j q, θ j q ∉ G.1.image := fun j q hq => by
    by_cases hz : q.2 = 0
    · refine hGF _ hq (mem_iUnion.2 ⟨j, q.1, ?_⟩)
      show F.curve j q.1 = θ j q
      rw [← hθ.1.core, show (q.1, (0 : ℂ)) = q from Prod.ext rfl hz.symm]
    · have h : toSphereThree (θ j q) ∈ (inSphere G).image :=
        (G.1.image_map _ _ _).ge (mem_image_of_mem _ hq)
      rw [← hcar.image_eq] at h
      obtain ⟨x, hx, e⟩ := h
      obtain ⟨z, hz⟩ := exists_mem_tube_of_exchange gT hτ₁.1 E (hσ₁ j) hz (hG'T x hx) e
      exact hsmall (eT (.inr j)) z (show τ₁ _ z ∈ _ from hz ▸ hx)
  -- the presentation with the fields of the small tubes
  let Tv : SpatialFramedLink := ⟨T.toLink, Link.tubeVector τ₁, hτ₁.1.isFraming_tubeVector⟩
  have hTv : Tv.framingNumber = T.framingNumber := funext fun c =>
    SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ _ (hτ₁.hasPushOffLinking c)
  have hτTv : Tv.toLink.HasTubeFramings τT Tv.framingNumber := by rw [hTv]; exact hτT
  have hTvM : Tv.linkingMatrix = T.linkingMatrix := by
    funext c d
    simp only [SpatialFramedLink.linkingMatrix, hTv]
    rfl
  let P : SphereSurgery := ⟨Tv, τT, χ, σT, hτTv, gT⟩
  have hιinj : Function.Injective fun j => eT (.inr j) := eT.injective.comp Sum.inr_injective
  let m : SpatialFramedLink := meridians hτ₁.1 (fun j => eT (.inr j)) hιinj
  have hmT : ∀ j t, m.curve j t ∉ T.toLink.image := fun j t hm => by
    obtain ⟨c, u, hu⟩ := mem_iUnion.1 hm
    rw [← hτ₁.1.core] at hu
    exact Circle.coe_ne_zero _ (hτ₁.1.eq_imp _ _ _ _ hu).2.1.symm
  have hθsys := hθ.1.isTubeSystem
  have hdm : Disjoint m.toFramedLink.image G'.1.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hsmall _ _ hx'
  have hdp : Disjoint (parallels hθsys).image G.1.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hθG j _ hx'
  -- the surgery formula beside the meridians
  let R : ClosedGraph C := withLoops G (parallels hθsys) (fun _ => ρ) hdp
  let R' : ClosedGraph C := redLoops ρ G' m hdm
  have hdT : Disjoint Tv.toFramedLink.image R'.1.image := by
    rw [image_withLoops, Tv.toFramedLink_image_eq, disjoint_union_right]
    refine ⟨disjoint_left.2 fun x hx hx' => ?_, disjoint_right.2 hG'T⟩
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx'
    exact hmT j t hx
  have hloops : IsCarriedBy (χ ∘ toSphereThree)
      (m.toFramedLink.toRibbonGraph (Coupon := CouponColour C) fun _ => ρ).1
      (((parallels hθsys).toRibbonGraph (Coupon := CouponColour C) fun _ => ρ).1.map
        contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective) := by
    refine .of_tangentMap_eq (Equiv.refl (Fin F.numComponents)) (Equiv.refl (Fin 0))
      (Equiv.refl (Fin 0)) (fun _ => rfl) (fun i => i.elim0) (fun i => i.elim0) (fun j t => ?_)
      (fun i => i.elim0) fun i => i.elim0
    refine Eq.trans (congrArg _ ?_) (tangentMap_meridian E (eT (.inr j)) (hσ₁ j)
      (fun q => (hτ₁.1.isTubeSystem.isLocalDiffeomorph _ q).mdifferentiableAt (by simp))
      (fun q => (hθsys.isLocalDiffeomorph j q).mdifferentiableAt (by simp)) t
      ((gT.exterior_localDiffeomorph _ fun hm =>
        hmT j t (hto.mem_set_image.1 hm)).mdifferentiableAt (by simp)))
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show fderiv ℝ (τ₁ (eT (.inr j))) _ _ = mfderiv _ _ (τ₁ (eT (.inr j))) _ _
    rw [mfderiv_eq_fderiv]
    rfl
  have hAR : Adm R := hZ.adm_withLoops _ hdp hA
  have hformula : Z (redLoops ρ R' Tv hdT) = dp ^ Tv.sigmaPos * dm ^ Tv.sigmaNeg * Z R := by
    exact hZ.value_redLoops_eq_factor_mul P R' R hAR hdT
      (isCarriedBy_withLoops_inSphere m.toFramedLink (parallels hθsys) _ _ hdm hdp hloops hcar)
  have hdual : Z (redLoops ρ R' Tv hdT) =
      (dp * dm) ^ F.numComponents * Z (redLoops ρ G' F' hd') :=
    hZ.value_duals eT hτ₁ hcurve hnum hA' (fun c q => hsmall c q) hd' hdm hdT
  -- the parallels are the first link
  let Fv : SpatialFramedLink := ⟨F.toLink, Link.tubeVector θ, hθ.1.isFraming_tubeVector⟩
  have hdv : Disjoint Fv.toFramedLink.image G.1.image := by
    rw [Fv.toFramedLink_image_eq]
    exact F.toFramedLink_image_eq ▸ hd
  have hright : Z R = Z (redLoops ρ G F hd) := by
    refine (hZ.value_congr (withLoops_parallels_isIsotopic hθsys G hθG Fv.toFramedLink
      (Equiv.refl _) (fun j t => ?_) (fun _ => ρ) hdp hdv) hAR).trans
      (hZ.congr_framingNumber hA Fv F (Equiv.refl _) (fun _ _ => rfl) (fun j =>
        (SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking Fv j
          (hθ.hasPushOffLinking j)).symm) hdv hd)
    refine Bundle.TotalSpace.ext (hθ.1.core j t).symm (heq_of_eq ?_)
    show fderiv ℝ (θ j) (t, 0) (0, 1) = mfderiv _ _ (θ j) _ _
    rw [mfderiv_eq_fderiv]
    rfl
  refine hZ.normalised_eq (T := Tv) eT (hTvM.symm ▸ hdet) (fun i j => ?_) sg
    (fun i j => by rw [hTvM]; exact hsg i j) hD
    (by rw [← hright, ← hdual, hformula])
  rw [hTvM]
  rcases eq_or_ne i j with rfl | hij
  · simp [SpatialFramedLink.linkingMatrix, hnum]
  · simp [SpatialFramedLink.linkingMatrix, hij, Link.linkingNumber, Canon.linkingNumber,
      funext (hcurve i), funext (hcurve j)]

/-- **Invariance of the normalised value.** Two framed links glued onto one manifold, with graphs
off them that become one graph there, have one normalised value with the links in red. -/
theorem normalised_eq_of_gluings (hZ : RedLaws Z ρ Adm dp dm)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτ' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing M.orientation τ' ψ' σ')
    (hA : Adm G) (hd : Disjoint F.toFramedLink.image G.1.image)
    (hd' : Disjoint F'.toFramedLink.image G'.1.image)
    (hc : IsCarriedBy (ψ ∘ toSphereThree) G.1 X) (hc' : IsCarriedBy (ψ' ∘ toSphereThree) G'.1 X)
    {D : k} (hD : D * D = dp * dm) :
    (D ^ (F.numComponents + 1))⁻¹ * (dm / D) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) *
        Z (redLoops ρ G F hd) =
      (D ^ (F'.numComponents + 1))⁻¹ * (dm / D) ^ ((F'.sigmaPos : ℤ) - F'.sigmaNeg) *
        Z (redLoops ρ G' F' hd') := by
  obtain ⟨ψ₁, σ₁, g₁, hcores, hnear⟩ := exists_position g g' G.1.isCompact_image
    (F.toFramedLink_image_eq ▸ hd).symm
  exact normalised_eq_of_cores hZ hτ g₁ hτ' g' hcores hA hd hd' (hc.congr hnear) hc' hD

end RedLaws

end Canon.RibbonValue

end
