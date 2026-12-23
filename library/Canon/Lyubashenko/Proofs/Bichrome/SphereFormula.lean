import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgerySpatialPart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.AvoidCurves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Steps

/-!
# The surgery formula on the sphere for red loops

Let a value of graphs with red loops obey the laws of `RedLaws`. If surgery on a link gives back
the sphere and takes a graph beside the link to a graph of the given kind, then the value of the
first graph with the link in red is that of the second, times the factors of blown down circles
to the two inertia indices of the link.

## Main results

* `Canon.RibbonValue.RedLaws.value_redLoops_eq_factor_mul`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel
open EmbeddedRibbonGraph (IsCarriedBy)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace RedLaws

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] {Z : ClosedGraph C → k} {ρ : C} {Adm : ClosedGraph C → Prop}
  {dp dm : k} {A B : SphereSurgery}

/-- A graph that a map takes to a graph of the kind in the sphere is of the kind. -/
theorem adm_of_carried_sphere (hZ : RedLaws Z ρ Adm dp dm) {f : E3 → SphereThree}
    {G G' : ClosedGraph C} (h : IsCarriedBy f G.1 (inSphere G')) (hG : Adm G') : Adm G :=
  hZ.adm_carried (f := toSphereThree) (.of_tangentMap_eq (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) fun _ _ _ => rfl) h hG

/-- Along an isotopy step the values agree. -/
private theorem eq_of_isIsotopyStep (hZ : RedLaws Z ρ Adm dp dm)
    (h : A.link.IsIsotopyStep A.glue B.link B.glue) {GA GB G' : ClosedGraph C} (hG' : Adm G')
    (dA : Disjoint A.link.toLink.image GA.1.image) (dB : Disjoint B.link.toLink.image GB.1.image)
    (cA : IsCarriedBy (A.glue ∘ toSphereThree) GA.1 (inSphere G'))
    (cB : IsCarriedBy (B.glue ∘ toSphereThree) GB.1 (inSphere G')) :
    Z (redLoops ρ GA A.link (A.link.toFramedLink_image_eq ▸ dA)) =
      Z (redLoops ρ GB B.link (B.link.toFramedLink_image_eq ▸ dB)) := by
  obtain ⟨s, e, φ, -, -, -, htr⟩ := exists_isotopyTransfer (C := C) h B.isGluedBy
  obtain ⟨-, hiso⟩ := htr GA GB _ dA dB cA cB
  have hA := hZ.adm_of_carried_sphere cA hG'
  have hd' : Disjoint (A.link.reverseComponents s).toFramedLink.image GA.1.image := by
    rw [(A.link.reverseComponents s).toFramedLink_image_eq]
    exact (A.link.toLink.image_reverseComponents_eq s).symm ▸ dA
  exact (hZ.value_reverse GA A.link s _ hd' hA).symm.trans
    (hZ.value_congr (hiso (fun _ => ρ) hd' _) (hZ.adm_withLoops _ hd' hA))

/-- A red circle is blown down from beside a red link. -/
private theorem eq_signFactor_mul (hZ : RedLaws Z ρ Adm dp dm) {A B : SpatialFramedLink}
    {e : Option (Fin B.numComponents) ≃ Fin A.numComponents} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (htw : A.IsCircleTwistVia B e ε)
    (hk : ∀ j t, A.curve (e (some j)) t ∉ twistWall ∧
      B.curve j t = fullTwist (-ε) (A.curve (e (some j)) t) ∧
      B.framing j t =
        fderiv ℝ (fullTwist (-ε)) (A.curve (e (some j)) t) (A.framing (e (some j)) t))
    {RA RB : ClosedGraph C} (hRA : Adm RA) (dA : Disjoint A.toFramedLink.image RA.1.image)
    (dB : Disjoint B.toFramedLink.image RB.1.image) (hW : Disjoint RA.1.image twistWall)
    (hcar : IsCarriedBy (fullTwist (-ε)) RA.1 RB.1) :
    Z (redLoops ρ RA A dA) = signFactor dp dm ε * Z (redLoops ρ RB B dB) := by
  let f : Fin B.numComponents ↪ Fin A.numComponents :=
    ⟨fun j => e (some j), fun a b hab => Option.some_inj.1 (e.injective hab)⟩
  let e₁ : Fin A.numComponents ≃ Fin B.numComponents ⊕ Fin 1 :=
    e.symm.trans ((Equiv.optionEquivSumPUnit.{0} _).trans
      ((Equiv.refl _).sumCongr finOneEquiv.symm))
  have he : ∀ j, e₁ (f j) = .inl j := fun j => by
    show Sum.map _root_.id _ (Equiv.optionEquivSumPUnit _ (e.symm (e (some j)))) = _
    rw [e.symm_apply_apply]
    rfl
  have he₀ : e₁ (e none) = .inr 0 := by
    simp [e₁, eq_iff_true_of_subsingleton]
  let L' := A.selectComponents f
  let U := A.selectComponents
    ⟨fun _ : Fin 1 => e none, fun _ _ _ => Subsingleton.elim _ _⟩
  have hband : ∀ i, A.toFramedLink.band i =
      Sum.elim L'.toFramedLink.band U.toFramedLink.band (e₁ i) := fun i => by
    obtain ⟨_ | j, rfl⟩ := e.surjective i
    · exact (congrArg (Sum.elim L'.toFramedLink.band U.toFramedLink.band) he₀).symm ▸ rfl
    · exact (congrArg (Sum.elim L'.toFramedLink.band U.toFramedLink.band) (he j)).symm ▸ rfl
  obtain ⟨h₁, h₂, -, hval⟩ := hZ.split hRA A.toFramedLink L'.toFramedLink U.toFramedLink e₁
    hband dA
  refine hval.trans (hZ.blowDown _ (redLoops ρ RB B dB) ε hε U rfl (fun _ => htw.1)
    (fun _ => htw.2.1) ?_ ?_ h₂ (hZ.adm_withLoops _ h₁ hRA))
  · rw [image_withLoops, L'.toFramedLink_image_eq]
    refine Disjoint.union_left (Set.disjoint_left.2 fun x hx => ?_) hW
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact (hk j t).1
  · refine (SpatialFramedLink.isCarriedBy_toRibbonGraph L' B (Equiv.refl _)
      (fullTwist (-ε)) (fun j => ⟨.id, fun t => (hk j t).2.1.symm, ?_⟩) _).union hcar
      (h₁.mono_left (FramedLink.image_toRibbonGraph L'.toFramedLink _).le)
      (dB.mono_left (FramedLink.image_toRibbonGraph B.toFramedLink _).le)
    have hfr : (fun t => fderiv ℝ (fullTwist (-ε)) (L'.curve j t) (L'.framing j t)) =
        B.framing j := funext fun t => (hk j t).2.2.symm
    rw [hfr]
    exact (B.isFraming j).homotopic_refl

/-- The factor of a link. -/
private def factor (dp dm : k) (L : SpatialFramedLink) : k :=
  dp ^ L.sigmaPos * dm ^ L.sigmaNeg

/-- Along a unit circle step the values differ by the factor of the circle. -/
private theorem exists_factor_of_isUnitCircleStep (hZ : RedLaws Z ρ Adm dp dm)
    (h : A.link.IsUnitCircleStep A.glue B.link B.glue) :
    ∃ c : k, c ≠ 0 ∧ factor dp dm A.link = c * factor dp dm B.link ∧
      ∀ (GA GB G' : ClosedGraph C), Adm G' →
        ∀ (dA : Disjoint A.link.toLink.image GA.1.image)
          (dB : Disjoint B.link.toLink.image GB.1.image),
        IsCarriedBy (A.glue ∘ toSphereThree) GA.1 (inSphere G') →
        IsCarriedBy (B.glue ∘ toSphereThree) GB.1 (inSphere G') →
        Z (redLoops ρ GA A.link (A.link.toFramedLink_image_eq ▸ dA)) =
          c * Z (redLoops ρ GB B.link (B.link.toFramedLink_image_eq ▸ dB)) := by
  obtain ⟨e, ε, hε, -, htw, hk, htr⟩ := exists_circleTransfer (C := C) h A.isGluedBy B.isGluedBy
  refine ⟨signFactor dp dm ε, hZ.signFactor_ne_zero ε, ?_, fun GA GB G' hG' dA' dB' cA cB => ?_⟩
  · obtain ⟨hp, hn⟩ := htw.sigma_eq hε
    rw [factor, factor, hp, hn, signFactor]
    rcases hε with rfl | rfl <;> norm_num [pow_succ] <;> ring
  obtain ⟨RA, RB, dA, dB, φ, hRA, -, hW, hcar, hisoA, hisoB⟩ := htr GA GB _ dA' dB' cA cB
  have hA := hZ.adm_of_carried_sphere cA hG'
  have hB := hZ.adm_of_carried_sphere cB hG'
  have hR : Adm RA := hRA ▸ hZ.adm_congr (isIsotopic_moved GA φ) hA
  rw [hZ.value_congr (hisoA (fun _ => ρ) _) (hZ.adm_withLoops _ _ hA),
    hZ.value_congr (hisoB (fun _ => ρ) _) (hZ.adm_withLoops _ _ hB)]
  exact eq_signFactor_mul hZ hε htw hk hR dA dB hW hcar

/-- The formula for one surgery of the sphere onto itself. -/
private def HasFormula (Z : ClosedGraph C → k) (ρ : C) (Adm : ClosedGraph C → Prop) (dp dm : k)
    (P : SphereSurgery) : Prop :=
  ∀ G G' : ClosedGraph C, Adm G' → ∀ hd : Disjoint P.link.toLink.image G.1.image,
    IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G') →
    Z (redLoops ρ G P.link (P.link.toFramedLink_image_eq ▸ hd)) =
      factor dp dm P.link * Z G'

private theorem hasFormula_of_numComponents_eq_zero (hZ : RedLaws Z ρ Adm dp dm)
    (P : SphereSurgery) (h : P.link.numComponents = 0) : HasFormula Z ρ Adm dp dm P := by
  intro G G' hG' hd hc
  obtain ⟨D, hD, hDe⟩ := P.isGluedBy.exists_diffeomorph_of_numComponents_eq_zero h
  have hG := hZ.adm_of_carried_sphere hc hG'
  have hc' : IsCarriedBy (D ∘ toSphereThree) G.1 (inSphere G') := hDe ▸ hc
  have hiso := isIsotopic_of_isCarriedBy_sphere D hD
    (hc'.map_source contMDiff_toSphereThree toSphereThree_injective
      mfderiv_toSphereThree_injective fun x _ => D.mdifferentiable (by simp) _)
  have hp : P.link.sigmaPos = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [h]))
  have hn : P.link.sigmaNeg = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [h]))
  rw [factor, hp, hn, ← hZ.value_congr hiso hG,
    ← hZ.value_congr (isIsotopic_withLoops_of_numComponents_eq_zero G P.link.toFramedLink h
      (fun _ => ρ) _) hG]
  simp

/-- A formula passes to a surgery whose values are a multiple of those of the surgery with it. -/
private theorem hasFormula_of_compares (hZ : RedLaws Z ρ Adm dp dm) {P Q : SphereSurgery} {c : k}
    (hPQ : ∀ (G GQ G' : ClosedGraph C), Adm G' →
      ∀ (dP : Disjoint P.link.toLink.image G.1.image)
        (dQ : Disjoint Q.link.toLink.image GQ.1.image),
      IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G') →
      IsCarriedBy (Q.glue ∘ toSphereThree) GQ.1 (inSphere G') →
      Z (redLoops ρ G P.link (P.link.toFramedLink_image_eq ▸ dP)) =
        c * Z (redLoops ρ GQ Q.link (Q.link.toFramedLink_image_eq ▸ dQ)))
    (hc : factor dp dm P.link = c * factor dp dm Q.link)
    (hQ : HasFormula Z ρ Adm dp dm Q) : HasFormula Z ρ Adm dp dm P := by
  intro G₀ G₀' hG₀' hd₀ hc₀
  -- the curves to be avoided
  let z : Fin Q.link.numComponents ⊕ Unit → ℝ → SphereThree :=
    Sum.elim (fun i t => Q.core i (t, 0)) fun _ _ => Q.glue SphereThree.northPole
  have hz : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (z j) := by
    rintro (i | u)
    · exact fun t => (Q.gluing.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp t
        (ContDiff.contMDiff (f := fun t : ℝ => ((t, 0) : ℝ × ℂ)) (by fun_prop) t)
    · exact contMDiff_const
  have hclosed : IsClosed (⋃ j, range (z j)) := by
    refine isClosed_iUnion_of_finite fun j => ?_
    rcases j with i | u
    · have hp : Periodic (fun t => Q.core i (t, 0)) 1 := fun t => Q.gluing.solid_periodic i t 0
      show IsClosed (range fun t => Q.core i (t, 0))
      rw [← hp.image_Icc one_pos 0]
      exact (isCompact_Icc.image (hz (.inl i)).continuous).isClosed
    · rw [show z (.inr u) = fun _ => Q.glue SphereThree.northPole from rfl, range_const]
      exact isClosed_singleton
  set f := P.glue ∘ toSphereThree
  set V := toSphereThree ⁻¹' (f '' P.link.toLink.imageᶜ)
  have hV : IsOpen V := by
    have := P.gluing.isOpenEmbedding_spatial.isOpen_range
    refine IsOpen.preimage continuous_toSphereThree ?_
    convert this using 1
    ext p
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩, fun ⟨x, e⟩ => ⟨x, x.2, e⟩⟩
  have hG'V : G₀'.1.image ⊆ V := fun x hx => by
    have hx' : toSphereThree x ∈ (inSphere G₀').image :=
      (G₀'.1.image_map _ _ _).ge (mem_image_of_mem _ hx)
    rw [← hc₀.image_eq] at hx'
    exact image_mono (fun y hy hL => disjoint_left.1 hd₀ hL hy) hx'
  obtain ⟨s, l, hl, hcov⟩ := exists_curves_cover_preimage_toSphereThree hz
  obtain ⟨h, hh, hoff⟩ := G₀'.1.exists_isIsotopicToIdIn_disjoint_image hl
    (hclosed.preimage continuous_toSphereThree) hcov hV hG'V
  obtain ⟨G, G', hgG₀, hgG, himg, hiso', -, hisoL, hd, hcar⟩ := exists_move P hd₀ hc₀ hh
  have hoff' : ∀ j t, z j t ∉ toSphereThree '' G'.1.image := by
    rintro j t ⟨x, hx, e⟩
    exact disjoint_left.1 hoff (himg ▸ hx) (mem_iUnion.2 ⟨j, t, e.symm⟩)
  obtain ⟨GQ, hdQ, hcQ⟩ := exists_pullback Q G' (fun i t => hoff' (.inl i) t) (hoff' (.inr ()) 0)
  have hG' : Adm G' := hZ.adm_congr hiso' hG₀'
  rw [hZ.value_congr (hisoL fun _ => ρ)
      (hZ.adm_withLoops _ _ (hZ.adm_of_carried_sphere hc₀ hG₀')),
    hPQ G GQ G' hG' hd hdQ hcar hcQ, hQ GQ G' hG' hdQ hcQ, hc, hZ.value_congr hiso' hG₀']
  ring

/-- **The surgery formula on the sphere.** If surgery on a link gives back the sphere and takes a
graph beside the link to one of the given kind, the value with the link in red is the value of the
latter times the circle factors to the inertia indices of the link. -/
theorem value_redLoops_eq_factor_mul (hZ : RedLaws Z ρ Adm dp dm) (P : SphereSurgery)
    (G G' : ClosedGraph C) (hG' : Adm G')
    (hd : Disjoint P.link.toFramedLink.image G.1.image)
    (hc : IsCarriedBy (P.glue ∘ toSphereThree) G.1 (inSphere G')) :
    Z (redLoops ρ G P.link hd) = dp ^ P.link.sigmaPos * dm ^ P.link.sigmaNeg * Z G' := by
  refine SphereSurgery.induction_on_steps (Q := HasFormula Z ρ Adm dp dm)
    (hasFormula_of_numComponents_eq_zero hZ) ?_ ?_ P G G' hG'
    (P.link.toFramedLink_image_eq ▸ hd) hc
  · intro A B h hB
    obtain ⟨hp, hn⟩ := h.sigma_eq
    exact hasFormula_of_compares hZ (c := 1)
      (fun GA GB G' hG' dA dB cA cB =>
        (eq_of_isIsotopyStep hZ h hG' dA dB cA cB).trans (one_mul _).symm)
      (by rw [factor, factor, hp, hn, one_mul]) hB
  · intro A B h
    obtain ⟨c, hc0, hfac, hval⟩ := exists_factor_of_isUnitCircleStep hZ h
    refine ⟨fun hA => hasFormula_of_compares hZ (c := c⁻¹)
      (fun GB GA G' hG' dB dA cB cA => ?_) ?_ hA,
      hasFormula_of_compares hZ (c := c) hval hfac⟩
    · rw [hval GA GB G' hG' dA dB cA cB, inv_mul_cancel_left₀ hc0]
    · rw [hfac, inv_mul_cancel_left₀ hc0]

end RedLaws

end Canon.RibbonValue

end
