import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.LinkFiltration
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.Casson.UnitSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery

/-!
# Knots in homology spheres presented by links without linking

A link in space whose linking numbers all vanish, a component `k₀` of framing `0` and framings
`±1` of the others present a knot in a homology sphere: surgery on the others carries the
component to the knot, with a Seifert-framed tube. With framing `±1` on that component as well the
whole link presents the surgery with coefficient `±1` on the knot.

## Main results

* `Canon.IsPairPresentation`
* `Canon.Link.exists_isPairPresentation`
* `Canon.IsPairPresentation.exists_isSeifertFramedTube`
* `Canon.IsPairPresentation.exists_isReciprocalSurgery`
-/

noncomputable section

open Set Topology Module Canon.Link Canon.Link.IsOpenTubeFamily
open scoped Manifold ContDiff Real

namespace Canon

namespace Link

variable {L : Link}

/-- The components other than `k₀`. -/
def otherComponents (L : Link) (k₀ : Fin L.numComponents) : Finset (Fin L.numComponents) :=
  Finset.univ.erase k₀

theorem IsOpenTubeFamily.sublink {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : L.IsOpenTubeFamily T) (C : Finset (Fin L.numComponents)) :
    (L.sublink C).IsOpenTubeFamily fun a => T (C.orderEmbOfFin rfl a) where
  smooth _ := h.smooth _
  periodic _ := h.periodic _
  deriv_bijective _ := h.deriv_bijective _
  eq_imp _ _ p q e :=
    ⟨(C.orderEmbOfFin rfl).injective (h.eq_imp _ _ p q e).1, (h.eq_imp _ _ p q e).2⟩
  core _ := h.core _

/-- The tubes of a sublink keep their framings. -/
theorem HasTubeFramings.sublink {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {f : Fin L.numComponents → ℤ} (h : L.HasTubeFramings T f)
    (C : Finset (Fin L.numComponents)) :
    (L.sublink C).HasTubeFramings (fun a => T (C.orderEmbOfFin rfl a))
      fun a => f (C.orderEmbOfFin rfl a) :=
  ⟨h.1.sublink C, fun _ => h.2 _⟩

/-- The positively oriented tubes of a sublink form a framed link. -/
theorem isFramedLinkTubes_sublink {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T))
    (C : Finset (Fin L.numComponents)) :
    IsFramedLinkTubes (ManifoldOrientation.sphere 3)
      (sphereTube (L := L.sublink C) fun a => T (C.orderEmbOfFin rfl a)) :=
  ⟨fun _ => hl.tube _, fun _ _ hab => hl.disjoint ((C.orderEmbOfFin rfl).injective.ne hab),
    inferInstance⟩

/-- A positively oriented tube twisted by `e` full turns has its framing raised by `e`. -/
theorem HasTubeFramings.twistComponent {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {f : Fin L.numComponents → ℤ} (h : L.HasTubeFramings T f)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T))
    (k₀ : Fin L.numComponents) (e : ℤ) :
    ∃ T', L.HasTubeFramings T' (Function.update f k₀ (f k₀ + e)) ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T') ∧
      (∀ i ≠ k₀, T' i = T i) ∧ sphereTube T' k₀ = sphereTube T k₀ ∘ discTwist e := by
  classical
  let T' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    Function.update T k₀ fun p => T k₀ (p.1, unitPoint ((e : ℝ) * p.1) * p.2)
  have hne : ∀ i ≠ k₀, T' i = T i := fun i hi => Function.update_of_ne hi _ _
  have hk : T' k₀ = fun p => T k₀ (p.1, unitPoint ((e : ℝ) * p.1) * p.2) :=
    Function.update_self _ _ _
  have hu : ∀ t : ℝ, (e : ℝ) * (t + 1) = (e : ℝ) * t + e := fun t => by ring
  have hu' : ∀ t : ℝ, unitPoint ((e : ℝ) * t + e) = unitPoint ((e : ℝ) * t) := fun t => by
    rw [unitPoint_add, show unitPoint (e : ℝ) = 1 by
      rw [unitPoint, mul_comm, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_two_pi, one_zpow,
        Circle.coe_one], mul_one]
  have hper : ∀ t z, T' k₀ (t + 1, z) = T' k₀ (t, z) := fun t z => by
    simp only [hk]
    rw [hu, hu', h.1.periodic]
  have htube : sphereTube T' k₀ = sphereTube T k₀ ∘ discTwist e := funext fun q => by
    obtain ⟨⟨t, z⟩, rfl⟩ := surjective_tubeCover q
    show toSphereThree (onSolidTorus (T' k₀) (tubeCover (t, z))) =
      toSphereThree (onSolidTorus (T k₀) (discTwist e (tubeCover (t, z))))
    rw [onSolidTorus_tubeCover hper, hk]
    have : discTwist e (tubeCover (t, z)) = tubeCover (t, unitPoint ((e : ℝ) * t) * z) := by
      rw [discTwist_apply, tubeCover, tubeCover]
      refine Prod.ext rfl ?_
      rw [unitPoint, ← Circle.exp_zsmul, zsmul_eq_mul, mul_left_comm (e : ℝ)]
    rw [this, onSolidTorus_tubeCover (h.1.periodic k₀)]
  have hF : L.IsOpenTubeFamily T' := by
    refine ⟨fun i => ?_, fun i t z => ?_, fun i p => ?_, fun i j p q he => ?_, fun i t => ?_⟩
    · rcases eq_or_ne i k₀ with rfl | hi
      · rw [hk]
        exact (h.1.smooth i).comp (contDiff_fst.prodMk
          ((contDiff_unitPoint.comp (contDiff_const.mul contDiff_fst)).mul contDiff_snd))
      · rw [hne i hi]; exact h.1.smooth i
    · rcases eq_or_ne i k₀ with rfl | hi
      · exact hper t z
      · rw [hne i hi]; exact h.1.periodic i t z
    · rcases eq_or_ne i k₀ with rfl | hi
      · have hd : HasFDerivAt (fun q : ℝ × ℂ => unitPoint ((e : ℝ) * q.1) * q.2)
            (unitPoint ((e : ℝ) * p.1) • ContinuousLinearMap.snd ℝ ℝ ℂ +
              p.2 • ((e : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
                (2 * π * Complex.I * unitPoint ((e : ℝ) * p.1))) p := by
          have hu := (hasDerivAt_unitPoint ((e : ℝ) * p.1)).hasFDerivAt.comp p
            ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (e : ℝ))
          refine (hu.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).congr_fderiv ?_
          ext v <;> simp [mul_comm]
        have hcomp := (((h.1.smooth i).differentiable (by simp) _).hasFDerivAt.comp p
          (hasFDerivAt_fst.prodMk hd)).fderiv
        rw [Function.comp_def] at hcomp
        rw [hk, hcomp]
        refine (h.1.deriv_bijective i _).comp
          ?_
        have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            (unitPoint ((e : ℝ) * p.1) • ContinuousLinearMap.snd ℝ ℝ ℂ +
              p.2 • ((e : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
                (2 * π * Complex.I * unitPoint ((e : ℝ) * p.1)))) := by
          refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
          have h1 : v.1 = 0 := congrArg Prod.fst hv
          have h2 := congrArg Prod.snd hv
          simp [h1] at h2
          exact Prod.ext h1 (h2.resolve_left (Circle.coe_ne_zero _))
        exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
      · rw [hne i hi]; exact h.1.deriv_bijective i p
    · have hrep : ∀ (l : Fin L.numComponents) (r : ℝ × ℂ), ∃ w : ℂ, T' l r = T l (r.1, w) ∧
          (l = k₀ → w = unitPoint ((e : ℝ) * r.1) * r.2) ∧ (l ≠ k₀ → w = r.2) := fun l r => by
        rcases eq_or_ne l k₀ with rfl | hl'
        · exact ⟨_, by rw [hk], fun _ => rfl, fun hn => absurd rfl hn⟩
        · exact ⟨r.2, by rw [hne l hl'], fun he => absurd he hl', fun _ => rfl⟩
      obtain ⟨a, ha, ha₁, ha₂⟩ := hrep i p
      obtain ⟨b, hb, hb₁, hb₂⟩ := hrep j q
      rw [ha, hb] at he
      obtain ⟨rfl, hw, m, hm⟩ := h.1.eq_imp i j _ _ he
      refine ⟨rfl, ?_, m, hm⟩
      rcases eq_or_ne i k₀ with rfl | hi
      · have hs : unitPoint ((e : ℝ) * q.1) = unitPoint ((e : ℝ) * p.1) := by
          rw [show q.1 = p.1 + m from hm, mul_add, unitPoint_add,
            show unitPoint ((e : ℝ) * m) = 1 by
              rw [← Int.cast_mul, unitPoint, mul_comm, ← zsmul_eq_mul, Circle.exp_zsmul,
                Circle.exp_two_pi, one_zpow, Circle.coe_one], mul_one]
        have hw' : a = b := hw
        rw [ha₁ rfl, hb₁ rfl, hs] at hw'
        exact mul_left_cancel₀ (Circle.coe_ne_zero _) hw'
      · exact (ha₂ hi).symm.trans (Eq.trans hw (hb₂ hi))
    · rcases eq_or_ne i k₀ with rfl | hi
      · simp only [hk, mul_zero, h.1.core]
      · rw [hne i hi, h.1.core]
  refine ⟨T', ⟨hF, fun i => ?_⟩, ⟨fun i => ?_, ?_, inferInstance⟩, hne, htube⟩
  · obtain ⟨hd, hfi⟩ := h.2 i
    rcases eq_or_ne i k₀ with rfl | hi
    · have e₁ : (fun t => T' i (t, 1)) = fun t => T i (t, unitPoint ((e : ℝ) * t)) :=
        funext fun t => by simp [hk]
      rw [e₁, Function.update_self]
      refine ⟨(h.1.areDisjointLoops_turned i i e).symm, ?_⟩
      rw [linkingNumber_comm (h.1.areDisjointLoops_turned i i e),
        h.1.linkingNumber_turned i (hl.tube i) e i _ hd.symm, linkingNumber_comm hd, hfi,
        if_pos rfl]
    · rw [hne i hi, Function.update_of_ne hi]
      exact ⟨hd, hfi⟩
  · rcases eq_or_ne i k₀ with rfl | hi
    · rw [htube]
      have hc : coreCircle (sphereTube T i ∘ discTwist e) = coreCircle (sphereTube T i) :=
        congrArg Set.range (funext fun z => congrArg (sphereTube T i) (by
          rw [discTwist_apply, mul_zero]))
      rw [hc]
      exact (hl.tube i).comp_discTwist e
    · have : sphereTube T' i = sphereTube T i := by simp only [sphereTube, hne i hi]
      rw [this]
      exact hl.tube i
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hF.sphereTube_eq hq).1.symm

/-- Surgery on a link without linking and with framings `±1` gives an integral homology sphere. -/
theorem IsSurgeryGluing.isIntegralHomologySphere_of_split {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M}
    {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o T ψ σ)
    {f : Fin L.numComponents → ℤ} (hT : L.HasTubeFramings T f) (hu : ∀ i, IsUnit (f i))
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) : IsIntegralHomologySphere M := by
  obtain ⟨v, hv, hf⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L f
  let F : SpatialFramedLink := ⟨L, v, hv⟩
  have hdiag : F.linkingMatrix = Matrix.diagonal f := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [SpatialFramedLink.linkingMatrix, dif_pos rfl, Matrix.diagonal_apply_eq]
      exact hf i
    · rw [SpatialFramedLink.linkingMatrix, dif_neg hij, Matrix.diagonal_apply_ne _ hij]
      exact hlk i j hij
  refine SpatialFramedLink.isIntegralHomologySphere_of_isUnit_det (F := F)
    ⟨hT.1, fun i => (hf i).symm ▸ hT.2 i⟩ g ?_
  rw [hdiag, Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.2 hu

end Link

/-- The link `L`, the component `k₀` and the integers `f` present the knot `K` in the oriented
homology sphere `M`: no two components link, `f` is `0` at `k₀` and `±1` elsewhere, and surgery on
the other components along positively oriented tubes with these framings gives `M` and carries the
component `k₀` to `K`. -/
structure IsPairPresentation (M : OrientedHomologySphere) (K : Set M.carrier) (L : Link)
    (k₀ : Fin L.numComponents) (f : Fin L.numComponents → ℤ) : Prop where
  knot : f k₀ = 0
  unit : ∀ i, i ≠ k₀ → IsUnit (f i)
  linking : ∀ i j (h : i ≠ j), L.linkingNumber h = 0
  gluing : ∃ T ψ σ, L.HasTubeFramings T f ∧
    IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T) ∧
    (L.sublink (L.otherComponents k₀)).IsSurgeryGluing M.orientation
      (fun a => T ((L.otherComponents k₀).orderEmbOfFin rfl a)) ψ σ ∧
    ψ '' coreCircle (sphereTube T k₀) = K

/-- Every such link with integers presents a knot in a homology sphere. -/
theorem Link.exists_isPairPresentation (L : Link) (k₀ : Fin L.numComponents)
    (f : Fin L.numComponents → ℤ) (h₀ : f k₀ = 0) (hu : ∀ i, i ≠ k₀ → IsUnit (f i))
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) :
    ∃ M K, IsPairPresentation M K L k₀ f := by
  obtain ⟨T, hT, hl⟩ := L.exists_orientedTubes f
  set C := L.otherComponents k₀
  obtain ⟨N, ψ, σ, g⟩ := (hT.1.sublink C).exists_isSurgeryGluing
  have hN : IsIntegralHomologySphere N.carrier :=
    g.isIntegralHomologySphere_of_split (hT.sublink C)
      (fun a => hu _ (Finset.ne_of_mem_erase (C.orderEmbOfFin_mem rfl a)))
      fun a b hab => hlk _ _ ((C.orderEmbOfFin rfl).injective.ne hab)
  exact ⟨⟨N, hN⟩, _, h₀, hu, hlk, T, ψ, σ, hT, hl, g, rfl⟩

namespace IsPairPresentation

variable {M : OrientedHomologySphere} {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents}
  {f : Fin L.numComponents → ℤ}

/-- The homology sphere is integral surgery on the other components. -/
theorem isIntegralSurgery (h : IsPairPresentation M K L k₀ f) :
    (L.sublink (L.otherComponents k₀)).IsIntegralSurgery
      (fun a => f ((L.otherComponents k₀).orderEmbOfFin rfl a)) M.orientation := by
  obtain ⟨T, ψ, σ, hT, -, g, -⟩ := h.gluing
  exact ⟨_, ψ, σ, hT.sublink _, g⟩

/-- The tube of the knot's component is carried to a Seifert-framed tube. -/
theorem isSeifertFramedTube_of_gluing (h : IsPairPresentation M K L k₀ f)
    {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hT : L.HasTubeFramings T f)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T))
    {ψ : SphereThree → M.carrier}
    {σ : Fin (L.sublink (L.otherComponents k₀)).numComponents → ℝ × ℂ → M.carrier}
    (g : (L.sublink (L.otherComponents k₀)).IsSurgeryGluing M.orientation
      (fun a => T ((L.otherComponents k₀).orderEmbOfFin rfl a)) ψ σ) :
    IsSeifertFramedTube M.orientation (ψ '' coreCircle (sphereTube T k₀))
      (ψ ∘ sphereTube T k₀) := by
  set C := L.otherComponents k₀
  have hg := g.isFramedSurgeryGluing (Link.isFramedLinkTubes_sublink hl C)
  have hk : k₀ ∉ C := Finset.notMem_erase _ _
  have hs := (hT.isSplit_sphereTube h.linking hl).2 k₀
  simp only [h.knot, neg_zero, zpow_zero, Circle.coe_one, mul_one] at hs
  refine IsFramedSurgeryGluing.isSeifertFramedTube_image (M := OrientedHomologySphere.sphere)
    hg hs ?_ ?_
  · intro p hp hm
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hl.disjoint fun e : k₀ = C.orderEmbOfFin rfl a =>
      hk (e ▸ C.orderEmbOfFin_mem rfl a)) hp (coreCircle_subset_range _ ha)
  · obtain ⟨γ, hγ, hn⟩ := hT.exists_null_off h.linking C hk
    have hU : (⋃ j ∈ C, coreCircle (sphereTube T j))ᶜ ⊆
        (⋃ a, coreCircle (sphereTube (L := L.sublink C) (fun a => T (C.orderEmbOfFin rfl a)) a))ᶜ :=
      compl_subset_compl.2 (iUnion_subset fun a =>
        subset_iUnion₂_of_subset _ (C.orderEmbOfFin_mem rfl a) subset_rfl)
    exact ⟨(ContinuousMap.inclusion hU).comp γ, hγ, hn.comp _⟩

/-- A knot presented by a link has a Seifert-framed tube. -/
theorem exists_isSeifertFramedTube (h : IsPairPresentation M K L k₀ f) :
    ∃ t, IsSeifertFramedTube M.orientation K t := by
  obtain ⟨T, ψ, σ, hT, hl, g, rfl⟩ := id h.gluing
  exact ⟨_, h.isSeifertFramedTube_of_gluing hT hl g⟩

/-- With framing `ε` on the component of the knot as well, the link presents a surgery with
coefficient `1 / ε` on the knot. -/
theorem exists_isReciprocalSurgery (h : IsPairPresentation M K L k₀ f) (ε : ℤˣ) :
    ∃ N : OrientedHomologySphere, IsReciprocalSurgery M.orientation N.orientation K ε ∧
      L.IsIntegralSurgery (Function.update f k₀ (ε : ℤ)) N.orientation := by
  obtain ⟨T, ψ, σ, hT, hl, g, rfl⟩ := id h.gluing
  set C := L.otherComponents k₀
  obtain ⟨T', hT', hl', hne, hk₀⟩ := hT.twistComponent hl k₀ (ε : ℤ)
  rw [h.knot, zero_add] at hT'
  obtain ⟨N, φ, ρ, g'⟩ := hT'.1.exists_isSurgeryGluing
  have hN : IsIntegralHomologySphere N.carrier := g'.isIntegralHomologySphere_of_split hT'
    (fun i => by
      rcases eq_or_ne i k₀ with rfl | hi
      · rw [Function.update_self]; exact Units.isUnit ε
      · rw [Function.update_of_ne hi]; exact h.unit i hi) h.linking
  refine ⟨⟨N, hN⟩, ?_, T', φ, ρ, hT', g'⟩
  have hg := g.isFramedSurgeryGluing (Link.isFramedLinkTubes_sublink hl C)
  let u : Fin (L.sublink C).numComponents ⊕ Unit → Fin L.numComponents :=
    Sum.elim (C.orderEmbOfFin rfl) fun _ => k₀
  have hu : Function.Bijective u := by
    refine ⟨Function.Injective.sumElim (C.orderEmbOfFin rfl).injective
      (Function.injective_of_subsingleton _) fun a _ e =>
        Finset.ne_of_mem_erase (C.orderEmbOfFin_mem rfl a) e, fun j => ?_⟩
    rcases eq_or_ne j k₀ with rfl | hj
    · exact ⟨.inr (), rfl⟩
    · obtain ⟨a, ha⟩ : j ∈ Set.range (C.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
      exact ⟨.inl a, ha⟩
  have h₂ := (g'.isFramedSurgeryGluing hl').reindex (Equiv.ofBijective u hu)
  rw [show sphereTube T' ∘ Equiv.ofBijective u hu = Sum.elim
      (sphereTube (L := L.sublink C) fun a => T (C.orderEmbOfFin rfl a))
      (fun _ => sphereTube T' k₀) from funext fun c => by
    rcases c with a | a
    · show toSphereThree ∘ onSolidTorus (T' (C.orderEmbOfFin rfl a)) = _
      rw [hne _ (Finset.ne_of_mem_erase (C.orderEmbOfFin_mem rfl a))]
      rfl
    · rfl] at h₂
  obtain ⟨χ, hχ⟩ := hg.sublink h₂
  have hsurg : IsFramedSurgery M.orientation N.orientation fun _ : Unit => ψ ∘ sphereTube T' k₀ :=
    ⟨_, χ, hχ⟩
  have hcore : coreCircle (ψ ∘ sphereTube T' k₀) = ψ '' coreCircle (sphereTube T k₀) := by
    rw [coreCircle, coreCircle, ← range_comp, hk₀]
    simp [Function.comp_def, discTwist_apply]
  rw [← hcore]
  refine hsurg.isReciprocalSurgery ?_
  rw [hcore]
  have e : (fun p : Circle × ℂ => (ψ ∘ sphereTube T' k₀)
      (p.1, p.2 * ((p.1 ^ (-((ε : ℤˣ) : ℤ)) : Circle) : ℂ))) = ψ ∘ sphereTube T k₀ :=
    funext fun p => by
      rw [hk₀, Function.comp_apply, Function.comp_apply, Function.comp_apply, discTwist_apply,
        mul_comm p.2, ← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Circle.coe_one, one_mul]
  rw [e]
  exact h.isSeifertFramedTube_of_gluing hT hl g

end IsPairPresentation

end Canon

end
