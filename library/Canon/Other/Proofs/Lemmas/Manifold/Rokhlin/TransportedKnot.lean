import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking

/-!
# Framed knots carried from one presentation to another

A map between open sets of space that commutes with two gluings carries framed knots and their
curves of frames, so the parities of the sublinks of the presentations can be compared on them.

## Main results

* `Canon.Link.IsOpenTubeFamily.exists_meridianKnot`
* `Canon.SpatialFramedLink.HasSublinkParity.sum_eq_zero_of_transport`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- A circle of a disc of a tube, framed along the tube, is a framed knot. -/
theorem Link.IsOpenTubeFamily.exists_meridianKnot {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : L.IsOpenTubeFamily τ)
    (j : Fin L.numComponents) :
    ∃ (K : SpatialFramedLink) (i : Fin K.numComponents),
      K.curve i = fun u => τ j (0, unitPoint u) := by
  have hc : ContDiff ℝ ∞ fun u : ℝ => ((0 : ℝ), unitPoint u) :=
    contDiff_const.prodMk contDiff_unitPoint
  have hd : ∀ u, deriv (fun u => τ j (0, unitPoint u)) u =
      fderiv ℝ (τ j) (0, unitPoint u) (deriv (fun u : ℝ => ((0 : ℝ), unitPoint u)) u) := fun u =>
    (((h.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (hc.differentiable (by simp) u).hasDerivAt).deriv
  have hder : ∀ u : ℝ, deriv (fun u : ℝ => ((0 : ℝ), unitPoint u)) u =
      (0, (2 * Real.pi : ℂ) * Complex.I * unitPoint u) := fun u => by
    refine ((hasDerivAt_const u (0 : ℝ)).prodMk ?_).deriv
    have := (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (2 * Real.pi : ℂ)).mul_const
      Complex.I).cexp
    have e : unitPoint = fun u : ℝ => Complex.exp (2 * Real.pi * u * Complex.I) :=
      funext fun u => by simp [unitPoint, Circle.coe_exp]
    rw [e]
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hne : ∀ u : ℝ, (2 * Real.pi : ℂ) * Complex.I * unitPoint u ≠ 0 := fun u =>
    mul_ne_zero (mul_ne_zero (by simp [Real.pi_ne_zero]) Complex.I_ne_zero) (Circle.coe_ne_zero _)
  refine ⟨⟨⟨1, fun _ u => τ j (0, unitPoint u), fun _ => (h.smooth j).comp hc,
    fun _ u => by simp [unitPoint_add_one], fun _ u => ?_, fun a b s t e => ?_⟩,
    fun _ u => fderiv ℝ (τ j) (0, unitPoint u) (1, 0), fun _ => ⟨?_, fun u => ?_, fun u c e => ?_⟩⟩,
    0, rfl⟩
  · rw [hd, hder, ← map_zero (fderiv ℝ (τ j) (0, unitPoint u))]
    exact fun e => hne u (congrArg Prod.snd ((h.deriv_bijective j _).1 e))
  · obtain ⟨-, hz, -⟩ := h.eq_imp j j _ _ e
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective hz.symm)
    exact ⟨Subsingleton.elim a b, k, mul_left_cancel₀ Real.two_pi_pos.ne'
      (by linear_combination hk)⟩
  · exact (((h.smooth j).fderiv_right (by norm_num)).comp hc).clm_apply contDiff_const
  · simp [unitPoint_add_one]
  · have e' := (h.deriv_bijective j (0, unitPoint u)).1
      (e.trans ((congrArg (c • ·) ((hd u).trans (congrArg _ (hder u)))).trans (map_smul _ c _).symm))
    simpa using congrArg Prod.fst e'

namespace SpatialFramedLink

variable {M N : ClosedOrientedManifold 3} {F G T E : SpatialFramedLink}

/-- Along a map `g` that turns one gluing into another, the image of a framed knot is a framed
knot, and its curves of frames are those of the knot. -/
theorem exists_knot_map (K : SpatialFramedLink) (i : Fin K.numComponents)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hK : ∀ t, K.curve i t ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : ContDiffOn ℝ ∞ g U)
    (hg' : ∀ x ∈ U, Injective (fderiv ℝ g x)) (hinj : InjOn g U) :
    ∃ (K' : SpatialFramedLink) (i' : Fin K'.numComponents),
      (∀ t, K'.curve i' t = g (K.curve i t)) ∧
      ∀ {M : ClosedOrientedManifold 3} (f : EuclideanSpace ℝ (Fin 3) → M.carrier)
        (f' : EuclideanSpace ℝ (Fin 3) → M.carrier), EqOn (f' ∘ g) f U →
        (∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f' (g x)) →
        ∀ γ : C(Circle, PositiveFrames M.orientation 3), K.IsFrameCurve f i γ →
          K'.IsFrameCurve f' i' γ := by
  have hc := hg.comp_contDiff (K.smooth i) hK
  have hdg : ∀ t, HasFDerivAt g (fderiv ℝ g (K.curve i t)) (K.curve i t) := fun t =>
    ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hK t))).hasFDerivAt
  have hd : ∀ t, deriv (g ∘ K.curve i) t = fderiv ℝ g (K.curve i t) (deriv (K.curve i) t) :=
    fun t => ((hdg t).comp_hasDerivAt t ((K.smooth i).differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨⟨⟨1, fun _ => g ∘ K.curve i, fun _ => hc, fun _ t => congrArg g (K.periodic i t),
      fun _ t => ?_, fun a b s t e => ⟨Subsingleton.elim a b,
        (K.eq_imp i i s t (hinj (hK s) (hK t) e)).2⟩⟩,
      fun _ t => fderiv ℝ g (K.curve i t) (K.framing i t), fun _ =>
        ⟨?_, fun t => ?_, fun t c e => ?_⟩⟩,
    0, fun t => rfl, fun {M} f f' hff hf' γ hγ t => ?_⟩
  · rw [hd]
    exact fun e => K.deriv_ne_zero i t (hg' _ (hK t) (e.trans (map_zero _).symm))
  · exact (((hg.fderiv_of_isOpen hU (by simp)).comp_contDiff (K.smooth i) hK)).clm_apply
      (K.isFraming i).smooth
  · simp [K.periodic i t, (K.isFraming i).periodic t]
  · exact (K.isFraming i).ne_smul_deriv t c
      (hg' _ (hK t) (e.trans (by rw [hd, map_smul])))
  · have key : ∀ v, tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f ⟨K.curve i t, v⟩ =
        tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f'
          ⟨g (K.curve i t), fderiv ℝ g (K.curve i t) v⟩ := fun v => by
      have hev : f =ᶠ[𝓝 (K.curve i t)] f' ∘ g := by
        filter_upwards [hU.mem_nhds (hK t)] with x hx using (hff hx).symm
      have hcomp := mfderiv_comp (K.curve i t) (hf' _ (hK t))
        (hdg t).differentiableAt.mdifferentiableAt
      rw [← hev.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
      refine Bundle.TotalSpace.ext (hff (hK t)).symm ?_
      exact heq_of_eq (DFunLike.congr_fun hcomp v)
    obtain ⟨h₀, h₁⟩ := hγ t
    exact ⟨(h₀.trans (key _)).trans (congrArg
      (fun w => tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) f' ⟨g (K.curve i t), w⟩)
      (hd t).symm), h₁.trans (key _)⟩

/-- If a framed knot off `T` and `E` is carried by `g` to one off `G`, commuting with the gluings,
and `G` extends `F` keeping the sublink, then the sublink of `T` links the knot evenly. -/
theorem HasSublinkParity.sum_eq_zero_of_transport
    {e : Fin F.numComponents ↪ Fin G.numComponents} (he : F.IsExtension G e)
    {C : Finset (Fin F.numComponents)} {CT : Finset (Fin T.numComponents)}
    {s : ManifoldSpinStructure M.orientation 3} {sN : ManifoldSpinStructure N.orientation 3}
    {ψ ψT : SphereThree → M.carrier} {ψG ψE : SphereThree → N.carrier}
    (hF : F.HasSublinkParity C s ψ) (hG : G.HasSublinkParity (C.map e) sN ψG)
    (hT : T.HasSublinkParity CT s ψT) (hE : E.HasSublinkParity ∅ sN ψE)
    (K : SpatialFramedLink) (i : Fin K.numComponents)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hK : ∀ t, K.curve i t ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : ContDiffOn ℝ ∞ g U)
    (hg' : ∀ x ∈ U, Injective (fderiv ℝ g x)) (hinj : InjOn g U)
    (hUT : ∀ x ∈ U, x ∉ T.toLink.image) (hUE : ∀ x ∈ U, x ∉ E.toLink.image)
    (hgG : ∀ x ∈ U, g x ∉ G.toLink.image)
    (hψ : EqOn ((ψ ∘ toSphereThree) ∘ g) (ψT ∘ toSphereThree) U)
    (hψN : EqOn ((ψG ∘ toSphereThree) ∘ g) (ψE ∘ toSphereThree) U)
    (hdψ : ∀ x ∈ U,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψ ∘ toSphereThree) (g x))
    (hdψN : ∀ x ∈ U,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (ψG ∘ toSphereThree) (g x))
    {γ : C(Circle, PositiveFrames M.orientation 3)}
    (hγ : K.IsFrameCurve (ψT ∘ toSphereThree) i γ)
    {γN : C(Circle, PositiveFrames N.orientation 3)}
    (hγN : K.IsFrameCurve (ψE ∘ toSphereThree) i γN)
    {lk : Fin T.numComponents → ℤ}
    (hlk : ∀ j, (lk j : ℝ) = gaussLinkingIntegral (K.curve i) (T.curve j)) :
    ∑ j ∈ CT, (lk j : ZMod 2) = 0 := by
  obtain ⟨K', i', hcurve, hframe⟩ := K.exists_knot_map i hU hK hg hg' hinj
  have hK' : ∀ t, K'.curve i' t ∉ G.toLink.image := fun t => hcurve t ▸ hgG _ (hK t)
  have hFG : F.toLink.image ⊆ G.toLink.image := fun x hx => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨e j, t, congrFun (he j).1 t⟩
  have hdis : ∀ j, AreDisjointLoops (K'.curve i') (G.curve j) := fun j =>
    { contDiff_left := (K'.smooth i').of_le (by simp)
      contDiff_right := (G.smooth j).of_le (by simp)
      periodic_left := K'.periodic i'
      periodic_right := G.periodic j
      apply_ne := fun a b h => hK' a (mem_iUnion.2 ⟨j, b, h.symm⟩) }
  choose lkG hlkG using fun j => (hdis j).exists_int_gaussLinkingIntegral
  have h₁ := hF K' i' (fun t h => hK' t (hFG h)) γ
    (hframe _ _ hψ hdψ γ hγ) (fun j => lkG (e j)) fun j => by rw [← hlkG, (he j).1]
  have h₂ := hG K' i' hK' γN (hframe _ _ hψN hdψN γN hγN) lkG fun j => (hlkG j).symm
  have h₃ := hT K i (fun t => hUT _ (hK t)) γ hγ lk hlk
  have hdisE : ∀ j, AreDisjointLoops (K.curve i) (E.curve j) := fun j =>
    { contDiff_left := (K.smooth i).of_le (by simp)
      contDiff_right := (E.smooth j).of_le (by simp)
      periodic_left := K.periodic i
      periodic_right := E.periodic j
      apply_ne := fun a b h => hUE _ (hK a) (mem_iUnion.2 ⟨j, b, h.symm⟩) }
  choose lkE hlkE using fun j => (hdisE j).exists_int_gaussLinkingIntegral
  have h₄ := hE K i (fun t => hUE _ (hK t)) γN hγN lkE fun j => (hlkE j).symm
  rw [Finset.sum_map] at h₂
  rw [Finset.sum_empty, add_zero] at h₄
  linear_combination h₁ - h₂ + h₄ - h₃

end SpatialFramedLink

/-- A disc circle of a tube links its core oddly and the other cores evenly. -/
theorem Link.IsOpenTubeFamily.intCast_linkingNumber_tubeMeridian {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : L.IsOpenTubeFamily τ)
    (i j : Fin L.numComponents) :
    (Canon.linkingNumber (h.areDisjointLoops_tubeMeridian i j) : ZMod 2) =
      if j = i then 1 else 0 := by
  rcases preservesOrientationAt_or_neg (o := SolidTorus.coverManifoldOrientation)
    (o' := standardOrientation 3) (f := τ i) (x := 0)
    (by rw [differential, mfderiv_eq_fderiv]; exact h.deriv_bijective i 0) with hp | hp
  · rw [h.linkingNumber_tubeMeridian_of_positive hp]
    split_ifs <;> simp
  · rw [h.linkingNumber_tubeMeridian_of_negative hp]
    split_ifs <;> simp

end Canon

end
