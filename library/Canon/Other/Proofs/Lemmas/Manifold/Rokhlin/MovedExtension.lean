import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero

/-!
# Moving further components off given curves of a surgery

The inverse of the exterior map of a surgery gluing is an orientation-preserving local
diffeomorphism off the new cores. Read through it, an isotopy of the surgery supported off the new
cores moves components in space that miss the link off finitely many curves of the surgery,
keeping the link fixed.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_exteriorInverse`
* `Canon.Link.IsSurgeryGluing.exists_ambientIsotopy_avoiding`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Stereographic projection is a local diffeomorphism off the pole and preserves orientation. -/
theorem isLocalDiffeomorphAt_ofSphereThree {q : SphereThree} (hq : q ≠ northPole) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ofSphereThree q ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) (standardOrientation 3)
        ofSphereThree q := by
  rw [← toSphereThree_ofSphereThree hq]
  set x := ofSphereThree q
  have hid : ofSphereThree ∘ toSphereThree = id := funext ofSphereThree_toSphereThree
  have hc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ofSphereThree ∘ toSphereThree) x := by
    rw [hid]
    exact (Diffeomorph.refl (𝓡 3) V ∞).isLocalDiffeomorph x
  have hl := (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).of_comp_right hc
  exact ⟨hl, (preservesOrientationAt_toSphereThree x).of_comp_right
    (hid ▸ preservesOrientationAt_id x) (hl.mdifferentiableAt (by simp))
    ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp))⟩

namespace Link.IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → V} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The exterior map has an orientation-preserving smooth inverse off the new cores. -/
theorem exists_exteriorInverse (g : L.IsSurgeryGluing o τ ψ σ) :
    ∃ φ : M → SphereThree, (∀ q ∉ L.sphereImage, φ (ψ q) = q) ∧ ∀ x ∉ tubeCores σ,
      φ x ∉ L.sphereImage ∧ ψ (φ x) = x ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x ∧
        PreservesOrientationAt o (ManifoldOrientation.sphere 3) φ x := by
  have h := g.isSurgeryExchange
  have hc := g.tubes.tubeCores_toSphereThree
  have : Nonempty SphereThree := ⟨northPole⟩
  refine ⟨_, fun q hq => h.injOn.leftInvOn_invFunOn (hc.symm ▸ hq), fun x hx =>
    ⟨hc ▸ (h.invFunOn_spec hx).1, (h.invFunOn_spec hx).2, h.isLocalDiffeomorphAt_invFunOn hx,
      h.symm.preservesOrientation x hx⟩⟩

/-- Components in space off the link are moved by an ambient isotopy that fixes the link so that
their images in the surgery miss finitely many given closed curves. -/
theorem exists_ambientIsotopy_avoiding [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ) (G : Link)
    (e : Fin L.numComponents → Fin G.numComponents) (he : ∀ i, G.curve (e i) = L.curve i)
    {ι : Type*} [Finite ι] {k : ι → ℝ → M} (hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j))
    (hper : ∀ j, Periodic (k j) 1) :
    ∃ Φ : AmbientIsotopy, (∀ i t, Φ.toFun 1 (L.curve i t) = L.curve i t) ∧
      ∀ a ∉ range e, ∀ t, Φ.toFun 1 (G.curve a t) ∉ L.image ∧
        ∀ j s, k j s ≠ ψ (toSphereThree (Φ.toFun 1 (G.curve a t))) := by
  classical
  obtain ⟨φ, hφψ, hφ⟩ := g.exists_exteriorInverse
  have hoff : ∀ a ∉ range e, ∀ t, G.curve a t ∉ L.image := fun a ha t hm => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
    exact ha ⟨i, (G.eq_imp _ _ _ _ ((congrFun (he i) s).trans hs)).1⟩
  set W : Set M := (tubeCores σ)ᶜ ∩ {ψ northPole}ᶜ with hWdef
  have hW : IsOpen W :=
    g.isSurgeryExchange.target_tubes.isOpen_compl_tubeCores.inter isOpen_compl_singleton
  have hsph : ∀ x ∉ L.image, toSphereThree x ∉ L.sphereImage := fun x hx h =>
    hx (toSphereThree_injective.mem_set_image.1 h)
  have hψW : ∀ x ∉ L.image, ψ (toSphereThree x) ∈ W := fun x hx => by
    have hmem : toSphereThree x ∈ L.sphereImageᶜ := hsph x hx
    refine ⟨?_, fun e' => toSphereThree_ne_northPole x
      (g.exterior_injective hmem L.northPole_notMem_sphereImage e')⟩
    rw [← g.isSurgeryExchange.image_compl, g.tubes.tubeCores_toSphereThree]
    exact mem_image_of_mem ψ hmem
  have hback : ∀ y ∈ W, φ y ≠ northPole ∧ ofSphereThree (φ y) ∉ L.image := fun y hy => by
    obtain ⟨h1, h2, -, -⟩ := hφ y hy.1
    have hne : φ y ≠ northPole := fun e' => hy.2 (by rw [← h2, e']; rfl)
    exact ⟨hne, fun hm => h1 ⟨_, hm, toSphereThree_ofSphereThree hne⟩⟩
  -- the curves of the surgery to be moved
  let γ : {a // a ∉ range e} → ℝ → M := fun a t => ψ (toSphereThree (G.curve a t))
  have hγ : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (γ a) := fun a t =>
    ((g.exterior_localDiffeomorph _ (hsph _ (hoff a a.2 t))).contMDiffAt.comp _
      (contMDiff_toSphereThree _)).comp t (G.smooth a).contMDiff.contMDiffAt
  have hX : IsCompact (⋃ j, range (k j)) :=
    isCompact_iUnion fun j => (hper j).compact_of_continuous one_ne_zero (hk j).continuous
  obtain ⟨h, hh, hdis⟩ := exists_isIsotopicToIdIn_disjoint_curves hk hX.isClosed subset_rfl
    (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1)
    (fun a => (hγ a).contMDiffOn) (B := ∅) isCompact_empty (empty_disjoint _) hW
    fun a => image_subset_iff.2 fun t _ => hψW _ (hoff a a.2 t)
  obtain ⟨Ψ, hΨ, -, hΨ0, hΨ1, C, -, hCW, hfix⟩ := hh
  have hΨW : ∀ u, ∀ y ∈ W, Ψ u y ∈ W := fun u y hy => by
    by_contra hn
    have := (Ψ u).injective (hfix u _ fun hm => hn (hCW hm))
    exact hn (this.symm ▸ hy)
  -- the isotopy in space
  let P : ℝ → V → V := fun u x => ofSphereThree (φ (Ψ u (ψ (toSphereThree x))))
  have hPd : ∀ u, ∀ x ∉ L.image, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (P u) x := fun u x hx => by
    have hy := hΨW u _ (hψW x hx)
    exact ((((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _
      (g.exterior_localDiffeomorph _ (hsph x hx))).comp _ _ ((Ψ u).isLocalDiffeomorph _)).comp _ _
        (hφ _ hy.1).2.2.1).comp _ _ (isLocalDiffeomorphAt_ofSphereThree (hback _ hy).1).1
  have hPinj : ∀ u, InjOn (P u) L.imageᶜ := fun u x hx y hy e' => by
    have hx' := hΨW u _ (hψW x hx)
    have hy' := hΨW u _ (hψW y hy)
    have e₁ : φ (Ψ u (ψ (toSphereThree x))) = φ (Ψ u (ψ (toSphereThree y))) := by
      rw [← toSphereThree_ofSphereThree (hback _ hx').1,
        ← toSphereThree_ofSphereThree (hback _ hy').1]
      exact congrArg toSphereThree e'
    have e₂ := congrArg ψ e₁
    rw [(hφ _ hx'.1).2.1, (hφ _ hy'.1).2.1] at e₂
    exact toSphereThree_injective
      (g.exterior_injective (hsph x hx) (hsph y hy) ((Ψ u).injective e₂))
  have hPimg : ∀ u, ∀ x ∉ L.image, P u x ∉ L.image := fun u x hx =>
    (hback _ (hΨW u _ (hψW x hx))).2
  let H : Fin G.numComponents → ℝ → ℝ → V := fun a u t =>
    if a ∈ range e then G.curve a t else P u (G.curve a t)
  have hH : ∀ a, ContDiff ℝ ∞ (uncurry (H a)) := fun a => by
    by_cases ha : a ∈ range e
    · simp only [H, if_pos ha]
      exact (G.smooth a).comp contDiff_snd
    · simp only [H, if_neg ha]
      refine contMDiff_iff_contDiff.1 fun p => ?_
      have hy := hΨW p.1 _ (hψW _ (hoff a ha p.2))
      have h₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => Ψ p.1 (γ ⟨a, ha⟩ p.2)) p :=
        (hΨ _).comp p (contDiff_fst.contMDiff.contMDiffAt.prodMk
          (((hγ ⟨a, ha⟩).contMDiffAt).comp p contDiff_snd.contMDiff.contMDiffAt))
      exact ContMDiffAt.comp (g := ofSphereThree) p
        (isLocalDiffeomorphAt_ofSphereThree (hback _ hy).1).1.contMDiffAt
        ((hφ _ hy.1).2.2.1.contMDiffAt.comp p h₁)
  have hfam : ∀ u ∈ uIcc (0 : ℝ) 1, ∃ (L' : Link)
      (e' : Fin G.numComponents ≃ Fin L'.numComponents), ∀ a, L'.curve (e' a) = H a u := by
    intro u _
    refine ⟨⟨G.numComponents, fun a => H a u,
      fun a => (hH a).comp (contDiff_const.prodMk contDiff_id), fun a t => ?_, fun a t => ?_,
      fun a b s t hab => ?_⟩, Equiv.refl _, fun a => rfl⟩
    · simp only [H, G.periodic a t]
    · by_cases ha : a ∈ range e
      · simp only [H, if_pos ha]; exact G.deriv_ne_zero a t
      · simp only [H, if_neg ha]
        have hd := hPd u _ (hoff a ha t)
        have hD : DifferentiableAt ℝ (P u) (G.curve a t) :=
          (mdifferentiableAt_iff_differentiableAt.1 (hd.mdifferentiableAt (by simp)))
        rw [show (fun t => P u (G.curve a t)) = P u ∘ G.curve a from rfl,
          fderiv_comp_deriv t hD ((G.smooth a).differentiable (by simp) t),
          ← map_zero (fderiv ℝ (P u) (G.curve a t))]
        have hb := bijective_differential hd (by simp)
        rw [differential, mfderiv_eq_fderiv] at hb
        exact fun e' => G.deriv_ne_zero a t (hb.1 e')
    · by_cases ha : a ∈ range e <;> by_cases hb : b ∈ range e <;>
        simp only [H, ha, hb, if_true, if_false] at hab
      · exact G.eq_imp a b s t hab
      · obtain ⟨i, rfl⟩ := ha
        exact absurd (show P u (G.curve b t) ∈ L.image from
          mem_iUnion.2 ⟨i, s, (congrFun (he i) s).symm.trans hab⟩) (hPimg u _ (hoff b hb t))
      · obtain ⟨i, rfl⟩ := hb
        exact absurd (show P u (G.curve a s) ∈ L.image from
          mem_iUnion.2 ⟨i, t, (congrFun (he i) t).symm.trans hab.symm⟩) (hPimg u _ (hoff a ha s))
      · exact G.eq_imp a b s t (hPinj u (hoff a ha s) (hoff b hb t) hab)
  obtain ⟨Φ, hΦ⟩ := Link.exists_ambientIsotopy_of_family hH hfam
  have h0 : ∀ a t, H a 0 t = G.curve a t := fun a t => by
    by_cases ha : a ∈ range e
    · simp only [H, if_pos ha]
    · simp only [H, if_neg ha, P, hΨ0, hφψ _ (hsph _ (hoff a ha t)), ofSphereThree_toSphereThree]
  refine ⟨Φ, fun i t => ?_, fun a ha t => ?_⟩
  · have := hΦ (e i) t
    rw [h0] at this
    simpa [H, he i] using this
  · have hΦa : Φ.toFun 1 (G.curve a t) = P 1 (G.curve a t) := by
      have := hΦ a t
      rw [h0] at this
      simpa only [H, if_neg ha] using this
    refine ⟨hΦa ▸ hPimg 1 _ (hoff a ha t), fun j s hjs => ?_⟩
    have hy := hΨW 1 _ (hψW _ (hoff a ha t))
    rw [hΦa, show toSphereThree (P 1 (G.curve a t)) = φ (Ψ 1 (ψ (toSphereThree (G.curve a t))))
        from toSphereThree_ofSphereThree (hback _ hy).1, (hφ _ hy.1).2.1] at hjs
    obtain ⟨u, hu, hut⟩ := (G.periodic a).exists_mem_Ico₀ one_pos t
    exact disjoint_left.1 hdis ⟨γ ⟨a, ha⟩ u,
      Or.inr (mem_iUnion.2 ⟨⟨a, ha⟩, u, Ico_subset_Icc_self hu, rfl⟩), rfl⟩
      (mem_iUnion.2 ⟨j, s, by rw [hjs, ← hΨ1]; simp only [γ, hut]⟩)

end Link.IsSurgeryGluing

end Canon

end
