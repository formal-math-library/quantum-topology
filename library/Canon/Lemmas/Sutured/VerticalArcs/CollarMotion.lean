/-
Strip motions carried into a sutured manifold along the collars of its annuli.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Sutured.Decomposition.Move
import Canon.Lemmas.Sutured.VerticalArcs.SurfaceArcs

/-!
# Motions along the collars of the annuli

A strip motion descends to the collar of an annulus and is switched off into the manifold along a
collar of the boundary.  So strip motions, one for each annulus, give an isotopy that keeps `R₊`,
`R₋` and the annuli and is the given motion over every collar.

## Main results

* `Sutured.SuturedManifold.exists_collarsMotion`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Complex
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg halfLineMk_coord
  continuous_halfLineMk contMDiff_halfLineCoord halfLineCoord_mk_of_nonneg)

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The plane over the cylinder, with the angle as real part. -/
private def cylinderCover (z : ℂ) : Circle × ℝ :=
  (Circle.exp z.re, z.im)

private theorem isLocalDiffeomorph_cylinderCover :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ cylinderCover := by
  let e : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ ℝ × ℝ :=
    { toEquiv := Complex.equivRealProd
      contMDiff_toFun := reCLM.contMDiff.prodMk imCLM.contMDiff
      contMDiff_invFun := by
        have h := Complex.equivRealProdCLM.symm.contDiff.contMDiff (n := ∞)
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact h }
  exact fun z => IsLocalDiffeomorphAt.comp _ _ (e.isLocalDiffeomorph z)
    (Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)

private theorem cylinderCover_eq_iff (z w : ℂ) :
    cylinderCover z = cylinderCover w ↔ ∃ k : ℤ, z = w + k * (2 * π : ℝ) := by
  rw [cylinderCover, cylinderCover, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨k, Complex.ext (by simp [hk]) (by simpa using h2)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Circle.exp_eq_exp.2 ⟨k, by simp⟩, by simp⟩

/-- A strip motion descends to the cylinder. -/
private theorem exists_cylinderMotion {G : ℝ → ℂ → ℂ} (hG : IsStripMotion G) :
    ∃ D : ℝ → Circle × ℝ → Circle × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × (Circle × ℝ) => D p.1 p.2) ∧
      ∀ s z, D s (cylinderCover z) = cylinderCover (G s z) := by
  have hsurj : Surjective cylinderCover := fun p => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    exact ⟨θ + p.2 * I, by simp [cylinderCover, hθ]⟩
  choose σ hσ using hsurj
  have hD : ∀ s z, cylinderCover (G s (σ (cylinderCover z))) = cylinderCover (G s z) :=
    fun s z => by
    obtain ⟨k, hk⟩ := (cylinderCover_eq_iff _ _).1 (hσ (cylinderCover z))
    exact (cylinderCover_eq_iff _ _).2 ⟨k, by rw [hk, hG.periodic_int]⟩
  refine ⟨fun s p => cylinderCover (G s (σ p)), fun ⟨s, p⟩ => ?_, hD⟩
  have hl := isLocalDiffeomorph_cylinderCover (σ p)
  have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ hl.localInverse p := by
    have := hl.localInverse_contMDiffAt
    rwa [hσ p] at this
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × (Circle × ℝ) => G q.1 (hl.localInverse q.2)) (s, p) := by
    have hGs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (uncurry G) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hG.contDiff.contMDiff
    exact (hGs _).comp (s, p) (contMDiffAt_fst.prodMk (h1.comp (s, p) contMDiffAt_snd))
  refine ((isLocalDiffeomorph_cylinderCover.contMDiff _).comp (s, p) h2).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 p, cylinderCover (hl.localInverse q) = q := by
    have := hl.localInverse_eventuallyEq_right
    rwa [hσ p] at this
  filter_upwards [continuousAt_snd.eventually hev] with q hq
  show cylinderCover (G q.1 (σ q.2)) = cylinderCover (G q.1 (hl.localInverse q.2))
  conv_lhs => rw [← hq]
  exact hD _ _

namespace SuturedManifold

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable (γ)

/-- A strip motion over one collar, switched off into the manifold. -/
theorem exists_collarMotion (i : Fin γ.numAnnuli) {G : ℝ → ℂ → ℂ} (hG : IsStripMotion G) :
    ∃ Ξ : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => Ξ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => (Ξ p.1).symm p.2) ∧
      (∀ x, Ξ 0 x = x) ∧ (∀ s z, Ξ s (γ.collarCover i z) = γ.collarCover i (G s z)) ∧
      ∀ s, ∀ x ∈ (𝓡∂ 3).boundary M, x ∉ range (γ.collar i) → Ξ s x = x := by
  obtain ⟨G', hG', hi⟩ := hG.exists_symm
  obtain ⟨R, hR⟩ := hG.bounded
  obtain ⟨R', hR'⟩ := hG'.bounded
  obtain ⟨D, hD, hDc⟩ := exists_cylinderMotion hG
  obtain ⟨D', hD', hD'c⟩ := exists_cylinderMotion hG'
  obtain ⟨c, hc, hco, hc0, hcpos⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  let q : EuclideanHalfSpace 1 × (Circle × ℝ) → M := fun a => c (a.1, γ.collarToBoundary i a.2)
  have hq : IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) (𝓡∂ 3) ∞ q := fun a =>
    IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞
      ).isLocalDiffeomorph.prodMap (γ.isLocalDiffeomorph_collarToBoundary i)) a) (hc _)
  have hqi : Injective q := fun a b h => by
    have h' := hco.injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (γ.injective_collarToBoundary i h'.2)
  have : Nonempty (EuclideanHalfSpace 1 × (Circle × ℝ)) := ⟨(halfLineMk 0, (1, 0))⟩
  set ρ : EuclideanHalfSpace 1 → ℝ := fun r => Real.smoothTransition (2 - halfLineCoord r) with hρ
  have hρs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ ρ :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_halfLineCoord)
  set C : Set (EuclideanHalfSpace 1 × (Circle × ℝ)) :=
    (halfLineMk '' Icc 0 2) ×ˢ (univ ×ˢ Icc (-(max R R')) (max R R')) with hC
  have hCc : IsCompact C :=
    (isCompact_Icc.image continuous_halfLineMk).prod (isCompact_univ.prod isCompact_Icc)
  have hsm : ∀ D : ℝ → Circle × ℝ → Circle × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × (Circle × ℝ) => D p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))))
        ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ∞
        fun p : ℝ × (EuclideanHalfSpace 1 × (Circle × ℝ)) =>
          (p.2.1, D (ρ p.2.1 * p.1) p.2.2) := fun D hD => by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ)))) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × (EuclideanHalfSpace 1 × (Circle × ℝ)) => ρ p.2.1 * p.1 :=
      (hρs.comp (contMDiff_fst.comp contMDiff_snd)).mul contMDiff_fst
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      (hD.comp (h1.prodMk (contMDiff_snd.comp contMDiff_snd)))
  have hinv : ∀ (A B : ℝ → Circle × ℝ → Circle × ℝ) (a b : ℝ → ℂ → ℂ),
      (∀ s z, A s (cylinderCover z) = cylinderCover (a s z)) →
      (∀ s z, B s (cylinderCover z) = cylinderCover (b s z)) → (∀ s z, a s (b s z) = z) →
      ∀ s p, A s (B s p) = p := fun A B a b hA hB hab s p => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    have hp : cylinderCover (θ + p.2 * I) = p := by simp [cylinderCover, hθ]
    rw [← hp, hB, hA, hab]
  have h01 := hinv D D' G G' hDc hD'c fun s z => (hi s z).2
  have h10 := hinv D' D G' G hD'c hDc fun s z => (hi s z).1
  have hfix : ∀ s, ∀ a ∉ C, (a.1, D (ρ a.1 * s) a.2) = a := fun s a ha => by
    obtain ⟨r, p⟩ := a
    refine Prod.ext rfl ?_
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
    have hp : cylinderCover (θ + p.2 * I) = p := by simp [cylinderCover, hθ]
    show D (ρ r * s) p = p
    rw [← hp, hDc]
    simp only [hC, mem_prod, mem_univ, true_and, not_and_or] at ha
    rcases ha with h | h
    · have h2 : 2 < halfLineCoord r := not_le.1 fun h2 =>
        h ⟨halfLineCoord r, ⟨halfLineCoord_nonneg r, h2⟩, halfLineMk_coord r⟩
      rw [show ρ r = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, hG.zero]
    · rw [hR]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      refine (le_max_left R R').trans ?_
      by_contra hlt
      exact h (abs_le.1 (not_le.1 hlt).le)
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞfix⟩ := Manifold.exists_diffeomorph_family_implant hqi hq hCc
    (k := fun s a => (a.1, D (ρ a.1 * s) a.2)) (l := fun s a => (a.1, D' (ρ a.1 * s) a.2))
    (hsm D hD) (hsm D' hD') (fun s a => Prod.ext rfl (h01 _ _)) (fun s a => Prod.ext rfl (h10 _ _))
    (fun a => by
      refine Prod.ext rfl ?_
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective a.2.1
      have hp : cylinderCover (θ + a.2.2 * I) = a.2 := by simp [cylinderCover, hθ]
      show D (ρ a.1 * 0) a.2 = a.2
      rw [mul_zero, ← hp, hDc, hG.zero])
    hfix
  have hρ0 : ρ (halfLineMk 0) = 1 := by
    rw [hρ]
    simp only [halfLineCoord_mk_of_nonneg le_rfl, sub_zero]
    exact Real.smoothTransition.one_of_one_le one_le_two
  have hbot : ∀ z, q (halfLineMk 0, cylinderCover z) = γ.collarCover i z := fun z => hc0 _
  refine ⟨Ξ, hΞ, ?_, hΞ0, fun s z => ?_, fun s x hx hxr => hΞfix s x fun ⟨⟨r, p⟩, _, hrx⟩ => ?_⟩
  · -- the inverse is the implant of the inverse family
    obtain ⟨Ξ', hΞ', -, hΞ'q, hΞ'fix⟩ := Manifold.exists_diffeomorph_family_implant hqi hq hCc
      (k := fun s a => (a.1, D' (ρ a.1 * s) a.2)) (l := fun s a => (a.1, D (ρ a.1 * s) a.2))
      (hsm D' hD') (hsm D hD) (fun s a => Prod.ext rfl (h10 _ _))
      (fun s a => Prod.ext rfl (h01 _ _))
      (fun a => by
        refine Prod.ext rfl ?_
        obtain ⟨θ, hθ⟩ := Circle.exp_surjective a.2.1
        have hp : cylinderCover (θ + a.2.2 * I) = a.2 := by simp [cylinderCover, hθ]
        show D' (ρ a.1 * 0) a.2 = a.2
        rw [mul_zero, ← hp, hD'c, hG'.zero])
      fun s a ha => by
        conv_lhs => rw [← hfix s a ha]
        exact Prod.ext rfl (h10 _ _)
    refine hΞ'.congr fun p => (Ξ p.1).injective ?_
    show Ξ p.1 ((Ξ p.1).symm p.2) = Ξ p.1 (Ξ' p.1 p.2)
    rw [(Ξ p.1).apply_symm_apply]
    by_cases h : p.2 ∈ q '' C
    · obtain ⟨a, -, ha⟩ := h
      rw [← ha, hΞ'q, hΞq]
      exact congrArg q (Prod.ext rfl (h01 _ _).symm)
    · rw [hΞ'fix _ _ h, hΞfix _ _ h]
  · rw [← hbot, hΞq, ← hbot]
    simp only [hρ0, one_mul, hDc]
  · rcases eq_or_lt_of_le (halfLineCoord_nonneg r) with h | h
    · refine hxr ⟨p, ?_⟩
      have hr : r = halfLineMk 0 := by rw [← halfLineMk_coord r, ← h]
      rw [← hrx, hr]
      exact (hc0 (γ.collarToBoundary i p)).symm
    · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hcpos r _ h) (hrx ▸ hx)

/-- Strip motions, one for each annulus, give an isotopy that keeps `R₊`, `R₋` and the annuli and
is the given motion over every collar. -/
theorem exists_collarsMotion {G : Fin γ.numAnnuli → ℝ → ℂ → ℂ} (hG : ∀ i, IsStripMotion (G i)) :
    ∃ Ξ : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, γ.IsPreservingIsotopy Ξ ∧
      ∀ i s z, Ξ s (γ.collarCover i z) = γ.collarCover i (G i s z) := by
  classical
  obtain ⟨Ξ, h1, h2, h0, hon, -, hoff⟩ : ∃ Ξ : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => Ξ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × M => (Ξ p.1).symm p.2) ∧
      (∀ x, Ξ 0 x = x) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin γ.numAnnuli)), ∀ s z,
        Ξ s (γ.collarCover i z) = γ.collarCover i (G i s z)) ∧
      (∀ i ∉ (Finset.univ : Finset (Fin γ.numAnnuli)), ∀ s z,
        Ξ s (γ.collarCover i z) = γ.collarCover i z) ∧
      ∀ s, ∀ x ∈ (𝓡∂ 3).boundary M, (∀ i, x ∉ range (γ.collar i)) → Ξ s x = x := by
    induction (Finset.univ : Finset (Fin γ.numAnnuli)) using Finset.induction_on with
    | empty => exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, contMDiff_snd,
        fun _ => rfl, by simp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | @insert j T hj ih =>
      obtain ⟨Ξ, h1, h2, h0, hon, hother, hoff⟩ := ih
      obtain ⟨Θ, g1, g2, g0, gon, goff⟩ := γ.exists_collarMotion j (hG j)
      have hne : ∀ i ≠ j, ∀ s z, Θ s (γ.collarCover i z) = γ.collarCover i z := fun i hi s z =>
        goff s _ (γ.collarCover_mem_boundary i z) fun ⟨p, hp⟩ =>
          (γ.collar_disjoint hi).ne_of_mem (mem_range_self _) (mem_range_self p) hp.symm
      refine ⟨fun s => (Ξ s).trans (Θ s), g1.comp (contMDiff_fst.prodMk h1),
        h2.comp (contMDiff_fst.prodMk g2), fun x => ?_, fun i hi s z => ?_, fun i hi s z => ?_,
        fun s x hx hxi => ?_⟩
      · show Θ 0 (Ξ 0 x) = x
        rw [h0, g0]
      · show Θ s (Ξ s _) = _
        rcases Finset.mem_insert.1 hi with rfl | hi'
        · rw [hother i hj, gon]
        · rw [hon i hi', hne i fun h => hj (h ▸ hi')]
      · simp only [Finset.mem_insert, not_or] at hi
        show Θ s (Ξ s _) = _
        rw [hother i hi.2, hne i hi.1]
      · show Θ s (Ξ s x) = x
        rw [hoff s x hx hxi, goff s x hx (hxi j)]
  -- every stage keeps the parts of the boundary
  have key : ∀ u x, ((Ξ u x ∈ γ.rPlus ↔ x ∈ γ.rPlus) ∧ (Ξ u x ∈ γ.rMinus ↔ x ∈ γ.rMinus) ∧
      (Ξ u x ∈ γ.annuli ↔ x ∈ γ.annuli)) := fun u x => by
    by_cases hx : x ∈ (𝓡∂ 3).boundary M
    · by_cases hxi : ∃ i, x ∈ range (γ.collar i)
      · obtain ⟨i, p, rfl⟩ := hxi
        obtain ⟨z, -, hz⟩ := γ.exists_collarCover_eq i p
        rw [← hz, hon i (Finset.mem_univ i), collarCover, collarCover, γ.mem_rPlus_iff,
          γ.mem_rPlus_iff, γ.mem_rMinus_iff, γ.mem_rMinus_iff, collar_mem_annuli_iff,
          collar_mem_annuli_iff]
        refine ⟨(hG i).le_im_iff (by simp) u z, (hG i).im_le_iff (by simp) u z, ?_⟩
        simp only [mem_Icc, (hG i).le_im_iff (e := -1) (by simp),
          (hG i).im_le_iff (e := 1) (by simp)]
      · simp only [not_exists] at hxi
        rw [hoff u x hx hxi]
        exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    · have hx' : Ξ u x ∉ (𝓡∂ 3).boundary M := fun h => hx
        (((Ξ u).isLocalDiffeomorph x).isBoundaryPoint_iff (by simp) |>.2 h)
      have hsub : γ.rPlus ∪ γ.rMinus ∪ γ.annuli ⊆ (𝓡∂ 3).boundary M := by
        refine union_subset ?_ (iUnion_subset fun i => (image_subset_range _ _).trans
          (γ.collar_subset i))
        rw [γ.boundary_eq]
        exact fun y hy => .inl (.inl hy)
      exact ⟨iff_of_false (fun h => hx' (hsub (.inl (.inl h)))) fun h => hx (hsub (.inl (.inl h))),
        iff_of_false (fun h => hx' (hsub (.inl (.inr h)))) fun h => hx (hsub (.inl (.inr h))),
        iff_of_false (fun h => hx' (hsub (.inr h))) fun h => hx (hsub (.inr h))⟩
  exact ⟨Ξ, ⟨h1, h2, h0, fun u x => (key u x).1, fun u x => (key u x).2.1,
    fun u x => (key u x).2.2⟩, fun i => hon i (Finset.mem_univ i)⟩

end SuturedManifold

end Sutured
