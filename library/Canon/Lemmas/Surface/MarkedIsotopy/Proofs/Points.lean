/-
Diffeomorphisms of a surface with marked points, and isotopies that keep the marked points.
-/
import Canon.Lemmas.Surface.InteriorDiscs
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Discs

/-!
# From homotopies to smooth isotopies on surfaces with marked points

Let `P` be a finite set of interior points of a compact oriented surface and `φ` a diffeomorphism
that is the identity near `P`. Let a homotopy lead from the identity to `φ` that keeps the boundary
and the complement of `P`, and let points near every marked point run through null-homotopic loops
off `P`. If every component of the surface has boundary or a marked point, then `φ` is smoothly
isotopic to the identity, and the isotopy fixes a neighbourhood of `P` and the boundary points that
the homotopy fixes.

## Main results

* `Surface.exists_mem_isotopyGroup_of_components`.
-/

open Set Function Filter Topology Metric Manifold
open StatementNotions.OpenModuli
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- If a homotopy from the identity ends with a map that fixes the points of a path, and one end of
the path runs through a loop that can be contracted off a set, so does the other end. -/
theorem exists_contraction_of_path {X : Type*} [TopologicalSpace X] {P : Set X} {F : I × X → X}
    (hF : Continuous F) (h0 : ∀ x, F (0, x) = x) (hFP : ∀ t, ∀ x ∉ P, F (t, x) ∉ P) {x y : X}
    (c : Path y x) (hcP : ∀ s, c s ∉ P) (hc : ∀ s, F (1, c s) = c s)
    (hx : ∃ G : C(I × I, X), (∀ t, G (0, t) = F (t, x)) ∧ (∀ t, G (1, t) = x) ∧
      (∀ s, G (s, 0) = x ∧ G (s, 1) = x) ∧ ∀ w, G w ∉ P) :
    ∃ G : C(I × I, X), (∀ t, G (0, t) = F (t, y)) ∧ (∀ t, G (1, t) = y) ∧
      (∀ s, G (s, 0) = y ∧ G (s, 1) = y) ∧ ∀ w, G w ∉ P := by
  obtain ⟨G, hG0, hG1, hGe, hGP⟩ := hx
  have hxP : x ∉ P := c.target ▸ hcP 1
  have hyP : y ∉ P := c.source ▸ hcP 0
  have hFx : F (1, x) = x := by
    have := hc 1
    rwa [c.target] at this
  have hFy : F (1, y) = y := by
    have := hc 0
    rwa [c.source] at this
  have hcont : ∀ z : X, Continuous fun t : I => F (t, z) := fun z =>
    hF.comp (continuous_id.prodMk continuous_const)
  -- everything takes place off the set
  let c' : Path (⟨y, hyP⟩ : {x // x ∉ P}) ⟨x, hxP⟩ :=
    ⟨⟨fun s => ⟨c s, hcP s⟩, c.continuous.subtype_mk _⟩, Subtype.ext c.source, Subtype.ext c.target⟩
  let L₁ : Path (⟨x, hxP⟩ : {x // x ∉ P}) ⟨x, hxP⟩ :=
    ⟨⟨fun t => ⟨F (t, x), hFP t x hxP⟩, (hcont x).subtype_mk _⟩, Subtype.ext (h0 x),
      Subtype.ext hFx⟩
  let L₀ : Path (⟨y, hyP⟩ : {x // x ∉ P}) ⟨y, hyP⟩ :=
    ⟨⟨fun t => ⟨F (t, y), hFP t y hyP⟩, (hcont y).subtype_mk _⟩, Subtype.ext (h0 y),
      Subtype.ext hFy⟩
  have h1 : L₁.Homotopic (Path.refl _) := by
    refine ⟨⟨⟨⟨fun w => ⟨G w, hGP w⟩, G.continuous.subtype_mk _⟩, fun t => Subtype.ext (hG0 t),
      fun t => Subtype.ext (hG1 t)⟩, fun s t ht => Subtype.ext ?_⟩⟩
    rcases ht with rfl | rfl
    · exact (hGe s).1.trans (h0 x).symm
    · exact (hGe s).2.trans hFx.symm
  have h2 : L₀.Homotopic ((c'.trans L₁).trans c'.symm) := Path.Homotopic.conj_of_continuous_family
    ⟨fun w => ⟨F (w.2, c w.1), hFP _ _ (hcP w.1)⟩, (hF.comp (continuous_snd.prodMk
      (c.continuous.comp continuous_fst))).subtype_mk _⟩
    (fun u => Subtype.ext (congrArg (fun z => F (u, z)) c.source))
    (fun u => Subtype.ext (congrArg (fun z => F (u, z)) c.target))
    (fun s => Subtype.ext (h0 _)) fun s => Subtype.ext (hc s)
  obtain ⟨H⟩ : L₀.Homotopic (Path.refl _) := h2.trans (((((Path.Homotopic.refl c').hcomp h1).trans
    (Path.Homotopic.trans_refl c')).hcomp (.refl c'.symm)).trans (Path.Homotopic.trans_symm c'))
  refine ⟨⟨fun w => H w, continuous_subtype_val.comp H.continuous⟩,
    fun t => congrArg Subtype.val (H.apply_zero t), fun t => congrArg Subtype.val (H.apply_one t),
    fun s => ⟨congrArg Subtype.val (H.source s), congrArg Subtype.val (H.target s)⟩,
    fun w => (H w).2⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]

/-- **From homotopies to smooth isotopies, with marked points.** -/
theorem exists_mem_isotopyGroup_of_components (o : Manifold.Orientation (𝓡∂ 2) S) {P : Set S}
    (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S)
    (hb : ∀ x : S, (connectedComponent x ∩ ((𝓡∂ 2).boundary S ∪ P)).Nonempty)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : ∀ p ∈ P, ∀ᶠ x in 𝓝 p, φ x = x)
    {F : I × S → S} (hF : Continuous F) (h0 : ∀ x, F (0, x) = x) (h1 : ∀ x, F (1, x) = φ x)
    (hFb : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, F (t, x) ∈ (𝓡∂ 2).boundary S)
    (hFP : ∀ t, ∀ x ∉ P, F (t, x) ∉ P)
    (htrack : ∀ p ∈ P, ∃ᶠ x in 𝓝[≠] p, ∃ G : C(I × I, S), (∀ t, G (0, t) = F (t, x)) ∧
      (∀ t, G (1, t) = x) ∧ (∀ s, G (s, 0) = x ∧ G (s, 1) = x) ∧ ∀ w, G w ∉ P) :
    ∃ U : Set S, IsOpen U ∧ P ⊆ U ∧ φ.toEquiv ∈ isotopyGroup (𝓡∂ 2)
      (U ∪ {b | b ∈ (𝓡∂ 2).boundary S ∧ ∀ t, F (t, b) = b}) := by
  have := hP.to_subtype
  obtain ⟨e, he, hei, he0, heφ, hd⟩ := exists_discs_interior hP hPi hφ
  -- the discs are scaled so that a point with a contractible track lies on the unit circle
  have hex : ∀ p : P, ∃ w : ℂ, w ≠ 0 ∧ ∃ G : C(I × I, S), (∀ t, G (0, t) = F (t, e p w)) ∧
      (∀ t, G (1, t) = e p w) ∧ (∀ s, G (s, 0) = e p w ∧ G (s, 1) = e p w) ∧ ∀ w, G w ∉ P :=
    fun p => by
      obtain ⟨x, ⟨hx, hxp⟩, w, rfl⟩ := (((htrack p p.2).and_eventually
        self_mem_nhdsWithin).and_eventually (eventually_nhdsWithin_of_eventually_nhds
          ((he p).isOpen_range.mem_nhds ⟨0, he0 p⟩))).exists
      exact ⟨w, fun hw => hxp (by rw [hw, he0]; rfl), hx⟩
  choose w hw hx using hex
  let m (p : P) : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun z => w p * z
      invFun := fun z => (w p)⁻¹ * z
      left_inv := inv_mul_cancel_left₀ (hw p)
      right_inv := mul_inv_cancel_left₀ (hw p)
      contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  have he' : ∀ p, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ fun z => e p (w p * z) := fun p z =>
    IsLocalDiffeomorphAt.comp (K := 𝓡∂ 2) (P := S) ((m p).isLocalDiffeomorph z) (he p _)
  have hP' : (range fun p => e p (w p * 0)) = P := by
    simp only [mul_zero, he0, Subtype.range_coe]
  have hnot : ∀ p {z : ℂ}, z ≠ 0 → e p (w p * z) ∉ P := fun p z hz h => by
    by_cases hq : (⟨_, h⟩ : P) = p
    · have h1 : e p (w p * z) = e p 0 := (congrArg Subtype.val hq).trans (he0 p).symm
      exact mul_ne_zero (hw p) hz (hei p h1)
    · exact (hd hq).le_bot ⟨⟨0, he0 ⟨_, h⟩⟩, mem_range_self _⟩
  refine ⟨⋃ p, (fun z => e p (w p * z)) '' ball 0 1,
    isOpen_iUnion fun p => (he' p).isLocalHomeomorph.isOpenMap _ isOpen_ball,
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, 0, mem_ball_self one_pos, ?_⟩,
    mem_isotopyGroup_of_discs o he' (fun p => (hei p).comp (m p).injective)
      (fun p q hpq => (hd hpq).mono (range_comp_subset_range (m p) (e p))
        (range_comp_subset_range (m q) (e q))) (hP'.symm ▸ hb) (fun p z _ => heφ p _) hF h0 h1 hFb
      (hP'.symm ▸ hFP) fun p z hz => ?_⟩
  · show e ⟨p, hp⟩ (w ⟨p, hp⟩ * 0) = p
    rw [mul_zero, he0]
  · rw [hP']
    have hz0 : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ≠ 0 := fun hz => ne_of_mem_sphere hz one_ne_zero
    obtain ⟨c, hc⟩ := (isPathConnected_sphere (by simp) (0 : ℂ) zero_le_one).joinedIn z hz 1
      (mem_sphere_zero_iff_norm.2 norm_one)
    exact exists_contraction_of_path hF h0 hFP
      ((c.map (he' p).contMDiff.continuous).cast rfl (by rw [mul_one]))
      (fun s => hnot p (hz0 (hc s))) (fun s => (h1 _).trans (heφ p _)) (hx p)

end Surface
