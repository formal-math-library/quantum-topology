/-
The dividing circle in position against both circles of a pair.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Pieces
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.SegmentReturn
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.DividingPosition

/-!
# Position against a pair

Let a bottom circle meet the bottom circle of a pair least often. With it in its place the dividing
circle can be made to cross that circle of the pair without null pieces. Then an isotopy of the
level that keeps that circle carries the top disc of the pair to one whose circle crosses the
dividing circle without null pieces as well: an innermost bigon of the dividing circle with it
has no bigon with the bottom circle of the pair inside, so it can be pushed across the rungs of
that circle, which meets it twice.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_pair_position`
-/

open Set Function Filter Topology Metric MarkedSurface
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {L A A' D F : Set M}

/-- A homeomorphism of the space that keeps the level moves a vertical pair. -/
theorem IsVerticalPair.image {m D : Set M} (h : IsVerticalPair L m D) (k : M ≃ₜ M)
    (hk : k '' L = L) : IsVerticalPair L (k '' m) (k '' D) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd : ∀ S : Set M, L \ k '' S = k '' (L \ S) := fun S => by
    rw [image_sdiff k.injective, hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]
    exact k.isPreconnected_image.2 h1
  · rw [hd]
    exact fun h => h2 (k.isPreconnected_image.1 h)
  · rw [hd]
    rintro _ ⟨x, hx, rfl⟩
    rw [← k.image_connectedComponentIn hx, ← image_inter k.injective, ← image_sdiff k.injective]
    exact ⟨(h3 x hx).1.image _, k.isPreconnected_image.2 (h3 x hx).2⟩

/-- A vertical pair depends only on the circles on the level. -/
theorem IsVerticalPair.congr {m D m' D' : Set M} (h : IsVerticalPair L m D)
    (hm : m ∩ L = m' ∩ L) (hD : D ∩ L = D' ∩ L) : IsVerticalPair L m' D' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd : ∀ {S S' : Set M}, S ∩ L = S' ∩ L → L \ S = L \ S' := fun {S S'} e => by
    rw [← sdiff_inter_self_eq_sdiff, e, sdiff_inter_self_eq_sdiff]
  refine ⟨hd hm ▸ h1, hd hD ▸ h2, fun x hx => ?_⟩
  rw [← hd hD] at hx ⊢
  have hsub : connectedComponentIn (L \ D) x ⊆ L :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨g1, g2⟩ := h3 x hx
  have e1 : connectedComponentIn (L \ D) x ∩ m = connectedComponentIn (L \ D) x ∩ m' := by
    rw [← inter_eq_left.2 hsub, inter_assoc, inter_comm L, hm, ← inter_comm L, ← inter_assoc]
  refine ⟨e1 ▸ g1, ?_⟩
  rw [← sdiff_self_inter, ← e1, sdiff_self_inter]
  exact g2

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- **No bigon without null pieces.** A circle without null pieces has no bigon with the dividing
circle inside a part. -/
theorem LevelFrame.HasEssentialPieces.not_hasBigon {α β : Fin 3 → ℤ}
    {Φ : LevelFrame L A A' D F α β} {K : Set M} (h : Φ.HasEssentialPieces (L := L) K) {i : Fin 3}
    (hi : i ≠ 0) {W : Set L} (hW : W ⊆ Subtype.val ⁻¹' Φ.part i) :
    ¬Surface.HasBigon W (Subtype.val ⁻¹' F : Set L) (Subtype.val ⁻¹' K) := by
  rintro ⟨d, hdc, hdi, hdW, hup, hlo, -, hrim⟩
  obtain ⟨-, G, -, -, -, hG, hG1, hGi, hGu, hGD, -⟩ := Φ.exists_partMap hi
  set g : L → Circle × Circle := fun x => G x
  have hmemd : ∀ z ∈ closedBall (0 : ℂ) 1, (d z : M) ∈ Φ.part i ∩ L := fun z hz =>
    ⟨hW (hdW hz), (d z).2⟩
  have hg : ContinuousOn g (d '' closedBall 0 1) :=
    hG.comp continuous_subtype_val.continuousOn (by rintro _ ⟨z, hz, rfl⟩; exact hmemd z hz)
  obtain ⟨θ₁, hθ₁, he₁⟩ := Sweep.hasLift_image_convex (isCompact_closedBall (0 : ℂ) 1)
    (convex_closedBall _ _) hdc hdi hg.fst
  obtain ⟨θ₂, hθ₂, he₂⟩ := Sweep.hasLift_image_convex (isCompact_closedBall (0 : ℂ) 1)
    (convex_closedBall _ _) hdc hdi hg.snd
  -- the two halves of the rim
  set lower : ℝ → ℂ := fun t => (Circle.exp (-(π * t)) : Circle)
  set upper : ℝ → ℂ := fun t => (Circle.exp (π * t) : Circle)
  have hnl : ∀ t, ‖lower t‖ = 1 := fun t => Circle.norm_coe _
  have hnu : ∀ t, ‖upper t‖ = 1 := fun t => Circle.norm_coe _
  have him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (π * t) := fun t ht =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (mul_le_of_le_one_right Real.pi_pos.le ht.2)
  have hil : ∀ t, (lower t).im = -Real.sin (π * t) := fun t => by
    simp only [lower, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hiu : ∀ t, (upper t).im = Real.sin (π * t) := fun t => by
    simp only [upper, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hball : ∀ {w : ℂ}, ‖w‖ = 1 → w ∈ closedBall (0 : ℂ) 1 := fun hw =>
    mem_closedBall_zero_iff.2 hw.le
  have hlc : ContinuousOn (fun t => d (lower t)) (Icc 0 1) :=
    hdc.comp (by fun_prop) fun t _ => hball (hnl t)
  have huc : ContinuousOn (fun t => d (upper t)) (Icc 0 1) :=
    hdc.comp (by fun_prop) fun t _ => hball (hnu t)
  set θ : ℝ → ℂ := fun t =>
    ((θ₁ (d (lower t)) / (2 * π) : ℝ) : ℂ) + ((θ₂ (d (lower t)) / (2 * π) : ℝ) : ℂ) * Complex.I
  have hmapl : MapsTo (fun t => d (lower t)) (Icc 0 1) (d '' closedBall 0 1) := fun t _ =>
    mem_image_of_mem d (hball (hnl t))
  have hθ : ContinuousOn θ (Icc 0 1) := by
    have h1 := hθ₁.comp hlc hmapl
    have h2 := hθ₂.comp hlc hmapl
    exact ((Complex.continuous_ofReal.comp_continuousOn (h1.div_const _)).add
      ((Complex.continuous_ofReal.comp_continuousOn (h2.div_const _)).mul continuousOn_const))
  have h0 : lower 0 = 1 ∧ upper 0 = 1 := by simp [lower, upper]
  have h1 : lower 1 = -1 ∧ upper 1 = -1 := by
    constructor <;> simp [lower, upper, Circle.coe_exp]
  -- the lower half is a piece
  have hp : Φ.IsPiece (fun t => (d (lower t) : M)) i 0 1 := by
    refine ⟨zero_lt_one, continuous_subtype_val.comp_continuousOn hlc,
      fun t _ => hmemd _ (hball (hnl t)), ?_, ?_, fun t ht hF => ?_⟩
    · show (d (lower 0) : M) ∈ F
      rw [h0.1]
      exact hup 1 norm_one (by simp)
    · show (d (lower 1) : M) ∈ F
      rw [h1.1]
      exact hup (-1) (by simp) (by simp)
    · have hs : 0 < Real.sin (π * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        (mul_lt_of_lt_one_right Real.pi_pos ht.2)
      exact hrim _ (hnl t) (by rw [hil]; linarith)
        ⟨hF, hlo _ (hnl t) (by rw [hil]; linarith)⟩
  refine h i hi G hG hG1 hGi hGu hGD _ 0 1 hp hp.continuousOn (fun s hs t ht hst => ?_)
    (fun t ht => hlo _ (hnl t) (by rw [hil]; linarith [him t ht])) θ hθ (fun t ht => ?_) ?_
  · have := hdi (hball (hnl s)) (hball (hnl t)) (Subtype.ext hst)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext this)
    have hpi := Real.pi_pos
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast (show |(m : ℝ)| < 1 by
        rw [abs_lt]; constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]))
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    exact mul_left_cancel₀ hpi.ne' (by linarith)
  · have hm := hmapl ht
    refine Prod.ext ?_ ?_
    · rw [show (θ t).re = θ₁ (d (lower t)) / (2 * π) by simp [θ, -Complex.ofReal_div],
        mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact (he₁ _ hm).symm
    · rw [show (θ t).im = θ₂ (d (lower t)) / (2 * π) by simp [θ, -Complex.ofReal_div],
        mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact (he₂ _ hm).symm
  -- the lift is constant on the upper half
  have hconst : ∀ {φ : L → ℝ} {p : Circle × Circle → Circle}, ContinuousOn φ (d '' closedBall 0 1) →
      (∀ x ∈ d '' closedBall 0 1, Circle.exp (φ x) = p (g x)) → p 1 = 1 →
      φ (d 1) = φ (d (-1)) := by
    intro φ p hφ he hp1
    have hkey := eq_of_intValued isPreconnected_Icc
      (f := fun t => φ (d (upper t)) / (2 * π))
      ((hφ.comp huc fun t _ => mem_image_of_mem d (hball (hnu t))).div_const _)
      (fun t ht => by
        have hx : G (d (upper t)) = 1 := (hG1 _ (hmemd _ (hball (hnu t)))).2
          (hup _ (hnu t) (by rw [hiu]; exact him t ht))
        obtain ⟨q, hq⟩ := exists_int_of_exp_eq (s := φ (d (upper t)) / (2 * π)) (t := 0) (by
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', he _ (mem_image_of_mem d (hball (hnu t))),
            show g (d (upper t)) = 1 from hx, hp1, mul_zero, Circle.exp_zero])
        exact ⟨q, by linarith⟩)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [h0.2, h1.2, div_left_inj' Real.two_pi_pos.ne'] at hkey
    exact hkey
  simp only [θ, h0.1, h1.1]
  rw [hconst hθ₁ he₁ rfl, hconst hθ₂ he₂ rfl]

namespace LevelBlocks

/-- **A move has a move back.** -/
theorem exists_move_back (X : LevelBlocks o L A A') {H : I → L ≃ₜ L}
    (hc : Continuous fun p : I × L => H p.1 p.2) (h0 : H 0 = Homeomorph.refl L) :
    ∃ k : M ≃ₜ M, (∀ x : L, k x = (H 1).symm x) ∧ k '' L = L ∧
      ∀ D F, X.IsFramed D F → X.IsFramed (k '' D) (k '' F) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 X.isCompact_level
  let e : I × L ≃ I × L :=
    ⟨fun p => (p.1, H p.1 p.2), fun p => (p.1, (H p.1).symm p.2), fun p => by simp,
      fun p => by simp⟩
  have he : Continuous e := continuous_fst.prodMk hc
  obtain ⟨k, -, hk, hkL, -, -, hkF⟩ := X.exists_move (fun t => (H t).symm)
    (continuous_snd.comp (he.homeoOfEquivCompactToT2 (f := e)).symm.continuous) (by rw [h0]; rfl)
  exact ⟨k, hk, hkL, hkF⟩

/-- **Position against a pair.** If a bottom circle with fewest crossings is kept, some dividing
circle crosses the bottom circle of the pair without null pieces, and the top circle of another
pair with that circle crosses it so too. -/
theorem exists_pair_position (X : LevelBlocks o L A A') {E E' : Set M}
    (hE : IsPair L A A' E E') (hDF : X.IsFramed D F)
    (hmin : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (D ∩ E ∩ L).encard ≤ (D₁ ∩ E ∩ L).encard)
    (hdiv : ∀ D₁ F₁, X.IsFramed D₁ F₁ → (F₁ ∩ E' ∩ L).Nonempty ∨ IsVerticalPair L E' E) :
    ∃ D₁ F₁ K, X.IsFramed D₁ F₁ ∧ (D₁ ∩ E ∩ L).encard = (D ∩ E ∩ L).encard ∧
      IsPair L A A' E K ∧
      (∀ D₂ F₂, X.IsFramed D₂ F₂ → (F₂ ∩ K ∩ L).Nonempty ∨ IsVerticalPair L K E) ∧
      (F₁ ∩ E ∩ L).Finite ∧ Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' F₁) ∧
      (F₁ ∩ K ∩ L).Finite ∧ Transverse ∅ (Subtype.val ⁻¹' K : Set L) (Subtype.val ⁻¹' F₁) ∧
      (∀ D₂ F₂, X.IsFramed D₂ F₂ →
        (Subtype.val ⁻¹' D₂ : Set L) = Subtype.val ⁻¹' D →
        (∀ x : L, (x : M) ∈ F₂ → (x : M) ∈ D → (x : M) ∉ E) →
        (F₁ ∩ E ∩ L).encard ≤ (F₂ ∩ E ∩ L).encard) ∧
      (∀ x : L, (x : M) ∈ F₁ → (x : M) ∈ D₁ → (x : M) ∉ E) ∧
      ∀ Φ : LevelFrame L A A' D₁ F₁ X.α X.β,
        Φ.HasEssentialPieces E ∧ Φ.HasEssentialPieces K := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hS := X.hasPlaneCharts
  -- the bottom circle against the bottom circle of the pair
  obtain ⟨hde', htde, hnob⟩ := X.position_of_least hE.1.1 hDF hmin
  obtain ⟨cE, yE, hcE, hcEi, hcEr, -, hyE, hperE, hinjE, hyEr, hEc⟩ :=
    exists_level_circle hE.1.1.1
  obtain ⟨D₁, F₁, h₁, hD₁, hfeL, htre, hminE, htriE, hessE⟩ :=
    X.exists_framed_essential_pieces hE.1.1.1 hDF hde' htde hnob
  have hm₁ : (D₁ ∩ E ∩ L).encard = (D ∩ E ∩ L).encard := by
    rw [encard_inter_level, hD₁, ← encard_inter_level]
  set e : Set L := Subtype.val ⁻¹' E
  set f : Set L := Subtype.val ⁻¹' F₁
  have hFp : IsProperDiscRel L F₁ := h₁.2.1.1.1.1
  obtain ⟨cf, -, hcf, hcfi, hcfr, -⟩ := exists_level_circle hFp
  replace hcfr : range cf = f := hcfr
  have hef : ∀ x ∈ e, PlanarAt e x {w | w.im = 0} := planarAt_level_circle hS hE.1.1.1
  have hff : ∀ x ∈ f, PlanarAt f x {w | w.im = 0} := planarAt_level_circle hS hFp
  have hfe : (f ∩ e).Finite := by
    rw [← preimage_inter]
    refine Finite.of_finite_image ?_ Subtype.val_injective.injOn
    rw [Subtype.image_preimage_coe, inter_comm L]
    exact hfeL
  -- the discs that make a pair with the bottom disc
  set P : Set M → Prop := fun K => (IsPair L A A' E K ∧
    ∀ D₂ F₂, X.IsFramed D₂ F₂ → (F₂ ∩ K ∩ L).Nonempty ∨ IsVerticalPair L K E) ∧
    ∀ x : L, (x : M) ∈ F₁ → x ∈ e → (x : M) ∉ K
  have hmove : ∀ {K}, IsPair L A A' E K →
      (∀ D₂ F₂, X.IsFramed D₂ F₂ → (F₂ ∩ K ∩ L).Nonempty ∨ IsVerticalPair L K E) →
      ∀ H : I → L ≃ₜ L, Continuous (fun q : I × L => H q.1 q.2) → H 0 = Homeomorph.refl L →
        H 1 '' e = e → ∃ K₁, (IsPair L A A' E K₁ ∧
          ∀ D₂ F₂, X.IsFramed D₂ F₂ → (F₂ ∩ K₁ ∩ L).Nonempty ∨ IsVerticalPair L K₁ E) ∧
          (Subtype.val ⁻¹' K₁ : Set L) = H 1 '' (Subtype.val ⁻¹' K) := by
    intro K hK hd H hc h0 hHe
    obtain ⟨k, -, hk, hkL, -, hkA', -⟩ := X.exists_move H hc h0
    have hE' : k '' E ∩ L = E ∩ L := by
      rw [inter_comm, ← Subtype.image_preimage_coe, preimage_image_of_move hk hkL, hHe,
        Subtype.image_preimage_coe, inter_comm]
    have htr : ∀ {S : Set M}, k '' (S ∩ L) = k '' S ∩ L := fun {S} => by
      rw [image_inter k.injective, hkL]
    have hv : ∀ {m D : Set M}, IsVerticalPair L m D → IsVerticalPair L (k '' m) (k '' D) :=
      fun h => h.image k hkL
    refine ⟨k '' K, ⟨⟨hE.1, ⟨?_, hkA' ▸ image_mono hK.2.1.2⟩, ?_, ?_⟩, fun D₂ F₂ h₂ => ?_⟩,
      preimage_image_of_move hk hkL K⟩
    · simpa only [hkL] using hK.2.1.1.image k
    · rw [← hK.2.2.1, ← ncard_image_of_injective (E ∩ K ∩ L) k.injective, htr,
        image_inter k.injective, inter_right_comm, ← hE', inter_right_comm]
    · exact hK.2.2.2.imp (fun h => (hv h).congr hE' rfl) fun h => (hv h).congr rfl hE'
    · by_cases hvK : IsVerticalPair L K E
      · exact Or.inr ((hv hvK).congr rfl hE')
      obtain ⟨k', hk', hk'L, hk'F⟩ := X.exists_move_back hc h0
      obtain ⟨y, ⟨⟨x, hx, rfl⟩, hyK⟩, hyL⟩ := (hd _ _ (hk'F _ _ h₂)).resolve_right hvK
      rw [← hk'L] at hyL
      have hxL : x ∈ L := k'.injective.mem_set_image.1 hyL
      refine Or.inl ⟨x, ⟨hx, k' x, hyK, ?_⟩, hxL⟩
      rw [hk' ⟨x, hxL⟩, hk, Homeomorph.apply_symm_apply]
  obtain ⟨K₀, hK₀, hK₀f⟩ : ∃ K, P K ∧ (f ∩ Subtype.val ⁻¹' K).Finite := by
    have he2 : ((Subtype.val ⁻¹' E' : Set L) ∩ e).Finite := by
      rw [← preimage_inter]
      refine Finite.of_finite_image ?_ Subtype.val_injective.injOn
      rw [Subtype.image_preimage_coe, inter_comm L, inter_comm E']
      exact finite_of_ncard_ne_zero (by rw [hE.2.2.1]; norm_num)
    obtain ⟨H, hc, h0, hHe, hdis⟩ := Surface.exists_slide_off hef hfe he2 inter_subset_right
    obtain ⟨K₁, ⟨hK₁, hd₁⟩, hk₁⟩ := hmove hE hdiv H hc h0 hHe
    have htri : ∀ x : L, (x : M) ∈ F₁ → x ∈ e → (x : M) ∉ K₁ := fun x hxF hxe hxK => by
      refine disjoint_left.1 hdis ?_ (show x ∈ f from hxF)
      rw [image_inter (H 1).injective, hHe, ← hk₁]
      exact ⟨hxK, hxe⟩
    obtain ⟨ck, -, hck, -, hckr, -⟩ := exists_level_circle hK₁.2.1.1.1
    have hk2 : ((Subtype.val ⁻¹' K₁ : Set L) ∩ e).Finite := by
      rw [← preimage_inter]
      refine Finite.of_finite_image ?_ Subtype.val_injective.injOn
      rw [Subtype.image_preimage_coe, inter_comm L, inter_comm K₁]
      exact finite_of_ncard_ne_zero (by rw [hK₁.2.2.1]; norm_num)
    obtain ⟨G, hGc, hG0, hGfix, hGfin⟩ := Surface.exists_finite_crossings_fixing
      (hEc.preimage continuous_subtype_val) (hcfr ▸ isCompact_range hcf) hff
      (L := (Subtype.val ⁻¹' K₁ : Set L))
      (Surface.isCurveDiagram_of_planarAt (hckr ▸ isCompact_range hck)
        (planarAt_level_circle hS hK₁.2.1.1.1) hk2) fun x hx hxe => htri x hx hxe
    obtain ⟨K₂, hK₂, hk₂⟩ := hmove hK₁ hd₁ G hGc hG0 ((EqOn.image_eq hGfix).trans (image_id _))
    refine ⟨K₂, ⟨hK₂, fun x hxF hxe hxK => ?_⟩, hk₂ ▸ hGfin⟩
    obtain ⟨z, hz, hzx⟩ := hk₂.le hxK
    rw [(G 1).injective (hzx.trans (hGfix x hxe).symm)] at hz
    exact htri x hxF hxe hz
  obtain ⟨K, ⟨⟨hK, hdK⟩, htri⟩, hleast⟩ := exists_minimalFor_of_wellFoundedLT P
    (fun K => (f ∩ Subtype.val ⁻¹' K).encard) ⟨K₀, hK₀⟩
  set e' : Set L := Subtype.val ⁻¹' K
  have hle : ∀ K', P K' → (f ∩ e').encard ≤ (f ∩ Subtype.val ⁻¹' K').encard := fun K' hq =>
    (le_total _ _).elim id fun h => hleast hq h
  have hfk : (f ∩ e').Finite :=
    encard_lt_top_iff.1 ((hle K₀ hK₀).trans_lt hK₀f.encard_lt_top)
  obtain ⟨ck, -, hck, hcki, hckr, -⟩ := exists_level_circle hK.2.1.1.1
  replace hckr : range ck = e' := hckr
  have he'f : ∀ x ∈ e', PlanarAt e' x {w | w.im = 0} := planarAt_level_circle hS hK.2.1.1.1
  have hcompete : ∀ H : I → L ≃ₜ L, Continuous (fun q : I × L => H q.1 q.2) →
      H 0 = Homeomorph.refl L → H 1 '' e = e → (∀ x ∈ H 1 '' e', x ∈ e → x ∉ f) →
      (f ∩ e').encard ≤ (f ∩ H 1 '' e').encard := by
    intro H hc h0 hHe htri'
    obtain ⟨K', hK', hk'⟩ := hmove hK hdK H hc h0 hHe
    exact (hle K' ⟨hK', fun x hxF hxe hxK => htri' x (hk'.le hxK) hxe hxF⟩).trans_eq (by rw [hk'])
  have htrk : Transverse ∅ f e' := by
    refine Surface.transverse_of_least_fixing hff he'f hfk
      (hEc.preimage continuous_subtype_val)
      (disjoint_left.2 fun x hx hxe => htri x hx.1 hxe hx.2) fun H hc h0 hfix => ?_
    refine hcompete H hc h0 ((EqOn.image_eq hfix).trans (image_id _)) ?_
    rintro _ ⟨z, hz, rfl⟩ hxe hxf
    have hzz : H 1 z = z := (H 1).injective (hfix _ hxe)
    rw [hzz] at hxe hxf
    exact htri z hxf hxe hz
  refine ⟨D₁, F₁, K, h₁, hm₁, hK, hdK, hfeL, htre, ?_, transverse_symm htrk,
    hminE, htriE,
    fun Φ => ⟨hessE Φ, ?_⟩⟩
  · rw [inter_comm _ L, ← Subtype.image_preimage_coe, preimage_inter]
    exact hfk.image _
  intro i hi G hG hG1 hGi hGu hGD u a b hp huc hui huK θ hθ hlift hnull
  obtain ⟨W, hW, hbig, -⟩ := X.exists_bigon_of_null_piece hFp hK.2.1.1.1 Φ hfk
    (transverse_symm htrk) hi hG hG1 hGi hGu hGD hp huc hui huK hθ hlift hnull
  have hke : (e' ∩ e).Finite := by
    rw [← preimage_inter]
    refine Finite.of_finite_image ?_ Subtype.val_injective.injOn
    rw [Subtype.image_preimage_coe, inter_comm L, inter_comm K]
    exact finite_of_ncard_ne_zero (by rw [hK.2.2.1]; norm_num)
  have hpk : Transverse ∅ e' e ∧ ¬Surface.HasBigon univ e' e := by
    rcases hK.2.2.2 with hv | hv
    · obtain ⟨g1, g2⟩ := pair_on_level hS hE.1.1.1 hK.2.1.1.1 hK.2.2.1 hv
      exact ⟨g1, fun h => g2 h.symm⟩
    · obtain ⟨g1, g2⟩ := pair_on_level hS hK.2.1.1.1 hE.1.1.1
        (by rw [inter_comm K E]; exact hK.2.2.1) hv
      exact ⟨transverse_symm g1, g2⟩
  rcases Surface.exists_push_or_hasBigon hS hck hcki hcf hcfi
      (by rw [hckr, hcfr]; exact htrk) hyE hperE hinjE
      (by rw [hckr, hyEr]; exact hpk.1) (by rw [hcfr, hyEr]; exact transverse_symm htre)
      (by rw [hckr, hyEr, inter_comm]; exact hke) (by rw [hcfr, hyEr, inter_comm]; exact hfe)
      (by rw [hckr, hcfr, hyEr]; exact fun z hz hz' hze => htri z hz' hze hz)
      (by
        rw [hckr, hyEr]
        have : (e ∩ e').Nonempty := by
          obtain ⟨x, ⟨hxE, hxK⟩, hxL⟩ := nonempty_of_ncard_ne_zero
            (show (E ∩ K ∩ L).ncard ≠ 0 by rw [hK.2.2.1]; norm_num)
          exact ⟨⟨x, hxL⟩, hxE, hxK⟩
        exact this.mono (inter_subset_inter_right _ subset_union_left))
      (F := W) (by rw [hckr, hcfr]; exact hbig.symm) with
    ⟨H, hc, h0, hHe, z, hz, hsub⟩ | hb | hb
  · rw [hyEr] at hHe
    rw [hckr, hcfr] at hz hsub
    rw [inter_comm e'] at hz hsub
    rw [inter_comm (H 1 '' e')] at hsub
    refine (hcompete H hc h0 hHe fun x hx hxe hxf => ?_).not_gt
      ((encard_mono hsub).trans_lt (hfk.sdiff.encard_lt_encard (sdiff_singleton_ssubset.2 hz)))
    exact htri x hxf hxe (hsub ⟨hxf, hx⟩).1.2
  · rw [hckr, hyEr] at hb
    exact hpk.2 (hb.mono (subset_univ _))
  · rw [hcfr, hyEr] at hb
    exact (hessE Φ).not_hasBigon hi hW hb

end LevelBlocks

end Manifold3.SeifertIsotopy

end
