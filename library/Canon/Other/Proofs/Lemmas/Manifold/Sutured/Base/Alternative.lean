import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.OneSuture
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.SphereEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.CappedEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.DiscSuture
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Polar
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# The base of the recursion: taut or polar

Without a class off the filled sutures the filling is a ball. With one ordinary suture it is taut.
With more, let a filled suture be away from one side of an ordinary one. Both its centres are then
outside the disc on that side, so this disc is also in the filling of the demotion of that suture,
where it holds a suture but the sutures are not connected: this filling is not taut.

## Main results

* `Canon.Sutured.IsFilling.isTaut_or_isPolar`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

omit [SigmaCompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A circle in a sphere is the rim of a disc of the sphere about each point off it. -/
private theorem exists_disc_about {Z : Set M} (e : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {γ : Circle → M} (hγ : Continuous γ) (hi : Injective γ) (hZ : range γ ⊆ Z) {m : M}
    (hm : m ∈ Z) (hmγ : m ∉ range γ) :
    ∃ (F : ℂ → M) (O : Set M), IsDiscMap F ∧ F '' sphere 0 1 = range γ ∧
      F '' closedBall 0 1 ⊆ Z ∧ IsOpen O ∧ Z ∩ O = F '' ball 0 1 ∧ m ∈ O := by
  classical
  suffices H : ∀ {h k : planeDisc → M}, IsEmbedding h → IsEmbedding k →
      h '' {p | ‖p.1‖ = 1} = range γ → k '' {p | ‖p.1‖ = 1} = range γ →
      range h ∩ range k ⊆ range γ → range h ∪ range k = Z → m ∈ range h →
      ∃ (F : ℂ → M) (O : Set M), IsDiscMap F ∧ F '' sphere 0 1 = range γ ∧
        F '' closedBall 0 1 ⊆ Z ∧ IsOpen O ∧ Z ∩ O = F '' ball 0 1 ∧ m ∈ O by
    obtain ⟨f, g, hf, hg, hfr, hgr, hint, hun⟩ := exists_discs_of_homeomorph_sphere e hγ hi hZ
    exact (hun.ge hm).elim (H hf hg hfr hgr hint hun)
      (H hg hf hgr hfr (inter_comm _ _ ▸ hint) (union_comm _ _ ▸ hun))
  intro h k hh hk hhr hkr hint hun hmh
  obtain ⟨i⟩ : Nonempty (ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨Complex.orthonormalBasisOneI.repr⟩
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, i z ∈ planeDisc := fun z hz =>
    mem_closedBall_zero_iff.2 ((i.norm_map z).trans_le (mem_closedBall_zero_iff.1 hz))
  let F : ℂ → M := fun z => if hz : i z ∈ planeDisc then h ⟨i z, hz⟩ else m
  have hF : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), F z = h ⟨i z, hball z hz⟩ := fun z hz =>
    dif_pos (hball z hz)
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 => h ⟨i z.1, hball z.1 z.2⟩ :=
    hh.continuous.comp ((i.continuous.comp continuous_subtype_val).subtype_mk _)
  have hd : IsDiscMap F := ⟨continuousOn_iff_continuous_domRestrict.2
    (hc.congr fun z => (hF z.1 z.2).symm),
    fun a ha b hb hab => by
      rw [hF a ha, hF b hb] at hab
      exact i.injective (congrArg Subtype.val (hh.injective hab))⟩
  have hsur : ∀ p : planeDisc, ∃ z ∈ closedBall (0 : ℂ) 1, ‖z‖ = ‖p.1‖ ∧ F z = h p := fun p =>
    have hz : i.symm p.1 ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 ((i.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 p.2))
    ⟨_, hz, i.symm.norm_map _, (hF _ hz).trans (by simp)⟩
  have hrim : F '' sphere 0 1 = range γ := by
    rw [← hhr]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨i z, hball z (sphere_subset_closedBall hz)⟩,
        (i.norm_map z).trans (mem_sphere_zero_iff_norm.1 hz),
        (hF z (sphere_subset_closedBall hz)).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨z, -, hzn, hzp⟩ := hsur p
      exact ⟨z, mem_sphere_zero_iff_norm.2 (hzn.trans hp), hzp⟩
  have himg : F '' closedBall 0 1 = range h := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (hF z hz).symm⟩
    · rintro _ ⟨p, rfl⟩
      obtain ⟨z, hz, -, hzp⟩ := hsur p
      exact ⟨z, hz, hzp⟩
  refine ⟨F, (range k)ᶜ, hd, hrim, himg ▸ hun ▸ subset_union_left,
    (isCompact_range hk.continuous).isClosed.isOpen_compl, ?_,
    fun hmk => hmγ (hint ⟨hmh, hmk⟩)⟩
  ext y
  constructor
  · rintro ⟨hyZ, hyk⟩
    have hy : y ∈ range h := (hun.ge hyZ).resolve_right hyk
    obtain ⟨z, hz, rfl⟩ := himg.ge hy
    refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 => hyk ?_), rfl⟩
    exact image_subset_range _ _ (hkr.ge (hrim.le ⟨z, mem_sphere_zero_iff_norm.2 h1, rfl⟩))
  · rintro ⟨z, hz, rfl⟩
    have hzh : F z ∈ range h := himg.le (mem_image_of_mem F (ball_subset_closedBall hz))
    refine ⟨hun ▸ Or.inl hzh, fun hzk => ?_⟩
    obtain ⟨w, hw, hwz⟩ := hrim.ge (hint ⟨hzh, hzk⟩)
    rw [hd.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)

omit [SigmaCompactSpace N] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Capped edges of one edge compare away from the centres that are no longer filled. -/
private theorem IsCappedEdge.exists_compare {ι ι' : N → M} {P P' : Piece N} {Q Q' : Piece M}
    {ψ ψ' : N → M} {p : P.filledCircles × Bool → M} {p' : P'.filledCircles × Bool → M}
    (hψ : IsCappedEdge ι P Q ψ p) (hψ' : IsCappedEdge ι' P' Q' ψ' p')
    (hE : P'.edge = P.edge) (hs : P'.sign = P.sign) (hF : P'.filled ⊆ P.filled) {Z : Set M}
    (hZ : Z ⊆ Q.edge) (hc : ∀ q, p q ∈ Z → (q.1 : Set N) ∈ P'.filledCircles) :
    ∃ Φ : M → M, ContinuousOn Φ Z ∧ InjOn Φ Z ∧ MapsTo Φ Z Q'.edge ∧
      ∀ w ∈ P.edge \ P.filled, Φ (ψ w) = ψ' w := by
  classical
  have : Nonempty N := ⟨P.isConnected.nonempty.some⟩
  have := P.finite_filledCircles.to_subtype
  have hsub : P.edge \ P.filled ⊆ P'.edge \ P'.filled := fun w hw =>
    ⟨hE.ge hw.1, fun h => hw.2 (hF h)⟩
  set inv := invFunOn ψ (P.edge \ P.filled)
  let Φ : M → M := fun m => if hm : ∃ q, p q = m ∧ (q.1 : Set N) ∈ P'.filledCircles then
    p' (⟨_, hm.choose_spec.2⟩, hm.choose.2) else ψ' (inv m)
  have hΦψ : ∀ w ∈ P.edge \ P.filled, Φ (ψ w) = ψ' w := fun w hw => by
    simp only [Φ, inv]
    rw [dif_neg fun ⟨q, hq, _⟩ => hψ.apply_ne hw q hq.symm, hψ.injOn.leftInvOn_invFunOn hw]
  have hΦp : ∀ q (hq : (q.1 : Set N) ∈ P'.filledCircles), Φ (p q) = p' (⟨q.1, hq⟩, q.2) :=
    fun q hq => by
      have hm : ∃ q', p q' = p q ∧ (q'.1 : Set N) ∈ P'.filledCircles := ⟨q, rfl, hq⟩
      have he := hψ.injective hm.choose_spec.1
      simp only [Φ]
      rw [dif_pos hm]
      congr 1
      exact Prod.ext (Subtype.ext (congrArg (fun r => (r.1 : Set N)) he :)) (congrArg Prod.snd he :)
  have hcases : ∀ m ∈ Z, (∃ q, p q = m) ∨ ∃ w ∈ P.edge \ P.filled, ψ w = m := fun m hm => by
    by_cases h : m ∈ range p
    · exact Or.inl h
    · exact Or.inr (hψ.image_eq.ge ⟨hZ hm, h⟩)
  refine ⟨Φ, fun m hm => ?_, ?_, fun m hm => ?_, hΦψ⟩
  · rcases hcases m hm with ⟨q, rfl⟩ | ⟨w, hw, rfl⟩
    · have hq := hc q hm
      rw [ContinuousWithinAt, hΦp q hq]
      refine (nhds_basis_opens _).tendsto_right_iff.2 fun V ⟨hqV, hV⟩ => ?_
      obtain ⟨W, hW, hqW, hWV⟩ := hψ'.tendsto _ V hV hqV
      obtain ⟨U, hU, hqU, hUW⟩ := hψ.exists_nhds_centre q hW hqW
      have hothers : IsOpen (range p \ {p q})ᶜ :=
        ((finite_range p).subset sdiff_subset).isClosed.isOpen_compl
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hU.inter hothers).mem_nhds
        ⟨hqU, fun h => h.2 rfl⟩), self_mem_nhdsWithin] with m hmU hmZ
      rcases hcases m hmZ with ⟨r, rfl⟩ | ⟨w, hw, rfl⟩
      · obtain rfl : r = q := hψ.injective (by_contra fun h => hmU.2 ⟨mem_range_self r, h⟩)
        rw [hΦp r hq]
        exact hqV
      · rw [hΦψ w hw]
        obtain ⟨hwW, hws⟩ := hUW w hw hmU.1
        exact hWV w ⟨hwW, hsub hw⟩ (by rw [hs]; exact hws)
    · have hopen : IsOpen (range p)ᶜ := (finite_range p).isClosed.isOpen_compl
      have hw' : ψ w ∉ range p := (hψ.image_eq.le (mem_image_of_mem ψ hw)).2
      have hci : ContinuousWithinAt (ψ' ∘ inv) (Z \ range p) (ψ w) :=
        ((hψ'.continuousOn.mono hsub).comp (hψ.continuousOn_invFunOn.mono
          fun m hm => ⟨hZ hm.1, hm.2⟩) fun m hm =>
            invFunOn_mem (hψ.image_eq.ge ⟨hZ hm.1, hm.2⟩)) _ ⟨hm, hw'⟩
      refine (hci.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
        ((hΦψ w hw).trans (congrArg ψ' (hψ.injOn.leftInvOn_invFunOn hw).symm))
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hw'))
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hw')] with m hm
        exact dif_neg fun ⟨q, hq, _⟩ => hm ⟨q, hq⟩
  · intro a ha b hb he
    rcases hcases a ha with ⟨q, rfl⟩ | ⟨w, hw, rfl⟩ <;>
      rcases hcases b hb with ⟨r, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [hΦp q (hc q ha), hΦp r (hc r hb)] at he
      have he' := Prod.ext_iff.1 (hψ'.injective he)
      exact congrArg p (Prod.ext (Subtype.ext (congrArg Subtype.val he'.1 :)) he'.2)
    · rw [hΦp q (hc q ha), hΦψ v hv] at he
      exact absurd he.symm (hψ'.apply_ne (hsub hv) _)
    · rw [hΦψ w hw, hΦp r (hc r hb)] at he
      exact absurd he (hψ'.apply_ne (hsub hw) _)
    · rw [hΦψ w hw, hΦψ v hv] at he
      exact congrArg ψ (hψ'.injOn (hsub hw) (hsub hv) he)
  · rcases hcases m hm with ⟨q, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [hΦp q (hc q hm)]
      exact hψ'.centre_mem _
    · rw [hΦψ w hw]
      exact (hψ'.image_eq.le (mem_image_of_mem ψ' (hsub hw))).1

variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- At the base of the recursion, on a filling whose demotions have taut fillings, either the
filling is taut, or the piece is polar with several ordinary sutures and its edge off the filled
sutures is planar. -/
theorem IsFilling.isTaut_or_isPolar (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) (hne : P.filled.Nonempty) (hc : ¬ HasClassOffFilled P)
    (hQ : IsFilling ι γ P Q) (hI : Q.HasClassOutside)
    (h : ∀ P', IsDemotion P P' → ∃ Q' : Piece M, IsFilling ι γ P' Q' ∧ Q'.IsTaut) :
    Q.IsTaut ∨ (IsPolar P ∧ ¬ IsPreconnected (P.sutures \ P.filled) ∧
      ∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Nonempty (↥(P.edge \ P.filled) ≃ₜ
          ↥((F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ))) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hN := isOrientableManifold_of_manifoldOrientation o
  have hb := hI.spheresBoundBalls hM
  have : Nonempty N := ⟨P.isConnected.nonempty.some⟩
  obtain ⟨e⟩ := hQ.nonempty_edge_homeomorph_sphere o hne hc hb
  obtain ⟨ψ, p, hψ⟩ := hQ.exists_isCappedEdge
  have := P.finite_filledCircles.to_subtype
  -- the centres have both signs, so there is a suture
  have hsut : Q.sutures.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨A, -⟩ := Piece.exists_mem_filledCircle hx
    have hEc : IsPreconnected Q.edge := by
      have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        Subtype.preconnectedSpace (isPreconnected_sphere
          (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
      have : PreconnectedSpace Q.edge := e.symm.surjective.denseRange.preconnectedSpace
        e.symm.continuous
      exact isPreconnected_iff_preconnectedSpace.2 this
    have hneg : Q.sign (p (A, false)) ≤ 0 :=
      not_lt.1 fun h0 => Bool.false_ne_true ((hψ.sign_centre (A, false)).1.1 h0)
    obtain ⟨m, hm, hm0⟩ := (hEc.image _ Q.continuous_sign.continuousOn).Icc_subset
      (mem_image_of_mem _ (hψ.centre_mem (A, false))) (mem_image_of_mem _ (hψ.centre_mem (A, true)))
      ⟨hneg, ((hψ.sign_centre (A, true)).1.2 rfl).le⟩
    exact ⟨m, hm, hm0⟩
  by_cases hj : IsPreconnected (P.sutures \ P.filled)
  · refine Or.inl (Piece.isTaut_of_isConnected_sutures hN hb e ⟨hsut, ?_⟩)
    rw [← hψ.image_sutures]
    exact hj.image ψ (hψ.continuousOn.mono fun w hw => ⟨hw.1.1, hw.2⟩)
  refine Or.inr ⟨fun x hx y hy z hz => ?_, hj, hψ.exists_homeomorph_compl_finite e⟩
  by_contra hzK
  set C := connectedComponentIn P.sutures x
  set K := connectedComponentIn (P.edge \ (P.filled ∪ C)) y
  have hCs : C ⊆ P.sutures := connectedComponentIn_subset _ _
  have hCF : ∀ w ∈ C, w ∉ P.filled := fun w hw hwF => hx.2 (P.filled_components w hwF
    ((connectedComponentIn_eq hw).le (mem_connectedComponentIn hx.1)))
  have hCE : C ⊆ P.edge \ P.filled := fun w hw => ⟨(hCs hw).1, hCF w hw⟩
  have hyE : y ∈ P.edge \ P.filled := ⟨hy.1, fun hF => hy.2 (Or.inl hF)⟩
  -- the disc on the side of the point
  obtain ⟨c⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx.1
  let g : Circle → M := fun t => ψ (c.symm t)
  have hgr : range g = ψ '' C := by
    rw [show g = ψ ∘ Subtype.val ∘ c.symm from rfl, range_comp, range_comp,
      c.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  obtain ⟨D, O, hD, hDr, hDE, hO, hOD, hyO⟩ := exists_disc_about e (γ := g)
    (hψ.continuousOn.comp_continuous (continuous_subtype_val.comp c.symm.continuous)
      fun t => hCE (c.symm t).2)
    (fun a b hab => c.symm.injective (Subtype.ext
      (hψ.injOn (hCE (c.symm a).2) (hCE (c.symm b).2) hab)))
    (hgr ▸ fun m ⟨w, hw, he⟩ => he ▸ (hψ.image_eq.le (mem_image_of_mem ψ (hCE hw))).1)
    (hψ.image_eq.le (mem_image_of_mem ψ hyE)).1
    (hgr ▸ fun ⟨w, hw, he⟩ => hy.2 (Or.inr (hψ.injOn (hCE hw) hyE he ▸ hw)))
  rw [hgr] at hDr
  -- the points off the filled sutures inside the disc are in the component
  have hK : ∀ w ∈ P.edge \ P.filled, ψ w ∈ O → w ∈ K := by
    intro w hw hwO
    set B := ball (0 : ℂ) 1 ∩ D ⁻¹' range p
    have hB : B.Finite := Finite.of_finite_image
      ((finite_range p).subset (image_subset_iff.2 inter_subset_right))
      (hD.injOn.mono (inter_subset_left.trans ball_subset_closedBall))
    have hS : IsPreconnected (invFunOn ψ (P.edge \ P.filled) '' (D '' (ball 0 1 \ B))) := by
      refine ((isPreconnected_diff_finite (E := ℂ)
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) isOpen_ball isPreconnected_ball
        hB).image _ (hD.continuousOn.mono (sdiff_subset.trans ball_subset_closedBall))).image _
          (hψ.continuousOn_invFunOn.mono ?_)
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hDE (mem_image_of_mem D (ball_subset_closedBall hv.1)), fun h => hv.2 ⟨hv.1, h⟩⟩
    have hmem : ∀ {v}, v ∈ P.edge \ P.filled → ψ v ∈ O →
        v ∈ invFunOn ψ (P.edge \ P.filled) '' (D '' (ball 0 1 \ B)) := fun {v} hv hvO => by
      obtain ⟨u, hu, hue⟩ := hOD.le ⟨(hψ.image_eq.le (mem_image_of_mem ψ hv)).1, hvO⟩
      refine ⟨ψ v, ⟨u, ⟨hu, fun hB => ?_⟩, hue⟩, hψ.injOn.leftInvOn_invFunOn hv⟩
      exact (hψ.image_eq.le (mem_image_of_mem ψ hv)).2 (hue ▸ hB.2)
    refine hS.subset_connectedComponentIn (hmem hyE hyO) ?_ (hmem hw hwO)
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨v, hv, hve⟩ := hψ.image_eq.ge
      ⟨hDE (mem_image_of_mem D (ball_subset_closedBall hu.1)), fun h => hu.2 ⟨hu.1, h⟩⟩
    rw [← hve, hψ.injOn.leftInvOn_invFunOn hv]
    refine ⟨hv.1, fun h => h.elim hv.2 fun hvC => ?_⟩
    obtain ⟨s, hs, hse⟩ := hDr.ge (mem_image_of_mem ψ hvC)
    rw [hve] at hse
    rw [hD.injOn (sphere_subset_closedBall hs) (ball_subset_closedBall hu.1) hse] at hs
    exact (mem_ball_zero_iff.1 hu.1).ne (mem_sphere_zero_iff_norm.1 hs)
  -- so the centres of the far filled suture are outside it
  set A : P.filledCircles := ⟨_, mem_image_of_mem _ hz⟩
  have hA : ∀ q, p q ∈ D '' closedBall 0 1 → (q.1 : Set N) ≠ A := by
    rintro ⟨q, σ⟩ ⟨u, hu, hue⟩ hqA
    obtain rfl : q = A := Subtype.ext hqA
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with hu1 | hu1
    · refine hzK (mem_closure_iff.2 fun U hU hzU => ?_)
      obtain ⟨W, hW, hAW, hWO⟩ := hψ.tendsto (A, σ) O hO
        (hOD.ge ⟨u, mem_ball_zero_iff.2 hu1, hue⟩).2
      obtain ⟨U', hU', S, hSE, -, hSpos, -, hScl⟩ := P.exists_nhds_isPreconnected_part
        (a := Piece.sideSign σ) (by cases σ <;> simp [Piece.sideSign]) (P.filled_subset hz)
      have hzS := hScl z (mem_of_mem_nhds hU') (P.filled_subset hz).1
        (by rw [(P.filled_subset hz).2, mul_zero])
      obtain ⟨w, ⟨hwU, hwW⟩, hwS⟩ := mem_closure_iff.1 hzS _ (hU.inter hW)
        ⟨hzU, hAW (mem_connectedComponentIn hz)⟩
      have hws := hSpos w hwS
      have hwE : w ∈ P.edge \ P.filled := ⟨hSE hwS, fun hwF => by
        rw [(P.filled_subset hwF).2, mul_zero] at hws
        exact hws.false⟩
      exact ⟨w, hwU, hK w hwE (hWO w ⟨hwW, hwE⟩ (by
        cases σ <;> simp [Piece.sideSign] at hws ⊢ <;> linarith))⟩
    · obtain ⟨w, hw, hwe⟩ := hDr.le ⟨u, mem_sphere_zero_iff_norm.2 hu1, rfl⟩
      exact hψ.apply_ne (hCE hw) (A, σ) (hwe.trans hue)
  -- the demotion of that suture
  let P' : Piece N := { P with
    filled := P.filled \ A
    filled_subset := sdiff_subset.trans P.filled_subset
    filled_components := fun w hw v hv => ⟨P.filled_components w hw.1 hv, fun hvA => hw.2 (by
      have hw' : w ∈ connectedComponentIn P.sutures v :=
        (connectedComponentIn_eq hv).le (mem_connectedComponentIn (P.filled_subset hw.1))
      rw [← Piece.connectedComponentIn_filled (P.filled_components w hw.1 hv),
        ← connectedComponentIn_eq hvA] at hw'
      exact hw')⟩ }
  obtain ⟨Q', hQ', htaut⟩ := h P' ⟨rfl, rfl,
    sdiff_subset, fun hsub => (hsub hz).2 (mem_connectedComponentIn hz)⟩
  obtain ⟨ψ', p', hψ'⟩ := hQ'.exists_isCappedEdge
  obtain ⟨Φ, hΦc, hΦi, hΦE, hΦψ⟩ := hψ.exists_compare hψ' rfl rfl sdiff_subset hDE fun q hq => by
    obtain ⟨r, hr, hre⟩ := q.1.2
    have hrA : r ∉ (A : Set N) := fun h => hA q hq (hre.symm.trans (connectedComponentIn_eq h).symm)
    refine ⟨r, ⟨hr, hrA⟩, ?_⟩
    rw [Piece.connectedComponentIn_filled (P := P') ⟨hr, hrA⟩, ← hre,
      Piece.connectedComponentIn_filled hr]
    rfl
  have hd : IsDiscMap (Φ ∘ D) := ⟨hΦc.comp hD.continuousOn (mapsTo_image D _),
    hΦi.comp hD.injOn (mapsTo_image D _)⟩
  have hxs : x ∈ P'.sutures \ P'.filled := ⟨hx.1, fun h => hx.2 h.1⟩
  have hback : ∀ {Y : Set M}, IsPreconnected Y → Y ⊆ Q'.sutures → ψ' x ∈ Y →
      invFunOn ψ' (P'.edge \ P'.filled) '' Y ⊆ C := fun {Y} hY hYs hxY => by
    refine IsPreconnected.subset_connectedComponentIn (hY.image _ (hψ'.continuousOn_invFunOn.mono
      fun m hm => ?_)) ⟨_, hxY, hψ'.injOn.leftInvOn_invFunOn ⟨hxs.1.1, hxs.2⟩⟩ ?_
    · exact ⟨(hYs hm).1, by rintro ⟨q, rfl⟩; exact (hψ'.sign_centre q).2 (hYs hm).2⟩
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hψ'.image_sutures.ge (hYs hm)
      rw [hψ'.injOn.leftInvOn_invFunOn ⟨hv.1.1, hv.2⟩]
      exact hv.1
  have hxQ : ψ' x ∈ Q'.sutures := hψ'.image_sutures.le (mem_image_of_mem ψ' hxs)
  obtain ⟨hconn, -, -⟩ := htaut.suture_of_disc hN hd
    (fun u hu => ⟨hΦE (mem_image_of_mem D hu), hQ'.filled ▸ notMem_empty _⟩) hxQ (fun m hm => by
      obtain ⟨v, hv, rfl⟩ := hψ'.image_sutures.ge (connectedComponentIn_subset _ _ hm)
      have hvC : v ∈ C := hback isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn hxQ)
        ⟨_, hm, hψ'.injOn.leftInvOn_invFunOn ⟨hv.1.1, hv.2⟩⟩
      obtain ⟨u, hu, hue⟩ := hDr.ge (mem_image_of_mem ψ hvC)
      exact ⟨u, sphere_subset_closedBall hu, by rw [comp_apply, hue, hΦψ v (hCE hvC)]⟩)
  have hzs : z ∈ P'.sutures \ P'.filled :=
    ⟨P.filled_subset hz, fun h => h.2 (mem_connectedComponentIn hz)⟩
  exact hCF z (hback hconn.isPreconnected subset_rfl hxQ
    ⟨_, hψ'.image_sutures.le (mem_image_of_mem ψ' hzs),
      hψ'.injOn.leftInvOn_invFunOn ⟨hzs.1.1, hzs.2⟩⟩) hz

end Canon.Sutured

end
