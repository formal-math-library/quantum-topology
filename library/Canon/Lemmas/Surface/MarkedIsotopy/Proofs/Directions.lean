/-
Isotopies of closed surfaces that keep marked points and directions at them, from homotopies.
-/
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.NearBulk
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Rays
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Tracks
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Homotopy

/-!
# Marked points with directions on closed surfaces

A diffeomorphism of a closed surface which keeps finitely many marked points, each with a tangent
direction, is smoothly isotopic to the identity through such diffeomorphisms if it is the end of a
smooth homotopy from the identity through maps which keep the marked points with their directions
and the complement of the marked points.

## Main definitions

* `Surface.KeepsDirections P v φ`: the map `φ` fixes the points of `P` and the directions at them.

## Main results

* `Surface.exists_isotopy_keeping_directions`.
-/

open Set Function Filter Topology Manifold
open StableMappingClass.EarleEells StatementNotions.OpenModuli
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]

/-- The map `φ` fixes the points of `P`, and its differential at a point `p` of `P` keeps the
direction of the vector `v p`. -/
def KeepsDirections (P : Set N) (v : N → EuclideanSpace ℝ (Fin 2)) (φ : N → N) : Prop :=
  ∀ p ∈ P, φ p = p ∧
    ∃ c > (0 : ℝ), (mfderiv (𝓡 2) (𝓡 2) φ p (v p) : EuclideanSpace ℝ (Fin 2)) = c • v p

/-- A map which is the identity near the points keeps the directions there. -/
theorem keepsDirections_of_eventuallyEq_id {P : Set N} {v : N → EuclideanSpace ℝ (Fin 2)}
    {φ : N → N} (h : ∀ p ∈ P, ∀ᶠ x in 𝓝 p, φ x = x) : KeepsDirections P v φ := fun p hp => by
  refine ⟨(h p hp).self_of_nhds, 1, one_pos, ?_⟩
  have h1 : φ =ᶠ[𝓝 p] id := h p hp
  have h2 : (mfderiv (𝓡 2) (𝓡 2) φ p : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡 2) id p := h1.mfderiv_eq
  rw [one_smul]
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (v p))
    h2).trans (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (v p))
      (mfderiv_id (I := 𝓡 2) (x := p)))

/-- The inverse of a diffeomorphism that keeps directions keeps them. -/
theorem KeepsDirections.symm {P : Set N} {v : N → EuclideanSpace ℝ (Fin 2)}
    {φ : N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N} (h : KeepsDirections P v φ) : KeepsDirections P v φ.symm :=
  fun p hp => ⟨φ.injective ((φ.apply_symm_apply p).trans (h p hp).1.symm),
    Manifold.exists_mfderiv_symm_eq_smul φ (h p hp).1 (h p hp).2⟩

/-- Diffeomorphisms that keep directions, one after the other, keep them. -/
theorem KeepsDirections.trans {P : Set N} {v : N → EuclideanSpace ℝ (Fin 2)}
    {φ ψ : N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N} (h : KeepsDirections P v φ) (h' : KeepsDirections P v ψ) :
    KeepsDirections P v (φ.trans ψ) :=
  fun p hp => ⟨(congrArg ψ (h p hp).1).trans (h' p hp).1,
    Manifold.exists_mfderiv_trans_eq_smul φ ψ (h p hp).1 (h p hp).2 (h' p hp).2⟩

variable [IsManifold (𝓡 2) ∞ N]

/-- The differential of an orientation preserving diffeomorphism at a fixed point keeps the sign of
areas. -/
theorem area_mfderiv_pos {o : Manifold.Orientation (𝓡 2) N} {φ : N → N} {p : N}
    (ho : o.PreservesAt o φ p) (hp : φ p = p)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : L = (mfderiv (𝓡 2) (𝓡 2) φ p : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    {u w : EuclideanSpace ℝ (Fin 2)} (h : 0 < DefectTQFT.FRS.area u w) :
    0 < DefectTQFT.FRS.area (L u) (L w) := by
  obtain ⟨A, hA, hAo⟩ := ho
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have h0 : ∀ q, q = p → (o.toFun q : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) = o.toFun p := by
    rintro q rfl
    rfl
  have h1 : _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A'
      (o.toFun p) = o.toFun p :=
    ((Manifold.Orientation.reindex_finCongr_self A'.finrank_eq _).symm.trans hAo).trans
      (h0 _ hp)
  have h2 := (Orientation.map_eq_iff_det_pos _ A' (by simp)).1 h1
  have h3 : ∀ z, L z = A' z := fun z => by rw [hL]; exact (hA z).symm
  have h4 : DefectTQFT.FRS.area (L u) (L w) =
      LinearMap.det (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
        DefectTQFT.FRS.area u w := by
    have hd : ∀ z : EuclideanSpace ℝ (Fin 2),
        z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := fun z => by
      ext i
      fin_cases i <;> simp
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two,
      h3, h3]
    conv_lhs => rw [hd u, hd w]
    simp only [DefectTQFT.FRS.area, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, LinearEquiv.coe_coe]
    ring
  rw [h4]
  exact mul_pos h2 h

variable [T2Space N]

/-- **An isotopy which ends, near marked points, at a given diffeomorphism.** -/
theorem exists_isotopy_eq_near_points (o : Manifold.Orientation (𝓡 2) N) {P : Set N}
    (hP : P.Finite) {v : N → EuclideanSpace ℝ (Fin 2)} (hv : ∀ p ∈ P, v p ≠ 0)
    {φ : N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N} (ho : o.Preserves o φ) (hφ : KeepsDirections P v φ) :
    ∃ ψ : ℝ → N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × N => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡 2) N ∞ ∧ (∀ t, KeepsDirections P v (ψ t)) ∧
      ∀ p ∈ P, ∀ᶠ x in 𝓝 p, ψ 1 x = φ x := by
  suffices h : ∀ Q ⊆ P, ∃ ψ : ℝ → N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × N => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡 2) N ∞ ∧ (∀ t, KeepsDirections P v (ψ t)) ∧
      ∀ p ∈ Q, ∀ᶠ x in 𝓝 p, ψ 1 x = φ x from h P Subset.rfl
  intro Q hQ
  induction Q, hP.subset hQ using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl (𝓡 2) N ∞, contMDiff_snd, rfl,
      fun _ => keepsDirections_of_eventuallyEq_id fun _ _ => Eventually.of_forall fun _ => rfl,
      fun p hp => hp.elim⟩
  | @insert a Q ha hfin ih =>
    obtain ⟨ψ, hψ, h0, hk, h1⟩ := ih ((subset_insert a Q).trans hQ)
    have haP : a ∈ P := hQ (mem_insert a Q)
    -- the rest of the diffeomorphism
    let φ' : N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N := φ.trans (ψ 1).symm
    have hφ' : KeepsDirections P v φ' := hφ.trans (hk 1).symm
    have ho' : o.Preserves o φ' := ho.diffeomorph_trans
      (o.preserves_of_diffeomorph_family ψ hψ h0 1).diffeomorph_symm
    obtain ⟨ha', c, hc, hcv⟩ := hφ' a haP
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) φ' a
    have hU : IsOpen (P \ {a})ᶜ := (hP.subset sdiff_subset).isClosed.isOpen_compl
    obtain ⟨χ, hχ, hχ0, hχU, hχ1, hχf, hχd⟩ := Manifold.exists_isotopy_eq_near φ'
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)) ha' (L := L)
      (φ'.mdifferentiable (by simp) a).hasMFDerivAt
      (fun s hs => DefectTQFT.FRS.bijective_segment_of_direction (hv a haP) hc hcv
        (fun u hu => area_mfderiv_pos (ho' a) ha' rfl hu) hs) hU (fun h => h.2 rfl)
    have hχk : ∀ t, KeepsDirections P v (χ t) := fun t p hp => by
      by_cases hpa : p = a
      · subst hpa
        obtain ⟨r, hr, hd⟩ := hχd t
        refine ⟨hχf.self_of_nhds ha' t, (1 - r) + r * c, ?_, ?_⟩
        · rcases hr.1.eq_or_lt with h | h
          · rw [← h]
            norm_num
          · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hr.2) (mul_pos h hc)
        · rw [hd.mfderiv, add_smul, mul_smul]
          exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (1 - r) • v p + r • u) hcv
      · exact keepsDirections_of_eventuallyEq_id (P := {p}) (fun q hq => by
          rw [mem_singleton_iff.1 hq]
          exact (hχU p fun h => h ⟨hp, hpa⟩).mono fun y hy => hy t) p rfl
    refine ⟨fun t => (χ t).trans (ψ t), hψ.comp (contMDiff_fst.prodMk hχ), ?_,
      fun t => (hχk t).trans (hk t), fun p hp => ?_⟩
    · show (χ 0).trans (ψ 0) = _
      rw [h0, hχ0]
      rfl
    · rcases mem_insert_iff.1 hp with rfl | hp
      · filter_upwards [hχ1] with x hx
        exact (congrArg (ψ 1) hx).trans ((ψ 1).apply_symm_apply (φ x))
      · filter_upwards [hχU p fun h => h ⟨hQ (mem_insert_of_mem a hp), fun h => ha (h ▸ hp)⟩,
          h1 p hp] with x hx h1
        exact (congrArg (ψ 1) (hx 1)).trans h1

variable [CompactSpace N]

/-- **Closed surfaces.** A diffeomorphism of a closed surface is smoothly isotopic to the identity,
by an isotopy that rests near finitely many points, if it is the identity near them and a homotopy
leads to it from the identity that keeps the complement of these points and moves points near them
along contractible tracks. -/
theorem exists_isotopy_of_homotopy (o : Manifold.Orientation (𝓡 2) N) {P : Set N} (hP : P.Finite)
    {φ : N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N} (hφ : ∀ p ∈ P, ∀ᶠ x in 𝓝 p, φ x = x) {F : unitInterval × N → N}
    (hF : Continuous F) (h0 : ∀ x, F (0, x) = x) (h1 : ∀ x, F (1, x) = φ x)
    (hFP : ∀ t, ∀ x ∉ P, F (t, x) ∉ P)
    (htrack : ∀ p ∈ P, ∃ᶠ x in 𝓝[≠] p, ∃ G : C(unitInterval × unitInterval, N),
      (∀ t, G (0, t) = F (t, x)) ∧
      (∀ t, G (1, t) = x) ∧ (∀ s, G (s, 0) = x ∧ G (s, 1) = x) ∧ ∀ w, G w ∉ P) :
    ∃ Ψ : ℝ → N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × N => Ψ z.1 z.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ x, Ψ 1 x = φ x) ∧ ∀ p ∈ P, ∀ᶠ x in 𝓝 p, ∀ t, Ψ t x = x := by
  let e : N ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ OverHalfSpace 2 N := OverHalfSpace.diffeomorph 2 N ∞
  have : CompactSpace (OverHalfSpace 2 N) := e.toHomeomorph.compactSpace
  have : T2Space (OverHalfSpace 2 N) := e.toHomeomorph.t2Space
  have he : ∀ {s : OverHalfSpace 2 N}, s ∈ e '' P ↔ e.symm s ∈ P := fun {s} =>
    ⟨by rintro ⟨p, hp, rfl⟩; rwa [e.symm_apply_apply], fun h => ⟨_, h, e.apply_symm_apply s⟩⟩
  obtain ⟨U, hU, hPU, M, hM0, hM1, hMU⟩ := exists_mem_isotopyGroup_of_homotopy
    (o.comap e.symm (e.symm.contMDiff.of_le (by simp)) fun z =>
      (e.symm.mfderivToContinuousLinearEquiv (by simp) z).bijective) (hP.image e)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (φ := (e.symm.trans φ).trans e)
    (forall_mem_image.2 fun p hp => by
      have h2 : Tendsto e.symm (𝓝 (e p)) (𝓝 p) :=
        e.symm.continuous.tendsto' _ _ (e.symm_apply_apply p)
      filter_upwards [h2.eventually (hφ p hp)] with x hx
      exact (congrArg e hx).trans (e.apply_symm_apply x))
    (F := fun w => e (F (w.1, e.symm w.2)))
    (e.continuous.comp (hF.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))))
    (fun x => (congrArg e (h0 _)).trans (e.apply_symm_apply x))
    (fun x => congrArg e (h1 _))
    (fun t x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim)
    (fun t x hx => by
      rw [he, e.symm_apply_apply]
      exact hFP t _ fun h => hx (he.2 h))
    (forall_mem_image.2 fun p hp => by
      have h2 : Tendsto e (𝓝[≠] p) (𝓝[≠] (e p)) := (e.toHomeomorph.map_punctured_nhds_eq p).le
      refine h2.frequently ((htrack p hp).mono ?_)
      rintro x ⟨G, hG0, hG1, hGe, hGP⟩
      refine ⟨⟨fun w => e (G w), e.continuous.comp G.continuous⟩, fun t => ?_,
        fun t => congrArg e (hG1 t), fun s => ⟨congrArg e (hGe s).1, congrArg e (hGe s).2⟩,
        fun w h => hGP w ?_⟩
      · show e (G (0, t)) = e (F (t, e.symm (e x)))
        rw [hG0, e.symm_apply_apply]
      · have h3 := he.1 h
        exact (e.symm_apply_apply (G w)) ▸ h3)
  refine ⟨fun t => (e.trans (member M t)).trans e.symm, ?_, fun x => ?_, fun x => ?_,
    fun p hp => ?_⟩
  · exact e.symm.contMDiff.comp (M.contMDiff_toFun.comp
      (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)))
  · exact (congrArg e.symm (hM0 (e x))).trans (e.symm_apply_apply x)
  · refine (congrArg e.symm (hM1 (e x))).trans ?_
    show e.symm (e (φ (e.symm (e x)))) = φ x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  · filter_upwards [e.continuous.continuousAt.eventually_mem
      (hU.mem_nhds (hPU (mem_image_of_mem e hp)))] with x hx t
    exact (congrArg e.symm (hMU t (e x) (Or.inl hx))).trans (e.symm_apply_apply x)

/-- **From homotopies to isotopies, with marked points and directions.** -/
theorem exists_isotopy_keeping_directions (o : Manifold.Orientation (𝓡 2) N) {P : Set N}
    (hP : P.Finite) {v : N → EuclideanSpace ℝ (Fin 2)} (hv : ∀ p ∈ P, v p ≠ 0)
    {φ : N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N} (ho : o.Preserves o φ) {F : ℝ × N → N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F) (h0 : ∀ x, F (0, x) = x)
    (h1 : ∀ x, F (1, x) = φ x) (hFP : ∀ t, ∀ x ∉ P, F (t, x) ∉ P)
    (hk : ∀ t, KeepsDirections P v fun x => F (t, x)) :
    ∃ Ψ : ℝ → N ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × N => Ψ z.1 z.2) ∧
      Ψ 0 = Diffeomorph.refl (𝓡 2) N ∞ ∧ Ψ 1 = φ ∧ ∀ t, KeepsDirections P v (Ψ t) := by
  have hφ : KeepsDirections P v φ := by
    rw [show (φ : N → N) = fun x => F (1, x) from funext fun x => (h1 x).symm]
    exact hk 1
  obtain ⟨ψ, hψ, hψ0, hψk, hψ1⟩ := exists_isotopy_eq_near_points o hP hv ho hφ
  -- the homotopy with the germs at the marked points taken off
  let G : ℝ × N → N := fun z => (ψ z.1).symm (F z)
  have hψs := Manifold.contMDiff_symm_family hψ fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ G := hψs.comp (contMDiff_fst.prodMk hF)
  have hG0 : ∀ x, G (0, x) = x := fun x => by
    show (ψ 0).symm (F (0, x)) = x
    rw [h0, hψ0]
    rfl
  have hG1 : ∀ x, G (1, x) = (φ.trans (ψ 1).symm) x := fun x => congrArg (ψ 1).symm (h1 x)
  have hGP : ∀ t, ∀ x ∉ P, G (t, x) ∉ P := fun t x hx h => hFP t x hx (by
    have h2 : F (t, x) = ψ t (G (t, x)) := ((ψ t).apply_symm_apply _).symm
    rw [h2, (hψk t _ h).1]
    exact h)
  have hφ' : ∀ p ∈ P, ∀ᶠ x in 𝓝 p, (φ.trans (ψ 1).symm) x = x := fun p hp => by
    filter_upwards [hψ1 p hp] with x hx
    exact (congrArg (ψ 1).symm hx.symm).trans ((ψ 1).symm_apply_apply x)
  have hGk : ∀ t, ∀ p ∈ P, G (t, p) = p ∧ ∃ c > (0 : ℝ),
      (mfderiv (𝓡 2) (𝓡 2) (fun x => G (t, x)) p (v p) : EuclideanSpace ℝ (Fin 2)) = c • v p :=
    fun t p hp => by
      obtain ⟨h2, c, hc, h3⟩ := hk t p hp
      obtain ⟨h4, d, hd, h5⟩ := (hψk t).symm p hp
      refine ⟨(congrArg (ψ t).symm h2).trans h4, c * d, mul_pos hc hd, ?_⟩
      have h6 := mfderiv_comp_apply p (g := (ψ t).symm) (f := fun x => F (t, x))
        ((ψ t).symm.mdifferentiable (by simp) _)
        ((hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) p) (v p)
      have h7 : ∀ q, q = p → (mfderiv (𝓡 2) (𝓡 2) (ψ t).symm q : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) (ψ t).symm p := by
        rintro q rfl
        rfl
      refine h6.trans ((congrArg₂ (fun (L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) w => L w) (h7 _ h2) h3).trans ?_)
      exact ((mfderiv (𝓡 2) (𝓡 2) (ψ t).symm p).map_smul c (v p)).trans
        ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) => c • w) h5).trans (smul_smul c d (v p)))
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨP⟩ := exists_isotopy_of_homotopy o hP hφ'
    (F := fun w : unitInterval × N => G (w.1, w.2))
    (hG.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hG0 hG1 (fun t => hGP t) fun p hp => by
      have hU : (P \ {p})ᶜ ∈ 𝓝 p :=
        (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      refine (Manifold.frequently_contractible_track hG
        (BoundarylessManifold.isInteriorPoint (I := 𝓡 2)) (fun t => (hGk t p hp).1) hG0
        ((hφ' p hp).mono fun x hx => (hG1 x).trans hx) (hv p hp) (fun t _ => (hGk t p hp).2)
        hU).mono ?_
      rintro x ⟨Γ, h2, h3, h4, h5⟩
      exact ⟨Γ, h2, h3, h4, fun w h => (h5 w).1 ⟨h, (h5 w).2⟩⟩
  refine ⟨fun t => (Ψ t).trans (ψ t), hψ.comp (contMDiff_fst.prodMk hΨ),
    Diffeomorph.ext fun x => ?_, Diffeomorph.ext fun x => ?_, fun t => KeepsDirections.trans
      (keepsDirections_of_eventuallyEq_id fun p hp => (hΨP p hp).mono fun x hx => hx t) (hψk t)⟩
  · show ψ 0 (Ψ 0 x) = x
    rw [hΨ0, hψ0]
    rfl
  · exact (congrArg (ψ 1) (hΨ1 x)).trans ((ψ 1).apply_symm_apply (φ x))

end Surface
