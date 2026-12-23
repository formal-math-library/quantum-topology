/-
Two local coordinates at a marked point differ by an isotopy of the marked surface.
-/
import Canon.Bordism.MarkedMorphism
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.Bordism.PlanePolar
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Local coordinates at a marked point are isotopic

Two germs at the origin of local coordinates at a marked point which preserve the orientation and
send the first axis to the marked ray differ by a germ of the plane whose differential at the
origin is triangular with positive diagonal.  Linear interpolation joins it to the identity
through such germs, and isotopy extension makes this an isotopy of the marked surface supported
near the point.

## Main results

* `FarTopology.ConformalBlocks.exists_isotopic_germ`.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Module Set Filter Function
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- A linear automorphism of the plane with positive determinant which keeps the ray of the first
axis keeps it along the segment from the identity, through automorphisms. -/
theorem exists_pos_segment (K : E₂ ≃ₗ[ℝ] E₂) (hdet : 0 < LinearMap.det (K : E₂ →ₗ[ℝ] E₂))
    (hray : Module.Ray.map K (planeRay 0) = planeRay 0) :
    ∃ a : ℝ, 0 < a ∧ K (polar 1 0) = a • polar 1 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective fun v : E₂ => (1 - t) • v + t • K v := by
  rw [planeRay, Module.Ray.map_apply, ray_eq_iff] at hray
  obtain ⟨a, ha, hKa⟩ :=
    hray.exists_pos_right (K.map_ne_zero_iff.2 (polar_one_ne_zero 0)) (polar_one_ne_zero 0)
  set b : E₂ := !₂[0, 1]
  have hsplit : ∀ v : E₂, v = v 0 • polar 1 0 + v 1 • b := fun v => by
    ext i
    fin_cases i <;> simp [polar, b]
  have hKv : ∀ v : E₂, K v 0 = a * v 0 + v 1 * K b 0 ∧ K v 1 = v 1 * K b 1 := fun v => by
    have e := congrArg K (hsplit v)
    rw [map_add, map_smul, map_smul, hKa] at e
    have hp0 : polar 1 0 0 = 1 ∧ polar 1 0 1 = 0 := by simp [polar]
    constructor <;>
      rw [e, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
    · rw [hp0.1]; ring
    · rw [hp0.2]; ring
  have hd : 0 < K b 1 := by
    have e : LinearMap.det (K : E₂ →ₗ[ℝ] E₂) = a * K b 1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      have hb0 : (EuclideanSpace.single 0 1 : E₂) = polar 1 0 := by
        ext i
        fin_cases i <;> simp [polar]
      have hb1 : (EuclideanSpace.single 1 1 : E₂) = b := by
        ext i
        fin_cases i <;> simp [b]
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, LinearEquiv.coe_coe, hb0, hb1, hKa]
      simp [polar]
    rw [e] at hdet
    exact pos_of_mul_pos_right hdet ha.le
  refine ⟨a, ha, hKa, fun t ht v w hvw => ?_⟩
  have hpos : ∀ x : ℝ, 0 < x → 0 < (1 - t) + t * x := fun x hx => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp
    · nlinarith [ht.2, mul_pos h hx]
  have h1 := congrArg (fun u : E₂ => u 1) hvw
  have h0 := congrArg (fun u : E₂ => u 0) hvw
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (hKv v).1, (hKv v).2, (hKv w).1,
    (hKv w).2] at h0 h1
  have e1 : v 1 = w 1 := mul_left_cancel₀ (hpos _ hd).ne' (by linarith)
  rw [e1] at h0
  have e0 : v 0 = w 0 := mul_left_cancel₀ (hpos _ ha).ne' (by linarith)
  rw [hsplit v, hsplit w, e0, e1]

/-- A supported family of the plane read through local coordinates is a smooth family of
diffeomorphisms of the surface. -/
theorem exists_implant_family {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E₂ M] [IsManifold (𝓡 2) ∞ M] {P : E₂ → M} {O : Set E₂} (hO : IsOpen O)
    (hloc : ∀ z ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P z) (hinj : InjOn P O)
    {Θ : ℝ → E₂ → E₂} (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun x : ℝ × M => ψ x.1 x.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡 2) M ∞ ∧ (∀ t, ∀ z ∈ O, ψ t (P z) = P (Θ t z)) ∧
      ∃ C, IsClosed C ∧ C ⊆ P '' O ∧ ∀ t, ∀ y ∉ C, ψ t y = y := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hsm : ∀ {F : ℝ → E₂ → E₂}, Manifold.IsSupportedFamily O F →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        fun x : ℝ × M => Manifold.implantOn P O (F x.1) x.2 := fun {F} hF => by
    obtain ⟨hF1, -, -, C, hC, hCO, hid⟩ := id hF
    exact Manifold.contMDiff_implantOn hO hloc hinj hC hCO hF1 hid fun t z hz => hF.mapsTo t hz
  have hcancel : ∀ {F F' : ℝ → E₂ → E₂}, Manifold.IsSupportedFamily O F →
      (∀ t z, F' t (F t z) = z) → ∀ t y,
        Manifold.implantOn P O (F' t) (Manifold.implantOn P O (F t) y) = y :=
    fun {F F'} hF h t y => by
      by_cases hy : y ∈ P '' O
      · obtain ⟨z, hz, rfl⟩ := hy
        rw [Manifold.implantOn_apply hinj _ hz, Manifold.implantOn_apply hinj _ (hF.mapsTo t hz), h]
      · rw [Manifold.implantOn_of_notMem _ hy, Manifold.implantOn_of_notMem _ hy]
  obtain ⟨-, h0, -, C, hC, hCO, hid⟩ := id hΘ
  refine ⟨fun t =>
    { toFun := Manifold.implantOn P O (Θ t)
      invFun := Manifold.implantOn P O (Θ' t)
      left_inv := hcancel hΘ (fun t z => (hinv t z).1) t
      right_inv := hcancel hΘ' (fun t z => (hinv t z).2) t
      contMDiff_toFun := (hsm hΘ).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hΘ').comp (contMDiff_const.prodMk contMDiff_id) },
    hsm hΘ, Diffeomorph.ext fun y => ?_, fun t z hz => Manifold.implantOn_apply hinj _ hz,
    P '' C, Manifold.isClosed_image_of_isLocalDiffeomorphAt hloc hC hCO, image_mono hCO,
    fun t y hy => Manifold.implantOn_of_notMem_image hinj (hid t) hy⟩
  exact Manifold.implantOn_of_notMem_image (C := ∅) hinj (fun z _ => h0 z) (by simp)

/-- **Local coordinates at a marked point are isotopic**: two smooth germs at the origin which
send the orientation of the plane to that of the surface and the first axis to the marked ray
differ by a diffeomorphism supported near the point and isotopic to the identity. -/
theorem exists_isotopic_germ {T : MarkedSurface} (x : T.points) {U : Set T.surface.carrier}
    (hU : IsOpen U) (hxU : (x : T.surface.carrier) ∈ U) {P₁ P₂ : E₂ → T.surface.carrier}
    {A₁ A₂ : E₂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (x : T.surface.carrier)}
    (hP₁ : ContMDiff (𝓡 2) (𝓡 2) ∞ P₁) (h₁0 : P₁ 0 = x)
    (hA₁ : ∀ v, A₁ v = mfderiv (𝓡 2) (𝓡 2) P₁ 0 v)
    (hP₂ : ContMDiff (𝓡 2) (𝓡 2) ∞ P₂) (h₂0 : P₂ 0 = x)
    (hA₂ : ∀ v, A₂ v = mfderiv (𝓡 2) (𝓡 2) P₂ 0 v)
    (o : _root_.Orientation ℝ E₂ (Fin (finrank ℝ E₂)))
    (horient : Orientation.map _ A₁ o = Orientation.map _ A₂ o)
    (hray₁ : Module.Ray.map A₁ (planeRay 0) = T.ray x)
    (hray₂ : Module.Ray.map A₂ (planeRay 0) = T.ray x) :
    ∃ k : Morphism.MarkedDiffeo T T,
      Morphism.Isotopic ⟨Diffeomorph.refl (𝓡 2) T.surface.carrier ∞,
        Morphism.isMarkedDiffeo_refl T⟩ k ∧
      (∀ y ∉ U, k.1 y = y) ∧ ∀ᶠ v in 𝓝 (0 : E₂), k.1 (P₁ v) = P₂ v := by
  classical
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hbij : Bijective (mfderiv (𝓡 2) (𝓡 2) P₁ 0) := by
    have e : (mfderiv (𝓡 2) (𝓡 2) P₁ 0 : _ → _) = A₁ := funext fun v => (hA₁ v).symm
    rw [e]
    exact A₁.bijective
  have hL : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P₁ 0 :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hP₁ y) hbij
  -- the domain of the first coordinates, away from the other marked points
  obtain ⟨Φ, h0Φ, hΦ⟩ := id hL
  let F : Set T.surface.carrier :=
    ((T.points.erase (x : T.surface.carrier) : Finset T.surface.carrier) : Set T.surface.carrier)
  let O : Set E₂ := Φ.source ∩ P₁ ⁻¹' (U \ F)
  have hF : IsClosed F := (T.points.erase (x : T.surface.carrier)).finite_toSet.isClosed
  have hO : IsOpen O := Φ.open_source.inter ((hU.sdiff hF).preimage hP₁.continuous)
  have hinj : InjOn P₁ O := fun a ha b hb e => Φ.toPartialEquiv.injOn ha.1 hb.1
    ((hΦ ha.1).symm.trans (e.trans (hΦ hb.1)))
  have hloc : ∀ z ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P₁ z := fun z hz => ⟨Φ, hz.1, hΦ⟩
  have h0O : (0 : E₂) ∈ O := ⟨h0Φ, by
    show P₁ 0 ∈ U \ F
    rw [h₁0]
    exact ⟨hxU, by simp [F]⟩⟩
  -- the change of coordinates
  let g : E₂ → E₂ := fun v => hL.localInverse (P₂ v)
  let W : Set E₂ := P₂ ⁻¹' hL.localInverse.source
  have hW : IsOpen W := hL.localInverse.open_source.preimage hP₂.continuous
  have h0W : (0 : E₂) ∈ W := by
    show P₂ 0 ∈ hL.localInverse.source
    rw [h₂0, ← h₁0]
    exact hL.localInverse_mem_source
  have hgW : ∀ v ∈ W, P₁ (g v) = P₂ v := fun v hv => hL.localInverse_right_inv hv
  have hg : ContDiffOn ℝ ∞ g W :=
    contMDiffOn_iff_contDiffOn.1
      (hL.localInverse.contMDiffOn_toFun.comp hP₂.contMDiffOn fun v hv => hv)
  have hg0 : g 0 = 0 := by
    show hL.localInverse (P₂ 0) = 0
    rw [h₂0, ← h₁0]
    exact hL.localInverse_left_inv hL.localInverse_mem_target
  let K : E₂ ≃ₗ[ℝ] E₂ := A₂.trans A₁.symm
  have hgd : DifferentiableAt ℝ g 0 :=
    (hg.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)
  have hgK : ∀ v, fderiv ℝ g 0 v = K v := fun v => by
    refine A₁.injective ?_
    have h1 := mfderiv_comp_apply (x := (0 : E₂))
      (g := P₁) (f := g) ((hP₁.mdifferentiableAt hn0)) hgd.mdifferentiableAt v
    rw [mfderiv_eq_fderiv] at h1
    have e : P₁ ∘ g =ᶠ[𝓝 0] P₂ := by
      filter_upwards [hW.mem_nhds h0W] with w hw using hgW w hw
    rw [e.mfderiv_eq, hg0] at h1
    exact ((hA₁ _).trans h1.symm).trans
      ((hA₂ v).symm.trans (A₁.apply_symm_apply (A₂ v)).symm)
  have hKo : Orientation.map _ K o = o := by
    rw [Manifold.Orientation.map_trans_apply, ← horient, ← Manifold.Orientation.map_trans_apply,
      LinearEquiv.self_trans_symm, Orientation.map_refl]
    rfl
  have hKray : Module.Ray.map K (planeRay 0) = planeRay 0 := by
    have e : Module.Ray.map K (planeRay 0) =
        Module.Ray.map A₁.symm (Module.Ray.map A₂ (planeRay 0)) := by
      induction planeRay 0 using Module.Ray.ind with
      | h v hv => rfl
    rw [e, hray₂, ← hray₁]
    exact (Module.Ray.map A₁).symm_apply_apply _
  obtain ⟨a, ha, hKa, hseg⟩ := exists_pos_segment K
    ((Orientation.map_eq_iff_det_pos o K (Fintype.card_fin _)).1 hKo) hKray
  let f : ℝ → E₂ → E₂ := fun s v => v + s • (g v - v)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul
      ((hg.comp contDiff_snd.contDiffOn fun z hz => hz.2).sub contDiff_snd.contDiffOn))
  have hfd : ∀ s v, fderiv ℝ (f s) 0 v = (1 - s) • v + s • K v := fun s v => by
    have h : HasFDerivAt (f s) (ContinuousLinearMap.id ℝ E₂ +
        s • (fderiv ℝ g 0 - ContinuousLinearMap.id ℝ E₂)) 0 :=
      (hasFDerivAt_id (0 : E₂)).add
        ((hgd.hasFDerivAt.sub (hasFDerivAt_id (0 : E₂))).const_smul s)
    rw [h.fderiv]
    simp [hgK]
    module
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0} : Set E₂), Bijective (fderiv ℝ (f s) y) := by
    rintro s hs y rfl
    have hinj : Injective (fderiv ℝ (f s) 0) := fun v w h => hseg s hs (by simpa [hfd] using h)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ0, hτ1, hτI, hnear⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (K := {0}) isCompact_singleton hW
      (singleton_subset_iff.2 h0W) hf (fun y _ => by simp [f]) hO isOpen_empty
      (fun _ y hy => hy.1.elim) (fun _ _ => injOn_singleton _ _) hder
      (fun s _ y hy => Or.inl (by
        rw [mem_singleton_iff.1 hy]
        simpa [f, hg0] using h0O))
  rw [nhdsSet_singleton] at hnear
  obtain ⟨ψ, hψ, hψ0, hψO, C, hC, hCO, hoff⟩ := exists_implant_family hO hloc hinj hΘ
  have hCU : C ⊆ U \ F := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hCO hy
    exact hz.2
  have hfix0 : ∀ t, Θ t 0 = 0 := fun t => by
    rw [hnear.self_of_nhds t]
    simp [f, hg0]
  have hψx : ∀ t, ψ t x = x := fun t => by rw [← h₁0, hψO t 0 h0O, hfix0]
  have hψp : ∀ t, ∀ y : T.points, ψ t y = y := fun t y => by
    by_cases hy : (y : T.surface.carrier) = x
    · rw [hy, hψx]
    · exact hoff t y fun h => (hCU h).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hy, y.2⟩))
  have hmarked : ∀ t, Morphism.IsMarkedDiffeo T T (ψ t) := fun t => by
    refine ⟨T.surface.orientation.preserves_of_diffeomorph_family ψ hψ hψ0 t, ?_, fun y hy => ?_⟩
    · ext z
      refine ⟨?_, fun hz => ⟨z, hz, hψp t ⟨z, hz⟩⟩⟩
      rintro ⟨y, hy, rfl⟩
      rw [hψp t ⟨y, hy⟩]
      exact hy
    · by_cases hyx : y = x
      · subst hyx
        refine (Morphism.ray_congr T (hψx t) hy y.2).trans ?_
        rw [← hray₁]
        have hd1 : mfderiv (𝓡 2) (𝓡 2) (ψ t) (y : T.surface.carrier) (A₁ (polar 1 0)) =
            (1 - τ t + τ t * a) • A₁ (polar 1 0) := by
          have h1 := mfderiv_comp_apply (x := (0 : E₂)) (g := ψ t) (f := P₁)
            ((ψ t).mdifferentiable hn0 _) (hP₁.mdifferentiableAt hn0) (polar 1 0)
          have e : ψ t ∘ P₁ =ᶠ[𝓝 0] P₁ ∘ Θ t := by
            filter_upwards [hO.mem_nhds h0O] with w hw using hψO t w hw
          have h2 := mfderiv_comp_apply (x := (0 : E₂)) (g := P₁) (f := Θ t)
            (hP₁.mdifferentiableAt hn0)
            ((hΘ.contDiff t).differentiable (by simp) 0).mdifferentiableAt (polar 1 0)
          have e2 : fderiv ℝ (Θ t) 0 = fderiv ℝ (f (τ t)) 0 :=
            EventuallyEq.fderiv_eq (hnear.mono fun w hw => hw t)
          have e3 : fderiv ℝ (Θ t) 0 (polar 1 0) = (1 - τ t + τ t * a) • polar 1 0 := by
            rw [e2, hfd, hKa, smul_smul, add_smul]
          rw [e.mfderiv_eq, h₁0] at h1
          rw [hfix0, mfderiv_eq_fderiv] at h2
          refine ((congrArg (mfderiv (𝓡 2) (𝓡 2) (ψ t) (y : T.surface.carrier))
            (hA₁ _)).trans (h1.symm.trans h2)).trans ?_
          exact ((congrArg (mfderiv (𝓡 2) (𝓡 2) P₁ 0) e3).trans
            ((hA₁ _).symm)).trans (map_smul A₁ _ _)
        refine (ray_eq_iff (A₁.map_ne_zero_iff.2 (polar_one_ne_zero 0)) _).2 ?_
        show SameRay ℝ _ (mfderiv (𝓡 2) (𝓡 2) (ψ t) (y : T.surface.carrier) (A₁ (polar 1 0)))
        rw [hd1]
        refine SameRay.sameRay_pos_smul_right _ ?_
        rcases (hτI t).1.eq_or_lt with h | h
        · simp [← h]
        · nlinarith [(hτI t).2, mul_pos h ha]
      · have hyC : (y : T.surface.carrier) ∉ C := fun h => (hCU h).2
          (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hyx (Subtype.ext e), y.2⟩))
        refine (Morphism.ray_congr T (hψp t y) hy y.2).trans ?_
        have e : (ψ t : _ → _) =ᶠ[𝓝 (y : T.surface.carrier)] id := by
          filter_upwards [hC.isOpen_compl.mem_nhds hyC] with w hw using hoff t w hw
        generalize T.ray y = V
        induction V using Module.Ray.ind with
        | h v hv =>
          rw [Module.Ray.map_apply]
          congr 1
          show v = mfderiv (𝓡 2) (𝓡 2) (ψ t) (y : T.surface.carrier) v
          rw [e.mfderiv_eq, mfderiv_id]
          rfl
  refine ⟨⟨ψ 1, hmarked 1⟩, ⟨fun t => ⟨ψ t, hmarked t⟩, hψ, Subtype.ext hψ0, rfl⟩,
    fun y hy => hoff 1 y fun h => hy (hCU h).1, ?_⟩
  filter_upwards [hO.mem_nhds h0O, hW.mem_nhds h0W, hnear] with v hv hvW hΘv
  show ψ 1 (P₁ v) = P₂ v
  rw [hψO 1 v hv, hΘv 1, hτ1]
  simp [f, hgW v hvW]

end FarTopology.ConformalBlocks
