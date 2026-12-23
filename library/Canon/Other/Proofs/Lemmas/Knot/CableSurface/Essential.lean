import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Slide
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Straight
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Essential
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# A straight surface is essential when it is injective

A straight surface that is injective on fundamental groups, and whose paths between boundary
points can be pushed into its boundary when they can be pushed into the boundary torus, has
boundary slope `a` and ratio `χ / c`. It is not parallel to the boundary: with two circles a
spanning path would be pushed into the boundary, and with one the parallel region would be all
of the exterior and so lie on both sides of the surface.

## Main results

* `Canon.CableSurface.StraightSurface.hasBoundarySlope`
* `Canon.CableSurface.StraightSurface.surfaceRatio_eq`
* `Canon.CableSurface.StraightSurface.hasSurfaceOfSlopeAndRatio`
-/

noncomputable section

open Set Topology
open scoped unitInterval Real

namespace Canon.CableSurface

namespace StraightSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] {τ : SolidTorus → X} {hτ : IsTube τ} {a : ℤ}
  (S : StraightSurface hτ a)

omit [T2Space X] in
/-- The surface is path connected. -/
theorem isPathConnected_carrier : IsPathConnected S.carrier := by
  have := S.isSurface.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 S.isConnected_carrier
  exact isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_connectedSpace.2 this)

omit [T2Space X] in
/-- The surface has a boundary. -/
theorem exists_line : ∃ z : Torus, lineAngle a z ^ S.numCircles = S.value := by
  obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv S.numCircles_pos S.value
  exact ⟨(1, (r ⟨0, S.numCircles_pos⟩).1), by simp [lineAngle, (r ⟨0, S.numCircles_pos⟩).2]⟩

variable (hX : manifoldInterior 3 X = univ)

omit [T2Space X] in
/-- A straight surface is properly embedded. -/
theorem isProperlyEmbeddedSurface : IsProperlyEmbeddedSurface S.carrier :=
  ⟨S.isClosed_carrier, S.isSurface,
    S.isTwoSided.isLocallyBicollared.image_manifoldBoundary_eq S.isSurface,
    S.isTwoSided.isLocallyBicollared⟩

include hX in
/-- The boundary of a straight surface is its trace on the boundary torus. -/
theorem mem_manifoldBoundary_iff (x : S.carrier) : x ∈ manifoldBoundary 2 S.carrier ↔
    (x : knotExterior τ) ∈ range (hτ.isTubeFamily.boundaryTorus ()) := by
  rw [← hτ.manifoldBoundary_knotExterior hX,
    S.isTwoSided.isLocallyBicollared.mem_manifoldBoundary_iff S.isSurface]

include hX in
/-- A boundary injective straight surface is boundary incompressible. -/
theorem isBoundaryIncompressible (hbd : S.IsBoundaryInjective) :
    IsBoundaryIncompressible S.carrier := by
  refine ⟨S.isProperlyEmbeddedSurface, ?_⟩
  rintro x y - - α - ⟨β, hβ, hαβ⟩
  obtain ⟨γ, hγ, hαγ⟩ := hbd x y α β (fun t => hτ.manifoldBoundary_knotExterior hX ▸ hβ t) hαβ
  exact ⟨γ, fun t => (S.mem_manifoldBoundary_iff hX _).2 (hγ t), hαγ⟩

include hX in
/-- With two circles the surface is not parallel to the boundary. -/
theorem not_isBoundaryParallel_of_two (hbd : S.IsBoundaryInjective) (hc : S.numCircles = 2) :
    ¬ IsBoundaryParallel S.carrier := by
  rintro ⟨h, hh, h0, h1, hside⟩
  have hM := hτ.manifoldBoundary_knotExterior hX
  obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv S.numCircles_pos S.value
  let i₀ : Fin S.numCircles := ⟨0, by omega⟩
  let i₁ : Fin S.numCircles := ⟨1, by omega⟩
  let z : Fin S.numCircles → Torus := fun i => (1, (r i).1)
  have hz : ∀ i, lineAngle a (z i) = (r i).1 := fun i => by simp [lineAngle, z]
  let x : Fin S.numCircles → S.carrier := fun i => ⟨S.collar (z i, ⟨0, by simp⟩),
    (S.collar_mem_iff _ _).2 (by rw [hz]; exact (r i).2)⟩
  have hxT : ∀ i, (x i : knotExterior τ) = hτ.isTubeFamily.boundaryTorus () (z i) :=
      fun i => S.collar_zero _
  have hxb : ∀ i, x i ∈ manifoldBoundary 2 S.carrier := fun i =>
    (S.mem_manifoldBoundary_iff hX _).2 ⟨_, (hxT i).symm⟩
  have hpc := isPathConnected_iff_pathConnectedSpace.1 S.isPathConnected_carrier
  let α : Path (x i₀) (x i₁) := PathConnectedSpace.somePath _ _
  let H : C(S.carrier × I, knotExterior τ) := ⟨h, hh.continuous⟩
  let idI : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  -- the two sides and the far end of the square
  let β : Path (x i₀ : knotExterior τ) (x i₁) :=
    ((((Path.refl (x i₀)).prod idI ).trans (α.prod (Path.refl 1))).trans
      ((Path.refl (x i₁)).prod idI.symm)).map H.continuous |>.cast (h0 _).symm (h0 _).symm
  have hβ : ∀ t, β t ∈ range (hτ.isTubeFamily.boundaryTorus ()) := by
    intro t
    rw [← hM]
    show H ((((Path.refl (x i₀)).prod idI).trans (α.prod (Path.refl 1))).trans
      ((Path.refl (x i₁)).prod idI.symm) t) ∈ _
    simp only [Path.trans_apply]
    split_ifs
    · exact hside _ (hxb i₀) _
    · exact h1 _
    · exact hside _ (hxb i₁) _
  have hI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hαβ : (α.map continuous_subtype_val).Homotopic β := by
    let e : C(I × I, knotExterior τ) := ⟨fun w => h (α w.1, w.2), by fun_prop⟩
    let P : Path ((0, 0) : I × I) (1, 0) := idI.prod (Path.refl 0)
    let Q : Path ((0, 0) : I × I) (1, 0) :=
      (((Path.refl 0).prod idI).trans (idI.prod (Path.refl 1))).trans
        ((Path.refl 1).prod idI.symm)
    have hP : P.map e.continuous = (α.map continuous_subtype_val).cast
        (by simp [e, h0]) (by simp [e, h0]) := Path.ext (funext fun t => h0 _)
    have hQ : Q.map e.continuous = β.cast (by simp [e, h0]) (by simp [e, h0]) := by
      refine Path.ext (funext fun t => ?_)
      show e (Q t) = H _
      simp only [Q, Path.trans_apply]
      split_ifs <;> (simp [e, H, idI]; try rfl)
    obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic P Q).map e
    rw [hP, hQ] at F
    exact ⟨(F.pathCast (by simp [e, h0]) (by simp [e, h0])).cast (Path.ext rfl) (Path.ext rfl)⟩
  obtain ⟨γ, hγ, -⟩ := hbd _ _ α β hβ hαβ
  choose g hg using hγ
  have hTe : IsEmbedding (hτ.isTubeFamily.boundaryTorus ()) :=
      StateSurface.isEmbedding_boundaryTorus hτ
  have hgc : Continuous g := hTe.continuous_iff.2 (by
    rw [show hτ.isTubeFamily.boundaryTorus () ∘ g = fun t => (γ t : knotExterior τ) from funext hg]
    fun_prop)
  have hmem : ∀ t, lineAngle a (g t) ^ S.numCircles = S.value := fun t => by
    rw [← S.collar_mem_iff _ ⟨0, by simp⟩, S.collar_zero, hg t]
    exact (γ t).2
  have : Finite {θ : Circle // θ ^ S.numCircles = S.value} := Finite.of_equiv _ r
  have hconst := PreconnectedSpace.constant (f := fun t : I =>
    (⟨lineAngle a (g t), hmem t⟩ : {θ : Circle // θ ^ S.numCircles = S.value}))
    inferInstance ((lineAngle a).continuous.comp hgc |>.subtype_mk _) (x := 0) (y := 1)
  have hval : lineAngle a (g 0) = lineAngle a (g 1) := congrArg Subtype.val hconst
  rw [show g 0 = z i₀ from hTe.injective (by rw [hg, γ.source, hxT]),
    show g 1 = z i₁ from hTe.injective (by rw [hg, γ.target, hxT])] at hval
  have h01 := r.injective (Subtype.ext ((hz i₀).symm.trans (hval.trans (hz i₁))))
  exact absurd (congrArg Fin.val h01) (by simp [i₀, i₁])

variable [SecondCountableTopology X] [LocallyPathConnectedSpace X]
  [PreconnectedSpace X]

include hX in
/-- With one circle the surface is not parallel to the boundary. -/
theorem not_isBoundaryParallel_of_one (hc : S.numCircles = 1) :
    ¬ IsBoundaryParallel S.carrier := by
  rintro ⟨h, hh, h0, h1, hside⟩
  have hM := hτ.manifoldBoundary_knotExterior hX
  have := hτ.pathConnectedSpace_knotExterior
  have := S.isSurface.locallyPathConnectedSpace
  have hXm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (n := 3) hX
  set B := range h
  have hB : IsClosed B := hh.isClosed_range
  set w := S.width
  set O := range w
  have hO : IsOpen O := S.isOpenEmbedding_width.isOpen_range
  set N := (range (hτ.isTubeFamily.boundaryTorus ()) ∪ S.carrier)ᶜ
  have hTc : IsClosed (range (hτ.isTubeFamily.boundaryTorus ())) :=
      (isCompact_range hτ.continuous_boundaryTorus).isClosed
  have hN : IsOpen N := (hTc.union S.isClosed_carrier).isOpen_compl
  -- the parallel region is open off the torus and the surface
  have hopen : ∀ x ∈ manifoldInterior 2 S.carrier, ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
      B ∈ 𝓝 (h (x, t)) := by
    rintro x ⟨e, he⟩ t ht0 ht1
    let P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun v =>
      WithLp.toLp 2 fun i => v i.castSucc
    let U : Set (EuclideanSpace ℝ (Fin 3)) := P ⁻¹' e.target ∩ {v | v 2 ∈ Ioo (0 : ℝ) 1}
    have hP : Continuous P := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 _ _)
    have hU : IsOpen U := (e.open_target.preimage hP).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ _))
    let f : EuclideanSpace ℝ (Fin 3) → X := fun v =>
      (h (e.symm (P v), projIcc 0 1 zero_le_one (v 2)) : X)
    have hf : ContinuousOn f U := continuous_subtype_val.comp_continuousOn
      (hh.continuous.comp_continuousOn ((e.continuousOn_symm.comp hP.continuousOn
        fun v hv => hv.1).prodMk (by fun_prop)))
    have hfi : InjOn f U := fun v hv v' hv' hvv' => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hh.injective (Subtype.ext hvv'))
      have e1' := e.symm.injOn hv.1 hv'.1 e1
      simp only [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv.2),
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hv'.2), Subtype.mk.injEq] at e2
      refine PiLp.ext fun i => ?_
      refine Fin.lastCases e2 (fun j => ?_) i
      exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u j) e1'
    have hW := (isOpen_image_and_subset_manifoldInterior hXm hU hf hfi).1
    let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (e x)) (t : ℝ))
    have hv₂ : v₀ 2 = t := Fin.snoc_last (α := fun _ : Fin 3 => ℝ) (t : ℝ) (WithLp.ofLp (e x))
    have hPv : P v₀ = e x := PiLp.ext fun i => by
      show Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (e x)) (t : ℝ) i.castSucc = _
      rw [Fin.snoc_castSucc]
    refine Filter.mem_of_superset ((hW.preimage continuous_subtype_val).mem_nhds
      ⟨v₀, ⟨show P v₀ ∈ e.target by rw [hPv]; exact e.map_source he,
        show v₀ 2 ∈ Ioo (0 : ℝ) 1 by rw [hv₂]; exact ⟨ht0, ht1⟩⟩, ?_⟩) ?_
    · show (h (e.symm (P v₀), projIcc 0 1 zero_le_one (v₀ 2)) : X) = (h (x, t) : X)
      rw [hPv, e.left_inv he, hv₂, projIcc_val]
    · rintro y ⟨v, -, hv⟩
      exact ⟨_, Subtype.ext hv⟩
  have hA : ∀ y ∈ B ∩ N, B ∈ 𝓝 y := by
    rintro _ ⟨⟨⟨x, t⟩, rfl⟩, hy⟩
    refine hopen x (by_contra fun hx => hy (Or.inl (hM ▸ hside x hx t))) t
      (lt_of_le_of_ne t.2.1 fun e => hy (Or.inr ?_))
      (lt_of_le_of_ne t.2.2 fun e => hy (Or.inl ?_))
    · rw [show t = 0 from Subtype.ext e.symm, h0]
      exact x.2
    · rw [show t = 1 from Subtype.ext e]
      exact hM ▸ h1 x
  have hpre : ∀ P : Set (knotExterior τ), IsPreconnected P → P ⊆ N → (P ∩ B).Nonempty →
      P ⊆ B := by
    intro P hP hPN hPB
    obtain ⟨y, hy, hyB⟩ := hPB
    have hclopen : IsClopen (Subtype.val ⁻¹' B : Set P) := ⟨hB.preimage continuous_subtype_val,
      isOpen_iff_mem_nhds.2 fun y hy => continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hA y.1 ⟨hy, hPN y.2⟩)⟩
    have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.1 hP
    intro y' hy'
    exact (hclopen.eq_univ ⟨⟨y, hy⟩, hyB⟩).ge (mem_univ (⟨y', hy'⟩ : P))
  -- the interior of the surface pushed to either side
  let Wside : ℝ → Set (knotExterior τ) := fun ε => w '' (manifoldInterior 2 S.carrier ×ˢ
    {t : Ioo (-1 : ℝ) 1 | 0 < ε * t})
  have hint : ∀ x : S.carrier, ∀ t, x ∈ manifoldInterior 2 S.carrier →
      w (x, t) ∉ range (hτ.isTubeFamily.boundaryTorus ()) :=
    fun x t hx ⟨z, hz⟩ => by
      let ψ : S.carrier × Ioo (-1 : ℝ) 1 ≃ₜ S.carrier × ℝ :=
        (Homeomorph.refl _).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
      have : Nonempty (S.carrier × Ioo (-1 : ℝ) 1) := ⟨(x, t)⟩
      have e1 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
        (S.isOpenEmbedding_width.toOpenPartialHomeomorph S.width) (x := (x, t)) (by simp)
      have e2 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
        ψ.toOpenPartialHomeomorph (x := (x, t)) (mem_univ _)
      simp only [Homeomorph.toOpenPartialHomeomorph_apply,
        IsOpenEmbedding.toOpenPartialHomeomorph_apply] at e1 e2
      have := (e2.trans S.isSurface.mem_manifoldBoundary_prod_real_iff).1
        (e1.2 (hM ▸ ⟨z, hz⟩))
      exact this hx
  have hWN : ∀ ε, Wside ε ⊆ N := by
    rintro ε _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ (hT | hS)
    · exact hint x t hx hT
    · have e := S.isOpenEmbedding_width.injective (S.width_zero ⟨_, hS⟩)
      have ht0 : (t : ℝ) = 0 := (congrArg (fun y => (y.2 : ℝ)) e).symm
      exact absurd (show 0 < ε * (t : ℝ) from ht) (by simp [ht0])
  have hWp : ∀ ε, IsPreconnected (Wside ε) := fun ε => by
    have := isConnected_iff_connectedSpace.1 S.isConnected_carrier
    refine (S.isSurface.isPreconnected_manifoldInterior.prod ?_).image _
      S.isOpenEmbedding_width.continuous.continuousOn
    refine (IsEmbedding.subtypeVal.isInducing.isPreconnected_image).1 ?_
    rw [show Subtype.val '' {t : Ioo (-1 : ℝ) 1 | 0 < ε * t} =
      Ioo (-1) 1 ∩ {t | 0 < ε * t} from Set.ext fun t => by simp [and_comm]]
    exact ((convex_Ioo _ _).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ ε))).isPreconnected
  -- the collar off the surface
  let K : Set (knotExterior τ) :=
    S.collar '' ({x | lineAngle a x ≠ S.value} ×ˢ {r : Ico (0 : ℝ) 1 | 0 < (r : ℝ)})
  have hKN : K ⊆ N := by
    rintro _ ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ (⟨z, hz⟩ | hS)
    · have e := S.isOpenEmbedding_collar.injective ((S.collar_zero z).trans hz)
      have e' : (0 : ℝ) = r := congrArg (fun y => (y.2 : ℝ)) e
      exact (show (0 : ℝ) < r from hr).ne e'
    · exact hx (by simpa [hc] using (S.collar_mem_iff x r).1 hS)
  have hKp : IsPreconnected K := by
    refine (IsPreconnected.prod ?_ ?_).image _ S.isOpenEmbedding_collar.continuous.continuousOn
    · rw [show {x : Torus | lineAngle a x ≠ S.value} = (fun y : ℝ × Circle =>
        (y.2, S.value * Circle.exp y.1 * y.2 ^ a)) '' (Ioo 0 (2 * π) ×ˢ univ) from ?_]
      · exact ((convex_Ioo _ _).isPreconnected.prod isPreconnected_univ).image _ (by fun_prop)
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · obtain ⟨s, hs⟩ := Circle.exp_surjective (S.value⁻¹ * lineAngle a x)
        set s' := toIcoMod Real.two_pi_pos 0 s
        have hs' : Circle.exp s' = S.value⁻¹ * lineAngle a x := by
          rw [← hs, Circle.exp_eq_exp]
          exact ⟨-toIcoDiv Real.two_pi_pos 0 s, by
            simp only [s', ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
        have hmem := toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) s
        rw [zero_add] at hmem
        refine ⟨(s', x.1), ⟨⟨lt_of_le_of_ne hmem.1 fun e => hx ?_, hmem.2⟩, mem_univ _⟩, ?_⟩
        · change 0 = s' at e
          rw [← e, Circle.exp_zero] at hs'
          exact (inv_mul_eq_one.1 hs'.symm).symm
        · refine Prod.ext rfl ?_
          show S.value * Circle.exp s' * x.1 ^ a = x.2
          rw [hs', mul_inv_cancel_left, lineAngle, ContinuousMap.coe_mk, mul_right_comm,
            ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      · rintro ⟨⟨s, u⟩, ⟨hs, -⟩, rfl⟩ e
        simp only [lineAngle, ContinuousMap.coe_mk] at e
        rw [mul_left_comm, ← zpow_add, neg_add_cancel, zpow_zero, mul_one, mul_eq_left] at e
        have := eq_zero_of_exp_eq_one e (by rw [abs_of_pos hs.1]; exact hs.2)
        linarith [hs.1]
    · refine (IsEmbedding.subtypeVal.isInducing.isPreconnected_image).1 ?_
      rw [show Subtype.val '' {r : Ico (0 : ℝ) 1 | 0 < (r : ℝ)} = Ioo 0 1 from Set.ext fun t =>
        ⟨fun ⟨r, hr, e⟩ => e ▸ ⟨hr, r.2.2⟩, fun ht => ⟨⟨t, ht.1.le, ht.2⟩, ht.1, rfl⟩⟩]
      exact (convex_Ioo _ _).isPreconnected
  obtain ⟨z₀, hz₀⟩ := S.exists_line
  let x₀ : S.carrier := ⟨S.collar (z₀, ⟨1 / 2, by norm_num⟩), (S.collar_mem_iff _ _).2 hz₀⟩
  have hx₀ : x₀ ∈ manifoldInterior 2 S.carrier := by
    by_contra hx
    obtain ⟨z, hz⟩ := (S.mem_manifoldBoundary_iff hX x₀).1 hx
    have e := congrArg (fun y => (y.2 : ℝ))
      (S.isOpenEmbedding_collar.injective ((S.collar_zero z).trans hz))
    norm_num at e
  have hmeet : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → (Wside ε ∩ K).Nonempty := by
    intro ε hε
    let t : Ioo (-1 : ℝ) 1 := ⟨ε / 2, by rcases hε with rfl | rfl <;> norm_num⟩
    refine ⟨w (x₀, t), ⟨(x₀, t), ⟨hx₀, ?_⟩, rfl⟩, _, ⟨?_, ?_⟩,
      (S.width_collar z₀ ⟨1 / 2, by norm_num⟩ t hz₀).symm⟩
    · show 0 < ε * (ε / 2)
      rcases hε with rfl | rfl <;> norm_num
    · have hl : lineAngle a z₀ = S.value := by simpa [hc] using hz₀
      simp only [lineAngle, ContinuousMap.coe_mk, mem_ofPred, mul_zpow, ← Circle.exp_intCast_mul]
      rw [mul_mul_mul_comm, ← Circle.exp_add, show z₀.1 ^ (-a) * z₀.2 = S.value from hl,
        ne_eq, mul_eq_left]
      intro e
      have hs : |S.side (lineAngle a z₀)| = 1 := by
        rcases S.side_eq _ hz₀ with h | h <;> simp [h]
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 e
      have h2 : S.side (lineAngle a z₀) * (t : ℝ) = n * 2 := by
        have : π * (S.side (lineAngle a z₀) * (t : ℝ)) = π * (n * 2) := by
          rw [show (n : ℝ) * (2 * π) = π * (n * 2) by ring] at hn
          rw [← hn, hc]
          simp only [lineAngle, ContinuousMap.coe_mk,
            show z₀.1 ^ (-a) * z₀.2 = S.value from hl]
          push_cast
          ring
        exact mul_left_cancel₀ Real.pi_ne_zero this
      have h3 : |(n : ℝ) * 2| = 1 / 2 := by
        rw [← h2, abs_mul, hs, one_mul]
        rcases hε with rfl | rfl <;> norm_num [t]
      have h4 : |(n : ℝ)| * 4 = 1 := by rw [abs_mul] at h3; norm_num at h3; linarith
      have h5 : |n| * 4 = 1 := by exact_mod_cast h4
      omega
    · show (0 : ℝ) < 1 / 2
      norm_num
  -- one of the two sides is in the region
  obtain ⟨ε, hε, hεB⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (Wside ε ∩ B).Nonempty := by
    have hb : h (x₀, 0) ∈ O := h0 x₀ ▸ ⟨_, S.width_zero x₀⟩
    have hev : ∀ᶠ t in 𝓝 (0 : I), h (x₀, t) ∈ O ∧ h (x₀, t) ∈
        w '' (manifoldInterior 2 S.carrier ×ˢ univ) := by
      refine (hh.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
        (Filter.inter_mem (hO.mem_nhds hb) ((S.isOpenEmbedding_width.isOpenMap _
          (isOpen_manifoldInterior.prod isOpen_univ)).mem_nhds ?_))
      exact ⟨(x₀, ⟨0, by simp⟩), ⟨hx₀, mem_univ _⟩, (S.width_zero x₀).trans (h0 x₀).symm⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
    let t : I := ⟨min (δ / 2) 1, by positivity, min_le_right _ _⟩
    have ht0 : (0 : ℝ) < t := lt_min (by positivity) one_pos
    obtain ⟨-, ⟨x, s⟩, ⟨hx, -⟩, hxs⟩ := hball (show t ∈ Metric.ball (0 : I) δ by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |min (δ / 2) 1 - 0| < δ
      rw [sub_zero, abs_of_pos ht0]
      linarith [min_le_left (δ / 2) 1])
    have hs : (s : ℝ) ≠ 0 := fun e => by
      have e' : h (x, 0) = h (x₀, t) := by
        rw [h0, ← hxs, show s = ⟨0, by simp⟩ from Subtype.ext e]
        exact (S.width_zero x).symm
      have := congrArg (fun y => (y.2 : ℝ)) (hh.injective e')
      simp at this
      linarith
    rcases lt_or_gt_of_ne hs with hs | hs
    · exact ⟨-1, Or.inr rfl, _, ⟨(x, s), ⟨hx, show 0 < (-1 : ℝ) * s by linarith⟩, rfl⟩,
        hxs ▸ mem_range_self _⟩
    · exact ⟨1, Or.inl rfl, _, ⟨(x, s), ⟨hx, show 0 < (1 : ℝ) * s by linarith⟩, rfl⟩,
        hxs ▸ mem_range_self _⟩
  have hKB : K ⊆ B := by
    obtain ⟨y, hy, hyK⟩ := hmeet ε hε
    exact hpre K hKp hKN ⟨y, hyK, hpre _ (hWp ε) (hWN ε) hεB hy⟩
  have hWB : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Wside ε ⊆ B := fun ε hε => by
    obtain ⟨y, hy, hyK⟩ := hmeet ε hε
    exact hpre _ (hWp ε) (hWN ε) ⟨y, hy, hKB hyK⟩
  have hcollarB : range S.collar ⊆ B := by
    have hd : Dense (({x | lineAngle a x ≠ S.value} ×ˢ {r : Ico (0 : ℝ) 1 | 0 < (r : ℝ)}) :
        Set (Torus × Ico (0 : ℝ) 1)) := by
      refine Dense.prod ?_ ?_
      · intro x
        rw [mem_closure_iff_frequently]
        by_contra hx
        rw [Filter.not_frequently] at hx
        have hev : ∀ᶠ s in 𝓝 (0 : ℝ), lineAngle a (x.1, Circle.exp s * x.2) = S.value :=
          ((by fun_prop : Continuous fun s : ℝ => ((x.1, Circle.exp s * x.2) : Torus)).tendsto'
            0 x (by simp)).eventually (hx.mono fun y hy => not_not.1 hy)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
        set s := min (δ / 2) 1
        have hs : 0 < s := lt_min (by positivity) one_pos
        have e1 : lineAngle a (x.1, Circle.exp s * x.2) = S.value := hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
          linarith [min_le_left (δ / 2) 1])
        have e2 : lineAngle a (x.1, Circle.exp 0 * x.2) = S.value := hball (Metric.mem_ball_self hδ)
        simp only [lineAngle, ContinuousMap.coe_mk] at e1 e2
        have e3 := mul_right_cancel (mul_left_cancel (e1.trans e2.symm))
        rw [Circle.exp_zero] at e3
        have := eq_zero_of_exp_eq_one e3 (by
          rw [abs_of_pos hs]; linarith [Real.pi_pos, min_le_right (δ / 2) 1, Real.two_le_pi])
        exact hs.ne' this
      · intro r
        rw [mem_closure_iff_frequently]
        by_contra hr
        rw [Filter.not_frequently] at hr
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hr
        set s := min (r + δ / 2 : ℝ) ((r + 1) / 2)
        have hs : (r : ℝ) < s := lt_min (by linarith) (by linarith [r.2.2])
        let r' : Ico (0 : ℝ) 1 := ⟨s, by linarith [r.2.1], lt_of_le_of_lt (min_le_right _ _)
          (by linarith [r.2.2])⟩
        refine hball (a := r') ?_ (show (0 : ℝ) < s by linarith [r.2.1])
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        show |s - r| < δ
        rw [abs_of_pos (by linarith)]
        linarith [min_le_left (r + δ / 2 : ℝ) ((r + 1) / 2)]
    rw [← image_univ, ← hd.closure_eq]
    exact (image_closure_subset_closure_image S.isOpenEmbedding_collar.continuous).trans
      (hB.closure_subset_iff.2 hKB)
  -- so it is everything
  have hBuniv : B = univ := by
    refine IsClopen.eq_univ ⟨hB, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
      ⟨_, (⟨x₀, 0⟩ : S.carrier × I), rfl⟩
    by_cases hyT : y ∈ range (hτ.isTubeFamily.boundaryTorus ())
    · obtain ⟨z, rfl⟩ := hyT
      exact Filter.mem_of_superset (S.isOpenEmbedding_collar.isOpen_range.mem_nhds
        ⟨_, S.collar_zero z⟩) hcollarB
    by_cases hyS : y ∈ S.carrier
    · have hyi : (⟨y, hyS⟩ : S.carrier) ∈ manifoldInterior 2 S.carrier :=
        by_contra fun hb => hyT ((S.mem_manifoldBoundary_iff hX _).1 hb)
      refine Filter.mem_of_superset ((S.isOpenEmbedding_width.isOpenMap _
        (isOpen_manifoldInterior.prod isOpen_univ)).mem_nhds
          ⟨(⟨y, hyS⟩, ⟨0, by simp⟩), ⟨hyi, mem_univ _⟩, S.width_zero _⟩) ?_
      rintro _ ⟨⟨x, s⟩, ⟨hx, -⟩, rfl⟩
      rcases lt_trichotomy (s : ℝ) 0 with hs | hs | hs
      · exact hWB (-1) (Or.inr rfl) ⟨(x, s), ⟨hx, show 0 < (-1 : ℝ) * s by linarith⟩, rfl⟩
      · exact ⟨(x, 0), by
          rw [h0, show s = ⟨0, by simp⟩ from Subtype.ext hs]; exact (S.width_zero x).symm⟩
      · exact hWB 1 (Or.inl rfl) ⟨(x, s), ⟨hx, show 0 < (1 : ℝ) * s by linarith⟩, rfl⟩
    exact hA y ⟨hy, fun e => e.elim hyT hyS⟩
  -- but then the surface has one side only
  have hhom : IsOpenEmbedding h := ⟨hh.isEmbedding, by
    rw [show range h = univ from hBuniv]; exact isOpen_univ⟩
  have hpre0 : h ⁻¹' O ∈ 𝓝 (x₀, (0 : I)) := (hO.preimage hh.continuous).mem_nhds
    (show h (x₀, 0) ∈ O from h0 x₀ ▸ ⟨_, S.width_zero x₀⟩)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre0
  obtain ⟨V₁, hV₁, J, hJ, hVJ⟩ := hpre0
  obtain ⟨V, ⟨hV, hVc⟩, hVV⟩ := (path_connected_basis x₀).mem_iff.1 hV₁
  obtain ⟨δ, hδ, hJδ⟩ := Metric.mem_nhds_iff.1 hJ
  let J' : Set I := {t | 0 < (t : ℝ) ∧ (t : ℝ) < δ}
  have hJ' : IsPreconnected J' := by
    refine (IsEmbedding.subtypeVal.isInducing.isPreconnected_image).1 ?_
    rw [show Subtype.val '' J' = Icc (0 : ℝ) 1 ∩ Ioo 0 δ from Set.ext fun t =>
      ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2, hu⟩, fun ⟨ht, ht'⟩ => ⟨⟨t, ht⟩, ht', rfl⟩⟩]
    exact ((convex_Icc _ _).inter (convex_Ioo _ _)).isPreconnected
  set P := h '' (V ×ˢ J')
  have hP : IsPreconnected P :=
    (hVc.isConnected.isPreconnected.prod hJ').image _ hh.continuous.continuousOn
  have hPO : P ⊆ O \ S.carrier := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    refine ⟨hVJ ⟨hVV hx, hJδ ?_⟩, fun hS => ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |(t : ℝ) - 0| < δ
      rw [sub_zero, abs_of_pos ht.1]
      exact ht.2
    · have := congrArg (fun y => (y.2 : ℝ)) (hh.injective ((h0 ⟨_, hS⟩)))
      change (0 : ℝ) = (t : ℝ) at this
      exact ht.1.ne this
  -- both sides near the point are in it
  have hnear : h '' (V ×ˢ {t : I | (t : ℝ) < δ}) ∈ 𝓝 (x₀ : knotExterior τ) := by
    have := hhom.isOpenMap.image_mem_nhds (x := (x₀, (0 : I))) (prod_mem_nhds hV
      ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show ((0 : I) : ℝ) < δ from hδ)))
    rwa [h0] at this
  have hw0 : ContinuousAt (fun s : Ioo (-1 : ℝ) 1 => w (x₀, s)) ⟨0, by simp⟩ :=
    (S.isOpenEmbedding_width.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [← S.width_zero x₀] at hnear
  obtain ⟨η, hη, hηb⟩ := Metric.mem_nhds_iff.1 (hw0.preimage_mem_nhds hnear)
  have hwin : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ s : Ioo (-1 : ℝ) 1, 0 < ε * s ∧ w (x₀, s) ∈ P := by
    intro ε hε
    set m := min (η / 2) (1 / 2)
    have hm : 0 < m := lt_min (by positivity) one_half_pos
    have hm' : m ≤ 1 / 2 := min_le_right _ _
    let s : Ioo (-1 : ℝ) 1 := ⟨ε * m, by rcases hε with rfl | rfl <;> constructor <;> linarith⟩
    refine ⟨s, by rcases hε with rfl | rfl <;> simp [s, hm], ?_⟩
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, e⟩ := hηb (show s ∈ Metric.ball _ η by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |ε * m - 0| < η
      rw [sub_zero, abs_mul, abs_of_pos hm]
      rcases hε with rfl | rfl <;> simp <;> linarith [min_le_left (η / 2) (1 / 2 : ℝ)])
    rcases t.2.1.lt_or_eq with ht0 | ht0
    · exact ⟨(x, t), ⟨hx, ht0, ht⟩, e⟩
    · exfalso
      simp only at e
      rw [show t = 0 from Subtype.ext ht0.symm, h0] at e
      have := congrArg (fun y => (y.2 : ℝ))
        (S.isOpenEmbedding_width.injective ((S.width_zero x).trans e))
      rcases hε with rfl | rfl <;> simp [s] at this <;> linarith
  -- but the height has one sign there
  let height : O → ℝ := fun y => ((S.isOpenEmbedding_width.isEmbedding.toHomeomorph.symm y).2 : ℝ)
  have hheight : ∀ x s (h' : w (x, s) ∈ O), height ⟨w (x, s), h'⟩ = s := fun x s h' => by
    show ((S.isOpenEmbedding_width.isEmbedding.toHomeomorph.symm
      (S.isOpenEmbedding_width.isEmbedding.toHomeomorph (x, s))).2 : ℝ) = _
    rw [Homeomorph.symm_apply_apply]
  have hP' : IsPreconnected (Subtype.val ⁻¹' P : Set O) := by
    refine (IsEmbedding.subtypeVal.isInducing.isPreconnected_image).1 ?_
    rwa [image_preimage_eq_of_subset (fun y hy => ⟨⟨y, (hPO hy).1⟩, rfl⟩)]
  obtain ⟨s₁, hs₁, hs₁P⟩ := hwin 1 (Or.inl rfl)
  obtain ⟨s₂, hs₂, hs₂P⟩ := hwin (-1) (Or.inr rfl)
  obtain ⟨⟨y, hy⟩, hyP, hy0⟩ := hP'.intermediate_value (a := ⟨_, (hPO hs₂P).1⟩)
    (b := ⟨_, (hPO hs₁P).1⟩) hs₂P hs₁P (f := height) (by fun_prop)
    (show (0 : ℝ) ∈ Icc (height _) (height _) by
      rw [hheight, hheight]; constructor <;> linarith)
  obtain ⟨⟨x, s⟩, rfl⟩ := hy
  replace hy0 : (s : ℝ) = 0 := (hheight x s _).symm.trans hy0
  refine (hPO hyP).2 ?_
  show S.width (x, s) ∈ S.carrier
  rw [show s = ⟨0, by simp⟩ from Subtype.ext hy0, S.width_zero]
  exact x.2

include hX in
/-- An injective straight surface has boundary slope `a`. -/
theorem hasBoundarySlope (hinj : IsPi1Injective S.carrier) (hbd : S.IsBoundaryInjective) :
    HasBoundarySlope hτ S.carrier (Slope.ofRat ((a : ℚ) : OnePoint ℚ)) := by
  have hM := hτ.manifoldBoundary_knotExterior hX
  have hTe : IsEmbedding (hτ.isTubeFamily.boundaryTorus ()) :=
      StateSurface.isEmbedding_boundaryTorus hτ
  obtain ⟨z₀, hz₀⟩ := S.exists_line
  have hzS : hτ.isTubeFamily.boundaryTorus () z₀ ∈ S.carrier := by
    rw [← S.collar_zero z₀]
    exact (S.collar_mem_iff _ _).2 hz₀
  have hne : (manifoldBoundary 2 S.carrier).Nonempty :=
    ⟨⟨_, hzS⟩, (S.mem_manifoldBoundary_iff hX _).2 (mem_range_self _)⟩
  have hwhole : ∀ x ∈ S.carrier, connectedComponentIn S.carrier x = S.carrier := fun x hx =>
    (connectedComponentIn_subset _ _).antisymm
      (S.isConnected_carrier.isPreconnected.subset_connectedComponentIn hx subset_rfl)
  have hclosed : ∀ {Y : Type} [TopologicalSpace Y], IsClosedTopologicalManifold 2 Y →
      IsEmpty (S.carrier ≃ₜ Y) := fun {Y} _ hY => ⟨fun f => by
    have h := hne.image f
    rw [image_manifoldBoundary, manifoldBoundary_eq_empty_iff.2 hY.interior_eq_univ] at h
    exact not_nonempty_empty h⟩
  refine ⟨⟨S.isProperlyEmbeddedSurface, ⟨_, hzS⟩, hinj, S.isBoundaryIncompressible hX hbd,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx _ _ => ?_⟩, ⟨z₀, hzS⟩,
    fun x hx => S.isRepresentedBy x hx, S.isLocallyFlat⟩
  · rw [hwhole x hx]
    exact hclosed RealProjectivePlane.isClosedTopologicalManifold
  · rw [hwhole x hx]
    exact fun ⟨f⟩ => ((hclosed (isClosedTopologicalManifold_sphere (n := 2))).false f).elim
  · -- a disc in the torus would make the angle of a line null homotopic
    rw [hwhole x hx]
    rintro - g hg hgb hrim -
    have hball := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      hball.contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have : LocallyPathConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      hball.locallyPathConnectedSpace
    have hgT : ∀ y, g y ∈ range (hτ.isTubeFamily.boundaryTorus ()) :=
        fun y => hM ▸ hgb (mem_range_self y)
    choose k hk using hgT
    have hkc : Continuous k := hTe.continuous_iff.2 (by
      rw [show hτ.isTubeFamily.boundaryTorus () ∘ k = g from funext hk]
      exact hg.continuous)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨fun y => (k y).1, hkc.fst⟩ ⟨0, Metric.mem_closedBall_self zero_le_one⟩ _
      (Circle.exp_surjective _).choose_spec
    let R := {y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      ‖(y : EuclideanSpace ℝ (Fin 2))‖ = 1}
    have hmem : ∀ y ∈ R, lineAngle a (k y) ^ S.numCircles = S.value := fun y hy => by
      rw [← S.collar_mem_iff _ ⟨0, by simp⟩, S.collar_zero, hk]
      exact (hrim.subset (mem_image_of_mem g hy)).1
    -- the loop along the line through `z₀` is on the rim
    have hloop : ∀ u : Circle, ∃ y ∈ R, k y = (u, z₀.1 ^ (-a) * z₀.2 * u ^ a) := fun u => by
      have hl : lineAngle a ((u, z₀.1 ^ (-a) * z₀.2 * u ^ a) : Torus) ^ S.numCircles = S.value := by
        rw [show lineAngle a ((u, z₀.1 ^ (-a) * z₀.2 * u ^ a) : Torus) = lineAngle a z₀ from ?_]
        · exact hz₀
        simp only [lineAngle, ContinuousMap.coe_mk]
        rw [mul_left_comm, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      obtain ⟨y, hy, e⟩ := hrim.ge (show hτ.isTubeFamily.boundaryTorus () _ ∈
          S.carrier ∩ manifoldBoundary 3 (knotExterior τ) from
        ⟨by rw [← S.collar_zero]; exact (S.collar_mem_iff _ _).2 hl, hM ▸ mem_range_self _⟩)
      exact ⟨y, hy, hTe.injective ((hk y).trans e)⟩
    choose y hyR hy using hloop
    refine StateSurface.not_exists_circle_angle (s := fun u => F (y u)) ?_ fun u => ?_
    · refine F.continuous.comp ?_
      have hkinj : Function.Injective k := fun b b' h => hg.injective (by rw [← hk, ← hk, h])
      refine (Continuous.isClosedEmbedding hkc hkinj).isInducing.continuous_iff.2 ?_
      rw [show k ∘ y = fun u => (u, z₀.1 ^ (-a) * z₀.2 * u ^ a) from funext hy]
      fun_prop
    · exact (congrFun hF (y u)).trans (congrArg Prod.fst (hy u))
  · rw [hwhole x hx]
    have := S.numCircles_pos
    have := S.numCircles_le
    obtain hc | hc : S.numCircles = 1 ∨ S.numCircles = 2 := by omega
    · exact S.not_isBoundaryParallel_of_one hX hc
    · exact S.not_isBoundaryParallel_of_two hX hbd hc

omit [T2Space X] [SecondCountableTopology X] [LocallyPathConnectedSpace X] [PreconnectedSpace X] in
/-- The recorded number is the Euler characteristic. -/
theorem eulerCharacteristic_eq : eulerCharacteristic S.carrier = S.euler := by
  have := isPathConnected_iff_pathConnectedSpace.1 S.isPathConnected_carrier
  exact S.hasEulerChar.eulerCharacteristic_eq

end StraightSurface

/-- The ratio of a straight surface is `χ / c`. -/
theorem StraightSurface.surfaceRatio_eq {τ : SolidTorus → SphereThree} {hτ : IsTube τ} {a : ℤ}
    (S : StraightSurface hτ a) :
    surfaceRatio hτ S.carrier (a : ℚ) = (S.euler : ℚ) / S.numCircles := by
  rw [surfaceRatio, S.eulerCharacteristic_eq, S.numBoundaryCircles_eq, Rat.den_intCast,
    Nat.cast_one, mul_one]

/-- The three-sphere is connected and locally path connected. -/
theorem connectivity_sphereThree :
    PreconnectedSpace SphereThree ∧ LocallyPathConnectedSpace SphereThree :=
  ⟨Subtype.preconnectedSpace (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1),
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree⟩

/-- An injective straight surface in a Seifert framed tube realises its slope and ratio. -/
theorem StraightSurface.hasSurfaceOfSlopeAndRatio {τ : SolidTorus → SphereThree}
    {hτ : IsTube τ} {a : ℤ} (S : StraightSurface hτ a) (ho : IsOrientationPreservingTube τ)
    (hn : IsSeifertFramed τ) (hinj : IsPi1Injective S.carrier) (hbd : S.IsBoundaryInjective) :
    HasSurfaceOfSlopeAndRatio (tubeCore τ) (a : ℚ) ((S.euler : ℚ) / S.numCircles) := by
  obtain ⟨_, _⟩ := connectivity_sphereThree
  exact ⟨τ, hτ, ho, hn, rfl, S.carrier,
    S.hasBoundarySlope manifoldInterior_eq_univ_of_chartedSpace hinj hbd, S.surfaceRatio_eq⟩

end Canon.CableSurface

end
