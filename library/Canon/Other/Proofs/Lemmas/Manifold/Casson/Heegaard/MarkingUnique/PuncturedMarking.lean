import Canon.Other.Proofs.CharacterVariety.GoldmanForm
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.BoundarySystem
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.CentreLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer
import Canon.Other.Proofs.Lemmas.Manifold.Surface.RimCollar
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Lemmas.Topology.PuncturedDiscRetraction
import Mathlib.Analysis.Complex.Isometry

/-!
# A marking of a surface off a point that extends given standard generators

Standard generators of a closed orientable surface of genus at least two come from a free basis of
the fundamental group of the surface off a point in which the product of commutators is the unit
circle of a plane embedded at that point.

## Main results

* `Canon.CharacterVariety.IsStandardSurfaceGenerators.genus_eq`
* `Canon.CassonHeegaard.exists_puncturedMarking`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval ComplexConjugate
open Path.Homotopic.Quotient (mk)
open Canon.AxisPunctures (tie tieHom)

namespace Canon

namespace CharacterVariety.IsStandardSurfaceGenerators

variable {π π' : Type*} [Group π] [Group π'] {g g' : ℕ} {a b : Fin g → π}

/-- The presentation of a group by standard generators. -/
theorem exists_mulEquiv_presentedGroup (h : IsStandardSurfaceGenerators a b) :
    ∃ e : PresentedGroup {SurfaceWord.orientableWord g} ≃* π,
      ∀ j, e (PresentedGroup.of j) = ![a j.1, b j.1] j.2 :=
  ⟨(QuotientGroup.quotientMulEquivOfEq h.ker_eq.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ h.surjective),
    fun j => show (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2)
      (FreeGroup.of j) = _ from FreeGroup.lift_apply_of⟩

/-- The genus of standard generators is decided by the group. -/
theorem genus_eq (h : IsStandardSurfaceGenerators a b) {a' b' : Fin g' → π'}
    (h' : IsStandardSurfaceGenerators a' b') (f : π ≃* π') : g = g' := by
  obtain ⟨e, -⟩ := h.exists_mulEquiv_presentedGroup
  obtain ⟨e', -⟩ := h'.exists_mulEquiv_presentedGroup
  obtain ⟨A⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord g
  obtain ⟨A'⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord g'
  have hrank := (A.symm.trans
    ((MulEquiv.toAdditive ((e.trans f).trans e'.symm).abelianizationCongr).trans A'))
  have := hrank.toIntLinearEquiv.finrank_eq
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at this
  omega

/-- A group with standard generators of positive genus is not trivial. -/
theorem nontrivial (h : IsStandardSurfaceGenerators a b) (hg : 0 < g) : Nontrivial π := by
  obtain ⟨e, -⟩ := h.exists_mulEquiv_presentedGroup
  obtain ⟨A⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord g
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have := e.toEquiv.subsingleton
  have : Subsingleton (Additive (Abelianization (PresentedGroup {SurfaceWord.orientableWord g}))) :=
    (QuotientGroup.mk'_surjective _).subsingleton
  have := A.symm.toEquiv.subsingleton
  exact zero_ne_one (congrFun (Subsingleton.elim (0 : Fin g × Fin 2 → ℤ) 1) (⟨0, hg⟩, 0))

end CharacterVariety.IsStandardSurfaceGenerators

namespace CassonHeegaard

variable {S : Type} [TopologicalSpace S]

/-- A plane can be embedded in a nonempty surface without boundary. -/
theorem exists_isOpenEmbedding_plane [Nonempty S] (hS : HasPlaneCharts S) :
    ∃ φ : ℂ → S, IsOpenEmbedding φ := by
  let x : S := Classical.arbitrary S
  obtain ⟨e, he⟩ := hS x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he)
  let f := (OpenPartialHomeomorph.univBall (e x) r).trans e.symm
  refine ⟨f, f.isOpenEmbedding (eq_univ_of_forall fun v => ⟨by simp, hball ?_⟩)⟩
  exact (OpenPartialHomeomorph.univBall_target (e x) hr).subset
    ((OpenPartialHomeomorph.univBall (e x) r).map_source (by simp))

variable [ConnectedSpace S]

/-- A closed orientable surface that is not simply connected, less the centre of an embedded
plane, has a free basis in which the unit circle of the plane is the product of commutators. -/
theorem exists_centreMarking (hS : IsClosedTopologicalManifold 2 S)
    (hSo : IsOrientableManifold 2 S) (hπ : ∀ x : S, Nontrivial (FundamentalGroup S x)) :
    ∃ (g : ℕ) (y : S) (φ : ℂ → S) (x b : ({y}ᶜ : Set S))
      (θ : FreeGroup (Fin g × Fin 2) ≃* FundamentalGroup ({y}ᶜ : Set S) x)
      (w : Path x b) (ℓ : Path b b), IsOpenEmbedding φ ∧ φ 0 = y ∧ (b : S) = φ 1 ∧
      (∀ t : I, (ℓ t : S) = φ (Circle.exp (2 * Real.pi * t))) ∧
      θ (SurfaceWord.orientableWord g) =
        FundamentalGroup.fromPath (mk ((w.trans ℓ).trans w.symm)) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.secondCountable
  have hY := hasPlaneCharts_of_manifoldInterior_eq_univ hS.interior_eq_univ
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨φ, hφ⟩ := exists_isOpenEmbedding_plane hY
  obtain ⟨hUc, hUsurj⟩ := isPathConnected_compl_point_and_surjective
    (hS.interior_eq_univ ▸ mem_univ (φ 0) : φ 0 ∈ manifoldInterior 2 S)
  set Q : Set S := (φ '' ball 0 1)ᶜ
  let κ : Circle × ℝ → S := fun p => φ (expPolarPoint p)
  have hmem : ∀ p, κ p ∈ Q ↔ 0 ≤ p.2 := fun p => by
    simp only [Q, κ, mem_compl_iff, hφ.injective.mem_set_image, mem_ball_zero_iff,
      norm_expPolarPoint, Real.exp_lt_one_iff, not_lt]
  have hor : ∀ y ∈ Q, y ∈ interior Q ∨ ∃ p, κ (p, 0) = y := fun y hy => by
    by_cases h : y ∈ φ '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := h
      have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun hl => hy ⟨z, mem_ball_zero_iff.2 hl, rfl⟩)
      exact .inr ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, by simp [κ, expPolarPoint]⟩
    · exact .inl (interior_maximal (compl_subset_compl.2 (image_mono ball_subset_closedBall))
        ((isCompact_closedBall (0 : ℂ) 1).image hφ.continuous).isClosed.isOpen_compl h)
  have hrim : RimCollar κ Q := ⟨hφ.comp isOpenEmbedding_expPolarPoint, hmem, hor⟩
  have hQ : IsCompact Q := (hφ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hQc : IsConnected Q := isConnected_compl_image_ball hφ hUc.isConnected
  let e : Unit × Circle ≃ₜ Circle := Homeomorph.punitProd Circle
  set i := hrim.rimIncl
  set j := complBallToPunctured φ
  have hj := bijective_map_compl_image_ball hφ (i 1)
  obtain hμ | ⟨hsub, -⟩ := (hrim.boundaryData hY hSo e hQ hQc 1).2
  swap
  · refine absurd ?_ (not_subsingleton_iff_nontrivial.2 (hπ (j (i 1) : S)))
    exact ((hUsurj (j (i 1))).comp hj.2).subsingleton
  obtain ⟨μ⟩ := hμ
  obtain ⟨j₀, -⟩ := μ.exists_joined 1 (.refl _)
  have huniq : ∀ k, k = j₀ := fun k => by_contra fun hk =>
    μ.not_joined hk (PathConnectedSpace.joined _ _)
  have hw : IsBoundarySystem fun _ : Unit => μ.word j₀ := by
    refine ⟨fun _ => μ.isBoundarySystem.ne_nil j₀, ⟨fun p q hpq => ?_, fun l => ?_⟩,
      fun A hA hclosed => μ.isBoundarySystem.eq_univ A hA fun k n hn h => ?_⟩
    · obtain ⟨⟨⟩, p⟩ := p
      obtain ⟨⟨⟩, q⟩ := q
      have := μ.isBoundarySystem.bijective_letter.1 (a₁ := ⟨j₀, p⟩) (a₂ := ⟨j₀, q⟩) hpq
      simpa using this
    · obtain ⟨⟨k, p⟩, hp⟩ := μ.isBoundarySystem.bijective_letter.2 l
      obtain rfl := huniq k
      exact ⟨⟨(), p⟩, hp⟩
    · obtain rfl := huniq k
      exact hclosed () n hn h
  obtain ⟨g, E, hE⟩ := hw.exists_mulEquiv_orientableWord
  -- the loop of the one circle is the core, once round
  obtain ⟨δ⟩ := PathConnectedSpace.joined (1 : Circle) (μ.point j₀)
  obtain ⟨a, ha⟩ := Circle.bijective_powerLoopHom.2 (tie (mk δ) (μ.loop j₀))
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨n, hn⟩ : Circle.powerLoopHom (Multiplicative.ofAdd 1) ∈
      Subgroup.zpowers (tie (mk δ) (μ.loop j₀)) := by
    obtain ⟨n, hn⟩ := μ.mem_zpowers j₀ (tie (mk δ.symm)
      (Circle.powerLoopHom (Multiplicative.ofAdd 1)))
    refine ⟨n, ?_⟩
    refine ((map_zpow (tieHom (mk δ)) (FundamentalGroup.fromPath (μ.loop j₀)) n).symm.trans
      (congrArg (tieHom (mk δ)) hn)).trans ?_
    generalize Circle.powerLoopHom (Multiplicative.ofAdd 1) = c
    show tie (mk δ) (tie (mk δ.symm) c) = c
    simp only [tie, Path.Homotopic.Quotient.mk_symm, FundamentalGroup.fromPath,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have ha1 : a = 1 ∨ a = -1 := by
    rw [← ha] at hn
    simp only at hn
    rw [← map_zpow] at hn
    have := congrArg Multiplicative.toAdd (Circle.bijective_powerLoopHom.1 hn)
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at this
    exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans this)
  -- the same circle at the base point
  obtain ⟨V, hV⟩ := (μ.path j₀).exists_rep
  let W : Path (i 1) (i 1) := V.trans ((δ.map i.continuous).symm)
  let L : Path (i 1) (i 1) := (Circle.powerLoop a).map i.continuous
  have hword : μ.equiv (FreeGroup.mk (μ.word j₀)) = tie (mk W) (mk L) := by
    rw [μ.equiv_word, ← hV]
    obtain ⟨γ, hγ⟩ := (μ.loop j₀).exists_rep
    have hL : mk L = ((mk (δ.map i.continuous)).trans (mk (γ.map i.continuous))).trans
        (mk (δ.map i.continuous).symm) := by
      have := congrArg (fun q : FundamentalGroup Circle 1 => q.toPath.map i) ha
      refine this.trans ?_
      rw [← hγ]
      show Path.Homotopic.Quotient.map (((mk δ).trans (mk γ)).trans (mk δ).symm) i = _
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
        Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans]
    rw [← hγ, hL]
    refine (AxisPunctures.tie_trans (mk V) (mk (δ.map i.continuous).symm) ?_).symm.trans
      (congrArg (fun p => tie p _) (Path.Homotopic.Quotient.mk_trans _ _).symm)
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    rfl
  let θ : FreeGroup (Fin g × Fin 2) ≃* FundamentalGroup ({φ 0}ᶜ : Set S) (j (i 1)) :=
    (E.symm.trans μ.equiv).trans (MulEquiv.ofBijective (FundamentalGroup.map j (i 1)) hj)
  have hθ : θ (SurfaceWord.orientableWord g) = FundamentalGroup.fromPath
      (mk (((W.map j.continuous).trans (L.map j.continuous)).trans (W.map j.continuous).symm)) := by
    show FundamentalGroup.map j (i 1) (μ.equiv (E.symm _)) = _
    rw [← hE, MulEquiv.symm_apply_apply, hword, AxisPunctures.map_tie]
    simp only [tie, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
  -- turn the plane over if the circle runs clockwise
  obtain ⟨ψ, hψ, hψ0, hψ1, hψt⟩ : ∃ ψ : ℂ → S, IsOpenEmbedding ψ ∧ ψ 0 = φ 0 ∧ ψ 1 = φ 1 ∧
      ∀ s : ℝ, ψ (Circle.exp s) = φ (Circle.exp (a * s)) := by
    rcases ha1 with rfl | rfl
    · exact ⟨φ, hφ, rfl, rfl, fun s => by simp⟩
    · exact ⟨φ ∘ conj, hφ.comp Complex.conjLIE.toHomeomorph.isOpenEmbedding, by simp, by simp,
        fun s => congrArg φ (by rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg]; simp)⟩
  have hLt : ∀ t : I, ((L.map j.continuous) t : S) = ψ (Circle.exp (2 * Real.pi * t)) := fun t => by
    rw [hψt]
    show φ (expPolarPoint (Circle.exp (2 * Real.pi * a * t), 0)) = _
    rw [show (a : ℝ) * (2 * Real.pi * t) = 2 * Real.pi * a * t by ring]
    simp [expPolarPoint]
  have hb : (j (i 1) : S) = ψ 1 := by
    rw [hψ1]
    show φ (expPolarPoint (1, 0)) = _
    simp [expPolarPoint]
  exact ⟨g, φ 0, ψ, _, _, θ, _, _, hψ, hψ0, hb, hLt, hθ⟩

/-- Standard generators of a closed orientable surface come, up to a path, from a free basis of
the surface off a point in which the product of commutators is the unit circle about that point. -/
theorem exists_puncturedMarking (hS : IsClosedTopologicalManifold 2 S)
    (hSo : IsOrientableManifold 2 S) {g : ℕ} (hg : 2 ≤ g) {x : S}
    {a b : Fin g → FundamentalGroup S x}
    (hab : CharacterVariety.IsStandardSurfaceGenerators a b) :
    ∃ (y : S) (e : EuclideanPlane → S) (x' x'' : ↥({y}ᶜ : Set S))
      (θ : FreeGroup (Fin g × Fin 2) ≃* FundamentalGroup ↥({y}ᶜ : Set S) x')
      (c : Path x (x' : S)) (w : Path x' x'') (ℓ : Path x'' x''),
      IsOpenEmbedding e ∧ e 0 = y ∧
      (∀ t, (ℓ t : S) = e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) ∧
      θ (SurfaceWord.orientableWord g) =
        FundamentalGroup.fromPath (.mk ((w.trans ℓ).trans w.symm)) ∧
      ∀ j, FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x' (θ (FreeGroup.of j)) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath c (![a j.1, b j.1] j.2) := by
  have := hS.t2Space
  have hY := hasPlaneCharts_of_manifoldInterior_eq_univ hS.interior_eq_univ
  have := hY.locallyPathConnectedSpace
  have : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
  have := hab.nontrivial (by omega)
  have hπ : ∀ z : S, Nontrivial (FundamentalGroup S z) := fun z =>
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x z)).toEquiv.symm.nontrivial
  obtain ⟨g', y₀, φ, x₀, b₀, θ₀, w₀, ℓ₀, hφ, rfl, hb₀, hℓ₀, hθ₀⟩ := exists_centreMarking hS hSo hπ
  obtain ⟨hUc, hUsurj⟩ := isPathConnected_compl_point_and_surjective
    (hS.interior_eq_univ ▸ mem_univ (φ 0) : φ 0 ∈ manifoldInterior 2 S)
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  set incl : C(({φ 0}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the basis gives standard generators of the surface
  let A : Fin g' → FundamentalGroup S (x₀ : S) := fun k =>
    FundamentalGroup.map incl x₀ (θ₀ (FreeGroup.of (k, 0)))
  let B : Fin g' → FundamentalGroup S (x₀ : S) := fun k =>
    FundamentalGroup.map incl x₀ (θ₀ (FreeGroup.of (k, 1)))
  have hlift : (FreeGroup.lift fun p : Fin g' × Fin 2 => ![A p.1, B p.1] p.2) =
      (FundamentalGroup.map incl x₀).comp θ₀.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun ⟨k, l⟩ => ?_
    rw [FreeGroup.lift_apply_of]
    fin_cases l <;> rfl
  have hAB : CharacterVariety.IsStandardSurfaceGenerators A B := by
    refine ⟨?_, ?_⟩
    · rw [hlift, MonoidHom.coe_comp]
      exact (hUsurj x₀).comp θ₀.surjective
    · rw [hlift, ← MonoidHom.comap_ker, ker_map_compl_centre hY hφ hb₀ w₀ ℓ₀ hℓ₀, ← hθ₀]
      ext z
      rw [Subgroup.mem_comap]
      have h := congrArg (fun N : Subgroup _ => θ₀ z ∈ N) (Subgroup.map_normalClosure
        {SurfaceWord.orientableWord g'} θ₀.toMonoidHom θ₀.surjective)
      simp only [image_singleton] at h
      exact (iff_of_eq h).symm.trans (Subgroup.mem_map_iff_mem θ₀.injective)
  obtain ⟨eA, heA⟩ := hAB.exists_mulEquiv_presentedGroup
  obtain ⟨ea, hea⟩ := hab.exists_mulEquiv_presentedGroup
  obtain rfl : g' = g := hAB.genus_eq hab
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (x₀ : S) x))
  -- carried over by a homeomorphism
  have := hπ (x₀ : S)
  obtain ⟨h, q, hq⟩ := exists_homeomorph_inducing hS hS hSo hSo (eA.symm.trans ea)
  let K : ({φ 0}ᶜ : Set S) ≃ₜ ({h (φ 0)}ᶜ : Set S) := h.subtype fun z => by simp
  let Kc : C(({φ 0}ᶜ : Set S), ({h (φ 0)}ᶜ : Set S)) := K
  let θ : FreeGroup (Fin g' × Fin 2) ≃* FundamentalGroup ({h (φ 0)}ᶜ : Set S) (K x₀) :=
    θ₀.trans (MulEquiv.ofBijective (FundamentalGroup.map Kc x₀)
      (fundamentalGroup_map_bijective_of_homeomorph K x₀))
  refine ⟨h (φ 0), h ∘ φ ∘ Complex.orthonormalBasisOneI.repr.symm, K x₀, K b₀, θ, q.symm,
    w₀.map K.continuous, ℓ₀.map K.continuous,
    h.isOpenEmbedding.comp (hφ.comp
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isOpenEmbedding),
    by simp, fun t => ?_, ?_, fun j => ?_⟩
  · show h (ℓ₀ t : S) = h (φ (Complex.orthonormalBasisOneI.repr.symm _))
    rw [hℓ₀]
    refine congrArg (fun z => h (φ z))
      ((Complex.orthonormalBasisOneI.repr.symm_apply_eq).2 (PiLp.ext fun k => ?_)).symm
    fin_cases k
    · simpa using (Complex.exp_ofReal_mul_I_re (2 * Real.pi * t)).symm
    · simpa using (Complex.exp_ofReal_mul_I_im (2 * Real.pi * t)).symm
  · show FundamentalGroup.map Kc x₀ (θ₀ _) = _
    rw [hθ₀]
    show FundamentalGroup.fromPath
      (mk (((w₀.trans ℓ₀).trans w₀.symm).map K.continuous)) = _
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  · refine ((MulEquiv.eq_symm_apply _).2 ?_).trans (equivOfPath_symm q _).symm
    refine (congrArg _ ?_).trans ((hq _).trans (show ea (eA.symm
      (FundamentalGroup.map incl x₀ (θ₀ (FreeGroup.of j)))) = _ from ?_))
    · exact (fundamentalGroup_map_comp _ _ _).symm.trans
        (fundamentalGroup_map_comp (h : C(S, S)) incl (θ₀ (FreeGroup.of j)))
    · rw [show FundamentalGroup.map incl x₀ (θ₀ (FreeGroup.of j)) = ![A j.1, B j.1] j.2 from
          (DFunLike.congr_fun hlift (FreeGroup.of j)).symm.trans FreeGroup.lift_apply_of,
        ← heA, MulEquiv.symm_apply_apply, hea]

end CassonHeegaard

end Canon

end
