/-
Complements of the cores of tubes in simply connected spaces, and of the spheres of a surgery.
-/
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Complements of the cores of a simultaneous surgery

Removing the core of a tube whose normal fibre has dimension at least three keeps a space simply
connected.  So the complement of the spheres of a simultaneous surgery on circles in a simply
connected bordism is simply connected.

## Main results

* `SimplyConnectedFour.exists_leftInverse_compl_core`: the group of the complement of a core.
* `SimplyConnectedFour.isSimplyConnected_compl_core`: one tube.
* `SimplyConnectedFour.isSimplyConnected_compl_cores`: finitely many disjoint tubes.
* `SimplyConnectedFour.IsSurgerySystem.isSimplyConnected_compl_sphereCores`: the spheres of a
  surgery.
-/

open Set Function Topology
open HandleCalculus.Wall (CircleModel SphereModel)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {X E C : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace C] [CompactSpace C] [PathConnectedSpace C]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [PathConnectedSpace C] in
/-- The core of a tube about a compact space is closed. -/
theorem isClosed_core {T : E × C → X} (hT : IsOpenEmbedding T) :
    IsClosed (range fun c => T (0, c)) :=
  (isCompact_range (hT.continuous.comp (continuous_const.prodMk continuous_id))).isClosed

/-- **Removing the core of a tube with fibre of dimension at least three** from a path connected
space leaves a path connected space, whose group is a retract of that of the whole. -/
theorem exists_leftInverse_compl_core [PathConnectedSpace X] (hE : 2 < Module.finrank ℝ E)
    {T : E × C → X} (hT : IsOpenEmbedding T) :
    IsPathConnected (range fun c => T (0, c))ᶜ ∧ ∃ (x₀ : ↥(range fun c => T (0, c))ᶜ)
      (h : FundamentalGroup X x₀ →* FundamentalGroup ↥(range fun c => T (0, c))ᶜ x₀), ∀ a,
        h (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀ a) = a := by
  set U : Set X := (range fun c => T (0, c))ᶜ
  set V : Set X := range T
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  have hP : IsSimplyConnected ((univ : Set E) \ {0}) :=
    convex_univ.isSimplyConnected_diff_singleton hE isOpen_univ (mem_univ _)
  have hUo : IsOpen U := (isClosed_core hT).isOpen_compl
  have hVo : IsOpen V := hT.isOpen_range
  have hmem : ∀ p, T p ∈ U ↔ p.1 ≠ 0 := fun p => by
    refine ⟨fun h hp => h ⟨p.2, congrArg T (Prod.ext hp.symm rfl)⟩, fun h => ?_⟩
    rintro ⟨c, hc⟩
    exact h (congrArg Prod.fst (hT.injective hc)).symm
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x =>
    (em (x ∈ V)).elim Or.inr fun h => Or.inl fun ⟨c, hc⟩ => h ⟨_, hc⟩
  have hI : U ∩ V = T '' (((univ : Set E) \ {0}) ×ˢ (univ : Set C)) := by
    ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      exact ⟨p, ⟨⟨trivial, (hmem p).1 hx⟩, trivial⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hmem p).2 hp.1.2, mem_range_self p⟩
  have hVc : IsPathConnected V := isPathConnected_range hT.continuous
  have hIc : IsPathConnected (U ∩ V) := hI ▸
    (hP.isPathConnected.prod isPathConnected_univ).image hT.continuous
  have hUc : IsPathConnected U := isPathConnected_of_isOpen_union_of_inter hUo hVo hUV hIc
  obtain ⟨c₀⟩ := (inferInstance : Nonempty C)
  set x₀ := T (e₀, c₀)
  have hx₀U : x₀ ∈ U := (hmem _).2 he₀
  have hx₀V : x₀ ∈ V := mem_range_self _
  -- the tube retracts onto a parallel of its core, which lies off the core
  let ι : (C(↥V, C)) := ⟨fun y => (hT.isEmbedding.toHomeomorph.symm y).2,
    continuous_snd.comp hT.isEmbedding.toHomeomorph.symm.continuous⟩
  let r : C(↥V, ↥U) := ⟨fun y => ⟨T (e₀, ι y), (hmem _).2 he₀⟩,
    (hT.continuous.comp (continuous_const.prodMk ι.continuous)).subtype_mk _⟩
  have hι : ∀ p, ι ⟨T p, mem_range_self p⟩ = p.2 := fun p => by
    show (hT.isEmbedding.toHomeomorph.symm (hT.isEmbedding.toHomeomorph p)).2 = p.2
    rw [Homeomorph.symm_apply_apply]
  have hr₀ : r ⟨x₀, hx₀V⟩ = ⟨x₀, hx₀U⟩ := Subtype.ext (by
    show T (e₀, ι ⟨T (e₀, c₀), _⟩) = T (e₀, c₀)
    rw [hι])
  obtain ⟨h, ⟨h1, -⟩, -⟩ := FundamentalGroup.existsUnique_monoidHom_of_isOpen_union hUo hVo hUV
    hUc hVc hIc hx₀U hx₀V (MonoidHom.id _)
    ((FundamentalGroup.mapOfEq r hr₀)) (fun q => by
      induction q using Quotient.inductionOn with
      | _ γ =>
        -- the loop in the punctured tube, in the coordinates of the tube
        let σ : C(↥(U ∩ V), ↥((univ : Set E) \ {0})) :=
          ⟨fun y => ⟨(hT.isEmbedding.toHomeomorph.symm ⟨y, y.2.2⟩).1, trivial, by
            have h := (hmem (hT.isEmbedding.toHomeomorph.symm ⟨y, y.2.2⟩)).1
            refine h ?_
            have e : T (hT.isEmbedding.toHomeomorph.symm ⟨y, y.2.2⟩) = (y : X) :=
              congrArg Subtype.val (hT.isEmbedding.toHomeomorph.apply_symm_apply ⟨y, y.2.2⟩)
            rw [e]
            exact y.2.1⟩,
            (continuous_fst.comp (hT.isEmbedding.toHomeomorph.symm.continuous.comp
              (continuous_subtype_val.subtype_mk fun y => y.2.2))).subtype_mk _⟩
        let τ : C(↥(U ∩ V), C) := ι.comp (ContinuousMap.inclusion inter_subset_right)
        let K : C(↥((univ : Set E) \ {0}) × C, ↥U) :=
          ⟨fun p => ⟨T ((p.1 : E), p.2), (hmem _).2 p.1.2.2⟩,
            (hT.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
              continuous_snd)).subtype_mk _⟩
        have hsc : SimplyConnectedSpace ↥((univ : Set E) \ {0}) := hP
        have hflat : (γ.map σ.continuous).Homotopic (Path.refl _) :=
          SimplyConnectedSpace.paths_homotopic _ _
        have hK : ∀ y : ↥(U ∩ V), K (σ y, τ y) = ⟨y, y.2.1⟩ := fun y => Subtype.ext
          (congrArg Subtype.val
            (hT.isEmbedding.toHomeomorph.apply_symm_apply ⟨y, y.2.2⟩) :)
        have hσ₀ : (σ ⟨x₀, hx₀U, hx₀V⟩ : E) = e₀ :=
          (congrArg Prod.fst (hT.isEmbedding.toHomeomorph.symm_apply_apply (e₀, c₀)) :)
        obtain ⟨H⟩ := hflat
        refine Eq.trans ?_ (FundamentalGroup.mapOfEq_apply _ hr₀ _).symm
        refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ⟨
          { toFun := fun p => K (H p, τ (γ p.2))
            continuous_toFun := K.continuous.comp (H.continuous.prodMk
              (τ.continuous.comp (γ.continuous.comp continuous_snd)))
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun t y hy => ?_ }⟩)
        · show K (H (0, t), τ (γ t)) = _
          rw [H.apply_zero]
          exact hK (γ t)
        · show K (H (1, t), τ (γ t)) = _
          rw [H.apply_one]
          exact Subtype.ext (congrArg (fun v => T (v, τ (γ t))) hσ₀)
        · rcases hy with rfl | rfl
          · show K (H (t, 0), τ (γ 0)) = _
            rw [H.source]
            exact (congrArg (fun z => K (σ z, τ (γ 0))) γ.source).symm.trans (hK (γ 0))
          · show K (H (t, 1), τ (γ 1)) = _
            rw [H.target]
            exact (congrArg (fun z => K (σ z, τ (γ 1))) γ.target).symm.trans (hK (γ 1)))
  exact ⟨hUc, ⟨x₀, hx₀U⟩, h, DFunLike.congr_fun h1⟩

/-- Removing the core of a tube with fibre of dimension at least three from a simply connected
space leaves a simply connected space. -/
theorem isSimplyConnected_compl_core [SimplyConnectedSpace X] (hE : 2 < Module.finrank ℝ E)
    {T : E × C → X} (hT : IsOpenEmbedding T) :
    IsSimplyConnected (range fun c => T (0, c))ᶜ := by
  obtain ⟨hUc, x₀, h, h1⟩ := exists_leftInverse_compl_core hE hT
  have htriv : ∀ a, a = (1 : FundamentalGroup ↥(range fun c => T (0, c))ᶜ x₀) := fun a => by
    rw [← h1 a, Subsingleton.elim (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range fun c => T (0, c))ᶜ, X)) x₀ a) 1, map_one]
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have hsub : Subsingleton (FundamentalGroup ↥(range fun c => T (0, c))ᶜ x) := by
    have : Subsingleton (FundamentalGroup ↥(range fun c => T (0, c))ᶜ x₀) :=
      ⟨fun a b => (htriv a).trans (htriv b).symm⟩
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x₀ x)).symm.toEquiv.subsingleton
  exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))))

/-- **Removing the cores of disjoint tubes** with fibres of dimension at least three from a simply
connected space leaves a simply connected space. -/
theorem isSimplyConnected_compl_cores [SimplyConnectedSpace X] (hE : 2 < Module.finrank ℝ E) :
    ∀ {n : ℕ} {T : Fin n → E × C → X}, (∀ i, IsOpenEmbedding (T i)) →
      (Pairwise fun i j => Disjoint (range (T i)) (range (T j))) →
      IsSimplyConnected (⋃ i, range fun c => T i (0, c))ᶜ := by
  intro n
  induction n with
  | zero =>
    intro T _ _
    rw [iUnion_of_empty, compl_empty]
    exact (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
  | succ n ih =>
    intro T hT hd
    set O : Set X := (⋃ i : Fin n, range fun c => T i.succ (0, c))ᶜ
    have hO : SimplyConnectedSpace ↥O :=
      ih (fun i => hT i.succ) fun i j hij => hd fun e => hij (Fin.succ_injective _ e)
    have hOo : IsOpen O :=
      (isClosed_iUnion_of_finite fun i : Fin n => isClosed_core (hT i.succ)).isOpen_compl
    have hin : ∀ p, T 0 p ∈ O := fun p hp => by
      obtain ⟨i, c, hc⟩ := mem_iUnion.1 hp
      exact disjoint_left.1 (hd (Fin.succ_ne_zero i)) ⟨_, hc⟩ (mem_range_self p)
    let T₀ : E × C → ↥O := fun p => ⟨T 0 p, hin p⟩
    have hT₀ : IsOpenEmbedding T₀ :=
      IsOpenEmbedding.of_comp T₀ hOo.isOpenEmbedding_subtypeVal (hT 0)
    have h := isSimplyConnected_compl_core hE hT₀
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image] at h
    convert h using 1
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_range, mem_image, T₀]
    constructor
    · intro hx
      exact ⟨⟨x, fun hc => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 hc
          exact hx ⟨i.succ, hi⟩⟩,
        fun ⟨c, hc⟩ => hx ⟨0, c, congrArg Subtype.val hc⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩ ⟨i, c, hc⟩
      induction i using Fin.cases with
      | zero => exact hy ⟨c, Subtype.ext hc⟩
      | succ i => exact y.2 (mem_iUnion.2 ⟨i, c, hc⟩)

variable {A B : BordismB.ClosedOrientedManifold 3} {n : ℕ} {Z W : BordismB A B}
  {U : Fin n → CircleModel → Z.carrier} {G : Fin n → SphereModel → W.carrier}
  {K : Z.carrier → W.carrier}

/-- The map of a simultaneous surgery is a homeomorphism of the complements of the cores. -/
theorem IsSurgerySystem.exists_homeomorph_compl [Nonempty Z.carrier]
    (h : IsSurgerySystem Z W U G K) :
    ∃ Φ : ↥(circleCores U)ᶜ ≃ₜ ↥(sphereCores G)ᶜ, ∀ x, (Φ x : W.carrier) = K x := by
  obtain ⟨k, hk⟩ := h.exists_inverse
  refine ⟨⟨⟨fun x => ⟨K x, h.apply_notMem x.2⟩, fun y => ⟨k y, (hk y y.2).1⟩, fun x => ?_,
    fun y => Subtype.ext (hk y y.2).2.1⟩, ?_, ?_⟩, fun x => rfl⟩
  · exact Subtype.ext (h.injOn (hk _ (h.apply_notMem x.2)).1 x.2
      (hk _ (h.apply_notMem x.2)).2.1)
  · exact (continuousOn_iff_continuous_domRestrict.1 fun x hx =>
      (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt).subtype_mk _
  · exact (continuousOn_iff_continuous_domRestrict.1 fun y hy =>
      (hk y hy).2.2.1.contMDiffAt.continuousAt.continuousWithinAt).subtype_mk _

/-- **The complement of the spheres** of a simultaneous surgery in a simply connected bordism is
simply connected. -/
theorem IsSurgerySystem.isSimplyConnected_compl_sphereCores [SimplyConnectedSpace Z.carrier]
    (h : IsSurgerySystem Z W U G K) : IsSimplyConnected (sphereCores G)ᶜ := by
  have : Nonempty Z.carrier := inferInstance
  obtain ⟨Φ, -⟩ := h.exists_homeomorph_compl
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : SimplyConnectedSpace ↥(circleCores U)ᶜ :=
    isSimplyConnected_compl_cores (by rw [finrank_euclideanSpace_fin]; norm_num)
      (fun i => (h.circleTube i).isOpenEmbedding) h.disjoint_circles
  exact Φ.symm.toHomotopyEquiv.simplyConnectedSpace

end SimplyConnectedFour

end
