/-
Open embeddings of basics and the atlas of the target.
-/
import Canon.Lemmas.Topology.Conical.IsBasic
import Canon.Lemmas.Topology.Conical.AlongLocus

/-!
# Open embeddings of basics and the atlas of the target

Conical smoothness of an open embedding of basics is defined in the library by a recursion in the
charts of the source and of the target. Ayala, Francis and Tanaka describe it by the atlas of the
target: away from the cone-locus the embedding takes the charts of the source to members of that
atlas, and along the cone-locus it is conically `C^k` for every `k`. The two agree.

## Main results

* `Topology.isSmoothOpenEmbedding_iff_mem_charts`: an open embedding of basics is conically smooth
  exactly when it is in the atlas of the target.
* `Topology.isSmoothOpenEmbedding_iff_along`: the description of Ayala, Francis and Tanaka.
-/

open Set Filter

noncomputable section

namespace Topology

open ConicallySmoothStratifiedSpace

variable {Y Z : ConicallySmoothStratifiedSpace} [CompactSpace Y.carrier] [CompactSpace Z.carrier]
  {i j : ℕ} {f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
    EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier}

/-- The rank of the basic `ℝʲ × C(Z)` is one more than that of `Z`. -/
theorem ConicallySmoothStratifiedSpace.rank_euclideanCone [Fact (Z.rank ≠ ⊤)] :
    (euclideanCone j Z).rank = Z.rank + 1 :=
  (euclideanCone j Z).str.2.hasRank.unique (Z.str.2.hasRank.basic j)

/-- **An open embedding of basics is conically smooth exactly when it is in the atlas of the
target**, if the depth of the link of the source is at most that of the link of the target. For an
embedding that does not meet the cone-locus this is the whole condition. -/
theorem isSmoothOpenEmbedding_iff_mem_charts [hZ : Fact (Z.rank ≠ ⊤)] (hd : Y.rank ≤ Z.rank)
    (hf : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin i)) Y.toStratifiedSpace)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin j)) Z.toStratifiedSpace) f) :
    conicallySmoothLevel.IsSmoothOpenEmbedding Y.str Z.str (EuclideanSpace ℝ (Fin i))
      (EuclideanSpace ℝ (Fin j)) f ↔
    (⟨i, Y.toStratifiedSpace, Y.str, f⟩ :
      BasicChart ConicallySmoothStructure (euclideanCone j Z).toStratifiedSpace) ∈
        (euclideanCone j Z).charts :=
  ⟨fun h => (euclideanCone j Z).str.comp_mem_charts (identityChart_mem_euclideanCone j Z) i Y.str
      ‹_› (((ENat.lt_add_one_iff hZ.out).2 hd).trans_eq rank_euclideanCone.symm) f hf h,
    fun h => (euclideanCone j Z).str.transition h (identityChart_mem_euclideanCone j Z) f rfl⟩

omit [CompactSpace Y.carrier] [CompactSpace Z.carrier] in
/-- If a map between two basics in a stratified space meets the cone-locus, exactly the points of
the cone-locus go there. -/
theorem IsStratifiedOpenEmbedding.snd_eq_apex_iff_of_comp {M P : Type} [TopologicalSpace M]
    [PartialOrder P] {t : C(M, WithUpper P)}
    {φ : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier → M}
    {ψ : EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier → M}
    (hφ : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin i)) Y.toStratifiedSpace) t φ)
    (hψ : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin j)) Z.toStratifiedSpace) t ψ)
    (hf : ψ ∘ f = φ) (hl : ∃ x, (f x).2 = OpenCone.apex)
    (x : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier) :
    (f x).2 = OpenCone.apex ↔ x.2 = OpenCone.apex := by
  obtain ⟨x₀, hx₀⟩ := hl
  obtain ⟨-, F, hF, -⟩ := id hφ
  obtain ⟨-, G, hG, -⟩ := id hψ
  have hFt : ∀ x, t (φ x) = F.base (Y.toStratifiedSpace.openConeStrat x.2) := fun x =>
    hF ▸ F.comm x
  have hGt : ∀ z, t (ψ z) = G.base (Z.toStratifiedSpace.openConeStrat z.2) := fun z =>
    hG ▸ G.comm z
  have hf' : ∀ x, t (ψ (f x)) = t (φ x) := fun x => congrArg t (congrFun hf x)
  -- the cone-loci are in the same stratum
  have hbot : F.base (WithUpper.toUpper ⊥) = G.base (WithUpper.toUpper ⊥) := by
    refine le_antisymm ?_ ?_
    · have h := monotone_of_continuous_withUpper F.base.continuous
        (show WithUpper.toUpper ⊥ ≤ Y.toStratifiedSpace.openConeStrat x₀.2 from
          (bot_le : ⊥ ≤ WithUpper.ofUpper (Y.toStratifiedSpace.openConeStrat x₀.2)))
      rw [← hFt, ← hf', hGt, hx₀] at h
      exact h
    · have h := monotone_of_continuous_withUpper G.base.continuous
        (show WithUpper.toUpper ⊥ ≤ Z.toStratifiedSpace.openConeStrat
          (f (x.1, OpenCone.apex)).2 from
          (bot_le : ⊥ ≤ WithUpper.ofUpper (Z.toStratifiedSpace.openConeStrat _)))
      rw [← hGt, hf', hFt] at h
      exact h
  constructor
  · intro h
    refine hφ.snd_eq_apex (p := x.1) ?_
    rw [← hf', hGt, h, hFt]
    exact hbot.symm
  · intro h
    refine hψ.snd_eq_apex (p := (f x).1) ?_
    rw [hf', hFt, h, hGt]
    exact hbot

omit [CompactSpace Y.carrier] [CompactSpace Z.carrier] in
/-- If an open embedding of basics meets the cone-locus, exactly the points of the cone-locus go
there. -/
theorem IsStratifiedOpenEmbedding.snd_eq_apex_iff
    (hf : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin i)) Y.toStratifiedSpace)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin j)) Z.toStratifiedSpace) f)
    (hl : ∃ x, (f x).2 = OpenCone.apex) (x : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier) :
    (f x).2 = OpenCone.apex ↔ x.2 = OpenCone.apex :=
  hf.snd_eq_apex_iff_of_comp
    ⟨.id, ⟨ContinuousMap.id _, ContinuousMap.id _, fun _ => rfl⟩, rfl, fun _ _ _ _ h => h⟩ rfl hl x

/-- Along the cone-locus a conically smooth open embedding of basics, if exactly the points of the
cone-locus go there, is conically `C^k` for every `k`, and so is its inverse. -/
theorem contDiffAlong_of_isSmoothOpenEmbedding
    (h : conicallySmoothLevel.IsSmoothOpenEmbedding Y.str Z.str (EuclideanSpace ℝ (Fin i))
      (EuclideanSpace ℝ (Fin j)) f)
    (hapex : ∀ x, (f x).2 = OpenCone.apex ↔ x.2 = OpenCone.apex) :
    (∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin j)) univ f) ∧
    ∀ h, Function.LeftInverse h f → ∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin j))
      (EuclideanSpace ℝ (Fin i)) (range f) h := by
  refine ⟨fun k => ?_, fun g hg k => ?_⟩
  · refine ConicallyContDiffAlong.of_local isOpen_univ h.1.continuous.continuousOn fun p _ => ?_
    have hs := h.2.1
    rw [ConicalLevel.SmoothOn.eq_1] at hs
    obtain ⟨W, hW, hpW, hA⟩ := hs.2.1 p trivial ((hapex _).2 rfl)
    exact ⟨W, hW, hpW, hA k⟩
  · have hs := h.2.2 g hg
    refine ConicallyContDiffAlong.of_local h.1.isOpen_range hs.continuousOn fun p hp => ?_
    rw [ConicalLevel.SmoothOn.eq_1] at hs
    obtain ⟨x, hx⟩ := id hp
    obtain ⟨W, hW, hpW, hA⟩ := hs.2.1 p hp (by
      rw [← hx, hg x]
      exact (hapex x).1 (congrArg Prod.snd hx))
    exact ⟨W, hW, hpW, hA k⟩

omit [CompactSpace Y.carrier] [CompactSpace Z.carrier] in
/-- An open embedding of basics that takes exactly the points of the cone-locus to the cone-locus
is conically smooth if it is so in the charts of the source off the cone-locus, and it and its
inverse are conically `C^k` along the cone-locus for every `k`. -/
theorem isSmoothOpenEmbedding_of_along (hf : IsOpenEmbedding f)
    (hapex : ∀ x, (f x).2 = OpenCone.apex ↔ x.2 = OpenCone.apex)
    (hψ : ∀ ψ ∈ Y.charts, ∃ (n : ℕ) (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
        EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)),
      conicallySmoothLevel.IsSmoothOpenEmbedding ψ.str Z.str (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin j)) fun z => f (ψ.coneChart _ (e z.1, z.2)))
    (hk : ∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin j))
      univ f)
    (hk' : ∀ h, Function.LeftInverse h f → ∀ k, ConicallyContDiffAlong k
      (EuclideanSpace ℝ (Fin j)) (EuclideanSpace ℝ (Fin i)) (range f) h) :
    conicallySmoothLevel.IsSmoothOpenEmbedding Y.str Z.str (EuclideanSpace ℝ (Fin i))
      (EuclideanSpace ℝ (Fin j)) f := by
  have hψ' : ∀ ψ ∈ Y.charts, conicallySmoothLevel.IsSmoothOpenEmbedding ψ.str Z.str
      (EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) (EuclideanSpace ℝ (Fin j))
      (f ∘ ψ.coneChart _) := fun ψ hψY => by
    have := Y.str.compactSpace_link hψY
    obtain ⟨n, e, hT⟩ := hψ ψ hψY
    have hE : conicallySmoothLevel.IsSmoothOpenEmbedding ψ.str ψ.str
        (EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim))
        (EuclideanSpace ℝ (Fin n)) (fun x => (e.symm x.1, x.2)) :=
      ⟨e.symm.toHomeomorph.isOpenEmbedding.prodMap .id,
        Conical.smoothOn_base ψ.str isOpen_univ e.symm.contDiff.contDiffOn (mapsTo_univ _ _),
        fun h hh => (Conical.smoothOn_base ψ.str isOpen_univ e.contDiff.contDiffOn
          (mapsTo_univ _ _)).congr fun x _ => by
            have h' : h (e.symm (e x.1), x.2) = (e x.1, x.2) := hh (e x.1, x.2)
            rwa [e.symm_apply_apply] at h'⟩
    have h := isSmoothOpenEmbedding_comp hT hE
    have he : (fun z => f (ψ.coneChart _ (e z.1, z.2))) ∘ (fun x => (e.symm x.1, x.2)) =
        f ∘ ψ.coneChart _ := funext fun x => by
      simp only [Function.comp_apply, e.apply_symm_apply]
    exact he ▸ h
  have hin : ∀ g, Function.LeftInverse g f → ∀ ψ ∈ Y.charts, ∀ k,
      EqOn (ψ.coneChart (EuclideanSpace ℝ (Fin i)) ∘ k) g
        (range f ∩ g ⁻¹' range (ψ.coneChart (EuclideanSpace ℝ (Fin i)))) →
      conicallySmoothLevel.SmoothOn Z.str ψ.str (EuclideanSpace ℝ (Fin j))
        (EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim))
        (range f ∩ g ⁻¹' range (ψ.coneChart (EuclideanSpace ℝ (Fin i)))) k :=
    fun g hg ψ hψ k hkψ => by
      have hψi := (isOpenEmbedding_coneChart ψ (Y.str.isOpenEmbedding_map hψ)
        (EuclideanSpace ℝ (Fin i))).injective
      refine ((hψ' ψ hψ).2.2 k fun x => hψi ?_).mono ?_
      · exact (hkψ ⟨mem_range_self _, x, (hg _).symm⟩).trans (hg _)
      · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
        exact ⟨y, congrArg f (hy.trans (hg x))⟩
  refine ⟨hf, ?_, fun g hg => ?_⟩
  · rw [ConicalLevel.SmoothOn.eq_1]
    refine ⟨hf.continuous.continuousOn, fun p _ _ => ⟨univ, isOpen_univ, trivial, fun k =>
      (hk k).mono (subset_univ _)⟩, fun ψ hψ => (hψ' ψ hψ).2.1, fun χ hχ h hh => ?_⟩
    have hemb := isOpenEmbedding_coneChart χ (Z.str.isOpenEmbedding_map hχ)
      (EuclideanSpace ℝ (Fin j))
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      (hf.continuous.continuousOn.congr hh)) (fun p hp => ?_) fun η hη => ?_
    · obtain ⟨x, hx⟩ := hp.2
      exact χ.snd_coneChart_ne_apex x (hx ▸ (hapex _).2 rfl)
    · have h' := (hψ' η hη).2.1
      rw [ConicalLevel.SmoothOn.eq_1] at h'
      exact h'.2.2.2 χ hχ (h ∘ η.coneChart _) fun y hy => hh hy
  · rw [ConicalLevel.SmoothOn.eq_1]
    refine ⟨(hk' g hg 0).continuousOn, fun p _ _ => ⟨univ, isOpen_univ, trivial, fun k =>
      (hk' g hg k).mono inter_subset_left⟩, fun χ hχ => ?_, hin g hg⟩
    have hemb := isOpenEmbedding_coneChart χ (Z.str.isOpenEmbedding_map hχ)
      (EuclideanSpace ℝ (Fin j))
    refine ConicalLevel.SmoothOn.of_target ((hk' g hg 0).continuousOn.comp
      hemb.continuous.continuousOn fun x hx => hx) (fun x hx hx' => ?_) fun ψ hψ =>
        ⟨coneCoordinates ψ g ∘ χ.coneChart _, fun x hx => eqOn_coneCoordinates ψ g hx.2, ?_⟩
    · obtain ⟨y, hy⟩ := hx
      refine χ.snd_coneChart_ne_apex x ?_
      rw [← hy]
      refine (hapex y).2 ?_
      have h' := hx'
      rw [Function.comp_apply, ← hy, hg y] at h'
      exact h'
    · have h' := hin g hg ψ hψ (coneCoordinates ψ g) fun x hx => eqOn_coneCoordinates ψ g hx.2
      rw [ConicalLevel.SmoothOn.eq_1] at h'
      exact h'.2.2.1 χ hχ

/-- **Conically smooth open embeddings of basics in the words of Ayala, Francis and Tanaka.** Let
`f` be an open embedding of stratified spaces of `ℝⁱ × C(Y)` into `ℝʲ × C(Z)` which meets the
cone-locus, the depth of `Y` being at most that of `Z`. It is a conically smooth isomorphism onto
its image exactly when

* away from the cone-locus: for every chart `ψ : ℝᵏ × C(W) → Y` of the atlas of `Y` the open
  embedding `ℝⁱ × (0, ∞) × ℝᵏ × C(W) → ℝⁱ × C(Y) → ℝʲ × C(Z)`, the half-line being read as the
  line, is in the atlas of the target;
* along the cone-locus: `f` is conically `C^k` for every `k`, and so is its inverse.

The members of the first item have their images off the cone-locus, so they belong to the atlas of
the complement of the cone-locus, which has the depth of `Z`. -/
theorem isSmoothOpenEmbedding_iff_along [Fact (Z.rank ≠ ⊤)] (hd : Y.rank ≤ Z.rank)
    (hf : IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin i)) Y.toStratifiedSpace)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin j)) Z.toStratifiedSpace) f)
    (hl : ∃ x, (f x).2 = OpenCone.apex) :
    conicallySmoothLevel.IsSmoothOpenEmbedding Y.str Z.str (EuclideanSpace ℝ (Fin i))
      (EuclideanSpace ℝ (Fin j)) f ↔
    (∀ ψ ∈ Y.charts, ∀ e : EuclideanSpace ℝ (Fin (i + 1 + ψ.dim)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim),
      (⟨i + 1 + ψ.dim, ψ.link, ψ.str, fun z => f (ψ.coneChart _ (e z.1, z.2))⟩ :
        BasicChart ConicallySmoothStructure (euclideanCone j Z).toStratifiedSpace) ∈
          (euclideanCone j Z).charts) ∧
    (∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin j)) univ f) ∧
    ∀ h, Function.LeftInverse h f → ∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin j))
      (EuclideanSpace ℝ (Fin i)) (range f) h := by
  have hapex := hf.snd_eq_apex_iff hl
  refine ⟨fun h => ⟨fun ψ hψ e => ?_, contDiffAlong_of_isSmoothOpenEmbedding h hapex⟩,
    fun ⟨hmem, hk, hk'⟩ => isSmoothOpenEmbedding_of_along hf.1 hapex (fun ψ hψ => ?_) hk hk'⟩
  · obtain ⟨hσ, hσs⟩ := Y.str.isSmoothOpenEmbedding_coneChart_comp hψ e
    exact (euclideanCone j Z).str.comp_mem_charts (identityChart_mem_euclideanCone j Z) _ ψ.str
      (Y.str.compactSpace_link hψ) ((((Y.str.rank_lt_of_mem hψ).trans_le hd).trans_le
        le_self_add).trans_eq rank_euclideanCone.symm) _ (hf.comp hσs) (isSmoothOpenEmbedding_comp h hσ)
  · let e : EuclideanSpace ℝ (Fin (i + 1 + ψ.dim)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [add_assoc])
    exact ⟨_, e, (euclideanCone j Z).str.transition (hmem ψ hψ e)
      (identityChart_mem_euclideanCone j Z) _ rfl⟩

end Topology
