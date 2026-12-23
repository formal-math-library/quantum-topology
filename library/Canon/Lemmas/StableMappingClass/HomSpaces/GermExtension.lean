/-
Embeddings of a compact manifold in a slab with a prescribed germ along a closed set.
-/
import Canon.Lemmas.Manifold.EmbeddingExtension
import Canon.Lemmas.StableMappingClass.Classifying.Padding

/-!
# Embeddings in a slab with a prescribed germ

A compact manifold embeds in a slab of some `ℝ^N × ℝ` with a germ prescribed along a closed set:
the germ is cut off, and the extra coordinates carry the cut-off and a Whitney embedding times it.

## Main results

* `StableMappingClass.HomSpaces.exists_slab_embedding_eq_nhdsSet`
-/

open Set Filter Topology Function
open HigherBord (extendZero)
open StableMappingClass.Classifying (padTo padTo_apply)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

/-- The differential of a map after a linear map. -/
theorem mfderiv_clm_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {f : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (v : TangentSpace I x) :
    id (α := W) (mfderiv I 𝓘(ℝ, W) (fun y => L (f y)) x v) =
      L (id (α := V) (mfderiv I 𝓘(ℝ, V) f x v)) :=
  DFunLike.congr_fun ((L.hasMFDerivAt (x := f x)).comp x hf.hasMFDerivAt).mfderiv v

/-- The coordinates of a cut-off germ and of the extra vectors side by side. -/
def appendCoords (r n : ℕ) :
    ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] (Fin (r + (n + 1)) → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (Fin.append v.1.1 (Fin.cons v.2.1 fun i => v.2.2 i), v.1.2)
      map_add' := fun u v => Prod.ext (funext fun i => Fin.addCases
        (fun i => by simp) (fun i => Fin.cases (by simp) (fun i => by simp) i) i) rfl
      map_smul' := fun t v => Prod.ext (funext fun i => Fin.addCases
        (fun i => by simp) (fun i => Fin.cases (by simp) (fun i => by simp) i) i) rfl }

/-- The value of the coordinates side by side. -/
theorem appendCoords_apply {r n : ℕ} (v : ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n))) :
    appendCoords r n v = (Fin.append v.1.1 (Fin.cons v.2.1 fun i => v.2.2 i), v.1.2) :=
  rfl

/-- The coordinates side by side determine the vectors. -/
theorem injective_appendCoords (r n : ℕ) : Injective (appendCoords r n) := fun u v h => by
  rw [appendCoords_apply, appendCoords_apply, Prod.ext_iff] at h
  refine Prod.ext (Prod.ext (funext fun i => ?_) h.2) (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · simpa using congrFun h.1 (Fin.castAdd (n + 1) i)
  · simpa using congrFun h.1 (Fin.natAdd r 0)
  · simpa using congrFun h.1 (Fin.natAdd r i.succ)

/-- A germ cut off by `ρ`, with `1 - ρ` and an immersion times it, immerses at a point if the germ
does so where `ρ` is one. -/
theorem eq_zero_of_mfderiv_cutoff_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {r n : ℕ} {G : M → (Fin r → ℝ) × ℝ} {c : (Fin r → ℝ) × ℝ} {ρ : M → ℝ}
    {w : M → EuclideanSpace ℝ (Fin n)}
    (hρs : ContMDiff I 𝓘(ℝ) ∞ ρ) (hw : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ w)
    (hF₀ : ContMDiff I 𝓘(ℝ, ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n))) ∞
      fun x => (ρ x • (G x - c) + c, (1 - ρ x, (1 - ρ x) • w x)))
    {x : M} (hwd : Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) w x))
    (hGx : ρ x = 1 → MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × ℝ) G x ∧
      Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × ℝ) G x))
    {v : TangentSpace I x} (hv0 : id (α := ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n)))
      (mfderiv I 𝓘(ℝ, ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n)))
        (fun x => (ρ x • (G x - c) + c, (1 - ρ x, (1 - ρ x) • w x))) x v) = 0) : v = 0 := by
  have hQ : ContMDiff I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
      fun x => (1 - ρ x, (1 - ρ x) • w x) :=
    (contMDiff_const.sub hρs).prodMk_space ((contMDiff_const.sub hρs).smul hw)
  have hg0 := (mfderiv_clm_comp_apply (ContinuousLinearMap.fst ℝ ((Fin r → ℝ) × ℝ)
    (ℝ × EuclideanSpace ℝ (Fin n))) (hF₀.mdifferentiableAt (x := x) (by simp)) v).trans
    (congrArg Prod.fst hv0)
  have hQd := (mfderiv_clm_comp_apply (ContinuousLinearMap.snd ℝ ((Fin r → ℝ) × ℝ)
    (ℝ × EuclideanSpace ℝ (Fin n))) (hF₀.mdifferentiableAt (x := x) (by simp)) v).trans
    (congrArg Prod.snd hv0)
  have hρd : mfderiv I 𝓘(ℝ) (fun y => 1 - ρ y) x v = 0 :=
    (mfderiv_clm_comp_apply (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)))
      (hQ.mdifferentiableAt (x := x) (by simp)) v).trans (congrArg Prod.fst hQd)
  by_cases h0 : 1 - ρ x = 0
  · have h1 : ρ x = 1 := (sub_eq_zero.1 h0).symm
    obtain ⟨hGd, himm⟩ := hGx h1
    have hρ' : mfderiv I 𝓘(ℝ) ρ x v = 0 := by
      have := ((hasMFDerivAt_const (1 : ℝ) x).sub
        (hρs.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv
      have h := (DFunLike.congr_fun this v).symm.trans hρd
      exact neg_eq_zero.1 ((zero_sub _).symm.trans h)
    have hGc : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × ℝ) (fun y => G y - c) x :=
      hGd.sub mdifferentiableAt_const
    have hρx : MDifferentiableAt I 𝓘(ℝ) ρ x := hρs.mdifferentiableAt (by simp)
    have hdd : id (α := (Fin r → ℝ) × ℝ)
        (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × ℝ) (fun y => G y - c) x v) =
        id (α := (Fin r → ℝ) × ℝ) (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × ℝ) G x v) :=
      (DFunLike.congr_fun (hGd.hasMFDerivAt.sub (hasMFDerivAt_const c x)).mfderiv v).trans
        (sub_zero _)
    have hG₀d := ((MDifferentiableAt.smul hρx hGc).hasMFDerivAt.add
      (hasMFDerivAt_const c x)).mfderiv
    refine himm ?_
    rw [map_zero]
    refine Eq.trans ?_ ((DFunLike.congr_fun hG₀d v).symm.trans hg0)
    show id (α := (Fin r → ℝ) × ℝ) (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × ℝ) G x v) =
      id (α := (Fin r → ℝ) × ℝ)
        (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × ℝ) (fun y => ρ y • (G y - c)) x v) + 0
    rw [show id (α := (Fin r → ℝ) × ℝ)
      (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × ℝ) (fun y => ρ y • (G y - c)) x v) = _
      from Manifold.mfderiv_smul_apply_of_eq_zero hρx hGc hρ', h1, one_smul]
    exact ((add_zero _).trans hdd).symm
  · refine hwd ?_
    rw [map_zero]
    have h := (mfderiv_clm_comp_apply (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))
      (hQ.mdifferentiableAt (x := x) (by simp)) v).trans (congrArg Prod.snd hQd)
    have h' := Manifold.mfderiv_smul_apply_of_eq_zero
      ((contMDiff_const.sub hρs).mdifferentiableAt (by simp))
      (hw.mdifferentiableAt (x := x) (by simp)) hρd
    exact (smul_eq_zero.1 (h'.symm.trans h)).resolve_left h0

/-- A compact manifold embeds in a slab with a prescribed germ along a closed set. -/
theorem exists_slab_embedding_eq_nhdsSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] {r : ℕ} {B U : Set M} (hB : IsClosed B) (hU : IsOpen U) (hBU : B ⊆ U)
    {G : M → (Fin r → ℝ) × ℝ} (hG : ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ G U)
    (hinj : InjOn G U) (himm : ∀ x ∈ U, Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × ℝ) G x))
    {a b : ℝ} (hab : a < b) (hGt : ∀ x ∈ U, (G x).2 ∈ Icc a b)
    (hGint : ∀ x ∈ U, x ∉ B → (G x).2 ∈ Ioo a b) :
    ∃ (N : ℕ) (F : M → (Fin N → ℝ) × ℝ), r ≤ N ∧ ContMDiff I 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ F ∧
      Injective F ∧ (∀ x, Injective (mfderiv I 𝓘(ℝ, (Fin N → ℝ) × ℝ) F x)) ∧
      (∀ᶠ x in 𝓝ˢ B, F x = padTo r N (G x)) ∧
      ∀ x, (F x).2 ∈ Icc a b ∧ (x ∉ B → (F x).2 ∈ Ioo a b) := by
  obtain ⟨n, w, hw, hwemb, hwd⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨U', hU'o, hBU', hU'U⟩ := normal_exists_closure_subset hB hU hBU
  obtain ⟨ρ, hρB, hρ0, hρ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    (t := closure U') hB (hBU'.trans (interior_maximal subset_closure hU'o))
  have hρU : ∀ x, ρ x ≠ 0 → x ∈ U := fun x hx => hU'U (not_not.1 fun h => hx (hρ0 x h))
  have hρs : ContMDiff I 𝓘(ℝ) ∞ fun x => ρ x := ρ.contMDiff
  set c : (Fin r → ℝ) × ℝ := (0, (a + b) / 2) with hc
  set G₀ : M → (Fin r → ℝ) × ℝ := fun x => ρ x • (G x - c) + c with hG₀def
  have hG₀ : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ G₀ := by
    refine ContMDiff.add ?_ contMDiff_const
    refine contMDiff_of_tsupport fun x hx => ?_
    have hxU : x ∈ U := hU'U ((closure_minimal (fun y hy => ?_) isClosed_closure) hx)
    · exact (hρs.contMDiffOn.smul (hG.sub contMDiffOn_const) x hxU).contMDiffAt (hU.mem_nhds hxU)
    · exact not_not.1 fun h => hy (by simp [hρ0 y h])
  set Q : M → ℝ × EuclideanSpace ℝ (Fin n) := fun x => (1 - ρ x, (1 - ρ x) • w x) with hQdef
  have hQ : ContMDiff I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞ Q :=
    (contMDiff_const.sub hρs).prodMk_space ((contMDiff_const.sub hρs).smul hw)
  set F₀ : M → ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n)) := fun x =>
      (G₀ x, Q x) with hF₀def
  have hF₀ : ContMDiff I 𝓘(ℝ, ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n))) ∞ F₀ :=
    hG₀.prodMk_space hQ
  have hone : ∀ x, (Q x).1 = 0 → x ∈ U ∧ G₀ x = G x ∧ ρ x = 1 := fun x h => by
    have h1 : ρ x = 1 := (sub_eq_zero.1 (show 1 - ρ x = 0 from h)).symm
    exact ⟨hρU x (by simp [h1]), by simp [hG₀def, h1], h1⟩
  refine ⟨r + (n + 1), fun x => appendCoords r n (F₀ x), Nat.le_add_right r _,
    (appendCoords r n).contMDiff.comp hF₀,
    fun x y h => ?_, fun x => ?_, ?_, fun x => ?_⟩
  · obtain ⟨hg, hq⟩ := Prod.ext_iff.1 (injective_appendCoords r n h)
    by_cases h0 : (Q x).1 = 0
    · obtain ⟨hx, hFx, -⟩ := hone x h0
      obtain ⟨hy, hFy, -⟩ := hone y ((congrArg Prod.fst hq).symm.trans h0)
      exact hinj hx hy (hFx ▸ hFy ▸ hg)
    · refine hwemb.injective (smul_right_injective _ h0 ?_)
      have h2 : (1 - ρ x) • w x = (1 - ρ y) • w y := congrArg Prod.snd hq
      have h1 : 1 - ρ x = 1 - ρ y := congrArg Prod.fst hq
      rw [← h1] at h2
      exact h2
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv0 : id (α := ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n)))
        (mfderiv I 𝓘(ℝ, ((Fin r → ℝ) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin n))) F₀ x v) = 0 := by
      refine injective_appendCoords r n ?_
      rw [map_zero, ← mfderiv_clm_comp_apply (appendCoords r n) (hF₀.mdifferentiableAt (by simp)) v]
      exact hv
    exact eq_zero_of_mfderiv_cutoff_eq_zero hρs hw hF₀ (hwd x) (fun h1 =>
      ⟨(hG.contMDiffAt (hU.mem_nhds (hρU x (by simp [h1])))).mdifferentiableAt (by simp),
        himm x (hρU x (by simp [h1]))⟩) hv0
  · filter_upwards [hρB] with x hx
    rw [appendCoords_apply, padTo_apply]
    refine Prod.ext (funext fun i => ?_) (by simp [hF₀def, hG₀def, hx])
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [hF₀def, hG₀def, extendZero, hx]
    · refine Fin.cases ?_ (fun k => ?_) j <;> simp [hF₀def, hQdef, extendZero, hx]
  · have h1 : (appendCoords r n (F₀ x)).2 = ρ x * (G x).2 + (1 - ρ x) * ((a + b) / 2) := by
      simp [appendCoords_apply, hF₀def, hG₀def, hc]
      ring
    rcases eq_or_ne (ρ x) 0 with h | h
    · rw [h1, h]
      constructor
      · constructor <;> linarith
      · exact fun _ => ⟨by linarith, by linarith⟩
    have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨h1 ▸ convex_Icc a b (hGt x (hρU x h)) (Ioo_subset_Icc_self hm) (hρ01 x).1
      (by linarith [(hρ01 x).2]) (by ring), fun hxB => h1 ▸ convex_Ioo a b (hGint x (hρU x h) hxB)
      hm (hρ01 x).1 (by linarith [(hρ01 x).2]) (by ring)⟩

end StableMappingClass.HomSpaces
