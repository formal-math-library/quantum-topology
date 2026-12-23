/-
Filling an embedded sphere of an irreducible 3-manifold, away from a connected set or around it.
-/
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Filling a sphere of an irreducible 3-manifold

In an irreducible 3-manifold an embedding of a neighbourhood of the frontier of a convex body
extends from the frontier to an embedding of the body. The image of the body misses a given
connected set off the image of the frontier unless that set lies in the closed unit ball of an
open cell. The version of
`Canon.exists_injOn_extension_of_frontier` for irreducible manifolds, where no side can be
prescribed.

## Main results

* `NormalSurfaces.CompressedTorus.exists_isOpenEmbedding_of_ball`
* `NormalSurfaces.CompressedTorus.exists_injOn_extension`
-/

noncomputable section

open Set Metric Topology Function

namespace NormalSurfaces.CompressedTorus

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

omit [T2Space X] in
/-- An embedding of a neighbourhood of the unit sphere gives a bicollar of its image. -/
theorem exists_bicollar_of_sphere {N : Set (EuclideanSpace ℝ (Fin 3))} (hN : IsOpen N) (hsub :
    sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 ⊆ N)
    {G : (EuclideanSpace ℝ (Fin 3)) → X} (hG : ContinuousOn G N) (hGi : InjOn G N) :
    ∃ c : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 × ℝ → X, IsOpenEmbedding c ∧ ∀ u, c (u,
        0) = G u := by
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_sphere (0 :
      (EuclideanSpace ℝ (Fin 3))) 1).exists_cthickening_subset_open hN hsub
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η < 1 :=
    ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hσ : ∀ t : ℝ, |((orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1) : ℝ)| < 1 := fun t =>
    abs_lt.2 (orderIsoIooNegOneOne ℝ t).2
  let sh : ℝ → Ioi (0 : ℝ) := fun t => ⟨1 + η * ((orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1) : ℝ),
    by show (0 : ℝ) < _; nlinarith [(abs_lt.1 (hσ t)).1]⟩
  have hsh : IsOpenEmbedding sh := IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal
    (((Homeomorph.mulLeft₀ η hη.ne').trans (Homeomorph.addLeft (1 : ℝ))).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding))
  let ι : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun q =>
    ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).symm (q.1, sh q.2)).1
  have hι : IsOpenEmbedding ι := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd _).symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hsh))
  have hιeq : ∀ q, ι q = (sh q.2 : ℝ) • (q.1 : (EuclideanSpace ℝ (Fin 3))) := fun q =>
    homeomorphUnitSphereProd_symm_apply_coe _ _
  have hιN : MapsTo ι univ N := fun q _ => hδN (mem_cthickening_of_dist_le _ (q.1 :
      (EuclideanSpace ℝ (Fin 3))) δ _ q.1.2 (by
    rw [hιeq, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      mem_sphere_zero_iff_norm.1 q.1.2, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hη]
    nlinarith [hσ q.2]))
  refine ⟨G ∘ ι, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hG.comp_continuous hι.continuous fun q => hιN (mem_univ q))
    (fun q q' h => hι.injective (hGi (hιN (mem_univ q)) (hιN (mem_univ q')) h)) (fun V hV => ?_),
    fun u => congrArg G ?_⟩
  · have hsubN : ι '' V ⊆ N := image_subset_iff.2 fun q _ => hιN (mem_univ q)
    rw [image_comp]
    exact Canon.isOpen_image_of_injOn_of_chartedSpace (n := 3) finrank_euclideanSpace_fin
      (hι.isOpenMap V hV) (hG.mono hsubN) (hGi.mono hsubN)
  · rw [hιeq]
    simp [sh, orderIsoIooNegOneOne, codRestrict]

/-- A ball whose boundary sphere is bicollared lies in an open cell, of which it is the closed
unit ball: outside the sphere the cell runs along the half of the bicollar off the ball. -/
theorem exists_isOpenEmbedding_of_ball {f : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 → X}
    (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ < 1}))
    {c : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    (hfS : f '' {x | ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ = 1} = range fun u => c (u, 0)) :
    ∃ φ : (EuclideanSpace ℝ (Fin 3)) → X, IsOpenEmbedding φ ∧
      ∀ x : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, φ x = f x := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast by simp [E]
  have : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  set O := f '' {x | ‖(x : E)‖ < 1}
  set K := range f
  have hK : IsClosed K := (isCompact_range hf.continuous).isClosed
  have hS : ∀ u t, c (u, t) ∈ K → t ≠ 0 → c (u, t) ∈ O := by
    rintro u t ⟨p, hp⟩ ht
    refine ⟨p, (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h1 => ?_, hp⟩
    obtain ⟨v, hv⟩ := hfS.subset (mem_image_of_mem f h1)
    exact ht (congrArg Prod.snd (hc.injective (hv.trans hp)).symm)
  -- each half of the bicollar is inside or outside
  have hhalf : ∀ ε : ℝ, c '' (univ ×ˢ {t | 0 < ε * t}) ⊆ Kᶜ ∨
      c '' (univ ×ˢ {t | 0 < ε * t}) ⊆ O := by
    intro ε
    have hord : IsPreconnected {t : ℝ | 0 < ε * t} := OrdConnected.isPreconnected
      ⟨fun a ha b hb t ht => by
        rcases le_total 0 ε with h | h
        · exact lt_of_lt_of_le ha (mul_le_mul_of_nonneg_left ht.1 h)
        · exact lt_of_lt_of_le hb (mul_le_mul_of_nonpos_left ht.2 h)⟩
    refine ((isPreconnected_univ.prod hord).image c hc.continuous.continuousOn).subset_or_subset
      hK.isOpen_compl hfo
      (disjoint_left.2 fun y hy hy' => hy (image_subset_range _ _ hy')) ?_
    rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    rcases em (c (u, t) ∈ K) with h | h
    · exact Or.inr (hS u t h fun h0 => by simp [h0] at ht)
    · exact Or.inl h
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : E) 1) :=
    ((NormedSpace.sphere_nonempty).2 zero_le_one).to_subtype
  obtain ⟨p₀, hp₀, hp₀c⟩ := hfS.ge (mem_range_self u₀)
  obtain ⟨ε, hε, hout⟩ : ∃ ε : ℝ, |ε| = 1 ∧ c '' (univ ×ˢ {t | 0 < ε * t}) ⊆ Kᶜ := by
    by_contra hno
    push Not at hno
    have h1 := (hhalf 1).resolve_left (hno 1 abs_one)
    have h2 := (hhalf (-1)).resolve_left (hno (-1) (by norm_num))
    -- otherwise the sphere would lie inside the ball
    have hW : range c ⊆ K := by
      rintro _ ⟨⟨u, t⟩, rfl⟩
      rcases lt_trichotomy t 0 with h | h | h
      · exact image_subset_range _ _ (h2 ⟨(u, t), ⟨trivial, by simpa using h⟩, rfl⟩)
      · exact image_subset_range _ _ (hfS.ge ⟨u, by rw [h]⟩)
      · exact image_subset_range _ _ (h1 ⟨(u, t), ⟨trivial, by simpa using h⟩, rfl⟩)
    let χ := chartAt E (f p₀)
    let V := χ '' (χ.source ∩ range c)
    have hV : IsOpen V :=
      χ.isOpen_image_of_subset_source (χ.open_source.inter hc.isOpen_range) inter_subset_left
    let h : E → E := fun v => if hv : χ.symm v ∈ K then (hf.toHomeomorph.symm ⟨_, hv⟩).1 else 0
    have hmem : ∀ v ∈ V, χ.symm v ∈ K := by
      rintro _ ⟨y, hy, rfl⟩
      rw [χ.left_inv hy.1]
      exact hW hy.2
    have hval : ∀ v (hv : v ∈ V), h v = (hf.toHomeomorph.symm ⟨_, hmem v hv⟩).1 :=
      fun v hv => dif_pos (hmem v hv)
    have hVt : V ⊆ χ.target := image_subset_iff.2 fun y hy => χ.map_source hy.1
    have hhc : ContinuousOn h V := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (hf.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk (f := fun v : V => χ.symm v.1) ?_
          fun v => hmem v.1 v.2))).congr fun v => (hval v.1 v.2).symm
      exact (χ.continuousOn_symm.mono hVt).domRestrict
    have hhi : InjOn h V := fun v hv w hw he => by
      rw [hval v hv, hval w hw] at he
      exact χ.symm.injOn (hVt hv) (hVt hw)
        (congrArg Subtype.val (hf.toHomeomorph.symm.injective (Subtype.ext he)))
    have hopen : IsOpen (h '' V) :=
      Canon.isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp [E]) hV hhc hhi
    have hball : h '' V ⊆ closedBall 0 1 :=
      image_subset_iff.2 fun v hv => by simp only [mem_preimage, hval v hv]; exact Subtype.prop _
    have hx : (p₀ : E) ∈ h '' V := by
      have hmemV : χ (f p₀) ∈ V :=
        mem_image_of_mem χ ⟨mem_chart_source _ _, hp₀c ▸ mem_range_self _⟩
      refine ⟨χ (f p₀), hmemV, ?_⟩
      rw [hval _ hmemV]
      refine congrArg Subtype.val (hf.toHomeomorph.symm_apply_eq.2 (Subtype.ext ?_))
      exact χ.left_inv (mem_chart_source _ _)
    have := interior_maximal hball hopen hx
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    exact absurd hp₀ this.ne
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  let inc : sphere (0 : E) 1 → closedBall (0 : E) 1 := inclusion sphere_subset_closedBall
  have hg : IsEmbedding fun u => c (u, (0 : ℝ)) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hrange : range (f ∘ inc) = range fun u => c (u, (0 : ℝ)) := by
    rw [← hfS, range_comp, range_inclusion]
    simp only [mem_sphere_zero_iff_norm]
  let s : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    ((hf.comp (IsEmbedding.inclusion _)).toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
      hg.toHomeomorph.symm
  have hs : ∀ u, c (s u, 0) = f (inc u) := fun u =>
    congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hrange ((hf.comp (IsEmbedding.inclusion _)).toHomeomorph u)))
  let f' : E → X := fun x => if h : x ∈ closedBall (0 : E) 1 then f ⟨x, h⟩ else f p₀
  have hf' : ∀ x : closedBall (0 : E) 1, f' x = f x := fun x => dif_pos x.2
  have hdir : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  let out : E → X := fun x =>
    if h : x = 0 then f p₀ else c (s ⟨‖x‖⁻¹ • x, hdir x h⟩, ε * (‖x‖ - 1))
  have hout' : ∀ x (h : x ≠ 0), out x = c (s ⟨‖x‖⁻¹ • x, hdir x h⟩, ε * (‖x‖ - 1)) :=
    fun x h => dif_neg h
  have hne : ∀ x : E, 1 ≤ ‖x‖ → x ≠ 0 := fun x hx h => by simp [h] at hx; linarith
  have hoK : ∀ x : E, 1 < ‖x‖ → out x ∉ K := fun x hx => hout <| by
    rw [hout' x (hne x hx.le)]
    exact mem_image_of_mem c ⟨trivial, show 0 < ε * (ε * (‖x‖ - 1)) by
      rw [← mul_assoc, hεε, one_mul]; linarith⟩
  let φ : E → X := fun x => if ‖x‖ ≤ 1 then f' x else out x
  have hφc : Continuous φ := by
    refine continuous_if_le continuous_norm continuous_const ?_ ?_ fun x hx => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hf.continuous.comp (continuous_subtype_val.subtype_mk fun x =>
        mem_closedBall_zero_iff.2 x.2)).congr fun x => (hf' ⟨x, _⟩).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have h0 : ∀ x : {x : E // 1 ≤ ‖x‖}, (x : E) ≠ 0 := fun x => hne x x.2
      have hd : Continuous fun x : {x : E // 1 ≤ ‖x‖} =>
          (⟨‖(x : E)‖⁻¹ • (x : E), hdir x (h0 x)⟩ : sphere (0 : E) 1) :=
        ((Continuous.inv₀ (by fun_prop) fun x : {x : E // 1 ≤ ‖x‖} =>
          (norm_ne_zero_iff.2 (h0 x))).smul continuous_subtype_val).subtype_mk _
      exact (hc.continuous.comp ((s.continuous.comp hd).prodMk (by fun_prop :
        Continuous fun x : {x : E // 1 ≤ ‖x‖} => ε * (‖(x : E)‖ - 1)))).congr
        fun x => (hout' x.1 (h0 x)).symm
    · rw [hout' x (hne x hx.ge), hf' ⟨x, mem_closedBall_zero_iff.2 hx.le⟩]
      rw [show ε * (‖x‖ - 1) = 0 by rw [hx]; ring, hs]
      exact congrArg f (Subtype.ext (by simp [inc, hx]))
  have hφi : Injective φ := by
    intro x y h
    simp only [φ] at h
    split_ifs at h with h1 h2 h2
    · rw [hf' ⟨x, mem_closedBall_zero_iff.2 h1⟩, hf' ⟨y, mem_closedBall_zero_iff.2 h2⟩] at h
      exact congrArg Subtype.val (hf.injective h)
    · exact absurd (h ▸ hf' ⟨x, mem_closedBall_zero_iff.2 h1⟩ ▸ mem_range_self _)
        (hoK y (not_le.1 h2))
    · exact absurd (h.symm ▸ hf' ⟨y, mem_closedBall_zero_iff.2 h2⟩ ▸ mem_range_self _)
        (hoK x (not_le.1 h1))
    · have hx0 := hne x (not_le.1 h1).le
      have hy0 := hne y (not_le.1 h2).le
      rw [hout' x hx0, hout' y hy0] at h
      obtain ⟨ha, hb⟩ := Prod.mk.inj (hc.injective h)
      have hn : ‖x‖ = ‖y‖ := by
        have := mul_left_cancel₀ (fun h0 => by rw [h0, abs_zero] at hε; exact zero_ne_one hε) hb
        linarith
      have hd : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := congrArg Subtype.val (s.injective ha)
      rw [← hn] at hd
      exact smul_right_injective E (inv_ne_zero (norm_ne_zero_iff.2 hx0)) hd
  refine ⟨φ, .of_continuous_injective_isOpenMap hφc hφi fun U hU =>
    Canon.isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp) hU hφc.continuousOn
      hφi.injOn, fun x => (if_pos (mem_closedBall_zero_iff.1 x.2)).trans (hf' x)⟩

/-- An embedding of a neighbourhood of the unit sphere extends from the sphere over the ball, the
image of which misses a given connected set off the image of the sphere, unless that set lies in
the closed ball of an open cell. -/
theorem exists_injOn_extension_of_sphere (hirr : Manifold3.IsIrreducible X) {N : Set
    (EuclideanSpace ℝ (Fin 3))}
    (hN : IsOpen N) (hsub : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 ⊆ N) {G :
        (EuclideanSpace ℝ (Fin 3)) → X} (hG : ContinuousOn G N)
    (hGi : InjOn G N) {C : Set X} (hC : IsPreconnected C)
    (hCS : Disjoint C (G '' sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1)) :
    ∃ ψ : (EuclideanSpace ℝ (Fin 3)) → X, ContinuousOn ψ (closedBall 0 1) ∧
        InjOn ψ (closedBall 0 1) ∧
      EqOn ψ G (sphere 0 1) ∧ (Disjoint (ψ '' closedBall 0 1) C ∨
        ∃ φ : (EuclideanSpace ℝ (Fin 3)) → X, IsOpenEmbedding φ ∧ C ⊆ φ '' closedBall 0 1) := by
  classical
  obtain ⟨c, hc, hc0⟩ := exists_bicollar_of_sphere hN hsub hG hGi
  obtain ⟨f, hf, hfo, hfS⟩ := hirr c hc
  simp only [hc0] at hfS
  have : CompactSpace (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) := isCompact_iff_compactSpace.1
      (isCompact_sphere 0 1)
  let inc : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 → closedBall (0 :
      (EuclideanSpace ℝ (Fin 3))) 1 := inclusion sphere_subset_closedBall
  have hg : IsEmbedding fun u : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 => G u :=
    ((hG.comp_continuous continuous_subtype_val fun u => hsub u.2).isClosedEmbedding
      fun u v h => Subtype.ext (hGi (hsub u.2) (hsub v.2) h)).isEmbedding
  have hrange : (range fun u : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 =>
      G u) = range (f ∘ inc) := by
    rw [← hfS, range_comp, range_inclusion]
    simp only [mem_sphere_zero_iff_norm]
  let s : sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 ≃ₜ sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1 :=
    (hg.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
      (hf.comp (IsEmbedding.inclusion _)).toHomeomorph.symm
  have hs : ∀ u, f (inc (s u)) = G u := fun u =>
    congrArg Subtype.val ((hf.comp (IsEmbedding.inclusion _)).toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hrange (hg.toHomeomorph u)))
  let r : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 ≃ₜ closedBall (0 :
      (EuclideanSpace ℝ (Fin 3))) 1 :=
    (Canon.radialHomeomorph s).subtype fun x => by simp
  let ψ : (EuclideanSpace ℝ (Fin 3)) → X := fun x => if h : x ∈ closedBall (0 :
      (EuclideanSpace ℝ (Fin 3))) 1 then f (r ⟨x, h⟩) else G x
  have hψ : ∀ x : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1, ψ x = f (r x) := fun x =>
      dif_pos x.2
  have himage : ψ '' closedBall 0 1 = range f := by
    rw [← r.surjective.range_comp f, image_eq_range]
    exact congrArg range (funext hψ)
  refine ⟨ψ, continuousOn_iff_continuous_domRestrict.2
      ((hf.continuous.comp r.continuous).congr fun x => (hψ x).symm),
    fun x hx y hy h => congrArg Subtype.val (r.injective (hf.injective
      ((hψ ⟨x, hx⟩).symm.trans (h.trans (hψ ⟨y, hy⟩))))), fun x hx => ?_, ?_⟩
  · rw [show ψ x = f (r (inc ⟨x, hx⟩)) from hψ ⟨x, sphere_subset_closedBall hx⟩,
      show r (inc ⟨x, hx⟩) = inc (s ⟨x, hx⟩) from
        Subtype.ext (Canon.radialHomeomorph_coe s ⟨x, hx⟩), hs]
  have : CompactSpace (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hsplit : C ⊆ (range f)ᶜ ∪ f '' {x | ‖(x : (EuclideanSpace ℝ (Fin 3)))‖ < 1} := by
    intro y hy
    rcases em (y ∈ range f) with ⟨p, rfl⟩ | h
    · refine Or.inr ⟨p, (mem_closedBall_zero_iff.1 p.2).lt_of_ne fun h1 => ?_, rfl⟩
      obtain ⟨u, hu⟩ := hfS.subset (mem_image_of_mem f h1)
      exact hCS.notMem_of_mem_left hy ⟨u, u.2, hu⟩
    · exact Or.inl h
  rw [himage]
  rcases hC.subset_or_subset hclosed.isOpen_compl hfo
    (disjoint_left.2 fun y hy hy' => hy (image_subset_range _ _ hy')) hsplit with h | h
  · exact Or.inl (disjoint_left.2 fun y hy hy' => h hy' hy)
  · obtain ⟨φ, hφ, hφf⟩ := exists_isOpenEmbedding_of_ball hf hfo hc (by simpa only [hc0] using hfS)
    refine Or.inr ⟨φ, hφ, h.trans (image_subset_iff.2 fun p _ => ?_)⟩
    exact ⟨p, p.2, hφf p⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An embedding of a neighbourhood of the frontier of a three-dimensional convex body in an
irreducible 3-manifold extends from the frontier over the body, the image of which misses a
given connected set off the image of the frontier, unless that set lies in the closed unit ball of
an open cell. -/
theorem exists_injOn_extension (hirr : Manifold3.IsIrreducible X) (hF : Module.finrank ℝ F = 3)
    {K : Set F} (hKc : IsCompact K) (hKv : Convex ℝ K) (hKi : (interior K).Nonempty) {N : Set F}
    (hN : IsOpen N) (hsub : frontier K ⊆ N) {G : F → X} (hG : ContinuousOn G N) (hGi : InjOn G N)
    {C : Set X} (hC : IsPreconnected C) (hCK : Disjoint C (G '' frontier K)) :
    ∃ ψ : F → X, ContinuousOn ψ K ∧ InjOn ψ K ∧ EqOn ψ G (frontier K) ∧
      (Disjoint (ψ '' K) C ∨ ∃ φ : (EuclideanSpace ℝ (Fin 3)) → X,
          IsOpenEmbedding φ ∧ C ⊆ φ '' closedBall 0 1) := by
  let L : F ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) := ContinuousLinearEquiv.ofFinrankEq (by rw [hF]; simp)
  have hLc : IsCompact (L '' K) := hKc.image L.continuous
  have hLi : (interior (L '' K)).Nonempty := by
    rw [show L '' K = L.toHomeomorph '' K from rfl, ← L.toHomeomorph.image_interior]
    exact hKi.image _
  obtain ⟨k, -, hk1, hk2⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hKv.linear_image (L : F →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)))) hLi hLc.isBounded
  let h : F ≃ₜ (EuclideanSpace ℝ (Fin 3)) := L.toHomeomorph.trans k
  have hhK : h '' K = closedBall 0 1 := by
    rw [← hk1, show closure ((L : F →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 3))) '' K) = L '' K from hLc.isClosed.closure_eq]
    exact image_comp k L K
  have hhfr : h '' frontier K = sphere 0 1 := by
    rw [← hk2, show (L : F →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) '' K = L.toHomeomorph '' K from rfl,
      ← L.toHomeomorph.image_frontier, image_image]
    rfl
  have hback : MapsTo h.symm (h '' N) N := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [h.symm_apply_apply]
  obtain ⟨ψ, hψc, hψi, hψG, hψC⟩ := exists_injOn_extension_of_sphere hirr (h.isOpenMap N hN)
    (hhfr ▸ image_mono hsub) (hG.comp h.symm.continuous.continuousOn hback)
    (hGi.comp h.symm.injective.injOn hback) hC
    (by rw [← hhfr, image_image]; simpa using hCK)
  have hmem : MapsTo h K (closedBall 0 1) := fun x hx => hhK ▸ mem_image_of_mem h hx
  refine ⟨ψ ∘ h, hψc.comp h.continuous.continuousOn hmem, hψi.comp h.injective.injOn hmem,
    fun x hx => (hψG (hhfr ▸ mem_image_of_mem h hx)).trans (congrArg G (h.symm_apply_apply x)), ?_⟩
  rwa [image_comp, hhK]

end NormalSurfaces.CompressedTorus

end
