/-
Parallel tori are carried onto one another by smooth isotopies.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Manifold3.TorusDecomposition.Proofs.Slide
import Canon.Manifold3.TorusDecomposition.Proofs.SmoothProduct
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Sliding a torus over a product region

A topological product in the interior between two smooth surfaces is continued past both ends by
smooth collars on the outer sides; it then gives a smooth product with the two surfaces among
its levels, along which the first slides onto the second.

## Main results

* `NormalSurfaces.TorusIsotopy.exists_smoothProduct_of_parallel`: the smooth product.
* `NormalSurfaces.TorusUniqueness.isMovedTo_of_levels`,
  `NormalSurfaces.TorusUniqueness.exists_lift_torus`: levels of smooth products, lifted tori.
* `NormalSurfaces.TorusUniqueness.exists_planeTorus`: the torus modelled on the plane.
* `NormalSurfaces.TorusUniqueness.exists_isMovedTo_of_parallel`: the move of a parallel torus.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusIsotopy

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The product of a surface and the line is locally space. -/
private theorem mem_manifoldInterior_prod (p : S × ℝ) : p ∈ Canon.manifoldInterior 3 (S × ℝ) := by
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  exact ⟨((chartAt (EuclideanSpace ℝ (Fin 2)) p.1).prod (OpenPartialHomeomorph.refl ℝ)).trans
    L.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

/-- An injective continuous map of the product of a surface and the line into a three-manifold
is an open embedding. -/
private theorem isOpenEmbedding_of_injective {g : S × ℝ → N} (hg : Continuous g)
    (hi : Injective g) : IsOpenEmbedding g :=
  .of_continuous_injective_isOpenMap hg hi (Canon.isOpenMap_of_injective_interior
    mem_manifoldInterior_prod (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) hg hi)

/-- The open middle of an embedded product is open. -/
private theorem isOpen_image_middle {Φ : S × I → N} (hΦ : IsEmbedding Φ) :
    IsOpen (Φ '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
  let m : S × ℝ → N := fun p => Φ (p.1, ⟨(Real.arctan p.2 / Real.pi + 1 / 2), by
    have hπ := Real.pi_pos
    have h1 := Real.neg_pi_div_two_lt_arctan p.2
    have h2 := Real.arctan_lt_pi_div_two p.2
    constructor
    · have : -(1 / 2) ≤ Real.arctan p.2 / Real.pi := by rw [le_div_iff₀ hπ]; linarith
      linarith
    · have : Real.arctan p.2 / Real.pi ≤ 1 / 2 := by rw [div_le_iff₀ hπ]; linarith
      linarith⟩)
  have hmc : Continuous m := hΦ.continuous.comp
    (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))
  have hmi : Injective m := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hΦ.injective h)
    refine Prod.ext h1 (Real.arctan_strictMono.injective ?_)
    have := congrArg Subtype.val h2
    field_simp at this
    linarith
  convert (isOpenEmbedding_of_injective hmc hmi).isOpen_range using 1
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨y, t⟩, ⟨ht0, ht1⟩, rfl⟩
    have hπ := Real.pi_pos
    refine ⟨(y, Real.tan (((t : ℝ) - 1 / 2) * Real.pi)),
      congrArg Φ (Prod.ext rfl (Subtype.ext ?_))⟩
    show Real.arctan (Real.tan _) / Real.pi + 1 / 2 = (t : ℝ)
    rw [Real.arctan_tan (by nlinarith) (by nlinarith), mul_div_assoc, div_self hπ.ne']
    ring
  · rintro ⟨⟨y, s⟩, rfl⟩
    have hπ := Real.pi_pos
    refine ⟨(y, _), ⟨?_, ?_⟩, rfl⟩
    · show 0 < Real.arctan s / Real.pi + 1 / 2
      have : -(1 / 2) < Real.arctan s / Real.pi := by
        rw [lt_div_iff₀ hπ]; linarith [Real.neg_pi_div_two_lt_arctan s]
      linarith
    · show Real.arctan s / Real.pi + 1 / 2 < 1
      have : Real.arctan s / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ hπ]; linarith [Real.arctan_lt_pi_div_two s]
      linarith

/-- An end of an embedded product is adherent to the complement of the product. -/
private theorem mem_closure_compl_of_end {Φ : S × I → N}
    (hΦ : IsEmbedding Φ) (y : S) : Φ (y, 0) ∈ closure (range Φ)ᶜ := by
  by_contra hn
  obtain ⟨V, hV, hyV, hVd⟩ : ∃ V, IsOpen V ∧ Φ (y, 0) ∈ V ∧ V ⊆ range Φ := by
    refine ⟨(closure (range Φ)ᶜ)ᶜ, isClosed_closure.isOpen_compl, hn, fun z hz => ?_⟩
    by_contra h
    exact hz (subset_closure h)
  let e := hΦ.toHomeomorph
  let j : V → S × ℝ := fun z =>
    ((e.symm ⟨z, hVd z.2⟩).1, ((e.symm ⟨z, hVd z.2⟩).2 : ℝ))
  have he : ∀ z : V, Φ (e.symm ⟨z, hVd z.2⟩) = z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨(z : N), hVd z.2⟩)
  have hjc : Continuous j := by
    have h : Continuous fun z : V => e.symm ⟨z, hVd z.2⟩ := e.symm.continuous.comp (by fun_prop)
    exact (continuous_fst.comp h).prodMk (continuous_subtype_val.comp (continuous_snd.comp h))
  have hji : Injective j := fun a b hab => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact Subtype.ext (by rw [← he a, ← he b, Prod.ext h1 (Subtype.ext h2)])
  have hopen := Canon.isOpenMap_of_injective_interior (g := j) (fun z => ?_)
    mem_manifoldInterior_prod hjc hji _ isOpen_univ
  · have hmem : j ⟨_, hyV⟩ = (y, 0) := by
      have h : e.symm ⟨Φ (y, 0), hVd hyV⟩ = (y, 0) := e.symm_apply_apply (y, 0)
      simp only [j, h]
      rfl
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1
      (hopen.preimage (Continuous.prodMk_right y)) 0 ⟨_, trivial, hmem⟩
    obtain ⟨z, -, hz⟩ := hεsub (show -(ε / 2) ∈ Metric.ball (0 : ℝ) ε by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
      linarith)
    have := congrArg Prod.snd hz
    have h0 := (e.symm ⟨(z : N), hVd z.2⟩).2.2.1
    simp only [j] at this
    linarith
  · let V' : TopologicalSpace.Opens N := ⟨V, hV⟩
    exact ⟨(chartAt (EuclideanSpace ℝ (Fin 3)) (z : N)).subtypeRestr (s := V')
      ⟨(z : V')⟩, by simp⟩

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 2) ∞ S] [T2Space N] [CompactSpace S] [T2Space S]

omit [T2Space S] in
/-- The outer collar at an end of an embedded product. -/
private theorem exists_outerCollar {Φ : S × I → N} (hΦ : IsEmbedding Φ) {f : S → N}
    (hf : IsEmbedding f) (hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f)
    (hfd : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w)) (h0 : range f = range fun y => Φ (y, 0))
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O)
    (hend : Disjoint O (range fun y => Φ (y, 1))) :
    ∃ (c : S × ℝ → N) (e : S → S), Continuous c ∧ Injective c ∧ Continuous e ∧ Injective e ∧
      range c ⊆ O ∧ (∀ y, c (e y, 0) = Φ (y, 0)) ∧ ∀ p : S × ℝ, p.2 < 0 → c p ∉ range Φ := by
  have hΦc : IsClosed (range Φ) := (isCompact_range hΦ.continuous).isClosed
  have hmid := isOpen_image_middle hΦ
  set P := O ∩ Φ '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} with hPdef
  have hrest : O \ (P ∪ range f) = O \ range Φ := by
    refine Subset.antisymm (fun z ⟨hzO, hno⟩ => ⟨hzO, ?_⟩) (fun z ⟨hzO, hno⟩ => ⟨hzO, ?_⟩)
    · rintro ⟨⟨y, t⟩, rfl⟩
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [show t = 0 from Subtype.ext ht.symm] at hno
        exact hno (.inr (h0.symm.subset ⟨y, rfl⟩))
      · rcases t.2.2.eq_or_lt with ht' | ht'
        · exact disjoint_left.1 hend hzO ⟨y, congrArg Φ (Prod.ext rfl (Subtype.ext ht'.symm))⟩
        · exact hno (.inl ⟨hzO, (y, t), ⟨ht, ht'⟩, rfl⟩)
    · rintro (⟨-, p, -, rfl⟩ | hz)
      · exact hno (mem_range_self p)
      · obtain ⟨y, rfl⟩ := h0.subset hz
        exact hno (mem_range_self _)
  obtain ⟨c, hc, -, -, hc0, hcO, hcP⟩ := exists_smoothCollar (O := O) (P := P) hf hfs hfd hO hfO
    (hO.inter hmid) (hrest ▸ hO.sdiff hΦc) (disjoint_left.2 fun z ⟨_, p, hp, hpz⟩ hz => by
      obtain ⟨y, hy⟩ := h0.subset hz
      rw [← hΦ.injective (hy.trans hpz.symm)] at hp
      exact lt_irrefl (0 : ℝ) hp.1)
    (fun z hz => by
      obtain ⟨y, rfl⟩ := h0.subset hz
      refine mem_closure_iff.2 fun V hV hyV => ?_
      have hpre : IsOpen ((fun t => Φ (y, projIcc 0 1 zero_le_one t)) ⁻¹' (V ∩ O)) :=
        (hV.inter hO).preimage (hΦ.continuous.comp
          (continuous_const.prodMk (continuous_projIcc (h := zero_le_one))))
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 hpre 0
        ⟨show Φ (y, projIcc 0 1 zero_le_one (0 : ℝ)) ∈ V by rw [projIcc_left]; exact hyV,
          hfO (show Φ (y, projIcc 0 1 zero_le_one (0 : ℝ)) ∈ range f by
            rw [projIcc_left]; exact hz)⟩
      have ht : (0 : ℝ) < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
      obtain ⟨hmV, hmO⟩ := hεsub (show min (ε / 2) (1 / 2) ∈ Metric.ball (0 : ℝ) ε by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
        exact (min_le_left _ _).trans_lt (half_lt_self hε))
      refine ⟨_, hmV, hmO, _, ⟨?_, ?_⟩, rfl⟩ <;>
        rw [projIcc_of_mem zero_le_one ⟨ht.le, (min_le_right _ _).trans one_half_lt_one.le⟩]
      · exact ht
      · exact (min_le_right _ _).trans_lt one_half_lt_one)
    (fun z hz => by
      rw [hrest, Set.sdiff_eq, inter_comm]
      obtain ⟨y, rfl⟩ := h0.subset hz
      rw [inter_comm]
      exact hO.inter_closure ⟨hfO hz, mem_closure_compl_of_end hΦ y⟩)
  choose e he using fun y => h0.symm.subset (mem_range_self (f := fun y => Φ (y, 0)) y)
  refine ⟨c, e, hc.continuous, hc.injective,
    hf.isInducing.continuous_iff.2 ((hΦ.continuous.comp (Continuous.prodMk_left (0 : I))).congr
      fun y => (he y).symm), fun a b hab => ?_, hcO, fun y => by rw [hc0, he],
    fun p hp hpΦ => ?_⟩
  · have h : Φ (a, 0) = Φ (b, 0) := (he a).symm.trans (by rw [hab, he])
    exact congrArg Prod.fst (hΦ.injective h)
  · have hcp : c p ∉ P ∪ range f := by
      rintro (h | ⟨w, hw⟩)
      · exact ((hcP p).1 h).not_gt hp
      · rw [← hc0] at hw
        exact hp.ne (congrArg Prod.snd (hc.injective hw)).symm
    have h : c p ∈ O \ (P ∪ range f) := ⟨hcO (mem_range_self p), hcp⟩
    rw [hrest] at h
    exact h.2 hpΦ

/-- **A smooth product along an embedded product** with smooth ends, inside a given open set. -/
theorem exists_smoothProduct_of_parallel {Φ : S × I → N} (hΦ : IsEmbedding Φ) {f₀ f₁ : S → N}
    (hf₀ : IsEmbedding f₀) (hfs₀ : ContMDiff (𝓡 2) (𝓡 3) ∞ f₀)
    (hfd₀ : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f₀ w))
    (h₀ : range f₀ = range fun y => Φ (y, 0)) (hf₁ : IsEmbedding f₁)
    (hfs₁ : ContMDiff (𝓡 2) (𝓡 3) ∞ f₁) (hfd₁ : ∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f₁ w))
    (h₁ : range f₁ = range fun y => Φ (y, 1)) {U : Set N} (hU : IsOpen U) (hΦU : range Φ ⊆ U) :
    ∃ θ : S × ℝ → N, IsOpenEmbedding θ ∧
      (∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ θ p) ∧ range θ ⊆ U ∧
      (range fun y => θ (y, 0)) = range f₀ ∧ (range fun y => θ (y, 1)) = range f₁ := by
  have hdisj : Disjoint (range f₀) (range f₁) := by
    rw [h₀, h₁]
    refine disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact one_ne_zero (congrArg Prod.snd (hΦ.injective hb))
  obtain ⟨O₀, O₁, hO₀, hO₁, hsub₀, hsub₁, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_range hf₀.continuous) (isCompact_range hf₁.continuous) hdisj
  have hfU : ∀ (f : S → N) (s : I), (range f = range fun y => Φ (y, s)) → range f ⊆ U :=
    fun f s h => h ▸ (range_subset_iff.2 fun y => hΦU (mem_range_self _))
  obtain ⟨c₀, e₀, hc₀, hci₀, he₀, hei₀, hcO₀, hce₀, hout₀⟩ :=
    exists_outerCollar hΦ hf₀ hfs₀ hfd₀ h₀ (hO₀.inter hU)
      (subset_inter hsub₀ (hfU f₀ 0 h₀))
      ((hd.mono_left inter_subset_left).mono_right (h₁ ▸ hsub₁))
  let rev : S × I ≃ₜ S × I := (Homeomorph.refl S).prodCongr unitInterval.symmHomeomorph
  have hrev : ∀ y : S, rev (y, 0) = (y, 1) ∧ rev (y, 1) = (y, 0) := fun y => by simp [rev]
  obtain ⟨c₁, e₁, hc₁, hci₁, he₁, hei₁, hcO₁, hce₁, hout₁⟩ :=
    exists_outerCollar (hΦ.comp rev.isEmbedding) hf₁ hfs₁ hfd₁
      (by simpa only [Function.comp_apply, (hrev _).1] using h₁) (hO₁.inter hU)
      (subset_inter hsub₁ (hfU f₁ 1 h₁)) (by
        simp only [Function.comp_apply, (hrev _).2]
        exact (hd.symm.mono_left inter_subset_left).mono_right (h₀ ▸ hsub₀))
  have hcΦ₁ : ∀ p : S × ℝ, p.2 < 0 → c₁ p ∉ range Φ := fun p hp h => hout₁ p hp (by
    rwa [rev.surjective.range_comp])
  let ψ : S × ℝ → N := fun p => if p.2 ≤ 0 then c₀ (e₀ p.1, p.2) else
    if p.2 ≤ 1 then Φ (p.1, projIcc 0 1 zero_le_one p.2) else c₁ (e₁ p.1, 1 - p.2)
  have hψc : Continuous ψ := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le
      (hΦ.continuous.comp (continuous_fst.prodMk
        ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))) (by fun_prop)
      continuous_snd continuous_const fun p hp => ?_) continuous_snd continuous_const fun p hp => ?_
    · rw [hp, sub_self, hce₁, projIcc_right]
      exact (congrArg Φ (hrev p.1).1).symm
    · rw [if_pos (by rw [hp]; exact zero_le_one), hp, hce₀, projIcc_left]
      rfl
  have hcases : ∀ p : S × ℝ, (p.2 < 0 ∧ ψ p = c₀ (e₀ p.1, p.2)) ∨
      (p.2 ∈ Icc (0 : ℝ) 1 ∧ ψ p = Φ (p.1, projIcc 0 1 zero_le_one p.2)) ∨
      (1 < p.2 ∧ ψ p = c₁ (e₁ p.1, 1 - p.2)) := fun p => by
    rcases lt_or_ge p.2 0 with h | h
    · exact .inl ⟨h, if_pos h.le⟩
    · rcases le_or_gt p.2 1 with h' | h'
      · refine .inr (.inl ⟨⟨h, h'⟩, ?_⟩)
        simp only [ψ]
        split_ifs with h0
        · rw [le_antisymm h0 h, hce₀, projIcc_left]
          rfl
        · rfl
      · refine .inr (.inr ⟨h', ?_⟩)
        simp only [ψ]
        rw [if_neg (by linarith), if_neg (by linarith)]
  have hmeet : ∀ a b : S × ℝ, c₀ a ≠ c₁ b := fun a b h => disjoint_left.1 hd
    (hcO₀ (mem_range_self a)).1 (h ▸ (hcO₁ (mem_range_self b)).1)
  have hψi : Injective ψ := fun p q h => by
    rcases hcases p with ⟨hp, e⟩ | ⟨hp, e⟩ | ⟨hp, e⟩ <;>
      rcases hcases q with ⟨hq, e'⟩ | ⟨hq, e'⟩ | ⟨hq, e'⟩ <;> rw [e, e'] at h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (hci₀ h)
      exact Prod.ext (hei₀ h1) h2
    · exact absurd ⟨_, h.symm⟩ (hout₀ (e₀ p.1, p.2) hp)
    · exact absurd h (hmeet _ _)
    · exact absurd ⟨_, h⟩ (hout₀ (e₀ q.1, q.2) hq)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (hΦ.injective h)
      rw [projIcc_of_mem zero_le_one hp, projIcc_of_mem zero_le_one hq] at h2
      exact Prod.ext h1 (congrArg Subtype.val h2)
    · exact absurd ⟨_, h⟩ (hcΦ₁ (e₁ q.1, 1 - q.2) (show 1 - q.2 < 0 by linarith))
    · exact absurd h.symm (hmeet _ _)
    · exact absurd ⟨_, h.symm⟩ (hcΦ₁ (e₁ p.1, 1 - p.2) (show 1 - p.2 < 0 by linarith))
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (hci₁ h)
      exact Prod.ext (hei₁ h1) (sub_right_injective h2)
  obtain ⟨θ, hθ, hθd, hθψ, hθ₀, hθ₁⟩ := exists_smoothProduct
    (isOpenEmbedding_of_injective hψc hψi) hf₀ hfs₀ hfd₀
    (by
      rw [h₀]
      congr 1
      funext y
      show Φ (y, 0) = ψ (y, 0)
      simp [ψ, hce₀]) hf₁ hfs₁ hfd₁
    (by
      rw [h₁]
      congr 1
      funext y
      show Φ (y, 1) = ψ (y, 1)
      simp [ψ, show ¬((1 : ℝ) ≤ 0) from not_le.2 one_pos])
  refine ⟨θ, hθ, hθd, hθψ.trans (range_subset_iff.2 fun p => ?_), hθ₀, hθ₁⟩
  rcases hcases p with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact (hcO₀ (mem_range_self _)).2
  · exact hΦU (mem_range_self _)
  · exact (hcO₁ (mem_range_self _)).2

end NormalSurfaces.TorusIsotopy

namespace NormalSurfaces.TorusUniqueness

open Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Two levels of a smooth product in the interior are moved onto one another by an isotopy
supported in a set that contains the product. -/
theorem isMovedTo_of_levels {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [Nonempty S] {ι : N → M} (hι : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ ι)
    (hιo : IsOpenEmbedding ι) (hιr : range ι = (𝓡∂ 3).interior M) {θ : S × ℝ → N}
    (hθo : IsOpenEmbedding θ)
    (hθd : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ θ p) {U : Set M}
    (hθU : ∀ p, ι (θ p) ∈ U) (a b : ℝ) :
    IsMovedTo U (ι '' range fun y => θ (y, a)) (ι '' range fun y => θ (y, b)) := by
  have hd : ∀ p, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ (ι ∘ θ) p := fun p =>
    (hθd p).comp (K := 𝓡∂ 3) (P := M) (hι (θ p))
  obtain ⟨C, Ψ, hC, hCr, hfix, hΨ, hΨ0, hΨ1⟩ := TorusIsotopy.exists_supported_level
    (K := 𝓡 2) (hιo.comp hθo) (IsLocalDiffeomorph.contMDiff hd)
    (fun p => ((hd p).mfderivToContinuousLinearEquiv (by simp)).bijective) a b
  refine ⟨C, Ψ, hC, hCr.trans ?_, hCr.trans ?_, hfix, hΨ, hΨ0, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact hθU p
  · exact (range_comp_subset_range θ ι).trans hιr.subset
  · rw [← range_comp, ← range_comp, ← range_comp]
    exact congrArg range (funext hΨ1)

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The torus as a compact surface modelled on the plane. -/
theorem exists_planeTorus :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : CompactSpace S) (_ : T2Space S) (_ : Nonempty S)
      (κ : S → Circle × Circle), IsLocalDiffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ κ ∧
      IsOpenEmbedding κ ∧ Surjective κ := by
  obtain ⟨S, _, _, _, _, κ, hκ, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    ((𝓡 1).prod (𝓡 1)) (Circle × Circle) (E' := EuclideanSpace ℝ (Fin 2))
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]))
  have hκs : Surjective κ := range_eq_univ.1 (hκr.trans ModelWithCorners.interior_eq_univ)
  let k : S ≃ₜ Circle × Circle :=
    (IsHomeomorph.mk hκo.continuous hκo.isOpenMap ⟨hκo.injective, hκs⟩).homeomorph κ
  exact ⟨S, _, _, inferInstance, k.symm.compactSpace, k.symm.t2Space, ⟨k.symm (1, 1)⟩, κ, hκ,
    hκo, hκs⟩

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- An incompressible torus is a smoothly embedded surface of the interior. -/
theorem exists_lift_torus {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {ι : N → M} (hι : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ ι) (hιo : IsOpenEmbedding ι)
    (hιr : range ι = (𝓡∂ 3).interior M) {κ : S → Circle × Circle}
    (hκ : IsLocalDiffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ κ) (hκo : IsOpenEmbedding κ)
    (hκs : Surjective κ) {A : Set M} (hA : IsIncompressibleTorus (𝓡∂ 3) A)
    (hAint : A ⊆ (𝓡∂ 3).interior M) :
    ∃ f : S → N, IsEmbedding f ∧ ContMDiff (𝓡 2) (𝓡 3) ∞ f ∧
      (∀ w, Injective (mfderiv (𝓡 2) (𝓡 3) f w)) ∧ ι '' range f = A := by
  obtain ⟨g, hg, rfl⟩ := TorusFamily.exists_isSmoothEmbedding hA
  choose f hf using fun w => hιr.symm ▸ hAint (mem_range_self (κ w))
  have hfc : Continuous f := hιo.isInducing.continuous_iff.2
    ((hg.isEmbedding.continuous.comp hκo.continuous).congr fun w => (hf w).symm)
  have hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f := fun w =>
    (hι (f w)).contMDiffAt_of_comp_o hfc.continuousAt
      (((hg.isImmersion.contMDiff.comp hκ.contMDiff) w).congr_of_eventuallyEq
        (Eventually.of_forall hf))
  refine ⟨f, .of_comp hfc hιo.continuous (by
    rw [show ι ∘ f = g ∘ κ from funext hf]; exact hg.isEmbedding.comp hκo.isEmbedding), hfs,
    fun w => ?_, ?_⟩
  · have h1 := mfderiv_comp w ((hι (f w)).contMDiffAt.mdifferentiableAt (by simp))
      ((hfs w).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp w ((hg.isImmersion.contMDiff _).mdifferentiableAt (by simp))
      ((hκ w).contMDiffAt.mdifferentiableAt (by simp))
    rw [show ι ∘ f = g ∘ κ from funext hf, h2] at h1
    intro u v huv
    refine ((hκ w).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine TorusIsotopy.injective_mfderiv_of_isImmersionAt (hg.isImmersion.isImmersionAt _) ?_
    have e := DFunLike.congr_fun h1
    exact (e u).trans ((congrArg _ huv).trans (e v).symm)
  · rw [← range_comp, show ι ∘ f = g ∘ κ from funext hf, hκs.range_comp]

/-- **SLIDE**: an incompressible torus parallel to another inside an open set is moved onto it by
a smooth isotopy supported in that set. -/
theorem exists_isMovedTo_of_parallel {T T' W U : Set M}
    (hT : IsIncompressibleTorus (𝓡∂ 3) T) (hT' : IsIncompressibleTorus (𝓡∂ 3) T')
    (hW : IsParallelBy T T' W) (hint : W ⊆ (𝓡∂ 3).interior M) (hU : IsOpen U) (hWU : W ⊆ U) :
    IsMovedTo U T T' := by
  obtain ⟨Φ, hΦ, rfl, hΦ₀, hΦ₁⟩ := hW
  obtain ⟨N, _, _, _, _, ι, hι, hιo, hιr⟩ := Canon.exists_interiorManifold (𝓡∂ 3) M
  obtain ⟨S, _, _, _, _, _, _, κ, hκ, hκo, hκs⟩ := exists_planeTorus
  let k : S ≃ₜ Circle × Circle :=
    (IsHomeomorph.mk hκo.continuous hκo.isOpenMap ⟨hκo.injective, hκs⟩).homeomorph κ
  have hΦι : ∀ p, Φ p ∈ range ι := fun p => hιr ▸ hint (mem_range_self p)
  choose Φ' hΦ' using fun p : S × I => hΦι (k p.1, p.2)
  have hΦ'e : IsEmbedding Φ' := by
    let k' : S × I ≃ₜ (Circle × Circle) × I := k.prodCongr (Homeomorph.refl I)
    refine .of_comp (hιo.isInducing.continuous_iff.2 ((hΦ.continuous.comp k'.continuous).congr
      fun p => (hΦ' p).symm)) hιo.continuous ?_
    rw [show ι ∘ Φ' = Φ ∘ k' from funext hΦ']
    exact hΦ.comp k'.isEmbedding
  obtain ⟨f₀, hf₀, hfs₀, hfd₀, hr₀⟩ := exists_lift_torus hι hιo hιr hκ hκo hκs hT
    (hΦ₀ ▸ range_subset_iff.2 fun k => hint (mem_range_self (k, 0)))
  obtain ⟨f₁, hf₁, hfs₁, hfd₁, hr₁⟩ := exists_lift_torus hι hιo hιr hκ hκo hκs hT'
    (hΦ₁ ▸ range_subset_iff.2 fun k => hint (mem_range_self (k, 1)))
  have hlev : ∀ (s : I) (f : S → N) (A : Set M), ι '' range f = A →
      (range fun p => Φ (p, s)) = A → range f = range fun y => Φ' (y, s) := fun s f A hr hA => by
    refine image_injective.2 hιo.injective ?_
    rw [hr, ← hA, ← range_comp, show (ι ∘ fun y => Φ' (y, s)) = (fun p => Φ (p, s)) ∘ k from
      funext fun y => hΦ' (y, s), k.surjective.range_comp]
  obtain ⟨θ, hθo, hθd, hθU, hθ₀, hθ₁⟩ := TorusIsotopy.exists_smoothProduct_of_parallel hΦ'e
    hf₀ hfs₀ hfd₀ (hlev 0 f₀ T hr₀ hΦ₀) hf₁ hfs₁ hfd₁ (hlev 1 f₁ T' hr₁ hΦ₁)
    (hU.preimage hιo.continuous)
    (range_subset_iff.2 fun p => show ι (Φ' p) ∈ U by rw [hΦ']; exact hWU (mem_range_self _))
  rw [← hr₀, ← hθ₀, ← hr₁, ← hθ₁]
  exact isMovedTo_of_levels hι hιo hιr hθo hθd (fun p => hθU (mem_range_self p)) 0 1

end NormalSurfaces.TorusUniqueness
