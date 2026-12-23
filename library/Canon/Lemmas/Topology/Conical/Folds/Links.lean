import Canon.Lemmas.Topology.Conical.FlatCharts
import Canon.Lemmas.Topology.Conical.Folds.RayCharts
import Canon.Lemmas.Topology.Conical.Folds.VertexCharts
import Canon.Lemmas.Topology.Conical.Folds.WallBasics

/-!
# The link of an open mapping cylinder at a wall

The rays of an open mapping cylinder at a wall are the points of a compact singular manifold.  Near
the wall, but off it, the cylinder is the product of this manifold and a vector space.

## Main results

* `Topology.Fold.IsPolarCover.exists_isRays`: the link at a wall.
-/

open Set Filter Topology
open scoped NNReal ContDiff
open Topology.Conical

noncomputable section

namespace Topology.Fold

variable {V V' J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {X₀ A₀ : Set V'} {X₁ U A : Set V} {p : V → V'} {s₀ : Set ℤˣ} {δ₀ δ η : ℝ}
  {n : ℕ} {c₀ : EuclideanSpace ℝ (Fin n) × ℝ → V'} {φ₀ : V' → EuclideanSpace ℝ (Fin n) × ℝ}
  {C : J → Chart (EuclideanSpace ℝ (Fin n)) V} {Q : J → Set ℤˣ}
  {S : J → EuclideanSpace ℝ (Fin n) × ℝ × ℝ → ℝ}

/-- Large labels belong to points near the vertex of a cone. -/
theorem exists_slope {a : ℝ} (ha : 2 < a) : ∃ t : ℝ≥0, 0 < t ∧ t ≤ 1 ∧ √(1 + t ^ 2) / t = a := by
  have h1 : 1 ≤ a ^ 2 - 1 := by nlinarith
  have h2 : 0 < √(a ^ 2 - 1) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨(√(a ^ 2 - 1))⁻¹, by positivity⟩, inv_pos.2 h2,
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h1), ?_⟩
  change √(1 + (√(a ^ 2 - 1))⁻¹ ^ 2) / (√(a ^ 2 - 1))⁻¹ = a
  rw [div_inv_eq_mul, ← Real.sqrt_mul (by positivity), inv_pow, Real.sq_sqrt (by linarith),
    show (1 + (a ^ 2 - 1)⁻¹) * (a ^ 2 - 1) = a ^ 2 by field_simp; ring]
  exact Real.sqrt_sq (by linarith)

/-- **The link of an open mapping cylinder at a wall**: the rays are the points of a compact
singular manifold, and the products of its charts with the coordinates of the wall and the time are
charts of the cylinder. -/
theorem IsPolarCover.exists_isRays
    (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η) (hp : IsFoldMap n X₀ A₀ X₁ U A p)
    (T : ConicallySmoothStratifiedSpace) {i₀ : (X₀ \ A₀ : Set V') → T.carrier}
    {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T.carrier}
    (hT : IsOpenCylinder (X₀ \ A₀) X₁ (U ∩ p ⁻¹' (X₀ \ A₀)) p i₀ i₁)
    {W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} (hW : IsClosed W) (hWA : W = {z | z.1.1 ∈ A})
    (h₁ : ∀ φ ∈ wallCharts hW, (⟨φ.dim, φ.link, φ.str, i₁ ∘ φ.map⟩ :
      BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts)
    (h₀ : ∀ (k : ℕ) (ψ : EuclideanSpace ℝ (Fin (n + 1)) × OpenCone (Fin k) → T.carrier),
      IsSheetChart (U ∩ p ⁻¹' (X₀ \ A₀)) A i₀ i₁ ψ →
        (⟨n + 1, finiteStratifiedSpace (Fin k), (finiteSet (Fin k)).str, ψ⟩ :
          BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts) :
    ∃ (Λ : ConicallySmoothStratifiedSpace)
      (κ : (EuclideanSpace ℝ (Fin n) × ℝ) × Λ.carrier → T.carrier)
      (q : Λ.toStratifiedSpace.poset ≃o T.toStratifiedSpace.poset)
      (lab : ∀ j, labels (C j).sides (Q j) δ → Λ.carrier) (ver : s₀ → Λ.carrier),
      CompactSpace Λ.carrier ∧ Λ.rank = T.rank ∧ IsRays i₀ i₁ s₀ c₀ C Q S δ η κ lab ver ∧
        (∀ w x, WithUpper.ofUpper (T.toStratifiedSpace.strat (κ (w, x))) =
          q (WithUpper.ofUpper (Λ.toStratifiedSpace.strat x))) ∧
        ∀ χ ∈ Λ.charts, ∀ (N : ℕ) (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ]
            (EuclideanSpace ℝ (Fin n) × ℝ) × EuclideanSpace ℝ (Fin χ.dim)),
          (⟨N, χ.link, χ.str, fun z => κ ((e z.1).1, χ.map ((e z.1).2, z.2))⟩ :
            BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts := by
  classical
  have hO := hp.exists_isOpen
  have hUX : U ⊆ X₁ := by
    obtain ⟨O, -, rfl⟩ := hO
    exact inter_subset_left
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    .ofFinrankEq (by simp)
  have hw := stretch_mem (n := n) h.pos
  have hu := unstretch_stretch (n := n) h.pos
  have hc := h.isCover
  -- the points of the rays
  have hP (j) (l : labels (C j).sides (Q j) δ) (w) :
      ray (C j) (Q j) (S j) (stretch η w, l) ∈ X₁ ×ˢ Ioo (0 : ℝ) 1 :=
    prod_mono_left hUX ((h.isPolar j).ray_mem (hc.isFoldChart j) h.le_one l.2 (hw w))
  let P (j) (l : labels (C j).sides (Q j) δ) (w) : T.carrier := i₁ ⟨_, hP j l w⟩
  have hPe {j} {l l' : labels (C j).sides (Q j) δ} (hl : l.1 = l'.1) (w) : P j l w = P j l' w :=
    by rw [Subtype.ext hl]
  choose k f ψ hf hfr hψ hψ₀ hψ₁ using fun σ : s₀ =>
    h.exists_isSheetChart hp.contDiffOn.continuousOn hO hT σ.2 e
  choose m s τ hτe hτl hτ φ hφ hφW using fun x : Σ j, labels (C j).sides (Q j) δ =>
    (h.isPolar x.1).exists_wallChart (hc.isFoldChart x.1) h.le_one hO hW hWA x.2.2
  have hPflat {j l w j' l' w'} (he : P j l w = P j' l' w') : w = w' ∧ ∀ v, P j l v = P j' l' v := by
    obtain ⟨h1, -, h2⟩ := h.ray_flat l.2 l'.2 (hw w) (hw w')
      (congrArg Subtype.val (hT.isOpenEmbedding.injective he))
    exact ⟨by rw [← hu w, h1, hu], fun v => congrArg i₁ (Subtype.ext (h2 _ (hw v)))⟩
  have hψ_ne {σ w j l w'} : ψ σ (w, OpenCone.apex) ≠ P j l w' := fun he => by
    obtain ⟨_, h'⟩ := hψ₀ σ w
    exact hT.ne _ _ (h'.symm.trans he)
  have hψ_eq {σ w σ' w'} (he : ψ σ (w, OpenCone.apex) = ψ σ' (w', OpenCone.apex)) :
      w = w' ∧ σ = σ' := by
    obtain ⟨_, h1⟩ := hψ₀ σ w
    obtain ⟨_, h2⟩ := hψ₀ σ' w'
    have h3 := congrArg φ₀ (congrArg Subtype.val (hT.injective (h1.symm.trans (he.trans h2))))
    have h4 (σ : s₀) (w) := h.mem_sideBox (hw w).1 σ.2 (hw w).2.1.le (hw w).2.2
    simp only [hc.isBoxChart.left_inv _ (h4 _ _), Prod.mk.injEq] at h3
    have h5 := (hw (e w)).2.1
    have h6 := (hw (e w')).2.1
    have h7 : σ = σ' := by
      refine Subtype.ext ?_
      rcases Int.units_eq_one_or σ.1 with hσ | hσ <;>
        rcases Int.units_eq_one_or σ'.1 with hσ' | hσ' <;> simp [hσ, hσ'] at h3 ⊢ <;> linarith
    subst h7
    exact ⟨e.injective (by rw [← hu (e w), Prod.ext h3.1 (mul_left_cancel₀ (by simp) h3.2), hu]),
      rfl⟩
  have hlab {σ : s₀} {t : ℝ≥0} {i : Fin (k σ)} (ht : 0 < t) {j ε} (hf : f σ i = (j, ε))
      {l : labels (C j).sides (Q j) δ} (hl : l.1 = (ε : ℤ) * (√(1 + t ^ 2) / t)) (w) :
      ψ σ (w, OpenCone.mk t i) = P j l (e w) := by
    obtain ⟨_, h'⟩ := hψ₁ σ w t i ht
    exact h'.trans (congrArg i₁ (Subtype.ext (by simp only [hf, hl])))
  let R : Type := (Σ j, labels (C j).sides (Q j) δ) ⊕ s₀
  let pt : R → EuclideanSpace ℝ (Fin (n + 1)) → T.carrier :=
    Sum.elim (fun x w => P x.1 x.2 (e w)) fun σ w => ψ σ (w, OpenCone.apex)
  have hpt {r w r' w'} (he : pt r w = pt r' w') : w = w' ∧ ∀ v, pt r v = pt r' v := by
    rcases r with x | σ <;> rcases r' with x' | σ'
    · obtain ⟨h1, h2⟩ := hPflat he
      exact ⟨e.injective h1, fun v => h2 _⟩
    · exact absurd he.symm hψ_ne
    · exact absurd he hψ_ne
    · obtain ⟨h1, rfl⟩ := hψ_eq he
      exact ⟨h1, fun _ => rfl⟩
  let L : R → ConicallySmoothStratifiedSpace :=
    Sum.elim (fun x => finiteSet (s x)) fun σ => finiteSet (Fin (k σ))
  let H : ∀ r : R, EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (Sum.elim m 0 r)) ×
      OpenCone (L r).carrier → T.carrier :=
    Sum.rec (fun x z => P x.1 ⟨τ x z.2, hτl x (mem_range_self _)⟩ (e z.1)) fun σ z =>
      ψ σ (z.1, z.2.2)
  have hH : ∀ r y, ∃ r', ∀ w, H r (w, y) = pt r' w := by
    rintro (x | σ) y
    · exact ⟨.inl ⟨x.1, ⟨τ x y, hτl x (mem_range_self _)⟩⟩, fun w => rfl⟩
    · rcases OpenCone.eq_apex_or_eq_mk y.2 with hy | ⟨t, i, ht, hy⟩
      · exact ⟨.inr σ, fun w => congrArg (fun c => ψ σ (w, c)) hy⟩
      · have hQ : (f σ i).2 ∈ Q (f σ i).1 := ((hfr σ).le (mem_range_self i)).1
        exact ⟨.inl ⟨_, _, mul_mem_labels (h.isPolar _).subset hQ (by positivity)⟩, fun w =>
          (congrArg (fun c => ψ σ (w, c)) hy).trans (hlab ht rfl rfl w)⟩
  have hH' : ∀ r, ∃ y, ∀ w, H r (w, y) = pt r w := by
    rintro (x | σ)
    · obtain ⟨y, hy⟩ := hτ x
      exact ⟨y, fun w => hPe hy _⟩
    · exact ⟨(0, OpenCone.apex), fun w => rfl⟩
  have hchart : ∀ r, ∃ (N : ℕ) (a : EuclideanSpace ℝ (Fin N) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (Sum.elim m 0 r))),
        (⟨N, (L r).toStratifiedSpace, (L r).str, fun z => H r ((a z.1).1, (a z.1).2, z.2)⟩ :
          BasicChart ConicallySmoothStructure T.toStratifiedSpace) ∈ T.charts := by
    rintro (x | σ)
    · let a : EuclideanSpace ℝ (Fin (n + 1 + m x)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (m x)) := .ofFinrankEq (by simp)
      refine ⟨_, a, ?_⟩
      let a' := a.trans (e.prodCongr (.refl ℝ _))
      have h3 : (fun z => H (.inl x) ((a z.1).1, (a z.1).2, z.2)) = i₁ ∘ φ x _ a' :=
        funext fun z => congrArg i₁ (Subtype.ext (hφ x _ a' z).symm)
      exact h3 ▸ h₁ _ (hφW x _ a')
    · have : Unique (EuclideanSpace ℝ (Fin (Sum.elim m 0 (Sum.inr σ : R)))) :=
        inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
      exact ⟨n + 1, (ContinuousLinearEquiv.prodUnique ..).symm, h₀ _ _ (hψ σ)⟩
  have hPc (j w) : Continuous fun l => P j l w := hT.isOpenEmbedding.continuous.comp
    (.subtype_mk (continuousOn_iff_continuous_domRestrict.1
      ((h.isPolar j).continuousOn_ray (hc.isFoldChart j) (hw w))) _)
  have hK : IsCompact {x | ∃ r y, H r (0, y) = x} := by
    obtain ⟨B, hBc, hB⟩ := h.exists_isCompact_labels (hw (e 0))
    have := hc.finite
    have hψc (σ) : IsCompact ((fun c => ψ σ (0, c)) '' {c | OpenCone.radius c ≤ 1}) :=
      (OpenCone.isCompact_radius_le 1).image
        ((hψ σ).isOpenEmbedding.continuous.comp (by fun_prop))
    convert (isCompact_iUnion fun j => (hBc j).image (hPc j (e 0))).union
      (isCompact_iUnion hψc) using 1
    refine subset_antisymm ?_ (union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun σ => ?_))
    · rintro x ⟨r, y, rfl⟩
      obtain ⟨⟨j, l⟩ | σ, hr'⟩ := hH r y <;> rw [hr']
      · rcases hB j l with ⟨ε, hε, hl⟩ | ⟨i, l', hl', hr⟩
        · obtain ⟨σ, hσ, hσε⟩ := (h.isPolar j).exists_side (hc.isFoldChart j) hε
          obtain ⟨i, hi⟩ : (j, ε) ∈ range (f ⟨σ, hσ⟩) := (hfr _).ge ⟨hε, hσε⟩
          obtain ⟨t, ht, ht1, ht2⟩ := exists_slope hl
          refine .inr (mem_iUnion.2 ⟨_, OpenCone.mk t i, ht1, hlab ht hi ?_ 0⟩)
          rw [ht2, ← mul_assoc]
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
        · exact .inl (mem_iUnion.2 ⟨i, l', hl', congrArg i₁ (Subtype.ext hr.symm)⟩)
      · exact .inr (mem_iUnion.2 ⟨σ, OpenCone.apex, zero_le_one (α := ℝ≥0), rfl⟩)
    · rintro _ ⟨l, -, rfl⟩
      obtain ⟨y, hy⟩ := hH' (.inl ⟨j, l⟩)
      exact ⟨_, y, hy 0⟩
    · rintro _ ⟨c, -, rfl⟩
      exact ⟨.inr σ, (0, c), rfl⟩
  obtain ⟨Λ, κ, q, hΛ, hr, hκ, hκr, hσ, hq, hχ⟩ := T.exists_link hchart (fun r r' w w' y y' he => by
    obtain ⟨a, ha⟩ := hH r y
    obtain ⟨a', ha'⟩ := hH r' y'
    simp only [ha, ha'] at he ⊢
    exact hpt he) hK
  choose σ' hσ' hσκ using hσ
  have hinj {w x x'} (he : κ (w, x) = κ (w, x')) : x = x' := congrArg Prod.snd (hκ.injective he)
  have hX (r) : ∃ x, ∀ w, κ (w, x) = pt r w := by
    obtain ⟨y, hy⟩ := hH' r
    exact ⟨σ' r y, fun w => (hσκ r w y).trans (hy w)⟩
  choose X hX using hX
  have hσX {r y r'} (he : ∀ w, H r (w, y) = pt r' w) : σ' r y = X r' :=
    hinj ((hσκ r 0 y).trans ((he 0).trans (hX r' 0).symm))
  have hemb : IsEmbedding fun x => κ (0, x) := hκ.isEmbedding.comp (isEmbedding_prodMkRight 0)
  refine ⟨Λ, fun z => κ (e.symm z.1, z.2), q, fun j l => X (.inl ⟨j, l⟩), fun σ => X (.inr σ), hΛ,
    hr, ⟨hκ.comp (e.symm.toHomeomorph.prodCongr (.refl _)).isOpenEmbedding, fun j => ?_, ?_,
      fun j l w => ⟨hP j l w, (hX _ _).trans (congrArg (P j l) (e.apply_symm_apply w))⟩,
        fun σ w => ?_, fun σ R => ?_⟩, fun w x => hq _ x,
          fun χ hχ' N a => hχ χ hχ' N (a.trans (e.symm.prodCongr (.refl ℝ _)))⟩
  · refine .of_continuous_injective_isOpenMap (hemb.continuous_iff.2 ?_) (fun l l' he => ?_)
      fun O hO => isOpen_iff_mem_nhds.2 ?_
    · exact (hPc j (e 0)).congr fun l => (hX (.inl ⟨j, l⟩) 0).symm
    · have h1 : P j l (e 0) = P j l' (e 0) := (hX (.inl ⟨j, l⟩) 0).symm.trans
        ((congrArg (fun x => κ (0, x)) he).trans (hX (.inl ⟨j, l'⟩) 0))
      exact Subtype.ext ((h.ray_flat l.2 l'.2 (hw _) (hw _)
        (congrArg Subtype.val (hT.isOpenEmbedding.injective h1))).2.1 rfl)
    · rintro _ ⟨l, hl, rfl⟩
      obtain ⟨O, hO', rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨y, hy⟩ := hτ ⟨j, l⟩
      refine Filter.mem_of_superset (((hσ' (.inl ⟨j, l⟩)).isOpenMap _
        (hO'.preimage (hτe ⟨j, l⟩).continuous)).mem_nhds
          ⟨y, (congrArg (· ∈ O) hy).mpr hl, hσX fun w => hPe hy _⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨τ _ y, hτl _ (mem_range_self _)⟩, hy, (hσX fun w => rfl).symm⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨r, ⟨w, y⟩, hy⟩ := mem_iUnion.1 (hκr.le (mem_range_self (0, x)))
    obtain ⟨r', hr'⟩ := hH r y
    obtain rfl : X r' = x :=
      congrArg Prod.snd (hκ.injective (((hX r' w).trans (hr' w).symm).trans hy))
    rcases r' with ⟨j, l⟩ | σ
    · exact .inl (mem_iUnion.2 ⟨j, l, rfl⟩)
    · exact .inr ⟨σ, rfl⟩
  · obtain ⟨h1, h2⟩ := hψ₀ σ (e.symm w)
    simp only [e.apply_symm_apply] at h1 h2
    exact ⟨h1, (hX _ _).trans h2⟩
  · have hR : 0 < |R| + 1 := by positivity
    refine Filter.mem_of_superset (((hσ' (.inr σ)).isOpenMap {y | OpenCone.radius y.2 < (|R| + 1)⁻¹}
      (isOpen_lt (NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd))
        continuous_const)).mem_nhds
        ⟨(0, OpenCone.apex), inv_pos.2 hR, hσX fun w => rfl⟩) ?_
    rintro _ ⟨⟨y, c⟩, hc', rfl⟩
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, i, ht, rfl⟩
    · exact .inl (hσX fun w => rfl)
    · have hQ := (hfr σ).le (mem_range_self i)
      refine .inr ⟨_, ⟨_, mul_mem_labels (h.isPolar _).subset hQ.1 (by positivity)⟩,
        (hσX fun w => hlab ht rfl rfl w).symm, _, hQ.1, ?_, hQ.2⟩
      have h1 : |R| + 1 < (t : ℝ)⁻¹ := (lt_inv_comm₀ (by exact_mod_cast ht) hR).1 hc'
      have h2 : (t : ℝ)⁻¹ ≤ √(1 + t ^ 2) / t := by
        rw [← one_div]
        gcongr
        exact Real.one_le_sqrt.2 (by simp)
      rw [← mul_assoc]
      rcases Int.units_eq_one_or (f σ i).2 with hs | hs <;> simp only [hs] <;> push_cast <;>
        linarith [le_abs_self R]

end Topology.Fold

end
