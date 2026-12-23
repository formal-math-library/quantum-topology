/-
The boundary of a compact Seifert fibred space consists of circle bundles over circles.
-/
import Canon.Lemmas.Manifold3.SeifertVolume.Tubes
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Topology.CircleBundleAnnulus
import Canon.Lemmas.Topology.MappingTorus.Presentation
import Canon.Lemmas.Topology.OpenArcFinite

/-!
# The boundary circles of a space of fibres

The fibres of a Seifert fibration that lie in the boundary form a closed set of the space of
fibres. Around a boundary fibre this set is an open arc of the unit circle of the model plane, and
the boundary over the arc is the arc times the circle. In a compact space finitely many arcs cover
the set, so it is a finite union of circles, and the boundary over each of them is the mapping
torus of the identity or of the inversion of the circle.

## Main results

* `Manifold3.SeifertFibration.exists_boundary_arc`: the arcs, with the products over them.
* `Manifold3.SeifertFibration.exists_boundary_presentations`: the boundary as mapping tori.
-/

noncomputable section

open Set Topology Metric Filter
open scoped Real

universe u

namespace Manifold3

variable {S : Type u} [TopologicalSpace S]

/-- Around a boundary fibre the fibres of the boundary form an open arc, over which the boundary is
the arc times the circle. -/
theorem SeifertFibration.exists_boundary_arc (F : SeifertFibration S)
    {B : Set (Quotient F.fibres)}
    (hB : F.fibreMk ⁻¹' B = TopManifold.boundary 3 S) (b : ↥B) :
    ∃ (g : ℝ → ↥B) (Θ : ℝ × Circle → ↥(F.fibreMk ⁻¹' B)), IsOpenEmbedding g ∧ b ∈ range g ∧
      IsOpenEmbedding Θ ∧ (∀ a, B.restrictPreimage F.fibreMk (Θ a) = g a.1) ∧
      range Θ = B.restrictPreimage F.fibreMk ⁻¹' range g := by
  have : T2Space S := F.isOrientableManifold.t2Space
  have hsurj : ∀ c : ↥B, ∃ y : ↥(F.fibreMk ⁻¹' B), B.restrictPreimage F.fibreMk y = c := fun c => by
    obtain ⟨y, hy⟩ := F.fibreMk_surjective c.1
    exact ⟨⟨y, by rw [mem_preimage, hy]; exact c.2⟩, Subtype.ext hy⟩
  obtain ⟨x, rfl⟩ := hsurj b
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := F.exists_nhds_nat (x : S)
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  have hxU : (x : S) ∈ U := hcU (F.fibres.refl _)
  have hsph : ∀ (y : N), (y : S) ∈ U → (F.fibreMk (y : S) ∈ B ↔ ‖((e y).1 : ℂ)‖ = 1) :=
    fun y hy => by
      rw [← mem_boundary_iff_norm_fst hU hUN hy (e := e), ← hB]
      rfl
  set a := e ⟨x, hUN hxU⟩ with ha
  have ha1 : ‖(a.1 : ℂ)‖ = 1 := (hsph _ hxU).1 x.2
  -- the arc through the point on the side of the model
  let η₀ : ℝ → closedBall (0 : ℂ) 1 × Circle := fun s =>
    (⟨(Circle.exp s : ℂ) * a.1, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, ha1, one_mul]⟩, a.2)
  have hη₀c : Continuous η₀ := by fun_prop
  have hη₀0 : η₀ 0 = a := Prod.ext (Subtype.ext (by simp [η₀])) rfl
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ((e.symm (η₀ s) : N) : S) ∈ U :=
    (continuous_subtype_val.comp (e.symm.continuous.comp hη₀c)).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simp [hη₀0, ha, hxU]))
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ := Metric.eventually_nhds_iff.1 hnear
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
  set δ := min δ₀ (π / q)
  have hδ : 0 < δ := lt_min hδ₀ (div_pos Real.pi_pos hq0)
  let h : ℝ → ℝ := OpenPartialHomeomorph.univBall (0 : ℝ) δ
  have hh : IsOpenEmbedding h := (OpenPartialHomeomorph.univBall (0 : ℝ) δ).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)
  have hh0 : h 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hhδ : ∀ t, |h t| < δ := fun t => by
    have ht : h t ∈ ball (0 : ℝ) δ := by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℝ) hδ]
      exact (OpenPartialHomeomorph.univBall (0 : ℝ) δ).map_source
        (by simp [OpenPartialHomeomorph.univBall_source])
    simpa [Real.norm_eq_abs] using ht
  let η : ℝ → closedBall (0 : ℂ) 1 × Circle := fun t => η₀ (h t)
  have hηU : ∀ t, ((e.symm (η t) : N) : S) ∈ U := fun t =>
    hδ₀U (by rw [Real.dist_eq, sub_zero]; exact (hhδ t).trans_le (min_le_left _ _))
  have hηB : ∀ t θ, F.fibreMk (e.symm (solidTorusAct p q θ (η t)) : S) ∈ B := fun t θ => by
    have h1 : F.fibreMk (e.symm (η t) : S) ∈ B :=
      (hsph _ (hηU t)).2 (by simp [η, η₀, ha1])
    have h2 : F.fibreMk (e.symm (η t) : S) =
        F.fibreMk (e.symm (solidTorusAct p q θ (η t)) : S) :=
      F.fibreMk_eq_iff.2 ((he _ _).2 ⟨θ, by simp⟩)
    rwa [← h2]
  let Θ : ℝ × Circle → ↥(F.fibreMk ⁻¹' B) := fun z =>
    ⟨(e.symm (solidTorusAct p q z.2 (η z.1)) : S), hηB z.1 z.2⟩
  have hΘc : Continuous Θ :=
    (continuous_subtype_val.comp (e.symm.continuous.comp ((continuous_solidTorusAct p q).comp
      (continuous_snd.prodMk ((hη₀c.comp hh.continuous).comp continuous_fst))))).subtype_mk _
  let g : ℝ → ↥B := fun t => B.restrictPreimage F.fibreMk (Θ (t, 1))
  have hΘg : ∀ z, B.restrictPreimage F.fibreMk (Θ z) = g z.1 := fun z =>
    Subtype.ext (F.fibreMk_eq_iff.2 ((he _ _).2 ⟨z.2⁻¹, by
      simp [solidTorusAct_one, ← solidTorusAct_mul]⟩))
  -- the part of the boundary in the model, projected to the circle
  let ω : {y : ↥(F.fibreMk ⁻¹' B) // (y : S) ∈ U} → Circle := fun y =>
    ⟨modelProj p q e ⟨y.1, hUN y.2⟩, mem_sphere_zero_iff_norm.2 (by
      rw [norm_modelProj, (hsph ⟨y.1, hUN y.2⟩ y.2).1 y.1.2, one_pow])⟩
  have hωc : Continuous ω := by
    refine Continuous.subtype_mk (continuous_modelProj.comp ?_) _
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hωeq : ∀ y y', ω y = ω y' ↔
      B.restrictPreimage F.fibreMk y.1 = B.restrictPreimage F.fibreMk y'.1 := fun y y' =>
    ⟨fun h => Subtype.ext ((modelProj_eq_iff hpq hq he).1 (congrArg Subtype.val h :)),
      fun h => Subtype.ext ((modelProj_eq_iff hpq hq he).2 (congrArg Subtype.val h :))⟩
  let v₀ : Circle := ω ⟨x, hxU⟩
  let c : ℝ → Circle := fun t => Circle.exp (q * h t) * v₀
  have hcinj : Function.Injective c := fun t t' htt => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_right_cancel htt)
    have hb : ∀ s, |(q : ℝ) * h s| < π := fun s => by
      rw [abs_mul, Nat.abs_cast, mul_comm, ← lt_div_iff₀ hq0]
      exact (hhδ s).trans_le (min_le_right _ _)
    have h1 := abs_lt.1 (hb t)
    have h2 := abs_lt.1 (hb t')
    have h3 : |(m : ℝ) * (2 * π)| < 1 * (2 * π) := by
      rw [abs_lt]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      mul_lt_mul_iff_of_pos_right (by positivity)] at h3
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [Int.cast_zero, zero_mul, add_zero] at hm
    exact hh.injective (mul_left_cancel₀ hq0.ne' hm)
  have hcopen : IsOpenMap c :=
    (Homeomorph.mulRight v₀).isOpenMap.comp (isLocalHomeomorph_circleExp.isOpenMap.comp
      ((Homeomorph.mulLeft₀ (q : ℝ) hq0.ne').isOpenMap.comp hh.isOpenMap))
  have hΘU : ∀ t, ((Θ (t, 1) : ↥(F.fibreMk ⁻¹' B)) : S) ∈ U := fun t => by
    simpa [Θ, solidTorusAct_one] using hηU t
  have hωc' : ∀ t, ω ⟨Θ (t, 1), hΘU t⟩ = c t := fun t => by
    apply Subtype.ext
    refine Eq.trans ?_ (Circle.coe_mul (Circle.exp (q * h t)) v₀).symm
    simp [ω, v₀, η, η₀, Θ, modelProj, tubeProj, solidTorusAct_one, ← ha, mul_pow,
      ← Complex.exp_nat_mul, Circle.coe_exp, mul_assoc]
  have hginj : Function.Injective g := fun t t' htt => hcinj <| by
    rw [← hωc', ← hωc']
    exact (hωeq _ _).2 htt
  have hp : IsOpenMap (B.restrictPreimage F.fibreMk) := F.isOpenMap_fibreMk.restrictPreimage B
  have hgopen : IsOpenMap g := by
    intro I hI
    have hgI : g '' I =
        B.restrictPreimage F.fibreMk '' (Subtype.val '' (ω ⁻¹' (c '' I))) := by
      ext b'
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Θ (t, 1), ⟨⟨Θ (t, 1), hΘU t⟩, ⟨t, ht, (hωc' t).symm⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, ⟨t, ht, hty⟩, rfl⟩, rfl⟩
        exact ⟨t, ht, (hωeq _ _).1 ((hωc' t).trans hty)⟩
    rw [hgI]
    exact hp _ ((hU.preimage continuous_subtype_val).isOpenMap_subtype_val _
      ((hcopen I hI).preimage hωc))
  have hgc : Continuous g :=
    F.continuous_fibreMk.restrictPreimage.comp (hΘc.comp (continuous_id.prodMk continuous_const))
  have hg : IsOpenEmbedding g := .of_continuous_injective_isOpenMap hgc hginj hgopen
  have hΘinj : ∀ t, Function.Injective fun θ => Θ (t, θ) := fun t θ θ' hθ => by
    have hne : ((η t).1 : ℂ) ≠ 0 := norm_pos_iff.1 (by simp [η, η₀, ha1])
    refine solidTorusAct_injective (by exact hpq) hne ?_
    exact e.symm.injective (Subtype.ext (congrArg Subtype.val hθ :))
  have hΘsurj : ∀ t y, B.restrictPreimage F.fibreMk y = g t → ∃ θ, Θ (t, θ) = y := by
    intro t y hy
    have hr : F.fibres.r (e.symm (solidTorusAct p q 1 (η t)) : S) (y : S) :=
      F.fibreMk_eq_iff.1 (congrArg Subtype.val hy).symm
    have hyN : (y : S) ∈ N := hsat _ (e.symm (solidTorusAct p q 1 (η t))).2 _ hr
    obtain ⟨θ, hθ⟩ := (he _ ⟨y, hyN⟩).1 hr
    rw [e.apply_symm_apply, ← solidTorusAct_mul, mul_one] at hθ
    exact ⟨θ, Subtype.ext (by simp [Θ, ← hθ])⟩
  obtain ⟨hΘ, hrange⟩ := isOpenEmbedding_of_comp_eq (F.continuous_fibreMk.restrictPreimage)
    hg hΘc hΘg hΘinj hΘsurj
  refine ⟨g, Θ, hg, ⟨0, Subtype.ext ?_⟩, hΘ, hΘg, hrange⟩
  have h1 : Θ (0, 1) = x := Subtype.ext (by
    simp [Θ, η, hh0, hη₀0, ha, solidTorusAct_one])
  exact congrArg (fun y => F.fibreMk y.1) h1

/-- The boundary of a compact Seifert fibred space splits into finitely many closed pieces, each
a mapping torus of the identity or of the inversion of the circle. -/
theorem SeifertFibration.exists_boundary_presentations [CompactSpace S]
    (F : SeifertFibration S) :
    ∃ (k : ℕ) (Y : Fin k → Set S), (∀ i, IsClosed (Y i)) ∧
      Pairwise (Function.onFun Disjoint Y) ∧ (⋃ i, Y i) = TopManifold.boundary 3 S ∧
      ∀ i, ∃ q : Circle × ℝ → ↥(Y i),
        MappingTorusB.IsPresentation (Homeomorph.refl Circle) q ∨
          MappingTorusB.IsPresentation (Homeomorph.inv Circle) q := by
  have : T2Space S := F.isOrientableManifold.t2Space
  have := F.t2Space_fibreSpace
  obtain ⟨-, -, hchart, -, -⟩ := F.isOrientableManifold
  let B : Set (Quotient F.fibres) := F.fibreMk '' TopManifold.boundary 3 S
  have hB : F.fibreMk ⁻¹' B = TopManifold.boundary 3 S := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨z, hz, hzy⟩
    exact F.mem_boundary_of_rel hz (F.fibreMk_eq_iff.1 hzy.symm)
  have hclosed : IsClosed (TopManifold.boundary 3 S) :=
    TopManifold.isClosed_boundary_of_forall_exists_chart fun y =>
      ⟨chartAt (EuclideanHalfSpace 3) y, mem_chart_source _ y⟩
  have : CompactSpace ↥B :=
    isCompact_iff_compactSpace.1 (hclosed.isCompact.image F.continuous_fibreMk)
  choose g Θ hg hgb hΘ hpΘ hΘr using F.exists_boundary_arc hB
  -- finitely many arcs form finitely many circles
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => range (g b))
    (fun b => (hg b).isOpen_range) fun b _ => mem_iUnion.2 ⟨b, hgb b⟩
  obtain ⟨𝒞, h𝒞fin, h𝒞dis, h𝒞un, h𝒞⟩ := OpenArc.exists_finite_pairwiseDisjoint_of_finite
    (t.finite_toSet.image g) (by rintro _ ⟨b, -, rfl⟩; exact hg b)
  have hcov : ⋃₀ 𝒞 = univ := by
    rw [h𝒞un]
    refine eq_univ_of_forall fun b => ?_
    obtain ⟨b', hb', hbb'⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    exact mem_iUnion₂.2 ⟨g b', mem_image_of_mem g hb', hbb'⟩
  have hcircle : ∀ C ∈ 𝒞, ∃ γ : Circle → ↥B, IsEmbedding γ ∧ range γ = C := by
    intro C hC
    refine (h𝒞 C hC).2.resolve_left fun ⟨χ, hχ, hχr⟩ => ?_
    have hCc : IsClosed C := by
      rw [← isOpen_compl_iff]
      have hCeq : Cᶜ = ⋃₀ (𝒞 \ {C}) := by
        ext y
        refine ⟨fun hy => ?_, fun ⟨C', hC', hy⟩ hy' =>
          disjoint_left.1 (h𝒞dis hC'.1 hC hC'.2) hy hy'⟩
        obtain ⟨C', hC', hy'⟩ := mem_sUnion.1 (hcov.symm ▸ mem_univ y)
        exact ⟨C', ⟨hC', fun h => hy (h ▸ hy')⟩, hy'⟩
      rw [hCeq]
      exact isOpen_sUnion fun C' hC' => (h𝒞 C' hC'.1).1
    refine noncompact_univ ℝ (hχ.isEmbedding.isCompact_iff.2 ?_)
    rw [image_univ, hχr]
    exact hCc.isCompact
  choose γ hγ hγr using fun C : h𝒞fin.toFinset => hcircle C.1 (h𝒞fin.mem_toFinset.1 C.2)
  let ι := h𝒞fin.toFinset.equivFin.symm
  refine ⟨_, fun i => F.fibreMk ⁻¹' range (Subtype.val ∘ γ (ι i)),
    fun i => (isCompact_range (continuous_subtype_val.comp (hγ _).continuous)).isClosed.preimage
      F.continuous_fibreMk, fun i j hij => ?_, ?_, fun i => ?_⟩
  · refine Disjoint.preimage _ ?_
    rw [range_comp, range_comp, hγr, hγr]
    exact disjoint_image_of_injective Subtype.val_injective
      (h𝒞dis (h𝒞fin.mem_toFinset.1 (ι i).2) (h𝒞fin.mem_toFinset.1 (ι j).2)
        fun h => hij (ι.injective (Subtype.ext h)))
  · refine Subset.antisymm (iUnion_subset fun i y hy => ?_) fun y hy => ?_
    · obtain ⟨v, hv⟩ := hy
      rw [← hB, mem_preimage, ← hv]
      exact (γ (ι i) v).2
    · obtain ⟨C, hC, hyC⟩ :=
        mem_sUnion.1 (hcov.symm ▸ mem_univ (⟨F.fibreMk y, mem_image_of_mem _ hy⟩ : ↥B))
      obtain ⟨v, hv⟩ : _ ∈ range (γ ⟨C, h𝒞fin.mem_toFinset.2 hC⟩) := by
        rw [hγr]
        exact hyC
      refine mem_iUnion.2 ⟨ι.symm ⟨C, h𝒞fin.mem_toFinset.2 hC⟩, v, ?_⟩
      rw [Function.comp_apply, Equiv.apply_symm_apply, hv]
  -- over a circle the bundle is pulled back to the plane
  set γ' := γ (ι i)
  have hγ' : IsEmbedding γ' := hγ _
  let f : ℝ × ℝ → ↥B := fun z => γ' (Circle.exp (2 * π * z.1))
  have hfc : Continuous f := hγ'.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
  have hfper : ∀ s t, f (s + 1, t) = f (s, t) := fun s t => by
    simp only [f]
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  let π' : ↥(F.fibreMk ⁻¹' B) → ↥B := B.restrictPreimage F.fibreMk
  have hloc : ∀ b, ∃ A ∈ 𝓝 b, ∃ (Φ : ↥(F.fibreMk ⁻¹' B) × (ℝ × ℝ) → Circle)
      (Ψ : (ℝ × ℝ) × Circle → ↥(F.fibreMk ⁻¹' B)), IsTrivialPullback π' f A Φ Ψ := by
    intro b
    let c := f b
    let G := (hg c).toOpenPartialHomeomorph (g c)
    let T := (hΘ c).toOpenPartialHomeomorph (Θ c)
    refine ⟨f ⁻¹' range (g c), ((hg c).isOpen_range.preimage hfc).mem_nhds (hgb c),
      fun z => (T.symm z.1).2, fun z => Θ c (G.symm (f z.1), z.2), ?_⟩
    have hGs : ∀ b' ∈ f ⁻¹' range (g c), g c (G.symm (f b')) = f b' := fun b' hb' =>
      G.right_inv (by simpa [G] using hb')
    refine ⟨?_, ?_, fun b' hb' v => (hpΘ c _).trans (hGs b' hb'), fun b' hb' v => ?_,
      fun y b' hb' hy => ?_⟩
    · refine continuous_snd.comp_continuousOn (T.symm.continuousOn.comp
        continuous_fst.continuousOn fun z hz => ?_)
      simp only [T, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target]
      rw [hΘr, mem_preimage]
      change π' z.1 ∈ range (g c)
      rw [hz.2]
      exact hz.1
    · refine (hΘ c).continuous.comp_continuousOn
        ((G.symm.continuousOn.comp (hfc.comp continuous_fst).continuousOn fun z hz => ?_).prodMk
          continuous_snd.continuousOn)
      simpa [G] using hz.1
    · exact congrArg Prod.snd ((hΘ c).injective.eq_iff.1 (T.right_inv (by simp [T])))
    · obtain ⟨⟨s, w⟩, rfl⟩ : y ∈ range (Θ c) := by
        rw [hΘr, mem_preimage]
        change π' y ∈ range (g c)
        rw [hy]
        exact hb'
      obtain rfl : G.symm (f b') = s :=
        (hg c).injective ((hGs b' hb').trans (hy.symm.trans (hpΘ c _)))
      have hw := (hΘ c).injective (T.right_inv (show Θ c (G.symm (f b'), w) ∈ T.target by simp [T]))
      change Θ c (G.symm (f b'), (T.symm _).2) = _
      rw [hw]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPinj, hPsurj⟩ := exists_twisted_param hfper hloc
  obtain ⟨φ, hφ⟩ : ∃ φ : Circle ≃ₜ Circle, (∀ v, J (φ v) = v) ∧
      (φ = Homeomorph.refl Circle ∨ φ = Homeomorph.inv Circle) := by
    rcases hJ with rfl | rfl
    · exact ⟨Homeomorph.refl _, fun v => rfl, Or.inl rfl⟩
    · exact ⟨Homeomorph.inv _, fun v => inv_inv v, Or.inr rfl⟩
  let Q : Circle × ℝ → ↥(F.fibreMk ⁻¹' range (Subtype.val ∘ γ')) := fun a =>
    ⟨(P ((a.2, 0), a.1)).1,
      ⟨Circle.exp (2 * π * a.2), (congrArg Subtype.val (hPp ((a.2, 0), a.1))).symm⟩⟩
  have hQc : Continuous Q :=
    (continuous_subtype_val.comp (hPc.comp (by fun_prop))).subtype_mk _
  have hQ1 : ∀ a : Circle × ℝ, Q (φ a.1, a.2 + 1) = Q a := fun a => by
    have h : P ((a.2 + 1, 0), φ a.1) = P ((a.2, 0), a.1) := by rw [hPJ, hφ.1]
    exact Subtype.ext (congrArg Subtype.val h :)
  have hshift := fun n a => MappingTorusB.apply_shift_of_invariant φ hQ1 n a
  have hfib : ∀ a a', Q a = Q a' ↔ MappingTorusB.SameOrbit φ a a' := by
    refine fun a a' => ⟨fun haa => ?_, fun ⟨n, hn⟩ => hn ▸ (hshift n a).symm⟩
    have hP : P ((a.2, 0), a.1) = P ((a'.2, 0), a'.1) :=
      Subtype.ext (congrArg Subtype.val haa :)
    have hf : f (a.2, 0) = f (a'.2, 0) := by rw [← hPp (_, a.1), hP, hPp]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ'.injective hf)
    have hm' : a.2 + ((-m : ℤ) : ℝ) = a'.2 := by
      have h2 : (0 : ℝ) < 2 * π := by positivity
      push_cast
      nlinarith
    have h1 : Q (MappingTorusB.shift φ (-m) a) = Q a' := (hshift _ a).trans haa
    refine ⟨-m, (Prod.ext ?_ ?_).symm⟩
    · refine hPinj (a'.2, 0) ?_
      have h2 : P (((MappingTorusB.shift φ (-m) a).2, 0), (MappingTorusB.shift φ (-m) a).1) =
          P ((a'.2, 0), a'.1) := Subtype.ext (congrArg Subtype.val h1 :)
      rwa [MappingTorusB.shift_apply_snd, hm'] at h2
    · rw [MappingTorusB.shift_apply_snd, hm']
  have hQs : Function.Surjective Q := by
    rintro ⟨y, v, hv⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    have hy : F.fibreMk y ∈ B := hv ▸ (γ' (Circle.exp s)).2
    obtain ⟨w, hw⟩ := hPsurj (s / (2 * π), 0) ⟨y, hy⟩ (Subtype.ext (by
      refine hv.symm.trans ?_
      simp only [f, Function.comp_apply]
      congr 3
      field_simp))
    exact ⟨(w, s / (2 * π)), Subtype.ext (congrArg Subtype.val hw :)⟩
  -- a period is compact
  have hq : IsQuotientMap Q := by
    let j : Circle × ↥(Icc (0 : ℝ) 1) → Circle × ℝ := Prod.map id Subtype.val
    have hj : Continuous j := continuous_id.prodMap continuous_subtype_val
    have hjs : Function.Surjective (Q ∘ j) := fun y => by
      obtain ⟨a, rfl⟩ := hQs y
      obtain ⟨n, hn, -⟩ := MappingTorusB.existsUnique_shift_mem_Ico φ 0 a
      exact ⟨((MappingTorusB.shift φ n a).1, ⟨_, hn.1, by linarith [hn.2]⟩), hshift n a⟩
    exact IsQuotientMap.of_comp hj hQc ((hQc.comp hj).isClosedMap.isQuotientMap (hQc.comp hj) hjs)
  refine ⟨Q, ?_⟩
  rcases hφ.2 with rfl | rfl
  · exact Or.inl ⟨hq, hfib⟩
  · exact Or.inr ⟨hq, hfib⟩

end Manifold3
