/-
The class of a curve with one more mark is continuous in the point and the curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Collision
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ExtraMark
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Limit
import Canon.Lemmas.StableMappingClass.Recon.Framed.Forget

/-!
# Continuity of a further mark

On one curve the class with a further mark is continuous: at a mark by the collision limit, and
elsewhere by that limit followed by forgetting the old point.  On the total space of a ball
family it is continuous too, the fibres near a given one being its images by nearly conformal
maps.

## Main definitions

* `BallFamilyData.base`, `BallFamilyData.fibrePoint`: the coordinates of a point of the total space.
* `BallFamilyData.extraMarkMap`: the class given by a point of the total space.

## Main results

* `tendsto_mk_of_isDeformationWithin`: curves close to convergent ones converge.
* `continuous_extraMarkClass`, `BallFamilyData.continuous_extraMarkMap`.
-/

open Function Set Filter Topology StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n m d : ℕ}

/-- **Curves close to convergent ones converge**: if the `A a` tend to `L` and the `B a` are
eventually within every set and every positive bound of the `A a`, the `B a` tend to `L`. -/
theorem tendsto_mk_of_isDeformationWithin {α : Type*} {l : Filter α}
    {A B : α → StableNodalCurve g n} {L : StableNodalCurve g n}
    (hA : Tendsto (fun a => StableNodalCurve.Moduli.mk (A a)) l (𝓝 (.mk L)))
    (hAB : ∀ δ > (0 : ℝ), ∀ᶠ a in l, ∀ K, (A a).IsDeformationWithin K δ (B a)) :
    Tendsto (fun a => StableNodalCurve.Moduli.mk (B a)) l (𝓝 (.mk L)) := by
  refine tendsto_mk_iff.2 fun K ε hK hd hε => ?_
  set δ := min (ε / 4) (1 / 2) with hδ
  have h0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have h1 : δ ≤ 1 / 2 := min_le_right _ _
  have h2 : δ ≤ ε / 4 := min_le_left _ _
  filter_upwards [tendsto_mk_iff.1 hA K δ hK hd h0, hAB δ h0] with a ha hb
  obtain ⟨K', -, -, h⟩ := exists_isDeformationWithin_comp ha hK hd
  refine (h δ _ (hb K') (by nlinarith)).mono Subset.rfl ?_
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left (show δ * δ ≤ 1 / 4 by nlinarith) hε.le]

/-- Forgetting the old point of a curve with two further marks. -/
theorem forgetClass_relabelMap_snoc_snoc (h : 2 < 2 * g + (m + 1))
    {C : StableNodalCurve g (m + 1)} (hC : C.nodes = 0) {x y : C.carrier}
    {D : StableNodalCurve g (m + 3)}
    (hD : IsPresented D ∅ (Fin.snoc (Fin.snoc C.mark x) y)) (hy : y ∉ range C.mark) :
    forgetClass (show 2 < 2 * g + (m + 2) by omega)
      (relabelMap g (Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2))) (.mk D)) =
        extraMarkClass C y := by
  obtain ⟨D', hD', hP⟩ :=
    exists_presented_relabelMap hD (Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)))
  obtain ⟨E, hE, ⟨e, he, hm⟩, hyE⟩ := exists_presented_extraMark hC hy h
  have hP' := hP.map e
  rw [image_empty] at hP'
  rw [hD', hyE]
  refine forgetClass_eq _ (isStabilisation_of_presented_extraMark (C := E) hE
    (x := e.toEquiv x) ?_)
  convert hP' using 1
  funext j
  simp only [Equiv.symm_swap, comp_apply]
  induction j using Fin.lastCases with
  | last => rw [Fin.snoc_last, Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last]
  | cast k =>
    rw [Fin.snoc_castSucc, hm]
    induction k using Fin.lastCases with
    | last => rw [Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_last]
    | cast i =>
      rw [Equiv.swap_apply_of_ne_of_ne
        ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne)
        (Fin.castSucc_lt_last _).ne, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Forgetting the old point of the sphere glued at the last mark. -/
theorem forgetClass_relabelMap_moduliSection_last (h : 2 < 2 * g + (m + 1))
    (q : StableNodalCurve.Moduli 0 3) (z : StableNodalCurve.Moduli g (m + 1)) :
    forgetClass h (relabelMap g (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))
      (moduliSection g (Fin.last m) q z)) = z := by
  have := subsingleton_moduli_zero_three
  have hperm : (finSumFinEquiv.trans (finCongr rfl)).permCongr
      ((1 : Equiv.Perm (Fin m)).sumCongr (Equiv.swap (0 : Fin 2) 1)) =
        Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    refine Equiv.ext fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      rw [blockPerm_castAdd, Equiv.Perm.one_apply, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [Fin.ext_iff] <;> omega
    | right j =>
      rw [blockPerm_natAdd]
      fin_cases j <;> simp [Equiv.swap_apply_def, Fin.ext_iff]
  have hone : (finSumFinEquiv (m := m) (n := 1)).permCongr
      ((1 : Equiv.Perm (Fin m)).sumCongr 1) = 1 := by
    rw [Equiv.Perm.sumCongr_one]
    exact Equiv.ext fun y => by simp [Equiv.permCongr_apply]
  have key := relabelMap_glueSepMap (g := g) (g₁ := g) (g₂ := 0) (n₁ := m) (n₂ := 2)
    (n := m + 2) (Nat.add_zero g) rfl 1 (Equiv.swap 0 1) z q
  rw [hperm, hone, relabelMap_one, Subsingleton.elim (relabelMap 0 _ q) q] at key
  have hs : moduliSection g (Fin.last m) q z =
      glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl (z, q) := by
    simp [moduliSection, ← Equiv.Perm.one_def, relabelMap_one]
  rw [hs, ← key, ← hs, forgetClass_moduliSection]

/-- **On one curve the class with a further mark depends continuously on the point.** -/
theorem continuous_extraMarkClass {C : StableNodalCurve g (m + 1)} (hC : C.nodes = 0)
    (h : 2 < 2 * g + (m + 1)) : Continuous (extraMarkClass C) := by
  classical
  obtain ⟨q⟩ : Nonempty (StableNodalCurve.Moduli 0 3) := ⟨.mk exists_threePointedSphere.choose⟩
  refine continuous_iff_continuousAt.2 fun x₀ => continuousAt_iff_punctured_nhds.2 ?_
  have hoff : ∀ᶠ x in 𝓝[≠] x₀, x ∉ range C.mark := by
    filter_upwards [nhdsWithin_le_nhds (((finite_range C.mark).sdiff (t := {x₀})).isClosed
      |>.isOpen_compl.mem_nhds fun hx => hx.2 rfl), self_mem_nhdsWithin] with x hx hne hmem
    exact hx ⟨hmem, hne⟩
  by_cases hx₀ : x₀ ∈ range C.mark
  · obtain ⟨i, rfl⟩ := hx₀
    obtain ⟨L, hL⟩ := exists_mk_eq (moduliSection g i q (.mk C))
    let E : C.carrier → StableNodalCurve g (m + 2) := fun x =>
      if hx : ∃ D : StableNodalCurve g (m + 2), IsPresented D ∅ (Fin.snoc C.mark x) then hx.choose
      else L
    have hE : ∀ᶠ x in 𝓝[≠] C.mark i, IsPresented (E x) ∅ (Fin.snoc C.mark x) := by
      filter_upwards [hoff] with x hx
      have hD : ∃ D : StableNodalCurve g (m + 2), IsPresented D ∅ (Fin.snoc C.mark x) :=
        let ⟨D, _, hD, _⟩ := exists_presented_extraMark hC hx h
        ⟨D, hD⟩
      simp only [E, dif_pos hD]
      exact hD.choose_spec
    rw [extraMarkClass_mark C i q]
    exact (tendsto_mk_of_collision hC i q tendsto_id hE).congr'
      (hE.mono fun x hx => (extraMarkClass_eq_mk hx).symm)
  obtain ⟨D, hD, ⟨e, he, hm⟩, hxD⟩ := exists_presented_extraMark hC hx₀ h
  have he₀ : e.toEquiv x₀ = D.mark (Fin.last (m + 1)) := by rw [hm, Fin.snoc_last]
  obtain ⟨L, hL⟩ := exists_mk_eq (moduliSection g (Fin.last (m + 1)) q (.mk D))
  let E : C.carrier → StableNodalCurve g (m + 3) := fun x =>
    if hx : ∃ D' : StableNodalCurve g (m + 3), IsPresented D' ∅ (Fin.snoc D.mark (e.toEquiv x))
    then hx.choose else L
  have hE : ∀ᶠ x in 𝓝[≠] x₀, IsPresented (E x) ∅ (Fin.snoc D.mark (e.toEquiv x)) := by
    filter_upwards [hoff, self_mem_nhdsWithin] with x hx hne
    have hnm : e.toEquiv x ∉ range D.mark := fun ⟨j, hj⟩ => by
      rw [hm] at hj
      induction j using Fin.lastCases with
      | last => exact hne (by simpa using (e.toEquiv.injective hj).symm)
      | cast j => exact hx ⟨j, by simpa using e.toEquiv.injective hj⟩
    have hD' : ∃ D' : StableNodalCurve g (m + 3),
        IsPresented D' ∅ (Fin.snoc D.mark (e.toEquiv x)) :=
      let ⟨D', _, hD', _⟩ := exists_presented_extraMark hD hnm (m := m + 1) (by omega)
      ⟨D', hD'⟩
    simp only [E, dif_pos hD']
    exact hD'.choose_spec
  have hw : Tendsto e.toEquiv (𝓝[≠] x₀) (𝓝[≠] D.mark (Fin.last (m + 1))) := by
    rw [← he₀]
    exact e.mdifferentiable_toFun.continuous.continuousWithinAt.tendsto_nhdsWithin
      fun x hx hxe => hx (e.toEquiv.injective hxe)
  have hlim := tendsto_mk_of_collision hD (Fin.last (m + 1)) q hw hE
  have hcont : Continuous fun z => forgetClass (show 2 < 2 * g + (m + 2) by omega)
      (relabelMap g (Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2))) z) :=
    (continuous_forgetClass_moduli _).comp (map_continuous _)
  have hlim' := (hcont.tendsto _).comp hlim
  rw [forgetClass_relabelMap_moduliSection_last, ← hxD] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [hE, hoff] with x hx hxm
  refine forgetClass_relabelMap_snoc_snoc h hC (x := x₀) ?_ hxm
  obtain ⟨f, hf, hfm⟩ := hx
  refine ⟨biholTrans e f, by rw [image_empty, ← hf, image_empty], fun j => ?_⟩
  rw [hfm]
  refine congrArg f.toEquiv ?_
  induction j using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.snoc_last]
  | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hm]

namespace BallFamilyData

variable (B : BallFamilyData g (m + 1) d)

/-- The parameter of a point of the total space. -/
def base (y : B.total) : BallBase d :=
  ⟨B.proj y, B.range_proj (mem_range_self y)⟩

/-- A point of the total space in its fibre. -/
def fibrePoint (y : B.total) : (B.curve (B.base y)).carrier :=
  ((B.isFibre_incl (B.base y)).2.2.2.1.superset (mem_singleton (B.proj y))).choose

/-- The point is the one included to it. -/
theorem incl_fibrePoint (y : B.total) : B.incl (B.base y) (B.fibrePoint y) = y :=
  ((B.isFibre_incl (B.base y)).2.2.2.1.superset (mem_singleton (B.proj y))).choose_spec

/-- The parameter depends continuously on the point. -/
theorem continuous_base : Continuous B.base :=
  B.continuous_proj.subtype_mk _

/-- The parameter of a point of a fibre. -/
theorem base_incl (b : BallBase d) (x : (B.curve b).carrier) : B.base (B.incl b x) = b :=
  Subtype.ext (B.proj_incl b x)

/-- The class of the curve through a point of the total space with that further mark. -/
def extraMarkMap (y : B.total) : StableNodalCurve.Moduli g (m + 2) :=
  extraMarkClass (B.curve (B.base y)) (B.fibrePoint y)

/-- Its values on a fibre. -/
theorem extraMarkMap_incl (b : BallBase d) (x : (B.curve b).carrier) :
    B.extraMarkMap (B.incl b x) = extraMarkClass (B.curve b) x := by
  have key : ∀ b' x', B.incl b' x' = B.incl b x →
      extraMarkClass (B.curve b') x' = extraMarkClass (B.curve b) x := fun b' x' he => by
    obtain rfl : b' = b := by rw [← B.base_incl b' x', he, B.base_incl]
    rw [(B.isFibre_incl b').2.1 he]
  exact key _ _ (B.incl_fibrePoint _)

/-- **On the total space the class with a further mark is continuous.** -/
theorem continuous_extraMarkMap (h : 2 < 2 * g + (m + 1)) : Continuous B.extraMarkMap := by
  classical
  obtain ⟨q⟩ : Nonempty (StableNodalCurve.Moduli 0 3) := ⟨.mk exists_threePointedSphere.choose⟩
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨b₀, x₀, rfl⟩ : ∃ b x, B.incl b x = y₀ := ⟨_, _, B.incl_fibrePoint y₀⟩
  obtain ⟨ψ, hψ, -, hψN⟩ := B.exists_trivialising b₀
  have : Nonempty (B.curve b₀).carrier := ⟨x₀⟩
  set l := 𝓝 (B.incl b₀ x₀)
  have hb : Tendsto B.base l (𝓝 b₀) := by
    simpa only [B.base_incl] using B.continuous_base.tendsto (B.incl b₀ x₀)
  let x' : B.total → (B.curve b₀).carrier := fun y => invFun (ψ (B.base y)) (B.fibrePoint y)
  have hx'ψ : ∀ᶠ y in l, ψ (B.base y) (x' y) = B.fibrePoint y := by
    filter_upwards [hb.eventually (hψ 1 one_pos)] with y hy
    exact invFun_eq (hy.1.bijective.surjective _)
  have hx' : Tendsto x' l (𝓝 x₀) := fun V hV => by
    obtain ⟨N, hN, hev⟩ := hψN x₀ V hV
    rw [Filter.mem_map]
    filter_upwards [hN, hb.eventually hev, hb.eventually (hψ 1 one_pos)] with y hyN hy hy1
    obtain ⟨v, hv, he⟩ := hy (B.fibrePoint y) (by rwa [B.incl_fibrePoint])
    change invFun (ψ (B.base y)) (B.fibrePoint y) ∈ V
    rwa [← he, leftInverse_invFun hy1.1.bijective.injective v]
  set S := {y | x' y ∈ range (B.curve b₀).mark}
  rw [ContinuousAt, B.extraMarkMap_incl]
  suffices hS : Tendsto B.extraMarkMap (l ⊓ 𝓟 S) (𝓝 (extraMarkClass (B.curve b₀) x₀)) ∧
      Tendsto B.extraMarkMap (l ⊓ 𝓟 Sᶜ) (𝓝 (extraMarkClass (B.curve b₀) x₀)) by
    have := tendsto_sup.2 hS
    rwa [← inf_sup_left, sup_principal, union_compl_self, principal_univ, inf_top_eq] at this
  constructor
  · -- the points at the marks
    have hS' : ∀ᶠ y in l ⊓ 𝓟 S, x' y = x₀ ∧ x' y ∈ range (B.curve b₀).mark := by
      filter_upwards [(hx'.eventually (((finite_range (B.curve b₀).mark).sdiff (t := {x₀})
        ).isClosed.isOpen_compl.mem_nhds fun hx => hx.2 rfl)).filter_mono inf_le_left,
        mem_inf_of_right (mem_principal_self S)] with y hy hyS
      exact ⟨by_contra fun hne => hy ⟨hyS, hne⟩, hyS⟩
    by_cases hx₀ : x₀ ∈ range (B.curve b₀).mark
    swap
    · rw [tendsto_congr' (f₂ := fun _ => extraMarkClass (B.curve b₀) x₀)]
      · exact tendsto_const_nhds
      · filter_upwards [hS'] with y hy
        exact absurd (hy.1 ▸ hy.2) hx₀
    obtain ⟨i, rfl⟩ := hx₀
    rw [extraMarkClass_mark _ i q]
    refine ((((moduliSection g i q).continuous.comp B.continuous_mk_curve).tendsto b₀).comp
      (hb.mono_left inf_le_left)).congr' ?_
    filter_upwards [hS', hx'ψ.filter_mono inf_le_left,
      (hb.eventually (hψ 1 one_pos)).filter_mono inf_le_left] with y hy hyψ hy1
    change moduliSection g i q (.mk (B.curve (B.base y))) =
      extraMarkClass (B.curve (B.base y)) (B.fibrePoint y)
    rw [← hyψ, hy.1, hy1.2.2.2 i, extraMarkClass_mark _ i q]
  -- the points off the marks
  obtain ⟨L, hL⟩ := exists_mk_eq (extraMarkClass (B.curve b₀) x₀)
  let A : B.total → StableNodalCurve g (m + 2) := fun y =>
    if hy : ∃ D : StableNodalCurve g (m + 2), D.nodes = 0 ∧
      IsPresented D ∅ (Fin.snoc (B.curve b₀).mark (x' y)) then hy.choose else L
  let E : B.total → StableNodalCurve g (m + 2) := fun y =>
    if hy : ∃ D : StableNodalCurve g (m + 2), D.nodes = 0 ∧
      IsPresented D ∅ (Fin.snoc (B.curve (B.base y)).mark (B.fibrePoint y)) then hy.choose else L
  have hAE : ∀ᶠ y in l ⊓ 𝓟 Sᶜ, ((A y).nodes = 0 ∧
      IsPresented (A y) ∅ (Fin.snoc (B.curve b₀).mark (x' y))) ∧ ((E y).nodes = 0 ∧
      IsPresented (E y) ∅ (Fin.snoc (B.curve (B.base y)).mark (B.fibrePoint y))) := by
    filter_upwards [mem_inf_of_right (mem_principal_self Sᶜ), hx'ψ.filter_mono inf_le_left,
      (hb.eventually (hψ 1 one_pos)).filter_mono inf_le_left] with y hy hyψ hy1
    have h1 : ∃ D : StableNodalCurve g (m + 2), D.nodes = 0 ∧
        IsPresented D ∅ (Fin.snoc (B.curve b₀).mark (x' y)) :=
      let ⟨D, h0, hD, _⟩ := exists_presented_extraMark (B.nodes_eq b₀) hy h
      ⟨D, h0, hD⟩
    have hnm : B.fibrePoint y ∉ range (B.curve (B.base y)).mark := fun ⟨j, hj⟩ => by
      rw [← hy1.2.2.2 j, ← hyψ] at hj
      exact hy ⟨j, hy1.1.bijective.injective hj⟩
    have h2 : ∃ D : StableNodalCurve g (m + 2), D.nodes = 0 ∧
        IsPresented D ∅ (Fin.snoc (B.curve (B.base y)).mark (B.fibrePoint y)) :=
      let ⟨D, h0, hD, _⟩ := exists_presented_extraMark (B.nodes_eq _) hnm h
      ⟨D, h0, hD⟩
    simp only [A, E, dif_pos h1, dif_pos h2]
    exact ⟨h1.choose_spec, h2.choose_spec⟩
  have hA : Tendsto (fun y => StableNodalCurve.Moduli.mk (A y)) (l ⊓ 𝓟 Sᶜ) (𝓝 (.mk L)) := by
    rw [hL]
    refine (((continuous_extraMarkClass (B.nodes_eq b₀) h).tendsto x₀).comp
      (hx'.mono_left inf_le_left)).congr' (hAE.mono fun y hy => ?_)
    exact extraMarkClass_eq_mk hy.1.2
  rw [← hL]
  refine (tendsto_mk_of_isDeformationWithin (B := E) hA fun δ hδ => ?_).congr'
    (hAE.mono fun y hy => (extraMarkClass_eq_mk hy.2.2).symm)
  filter_upwards [hAE, hx'ψ.filter_mono inf_le_left,
    (hb.eventually (hψ δ hδ)).filter_mono inf_le_left]
    with y hyAE hyψ hy K
  obtain ⟨⟨hA0, a, -, ham⟩, hE0, e, -, hem⟩ := hyAE
  obtain ⟨hhom, hc, hdil, hmark⟩ := hy
  have hrl : ∀ {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
      (f : RiemannSurface.Biholomorph X Y), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.toEquiv :=
    fun f => contMDiff_real_of_mdifferentiable f.mdifferentiable_toFun
  refine isDeformationWithin_of_homeomorph hA0 hE0
    (((biholHomeomorph a).symm.trans hhom.homeomorph).trans (biholHomeomorph e))
    ((hrl e).comp (hc.comp (hrl (biholSymm a)))) ?_ (fun j => ?_) K
  · have h1 : HasDilatationLE (ψ (B.base y) ∘ a.toEquiv.symm) univ δ := by
      simpa using HasDilatationLE.comp (δ := δ) (ε := 0) (hdil.mono (subset_univ _) le_rfl)
        (hasDilatationLE_of_isOpenEmbedding a.mdifferentiable_invFun
          (biholHomeomorph a).symm.isOpenEmbedding univ le_rfl)
        (fun z _ => (hrl (biholSymm a)).mdifferentiableAt one_ne_zero)
        (fun z _ => hc.mdifferentiableAt one_ne_zero) (by simp)
    have h2 : HasDilatationLE (e.toEquiv ∘ ψ (B.base y) ∘ a.toEquiv.symm) univ δ := by
      simpa using HasDilatationLE.comp (δ := 0) (hasDilatationLE_of_isOpenEmbedding
        e.mdifferentiable_toFun (biholHomeomorph e).isOpenEmbedding _ le_rfl) h1
        (fun z _ => (hc.comp (hrl (biholSymm a))).mdifferentiableAt one_ne_zero)
        (fun z _ => (hrl e).mdifferentiableAt one_ne_zero) (by simp)
    exact h2
  · change e.toEquiv (ψ (B.base y) (a.toEquiv.symm ((A y).mark j))) = (E y).mark j
    rw [ham, a.toEquiv.symm_apply_apply, hem]
    refine congrArg e.toEquiv ?_
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last, hyψ]
    | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hmark]

end BallFamilyData

end StableMappingClass.Recon
