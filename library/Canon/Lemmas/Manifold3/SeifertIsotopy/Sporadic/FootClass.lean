/-
The feet of arcs whose pushed classes are known.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CornerCrossing
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.HomotopicOff

/-!
# Feet of arc classes

Along an edge join the projection stays at one crossing, so pushed less and less the join is one
germ. Hence the projection of an arc, as a path between the crossings of its corners, is homotopic
off the knot to a path of its class continued by the germs of the corners.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.IsEdgeJoin.exists_isHomotopicOff`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_foot_of_joins`
* `Manifold3.SeifertIsotopy.IsBandPushed.IsArcClass.exists_foot`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {α : ℕ} {a : ℝ × ℝ → M} {Φ : C(SolidTorus, M)}
  {ψ : C(ℝ × ℝ, Cover)} {c c' d d' T : ℝ} {η : I}

namespace IsBandPushed

variable (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η)

theorem coe_germ (z : ↥(bandDomain (h ∘ a) c' d')) (s : I) :
    ((hp.germ z s : {y : M // h y = T}) : M) = pushProj h Θ T Φ (s * η) (ψ z) :=
  rfl

/-- Pushed less and less, a point is off the knot. -/
theorem germ_notMem (z : ↥(bandDomain (h ∘ a) c' d')) {s : I} (hs : 0 < s) :
    ((hp.germ z s : {y : M // h y = T}) : M) ∉ range γ := fun hm =>
  pushPoint_notMem hp.off (mul_pos (show (0 : ℝ) < s from hs) (show (0 : ℝ) < η from hp.pos)) _
    ((hp.flow.levelProj_mem_range_iff hp.level
      (hp.height z z.2 _ (mul_le_of_le_one_left η.2.1 s.2.2))).1 hm)

/-- The germ does not see periods and seams. -/
theorem germ_congr {z z' : ↥(bandDomain (h ∘ a) c' d')}
    (he : coverMap (ψ z) = coverMap (ψ z')) (s : I) : hp.germ z s = hp.germ z' s := by
  refine Subtype.ext ?_
  show levelProj h Θ T (Φ (coverMap (shrinkCover (s * η) (ψ z)))) =
    levelProj h Θ T (Φ (coverMap (shrinkCover (s * η) (ψ z'))))
  obtain ⟨k, hk⟩ := coverMap_eq_iff.1 he
  rw [hk, shrinkCover_shift, coverMap_shift]

variable {hp}

/-- **A join is one germ.** Its path of pushes continues the germ at its corner to one homotopic
off the knot to the germ at its end. -/
theorem IsEdgeJoin.exists_isHomotopicOff [T2Space M] (B : IsBandMap γ α a)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) {z₀ z : ↥(bandDomain (h ∘ a) c' d')}
    {K : Path.Homotopic.Quotient (hp.push z₀) (hp.push z)} (hK : hp.IsEdgeJoin z₀ z K) :
    ∃ (p : Path (hp.push z₀) (hp.push z)) (e : hp.foot z₀ = hp.foot z),
      K = Path.Homotopic.Quotient.mk p ∧
      IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ}
        ((hp.germ z).cast e rfl)
        ((hp.germ z₀).trans (p.map continuous_subtype_val)) := by
  have hK' := hK
  obtain ⟨z', Y, he, hz, hY, rfl⟩ := hK
  have hconst : ∀ s : I, levelProj h Θ T (a (Y s)) = levelProj h Θ T (a z) := by
    set F : I → M := fun s => (hp.foot (Y s) : {y : M // h y = T})
    have hF : Continuous F :=
      continuous_subtype_val.comp (hp.foot.continuous.comp Y.continuous)
    have hsub : range F ⊆ range γ ∩ h ⁻¹' {T} := by
      rintro _ ⟨s, rfl⟩
      refine ⟨(hp.flow.levelProj_mem_range_iff hp.level ?_).2 ?_, hp.height_foot (Y s)⟩
      · rw [← hp.lift _ (Y s).2.1]
        simpa [pushPoint, shrinkCover_zero] using hp.height _ (Y s).2 0 η.2.1
      · exact edge_mem_range B (by rw [hY s]; exact hz)
    have hS : (range F).Subsingleton := by
      by_contra hne
      exact (isPreconnected_range hF).infinite_of_nontrivial (not_subsingleton_iff.1 hne)
        (hfin.subset hsub)
    intro s
    have h1 := hS (mem_range_self s) (mem_range_self 1)
    simp only [F, Y.target] at h1
    exact h1
  have e : hp.foot z₀ = hp.foot z := Subtype.ext (hK'.levelProj_eq B hfin).symm
  refine ⟨_, e, rfl, ?_⟩
  have hsh : Continuous fun x : I × Cover => shrinkCover (x.1 * η) x.2 := by
    show Continuous fun x : I × Cover => ((x.2.1, _) : Cover)
    refine continuous_snd.fst.prodMk (Continuous.subtype_mk ?_ _)
    fun_prop
  have hle : ∀ s : I, s * η ≤ η := fun s => mul_le_of_le_one_left η.2.1 s.2.2
  let G : C(I × I, {y : M // h y = T}) :=
    ⟨fun x => ⟨pushProj h Θ T Φ (x.1 * η) (ψ (Y x.2)),
      hp.flow.height_levelProj hp.level (hp.height _ (Y x.2).2 _ (hle x.1))⟩,
      (((hp.flow.continuous_levelProj hp.continuous).comp ((Φ.continuous.comp
        coverMap.continuous).comp (hsh.comp (f := fun x : I × I => (x.1, ψ (Y x.2)))
          (continuous_fst.prodMk (ψ.continuous.comp
            (continuous_subtype_val.comp (Y.continuous.comp continuous_snd)))))))).subtype_mk _⟩
  have hG0 : ∀ ν : I, G (0, ν) = hp.foot z := fun ν => Subtype.ext (by
    show pushProj h Θ T Φ (0 * η) (ψ (Y ν)) = levelProj h Θ T (a z)
    rw [zero_mul, ← hconst ν, ← hp.lift _ (Y ν).2.1]
    show levelProj h Θ T (Φ (coverMap (shrinkCover 0 (ψ (Y ν))))) = _
    rw [shrinkCover_zero])
  -- the part of the square above a broken line
  let σ' : C(I × I, I) :=
    ⟨fun x => projIcc 0 1 zero_le_one ((1 - (x.1 : ℝ)) * x.2 + x.1 * (2 * x.2)), by fun_prop⟩
  let ν'' : C(I × I, I) :=
    ⟨fun x => projIcc 0 1 zero_le_one
      ((1 - (x.1 : ℝ)) * 1 + x.1 * max (2 * (x.2 : ℝ) - 1) 0), by fun_prop⟩
  have hσν1 : ∀ r : I, σ' (r, 1) = 1 ∧ ν'' (r, 1) = 1 := fun r => by
    refine ⟨projIcc_of_right_le zero_le_one (by simp only [Icc.coe_one]; nlinarith [r.2.1]),
      projIcc_of_right_le zero_le_one ?_⟩
    norm_num
  have hσ0 : ∀ r : I, σ' (r, 0) = 0 := fun r => projIcc_of_le_left zero_le_one (by simp)
  refine ⟨{ toFun := fun x => G (σ' x, ν'' x)
            continuous_toFun := G.continuous.comp (σ'.continuous.prodMk ν''.continuous)
            map_zero_left := fun u => ?_
            map_one_left := fun u => ?_
            prop' := fun r u hu => ?_ }, fun r u h0 h1 hm => ?_⟩
  · have h1 : σ' (0, u) = u := by
      refine Eq.trans (congrArg (projIcc 0 1 zero_le_one) ?_) (projIcc_val _ u)
      simp
    have h2 : ν'' (0, u) = 1 := projIcc_of_right_le zero_le_one (by simp)
    show G (σ' (0, u), ν'' (0, u)) = hp.germ z u
    rw [h1, h2]
    refine Subtype.ext ?_
    show pushProj h Θ T Φ (u * η) (ψ (Y 1)) = _
    rw [Y.target]
    rfl
  · show G (σ' (1, u), ν'' (1, u)) = _
    refine Eq.trans ?_ (Path.trans_apply _ _ u).symm
    split_ifs with hu
    · have h1 : σ' (1, u) = ⟨2 * (u : ℝ), unitInterval.mul_pos_mem_iff two_pos |>.2 ⟨u.2.1, hu⟩⟩ :=
        (congrArg (projIcc 0 1 zero_le_one) (by simp)).trans (projIcc_of_mem zero_le_one _)
      have h2 : ν'' (1, u) = 0 := projIcc_of_le_left zero_le_one (by
        simp [max_eq_right (show 2 * (u : ℝ) - 1 ≤ 0 by linarith)])
      rw [h1, h2]
      refine Eq.trans (Subtype.ext ?_) (hp.germ_congr he _).symm
      show pushProj h Θ T Φ _ (ψ (Y 0)) = _
      rw [Y.source]
      rfl
    · have hu' : 1 < 2 * (u : ℝ) := by linarith [not_le.1 hu]
      have h1 : σ' (1, u) = 1 := projIcc_of_right_le zero_le_one (by
        simp only [Icc.coe_one]
        linarith)
      have h2 : ν'' (1, u) =
          ⟨2 * (u : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hu).le, u.2.2⟩⟩ :=
        (congrArg (projIcc 0 1 zero_le_one)
          (by simp [max_eq_left (show 0 ≤ 2 * (u : ℝ) - 1 by linarith)])).trans
          (projIcc_of_mem zero_le_one _)
      rw [h1, h2]
      refine Subtype.ext ?_
      show pushProj h Θ T Φ (1 * η) (ψ (Y _)) = _
      rw [one_mul]
      rfl
  · rcases hu with rfl | rfl
    · show G (σ' (r, 0), ν'' (r, 0)) = ((hp.germ z).cast e rfl) 0
      rw [hσ0, hG0, Path.source, e]
    · show G (σ' (r, 1), ν'' (r, 1)) = ((hp.germ z).cast e rfl) 1
      rw [(hσν1 r).1, (hσν1 r).2, Path.target]
      refine Subtype.ext ?_
      show pushProj h Θ T Φ (1 * η) (ψ (Y 1)) = _
      rw [one_mul, Y.target]
      rfl
  · have hpos : 0 < σ' (r, u) := by
      have h0' : (0 : ℝ) < u := h0
      show (0 : ℝ) < max 0 (min 1 ((1 - (r : ℝ)) * u + r * (2 * u)))
      exact lt_max_of_lt_right (lt_min one_pos (by nlinarith [r.2.1]))
    exact pushPoint_notMem hp.off
      (mul_pos (show (0 : ℝ) < σ' (r, u) from hpos) (show (0 : ℝ) < η from hp.pos)) _
      ((hp.flow.levelProj_mem_range_iff hp.level (hp.height _ (Y _).2 _ (hle _))).1 hm)

/-- **Joins are absorbed by germs.** A foot which is homotopic off the knot to a pushed path
between the germs at two ends is one to the path closed up by joins, between the germs at the
corners. -/
theorem exists_foot_of_joins [T2Space M] (B : IsBandMap γ α a)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) {z₀ z₁ za zb : ↥(bandDomain (h ∘ a) c' d')}
    {K : Path.Homotopic.Quotient (hp.push z₀) (hp.push za)}
    {K' : Path.Homotopic.Quotient (hp.push z₁) (hp.push zb)}
    (hK : hp.IsEdgeJoin z₀ za K) (hK' : hp.IsEdgeJoin z₁ zb K')
    (pw : Path (hp.push za) (hp.push zb)) {X : Path (hp.foot za) (hp.foot zb)}
    (hX : IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
      (((hp.germ za).trans (pw.map continuous_subtype_val)).trans (hp.germ zb).symm)) :
    ∃ (p : Path (hp.push z₀) (hp.push z₁)) (ea : hp.foot z₀ = hp.foot za)
      (eb : hp.foot z₁ = hp.foot zb),
      Path.Homotopic.Quotient.mk p = (K.trans (Path.Homotopic.Quotient.mk pw)).trans K'.symm ∧
      IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} (X.cast ea eb)
        (((hp.germ z₀).trans (p.map continuous_subtype_val)).trans (hp.germ z₁).symm) := by
  set S := {y : {y : M // h y = T} | (y : M) ∈ range γ}
  obtain ⟨pa, ea, rfl, ha⟩ := hK.exists_isHomotopicOff B hfin
  obtain ⟨pb, eb, rfl, hb⟩ := hK'.exists_isHomotopicOff B hfin
  refine ⟨(pa.trans pw).trans pb.symm, ea, eb, ?_, ?_⟩
  · simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have hmid : ∀ z, (hp.push z : {y : M // h y = T}) ∉ S := fun z => (hp.push z).2
  have hval : ∀ {u v : LevelOff h γ T} (q : Path u v),
      IsOffInside S (q.map continuous_subtype_val) := fun q => fun s _ _ => (q s).2
  have hgerm : ∀ z, IsOffInside S (hp.germ z) := fun z s h0 _ => hp.germ_notMem z h0
  -- the foot, the pushed path between germs, and the joins put in for these
  have h1 := hX.cast ea eb
  have h2 : IsHomotopicOff S
      (((hp.germ za).trans (pw.map continuous_subtype_val)).trans (hp.germ zb).symm |>.cast ea eb)
      ((((hp.germ z₀).trans (pa.map continuous_subtype_val)).trans
        (pw.map continuous_subtype_val)).trans
          ((hp.germ z₁).trans (pb.map continuous_subtype_val)).symm) :=
    (ha.trans_congr (.refl (hval pw)) (hmid za)).trans_congr hb.symm₂ (hmid zb)
  refine (h1.trans h2).trans ?_
  -- moving the brackets
  simp only [Path.map_trans, Path.map_symm, Path.trans_symm]
  set g₀ := hp.germ z₀
  set g₁ := (hp.germ z₁).symm
  set A := pa.map continuous_subtype_val
  set D := (pb.map continuous_subtype_val).symm
  set W' := pw.map continuous_subtype_val
  have hg₀ : IsOffInside S g₀ := hgerm z₀
  have hg₁ : IsOffInside S g₁ := (hgerm z₁).symm
  have hA : IsOffInside S A := hval pa
  have hW' : IsOffInside S W' := hval pw
  have hD : IsOffInside S D := (hval pb).symm
  have n₀ := hmid z₀
  have na := hmid za
  have nb := hmid zb
  have n₁ := hmid z₁
  have s1 := (IsHomotopicOff.trans_assoc (p := (g₀.trans A).trans W') (q := D) (r := g₁)
    (((hg₀.trans hA n₀).trans hW' na).trans (hD.trans hg₁ n₁) nb)).symm
  have s2 : IsHomotopicOff S (((g₀.trans A).trans W').trans D) (g₀.trans ((A.trans W').trans D)) :=
    ((IsHomotopicOff.trans_assoc (hg₀.trans (hA.trans hW' na) n₀)).trans_congr (.refl hD) nb).trans
      (IsHomotopicOff.trans_assoc (hg₀.trans ((hA.trans hW' na).trans hD nb) n₀))
  exact s1.trans (s2.trans_congr (.refl hg₁) n₁)

/-- **The foot of an arc class.** The projected arc, between the crossings of the corners, is
homotopic off the knot to a path of the class continued by the germs of the corners. -/
theorem IsArcClass.exists_foot [T2Space M] (B : IsBandMap γ α a)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) {w : ℝ → ℝ × ℝ}
    (hw : ∀ y ∈ Ioo (-1 : ℝ) 1, |(w y).1| < 1) {z₀ z₁ : ↥(bandDomain (h ∘ a) c' d')}
    {C : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)} (hC : hp.IsArcClass w z₀ z₁ C) :
    ∃ (p : Path (hp.push z₀) (hp.push z₁)) (X : Path (hp.foot z₀) (hp.foot z₁)),
      C = Path.Homotopic.Quotient.mk p ∧
      (∀ s : I, (X s : M) = levelProj h Θ T (a (w (2 * (s : ℝ) - 1)))) ∧
      IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
        (((hp.germ z₀).trans (p.map continuous_subtype_val)).trans (hp.germ z₁).symm) := by
  obtain ⟨za, zb, W, K, K', hW, hK, hK', rfl⟩ := hC
  have hoff : ∀ s : I, 0 < s → s < 1 → a (W s) ∉ range γ := fun s h0 h1 => by
    refine B.interior_off _ (hW s ▸ hw _ ⟨?_, ?_⟩)
    · linarith [show (0 : ℝ) < s from h0]
    · linarith [show (s : ℝ) < 1 from h1]
  obtain ⟨p, ea, eb, hp', hX⟩ := exists_foot_of_joins B hfin hK hK'
    (W.map hp.push.continuous) (hp.isHomotopicOff_push W hoff).symm
  refine ⟨p, (W.map hp.foot.continuous).cast ea eb, hp'.symm, fun s => ?_, hX⟩
  show levelProj h Θ T (a (W s)) = _
  rw [hW]

end IsBandPushed

end Manifold3.SeifertIsotopy
