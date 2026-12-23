import Canon.Lemmas.Bordism.Higher.SmoothGraph
import Canon.Lemmas.Supplements.FramedPoints.Framing
import Canon.Lemmas.Supplements.FramedPoints.Pullback

/-!
# Shrinking a framed object to its points over the centre of the box

A framed object of the bordism categories is joined by a path to the unit boxes placed over its
points at a given place of its box, with the constant framings that it has there.

## Main definitions and results

* `Supplements.FramedPoints.strand`: the graph of a unit box placed over a point of `ℝ^∞`.
* `Supplements.FramedPoints.exists_edge`: the path.
-/

open Bundle Matrix Filter Topology
open scoped ContDiff

noncomputable section

namespace Supplements.FramedPoints

open HigherBord

variable {r n l : ℕ}

/-- The graph of the unit box placed over the point `v` of `ℝ^∞`, framed by a matrix. -/
def strand (v : ℕ → ℝ) (g : GeneralLinearGroup (Fin n) ℝ) :
    Set (GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0) :=
  {z | z.1.1.1 = v ∧ z.1.1.2 ∈ boxFamily (fun _ : Fin n => IntSimplex.unitFamily 0 0) ∧
    z.1.2.1 = 0 ∧ z.2 = ⟨PUnit.unit, WithLp.toLp 2 ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ z.1.2.2)⟩}

variable [NeZero n]

/-- Where a family of objects does not move in `ℝ^r`, its vertical vectors have no component
there. -/
theorem mem_verticalSpace_iff (τ : PBordSimplex r n n (fun _ => 0) l) {x : Total r n l}
    (hx : x ∈ τ.M) (h : ∀ᶠ t in 𝓝 x.2.1, (x.1, t, x.2.2) ∈ τ.M) (v : (Fin r → ℝ) × (Fin n → ℝ)) :
    v ∈ verticalSpace τ.M x ↔ v.1 = 0 := by
  have key : ∀ w, ((0, w) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace τ.M x := fun w => by
    have hd : HasDerivAt (fun u : ℝ => ((x.1, x.2.1 + u • w, x.2.2.1) : Ambient r n l))
        (0, w, 0) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_line x.2.1 w).prodMk (hasDerivAt_const _ _))
    have hc : Tendsto (fun u : ℝ => x.2.1 + u • w) (𝓝 0) (𝓝 x.2.1) := by
      simpa using (hasDerivAt_line x.2.1 w).continuousAt.tendsto
    exact mem_tangentSpace_of_hasDerivAt hd (by simp [Total.toAmbient])
      ((hc.eventually h).mono fun u hu => ⟨_, hu, rfl⟩)
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have h1 : (⟨v, hv⟩ : verticalSpace τ.M x) = ⟨(0, v.2), key v.2⟩ :=
      (boxEquiv τ ⟨x, hx⟩).injective rfl
    exact congrArg (fun u => u.1.1) h1
  · have h1 := key v.2
    rwa [← hv] at h1

/-- **Shrinking.** -/
theorem exists_edge (τ : PBordSimplex r n n (fun _ => 0) 0)
    (G : C(τ.M, GeneralLinearGroup (Fin n) ℝ)) {c : Fin n → ℝ}
    (hc : (c, ExtSimplex.vertex 0) ∈ boxFamily τ.I) :
    ∃ ρ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n
      (fun _ => 0) 1,
      (fun i => (ρ.I i).spatial fun _ : Fin 1 => 0) = τ.I ∧
      GraphInf.map (fun _ : Fin 1 => 0) ⁻¹' ρ.graphInf = (framed τ G).graphInf ∧
      (fun i => (ρ.I i).spatial fun _ : Fin 1 => 1) = (fun _ => IntSimplex.unitFamily 0 0) ∧
      GraphInf.map (fun _ : Fin 1 => 1) ⁻¹' ρ.graphInf =
        ⋃ x : {x : τ.M // (x : Total r n 0).2.1 = c},
          strand (extendZero r (x.1 : Total r n 0).1) (G x.1) := by
  -- first the bordism shrinks, then the box moves
  let χ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  let θ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  let a : Fin n → ℝ := fun i => (τ.I i).a 0 (ExtSimplex.vertex 0)
  let b : Fin n → ℝ := fun i => (τ.I i).b 0 (ExtSimplex.vertex 0)
  have hab : ∀ i, a i < b i := fun i => (τ.I i).lt 0 _
  have hθ01 : ∀ u, 0 ≤ θ u ∧ θ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let J : Fin n → IntSimplex 0 1 := fun i =>
    { a := fun _ s => (1 - θ (s.1 1)) * a i
      b := fun _ s => (1 - θ (s.1 1)) * b i + θ (s.1 1)
      smooth_a := fun _ => ⟨fun y => (1 - θ (y 1)) * a i, by fun_prop, fun _ => rfl⟩
      smooth_b := fun _ => ⟨fun y => (1 - θ (y 1)) * b i + θ (y 1), by fun_prop, fun _ => rfl⟩
      lt := fun _ s => by
        have h1 := hθ01 (s.1 1)
        have h2 := hab i
        rcases h1.1.eq_or_lt with h | h
        · rw [← h]
          linarith
        · nlinarith
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl }
  let φ : (Fin n → ℝ) × (Fin (1 + 1) → ℝ) → Fin n → ℝ := fun q i =>
    (1 - χ (q.2 1)) * q.1 i + χ (q.2 1) * c i
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hχ0 : ∀ u ≤ 0, χ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ u, 1 / 2 ≤ u → χ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hθ0 : ∀ u ≤ 1 / 2, θ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hbox : ∀ q ∈ boxFamily J, (φ (q.1, q.2.1), ExtSimplex.vertex 0) ∈ boxFamily τ.I := by
    intro q hq i
    obtain h | h := le_total (q.2.1 1) (1 / 2)
    · have h1 : q.1 i ∈ Set.Ioo (a i) (b i) := by
        have h1 := hq i
        simp only [J, hθ0 _ h, sub_zero, one_mul, add_zero] at h1
        exact h1
      exact convex_Ioo (a i) (b i) h1 (hc i)
        (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
        (sub_add_cancel 1 _)
    · have h1 : φ (q.1, q.2.1) = c := funext fun i => by simp [φ, hχ1 _ h]
      rw [h1]
      exact hc i
  obtain ⟨ρ, hρI, hρM⟩ := exists_pullback τ J hφ hbox
  let Φ : ρ.M → τ.M := fun x => ⟨(x.1.1, φ (x.1.2.1, x.1.2.2.1), ExtSimplex.vertex 0),
    (hρM.subset x.2).2⟩
  have hΦ : Continuous Φ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)) _
    · exact continuous_fst.comp continuous_subtype_val
    · refine hφ.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      · exact continuous_subtype_val.comp (continuous_snd.comp
          (continuous_snd.comp continuous_subtype_val))
  have hs : ∀ (j : Fin 2) (s : ExtSimplex 0),
      (ExtSimplex.map (fun _ : Fin 1 => j) s).1 1 = if j = 1 then 1 else 0 := fun j s => by
    rw [ExtSimplex.eq_vertex_zero s, ExtSimplex.map_vertex]
    fin_cases j <;> simp [ExtSimplex.vertex]
  have hφ0 : ∀ t (s : ExtSimplex 0), φ (t, (ExtSimplex.map (fun _ : Fin 1 => 0) s).1) = t :=
    fun t s => funext fun i => by simp [φ, hs, hχ0]
  have hpre : Total.map (fun _ : Fin 1 => 0) ⁻¹' ρ.M = τ.M := Set.ext fun y => by
    have hy : ((y.1, y.2.1, ExtSimplex.vertex 0) : Total r n 0) = y :=
      Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
    rw [Set.mem_preimage, hρM]
    show _ ∧ (y.1, φ (y.2.1, (ExtSimplex.map (fun _ : Fin 1 => 0) y.2.2).1), _) ∈ τ.M ↔ _
    rw [hφ0, hy]
    refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
    have h1 := τ.subset_box y h i
    rw [← hy] at h1
    simpa [J, Total.map, hs, hθ0] using h1
  have hid : ∀ (y : Total r n 0) (h : Total.map (fun _ : Fin 1 => 0) y ∈ ρ.M),
      Φ ⟨_, h⟩ = ⟨y, hpre.subset h⟩ := fun y h => Subtype.ext
    (Prod.ext rfl (Prod.ext (hφ0 _ _) (Subsingleton.elim _ _)))
  have hφ1 : ∀ t (s : ExtSimplex 0), φ (t, (ExtSimplex.map (fun _ : Fin 1 => 1) s).1) = c :=
    fun t s => funext fun i => by norm_num [φ, hs, hχ1]
  have hM1 : ∀ (u : Fin r → ℝ) (t : Fin n → ℝ) (s : ExtSimplex 0),
      ((u, t, ExtSimplex.map (fun _ : Fin 1 => 1) s) : Total r n 1) ∈ ρ.M ↔
        (∀ i, t i ∈ Set.Ioo 0 1) ∧ ((u, c, ExtSimplex.vertex 0) : Total r n 0) ∈ τ.M := by
    intro u t s
    rw [hρM]
    show _ ∧ (u, φ (t, (ExtSimplex.map (fun _ : Fin 1 => 1) s).1), _) ∈ τ.M ↔ _
    rw [hφ1]
    refine and_congr_left fun _ => forall_congr' fun i => ?_
    norm_num [J, hs, θ]
  have hv1 : ∀ (u : Fin r → ℝ) (t : Fin n → ℝ) (s : ExtSimplex 0),
      ((u, t, ExtSimplex.map (fun _ : Fin 1 => 1) s) : Total r n 1) ∈ ρ.M → ∀ v,
        v ∈ verticalSpace ρ.M (u, t, ExtSimplex.map (fun _ : Fin 1 => 1) s) ↔ v.1 = 0 := by
    intro u t s h
    refine mem_verticalSpace_iff ρ h ?_
    filter_upwards [(isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo).mem_nhds
      fun i _ => ((hM1 u t s).1 h).1 i] with t' ht'
    exact (hM1 u t' s).2 ⟨fun i => ht' i trivial, ((hM1 u t s).1 h).2⟩
  refine ⟨framed ρ (G.comp ⟨Φ, hΦ⟩), ?_, Set.ext fun z => ?_, ?_, Set.ext fun z => ?_⟩
  · show (fun i => (ρ.I i).spatial _) = _
    rw [hρI]
    refine funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_) <;>
    · rw [Fin.fin_one_eq_zero j, Subsingleton.elim s (ExtSimplex.vertex 0)]
      simp [IntSimplex.spatial, J, hs, hθ0, a, b]
  · rw [Set.mem_preimage, mem_graphInf_framed, mem_graphInf_framed]
    constructor
    · rintro ⟨⟨x, hx⟩, v, hv, hz⟩
      obtain ⟨y, rfl⟩ : ∃ y, x = Total.map (fun _ : Fin 1 => 0) y :=
        ⟨(x.1, x.2.1, z.1.1.2.2),
          Prod.ext rfl (Prod.ext rfl (congrArg (fun w => w.1.1.2.2) hz).symm)⟩
      rw [← ρ.verticalSpace_spatial _ _ hx, hpre] at hv
      refine ⟨⟨y, hpre.subset hx⟩, v, hv, Prod.ext (Prod.ext ?_ (congrArg (fun w => w.1.2) hz)) ?_⟩
      · exact Prod.ext (congrArg (fun w => w.1.1.1) hz)
          (Prod.ext (congrArg (fun w => w.1.1.2.1) hz) (Subsingleton.elim _ _))
      · rw [← hid y hx]
        exact (congrArg Prod.snd hz :)
    · rintro ⟨⟨y, hy⟩, v, hv, rfl⟩
      have hx := hpre.superset hy
      refine ⟨⟨_, hx⟩, v, by rwa [← ρ.verticalSpace_spatial _ _ hx, hpre], Prod.ext rfl ?_⟩
      exact congrArg (TotalSpace.mk PUnit.unit)
        (congrArg (fun y : τ.M => WithLp.toLp 2 ((G y).1 *ᵥ v.2)) (hid y hx).symm)
  · show (fun i => (ρ.I i).spatial _) = _
    rw [hρI]
    refine funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
      (funext fun j => funext fun s => ?_) <;>
    · norm_num [IntSimplex.spatial, IntSimplex.unitFamily, J, hs, θ]
  · rw [Set.mem_preimage, mem_graphInf_framed, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨⟨u, t, s⟩, hx⟩, v, hv, hz⟩
      obtain rfl : ExtSimplex.map (fun _ : Fin 1 => 1) z.1.1.2.2 = s :=
        congrArg (fun w => w.1.1.2.2) hz
      have h1 := (hM1 u t _).1 hx
      have h2 : Φ ⟨_, hx⟩ = ⟨(u, c, ExtSimplex.vertex 0), h1.2⟩ :=
        Subtype.ext (Prod.ext rfl (Prod.ext (hφ1 t _) rfl))
      have h3 : z.1.1.2.1 = t := congrArg (fun w => w.1.1.2.1) hz
      have h4 : z.1.2.2 = v.2 := congrArg (fun w => w.1.2.2) hz
      refine ⟨⟨_, congrArg (fun y : τ.M => y.1.2.1) h2⟩, congrArg (fun w => w.1.1.1) hz,
        fun i => h3 ▸ h1.1 i, ?_, ?_⟩
      · refine (congrArg (fun w => w.1.2.1) hz).trans ?_
        show extendZero r v.1 = 0
        rw [(hv1 u t _ hx v).1 hv]
        exact funext fun i => by simp [extendZero]
      · rw [h4]
        exact (congrArg Prod.snd hz :)
    · rintro ⟨⟨x, rfl⟩, h1, h2, h3, h4⟩
      have hx : ((x.1.1, x.1.2.1, ExtSimplex.vertex 0) : Total r n 0) = x.1 :=
        Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
      have h5 := (hM1 x.1.1 z.1.1.2.1 z.1.1.2.2).2 ⟨h2, hx ▸ x.2⟩
      have h6 : Φ ⟨_, h5⟩ = x :=
        Subtype.ext (Prod.ext rfl (Prod.ext (hφ1 _ _) (Subsingleton.elim _ _)))
      refine ⟨⟨_, h5⟩, (0, z.1.2.2), (hv1 _ _ _ h5 _).2 rfl, Prod.ext (Prod.ext (Prod.ext h1 rfl)
        (Prod.ext (h3.trans (funext fun i => by simp [extendZero])) rfl)) (h4.trans ?_)⟩
      exact congrArg (TotalSpace.mk PUnit.unit)
        (congrArg (fun y : τ.M => WithLp.toLp 2 ((G y).1 *ᵥ z.1.2.2)) h6.symm)

end Supplements.FramedPoints
