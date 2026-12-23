/-
The plane without points of the axis: gates and crossing values.
-/
import Canon.Lemmas.Surface.PlanarMatching.PathValue
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.UnitInterval

/-!
# The plane without points of the axis: gates and crossing values
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace PlanarMatching

variable {X : Type*} [TopologicalSpace X]

variable {ι κ : Type*}

/-- Induction on path classes from a marked point along the letters of a gated cover. -/
theorem induction_on_gates {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {m : κ → X} {M : κ → Set X}
    (hm : ∀ g, m g ∈ M g) (hM : ∀ g, IsPathConnected (M g))
    (hgate : ∀ i j x, i ≠ j → x ∈ U i → x ∈ U j → ∃ g, x ∈ M g ∧ M g ⊆ U i ∩ U j)
    {g₀ : κ} {P : ∀ g, Quotient (m g₀) (m g) → Prop} (h₀ : P g₀ (Quotient.refl _))
    (hstep : ∀ i g g' (p : Path (m g) (m g')), range p ⊆ U i → m g ∈ U i → m g' ∈ U i →
      ∀ w, P g w → P g' (w.trans (mk p)))
    {g : κ} (w : Quotient (m g₀) (m g)) : P g w := by
  induction w using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨t, ht₀, htmono, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' U i) (fun i => (hU i).preimage γ.continuous)
    fun s _ => mem_iUnion.2 (hcov (γ s))
  choose j hj using hsub
  let head : ∀ k, Path (m g₀) (γ (t k)) := fun k => (γ.subpath 0 (t k)).cast γ.source.symm rfl
  have hseg : ∀ k, range (γ.subpath (t k) (t (k + 1))) ⊆ U (j k) := fun k => by
    rw [Path.range_subpath]
    rintro _ ⟨u, hu, rfl⟩
    exact hj k (uIcc_of_le (htmono (Nat.le_succ k)) ▸ hu)
  have key : ∀ k, ∃ (h : κ) (v : Quotient (m g₀) (m h)) (q : Path (m h) (γ (t k))),
      P h v ∧ range q ⊆ U (j k) ∧ mk (head k) = v.trans (mk q) := by
    intro k
    induction k with
    | zero =>
      refine ⟨g₀, Quotient.refl _, head 0, h₀, ?_, (Quotient.refl_trans _).symm⟩
      rintro _ ⟨s, rfl⟩
      simp only [head, Path.cast_coe]
      have : γ.subpath 0 (t 0) s ∈ γ '' uIcc 0 (t 0) := Path.range_subpath γ 0 (t 0) ▸ ⟨s, rfl⟩
      obtain ⟨u, hu, e⟩ := this
      rw [← e]
      exact hj 0 ⟨by simp_all, by
        rw [ht₀, uIcc_self, mem_singleton_iff] at hu
        rw [hu, ← ht₀]
        exact htmono (Nat.le_succ 0)⟩
    | succ k ih =>
      obtain ⟨h, v, q, hv, hq, hhead⟩ := ih
      have hsucc : mk (head (k + 1)) = v.trans (mk (q.trans (γ.subpath (t k) (t (k + 1))))) := by
        rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, ← hhead,
          ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        exact ⟨((Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))).symm).pathCast
          γ.source.symm rfl⟩
      have hrange : range (q.trans (γ.subpath (t k) (t (k + 1)))) ⊆ U (j k) := by
        rw [Path.trans_range]; exact union_subset hq (hseg k)
      rcases eq_or_ne (j k) (j (k + 1)) with e | e
      · exact ⟨h, v, _, hv, e ▸ hrange, hsucc⟩
      · obtain ⟨h', hxM, hMU⟩ := hgate _ _ (γ (t (k + 1))) e
          (hj k ⟨htmono (Nat.le_succ k), le_rfl⟩) (hj (k + 1) ⟨le_rfl, htmono (Nat.le_succ _)⟩)
        let r : Path (m h') (γ (t (k + 1))) := ((hM h').joinedIn _ (hm h') _ hxM).somePath
        have hr : range r ⊆ M h' := range_subset_iff.2 (JoinedIn.somePath_mem _)
        let p : Path (m h) (m h') := (q.trans (γ.subpath (t k) (t (k + 1)))).trans r.symm
        have hp : range p ⊆ U (j k) := by
          rw [Path.trans_range, Path.symm_range]
          exact union_subset hrange (hr.trans (hMU.trans inter_subset_left))
        refine ⟨h', v.trans (mk p), r,
          hstep _ h h' p hp (hq ⟨0, q.source⟩) (hMU (hm h')).1 v hv,
          hr.trans (hMU.trans inter_subset_right), ?_⟩
        rw [hsucc]
        simp [p, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨h, v, q, hv, hq, hhead⟩ := key n
  have htn : γ (t n) = m g := by rw [hn n le_rfl]; exact γ.target
  have he : mk γ = v.trans (mk (q.cast rfl htn.symm)) := by
    have hcast : ∀ (y : X) (e : y = m g) (δ : Path (m g₀) y) (q : Path (m h) y),
        mk δ = v.trans (mk q) → mk (δ.cast rfl e.symm) = v.trans (mk (q.cast rfl e.symm)) := by
      rintro y rfl δ q hδ
      exact hδ
    rw [← hcast _ htn (head n) q hhead]
    congr 1
    ext s
    simp [head, Path.subpath, hn n le_rfl]
  rw [he]
  refine hstep (j n) h g _ (by simpa using hq) (hq ⟨0, q.source⟩) ?_ v hv
  exact hq ⟨1, q.target.trans htn⟩

end PlanarMatching

noncomputable section

open Set Filter
open scoped Topology unitInterval Manifold
open Path.Homotopic.Quotient (mk)
open Path.Homotopic (Quotient)

namespace PlanarMatching.Line

variable {g : ℕ}

/-- The plane without the centres of the holes. -/
abbrev PuncturedPlane (g : ℕ) : Type :=
  {w : ℝ × ℝ // ∀ i : Fin g, w ≠ (3 * (((i : ℕ) : ℝ) + 1), 0)}

/-- The punctured plane slit along the vertical rays from the centres on the side away from
`ε`. -/
abbrev SlitPlane (g : ℕ) (ε : ℝ) : Type :=
  {w : PuncturedPlane g // ∀ i : Fin g, w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < ε * w.1.2}

/-- The planar slit domains are simply connected. -/
theorem loop_homotopic_refl (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    {a : SlitPlane g ε} (l : Path a a) : l.Homotopic (Path.refl a) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hne : ∀ w : ℝ × ℝ, (∀ i : Fin g, w.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < ε * w.2) →
      ∀ i : Fin g, w ≠ (3 * (((i : ℕ) : ℝ) + 1), 0) := fun w hw i e => by
    simpa [e] using hw i (by rw [e])
  let f : C(SlitPlane g ε, SlitPlane g ε) := ⟨fun w => ⟨⟨(w.1.1.1, ε * (|ε * w.1.1.2| + 1)),
      hne _ fun i _ => by rw [← mul_assoc, hε2, one_mul]; positivity⟩,
    fun i _ => by rw [← mul_assoc, hε2, one_mul]; positivity⟩, by fun_prop⟩
  let H₁ : C(I × SlitPlane g ε, SlitPlane g ε) := ⟨fun z => ⟨⟨(z.2.1.1.1,
      (1 - (z.1 : ℝ)) * z.2.1.1.2 + z.1 * (ε * (|ε * z.2.1.1.2| + 1))), hne _ fun i h => by
        have h1 := z.2.2 i h
        rw [mul_add, mul_left_comm ε (z.1 : ℝ), ← mul_assoc ε ε, hε2, one_mul, mul_left_comm ε]
        rcases z.1.2.1.lt_or_eq with h0 | h0
        · have h2 : 0 ≤ (1 - (z.1 : ℝ)) * (ε * z.2.1.1.2) :=
            mul_nonneg (by linarith [z.1.2.2]) h1.le
          have h3 : 0 < (z.1 : ℝ) * (|ε * z.2.1.1.2| + 1) := by positivity
          linarith
        · rw [← h0]; simpa using h1⟩,
    fun i h => by
      have h1 := z.2.2 i h
      show 0 < ε * (_ + _)
      rw [mul_add, mul_left_comm ε (z.1 : ℝ), ← mul_assoc ε ε, hε2, one_mul, mul_left_comm ε]
      rcases z.1.2.1.lt_or_eq with h0 | h0
      · have h2 : 0 ≤ (1 - (z.1 : ℝ)) * (ε * z.2.1.1.2) :=
          mul_nonneg (by linarith [z.1.2.2]) h1.le
        have h3 : 0 < (z.1 : ℝ) * (|ε * z.2.1.1.2| + 1) := by positivity
        linarith
      · rw [← h0]; simpa using h1⟩, by fun_prop⟩
  let a₀ : SlitPlane g ε := ⟨⟨(0, ε), hne _ fun i _ => by rw [hε2]; exact one_pos⟩,
    fun i _ => by rw [hε2]; exact one_pos⟩
  have hup : ∀ z : I × SlitPlane g ε,
      0 < ε * ((1 - (z.1 : ℝ)) * (ε * (|ε * z.2.1.1.2| + 1)) + z.1 * ε) := fun z => by
    rw [show ε * ((1 - (z.1 : ℝ)) * (ε * (|ε * z.2.1.1.2| + 1)) + z.1 * ε) =
      (ε * ε) * ((1 - (z.1 : ℝ)) * (|ε * z.2.1.1.2| + 1) + z.1) by ring, hε2, one_mul]
    nlinarith [z.1.2.1, z.1.2.2, abs_nonneg (ε * z.2.1.1.2)]
  let H₂ : C(I × SlitPlane g ε, SlitPlane g ε) := ⟨fun z => ⟨⟨((1 - (z.1 : ℝ)) * z.2.1.1.1,
      (1 - (z.1 : ℝ)) * (ε * (|ε * z.2.1.1.2| + 1)) + z.1 * ε), hne _ fun _ _ => hup z⟩,
    fun _ _ => hup z⟩, by fun_prop⟩
  have : ContractibleSpace (SlitPlane g ε) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨a₀, ContinuousMap.Homotopic.trans (g := f) ⟨⟨H₁, fun w => ?_, fun w => ?_⟩⟩
      ⟨⟨H₂, fun w => ?_, fun w => ?_⟩⟩⟩ <;> refine Subtype.ext (Subtype.ext ?_) <;>
      simp [H₁, H₂, f, a₀]
  exact SimplyConnectedSpace.paths_homotopic l (Path.refl a)

/-- The number of centres to the left of a point. -/
def leftCount (g : ℕ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin g => 3 * (((i : ℕ) : ℝ) + 1) < x).card

/-- Values on the paths of the punctured plane that are trivial on the paths avoiding the rays
downwards from the centres and change by given values along those avoiding the rays upwards. -/
theorem exists_planeValue {G : Type*} [Group G] (k : ℕ → G) :
    ∃ Ψ : ∀ a b : PuncturedPlane g, Quotient a b → G,
      (∀ (a b c : PuncturedPlane g) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) ∧
      (∀ (a b : PuncturedPlane g) (γ : Path a b),
        (∀ t, ∀ i : Fin g, (γ t).1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < (γ t).1.2) →
          Ψ a b (mk γ) = 1) ∧
      ∀ (a b : PuncturedPlane g) (γ : Path a b),
        (∀ t, ∀ i : Fin g, (γ t).1.1 = 3 * (((i : ℕ) : ℝ) + 1) → (γ t).1.2 < 0) →
          Ψ a b (mk γ) = k (leftCount g b.1.1) * (k (leftCount g a.1.1))⁻¹ := by
  classical
  let A : Set (PuncturedPlane g) :=
    {w | ∀ i : Fin g, w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < (1 : ℝ) * w.1.2}
  let B : Set (PuncturedPlane g) :=
    {w | ∀ i : Fin g, w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < (-1 : ℝ) * w.1.2}
  have hopen : ∀ ε : ℝ, IsOpen {w : PuncturedPlane g |
      ∀ i : Fin g, w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < ε * w.1.2} := fun ε => by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [show {w : PuncturedPlane g | w.1.1 = 3 * (((i : ℕ) : ℝ) + 1) → 0 < ε * w.1.2} =
        ({w : PuncturedPlane g | w.1.1 ≠ 3 * (((i : ℕ) : ℝ) + 1)} ∪ {w | 0 < ε * w.1.2}) by
      ext w; simp [imp_iff_not_or]]
    exact (isOpen_ne_fun (by fun_prop) continuous_const).union
      (isOpen_lt continuous_const (by fun_prop))
  have : LocallyPathConnectedSpace (PuncturedPlane g) := by
    refine IsOpen.locallyPathConnectedSpace (U := {w : ℝ × ℝ |
      ∀ i : Fin g, w ≠ (3 * (((i : ℕ) : ℝ) + 1), 0)}) ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne
  let h : PuncturedPlane g → G := fun w => k (leftCount g w.1.1)
  obtain ⟨Ψ, hΨ, hΨA, hΨB⟩ := exists_pathValue_of_two_open (A := A) (B := B) (G := G)
    (hopen 1) (hopen (-1)) (fun w => by
      by_contra hc
      simp only [A, B, mem_ofPred_eq, not_or, not_forall, exists_prop, not_lt] at hc
      obtain ⟨⟨i, hi, hi'⟩, ⟨l, hl, hl'⟩⟩ := hc
      have hy : w.1.2 = 0 := by linarith
      exact w.2 i (Prod.ext hi hy))
    (fun a => ⟨univ, univ_mem, fun b l _ => loop_homotopic_refl 1 (Or.inl rfl) l⟩)
    (fun a => ⟨univ, univ_mem, fun b l _ => loop_homotopic_refl (-1) (Or.inr rfl) l⟩)
    (fun _ _ _ => 1) (fun _ _ _ _ _ => (one_mul 1).symm)
    (fun a b _ => h b.1 * (h a.1)⁻¹) (fun a b c _ _ => by group)
    (fun a b a' b' p q hpq => by
      have he : leftCount g a'.1.1.1 = leftCount g b'.1.1.1 := by
        unfold leftCount
        congr 1
        refine Finset.filter_congr fun i _ => ?_
        set c : ℝ := 3 * (((i : ℕ) : ℝ) + 1)
        let u : I → ℝ := fun t => (q t).1.1.1
        have hu : Continuous u := by fun_prop
        have hne : ∀ t, u t ≠ c := fun t ht => by
          have h1 : 0 < (-1 : ℝ) * (q t).1.1.2 := (q t).2 i ht
          have h2 : 0 < (1 : ℝ) * (p t).1.1.2 := (p t).2 i (by rw [hpq t]; exact ht)
          rw [hpq t] at h2
          linarith
        have hu0 : u 0 = a'.1.1.1 := by simp [u]
        have hu1 : u 1 = b'.1.1.1 := by simp [u]
        rw [← hu0, ← hu1]
        constructor <;> intro h' <;> by_contra h'' <;> rw [not_lt] at h''
        · obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hu ⟨h'', h'.le⟩
          exact hne t ht
        · obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hu ⟨h'', h'.le⟩
          exact hne t ht
      simp [h, he])
  have hA : ∀ {a b : PuncturedPlane g} (γ : Path a b), (∀ t, γ t ∈ A) → Ψ a b (mk γ) = 1 := by
    intro a b γ hγ
    let γ' : Path (⟨a, by simpa using hγ 0⟩ : A) ⟨b, by simpa using hγ 1⟩ :=
      { toFun := fun t => ⟨γ t, hγ t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have := hΨA _ _ (mk γ')
    rwa [← Path.Homotopic.Quotient.mk_map,
      show γ'.map continuous_subtype_val = γ from Path.ext rfl] at this
  have hB : ∀ {a b : PuncturedPlane g} (γ : Path a b), (∀ t, γ t ∈ B) →
      Ψ a b (mk γ) = h b * (h a)⁻¹ := by
    intro a b γ hγ
    let γ' : Path (⟨a, by simpa using hγ 0⟩ : B) ⟨b, by simpa using hγ 1⟩ :=
      { toFun := fun t => ⟨γ t, hγ t⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have := hΨB _ _ (mk γ')
    rwa [← Path.Homotopic.Quotient.mk_map,
      show γ'.map continuous_subtype_val = γ from Path.ext rfl] at this
  exact ⟨Ψ, hΨ, fun a b γ hγ => hA γ fun t i hi => by simpa using hγ t i hi,
    fun a b γ hγ => hB γ fun t i hi => by simpa using hγ t i hi⟩

end PlanarMatching.Line

end
