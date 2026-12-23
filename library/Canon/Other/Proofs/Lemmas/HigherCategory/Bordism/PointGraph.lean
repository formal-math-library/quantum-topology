import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarProfile
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport

/-!
# Finitely many points times a planar profile

Points of `ℝ^∞` times the graph `t₀ = q x₀` of a planar profile, `x₀` a further coordinate put in
front, form a family of bordisms for every grid whose first intervals the profile is regular over.
It is cut into pieces by the gaps between the intervals in the coordinate `x₀`. So the shapes of an
adjunction act on objects of bordisms.

## Main definitions

* `Canon.Bordism.pointGraph`: the part of this over one gap.
* `Canon.Bordism.pointGraphFamily`: the parts over all gaps.
-/

open CategoryTheory Set Filter Topology
open scoped ContDiff

namespace Canon.Bordism

variable {r a l : ℕ} {k : Fin (r + 1) → ℕ}

/-- A point of `ℝ^∞` without its first coordinate. -/
def tailCoord (x : ℕ → ℝ) : ℕ → ℝ := fun i ↦ x (i + 1)

theorem continuous_tailCoord : Continuous tailCoord :=
  continuous_pi fun i ↦ continuous_apply (i + 1)

variable {I : IntervalFamily a l} {J : IntervalGrid k l}

/-- The points over the box of `J` with first coordinate `x₀` in the gap `γ` of `I`, first time
`q x₀` and remaining coordinates in `F`. -/
def pointGraph (F : Finset (ℕ → ℝ)) (P : PlanarProfile I (J 0)) (γ : Fin a) :
    Set (Point (r + 1) l) :=
  {p | timeParam p ∈ J.box ∧ p.1.1 0 ∈ Ioo (I.hi γ.castSucc p.2) (I.lo γ.succ p.2) ∧
    p.1.2 0 = P.fn (p.1.1 0, p.2) ∧ tailCoord p.1.1 ∈ F}

variable {F : Finset (ℕ → ℝ)} {P : PlanarProfile I (J 0)} {γ : Fin a} {p : Point (r + 1) l}

/-- Over the box the profile avoids the intervals in the first coordinate. -/
theorem PlanarProfile.notMem_Icc (P : PlanarProfile I (J 0)) {x₀ t : ℝ}
    {s : TopologicalSimplex l} (ht : t ∈ Ioo ((J 0).lo 0 s) ((J 0).hi (Fin.last _) s))
    (hq : t = P.fn (x₀, s)) (i : Fin (a + 1)) : x₀ ∉ Icc (I.lo i s) (I.hi i s) := fun hx ↦ by
  have := P.width_pos s
  rcases P.side s i with h | h <;> have := h x₀ hx <;> linarith [ht.1, ht.2]

theorem mem_Icc_of_mem_pointGraph (hp : p ∈ pointGraph F P γ) :
    p.1.1 0 ∈ Icc (I.lo 0 p.2) (I.hi (Fin.last a) p.2) :=
  ⟨((I.monotone_lo p.2 (Fin.zero_le γ.castSucc)).trans_lt
      ((I.lo_lt_hi _ _).trans hp.2.1.1)).le,
    (hp.2.1.2.trans (I.lo_lt_hi _ _)).le.trans (I.monotone_hi p.2 (Fin.le_last γ.succ))⟩

theorem isClosed_pointGraph (hp : p ∈ closure (pointGraph F P γ)) (hbox : timeParam p ∈ J.box) :
    p ∈ pointGraph F P γ := by
  have hx : Continuous fun q : Point (r + 1) l ↦ q.1.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_fst)
  have hsub : pointGraph F P γ ⊆
      {q | I.hi γ.castSucc q.2 ≤ q.1.1 0} ∩ {q | q.1.1 0 ≤ I.lo γ.succ q.2} ∩
        {q | q.1.2 0 = P.fn (q.1.1 0, q.2)} ∩ (fun q ↦ tailCoord q.1.1) ⁻¹' F :=
    fun q hq ↦ ⟨⟨⟨hq.2.1.1.le, hq.2.1.2.le⟩, hq.2.2.1⟩, hq.2.2.2⟩
  have hc : IsClosed ({q : Point (r + 1) l | I.hi γ.castSucc q.2 ≤ q.1.1 0} ∩
      {q | q.1.1 0 ≤ I.lo γ.succ q.2} ∩ {q | q.1.2 0 = P.fn (q.1.1 0, q.2)} ∩
        (fun q ↦ tailCoord q.1.1) ⁻¹' F) :=
    (((isClosed_le ((I.continuous_hi _).comp continuous_snd) hx).inter
      (isClosed_le hx ((I.continuous_lo _).comp continuous_snd))).inter
        (isClosed_eq ((continuous_apply 0).comp (continuous_snd.comp continuous_fst))
          ((continuousOn_univ.1 P.smooth.continuousOn).comp (hx.prodMk continuous_snd)))).inter
      (F.finite_toSet.isClosed.preimage
        (continuous_tailCoord.comp (continuous_fst.comp continuous_fst)))
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := closure_minimal hsub hc hp
  have hni := P.notMem_Icc (hbox 0) h₃
  refine ⟨hbox, ⟨lt_of_le_of_ne h₁ fun h ↦ hni γ.castSucc ?_,
    lt_of_le_of_ne h₂ fun h ↦ hni γ.succ ?_⟩, h₃, h₄⟩
  · exact h ▸ right_mem_Icc.2 (I.lo_lt_hi _ _).le
  · exact h.symm ▸ left_mem_Icc.2 (I.lo_lt_hi _ _).le

theorem isBounded_pointGraph :
    Bornology.IsBounded ((fun q : Point (r + 1) l ↦ q.1.1) '' pointGraph F P γ) := by
  obtain ⟨R, hR⟩ := IntervalGrid.exists_abs_le (n := 1) (k := fun _ ↦ a) fun _ ↦ I
  refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
  cases j with
  | zero =>
    refine (Metric.isBounded_Icc (-R) R).subset ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have h := mem_Icc_of_mem_pointGraph hq
    exact ⟨(neg_le_of_abs_le (hR 0 q.2).1).trans h.1, h.2.trans (le_of_abs_le (hR 0 q.2).2)⟩
  | succ j =>
    refine ((F.finite_toSet.image fun x ↦ x j).isBounded).subset ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, hq.2.2.2, rfl⟩

/-- Finitely many sequences which vanish eventually vanish from a common index on. -/
theorem exists_forall_tail_eq_zero (hF : ∀ x ∈ F, ∃ N, ∀ j, N ≤ j → x j = 0) :
    ∃ N, ∀ x ∈ F, ∀ j, N ≤ j → x j = 0 := by
  choose! N hN using hF
  exact ⟨F.sup N, fun x hx j hj ↦ hN x hx j ((Finset.le_sup hx).trans hj)⟩

variable {N : ℕ}

/-- The displacement straightening the graph near a point of `F`. -/
def graphShift (P : PlanarProfile I (J 0)) (N : ℕ) (x : ℕ → ℝ)
    (q : ((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l) :
    (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) :=
  (Fin.cons 0 fun i ↦ x i, Pi.single 0 (P.fn (q.1.1 0, q.2)))

theorem isSmoothAlongFibres_graphShift (P : PlanarProfile I (J 0)) (N : ℕ) (x : ℕ → ℝ) :
    IsSmoothAlongFibres (graphShift P N x) univ := by
  have hq : IsSmoothAlongFibres
      (fun q : ((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l ↦
        P.fn (q.1.1 0, q.2)) univ := by
    simpa using P.smooth.comp_right isOpen_univ
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (N + 1))).comp
        (ContinuousLinearMap.fst ℝ (Fin (N + 1) → ℝ) (Fin (r + 1) → ℝ)))
  exact (IsSmoothAlongFibres.of_contDiff (P := TopologicalSimplex l) (U := univ)
    (g := fun _ : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) ↦ (Fin.cons 0 fun i : Fin N ↦ x i :
      Fin (N + 1) → ℝ)) contDiff_const).prodMk
    (hq.comp_left ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1)) |>.congr isOpen_univ
      fun q _ ↦ by simp [← Pi.single_smul])

/-- The straightened graph: no displacement but in the first coordinate, and first time `0`. -/
def graphModel (r N : ℕ) : Submodule ℝ ((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) where
  carrier := {e | (∀ i : Fin N, e.1 i.succ = 0) ∧ e.2 0 = 0}
  add_mem' h h' := ⟨fun i ↦ by simp [h.1 i, h'.1 i], by simp [h.2, h'.2]⟩
  zero_mem' := ⟨fun _ ↦ rfl, rfl⟩
  smul_mem' c _ h := ⟨fun i ↦ by simp [h.1 i], by simp [h.2]⟩

theorem finrank_graphModel (r N : ℕ) : Module.finrank ℝ (graphModel r N) = r + 1 := by
  let e : graphModel r N ≃ₗ[ℝ] (Fin (r + 1) → ℝ) :=
    { toFun := fun v ↦ Fin.cons (v.1.1 0) fun i ↦ v.1.2 i.succ
      invFun := fun w ↦ ⟨(Fin.cons (w 0) 0, Fin.cons 0 fun i ↦ w i.succ),
        fun i ↦ by simp, by simp⟩
      map_add' := fun v w ↦ funext (Fin.cases rfl fun _ ↦ rfl)
      map_smul' := fun c v ↦ funext (Fin.cases rfl fun _ ↦ rfl)
      left_inv := fun v ↦ Subtype.ext (Prod.ext
        (funext (Fin.cases rfl fun i ↦ by simp [v.2.1 i]))
        (funext (Fin.cases (by simp [v.2.2]) fun i ↦ rfl)))
      right_inv := fun w ↦ funext (Fin.cases rfl fun i ↦ rfl) }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Near one of its points the part over a gap is a straightened graph. -/
theorem exists_graphChart (hN : ∀ x ∈ F, ∀ j, N ≤ j → x j = 0)
    {q₀ : ((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l}
    (hq₀ : inclPoint (N + 1) q₀ ∈ pointGraph F P γ) :
    ∃ Φ : OpenPartialHomeomorph
        (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l)
        (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l),
      q₀ ∈ Φ.source ∧ (∀ q ∈ Φ.source, (Φ q).2 = q.2) ∧
        IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
        IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
        (∀ q, (Φ.symm q).1 =
          q.1 + graphShift P N (tailCoord (inclPoint (N + 1) q₀).1.1) q) ∧
        ∀ q ∈ Φ.source, (q ∈ inclPoint (N + 1) ⁻¹' pointGraph F P γ ↔
          (Φ q).1 ∈ graphModel r N) := by
  classical
  set x := tailCoord (inclPoint (N + 1) q₀).1.1 with hx
  have hxF : x ∈ F := hq₀.2.2.2
  let δ := graphShift P N x
  have hδ : ∀ (e e' : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) s, e.1 0 = e'.1 0 →
      δ (e, s) = δ (e', s) := fun e e' s h ↦ by simp [δ, graphShift, h]
  have hδc : Continuous δ := continuousOn_univ.1 (isSmoothAlongFibres_graphShift P N x).continuousOn
  let G : Homeomorph (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l)
      (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l) :=
    { toFun := fun q ↦ (q.1 - δ q, q.2)
      invFun := fun q ↦ (q.1 + δ q, q.2)
      left_inv := fun q ↦ Prod.ext (by
        show q.1 - δ q + δ (q.1 - δ q, q.2) = q.1
        rw [hδ (q.1 - δ q) q.1 q.2 (by simp [δ, graphShift])]; simp) rfl
      right_inv := fun q ↦ Prod.ext (by
        show q.1 + δ q - δ (q.1 + δ q, q.2) = q.1
        rw [hδ (q.1 + δ q) q.1 q.2 (by simp [δ, graphShift])]; simp) rfl
      continuous_toFun := (continuous_fst.sub hδc).prodMk continuous_snd
      continuous_invFun := (continuous_fst.add hδc).prodMk continuous_snd }
  let U : Set (((Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ)) × TopologicalSimplex l) :=
    inclPoint (N + 1) ⁻¹' ((timeParam ⁻¹' J.box ∩
      {p | p.1.1 0 ∈ Ioo (I.hi γ.castSucc p.2) (I.lo γ.succ p.2)}) ∩
        (fun p ↦ tailCoord p.1.1) ⁻¹' ((F.erase x : Set (ℕ → ℝ)))ᶜ)
  have hU : IsOpen U := by
    refine IsOpen.preimage (continuous_inclPoint _) (IsOpen.inter (IsOpen.inter
      (J.isOpen_box.preimage continuous_timeParam) ?_) ?_)
    · exact (isOpen_lt ((I.continuous_hi _).comp continuous_snd)
        ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))).inter
        (isOpen_lt ((continuous_apply 0).comp (continuous_fst.comp continuous_fst))
          ((I.continuous_lo _).comp continuous_snd))
    · exact (F.erase x).finite_toSet.isClosed.isOpen_compl.preimage
        (continuous_tailCoord.comp (continuous_fst.comp continuous_fst))
  have hsmooth := isSmoothAlongFibres_graphShift P N x
  have hid : IsSmoothAlongFibres (P := TopologicalSimplex l)
      (fun q ↦ (q.1 : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ))) univ :=
    IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id
  refine ⟨G.toOpenPartialHomeomorph.restrOpen U hU,
    ⟨trivial, ⟨hq₀.1, hq₀.2.1⟩, by simp [hx]⟩, fun q _ ↦ rfl, ?_, ?_, fun q ↦ rfl, fun q hq ↦ ?_⟩
  · refine IsSmoothAlongFibres.mono ?_ (subset_univ _)
    exact ((hid.add (hsmooth.comp_left (-ContinuousLinearMap.id ℝ _))).congr isOpen_univ
      fun q _ ↦ by simp [G, δ, sub_eq_add_neg])
  · exact (hid.add hsmooth).mono (subset_univ _)
  · obtain ⟨-, ⟨hbox, hgap⟩, hne⟩ := hq
    have htail : tailCoord (inclPoint (N + 1) q).1.1 = x ↔
        ∀ i : Fin N, q.1.1 i.succ = x i := by
      refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
      · rw [← h]
        simp only [tailCoord, inclPoint]
        rw [dif_pos (Nat.succ_lt_succ i.2)]
        rfl
      · simp only [tailCoord, inclPoint]
        by_cases hi : i < N
        · rw [dif_pos (Nat.succ_lt_succ hi)]
          exact h ⟨i, hi⟩
        · rw [dif_neg (by omega)]
          exact (hN x hxF i (not_lt.1 hi)).symm
    have hmodel : (G q).1 ∈ graphModel r N ↔
        (∀ i : Fin N, q.1.1 i.succ = x i) ∧ q.1.2 0 = P.fn (q.1.1 0, q.2) := by
      simp [G, δ, graphModel, graphShift, sub_eq_zero]
    show inclPoint (N + 1) q ∈ pointGraph F P γ ↔ (G q).1 ∈ graphModel r N
    rw [hmodel]
    constructor
    · rintro ⟨-, -, hfn, hF'⟩
      refine ⟨htail.1 (by_contra fun h ↦ hne (Finset.mem_erase.2 ⟨h, hF'⟩)), ?_⟩
      simpa [inclPoint] using hfn
    · rintro ⟨h₁, h₂⟩
      exact ⟨hbox, hgap, by simpa [inclPoint] using h₂, (htail.2 h₁) ▸ hxF⟩

/-- The tangent vectors of a graph: those of the other times, and of the first coordinate with its
slope in the first time. -/
noncomputable def graphTangent (P : PlanarProfile I (J 0)) (p : Point (r + 1) l) :
    (Fin (r + 1) → ℝ) →ₗ[ℝ] Ambient (r + 1) where
  toFun w := (Pi.single 0 (w 0),
    Function.update w 0 (w 0 * deriv (fun u ↦ P.fn (u, p.2)) (p.1.1 0)))
  map_add' v w := by
    refine Prod.ext (by simp [Pi.single_add]) (funext (Fin.cases ?_ fun i ↦ ?_))
    · simp [add_mul]
    · simp [Fin.succ_ne_zero]
  map_smul' c w := by
    refine Prod.ext (by simp [← Pi.single_smul]) (funext (Fin.cases ?_ fun i ↦ ?_))
    · simp [mul_assoc]
    · simp [Fin.succ_ne_zero]

theorem graphTangent_injective (P : PlanarProfile I (J 0)) (p : Point (r + 1) l) :
    Function.Injective (graphTangent P p) := fun v w h ↦ funext (Fin.cases
  (by simpa [graphTangent] using congrArg (fun e : Ambient (r + 1) ↦ e.1 0) h) fun i ↦ by
    simpa [graphTangent, Fin.succ_ne_zero] using congrArg (fun e : Ambient (r + 1) ↦ e.2 i.succ) h)

theorem verticalTangent_pointGraph (hF : ∀ x ∈ F, ∃ N, ∀ j, N ≤ j → x j = 0)
    (hp : p ∈ pointGraph F P γ) :
    verticalTangent (pointGraph F P γ) p = LinearMap.range (graphTangent P p) := by
  obtain ⟨N, hN⟩ := exists_forall_tail_eq_zero hF
  have hzero : ∀ q ∈ pointGraph F P γ, ∀ j, N + 1 ≤ j → q.1.1 j = 0 := fun q hq j hj ↦ by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact hN _ hq.2.2.2 i (by omega)
  obtain ⟨q, rfl⟩ := exists_inclPoint (hzero p hp)
  obtain ⟨Φ, hsrc, hsnd, hs, hs', hsymm, hmem⟩ := exists_graphChart hN hp
  rw [verticalTangent_inclPoint hzero,
    (span_tangentConeAt_eq_map (show q ∈ inclPoint (N + 1) ⁻¹' pointGraph F P γ from hp)
      hsrc hsnd hs hs' hmem).1]
  set x := tailCoord (inclPoint (N + 1) q).1.1
  set c := (Φ q).1.1 0
  have hc : c = q.1.1 0 := by
    have h := congrArg (fun e : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) ↦ e.1 0) (hsymm (Φ q))
    simpa [Φ.left_inv hsrc, graphShift] using h.symm
  set d := deriv (fun u ↦ P.fn (u, q.2)) c
  have hd : HasDerivAt (fun u ↦ P.fn (u, q.2)) d c :=
    ((P.smooth.1 (c, q.2) trivial).differentiableAt (by simp)).hasDerivAt
  let A : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ + ((0 : _ →L[ℝ] Fin (N + 1) → ℝ).prod
      ((d • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (N + 1))).comp
        (ContinuousLinearMap.fst ℝ _ _))).smulRight (Pi.single 0 1)))
  have hA : fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ q) = A := by
    refine HasFDerivAt.fderiv ?_
    have he : (fun e ↦ (Φ.symm (e, (Φ q).2)).1) = fun e : (Fin (N + 1) → ℝ) × (Fin (r + 1) → ℝ) ↦
        e + ((Fin.cons 0 fun i : Fin N ↦ x i : Fin (N + 1) → ℝ),
          P.fn (e.1 0, q.2) • (Pi.single 0 1 : Fin (r + 1) → ℝ)) := funext fun e ↦ by
      rw [hsymm, hsnd q hsrc]
      simp [graphShift, x, ← Pi.single_smul]
    rw [he]
    refine (hasFDerivAt_id _).add ((hasFDerivAt_const _ _).prodMk ?_)
    refine HasFDerivAt.smul_const ?_ _
    have h₀ := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin (N + 1)) (Φ q).1.1).comp (Φ q).1
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (Φ q).1))
    exact hd.comp_hasFDerivAt (Φ q).1 h₀
  rw [hA]
  have hdd : deriv (fun u ↦ P.fn (u, (inclPoint (N + 1) q).2)) ((inclPoint (N + 1) q).1.1 0) =
      d := by simp [d, hc, inclPoint]
  have key : ∀ v ∈ graphModel r N,
      inclLinear (r + 1) (N + 1) (A v) =
        graphTangent P (inclPoint (N + 1) q) (Function.update v.2 0 (v.1 0)) := by
    rintro v ⟨hv, hv0⟩
    have hAv : A v = (v.1, v.2 + Pi.single 0 (d * v.1 0)) := by
      refine Prod.ext ?_ ?_ <;> simp [A, ← Pi.single_smul]
    rw [hAv]
    refine Prod.ext (funext fun j ↦ ?_) (funext (Fin.cases ?_ fun i ↦ ?_))
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [inclLinear, graphTangent]
      · by_cases h : j < N + 1
        · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
          have h' : i < N := by omega
          simpa [inclLinear, graphTangent, h'] using hv ⟨i, h'⟩
        · simp [inclLinear, graphTangent, Pi.single_eq_of_ne hj.ne']
          rw [dif_neg (by omega)]
          rfl
    · simp [inclLinear, graphTangent, hv0, hdd, mul_comm]
    · simp [inclLinear, graphTangent, Fin.succ_ne_zero]
  rw [← Submodule.map_comp]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, (key v hv).symm⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨(Fin.cons (w 0) 0, Function.update w 0 0), ⟨fun i ↦ by simp, by simp⟩, ?_⟩
    refine (key _ ⟨fun i ↦ by simp, by simp⟩).trans (congrArg _ ?_)
    simp

/-- The part over a gap is a family of bordisms. -/
theorem isBordismFamily_pointGraph (hF : ∀ x ∈ F, ∃ N, ∀ j, N ≤ j → x j = 0) :
    IsBordismFamily J (pointGraph F P γ) where
  mem_box _ hp := hp.1
  exists_chart := by
    obtain ⟨N, hN⟩ := exists_forall_tail_eq_zero hF
    refine ⟨N + 1, fun p hp j hj ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact hN _ hp.2.2.2 i (by omega)
    · obtain ⟨Φ, hsrc, hsnd, hs, hs', -, hmem⟩ := exists_graphChart hN hq
      exact ⟨Φ, graphModel r N, hsrc, finrank_graphModel r N, hsnd, hs, hs', hmem⟩
  isClosed _ hp hbox := isClosed_pointGraph hp hbox
  proper K hK hKbox :=
    isCompact_of_isClosed_of_bounded (fun _ hp hb ↦ isClosed_pointGraph hp hb)
      isBounded_pointGraph hK hKbox
  bounded := isBounded_pointGraph
  submersive p hp i j hij w := by
    rw [verticalTangent_pointGraph hF hp]
    rcases eq_or_ne i 0 with rfl | hi
    · have hne := P.regular p.2 (p.1.1 0) (mem_Icc_of_mem_pointGraph hp) j (p.1.2 0) hij
        (by rw [hp.2.2.1, sub_self, abs_zero]; exact P.width_pos _)
      refine ⟨_, ⟨Function.update w 0 (w 0 / deriv (fun u ↦ P.fn (u, p.2)) (p.1.1 0)), rfl⟩,
        fun j' _ ↦ ?_⟩
      revert j'
      exact Fin.cases (by intro; simp [graphTangent, hne]) fun i _ ↦ by
        simp [graphTangent, Fin.succ_ne_zero]
    · refine ⟨_, ⟨w, rfl⟩, fun j' hj ↦ ?_⟩
      have : j' ≠ 0 := fun h ↦ hi (Fin.le_zero_iff.1 (h ▸ hj))
      simp [graphTangent, this]

variable {hF : ∀ x ∈ F, ∃ N, ∀ j, N ≤ j → x j = 0}

/-- The gaps between the intervals are disjoint. -/
theorem disjoint_pointGraph {γ' : Fin a} (h : γ ≠ γ') :
    Disjoint (pointGraph F P γ) (pointGraph F P γ') := by
  wlog hlt : γ < γ' generalizing γ γ'
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  refine disjoint_left.2 fun p hp hp' ↦ ?_
  linarith [hp.2.1.2, hp'.2.1.1, I.lo_lt_hi γ.succ p.2,
    I.monotone_hi p.2 (show γ.succ ≤ γ'.castSucc from Fin.succ_le_castSucc_iff.2 hlt)]

/-- The parts over all gaps. -/
def pointGraphFamily (F : Finset (ℕ → ℝ)) (hF : ∀ x ∈ F, ∃ N, ∀ j, N ≤ j → x j = 0)
    (P : PlanarProfile I (J 0)) : BordismFamily (r + 1) a k l where
  intervals := J
  part γ := pointGraph F P γ
  isBordismFamily _ := isBordismFamily_pointGraph hF
  disjoint _ _ h := disjoint_pointGraph h

theorem verticalTangent_pointGraphFamily (hp : p ∈ (pointGraphFamily F hF P).total) :
    verticalTangent (pointGraphFamily F hF P).total p = LinearMap.range (graphTangent P p) := by
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
  have hγ' : p ∈ pointGraph F P γ := hγ
  rw [← verticalTangent_pointGraph hF hγ']
  unfold verticalTangent
  congr 1
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_))
  have hopen : IsOpen {e : Ambient (r + 1) |
      e.1 0 ∈ Ioo (I.hi γ.castSucc p.2) (I.lo γ.succ p.2)} :=
    isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_fst)
  filter_upwards [hopen.mem_nhds hγ'.2.1] with e he
  refine ⟨fun h ↦ ?_, fun h ↦ mem_iUnion.2 ⟨γ, h⟩⟩
  obtain ⟨γ', h'⟩ := mem_iUnion.1 h
  by_cases hγγ : γ' = γ
  · exact hγγ ▸ h'
  · exfalso
    have h'' : (e, p.2) ∈ pointGraph F P γ' := h'
    rcases lt_or_gt_of_ne hγγ with hlt | hlt
    · linarith [he.1, h''.2.1.2, I.lo_lt_hi γ'.succ p.2,
        I.monotone_hi p.2 (show γ'.succ ≤ γ.castSucc from Fin.succ_le_castSucc_iff.2 hlt)]
    · linarith [he.2, h''.2.1.1, I.lo_lt_hi γ.succ p.2,
        I.monotone_hi p.2 (show γ.succ ≤ γ'.castSucc from Fin.succ_le_castSucc_iff.2 hlt)]

/-- The first entry of a vector multiplied by a number. -/
def scaleFirst (c : ℝ) : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ) where
  toFun v := Function.update v 0 (c * v 0)
  map_add' v w := funext (Fin.cases (by simp [mul_add]) fun i ↦ by simp [Fin.succ_ne_zero])
  map_smul' d v := funext (Fin.cases (by simp [mul_left_comm]) fun i ↦ by simp [Fin.succ_ne_zero])

theorem scaleFirst_bijective {c : ℝ} (hc : c ≠ 0) :
    Function.Bijective (scaleFirst (r := r) c) := by
  have h : ∀ (d e : ℝ), d * e = 1 → ∀ v : Fin (r + 1) → ℝ,
      scaleFirst d (scaleFirst e v) = v := fun d e hde v ↦
    funext (Fin.cases (by simp [scaleFirst, ← mul_assoc, hde]) fun i ↦ by
      simp [scaleFirst, Fin.succ_ne_zero])
  exact Function.bijective_iff_has_inverse.2 ⟨scaleFirst c⁻¹, h _ _ (inv_mul_cancel₀ hc),
    h _ _ (mul_inv_cancel₀ hc)⟩

variable {A : SimplexCategory} {I : IntervalFamily a A.len} {J : IntervalGrid k A.len}
  {P : PlanarProfile I (J 0)}

/-- The framing of a point graph by frames `w` of the times at the points: the first time is read
along the graph, towards increasing first coordinate for positive `c`. -/
noncomputable def pointGraphFraming (F : Finset (ℕ → ℝ))
    (hF : ∀ x ∈ F, ∃ N, ∀ j, N ≤ j → x j = 0) (P : PlanarProfile I (J 0))
    (w : (ℕ → ℝ) → Fin (r + 1) → Fin (r + 1) → ℝ) (hw : ∀ x ∈ F, LinearIndependent ℝ (w x))
    (c : ℝ) (hc : c ≠ 0) : Framing (pointGraphFamily F hF P).total where
  vec p i := graphTangent P p.1 (scaleFirst c (w (tailCoord p.1.1.1) i))
  continuous_vec := by
    have htail : ∀ p : (pointGraphFamily F hF P).total, tailCoord p.1.1.1 ∈ F := fun p ↦ by
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
      exact (show p.1 ∈ pointGraph F P γ from hγ).2.2.2
    have hwc : Continuous fun p : (pointGraphFamily F hF P).total ↦ w (tailCoord p.1.1.1) :=
      (continuous_of_discreteTopology (f := fun x : F ↦ w x)).comp
        (Continuous.subtype_mk (continuous_tailCoord.comp
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))) htail)
    have hd : Continuous fun p : (pointGraphFamily F hF P).total ↦
        deriv (fun u ↦ P.fn (u, p.1.2)) (p.1.1.1 0) := by
      have h := ((continuousOn_univ.1 (P.smooth.fibreDeriv isOpen_univ).continuousOn).comp
        (show Continuous fun p : (pointGraphFamily F hF P).total ↦ (p.1.1.1 0, p.1.2) by
          fun_prop)).clm_apply (continuous_const (y := (1 : ℝ)))
      exact h.congr fun p ↦ fderiv_apply_one_eq_deriv
    refine continuous_pi fun i ↦ ?_
    have hwi := (continuous_apply i).comp hwc
    have h0 : Continuous fun p : (pointGraphFamily F hF P).total ↦
        c * w (tailCoord p.1.1.1) i 0 :=
      continuous_const.mul ((continuous_apply 0).comp hwi)
    show Continuous fun p : (pointGraphFamily F hF P).total ↦
      graphTangent P p.1 (scaleFirst c (w (tailCoord p.1.1.1) i))
    simp only [graphTangent, scaleFirst, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self,
      Function.update_idem]
    exact ((continuous_single (A := fun _ : ℕ ↦ ℝ) 0).comp h0).prodMk
      (hwi.update 0 (h0.mul hd))
  linearIndependent p := by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
    exact (hw _ (show p.1 ∈ pointGraph F P γ from hγ).2.2.2).map'
      ((graphTangent P p.1).comp (scaleFirst c))
      (LinearMap.ker_eq_bot.2 ((graphTangent_injective P p.1).comp (scaleFirst_bijective hc).1))
  span_eq p := by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
    have hx := (show p.1 ∈ pointGraph F P γ from hγ).2.2.2
    rw [verticalTangent_pointGraphFamily p.2,
      show range (fun i ↦ graphTangent P p.1 (scaleFirst c (w (tailCoord p.1.1.1) i))) =
        ((graphTangent P p.1).comp (scaleFirst c)) '' range (w (tailCoord p.1.1.1)) from
          range_comp ((graphTangent P p.1).comp (scaleFirst c)) (w (tailCoord p.1.1.1)),
      Submodule.span_image, (hw _ hx).span_eq_top_of_card_eq_finrank (by simp),
      Submodule.map_top, LinearMap.range_comp,
      LinearMap.range_eq_top.2 (scaleFirst_bijective hc).2, Submodule.map_top]

end Canon.Bordism
