/-
The interior of a compact manifold as a manifold with ends at pushed copies of its boundary.
-/
import Canon.Bridge.Proofs.Manifold3.BoundaryPush
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The interior of a compact manifold, with its ends

A push along a collar of the boundary carries the manifold onto what lies above one height of the
collar. So the interior has no more second homotopy than the manifold, and each clopen part of
the boundary gives a two-sided surface in the interior that cuts off an end in the shape of a
half collar.

* `NormalSurfaces.TorusFamily.subsingleton_piTwo_manifoldInterior`;
* `NormalSurfaces.TorusFamily.exists_endCut`.
-/

open Set Topology
open scoped Topology.Homotopy

namespace NormalSurfaces.TorusFamily

open Canon

variable {P : Type} [TopologicalSpace P]

/-- The interior of a 3-manifold is charted on Euclidean space. -/
theorem nonempty_chartedSpace_manifoldInterior :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (manifoldInterior 3 P)) := by
  let U : TopologicalSpace.Opens P := ⟨manifoldInterior 3 P, isOpen_manifoldInterior⟩
  let c := fun x : manifoldInterior 3 P => (x.2 : ∃ e : OpenPartialHomeomorph P _, x.1 ∈ e.source)
  exact ⟨{
    atlas := univ
    chartAt := fun x => (c x).choose.subtypeRestr (s := U) ⟨x⟩
    mem_chart_source := fun x => by
      simp [OpenPartialHomeomorph.subtypeRestr_source, (c x).choose_spec]
    chart_mem_atlas := fun _ => mem_univ _ }⟩

variable [CompactSpace P] (C : CollarPush 3 P)

/-- The collar up to a height below one is compact. -/
theorem isCompact_collarBelow {A : Set (manifoldBoundary 3 P)} (hA : IsClosed A) {t : ℝ}
    (ht : t < 1) : IsCompact (C.collar '' {p | p.1 ∈ A ∧ (p.2 : ℝ) ≤ t}) := by
  have : CompactSpace (manifoldBoundary 3 P) :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  let ι : manifoldBoundary 3 P × Icc (0 : ℝ) t → manifoldBoundary 3 P × Ico (0 : ℝ) 1 :=
    fun p => (p.1, ⟨p.2, p.2.2.1, p.2.2.2.trans_lt ht⟩)
  have hι : Continuous ι := by fun_prop
  have h : C.collar '' {p | p.1 ∈ A ∧ (p.2 : ℝ) ≤ t} = (C.collar ∘ ι) '' (A ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, hpt⟩, rfl⟩
      exact ⟨(p.1, ⟨p.2, p.2.2.1, hpt⟩), ⟨hp, trivial⟩, rfl⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      exact ⟨ι p, ⟨hp, p.2.2.2⟩, rfl⟩
  rw [h]
  exact (hA.isCompact.prod isCompact_univ).image (C.isOpenEmbedding.continuous.comp hι)

/-- A compact part of the interior stays above some height of the collar. -/
theorem exists_height_lt [T2Space P] {K : Set P} (hK : IsCompact K)
    (hKi : K ⊆ manifoldInterior 3 P) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ p, C.collar p ∈ K → ε < p.2 := by
  set e : ℕ → ℝ := fun k => 1 / (k + 4) with he
  have he0 : ∀ k, 0 < e k := fun k => by positivity
  have he4 : ∀ k, e k ≤ 1 / 4 := fun k =>
    one_div_le_one_div_of_le (by norm_num) (by simp)
  let L : ℕ → Set P := fun k => C.collar '' {p | p.1 ∈ univ ∧ (p.2 : ℝ) ≤ e k}
  have hL : ∀ k, IsOpen (L k)ᶜ := fun k =>
    (isCompact_collarBelow C isClosed_univ (by linarith [he4 k])).isClosed.isOpen_compl
  have hcov : K ⊆ ⋃ k, (L k)ᶜ := fun x hx => by
    rw [mem_iUnion]
    by_contra hno
    push Not at hno
    obtain ⟨p, -, hp⟩ := not_not.1 (hno 0)
    have hle : ∀ k, (p.2 : ℝ) ≤ e k := fun k => by
      obtain ⟨q, hq, hqx⟩ := not_not.1 (hno k)
      exact C.isOpenEmbedding.injective (hqx.trans hp.symm) ▸ hq.2
    have h0 : (p.2 : ℝ) = 0 := le_antisymm (le_of_not_gt fun hlt => by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hlt
      linarith [hle k, one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k + 1)
        (by linarith : (k : ℝ) + 1 ≤ k + 4)]) p.2.2.1
    have : x = p.1 := by
      rw [← hp, show p = (p.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext h0), C.collar_zero]
    exact (this ▸ p.1.2) (hKi hx)
  obtain ⟨k, hk⟩ := hK.elim_directed_cover (fun k => (L k)ᶜ) hL hcov
    (Monotone.directed_le fun i j hij x hx hj => hx (by
      obtain ⟨p, hp, rfl⟩ := hj
      exact ⟨p, ⟨hp.1, hp.2.trans (one_div_le_one_div_of_le (by positivity)
        (by simpa using hij))⟩, rfl⟩))
  exact ⟨e k, he0 k, he4 k, fun p hp => not_le.1 fun hle => hk hp ⟨p, ⟨trivial, hle⟩, rfl⟩⟩

omit [CompactSpace P] in
/-- The image of a push is what lies off the part of the collar below its amount. -/
theorem range_push {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    range (C.push s) = (C.collar '' {p | (p.2 : ℝ) < s})ᶜ := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩ ⟨p, hp, hpx⟩
    exact (C.le_height_of_push_eq hs hs' hpx.symm).1.not_gt hp
  by_cases hyc : y ∈ range C.collar
  · obtain ⟨⟨a, t⟩, rfl⟩ := hyc
    have ht : s ≤ t := not_lt.1 fun h => hy ⟨(a, t), h, rfl⟩
    have hd : 0 < 1 - 4 / 3 * s := by linarith
    obtain ⟨u, hu⟩ : ∃ u : Ico (0 : ℝ) 1, collarPushHeight s u = t := by
      rcases le_total (t : ℝ) (3 / 4) with h | h
      · have hle : ((t : ℝ) - s) / (1 - 4 / 3 * s) ≤ 3 / 4 := by
          rw [div_le_iff₀ hd]; linarith
        refine ⟨⟨_, div_nonneg (by linarith) hd.le, hle.trans_lt (by norm_num)⟩, ?_⟩
        rw [collarPushHeight_of_le hle]
        linear_combination div_mul_cancel₀ ((t : ℝ) - s) hd.ne'
      · exact ⟨t, collarPushHeight_of_ge h⟩
    obtain ⟨q, hq, he⟩ := C.push_collar s (a, u)
    refine ⟨C.collar (a, u), he.trans (congrArg C.collar (Prod.ext rfl (Subtype.ext ?_)))⟩
    rw [hq, pushAmount_of_mem hs hs', hu]
  · exact ⟨y, C.push_of_notMem s y hyc⟩

/-- A push by a positive amount is an embedding into the interior, homotopic to the identity. -/
theorem exists_pushIn [T2Space P] {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    ∃ ψ : C(P, manifoldInterior 3 P), IsClosedEmbedding ψ ∧ (∀ x, (ψ x : P) = C.push s x) ∧
      (ContinuousMap.id P).Homotopic
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior 3 P, P)).comp ψ) := by
  have hc : Continuous (C.push s) := C.continuous_push.comp (Continuous.prodMk_right s)
  let ψ : C(P, manifoldInterior 3 P) := ⟨fun x => ⟨C.push s x,
    not_not.1 (C.push_notMem_boundary hs hs' x)⟩, hc.subtype_mk _⟩
  refine ⟨ψ, ψ.continuous.isClosedEmbedding fun x y h => C.injective_push s
    (congrArg Subtype.val h), fun x => rfl, ⟨{
      toFun := fun q => C.push ((q.1 : ℝ) * s) q.2
      continuous_toFun := C.continuous_push.comp (by fun_prop : Continuous
        fun q : unitInterval × P => (((q.1 : ℝ) * s), q.2))
      map_zero_left := fun x => by simp [C.push_zero]
      map_one_left := fun x => by simp [ψ] }⟩⟩

/-- The interior of a compact manifold without second homotopy has none. -/
theorem subsingleton_piTwo_manifoldInterior [T2Space P]
    (hπ : ∀ x : P, Subsingleton (π_ 2 P x)) (C : CollarPush 3 P) (x : manifoldInterior 3 P) :
    Subsingleton (π_ 2 (manifoldInterior 3 P) x) := by
  suffices h : ∀ g : Ω^ (Fin 2) (manifoldInterior 3 P) x, GenLoop.Homotopic g GenLoop.const from
    ⟨fun a b => Quotient.inductionOn₂ a b fun a b => Quotient.sound ((h a).trans (h b).symm)⟩
  intro g
  have hK : IsCompact (insert (x : P) (range fun t => (g t : P))) :=
    (isCompact_range (continuous_subtype_val.comp g.1.continuous)).insert _
  obtain ⟨ε, hε, hε', hlow⟩ := exists_height_lt C hK
    (insert_subset x.2 (range_subset_iff.2 fun t => (g t).2))
  obtain ⟨ψ, hψ, hψv, -⟩ := exists_pushIn C hε (by linarith)
  have hmem : ∀ y : manifoldInterior 3 P,
      (y : P) ∈ insert (x : P) (range fun t => (g t : P)) → y ∈ range ψ := fun y hy => by
    obtain ⟨z, hz⟩ : (y : P) ∈ range (C.push ε) := by
      rw [range_push C hε.le (by linarith)]
      rintro ⟨p, hp, hpy⟩
      exact lt_asymm (hlow p (hpy ▸ hy)) hp
    exact ⟨z, Subtype.ext ((hψv z).trans hz)⟩
  let e : P ≃ₜ range ψ := hψ.isEmbedding.toHomeomorph
  let x' : P := e.symm ⟨x, hmem x (mem_insert _ _)⟩
  let g' : Ω^ (Fin 2) P x' :=
    ⟨⟨fun t => e.symm ⟨g t, hmem (g t) (mem_insert_of_mem _ ⟨t, rfl⟩)⟩,
      e.symm.continuous.comp (g.1.continuous.subtype_mk _)⟩, fun t ht =>
        congrArg e.symm (Subtype.ext (GenLoop.boundary g t ht))⟩
  obtain ⟨H⟩ : GenLoop.Homotopic g' GenLoop.const :=
    Quotient.exact ((hπ x').elim (Quotient.mk _ g') (Quotient.mk _ GenLoop.const))
  have h : (ψ.comp g'.1).HomotopicRel (ψ.comp (GenLoop.const : Ω^ (Fin 2) P x').1)
      (Cube.boundary (Fin 2)) := ⟨H.compContinuousMap ψ⟩
  rw [show ψ.comp g'.1 = g.1 from
      ContinuousMap.ext fun t => congrArg Subtype.val (e.apply_symm_apply _),
    show ψ.comp (GenLoop.const : Ω^ (Fin 2) P x').1 =
        (GenLoop.const : Ω^ (Fin 2) (manifoldInterior 3 P) x).1 from
      ContinuousMap.ext fun _ => congrArg Subtype.val (e.apply_symm_apply _)] at h
  exact h

/-- A clopen part of the boundary pushed to a height of the collar is a two-sided surface of the
interior, on whose negative side lies the collar below that height. -/
theorem exists_endCut {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4)
    {ψ : C(P, manifoldInterior 3 P)} (hψ : IsClosedEmbedding ψ)
    (hψv : ∀ x, (ψ x : P) = C.push ε x) {B : Set (manifoldBoundary 3 P)} (hB : IsClopen B) :
    ∃ (D : TwoSidedCut (manifoldInterior 3 P)) (e : B ≃ₜ D.surface),
      (∀ a : B, (e a : manifoldInterior 3 P) = ψ (a.1.1)) ∧
      D.collar '' (univ ×ˢ Iio 0) =
        Subtype.val ⁻¹' (C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) < ε}) ∧
      D.collar '' (univ ×ˢ Iic 0) =
        Subtype.val ⁻¹' (C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) ≤ ε}) := by
  let j : B → manifoldInterior 3 P := fun a => ψ a.1.1
  have hj : IsEmbedding j :=
    hψ.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  let e : B ≃ₜ range j := hj.toHomeomorph
  let o := (orderIsoIooNegOneOne ℝ)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, (o r₀ : ℝ) = 0 :=
    ⟨o.symm ⟨0, by norm_num⟩, by rw [o.apply_symm_apply]⟩
  let φ : ℝ → ℝ := fun r => ε * (1 + o (r + r₀))
  have hφI : ∀ r, φ r ∈ Ioo (0 : ℝ) (2 * ε) := fun r => by
    have h1 := (o (r + r₀)).2.1
    have h2 := (o (r + r₀)).2.2
    exact ⟨mul_pos hε (by linarith), by show ε * _ < _; nlinarith⟩
  have hφ0 : φ 0 = ε := by simp [φ, hr₀]
  have hφm : StrictMono φ := fun a b hab => by
    have : (o (a + r₀) : ℝ) < o (b + r₀) := o.strictMono (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) hε
  have hφr : range φ = Ioo 0 (2 * ε) := by
    refine Subset.antisymm (range_subset_iff.2 hφI) fun t ht => ?_
    have ht' : t / ε - 1 ∈ Ioo (-1 : ℝ) 1 := by
      have := div_pos ht.1 hε
      have : t / ε < 2 := by rw [div_lt_iff₀ hε]; exact ht.2
      constructor <;> linarith
    refine ⟨o.symm ⟨_, ht'⟩ - r₀, ?_⟩
    simp only [φ, sub_add_cancel, o.apply_symm_apply]
    field_simp
    ring
  let φ' : ℝ → Ico (0 : ℝ) 1 := fun r => ⟨φ r, (hφI r).1.le, by linarith [(hφI r).2]⟩
  have hφc : Continuous φ := (continuous_const.mul (continuous_const.add
    (continuous_subtype_val.comp (o.toHomeomorph.continuous.comp
      (continuous_id.add continuous_const)))))
  have hφe : IsOpenEmbedding φ' := by
    refine ⟨.of_comp (hφc.subtype_mk _) continuous_subtype_val
      (hφm.isEmbedding_of_ordConnected (by rw [hφr]; exact ordConnected_Ioo)), ?_⟩
    convert (isOpen_Ioo (a := (0 : ℝ)) (b := 2 * ε)).preimage
      (continuous_subtype_val (p := (· ∈ Ico (0 : ℝ) 1))) using 1
    ext t
    rw [mem_preimage, ← hφr]
    exact ⟨fun ⟨r, hr⟩ => ⟨r, congrArg Subtype.val hr⟩, fun ⟨r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
  let K : range j × ℝ → P := fun p => C.collar ((e.symm p.1).1, φ' p.2)
  have hKo : IsOpenEmbedding K := C.isOpenEmbedding.comp
    ((hB.isOpen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding).prodMap hφe)
  have hKi : ∀ p, K p ∈ manifoldInterior 3 P := fun p =>
    not_not.1 fun h => (hφI p.2).1.ne' (C.eq_zero_of_mem _ h)
  let c : range j × ℝ → manifoldInterior 3 P := fun p => ⟨K p, hKi p⟩
  have hco : IsOpenEmbedding c := .of_comp _ isOpen_manifoldInterior.isOpenEmbedding_subtypeVal hKo
  have hc0 : ∀ s : range j, c (s, 0) = s := fun s => Subtype.ext <| by
    show C.collar ((e.symm s).1, φ' 0) = s.1
    conv_rhs => rw [← e.apply_symm_apply s]
    show _ = ((j (e.symm s)) : P)
    rw [show ((j (e.symm s)) : P) = C.push ε (e.symm s).1.1 from hψv _,
      C.push_boundary hε.le (by linarith)]
    exact congrArg C.collar (Prod.ext rfl (Subtype.ext hφ0))
  have : CompactSpace (manifoldBoundary 3 P) :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isClosed.isCompact
  let D : TwoSidedCut (manifoldInterior 3 P) :=
    ⟨range j, c, isCompact_range hj.continuous, hco, hc0⟩
  have himg : ∀ (R : Set ℝ) (S : ℝ → Prop), (∀ r, r ∈ R ↔ S (φ r)) →
      (∀ t, S t → t < 2 * ε) → c '' (univ ×ˢ R) =
        Subtype.val ⁻¹' (C.collar '' {p | p.1 ∈ B ∧ S p.2}) := fun R S hRS hS => by
    ext x
    constructor
    · rintro ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
      exact ⟨_, ⟨(e.symm s).2, (hRS r).1 hr⟩, rfl⟩
    · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, hx⟩
      have ht0 : (t : ℝ) ≠ 0 := fun h0 => by
        have : (x : P) = a := by
          rw [← hx, show ((a, t) : manifoldBoundary 3 P × Ico (0 : ℝ) 1) = (a, ⟨0, by simp⟩) from
            Prod.ext rfl (Subtype.ext h0), C.collar_zero]
        exact (this ▸ a.2) x.2
      obtain ⟨r, hr⟩ : (t : ℝ) ∈ range φ := by
        rw [hφr]
        exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), hS _ ht⟩
      refine ⟨(e ⟨a, ha⟩, r), ⟨trivial, (hRS r).2 (hr.symm ▸ ht)⟩, Subtype.ext ?_⟩
      show C.collar ((e.symm (e ⟨a, ha⟩)).1, φ' r) = x
      rw [e.symm_apply_apply, show φ' r = t from Subtype.ext hr, hx]
  refine ⟨D, e, fun a => rfl, himg (Iio 0) (· < ε) (fun r => ?_) (fun t ht => by linarith),
    himg (Iic 0) (· ≤ ε) (fun r => ?_) (fun t ht => by linarith)⟩
  · rw [← hφ0, hφm.lt_iff_lt, mem_Iio]
  · rw [← hφ0, hφm.le_iff_le, mem_Iic]

end NormalSurfaces.TorusFamily
