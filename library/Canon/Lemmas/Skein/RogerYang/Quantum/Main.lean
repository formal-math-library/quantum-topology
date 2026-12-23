/-
The even part of the skein module has no torsion, from one step of the induction on ends.
-/
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.RogerYang.Classical.Assembly
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Setup
import Canon.Lemmas.Skein.RogerYang.Quantum.KnotBase
import Canon.Lemmas.Skein.RogerYang.Quantum.KnotTarget
import Canon.Lemmas.Skein.RogerYang.Quantum.Parity
import Canon.Lemmas.Skein.RogerYang.Quantum.PunctureLoop
import Canon.Lemmas.Skein.RogerYang.Quantum.Reduction

/-!
# The even part has no torsion

A link without arcs is a framed link of the surface `U` without the punctures.  Replace each even
link with arcs by the resolutions of a top pair of ends and each odd one by zero.  When one
replacement takes each relation to relations among fewer arcs, the links map to the skein algebra
of `U` with the loops around the punctures set equal to `q + q⁻¹`.  This map has a left inverse
on the even links, so they inherit that the target has no torsion.

## Main results

* `Skein.RogerYang.Quantum.exists_knotPull`: the map on links without arcs.
* `Skein.RogerYang.Quantum.eq_zero_of_smul_evenProjection`: no torsion.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {U : TopologicalSpace.Opens Sbar}

/-- A link has no arc exactly when it meets no line over a puncture. -/
theorem arcCount_eq_zero_iff {L : Link V} : arcCount L = 0 ↔ ∀ p ∈ L.1, p.1 ∉ V := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  rw [arcCount_eq hP hL, hL]
  refine ⟨fun hm => ?_, arcs_eq_zero_of_forall_notMem hP⟩
  subst hm
  rw [bandSystemSet_fin_zero_right]
  exact hP.2.1

theorem arcCount_pushLink (hU : ∀ x : U, x.1 ∉ V)
    (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)) : arcCount (pushLink hU K) = 0 :=
  arcCount_eq_zero_iff.2 fun _ ⟨x, _, hx⟩ => hx ▸ hU x.1

variable {R : Type*} [CommRing R] {o : Manifold.Orientation (𝓡 2) Sbar} {s : Rˣ} {u : V → Rˣ}

open scoped _root_.Classical in
/-- **The map on links without arcs.** -/
theorem exists_knotPull (hU : ∀ x : U, x.1 ∉ V) (hU' : ∀ x, x ∉ V → x ∈ U)
    {P : V → Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R (s ^ 2)}
    (hP : IsPeripheralClass o R (s ^ 2) P) :
    ∃ f : (LinkClass V →₀ R) →ₗ[R]
        Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R (s ^ 2) ⧸
          loopSubmodule P (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)),
      (∀ K, f (Finsupp.single (LinkClass.mk (pushLink hU K)) 1) =
        Submodule.Quotient.mk (Skein.SkeinModule.mk _ R (s ^ 2) K)) ∧
      ∀ x ∈ relatorsBelow o R s u 1, f x = 0 := by
  let val : Link V → Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R (s ^ 2) :=
    fun L => if h : arcCount L = 0 then Skein.SkeinModule.mk _ R (s ^ 2)
      (exists_pushLink_eq hU hU' L (arcCount_eq_zero_iff.1 h)).choose else 0
  have hval : ∀ L K, LinkClass.mk (pushLink hU K) = LinkClass.mk L →
      val L = Skein.SkeinModule.mk _ R (s ^ 2) K := fun L K h => by
    have hL : arcCount L = 0 := arcCount_eq_of_mk_eq h ▸ arcCount_pushLink hU K
    simp only [val, dif_pos hL]
    refine Skein.SkeinModule.mk_eq_of_isotopic _ R (s ^ 2)
      (isotopicB_of_mk_pushLink_eq hU hU' ?_)
    rw [(exists_pushLink_eq hU hU' L (arcCount_eq_zero_iff.1 hL)).choose_spec, h]
  let lifted : LinkClass V →
      Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R (s ^ 2) :=
    Quot.lift val fun L L' h => by
      have e : LinkClass.mk L = LinkClass.mk L' := Quot.sound h
      by_cases hL : arcCount L = 0
      · obtain ⟨K, rfl⟩ := exists_pushLink_eq hU hU' L (arcCount_eq_zero_iff.1 hL)
        rw [hval _ K rfl, hval _ K e]
      · simp only [val, dif_neg hL, dif_neg (show arcCount L' ≠ 0 from arcCount_eq_of_mk_eq e ▸ hL)]
  let f := (Submodule.mkQ (loopSubmodule P (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)))).comp
    (Finsupp.linearCombination R lifted)
  have hf : ∀ K, f (Finsupp.single (LinkClass.mk (pushLink hU K)) 1) =
      Submodule.Quotient.mk (Skein.SkeinModule.mk _ R (s ^ 2) K) := fun K => by
    simp only [f, LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      Submodule.mkQ_apply]
    exact congrArg _ (hval _ K rfl)
  have hinv : (((s ^ 2)⁻¹ : Rˣ) : R) = ((s⁻¹ ^ 2 : Rˣ) : R) := by rw [inv_pow]
  have hlink : ∀ L : Link V, arcCount L < 1 → ∃ K, pushLink hU K = L := fun L h =>
    exists_pushLink_eq hU hU' L (arcCount_eq_zero_iff.1 (Nat.lt_one_iff.1 h))
  refine ⟨f, hf, ?_⟩
  rintro x (((⟨Lp, LA, LB, h, hlt, rfl⟩ | ⟨v, Lp, Ll, Lr, h, hlt, rfl⟩) | ⟨L, L', h, hlt, rfl⟩) |
    ⟨v, L, L', h, hlt, rfl⟩) <;> rw [hasArcsBelow_iff] at hlt
  · obtain ⟨⟨hA, -⟩, hB, -⟩ := parity_eq_of_isCrossingTriple h
    obtain ⟨Kp, rfl⟩ := hlink Lp hlt
    obtain ⟨KA, rfl⟩ := hlink LA (hA ▸ hlt)
    obtain ⟨KB, rfl⟩ := hlink LB (hB ▸ hlt)
    simp only [map_sub, map_smul, hf, mk_eq_of_isCrossingTriple_pushLink hU hU' o R (s ^ 2) h,
      Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hinv]
    abel
  · obtain ⟨⟨hl, -⟩, -⟩ := resolution_counts_of_isPunctureTriple h
    omega
  · obtain ⟨hL', -⟩ := parity_eq_of_isTrivialLoopUnion h
    obtain ⟨K, rfl⟩ := hlink L hlt
    obtain ⟨K', rfl⟩ := hlink L' (hL' ▸ hlt)
    simp only [map_add, map_smul, hf, mk_eq_of_isTrivialLoopUnion_pushLink hU hU' o R (s ^ 2) h,
      Submodule.Quotient.mk_neg, Submodule.Quotient.mk_smul, hinv]
    simp only [← Units.val_mul, ← pow_add]
    exact neg_add_cancel _
  · obtain ⟨hL', -⟩ := parity_eq_of_isPunctureLoopUnion h
    obtain ⟨K, rfl⟩ := hlink L hlt
    obtain ⟨K', rfl⟩ := hlink L' (hL' ▸ hlt)
    obtain ⟨γ, hinj, hsm, himm, hper, he⟩ :=
      exists_circle_of_isPunctureLoopUnion_pushLink hU hU' o R (s ^ 2) v.2 h
    rw [hP v γ hinj hsm himm hper] at he
    simp only [map_sub, map_smul, hf, he, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (mul_sub_smul_mem_loopSubmodule _ _ v _)

/-- The relations among links with fewer than `N` arcs involve only classes with fewer arcs. -/
theorem classArcs_lt_of_mem_relatorsBelow {N : ℕ} {x : LinkClass V →₀ R}
    (hx : x ∈ relatorsBelow o R s u N) : ∀ q ∈ x.support, classArcs q < N := by
  suffices x ∈ Finsupp.supported R R {q : LinkClass V | classArcs q < N} from fun q hq => this hq
  have key : ∀ L : Link V, arcCount L < N →
      Finsupp.single (LinkClass.mk L) (1 : R) ∈ Finsupp.supported R R {q | classArcs q < N} :=
    fun L h => Finsupp.single_mem_supported R 1 (show classArcs (LinkClass.mk L) < N from h)
  rcases hx with (((⟨Lp, LA, LB, h, hlt, rfl⟩ | ⟨v, Lp, Ll, Lr, h, hlt, rfl⟩) |
    ⟨L, L', h, hlt, rfl⟩) | ⟨v, L, L', h, hlt, rfl⟩) <;> rw [hasArcsBelow_iff] at hlt
  · obtain ⟨⟨hA, -⟩, hB, -⟩ := parity_eq_of_isCrossingTriple h
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (key _ hlt)
      (Submodule.smul_mem _ _ (key _ (hA ▸ hlt)))) (Submodule.smul_mem _ _ (key _ (hB ▸ hlt)))
  · obtain ⟨⟨hl, -⟩, hr, -⟩ := resolution_counts_of_isPunctureTriple h
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (key _ hlt))
      (Submodule.smul_mem _ _ (key _ (by omega)))) (Submodule.smul_mem _ _ (key _ (by omega)))
  · exact Submodule.add_mem _ (key _ ((parity_eq_of_isTrivialLoopUnion h).1 ▸ hlt))
      (Submodule.smul_mem _ _ (key _ hlt))
  · exact Submodule.sub_mem _ (key _ ((parity_eq_of_isPunctureLoopUnion h).1 ▸ hlt))
      (Submodule.smul_mem _ _ (key _ hlt))

/-- A link without arcs is even. -/
theorem parity_eq_zero_of_arcCount_eq_zero {L : Link V} (h : arcCount L = 0) : parity L = 0 := by
  obtain ⟨n, m, c, a, hP, hL⟩ := L.2
  obtain rfl : m = 0 := (arcCount_eq hP hL).symm.trans h
  funext v
  rw [parity, endsIn_eq hP hL (singleton_subset_iff.2 v.2), Nat.card_of_isEmpty, Nat.cast_zero,
    Pi.zero_apply]

/-- Every relation is one among links with few enough arcs. -/
theorem exists_mem_relatorsBelow {x : LinkClass V →₀ R} (hx : x ∈ relators o R s u) :
    ∃ N, x ∈ relatorsBelow o R s u N := by
  have hlt : ∀ L : Link V, HasArcsBelow (arcCount L + 1) L := fun L =>
    hasArcsBelow_iff.2 (Nat.lt_succ_self _)
  rcases hx with (((⟨Lp, LA, LB, h, e⟩ | ⟨v, Lp, Ll, Lr, h, e⟩) | ⟨L, L', h, e⟩) |
    ⟨v, L, L', h, e⟩)
  exacts [⟨_, Or.inl (Or.inl (Or.inl ⟨Lp, LA, LB, h, hlt Lp, e⟩))⟩,
    ⟨_, Or.inl (Or.inl (Or.inr ⟨v, Lp, Ll, Lr, h, hlt Lp, e⟩))⟩,
    ⟨_, Or.inl (Or.inr ⟨L, L', h, hlt L, e⟩)⟩, ⟨_, Or.inr ⟨v, L, L', h, hlt L, e⟩⟩]

open scoped _root_.Classical in
/-- **The even part has no torsion.**  If one replacement by the resolutions of top pairs takes
each relation among links with fewer than `N + 2` arcs to those among links with fewer than
`N + 1`, regular scalars kill no element of the image of the projection to the even links. -/
theorem eq_zero_of_smul_evenProjection [Nontrivial R] {g n : ℕ}
    (hS : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hgn : 2 < 2 * g + n)
    {u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ}
    (hstep : ∀ r, IsResolutionChoice o s u r → ∀ N, ∀ x ∈ stepRelators o R s u (N + 2),
      reduceAt classArcs r (N + 1) x ∈ Submodule.span R (stepRelators o R s u (N + 1)))
    (Pe : SkeinModule o R s u →ₗ[R] SkeinModule o R s u)
    (hPe : ∀ L, Pe (SkeinModule.mk o R s u L) =
      if parity L = 0 then SkeinModule.mk o R s u L else 0)
    {T : R} (hT : IsSMulRegular R T) {y : SkeinModule o R s u} (hy : T • Pe y = 0) :
    Pe y = 0 := by
  have hU : ∀ x : U, x.1 ∉ (range (Subtype.val : U → Sbar))ᶜ := fun x h => h ⟨x, rfl⟩
  have hU' : ∀ x, x ∉ (range (Subtype.val : U → Sbar))ᶜ → x ∈ U := fun x h => by simpa using h
  obtain ⟨P, hP, -⟩ := exists_peripheralClass o R (s ^ 2) hS rfl
  obtain ⟨F, hF⟩ := exists_linearMap_loopQuotient o R s u hU hU' hS.2.2.1 hP
  obtain ⟨f₀, hf₀, hf₀rel⟩ := exists_knotPull (u := u) hU hU' hP
  obtain ⟨r, hodd, hres⟩ := exists_isResolutionChoice hS.2.2.1 o s u
  have hr : ∀ q, classArcs q ≠ 0 → ∀ p ∈ (r q).support, classArcs p < classArcs q := by
    intro q hq p hp
    induction q using Quot.ind with
    | _ L =>
      change p ∈ (r (LinkClass.mk L)).support at hp
      change classArcs p < arcCount L
      by_cases hpar : parity L = 0
      · obtain ⟨v, Ll, Lr, ⟨φ, L', h', hT, -⟩, he⟩ := hres L hpar hq
        obtain ⟨⟨hl, -⟩, hr, -⟩ := resolution_counts_of_isPunctureTriple ⟨φ, hT⟩
        rw [arcCount_eq_of_mk_eq h'] at hl hr
        rw [he] at hp
        rcases Finset.mem_union.1 (Finsupp.support_add (Finsupp.support_smul hp)) with hp | hp <;>
          rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hp)),
            classArcs_mk] <;> omega
      · rw [hodd L hpar] at hp
        simp at hp
  have heven : ∀ L, parity L = 0 → arcCount L ≠ 0 →
      (∀ L', LinkClass.mk L' ∈ (r (LinkClass.mk L)).support → parity L' = 0) ∧
      (Submodule.Quotient.mk (r (LinkClass.mk L)) : SkeinModule o R s u) =
        SkeinModule.mk o R s u L := by
    intro L hpar hne
    obtain ⟨v, Ll, Lr, ⟨φ, L₁, h₁, hT, -⟩, he⟩ := hres L hpar hne
    obtain ⟨⟨-, hl⟩, -, hr'⟩ := resolution_counts_of_isPunctureTriple ⟨φ, hT⟩
    have hpar₁ : parity L₁ = 0 := (parity_eq_of_mk_eq hS.2.2.1 h₁).trans hpar
    refine ⟨fun L' hL' => ?_, ?_⟩
    · rw [he] at hL'
      rcases Finset.mem_union.1 (Finsupp.support_add (Finsupp.support_smul hL')) with h | h <;>
        rw [parity_eq_of_mk_eq hS.2.2.1
          (Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul h)))]
      exacts [hl.trans hpar₁, hr'.trans hpar₁]
    · have h0 := mk_relator_eq_zero o R s u (x := _)
        (Or.inl (Or.inl (Or.inr ⟨v, L₁, Ll, Lr, ⟨φ, hT⟩, rfl⟩)))
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero, h₁] at h0
      rw [he, resolution, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_add,
        Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, ← h0, smul_smul, Units.inv_mul,
        one_smul]
      rfl
  obtain ⟨f, hfrel', hfzero, hfred⟩ := exists_reduction classArcs r hr (stepRelators o R s u)
    (fun N x hx => by
      rcases hx with hx | ⟨L, -, hlt, rfl⟩
      · exact classArcs_lt_of_mem_relatorsBelow hx
      · intro p hp
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp), classArcs_mk]
        exact hasArcsBelow_iff.1 hlt)
    f₀ (fun x hx => by
      rcases hx with hx | ⟨L, hpar, hlt, rfl⟩
      · exact hf₀rel x hx
      · exact absurd (parity_eq_zero_of_arcCount_eq_zero
          (Nat.lt_one_iff.1 (hasArcsBelow_iff.1 hlt))) hpar)
    (hstep r ⟨hodd, hres⟩)
  have hfrel : ∀ N, ∀ x ∈ relatorsBelow o R s u N, f x = 0 := fun N x hx =>
    hfrel' N x (Or.inl hx)
  let G : SkeinModule o R s u →ₗ[R] _ :=
    (Submodule.span R (relators o R s u)).liftQ f <| Submodule.span_le.2 fun x hx => by
    obtain ⟨N, hN⟩ := exists_mem_relatorsBelow hx
    exact hfrel N x hN
  -- on even links the map back is a left inverse
  have hinv : ∀ L, parity L = 0 →
      F (f (Finsupp.single (LinkClass.mk L) 1)) = SkeinModule.mk o R s u L := by
    intro L
    induction hm : arcCount L using Nat.strong_induction_on generalizing L with
    | _ m ih =>
      intro hpar
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · obtain ⟨K, rfl⟩ := exists_pushLink_eq hU hU' L (arcCount_eq_zero_iff.1 hm)
        rw [hfzero (LinkClass.mk (pushLink hU K)) hm, hf₀, hF]
      · have hne : arcCount L ≠ 0 := by omega
        obtain ⟨hsupp, hmk⟩ := heven L hpar hne
        rw [hfred (LinkClass.mk L) hne, ← hmk]
        conv_rhs => rw [← (r (LinkClass.mk L)).sum_single]
        conv_lhs => rw [← (r (LinkClass.mk L)).sum_single]
        change F (f ((r (LinkClass.mk L)).sum Finsupp.single)) =
          (Submodule.span R (relators o R s u)).mkQ ((r (LinkClass.mk L)).sum Finsupp.single)
        rw [Finsupp.sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        induction p using Quot.ind with
        | _ L' =>
          have e : ∀ a : R, (Finsupp.single (LinkClass.mk L') a : _ →₀ R) =
              a • Finsupp.single (LinkClass.mk L') 1 := fun a => (Finsupp.smul_single_one _ a).symm
          change F (f (Finsupp.single (LinkClass.mk L') _)) = (Submodule.mkQ _)
            (Finsupp.single (LinkClass.mk L') _)
          rw [e, map_smul, map_smul, map_smul,
            ih (arcCount L') ((hr (LinkClass.mk L) hne _ hp).trans_eq hm) L' rfl (hsupp L' hp)]
          rfl
  have hPG : ∀ z, F (G (Pe z)) = Pe z := by
    intro z
    induction (show z ∈ Submodule.span R (range (SkeinModule.mk o R s u)) by
      rw [span_range_mk]; exact Submodule.mem_top) using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨L, rfl⟩ := h
      rw [hPe]
      split_ifs with hpar
      · exact hinv L hpar
      · rw [map_zero, map_zero]
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add, map_add, map_add, h, h']
    | smul c _ _ h => rw [map_smul, map_smul, map_smul, h]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (G (Pe y))
  have hw' : T • w ∈ loopSubmodule P (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, hw, ← map_smul, hy, map_zero]
  rw [← hPG y, ← hw,
    (Submodule.Quotient.mk_eq_zero _).2
      (mem_loopSubmodule_of_smul_mem o hS (fun _ => hgn) rfl hP _ hT hw'),
    map_zero]

end Skein.RogerYang.Quantum
