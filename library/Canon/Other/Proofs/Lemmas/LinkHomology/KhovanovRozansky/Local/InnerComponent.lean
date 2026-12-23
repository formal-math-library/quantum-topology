import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TangleDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.OutsideLinear

/-!
# The components on the inside of a map linear over the outside

A map linear over the outside sends the chains of the inside times monomials in the marks outside
to such chains; taking the coefficient of one monomial gives its components between the chains of
the two inner tangles. Chain maps have chain maps as components and null maps null ones.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}

lemma castAdd_ne_natAdd {m k : ℕ} (i : Fin m) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd m j := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

namespace TangleEmbedding

variable {μ : LinkMarking D} {ν : Marking T} (ι : TangleEmbedding μ ν) (n : ℕ)

/-- A chain that vanishes on the crossings and rows of the tangle alone. -/
def IsOuter (v : μ.Chain) : Prop :=
  ∀ (t : Finset (Fin T.numCrossings)) (S : Finset (Fin ν.numRows)),
    v (t.map ι.crossing) (S.map ι.row) = 0

lemma coefficient_eq_zero_of_isOuter (a : ι.OuterMark →₀ ℕ) {v : μ.Chain} (hv : ι.IsOuter v) :
    ι.coefficient a v = 0 := by
  classical
  simp only [coefficient, expand, AddMonoidHom.mk'_apply]
  exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun S _ => by simp [hv t S]

lemma IsOuter.smul {ι : TangleEmbedding μ ν} (P : μ.Ring) {v : μ.Chain} (hv : ι.IsOuter v) :
    ι.IsOuter (P • v) := fun t S => by
  rw [Pi.smul_apply, Pi.smul_apply, hv t S, smul_zero]

lemma extend_apply_eq_zero_of_not_mem (v : ν.StateChain) (s : Finset (Fin D.numCrossings))
    {S : Finset (Fin μ.numRows)} {r : Fin μ.numRows} (hr : r ∉ Set.range ι.row) (hS : r ∈ S) :
    ι.extend v s S = 0 := by
  by_contra h
  have h' := ι.isSupported_smul_extend 1 v s S (by rwa [one_smul])
  obtain ⟨S', rfl⟩ := h'.2
  obtain ⟨r', -, rfl⟩ := Finset.mem_map.1 hS
  exact hr ⟨r', rfl⟩

/-- The differential of the factorizations extends that of the tangle up to outer chains. -/
lemma isOuter_totalDifferential_sub (w : ν.StateChain) :
    ι.IsOuter (μ.totalDifferential n (ι.extend w) - ι.extend (ν.stateTotal n w)) := by
  intro t S
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero]
  show koszulDifferential (μ.first n _) (μ.second _) (ι.extend w _) _ = _
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  have hR : ν.stateTotal n w =
      ∑ r, fun t => koszulTerm (ν.first n t) (ν.second t) r (w t) := by
    funext t
    rw [Marking.stateTotal_apply, koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  rw [hR, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι.row))
    fun r _ hr => ?_).symm ?_
  · have hr' : r ∉ Set.range ι.row := fun ⟨r', h⟩ =>
      hr (Finset.mem_map.2 ⟨r', Finset.mem_univ _, h⟩)
    have hmem : r ∉ S.map ι.row := fun h => hr' <| by
      obtain ⟨r', -, rfl⟩ := Finset.mem_map.1 h
      exact ⟨r', rfl⟩
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ι.extend_apply_eq_zero_of_not_mem w _ hr'
      (Finset.mem_symmDiff.2 (.inr ⟨Finset.mem_singleton_self r, hmem⟩)), mul_zero]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun r _ => congrFun (ι.rowTerm_extend n w r _) _

/-- The differential of the cube extends that of the tangle up to outer chains. -/
lemma isOuter_edgeDifferential_sub (w : ν.StateChain) :
    ι.IsOuter (μ.edgeDifferential n (ι.extend w) - ι.extend (ν.stateEdgeSum n w)) := by
  classical
  intro t S
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero]
  have hL : μ.edgeDifferential n (ι.extend w) (t.map ι.crossing) =
      ∑ c : Fin D.numCrossings, if (c ∈ t.map ι.crossing ↔ D.isPositive c = false) then
        Marking.edgeSign (VirtualTangleDiagram.ofLinkDiagram D) (t.map ι.crossing) c •
          μ.neighbourMap n (t.map ι.crossing) c (ι.extend w (symmDiff (t.map ι.crossing) {c}))
      else 0 := by
    rw [LinkMarking.edgeDifferential, LinearMap.pi_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · rw [LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
      rfl
    · rfl
  have hR : ν.stateEdgeSum n w = ∑ x, fun t => if Marking.EndsAt T t x then
      Marking.edgeSign T t x • ν.neighbourMap n t x (w (symmDiff t {x})) else 0 := by
    funext t
    rw [Marking.stateEdgeSum_apply, Finset.sum_apply]
  rw [hL, hR, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι.crossing))
    fun c _ hc => ?_).symm ?_
  · have hmem : c ∉ t.map ι.crossing := fun h => hc <| by
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
    have h0 : ι.extend w (symmDiff (t.map ι.crossing) {c}) = 0 :=
      ι.extend_apply_of_forall_ne w fun t' h' => hc <| by
        have hmem' : c ∈ t'.map ι.crossing :=
          h' ▸ Finset.mem_symmDiff.2 (.inr ⟨Finset.mem_singleton_self c, hmem⟩)
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hmem'
        exact Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩
    rw [h0, map_zero, smul_zero]
    split_ifs <;> rfl
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => congrFun (ι.crossingTerm_extend n w x _) _

lemma eval_mul_outerMonomial_smul_extend (P : ν.Ring) (c : ι.OuterMark →₀ ℕ) (w : ν.StateChain) :
    ι.eval P • ι.outerMonomial c • ι.extend w = ι.outerMonomial c • ι.extend (P • w) := by
  rw [ι.extend_smul, smul_comm]

lemma IsSupported.smul {ι : TangleEmbedding μ ν} (P : μ.Ring) {v : μ.Chain}
    (hv : ι.IsSupported v) : ι.IsSupported (P • v) := fun s S h =>
  hv s S fun h' => h (by rw [Pi.smul_apply, Pi.smul_apply, h', smul_zero])

lemma coefficient_eval_smul (a : ι.OuterMark →₀ ℕ) (P : ν.Ring) {v : μ.Chain}
    (hv : ι.IsSupported v) : ι.coefficient a (ι.eval P • v) = P • ι.coefficient a v := by
  classical
  refine ι.induction_supported (P := fun v => ι.coefficient a (ι.eval P • v) =
    P • ι.coefficient a v) ?_ ?_ ?_ hv
  · rw [smul_zero, map_zero, smul_zero]
  · intro u u' hu hu'
    rw [smul_add, map_add, hu, hu', map_add, smul_add]
  · intro c w
    rw [ι.eval_mul_outerMonomial_smul_extend, ι.coefficient_outerMonomial_smul_extend,
      ι.coefficient_outerMonomial_smul_extend]
    split
    · rfl
    · rw [smul_zero]

lemma coefficient_zero_outerMonomial_smul {c : ι.OuterMark →₀ ℕ} (hc : c ≠ 0) {v : μ.Chain}
    (hv : ι.IsSupported v) : ι.coefficient 0 (ι.outerMonomial c • v) = 0 := by
  classical
  refine ι.induction_supported (P := fun v => ι.coefficient 0 (ι.outerMonomial c • v) = 0)
    ?_ ?_ ?_ hv
  · rw [smul_zero, map_zero]
  · intro u u' hu hu'
    rw [smul_add, map_add, hu, hu', add_zero]
  · intro d w
    rw [smul_smul, outerMonomial, outerMonomial, ← map_mul, monomial_mul, one_mul, ← outerMonomial,
      ι.coefficient_outerMonomial_smul_extend, if_neg]
    exact fun h => hc (add_eq_zero.1 h).1

/-- The differential of the factorizations on the coefficients of supported chains. -/
lemma coefficient_totalDifferential (a : ι.OuterMark →₀ ℕ) {v : μ.Chain}
    (hv : ι.IsSupported v) :
    ι.coefficient a (μ.totalDifferential n v) = ν.stateTotal n (ι.coefficient a v) := by
  classical
  refine ι.induction_supported (P := fun v => ι.coefficient a (μ.totalDifferential n v) =
    ν.stateTotal n (ι.coefficient a v)) ?_ ?_ ?_ hv
  · simp
  · intro u u' hu hu'
    simp only [map_add, hu, hu']
  · intro c w
    have h : μ.totalDifferential n (ι.outerMonomial c • ι.extend w) =
        ι.outerMonomial c • ι.extend (ν.stateTotal n w) + ι.outerMonomial c •
          (μ.totalDifferential n (ι.extend w) - ι.extend (ν.stateTotal n w)) := by
      rw [← smul_add, add_sub_cancel]
      funext s
      exact map_smul (koszulDifferential (μ.first n s) (μ.second s)) _ _
    rw [h, map_add,
      ι.coefficient_eq_zero_of_isOuter a ((ι.isOuter_totalDifferential_sub n w).smul _), add_zero,
      ι.coefficient_outerMonomial_smul_extend, ι.coefficient_outerMonomial_smul_extend]
    split
    · rfl
    · rw [map_zero]

/-- The differential of the cube on the coefficients of supported chains. -/
lemma coefficient_edgeDifferential (a : ι.OuterMark →₀ ℕ) {v : μ.Chain}
    (hv : ι.IsSupported v) :
    ι.coefficient a (μ.edgeDifferential n v) = ν.stateEdgeSum n (ι.coefficient a v) := by
  classical
  refine ι.induction_supported (P := fun v => ι.coefficient a (μ.edgeDifferential n v) =
    ν.stateEdgeSum n (ι.coefficient a v)) ?_ ?_ ?_ hv
  · simp
  · intro u u' hu hu'
    simp only [map_add, hu, hu']
  · intro c w
    have h : μ.edgeDifferential n (ι.outerMonomial c • ι.extend w) =
        ι.outerMonomial c • ι.extend (ν.stateEdgeSum n w) + ι.outerMonomial c •
          (μ.edgeDifferential n (ι.extend w) - ι.extend (ν.stateEdgeSum n w)) := by
      rw [← smul_add, add_sub_cancel]
      funext s
      rw [LinkMarking.edgeDifferential, Pi.smul_apply, LinearMap.pi_apply, LinearMap.pi_apply,
        LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          LinearMap.proj_apply, Pi.smul_apply, map_smul]
        exact smul_comm _ _ _
      · rw [LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]
    rw [h, map_add,
      ι.coefficient_eq_zero_of_isOuter a ((ι.isOuter_edgeDifferential_sub n w).smul _), add_zero,
      ι.coefficient_outerMonomial_smul_extend, ι.coefficient_outerMonomial_smul_extend]
    split
    · rfl
    · rw [map_zero]

end TangleEmbedding

namespace InnerTangle

variable {L : DiagramMatching D D'} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')

lemma exists_rowsMatch_iff (r : Fin L.marking.numRows) :
    (∃ r', L.RowsMatch r r') ↔ r ∉ Set.range I.source.row := by
  induction r using Fin.addCases with
  | left q =>
    obtain ⟨⟨c, u⟩, rfl⟩ := finProdFinEquiv.surjective q
    constructor
    · rintro ⟨r', ⟨c₀, c', u₀, hc, he, -⟩ | ⟨j, j', -, he, -⟩⟩ ⟨x, hx⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
          (finProdFinEquiv.injective (Fin.castAdd_injective _ _ he))
        induction x using Fin.addCases with
        | left q' =>
          obtain ⟨⟨y, u'⟩, rfl⟩ := finProdFinEquiv.surjective q'
          rw [I.source.row_crossing] at hx
          obtain ⟨rfl, -⟩ := Prod.ext_iff.1
            (finProdFinEquiv.injective (Fin.castAdd_injective _ _ hx))
          rw [(I.crossings_eq_none_iff _).2 ⟨y, rfl⟩] at hc
          cases hc
        | right q' =>
          rw [I.source.row_arc] at hx
          exact castAdd_ne_natAdd _ _ hx.symm
      · exact castAdd_ne_natAdd _ _ he
    · intro h
      obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 (fun hn : L.crossings c = none => by
        obtain ⟨y, rfl⟩ := (I.crossings_eq_none_iff c).1 hn
        exact h ⟨_, I.source.row_crossing y u⟩)
      exact ⟨_, .inl ⟨c, c', u, hc', rfl, rfl⟩⟩
  | right q =>
    constructor
    · rintro ⟨r', ⟨c₀, c', u₀, -, he, -⟩ | ⟨j, j', hj, he, -⟩⟩ ⟨x, hx⟩
      · exact castAdd_ne_natAdd _ _ he.symm
      · obtain rfl := Fin.natAdd_injective _ _ he
        induction x using Fin.addCases with
        | left q' =>
          obtain ⟨⟨y, u'⟩, rfl⟩ := finProdFinEquiv.surjective q'
          rw [I.source.row_crossing] at hx
          exact castAdd_ne_natAdd _ _ hx
        | right q' =>
          rw [I.source.row_arc] at hx
          obtain rfl := Fin.natAdd_injective _ _ hx
          rw [(I.arcs_eq_none_iff _).2 ⟨q', rfl⟩] at hj
          cases hj
    · intro h
      obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 (fun hn : L.arcs q = none => by
        obtain ⟨y, rfl⟩ := (I.arcs_eq_none_iff q).1 hn
        exact h ⟨_, I.source.row_arc y⟩)
      exact ⟨_, .inr ⟨q, j', hj', rfl, rfl⟩⟩

/-- The chains free of the outside are those that only use crossings and rows of the inside. -/
lemma mem_outerFree_iff_isSupported (v : L.marking.Chain) :
    v ∈ L.outerFree ↔ I.source.IsSupported v := by
  constructor
  · intro h s S hne
    refine ⟨⟨s.preimage I.source.crossing I.source.crossing.injective.injOn, ?_⟩,
      ⟨S.preimage I.source.row I.source.row.injective.injOn, ?_⟩⟩
    · ext c
      simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hc => ?_⟩
      by_contra hx
      refine hne (h s S (.inl ⟨c, hc, fun hn => hx ?_⟩))
      obtain ⟨x, rfl⟩ := (I.crossings_eq_none_iff c).1 hn
      exact ⟨x, hc, rfl⟩
    · ext r
      simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hr => ?_⟩
      by_contra hx
      refine hne (h s S (.inr ⟨r, hr, (I.exists_rowsMatch_iff r).2 ?_⟩))
      rintro ⟨x, rfl⟩
      exact hx ⟨x, hr, rfl⟩
  · intro h s S ho
    by_contra hne
    obtain ⟨⟨t, rfl⟩, S', rfl⟩ := h s S hne
    rcases ho with ⟨c, hc, hn⟩ | ⟨r, hr, hm⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hc
      exact hn ((I.crossings_eq_none_iff _).2 ⟨x, rfl⟩)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hr
      exact (I.exists_rowsMatch_iff _).1 hm ⟨x, rfl⟩

variable {p h : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

lemma isSupported_apply (hf : L.IsOutsideLinear p h f) {v : L.marking.Chain}
    (hv : I.source.IsSupported v) : I.target.IsSupported (f v) :=
  (I.symm.mem_outerFree_iff_isSupported _).1
    (hf.apply_mem ((I.mem_outerFree_iff_isSupported v).2 hv))

/-- A map linear over the outside sends chains that vanish on the inside alone to such. -/
lemma isOuter_apply (hf : L.IsOutsideLinear p h f) {v : L.marking.Chain}
    (hv : I.source.IsOuter v) : I.target.IsOuter (f v) := by
  classical
  have hP : ∀ u u', I.target.IsOuter u → I.target.IsOuter u' → I.target.IsOuter (u + u') :=
    fun u u' hu hu' t S => by rw [Pi.add_apply, Pi.add_apply, hu t S, hu' t S, add_zero]
  have h0 : I.target.IsOuter 0 := fun _ _ => rfl
  rw [show v = ∑ s, ∑ S, (Pi.single s (Pi.single S (v s S)) : L.marking.Chain) from by
    funext t U
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single t (fun t' _ ht => by simp [Pi.single_eq_of_ne ht.symm]) (by simp),
      Finset.sum_eq_single U (fun S _ hS => by simp [Pi.single_eq_of_ne hS.symm]) (by simp)]
    simp only [Pi.single_eq_same], map_sum]
  refine Finset.sum_induction _ _ hP h0 fun s _ => ?_
  rw [map_sum]
  refine Finset.sum_induction _ _ hP h0 fun S _ => ?_
  by_cases hs : ∃ c ∈ s, c ∉ Set.range I.source.crossing
  · obtain ⟨c, hc, hcr⟩ := hs
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1
      (mt (I.crossings_eq_none_iff c).1 hcr)
    have hu : (Pi.single s (Pi.single S (v s S)) : L.marking.Chain) =
        L.marking.wideUp c ((koszulSign s c : ℚ) •
          Pi.single (symmDiff s {c}) (Pi.single S (v s S))) := by
      funext t
      rw [LinkMarking.wideUp_apply]
      by_cases ht : c ∈ t
      · rw [if_pos ht, Pi.smul_apply, smul_smul]
        by_cases e : t = s
        · subst e
          rw [koszulSign_mul_self, one_smul, Pi.single_eq_same, Pi.single_eq_same]
        · have e' : symmDiff t {c} ≠ symmDiff s {c} := fun h' => e (symmDiff_left_inj.1 h')
          rw [Pi.single_eq_of_ne e', Pi.single_eq_of_ne e, smul_zero]
      · rw [if_neg ht, Pi.single_eq_of_ne (fun (e : t = s) => ht (e ▸ hc))]
    rw [hu, ← LinearMap.comp_apply, (hf.2.2 c c' hc').1, LinearMap.smul_apply, LinearMap.comp_apply]
    intro t U
    have : c' ∉ t.map I.target.crossing := fun hmem => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hmem
      have hs : L.crossings.symm (I.target.crossing x) = some c :=
        (PEquiv.mem_iff_mem L.crossings).2 hc'
      rw [(I.crossings_symm_eq_none_iff _).2 ⟨x, rfl⟩] at hs
      cases hs
    rw [Pi.smul_apply, LinkMarking.wideUp_apply, if_neg this, smul_zero]
    rfl
  · by_cases hS : ∃ r ∈ S, r ∉ Set.range I.source.row
    · obtain ⟨r, hr, hrr⟩ := hS
      obtain ⟨r', hr'⟩ := (I.exists_rowsMatch_iff r).2 hrr
      have hu : (Pi.single s (Pi.single S (v s S)) : L.marking.Chain) =
          L.marking.rowUp r (Pi.single s (Pi.single (symmDiff S {r})
              (koszulSign S r * v s S))) := by
        funext t U
        rw [LinkMarking.rowUp_apply_apply]
        by_cases e : t = s
        · subst e
          rw [Pi.single_eq_same, Pi.single_eq_same]
          by_cases hU : r ∈ U
          · rw [if_pos hU]
            by_cases e' : U = S
            · subst e'
              rw [Pi.single_eq_same, Pi.single_eq_same, ← mul_assoc,
                koszulSign_mul_self, one_mul]
            · have e'' : symmDiff U {r} ≠ symmDiff S {r} := fun h' => e' (symmDiff_left_inj.1 h')
              rw [Pi.single_eq_of_ne e', Pi.single_eq_of_ne e'', mul_zero]
          · rw [if_neg hU, Pi.single_eq_of_ne fun (e' : U = S) => hU (e' ▸ hr)]
        · simp [Pi.single_eq_of_ne e]
      rw [hu, ← LinearMap.comp_apply, (hf.2.1 r r' hr').1, LinearMap.smul_apply,
        LinearMap.comp_apply]
      intro t U
      have : r' ∉ U.map I.target.row := fun hmem => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hmem
        exact (I.symm.exists_rowsMatch_iff _).1 ⟨r, DiagramMatching.rowsMatch_symm hr'⟩ ⟨x, rfl⟩
      rw [Pi.smul_apply, Pi.smul_apply, LinkMarking.rowUp_apply_apply, if_neg this, smul_zero]
    · push Not at hs hS
      have : v s S = 0 := by
        have e₁ : (s.preimage I.source.crossing I.source.crossing.injective.injOn).map
            I.source.crossing = s := by
          ext c
          simp only [Finset.mem_map, Finset.mem_preimage]
          exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hc => by
            obtain ⟨x, rfl⟩ := hs c hc
            exact ⟨x, hc, rfl⟩⟩
        have e₂ : (S.preimage I.source.row I.source.row.injective.injOn).map I.source.row = S := by
          ext r
          simp only [Finset.mem_map, Finset.mem_preimage]
          exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hr => by
            obtain ⟨x, rfl⟩ := hS r hr
            exact ⟨x, hr, rfl⟩⟩
        rw [← e₁, ← e₂]
        exact hv _ _
      rw [this, Pi.single_zero, Pi.single_zero, map_zero]
      exact h0

lemma coefficient_apply_of_isOuter (hf : L.IsOutsideLinear p h f) (a : I.target.OuterMark →₀ ℕ)
    {v : L.marking.Chain} (hv : I.source.IsOuter v) : I.target.coefficient a (f v) = 0 :=
  I.target.coefficient_eq_zero_of_isOuter a (I.isOuter_apply hf hv)

/-- Multiplication by a polynomial in the boundary points passes through a map linear over the
outside. -/
lemma apply_eval_C_smul (hf : L.IsOutsideLinear p h f) (P : MvPolynomial (Fin b) ℚ)
    (v : L.marking.Chain) :
    f (I.source.eval (C P) • v) = I.target.eval (C P) • f v := by
  induction P using MvPolynomial.induction_on generalizing v with
  | C q =>
    have hs : I.source.eval (C (C q)) = algebraMap ℚ L.marking.Ring q := by
      simp [TangleEmbedding.eval, Marking.evalMarks]
    have ht : I.target.eval (C (C q)) = algebraMap ℚ L.marking'.Ring q := by
      simp [TangleEmbedding.eval, Marking.evalMarks]
    rw [hs, ht, algebraMap_smul, algebraMap_smul, map_smul]
  | add P Q hP hQ => rw [map_add, map_add, add_smul, map_add, map_add, map_add, add_smul, hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, map_mul, map_mul, map_mul, mul_smul, mul_smul, hP,
      TangleEmbedding.eval_C_X, TangleEmbedding.eval_C_X, hf.1 _ _ (I.boundary_mem j)]

/-- The component of a map linear over the outside at a monomial in the marks outside. -/
def component (hf : L.IsOutsideLinear p h f) (a : I.target.OuterMark →₀ ℕ) :
    ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain where
  toFun w := I.target.coefficient a (f (I.source.extend w))
  map_add' w w' := by simp only [map_add]
  map_smul' P w := by
    have hP : ∀ {σ : Type} (x : MvPolynomial σ (MvPolynomial (Fin b) ℚ)), P • x = C P * x :=
      fun x => smul_eq_C_mul x P
    have e : P • w = (C P : ν.Ring) • w := funext fun t => funext fun S => hP _
    show I.target.coefficient a (f (I.source.extend (P • w))) =
      P • I.target.coefficient a (f (I.source.extend w))
    rw [e, I.source.extend_smul, I.apply_eval_C_smul hf, I.target.coefficient_eval_smul]
    · exact funext fun t => funext fun S => (hP _).symm
    · exact I.isSupported_apply hf (by
        simpa using I.source.isSupported_smul_extend 1 w)

lemma component_apply (hf : L.IsOutsideLinear p h f) (a : I.target.OuterMark →₀ ℕ)
    (w : ν.StateChain) : I.component hf a w = I.target.coefficient a (f (I.source.extend w)) :=
  rfl

lemma outerShift_eq (n : ℕ) : I.target.outerShift n = I.source.outerShift n := by
  classical
  have hget : ∀ c : Fin D.numCrossings, c ∉ Set.range I.source.crossing →
      ∃ c', c' ∈ L.crossings c ∧ c' ∉ Set.range I.target.crossing := fun c hc => by
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 (mt (I.crossings_eq_none_iff c).1 hc)
    refine ⟨c', hc', fun hr => ?_⟩
    have hs : L.crossings.symm c' = some c := (PEquiv.mem_iff_mem L.crossings).2 hc'
    rw [(I.crossings_symm_eq_none_iff c').2 hr] at hs
    cases hs
  choose g hg hg' using hget
  refine (Finset.sum_bij (fun c hc => g c (Finset.mem_filter.1 hc).2) (fun c hc => ?_)
    (fun c hc d hd e => ?_) (fun c' hc' => ?_) fun c hc => ?_).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg' c _⟩
  · exact PEquiv.inj L.crossings (hg c _) (e.symm ▸ hg d _)
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1
      (mt (I.crossings_symm_eq_none_iff c').1 (Finset.mem_filter.1 hc').2)
    have hc₁ : c' ∈ L.crossings c := (PEquiv.mem_iff_mem L.crossings).1 hc
    have hcr : c ∉ Set.range I.source.crossing := fun hr => by
      rw [(I.crossings_eq_none_iff c).2 hr] at hc₁
      cases hc₁
    exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcr⟩,
      Option.some_injective _ ((hg c hcr).symm.trans hc₁)⟩
  · rw [L.isPositive_eq c _ (hg c (Finset.mem_filter.1 hc).2)]

lemma isStateMap_component {n : ℕ} {k q : ℤ} (hf : L.IsOutsideLinear p h f)
    (hg : L.IsHomogeneous n p k q f) (a : I.target.OuterMark →₀ ℕ) :
    ν.IsStateMap ν' n p k (q - 2 * (a.degree : ℤ)) (I.component hf a) := fun p₀ i j w hw => by
  have h₁ := I.source.outerMonomial_smul_extend_mem_part n 0 hw
  rw [I.source.outerMonomial_zero, one_smul, map_zero, Nat.cast_zero, mul_zero, add_zero] at h₁
  have h₂ := I.target.isStateHomogeneous_coefficient n a
    (I.isSupported_apply hf (by simpa using I.source.isSupported_smul_extend 1 w))
    (hg p₀ i _ h₁)
  rw [I.outerShift_eq] at h₂
  rwa [show j + I.source.outerShift n + q - 2 * (a.degree : ℤ) - I.source.outerShift n =
    j + (q - 2 * (a.degree : ℤ)) by ring] at h₂

lemma component_stateTotal (n : ℕ) (hf : L.IsOutsideLinear p h f) (a : I.target.OuterMark →₀ ℕ)
    (w : ν.StateChain) :
    I.target.coefficient a (f (L.marking.totalDifferential n (I.source.extend w))) =
      I.component hf a (ν.stateTotal n w) := by
  rw [show L.marking.totalDifferential n (I.source.extend w) =
    I.source.extend (ν.stateTotal n w) + (L.marking.totalDifferential n (I.source.extend w) -
      I.source.extend (ν.stateTotal n w)) from (add_sub_cancel _ _).symm, map_add, map_add,
    I.coefficient_apply_of_isOuter hf a (I.source.isOuter_totalDifferential_sub n w), add_zero,
    component_apply]

lemma component_stateEdge (n : ℕ) (hf : L.IsOutsideLinear p h f) (a : I.target.OuterMark →₀ ℕ)
    (w : ν.StateChain) :
    I.target.coefficient a (f (L.marking.edgeDifferential n (I.source.extend w))) =
      I.component hf a (ν.stateEdgeSum n w) := by
  rw [show L.marking.edgeDifferential n (I.source.extend w) =
    I.source.extend (ν.stateEdgeSum n w) + (L.marking.edgeDifferential n (I.source.extend w) -
      I.source.extend (ν.stateEdgeSum n w)) from (add_sub_cancel _ _).symm, map_add, map_add,
    I.coefficient_apply_of_isOuter hf a (I.source.isOuter_edgeDifferential_sub n w), add_zero,
    component_apply]

lemma totalDifferential_component (n : ℕ) (hf : L.IsOutsideLinear p h f)
    (a : I.target.OuterMark →₀ ℕ) (w : ν.StateChain) :
    I.target.coefficient a (L.marking'.totalDifferential n (f (I.source.extend w))) =
      ν'.stateTotal n (I.component hf a w) :=
  I.target.coefficient_totalDifferential n a
    (I.isSupported_apply hf (by simpa using I.source.isSupported_smul_extend 1 w))

lemma edgeDifferential_component (n : ℕ) (hf : L.IsOutsideLinear p h f)
    (a : I.target.OuterMark →₀ ℕ) (w : ν.StateChain) :
    I.target.coefficient a (L.marking'.edgeDifferential n (f (I.source.extend w))) =
      ν'.stateEdgeSum n (I.component hf a w) :=
  I.target.coefficient_edgeDifferential n a
    (I.isSupported_apply hf (by simpa using I.source.isSupported_smul_extend 1 w))

lemma coefficient_sign_smul {μ : LinkMarking D'} (ι : TangleEmbedding μ ν')
    (a : ι.OuterMark →₀ ℕ) (e : ℕ) (x : μ.Chain) :
    ι.coefficient a ((-1 : ℚ) ^ e • x) = (-1 : ℤ) ^ e • ι.coefficient a x := by
  rw [← map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
  simp

/-- A map that commutes up to sign with the factorizations has components that do. -/
lemma stateTotal_comp_component {n : ℕ} (hf : L.IsOutsideLinear p h f) {e : ℕ}
    (hd : L.marking'.totalDifferential n ∘ₗ f = (-1 : ℚ) ^ e • f ∘ₗ L.marking.totalDifferential n)
    (a : I.target.OuterMark →₀ ℕ) :
    ν'.stateTotal n ∘ₗ I.component hf a = (-1 : ℤ) ^ e • I.component hf a ∘ₗ ν.stateTotal n := by
  refine LinearMap.ext fun w => ?_
  show ν'.stateTotal n (I.component hf a w) = _
  rw [← I.totalDifferential_component n hf a w, ← LinearMap.comp_apply, hd, LinearMap.smul_apply,
    LinearMap.comp_apply, coefficient_sign_smul, I.component_stateTotal n hf a w]
  rfl

/-- The components of a chain map are chain maps. -/
theorem isStateMorphism_component {n : ℕ} {q : ℤ} (hf : L.IsChainMap n p q f)
    (a : I.target.OuterMark →₀ ℕ) :
    ν.IsStateMorphism ν' n p (q - 2 * (a.degree : ℤ)) (I.component hf.1 a) := by
  obtain ⟨h₁, h₂, h₃, K, k₁, k₂, k₃⟩ := hf
  refine ⟨I.isStateMap_component h₁ h₂ a, I.stateTotal_comp_component h₁ h₃ a,
    I.component k₁ a, ?_, LinearMap.ext fun w => ?_⟩
  · have := I.isStateMap_component k₁ k₂ a
    rwa [sub_right_comm] at this
  · have e := congrArg (I.target.coefficient a) (LinearMap.congr_fun k₃ (I.source.extend w))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_sub, map_add, coefficient_sign_smul,
      I.edgeDifferential_component n h₁ a w, I.component_stateEdge n h₁ a w,
      I.totalDifferential_component n k₁ a w, I.component_stateTotal n k₁ a w] at e
    exact e

/-- The components of a null map are null. -/
theorem isStateNull_component {n : ℕ} {q : ℤ} (hn : L.IsNullHomotopic n p q f)
    (hf : L.IsOutsideLinear p h f) (a : I.target.OuterMark →₀ ℕ) :
    ν.IsStateNull ν' n p (q - 2 * (a.degree : ℤ)) (I.component hf a) := by
  obtain ⟨g, K, g₁, g₂, g₃, k₁, k₂, rfl⟩ := hn
  refine ⟨I.component g₁ a, I.component k₁ a, I.isStateMap_component g₁ g₂ a,
    I.stateTotal_comp_component g₁ g₃ a, ?_, LinearMap.ext fun w => ?_⟩
  · have := I.isStateMap_component k₁ k₂ a
    rwa [sub_right_comm] at this
  · refine (I.component_apply hf a w).trans ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_add, coefficient_sign_smul, I.edgeDifferential_component n g₁ a w,
      I.component_stateEdge n g₁ a w, I.totalDifferential_component n k₁ a w,
      I.component_stateTotal n k₁ a w]
    rfl

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
