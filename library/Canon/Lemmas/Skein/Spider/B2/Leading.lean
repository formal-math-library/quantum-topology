/-
Webs with prescribed leading weight paths in the model of the B2 spider.
-/
import Canon.Lemmas.Skein.Spider.B2.Paths
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Leading paths

For every path to zero there is a combination of webs from the empty word whose state sum is
supported below the path and has a non-zero coefficient at the path.  So the state sums of webs
span at least as many dimensions as there are paths.

* `Skein.B2.reach`: the state sums of webs from the empty word.
* `Skein.B2.exists_leading`, `Skein.B2.exists_linearIndependent`: the leading webs.
* `Skein.B2.card_le_finrank_reach`: the lower bound.
-/

open PresentedBicategory QuantumGroup

namespace Skein.B2

open PlanarWebSignature

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The state sums of the combinations of webs from the empty word to `x`. -/
def reach (x : List Strand) : Submodule K (List Label →₀ K) :=
  (webSpan K (S := signature) [] x).map
    ((LinearMap.applyₗ (Finsupp.single [] 1)).comp (stateOp (model q).loc))

/-- A state sum lies in `reach`. -/
theorem mem_reach {x : List Strand} {m : signature.Diagram K}
    (hm : m ∈ webSpan K (S := signature) [] x) :
    stateOp (model q).loc m (Finsupp.single [] 1) ∈ reach q x :=
  ⟨m, hm, rfl⟩

/-- The state sums are combinations of states. -/
theorem reach_le (x : List Strand) : reach q x ≤ Finsupp.supported K K ((model q).states x) := by
  rintro _ ⟨m, hm, rfl⟩
  exact (model q).stateOp_mem hm (Finsupp.single_mem_supported K 1 List.Forall₂.nil)

/-- The states of a word are finitely many. -/
theorem states_subset (x : List Strand) :
    (model q).states x ⊆ ↑(stateList x).toFinset := fun _ h =>
  List.mem_toFinset.2 (mem_stateList_of_mem q h)

/-- The state sums are finite-dimensional. -/
theorem finite_reach (x : List Strand) : Module.Finite K (reach q x) := by
  have : Finite ((model q).states x) := (Finset.finite_toSet _).subset (states_subset q x)
  have : Module.Finite K (Finsupp.supported K K ((model q).states x)) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  exact Submodule.finiteDimensional_of_le (reach_le q x)

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

omit hq in
/-- The coefficient of a state in a list whose weights there are one monomial. -/
theorem vec_apply_of_filter {l : List (Mono × List Label)} {o : List Label} {m : Mono}
    (h : (l.filter fun r => r.2 = o).map Prod.fst = [m]) : Mono.vec q l o = Mono.eval q m := by
  classical
  have e : Mono.vec (K := K) q l o =
      (((l.filter fun r => r.2 = o).map Prod.fst).map (Mono.eval q)).sum := by
    clear h
    induction l with
    | nil => simp
    | cons r l ih =>
      obtain ⟨n, t⟩ := r
      rw [Mono.vec_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases ht : t = o <;> simp [ht]
  simp [e, h]

omit hq in
/-- A state of a combination of weighted states is listed. -/
theorem exists_of_mem_support_vec {l : List (Mono × List Label)} {o : List Label}
    (h : o ∈ (Mono.vec (K := K) q l).support) : ∃ r ∈ l, r.2 = o := by
  classical
  induction l with
  | nil => simp at h
  | cons r l ih =>
    obtain ⟨n, t⟩ := r
    rw [Mono.vec_cons] at h
    rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
    · exact ⟨_, List.mem_cons_self, (Finset.mem_singleton.1 (Finsupp.support_single_subset h)).symm⟩
    · obtain ⟨r, hr, he⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, he⟩

/-- The operator of a reduction inside a state. -/
theorem stateOp_rule (L : List signature.Layer) (u v : List Strand) (a b c : List Label)
    (ha : a.length = u.length) (hc : c.length = v.length) :
    stateOp (model q).loc (layerProd K (whiskLayers u v L)) (Finsupp.single (a ++ b ++ c) 1) =
      embed K a c (Mono.vec q (evalMono L b)) := by
  have e : (layerProd K (whiskLayers u v L) : signature.Diagram K) =
      whisk K u v (layerProd K L) := by
    simp [layerProd, whiskLayers, whisk_prod, List.map_map, Function.comp_def]
  rw [e, ← stateOp_layerProd, ← embed_single (k := K)]
  exact LinearMap.congr_fun
    (stateOp_whisk_comp_embed (model q).loc u v ha hc (layerProd K L)) (Finsupp.single b 1)

/-- The web of a reduction takes states below the smaller path to states below the larger one. -/
theorem rule_below {r : Rule} (hr : r ∈ rules) {a b c u v : List Label}
    (ha : a.length = u.length) (hb : strands b = strands r.1)
    (h : Below 0 (u ++ r.1 ++ v) (a ++ b ++ c)) {o : Mono × List Label}
    (ho : o ∈ evalMono r.2.2 b) : Below 0 (u ++ r.2.1 ++ v) (a ++ o.2 ++ c) := by
  have hlb : b.length = r.1.length := by simpa using congrArg List.length hb
  obtain ⟨hw, hcone, hl, -⟩ := rules_support r hr b
    (mem_stateList (forall₂_allowed_iff.2 hb)) o ho
  obtain ⟨hl', hw', -⟩ := rules_out r hr
  rw [List.append_assoc, List.append_assoc, below_append _ _ ha.symm,
    below_append _ _ hlb.symm] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [List.append_assoc, List.append_assoc, below_append _ _ ha.symm,
    below_append _ _ (by rw [hl', hl])]
  refine ⟨h₁, ?_, by rwa [hw, ← hw']⟩
  obtain ⟨e, e', he⟩ := List.length_eq_two.1 hl'
  obtain ⟨f, f', hf⟩ := List.length_eq_two.1 hl
  rw [he, hf] at hcone ⊢
  have hd := h₂.inCone
  have hend := h₃.inCone
  have hsum : wt e + wt e' = wsum r.1 := by rw [hw', he]; simp [wsum]
  have hsum' : wt f + wt f' = wsum b := by rw [← hw, hf]; simp [wsum]
  refine ⟨hd, ?_, ?_⟩
  · have := hd.add hcone
    simp only [List.headD_cons] at this
    convert this using 1
    abel
  · show InCone _
    convert hend using 1
    rw [← hsum, ← hsum']
    abel

omit hq in
/-- The states of `reach` have the word of `x`. -/
theorem strands_of_mem_support {x : List Strand} {f : List Label →₀ K} (hf : f ∈ reach q x)
    {τ : List Label} (hτ : τ ∈ f.support) : strands τ = x :=
  forall₂_allowed_iff.1 ((Finsupp.mem_supported K f).1 (reach_le q x hf) hτ)

/-- Webs from the empty word with a given leading path. -/
theorem exists_leading (π : List Label) (hf : Fits 0 π 0) :
    ∃ f ∈ reach q (strands π), f π ≠ 0 ∧ ∀ τ ∈ f.support, Below 0 π τ := by
  classical
  by_cases hπ : π = []
  · subst hπ
    refine ⟨_, mem_reach q (one_mem_cells () _), by simp [stateOp_one], fun τ hτ => ?_⟩
    rw [stateOp_one, LinearMap.id_apply] at hτ
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)]
    exact ⟨by simp, by simp⟩
  obtain ⟨u, v, r, hr, he⟩ := exists_rule hπ hf
  obtain ⟨m₁, hm₁, hv⟩ := fits_append.1 (he ▸ hf)
  obtain ⟨m₀, hu, ho⟩ := fits_append.1 hm₁
  have hf' : Fits 0 (u ++ r.1 ++ v) 0 :=
    fits_append.2 ⟨m₁, fits_append.2 ⟨m₀, hu, rules_fits hr (hu.nonneg le_rfl) ho⟩, hv⟩
  have hwf : (u ++ r.1 ++ v).length < π.length ∨ (u ++ r.1 ++ v).length = π.length ∧
      ((strands (u ++ r.1 ++ v)).count Strand.double < (strands π).count Strand.double ∨
        (strands (u ++ r.1 ++ v)).count Strand.double = (strands π).count Strand.double ∧
          (potential 0 (u ++ r.1 ++ v)).toNat < (potential 0 π).toNat) := by
    have hnn := hf'.potential_nonneg
    have hw' := (rules_out r hr).2.1
    rcases rules_smaller hr (0 + wsum u) with h | ⟨h, h' | ⟨h', h''⟩⟩ <;>
      simp only [he, strands, List.map_append, List.count_append, List.length_append,
        potential_append, wsum_append, hw'] at hnn h ⊢
    · omega
    · simp only [strands] at h'
      omega
    · simp only [strands] at h'
      omega
  obtain ⟨f, hfm, hfπ, hfs⟩ := exists_leading (u ++ r.1 ++ v) hf'
  set P : signature.Diagram K := layerProd K (whiskLayers (strands u) (strands v) r.2.2) with hP
  have hw : signature.IsWeb (strands r.1) (strands r.2.1) r.2.2 :=
    isWeb_of_runWord (runWord_rules r hr)
  have hPm : P ∈ webSpan K (S := signature) (strands (u ++ r.1 ++ v)) (strands π) := by
    have := whisk_mem_cells (a := ()) (strands u) (strands v) (prod_mem_cells (k := K) hw)
    simpa [hP, he, strands, layerProd, whiskLayers, whisk_prod, List.map_map, Function.comp_def,
      List.append_assoc] using this
  refine ⟨stateOp (model q).loc P f, ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hfm
    refine ⟨m * P, mul_mem_cells hm hPm, ?_⟩
    simp [stateOp_mul]
  have hcut : ∀ τ ∈ f.support, ∃ a b c, τ = a ++ b ++ c ∧ a.length = u.length ∧
      c.length = v.length ∧ strands b = strands r.1 ∧ Below 0 (u ++ r.1 ++ v) τ := by
    intro τ hτ
    have hs := strands_of_mem_support q hfm hτ
    simp only [strands, List.map_append] at hs
    obtain ⟨ab, c, rfl, hab, hc⟩ := List.map_eq_append_iff.1 hs
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.1 hab
    exact ⟨a, b, c, rfl, by simpa using congrArg List.length ha,
      by simpa using congrArg List.length hc, hb, hfs _ hτ⟩
  have hP' : ∀ a b c : List Label, a.length = u.length → c.length = v.length →
      stateOp (model q).loc P (Finsupp.single (a ++ b ++ c) 1) =
        embed K a c (Mono.vec q (evalMono r.2.2 b)) := fun a b c ha hc =>
    stateOp_rule q r.2.2 _ _ a b c (by simpa using ha) (by simpa using hc)
  have hsum : stateOp (model q).loc P f =
      f.sum fun τ x => x • stateOp (model q).loc P (Finsupp.single τ 1) := by
    conv_lhs => rw [← f.sum_single]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun τ _ => by rw [← map_smul, Finsupp.smul_single_one]
  have hsupp : ∀ τ ∈ f.support, ∀ σ ∈ (stateOp (model q).loc P (Finsupp.single τ 1)).support,
      ∃ a b c, τ = a ++ b ++ c ∧ a.length = u.length ∧ c.length = v.length ∧
        strands b = strands r.1 ∧ Below 0 (u ++ r.1 ++ v) τ ∧
          ∃ o ∈ evalMono r.2.2 b, σ = a ++ o.2 ++ c := by
    intro τ hτ σ hσ
    obtain ⟨a, b, c, rfl, ha, hc, hb, hB⟩ := hcut τ hτ
    rw [hP' a b c ha hc, embed, Finsupp.lmapDomain_apply] at hσ
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    obtain ⟨o, ho, rfl⟩ := exists_of_mem_support_vec q hσ'
    exact ⟨a, b, c, rfl, ha, hc, hb, hB, o, ho, rfl⟩
  refine ⟨?_, fun σ hσ => ?_⟩
  · obtain ⟨m, hm, hmc⟩ := rules_coeff r hr
    rw [hsum, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (u ++ r.1 ++ v)]
    · rw [Finsupp.smul_apply, smul_eq_mul, hP' u r.1 v rfl rfl, he, embed, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_apply (fun x y h => List.append_cancel_left
          (List.append_cancel_right h)), vec_apply_of_filter q hm]
      refine mul_ne_zero hfπ ?_
      rcases hmc with h | h <;>
        simp [Mono.eval, h, zpow_ne_zero _ q.ne_zero, zpow_ne_zero _ (qInt_two_ne_zero q)]
    · intro τ hτ hne
      by_contra h0
      have hσ : π ∈ (stateOp (model q).loc P (Finsupp.single τ 1)).support :=
        Finsupp.mem_support_iff.2 fun h => h0 (by simp [h])
      obtain ⟨a, b, c, rfl, ha, hc, hb, hB, o, ho, hπo⟩ := hsupp τ hτ π hσ
      have hl2 := (rules_out r hr).1
      obtain ⟨-, -, hlo, hsp⟩ := rules_support r hr b
        (mem_stateList (forall₂_allowed_iff.2 hb)) o ho
      rw [he, List.append_assoc, List.append_assoc] at hπo
      obtain ⟨hua, hrest⟩ := List.append_inj hπo ha.symm
      obtain ⟨hmid, hvc⟩ := List.append_inj hrest (hl2.trans hlo.symm)
      subst hua hvc
      rcases hsp hmid.symm with rfl | hcone
      · exact hne rfl
      · have hlb : b.length = r.1.length := by simpa using congrArg List.length hb
        rw [List.append_assoc, List.append_assoc, below_append _ _ rfl,
          below_append _ _ hlb.symm] at hB
        obtain ⟨-, hB, -⟩ := hB
        rcases hr1 : r.1 with _ | ⟨e, r₁⟩
        · simp only [hr1, List.length_nil] at hlb
          exact hne (by rw [List.length_eq_zero_iff.1 hlb, hr1])
        · obtain ⟨e', b', rfl⟩ := List.exists_cons_of_length_eq_add_one
            (hlb.trans (by rw [hr1]; rfl))
          rw [hr1] at hB hcone
          obtain ⟨-, hB⟩ := hB
          refine hcone ?_
          simpa using hB.inCone
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_smul]
      rfl
  · rw [hsum] at hσ
    obtain ⟨τ, hτ, hσ⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hσ)
    obtain ⟨a, b, c, rfl, ha, -, hb, hB, o, ho, rfl⟩ :=
      hsupp τ hτ σ (Finsupp.support_smul hσ)
    rw [he]
    exact rule_below hr ha hb hB ho
termination_by (π.length, (strands π).count Strand.double, (potential 0 π).toNat)
decreasing_by
  rcases hwf with h | ⟨h, h' | ⟨h', h''⟩⟩
  · exact Prod.Lex.left _ _ h
  · exact h ▸ Prod.Lex.right _ (Prod.Lex.left _ _ h')
  · exact h ▸ Prod.Lex.right _ (h' ▸ Prod.Lex.right _ h'')

/-- The leading webs are linearly independent already by their coefficients at the paths. -/
theorem exists_linearIndependent {x : List Strand} (P : Finset (List Label))
    (hP : ∀ π ∈ P, Fits 0 π 0 ∧ strands π = x) :
    ∃ f : P → reach q x, LinearIndependent K fun π (τ : P) => (f π : List Label →₀ K) τ := by
  classical
  choose f hf hfπ hfs using fun π : P => exists_leading q π.1 (hP π.1 π.2).1
  refine ⟨fun π => ⟨f π, (hP π.1 π.2).2 ▸ hf π⟩, Fintype.linearIndependent_iff.2 fun c hc i => ?_⟩
  by_contra hi
  obtain ⟨π, hπ, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => c j ≠ 0)
    (fun j => potential 0 j.1) ⟨i, by simpa using hi⟩
  have h0 := congrFun hc π
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single π] at h0
  · exact (Finset.mem_filter.1 hπ).2 ((mul_eq_zero.1 h0).resolve_right (hfπ π))
  · intro j _ hj
    by_contra hne
    have hcj : c j ≠ 0 := fun h => hne (by simp [h])
    have hb := hfs j π.1 (Finsupp.mem_support_iff.2 fun h => hne (by simp [h]))
    have hlt := hb.potential_lt (w := 0)
    rw [zero_add] at hlt
    have hle := hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj⟩)
    rcases eq_or_ne j.1 [] with hj0 | hj0
    · have := hb.length_eq
      rw [hj0] at this
      exact hj (Subtype.ext (hj0.trans (List.length_eq_zero_iff.1 this.symm).symm))
    · exact hj (Subtype.ext (hlt.2 (le_antisymm hlt.1 hle) hj0 rfl))
  · simp

/-- There are no more paths to zero than dimensions of state sums. -/
theorem card_le_finrank_reach {x : List Strand} (P : Finset (List Label))
    (hP : ∀ π ∈ P, Fits 0 π 0 ∧ strands π = x) :
    P.card ≤ Module.finrank K (reach q x) := by
  have := finite_reach q x
  obtain ⟨f, hf⟩ := exists_linearIndependent q P hP
  simpa using (LinearIndependent.of_comp (LinearMap.pi fun τ : P =>
    Finsupp.lapply τ.1 ∘ₗ (reach q x).subtype) hf).fintype_card_le_finrank

end

end Skein.B2
