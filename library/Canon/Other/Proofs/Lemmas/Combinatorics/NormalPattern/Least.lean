import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Good
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Split
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A least essential pattern

Among the essential patterns one is least: it has least weight and then the most uneven counts.
Removing a pair of neighbours keeps a pattern essential, so a least one is reduced; of two
complementary parts of a least one, one has oddly many points on a meridian, hence on all, so it is
everything and a least pattern is connected.

## Main results

* `Canon.TetraComplex.Pattern.exists_isLeast`: a least essential pattern exists.
* `Canon.TetraComplex.Pattern.IsLeast.isReduced`, `Canon.TetraComplex.Pattern.IsLeast.isConnected`.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {M U : Finset (Finset (Finset V))}

/-- The points on a set of edges are counted edge by edge. -/
theorem countOn_eq_sum_count (P : K.Pattern) (m : Finset (Finset V)) :
    P.countOn m = ∑ e ∈ m, P.count e := by
  refine (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := m)
    fun x hx => (Finset.mem_filter.1 hx).2).trans ?_
  refine Finset.sum_congr rfl fun e he => congrArg Finset.card ?_
  rw [Finset.filter_filter]
  exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩

/-- A part of an acyclic pattern is acyclic. -/
theorem IsAcyclic.ofClosed (hP : P.IsAcyclic) {S : Finset (Finset V × ℤ)} {hS : S ⊆ P.pts}
    {h : ∀ F x, P.IsIncidence F x → x ∈ S → P.partner F x ∈ S} :
    (P.ofClosed S hS h).IsAcyclic := by
  let r : (Finset V → Finset V × ℤ → ZMod 2) →ₗ[ZMod 2] (Finset V → Finset V × ℤ → ZMod 2) :=
    { toFun := fun c F x => if x ∈ S then c F x else 0
      map_add' := fun c d => by ext F x; by_cases hx : x ∈ S <;> simp [hx]
      map_smul' := fun a c => by ext F x; by_cases hx : x ∈ S <;> simp [hx] }
  have hiff : ∀ {F x}, (P.ofClosed S hS h).IsIncidence F x ↔ P.IsIncidence F x ∧ x ∈ S :=
    fun {F x} => ⟨fun hi => ⟨⟨hi.1, hS hi.2.1, hi.2.2⟩, hi.2.1⟩, fun hi => ⟨hi.1.1, hi.2, hi.1.2.2⟩⟩
  intro z hz
  have hzP : z ∈ P.cycles := by
    refine ⟨⟨fun F x hn => hz.1.1 F x fun hi => hn (hiff.1 hi).1, fun F x hi => ?_⟩, hz.2⟩
    by_cases hx : x ∈ S
    · exact hz.1.2 F x (hiff.2 ⟨hi, hx⟩)
    · rw [hz.1.1 F x fun hi' => hx hi'.2.1, hz.1.1 F (P.partner F x) fun hi' => hx ?_]
      simpa [hi.partner_partner] using h F _ hi.partner hi'.2.1
  have hr : P.boundaries ≤ (P.ofClosed S hS h).boundaries.comap r := by
    refine iSup₂_le fun s hs c hc => ?_
    refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs
      ⟨⟨⟨fun F x hn => ?_, fun F x hi => ?_⟩, LinearMap.mem_ker.2 (funext fun x => ?_)⟩,
        fun F x hn => ?_⟩)
    · show (if x ∈ S then c F x else 0) = 0
      split_ifs with hx
      · exact hc.1.1.1 F x fun hi => hn (hiff.2 ⟨hi, hx⟩)
      · rfl
    · show (if P.partner F x ∈ S then c F (P.partner F x) else 0) = if x ∈ S then c F x else 0
      obtain ⟨hi, hx⟩ := hiff.1 hi
      rw [if_pos hx, if_pos (h F x hi hx), hc.1.1.2 F x hi]
    · show ∑ F ∈ K.trianglesAt x.1, (if x ∈ S then c F x else 0) = 0
      split_ifs with hx
      · exact congrFun (LinearMap.mem_ker.1 hc.1.2) x
      · exact Finset.sum_const_zero
    · show (if x ∈ S then c F x else 0) = 0
      simp [hc.2 F x hn]
  have hfix : r z = z := funext fun F => funext fun x => by
    show (if x ∈ S then z F x else 0) = z F x
    split_ifs with hx
    · rfl
    · exact (hz.1.1 F x fun hi => hx hi.2.1).symm
  exact hfix ▸ Submodule.mem_comap.1 (hr (hP hzP))

/-- If an essential pattern exists then a least one exists. -/
theorem exists_isLeast (h : ∃ P : K.Pattern, P.IsEssential M U) :
    ∃ P : K.Pattern, P.IsLeast M U := by
  classical
  obtain ⟨P₀, hP₀⟩ := h
  have hw : ∃ n, ∃ Q : K.Pattern, Q.IsEssential M U ∧ Q.weight = n := ⟨_, P₀, hP₀, rfl⟩
  let p : ℕ → Prop := fun n => ∃ Q : K.Pattern, Q.IsEssential M U ∧ Q.weight = Nat.find hw ∧
    ∑ e ∈ K.edges, Q.count e ^ 2 = n
  have hle : ∀ {n}, p n → n ≤ Nat.find hw ^ 2 := by
    rintro n ⟨Q, -, hQ, rfl⟩
    rw [← hQ, weight, sq Q.pts.card]
    conv_rhs => rw [card_pts_eq_sum_count, Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => (sq (Q.count e)).le.trans
      (Nat.mul_le_mul le_rfl ((Finset.card_filter_le _ _).trans (card_pts_eq_sum_count Q).le))
  obtain ⟨Q₀, hQ₀, hQw⟩ := Nat.find_spec hw
  obtain ⟨P, hP, hPw, hPs⟩ : p (Nat.findGreatest p (Nat.find hw ^ 2)) :=
    Nat.findGreatest_spec (hle ⟨Q₀, hQ₀, hQw, rfl⟩) ⟨Q₀, hQ₀, hQw, rfl⟩
  refine ⟨P, hP, fun Q hQ => ⟨hPw.le.trans (Nat.find_min' hw ⟨Q, hQ, rfl⟩), fun he => ?_⟩⟩
  rw [hPs]
  have hQp : p (∑ e ∈ K.edges, Q.count e ^ 2) := ⟨Q, hQ, he.trans hPw, rfl⟩
  exact Nat.le_findGreatest (hle hQp) hQp

/-- An essential pattern has a point on each meridian. -/
theorem IsEssential.exists_mem (h : P.IsEssential M U) {μ : Finset (Finset V)} (hμ : μ ∈ M) :
    ∃ x ∈ P.pts, x.1 ∈ μ := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (n := P.countOn μ) fun e => by
    simpa [e] using h.odd μ hμ)
  exact ⟨x, Finset.mem_filter.1 hx⟩

/-- An essential pattern has a point in a triangle on the boundary. -/
theorem IsEssential.exists_boundary_incidence (hM : K.HasEqualParity M) (hne : M.Nonempty)
    (h : P.IsEssential M U) : ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1 := by
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨x, hxp, hxμ⟩ := h.exists_mem hμ
  obtain ⟨F, hF, hone⟩ := hM.isBoundaryEdge μ hμ x.1 hxμ
  exact ⟨F, x, isIncidence_of_mem_trianglesAt hxp hF, hone⟩

/-- A least essential pattern is reduced. -/
theorem IsLeast.isReduced (hK : K.IsPseudoManifold) (h : P.IsLeast M U) : P.IsReduced := by
  by_contra hred
  obtain ⟨Q, -, hQa, -, hlt, hcount⟩ := exists_isReduced hK h.1.isAcyclic
  refine absurd (h.2 Q ⟨hQa, fun μ hμ => ?_, fun μ hμ hU => ?_⟩).1 (hlt hred).not_ge
  · obtain ⟨k, hk⟩ := hcount μ
    have := h.1.odd μ hμ
    rwa [← hk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at this
  · obtain ⟨k, hk⟩ := hcount μ
    have := h.1.single μ hμ hU
    omega

/-- A closed part of a pattern has evenly many points on every rim. -/
theorem sum_count_ofClosed {S : Finset (Finset V × ℤ)} (hS : S ⊆ P.pts)
    (hcl : ∀ F x, P.IsIncidence F x → x ∈ S → P.partner F x ∈ S) {F : Finset V}
    (hF : F ∈ K.triangles) :
    ∑ e ∈ F.powersetCard 2, ((P.ofClosed S hS hcl).count e : ZMod 2) = 0 := by
  rw [← Nat.cast_sum]
  have hc : ∑ e ∈ F.powersetCard 2, (P.ofClosed S hS hcl).count e = {x ∈ S | x.1 ⊆ F}.card := by
    rw [← countOn_eq_sum_count]
    exact congrArg Finset.card (Finset.filter_congr fun x hx => by
      simp [Finset.mem_powersetCard, P.card_fst (hS hx)])
  rw [hc, Finset.cast_card]
  refine Finset.sum_involution (fun x _ => P.partner F x) (fun _ _ => rfl) ?_ ?_ ?_
  · intro x hx _ e
    obtain ⟨hx, hxF⟩ := Finset.mem_filter.1 hx
    exact IsIncidence.partner_ne (P := P) ⟨hF, hS hx, hxF⟩ e
  · intro x hx
    obtain ⟨hx, hxF⟩ := Finset.mem_filter.1 hx
    have hi : P.IsIncidence F x := ⟨hF, hS hx, hxF⟩
    exact Finset.mem_filter.2 ⟨hcl F x hi hx, hi.partner.2.2⟩
  · intro x hx
    obtain ⟨hx, hxF⟩ := Finset.mem_filter.1 hx
    exact IsIncidence.partner_partner (P := P) ⟨hF, hS hx, hxF⟩

/-- A least essential pattern is connected. -/
theorem IsLeast.isConnected (hM : K.HasEqualParity M) (hne : M.Nonempty) (h : P.IsLeast M U) :
    P.IsConnected := by
  classical
  obtain ⟨⟨hPa, hodd, hone⟩, hmin⟩ := h
  obtain ⟨μ₀, hμ₀⟩ := hne
  obtain ⟨z₀, hz₀, -⟩ := IsEssential.exists_mem ⟨hPa, hodd, hone⟩ hμ₀
  refine ⟨⟨z₀, hz₀⟩, fun f hf => ?_⟩
  let S (a : ZMod 2) := {z ∈ P.pts | f z = a}
  have hcl : ∀ a F x, P.IsIncidence F x → x ∈ S a → P.partner F x ∈ S a := fun a F x hi hx =>
    Finset.mem_filter.2 ⟨hi.partner.2.1, (hf F x hi).trans (Finset.mem_filter.1 hx).2⟩
  let Q (a : ZMod 2) := P.ofClosed (S a) (Finset.filter_subset _ _) (hcl a)
  -- of the two parts one is odd on the first meridian, hence on all, so it is everything
  obtain ⟨a, ha⟩ : ∃ a, ((Q a).countOn μ₀ : ZMod 2) = 1 := by
    have hs : (Q 0).countOn μ₀ + (Q 1).countOn μ₀ = P.countOn μ₀ := by
      show ({z ∈ S 0 | z.1 ∈ μ₀}).card + ({z ∈ S 1 | z.1 ∈ μ₀}).card = _
      rw [countOn, ← Finset.card_filter_add_card_filter_not
        (s := {z ∈ P.pts | z.1 ∈ μ₀}) (fun z => f z = 0)]
      congr 1 <;> refine congrArg Finset.card (Finset.ext fun z => ?_)
      · simp only [S, Finset.mem_filter]
        tauto
      · simp only [S, Finset.mem_filter, (by decide : ∀ b : ZMod 2, b = 1 ↔ ¬ b = 0)]
        tauto
    have h₁ := hodd μ₀ hμ₀
    rw [← hs, Nat.cast_add] at h₁
    exact ((by decide : ∀ a b : ZMod 2, a + b = 1 → a = 1 ∨ b = 1) _ _ h₁).elim
      (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have hQodd : ∀ μ ∈ M, ((Q a).countOn μ : ZMod 2) = 1 := fun μ hμ => by
    have e := hM.sum_eq (fun e => ((Q a).count e : ZMod 2))
      (fun F hF => sum_count_ofClosed (Finset.filter_subset _ _) (hcl a) hF) μ hμ μ₀ hμ₀
    rwa [← Nat.cast_sum, ← Nat.cast_sum, ← countOn_eq_sum_count, ← countOn_eq_sum_count, ha] at e
  have hQone : ∀ μ ∈ M, μ ∈ U → (Q a).countOn μ = 1 := fun μ hμ hU => by
    refine le_antisymm (hone μ hμ hU ▸ Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _))) (Nat.pos_of_ne_zero fun e => ?_)
    simpa [e] using hQodd μ hμ
  have hfull : S a = P.pts := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (hmin (Q a) ⟨hPa.ofClosed, hQodd, hQone⟩).1
  intro x hx y hy
  rw [← hfull] at hx hy
  exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm

end Canon.TetraComplex.Pattern
