/-
The parameters of the flags of a configuration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeFrame
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ChangeFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parameters of flags

The parameters at the free coordinates of the kernel sets describe every family of subspaces
that satisfies the containments of the nodes and has echelon frames on the kernel sets, and they
are determined by it.  Every family of subspaces of the right dimensions that satisfies the
containments has such frames with coefficients of norm at most `1` at some choices: at every node
one chooses the coordinate where the equation of the node is the largest.

* `HodgeRiemann.Configuration.frame_congr`, `HodgeRiemann.Configuration.param_eq_of_space_eq`
* `HodgeRiemann.Configuration.space_eq_of_flag`: existence of the parameters.
* `HodgeRiemann.Configuration.exists_bounded_pick`: the choices with small parameters.
* `HodgeRiemann.Configuration.contDiff_frame`: the frames depend smoothly on the parameters.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}
  {pick pick' : Fin c.numNodes → X} {z z' : Fin c.numNodes → X → ℂ}

variable (c) in
/-- The subspace of an optional node in a family, the whole block for `none`. -/
def optSpace (S : Fin c.numNodes → Submodule ℂ (X → ℂ)) (v : V) :
    Option (Fin c.numNodes) → Submodule ℂ (X → ℂ)
  | none => echelonSpace (c.blockSet v) fun a => Pi.single a 1
  | some s => S s

variable (c) in
/-- The subspace of an optional node in a family, zero for `none`. -/
def optLowSpace (S : Fin c.numNodes → Submodule ℂ (X → ℂ)) :
    Option (Fin c.numNodes) → Submodule ℂ (X → ℂ)
  | none => ⊥
  | some s => S s

variable (c) in
/-- The family of the spaces of the nodes at choices and parameters. -/
def nodeSpace (pick : Fin c.numNodes → X) (z : Fin c.numNodes → X → ℂ) (r : Fin c.numNodes) :
    Submodule ℂ (X → ℂ) :=
  c.space pick z (c.nodeBlock r) (some r)

theorem optSpace_nodeSpace (v : V) (o : Option (Fin c.numNodes)) :
    c.optSpace (c.nodeSpace pick z) v o = c.space pick z v o := by
  cases o <;> rfl

theorem optLowSpace_nodeSpace (o : Option (Fin c.numNodes)) :
    c.optLowSpace (c.nodeSpace pick z) o = c.lowSpace pick z o := by
  cases o with
  | none => exact lowSpace_none.symm
  | some s => rfl

/-- The frame of a node depends on the free parameters of the nodes up to it. -/
theorem frame_congr (hz : ∀ s, ∀ a ∈ c.kernel pick s \ c.lowSet pick (c.low s), z s a = z' s a) :
    ∀ r, ∀ a ∈ c.kernel pick r, c.IsPick pick → c.IsValid →
      c.frame pick z r a = c.frame pick z' r a := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro a ha hpick h
    have hup : ∀ x ∈ c.upSet pick (c.nodeBlock r) (c.up r),
        c.optFrame pick z (c.up r) x = c.optFrame pick z' (c.up r) x := fun x hx => by
      rcases hu : c.up r with _ | s
      · rfl
      · exact ih s (c.up_lt r s hu) x (by simpa [upSet, hu] using hx) hpick h
    have hlow : ∀ x ∈ c.lowSet pick (c.low r),
        c.optFrame pick z (c.low r) x = c.optFrame pick z' (c.low r) x := fun x hx => by
      rcases hl : c.low r with _ | s
      · rfl
      · exact ih s (c.low_lt r s hl) x (by simpa [lowSet, hl] using hx) hpick h
    have ha' := Finset.mem_of_mem_erase (kernel_eq c pick r ▸ ha)
    rw [frame_eq, frame_eq, hup a ha', hup _ (Finset.mem_sdiff.1 (hpick r)).1]
    congr 2
    by_cases hl : a ∈ c.lowSet pick (c.low r)
    · rw [coefficient, coefficient, if_pos hl, if_pos hl, hlow a hl]
      exact congrArg _ (Finset.sum_congr rfl fun x hx => by rw [hz r x hx])
    · rw [coefficient_of_notMem hl, coefficient_of_notMem hl]
      exact hz r a (Finset.mem_sdiff.2 ⟨ha, hl⟩)

/-- The spaces of the nodes determine the frames. -/
theorem frame_eq_of_space_eq (hpick : c.IsPick pick) {r : Fin c.numNodes}
    (h : c.nodeSpace pick z r = c.nodeSpace pick z' r) {a : X} (ha : a ∈ c.kernel pick r) :
    c.frame pick z r a = c.frame pick z' r a := by
  refine IsEchelon.eq_of_mem (K := c.kernel pick r) ((isEchelon_frame hpick r).mem ha) ?_
    fun x hx => by rw [isEchelon_frame hpick r a ha x hx, isEchelon_frame hpick r a ha x hx]
  change _ ∈ c.nodeSpace pick z r
  rw [h]
  exact (isEchelon_frame hpick r).mem ha

/-- A free parameter is the coordinate of its frame vector at the chosen coordinate. -/
theorem frame_apply_pick (hpick : c.IsPick pick) {r : Fin c.numNodes} {a : X}
    (ha : a ∈ c.kernel pick r) :
    c.frame pick z r a (pick r) = c.coefficient pick z r a := by
  have hu := isEchelon_upSet (z := z) hpick (c.nodeBlock r) (c.up r)
  rw [kernel_eq, Finset.mem_erase] at ha
  have hb := (Finset.mem_sdiff.1 (hpick r)).1
  simp [frame_eq, hu a ha.2 _ hb, hu _ hb _ hb, Pi.single_eq_of_ne (Ne.symm ha.1)]

/-- The spaces of the nodes determine the free parameters. -/
theorem param_eq_of_space_eq (hpick : c.IsPick pick) {r : Fin c.numNodes}
    (h : c.nodeSpace pick z r = c.nodeSpace pick z' r) {a : X}
    (ha : a ∈ c.kernel pick r \ c.lowSet pick (c.low r)) : z r a = z' r a := by
  have hb := congrFun (frame_eq_of_space_eq hpick h (Finset.mem_sdiff.1 ha).1) (pick r)
  rwa [frame_apply_pick hpick (Finset.mem_sdiff.1 ha).1,
    frame_apply_pick hpick (Finset.mem_sdiff.1 ha).1,
    coefficient_of_notMem (Finset.mem_sdiff.1 ha).2,
    coefficient_of_notMem (Finset.mem_sdiff.1 ha).2] at hb

/-- A family of subspaces with the containments of the nodes and echelon frames on the kernel
sets is given by the coordinates of the frames at the chosen coordinates. -/
theorem space_eq_of_flag (h : c.IsValid) (hpick : c.IsPick pick)
    {S : Fin c.numNodes → Submodule ℂ (X → ℂ)}
    (hup : ∀ r, S r ≤ c.optSpace S (c.nodeBlock r) (c.up r))
    (hlow : ∀ r, c.optLowSpace S (c.low r) ≤ S r) {e : Fin c.numNodes → X → X → ℂ}
    (he : ∀ r, IsEchelon (c.kernel pick r) (e r))
    (heS : ∀ r, echelonSpace (c.kernel pick r) (e r) = S r) :
    c.nodeSpace pick (fun r a => e r a (pick r)) = S := by
  funext r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    refine space_eq_of_hyperplane h hpick ?_ ?_ (he r) (heS r) fun _ _ => rfl
    · rw [← optSpace_nodeSpace]
      rcases hu : c.up r with _ | s
      · have h1 := hup r
        rw [hu] at h1
        exact h1
      · simpa [hu, optSpace, ih s (c.up_lt r s hu)] using hup r
    · rw [← optLowSpace_nodeSpace]
      rcases hl : c.low r with _ | s
      · simp [optLowSpace]
      · simpa [hl, optLowSpace, ih s (c.low_lt r s hl)] using hlow r

/-- A linear condition on a space contained in the coordinate space of `K` with one dimension
less has an echelon frame with coefficients of norm at most `1` off a set on which it is not
identically zero. -/
theorem exists_hyperplane_frame {K L : Finset X} {g l : X → X → ℂ}
    {T : Submodule ℂ (X → ℂ)} (hg : IsEchelon K g) (hl : IsEchelon L l)
    (hlT : ∀ a ∈ L, l a ∈ T) (hT : T ≤ echelonSpace K g)
    (hdim : Module.finrank ℂ T + 1 = K.card) :
    ∃ b ∈ K \ L, ∃ e : X → X → ℂ, IsEchelon (K.erase b) e ∧ echelonSpace (K.erase b) e = T ∧
      ∀ a ∈ K.erase b \ L, ‖e a b‖ ≤ 1 := by
  classical
  let π : (X → ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.funLeft ℂ ℂ Subtype.val
  have hlt : T.map π < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 := Submodule.finrank_map_le π T
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_coe] at h1
    omega
  obtain ⟨φ, hφ0, hφT⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  set co : X → ℂ := fun a => if ha : a ∈ K then φ (Pi.single ⟨a, ha⟩ 1) else 0 with hco
  have hsum : ∀ y ∈ T, ∑ a ∈ K, y a * co a = 0 := fun y hy => by
    have h1 : φ (π y) = 0 := LinearMap.mem_ker.1 (hφT ⟨y, hy, rfl⟩)
    rw [pi_eq_sum_univ' (π y), map_sum] at h1
    refine Eq.trans ?_ h1
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hco, dif_pos a.2, map_smul, smul_eq_mul]
    congr 2
  have hne : ∃ a ∈ K \ L, co a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hφ0 (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_)
    have ha : co a = 0 := by
      by_cases hal : (a : X) ∈ L
      · have h1 := hsum _ (hlT a hal)
        rw [Finset.sum_eq_single (a : X)] at h1
        · rwa [hl a hal a hal, Pi.single_eq_same, one_mul] at h1
        · intro x hx hxa
          by_cases hxl : x ∈ L
          · rw [hl a hal x hxl, Pi.single_eq_of_ne hxa, zero_mul]
          · rw [hcon x (Finset.mem_sdiff.2 ⟨hx, hxl⟩), mul_zero]
        · exact fun h => absurd a.2 h
      · exact hcon a (Finset.mem_sdiff.2 ⟨a.2, hal⟩)
    change φ (Pi.single a 1) = 0
    simpa [hco] using ha
  obtain ⟨a₀, ha₀, ha₀0⟩ := hne
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (K \ L) (fun a => ‖co a‖) ⟨a₀, ha₀⟩
  have hb0 : co b ≠ 0 := fun h0 => ha₀0 (norm_le_zero_iff.1 (by simpa [h0] using hmax a₀ ha₀))
  have hbK := (Finset.mem_sdiff.1 hb).1
  set γ : X → ℂ := fun a => -(co a / co b) with hγ
  have hech := hg.hyperplane hbK γ
  refine ⟨b, hb, _, hech, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm, fun a ha => ?_⟩
  · intro y hy
    refine (hg.mem_hyperplane_iff hbK γ).2 ⟨hT hy, ?_⟩
    have h1 := hsum y hy
    rw [← Finset.add_sum_erase K _ hbK] at h1
    have h2 : ∑ a ∈ K.erase b, γ a * y a = -(∑ a ∈ K.erase b, y a * co a) / co b := by
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hγ]
      ring
    rw [h2, eq_neg_of_add_eq_zero_right h1, neg_neg, mul_div_cancel_right₀ _ hb0]
  · have hc := Finset.card_erase_add_one hbK
    rw [hech.finrank_echelonSpace]
    omega
  · obtain ⟨haK, haL⟩ := Finset.mem_sdiff.1 ha
    obtain ⟨hab, haK'⟩ := Finset.mem_erase.1 haK
    have heb : (g a + γ a • g b) b = γ a := by
      simp [hg a haK' b hbK, hg b hbK b hbK, Pi.single_eq_of_ne (Ne.symm hab)]
    rw [heb, hγ, norm_neg, norm_div, div_le_one (norm_pos_iff.2 hb0)]
    exact hmax a (Finset.mem_sdiff.2 ⟨haK', haL⟩)

/-- Choices at which a family of subspaces has parameters of norm at most `1`. -/
theorem exists_bounded_pick (h : c.IsValid) (hpick : c.IsPick pick)
    {S : Fin c.numNodes → Submodule ℂ (X → ℂ)}
    (hup : ∀ r, S r ≤ c.optSpace S (c.nodeBlock r) (c.up r))
    (hlow : ∀ r, c.optLowSpace S (c.low r) ≤ S r)
    (hdim : ∀ r, Module.finrank ℂ (S r) + c.codim r = (c.blockSet (c.nodeBlock r)).card) :
    ∃ σ, c.IsPick σ ∧ ∃ e : Fin c.numNodes → X → X → ℂ, ∀ r,
      IsEchelon (c.kernel σ r) (e r) ∧ echelonSpace (c.kernel σ r) (e r) = S r ∧
        ∀ a ∈ c.kernel σ r \ c.lowSet σ (c.low r), ‖e r a (σ r)‖ ≤ 1 := by
  classical
  suffices hn : ∀ n : ℕ, ∃ σ, c.IsPick σ ∧ ∀ r : Fin c.numNodes, (r : ℕ) < n →
      ∃ e : X → X → ℂ, IsEchelon (c.kernel σ r) e ∧ echelonSpace (c.kernel σ r) e = S r ∧
        ∀ a ∈ c.kernel σ r \ c.lowSet σ (c.low r), ‖e a (σ r)‖ ≤ 1 by
    obtain ⟨σ, hσ, he⟩ := hn c.numNodes
    choose e he' using fun r => he r r.2
    exact ⟨σ, hσ, e, he'⟩
  intro n
  induction n with
  | zero => exact ⟨pick, hpick, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, hσ, he⟩ := ih
    by_cases hn : n < c.numNodes
    swap
    · exact ⟨σ, hσ, fun r _ => he r (by have := r.2; omega)⟩
    set r : Fin c.numNodes := ⟨n, hn⟩ with hr
    have hupf : ∃ g : X → X → ℂ, IsEchelon (c.upSet σ (c.nodeBlock r) (c.up r)) g ∧
        echelonSpace (c.upSet σ (c.nodeBlock r) (c.up r)) g =
          c.optSpace S (c.nodeBlock r) (c.up r) := by
      rcases hu : c.up r with _ | s
      · exact ⟨_, isEchelon_single _, rfl⟩
      · obtain ⟨e, h1, h2, -⟩ := he s (c.up_lt r s hu)
        exact ⟨e, h1, h2⟩
    have hlowf : ∃ l : X → X → ℂ, IsEchelon (c.lowSet σ (c.low r)) l ∧
        ∀ a ∈ c.lowSet σ (c.low r), l a ∈ S r := by
      rcases hl : c.low r with _ | s
      · exact ⟨fun _ => 0, fun a ha => absurd ha (Finset.notMem_empty a),
          fun a ha => absurd ha (Finset.notMem_empty a)⟩
      · obtain ⟨e, h1, h2, -⟩ := he s (c.low_lt r s hl)
        refine ⟨e, h1, fun a ha => hlow r ?_⟩
        rw [hl]
        change e a ∈ S s
        exact h2 ▸ h1.mem ha
    obtain ⟨g, hg, hgS⟩ := hupf
    obtain ⟨l, hl, hlS⟩ := hlowf
    have hcard : Module.finrank ℂ (S r) + 1 = (c.upSet σ (c.nodeBlock r) (c.up r)).card := by
      have h1 := h.card_kernel σ r hσ
      have h2 := hdim r
      rw [kernel_eq] at h1
      rw [← Finset.card_erase_add_one (Finset.mem_sdiff.1 (hσ r)).1]
      omega
    obtain ⟨b, hb, e, he1, he2, he3⟩ := exists_hyperplane_frame hg hl hlS (hgS ▸ hup r) hcard
    have hne : ∀ t : Fin c.numNodes, (t : ℕ) < n → Function.update σ r b t = σ t := fun t ht =>
      Function.update_of_ne (by intro e; rw [e] at ht; exact lt_irrefl _ ht) _ _
    have hbelow : c.IsPickBelow (n + 1) (Function.update σ r b) := by
      intro t ht
      have hlt : ∀ s : Fin c.numNodes, (s : ℕ) < t → Function.update σ r b s = σ s :=
        fun s hs => hne s (by omega)
      have hupc : c.upSet (Function.update σ r b) (c.nodeBlock t) (c.up t) =
          c.upSet σ (c.nodeBlock t) (c.up t) := by
        rcases hu : c.up t with _ | s
        · rfl
        · exact kernel_congr c s fun q hq => hlt q (lt_of_le_of_lt
            (Fin.le_def.1 hq) (c.up_lt t s hu))
      have hlowc : c.lowSet (Function.update σ r b) (c.low t) = c.lowSet σ (c.low t) :=
        lowSet_congr c fun s hs q hq => hlt q (lt_of_le_of_lt (Fin.le_def.1 hq) (c.low_lt t s hs))
      rw [hupc, hlowc]
      by_cases htr : t = r
      · subst htr; rw [Function.update_self]; exact hb
      · rw [Function.update_of_ne htr]; exact hσ t
    obtain ⟨σ', hagree, hσ'⟩ := h.exists_extension hσ hbelow
    have hold : ∀ t : Fin c.numNodes, (t : ℕ) < n → σ' t = σ t := fun t ht =>
      (hagree t (by omega)).trans (hne t ht)
    have hker : ∀ t : Fin c.numNodes, (t : ℕ) < n → c.kernel σ' t = c.kernel σ t :=
      fun t ht => kernel_congr c t fun q hq => hold q (lt_of_le_of_lt (Fin.le_def.1 hq) ht)
    have hlo : ∀ t : Fin c.numNodes, (t : ℕ) ≤ n →
        c.lowSet σ' (c.low t) = c.lowSet σ (c.low t) := fun t ht =>
      lowSet_congr c fun s hs q hq => hold q
        (lt_of_le_of_lt (Fin.le_def.1 hq) (lt_of_lt_of_le (c.low_lt t s hs) ht))
    refine ⟨σ', hσ', fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | ht'
    · rw [hker t ht', hlo t ht'.le, hold t ht']
      exact he t ht'
    · obtain rfl : t = r := Fin.ext ht'
      have hbr : σ' r = b := (hagree r (by simp [hr])).trans (Function.update_self _ _ _)
      have hK : c.kernel σ' r = (c.upSet σ (c.nodeBlock r) (c.up r)).erase b := by
        rw [kernel_eq, hbr]
        rcases hu : c.up r with _ | s
        · rfl
        · exact congrArg (Finset.erase · b) (hker s (c.up_lt r s hu))
      rw [hK, hlo r le_rfl, hbr]
      exact ⟨e, he1, he2, he3⟩

/-- The frames depend smoothly on the parameters. -/
theorem contDiff_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : E → Fin c.numNodes → X → ℂ} (hw : ∀ r a, ContDiff ℂ ∞ fun u => w u r a) :
    ∀ r a x, ContDiff ℂ ∞ fun u => c.frame pick (w u) r a x := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    intro a x
    have hu : ∀ a x, ContDiff ℂ ∞ fun u => c.optFrame pick (w u) (c.up r) a x := fun a x => by
      rcases h : c.up r with _ | s
      · exact contDiff_const
      · exact ih s (c.up_lt r s h) a x
    have hl : ∀ a x, ContDiff ℂ ∞ fun u => c.optFrame pick (w u) (c.low r) a x := fun a x => by
      rcases h : c.low r with _ | s
      · exact contDiff_const
      · exact ih s (c.low_lt r s h) a x
    have hγ : ContDiff ℂ ∞ fun u => c.coefficient pick (w u) r a := by
      by_cases h : a ∈ c.lowSet pick (c.low r)
      · simp only [coefficient, if_pos h]
        exact (hl a _).sub (ContDiff.sum fun y _ => (hl a y).mul (hw r y))
      · simp only [coefficient, if_neg h]
        exact hw r a
    simp only [frame_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (hu a x).add (hγ.mul (hu _ x))

end HodgeRiemann.Configuration
