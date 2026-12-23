import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Delete
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Removing a removable pair keeps a pattern acyclic

A cycle of the new pattern lifts to the old one, is a sum of cycles on single tetrahedra there,
and each of these may be pushed forward, since its values at the two removed points agree.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {a b : Finset V × ℤ}

open Classical in
/-- The lift of a chain of the smaller pattern: at a removed point its value is the one at the
other end of the arc there, and it vanishes on an arc joining the removed points. -/
noncomputable def lift (P : K.Pattern) (a b : Finset V × ℤ)
    (z : Finset V → Finset V × ℤ → ZMod 2) (F : Finset V) (x : Finset V × ℤ) : ZMod 2 :=
  if P.IsIncidence F x then
    (if x = a ∨ x = b then (if P.partner F a = b then 0 else z F (P.partner F x)) else z F x)
  else 0

open Classical in
/-- The restriction of a chain to the remaining incidences. -/
noncomputable def restrict (P : K.Pattern) :
    (Finset V → Finset V × ℤ → ZMod 2) →ₗ[ZMod 2] (Finset V → Finset V × ℤ → ZMod 2) where
  toFun c F x := if P.IsIncidence F x then c F x else 0
  map_add' c d := by ext F x; by_cases h : P.IsIncidence F x <;> simp [h]
  map_smul' r c := by ext F x; by_cases h : P.IsIncidence F x <;> simp [h]

/-- The incidences that remain when a pair is removed. -/
theorem isIncidence_deletePair (h : P.IsAdjacent a b) {F : Finset V} {x : Finset V × ℤ} :
    (deletePair h).IsIncidence F x ↔ P.IsIncidence F x ∧ x ≠ a ∧ x ≠ b := by
  simp only [IsIncidence, deletePair, Finset.mem_erase]
  tauto

/-- The boundary of a chain at a point that is not in the pattern vanishes. -/
theorem boundary_eq_zero_of_notMem {c : Finset V → Finset V × ℤ → ZMod 2} (hc : c ∈ P.chains)
    {x : Finset V × ℤ} (hx : x ∉ P.pts) : boundary (K := K) c x = 0 :=
  Finset.sum_eq_zero fun F _ => hc.1 F x fun h => hx h.2.1

omit [LinearOrder V] in
/-- A set of four has exactly two subsets of three above a given pair. -/
theorem eq_or_eq_of_card [DecidableEq V] {s e F G H : Finset V} (hs : s.card = 4) (he : e.card = 2)
    (hes : e ⊆ s) (hF : e ⊆ F ∧ F ⊆ s ∧ F.card = 3) (hG : e ⊆ G ∧ G ⊆ s ∧ G.card = 3)
    (hH : e ⊆ H ∧ H ⊆ s ∧ H.card = 3) (hne : F ≠ G) : H = F ∨ H = G := by
  have key : ∀ X : Finset V, e ⊆ X ∧ X ⊆ s ∧ X.card = 3 → ∃ u ∈ s \ e, X = insert u e := by
    rintro X ⟨h₁, h₂, h₃⟩
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 (show (X \ e).card = 1 by
      rw [Finset.card_sdiff_of_subset h₁]; omega)
    have hu' : u ∈ X \ e := by simp [hu]
    rw [Finset.mem_sdiff] at hu'
    refine ⟨u, Finset.mem_sdiff.2 ⟨h₂ hu'.1, hu'.2⟩, ?_⟩
    rw [Finset.insert_eq, ← hu, Finset.sdiff_union_of_subset h₁]
  obtain ⟨u, hu, rfl⟩ := key F hF
  obtain ⟨v, hv, rfl⟩ := key G hG
  obtain ⟨w, hw, rfl⟩ := key H hH
  by_contra hno
  rw [not_or] at hno
  have : ({u, v, w} : Finset V).card ≤ (s \ e).card :=
    Finset.card_le_card (by simp [Finset.insert_subset_iff, hu, hv, hw])
  rw [Finset.card_sdiff_of_subset hes,
    Finset.card_eq_three.2 ⟨u, v, w, fun h => hne (by rw [h]), fun h => hno.1 (by rw [h]),
      fun h => hno.2 (by rw [h]), rfl⟩] at this
  omega

/-- Every edge of a tetrahedron lies in two of its triangles. -/
theorem exists_two_trianglesAt {s e : Finset V} (hs : s ∈ K.tets) (hes : e ⊆ s) (he : e.card = 2) :
    ∃ F G, F ≠ G ∧ F ∈ K.trianglesAt e ∧ F ⊆ s ∧ G ∈ K.trianglesAt e ∧ G ⊆ s := by
  obtain ⟨u, v, huv, huv'⟩ := Finset.card_eq_two.1 (show (s \ e).card = 2 by
    rw [Finset.card_sdiff_of_subset hes, K.card_of_mem s hs, he])
  have hu : u ∈ s \ e := by simp [huv']
  have hv : v ∈ s \ e := by simp [huv']
  rw [Finset.mem_sdiff] at hu hv
  have mk : ∀ w, w ∈ s → w ∉ e → insert w e ∈ K.trianglesAt e ∧ insert w e ⊆ s := fun w hw hw' => by
    have : insert w e ⊆ s := Finset.insert_subset hw hes
    exact ⟨Finset.mem_filter.2 ⟨K.mem_triangles.2 ⟨s, hs, this, by simp [hw', he]⟩,
      Finset.subset_insert _ _⟩, this⟩
  refine ⟨insert u e, insert v e, fun h => ?_, (mk u hu.1 hu.2).1, (mk u hu.1 hu.2).2,
    (mk v hv.1 hv.2).1, (mk v hv.1 hv.2).2⟩
  have : u ∈ insert v e := h ▸ Finset.mem_insert_self u e
  simp [huv, hu.2] at this

/-- On a tetrahedron a cycle takes one value at each point. -/
theorem cyclesIn_const {s : Finset V} (hs : s ∈ K.tets) {c : Finset V → Finset V × ℤ → ZMod 2}
    (hc : c ∈ P.cyclesIn s) {x : Finset V × ℤ} (hx : x ∈ P.pts) (hxs : x.1 ⊆ s)
    {F G : Finset V} (hF : F ∈ K.trianglesAt x.1) (hFs : F ⊆ s) (hG : G ∈ K.trianglesAt x.1)
    (hGs : G ⊆ s) : c F x = c G x := by
  rcases eq_or_ne F G with rfl | hne
  · rfl
  have h0 := congrFun (LinearMap.mem_ker.1 hc.1.2) x
  rw [boundary, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_subset
    (show ({F, G} : Finset
      (Finset V)) ⊆ K.trianglesAt x.1 by simp [Finset.insert_subset_iff, hF, hG])
    fun H hH hH' => hc.2 H x fun hHs => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hH'
      have t : ∀ {X}, X ∈ K.trianglesAt x.1 → x.1 ⊆ X ∧ X.card = 3 := fun h =>
        ⟨(Finset.mem_filter.1 h).2, card_of_mem_triangles (Finset.mem_filter.1 h).1⟩
      rcases eq_or_eq_of_card (K.card_of_mem s hs) (P.card_fst hx) hxs ⟨(t hF).1, hFs, (t hF).2⟩
        ⟨(t hG).1, hGs, (t hG).2⟩ ⟨(t hH).1, hHs, (t hH).2⟩ hne with e | e
      exacts [hH'.1 e, hH'.2 e], Finset.sum_pair hne] at h0
  exact CharTwo.add_eq_zero.1 h0

/-- A chain that bounds two points and agrees at both forces every cycle of its tetrahedron to
take one value at both. -/
theorem cyclesIn_eq_of_isRemovable (hab : a.1 = b.1) (ha : a ∈ P.pts) (hb : b ∈ P.pts)
    {s : Finset V} (hs : s ∈ K.tets) (has : a.1 ⊆ s)
    {g : Finset V → Finset V × ℤ → ZMod 2} (hg : g ∈ P.chains)
    (hgs : ∀ F x, ¬ F ⊆ s → g F x = 0)
    (hgb : boundary (K := K) g = Pi.single a 1 + Pi.single b 1)
    {c : Finset V → Finset V × ℤ → ZMod 2} (hc : c ∈ P.cyclesIn s) {F : Finset V}
    (hF : F ∈ K.trianglesAt a.1) (hFs : F ⊆ s) : c F a = c F b := by
  have hsum := sum_mul_boundary_eq_zero hg hc.1.1
  have hval : ∀ x ∈ P.pts, ∀ G ∈ K.trianglesAt x.1, g G x ≠ 0 → G ⊆ s ∧ x.1 ⊆ s := by
    intro x _ G hG h
    have hGs : G ⊆ s := by by_contra hh; exact h (hgs G x hh)
    exact ⟨hGs, (Finset.mem_filter.1 hG).2.trans hGs⟩
  obtain ⟨val, hv⟩ : ∃ val : Finset V × ℤ → ZMod 2, ∀ x ∈ P.pts, x.1 ⊆ s →
      ∀ G ∈ K.trianglesAt x.1, G ⊆ s → c G x = val x := by
    classical
    refine ⟨fun x => if h : ∃ G ∈ K.trianglesAt x.1, G ⊆ s then c h.choose x else 0,
      fun x hx hxs G hG hGs => ?_⟩
    have h : ∃ G ∈ K.trianglesAt x.1, G ⊆ s := ⟨G, hG, hGs⟩
    simp only [dif_pos h]
    exact cyclesIn_const hs hc hx hxs hG hGs h.choose_spec.1 h.choose_spec.2
  have hsum' : ∑ x ∈ P.pts, val x * boundary (K := K) g x = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [boundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun G hG => ?_
    by_cases h : g G x = 0
    · simp [h]
    · rw [hv x hx (hval x hx G hG h).2 G hG (hval x hx G hG h).1, mul_comm]
  rw [hgb] at hsum'
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', ha, hb, if_true] at hsum'
  rw [hv a ha has F hF hFs, hv b hb (hab ▸ has) F (hab ▸ hF) hFs]
  exact CharTwo.add_eq_zero.1 hsum'

/-- Restricting to the remaining incidences sends a chain agreeing at the removed points to a
chain of the smaller pattern with the same boundary at the remaining points. -/
theorem restrict_spec (h : P.IsAdjacent a b) {c : Finset V → Finset V × ℤ → ZMod 2}
    (hc : c ∈ P.chains) (hd : ∀ F, c F a = c F b) :
    (deletePair h).restrict c ∈ (deletePair h).chains ∧
      ∀ x, boundary (K := K) ((deletePair h).restrict c) x =
        if x = a ∨ x = b then 0 else boundary (K := K) c x := by
  classical
  refine ⟨⟨fun F x hx => if_neg hx, fun F x hx => ?_⟩, fun x => ?_⟩
  · obtain ⟨hi, hxa, hxb⟩ := (isIncidence_deletePair h).1 hx
    obtain ⟨hyi, hya, hyb, -, -⟩ := deletePartner_spec h hi hxa hxb
    show (if _ then _ else _) = (if _ then _ else _)
    rw [if_pos hx, if_pos (show (Pattern.deletePair h).IsIncidence F
      ((Pattern.deletePair h).partner F x) from hx.partner)]
    show c F (P.deletePartner a b F x) = c F x
    unfold deletePartner
    split_ifs with h₁ h₂
    · have hb : P.IsIncidence F b :=
        ⟨hi.1, h.mem_right, h.fst_eq ▸ (h₁ ▸ hi.partner).2.2⟩
      rw [hc.2 F b hb, ← hd, ← h₁, hc.2 F x hi]
    · have ha : P.IsIncidence F a :=
        ⟨hi.1, h.mem_left, h.fst_eq.symm ▸ (h₂ ▸ hi.partner).2.2⟩
      rw [hc.2 F a ha, hd, ← h₂, hc.2 F x hi]
    · exact hc.2 F x hi
  · simp only [boundary, restrict, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hx : x = a ∨ x = b
    · rw [if_pos hx]
      refine Finset.sum_eq_zero fun F _ => if_neg fun hi => ?_
      have := (isIncidence_deletePair h).1 hi
      tauto
    · rw [if_neg hx]
      refine Finset.sum_congr rfl fun F hF => ?_
      split_ifs with hi
      · rfl
      · refine (hc.1 F x fun hi' => hi ((isIncidence_deletePair h).2 ⟨hi', ?_⟩)).symm
        rwa [not_or] at hx

/-- The lift of a cycle of the smaller pattern is a chain with equal boundary at the two removed
points and none elsewhere. -/
theorem lift_spec (h : P.IsAdjacent a b) {z : Finset V → Finset V × ℤ → ZMod 2}
    (hz : z ∈ (deletePair h).cycles) :
    P.lift a b z ∈ P.chains ∧
      (∃ S : ZMod 2, boundary (K := K) (P.lift a b z) = S • (Pi.single a 1 + Pi.single b 1)) ∧
      (∀ F, P.lift a b z F a = P.lift a b z F b) ∧
      (deletePair h).restrict (P.lift a b z) = z := by
  classical
  have agree : ∀ F, P.lift a b z F a = P.lift a b z F b := by
    intro F
    by_cases hi : P.IsIncidence F a
    · have hib : P.IsIncidence F b := ⟨hi.1, h.mem_right, h.fst_eq ▸ hi.2.2⟩
      simp only [lift, if_pos hi, if_pos hib, true_or, or_true, if_true]
      split_ifs with hab
      · rfl
      · obtain ⟨hx, hxa, hxb⟩ : P.IsIncidence F (P.partner F a) ∧
            P.partner F a ≠ a ∧ P.partner F a ≠ b := ⟨hi.partner, hi.partner_ne, hab⟩
        have := hz.1.2 F _ ((isIncidence_deletePair h).2 ⟨hx, hxa, hxb⟩)
        simp only [deletePair, deletePartner, hi.partner_partner, if_true] at this
        exact this.symm
    · have hib : ¬ P.IsIncidence F b := fun hh => hi ⟨hh.1, h.mem_left, h.fst_eq.symm ▸ hh.2.2⟩
      simp [lift, hi, hib]
  have chain : P.lift a b z ∈ P.chains := by
    refine ⟨fun F x hx => if_neg hx, fun F x hx => ?_⟩
    simp only [lift, if_pos hx, if_pos hx.partner, hx.partner_partner]
    by_cases h₁ : x = a ∨ x = b <;> by_cases h₂ : P.partner F x = a ∨ P.partner F x = b
    · have hab : P.partner F a = b := by
        rcases h₁ with rfl | rfl <;> rcases h₂ with e | e
        · exact absurd e hx.partner_ne
        · exact e
        · rw [← e, hx.partner_partner]
        · exact absurd e hx.partner_ne
      simp [h₁, h₂, hab]
    · have hab : P.partner F a ≠ b := by
        rintro hab
        rcases h₁ with rfl | rfl
        · exact h₂ (Or.inr hab)
        · exact h₂ (Or.inl (by rw [← hab,
            (show P.IsIncidence F a from ⟨hx.1, h.mem_left,
              h.fst_eq.symm ▸ hx.2.2⟩).partner_partner]))
      simp [h₁, h₂, hab]
    · have hab : P.partner F a ≠ b := by
        rintro hab
        rcases h₂ with e | e
        · exact h₁ (Or.inr (by rw [← hab, ← e, hx.partner_partner]))
        · refine h₁ (Or.inl (hx.partner_inj ?_ (e.trans hab.symm)))
          exact ⟨hx.1, h.mem_left, h.fst_eq.symm ▸ (e ▸ hx.partner).2.2⟩
      simp [h₁, h₂, hab]
    · have h₁' := h₁
      rw [not_or] at h₁ h₂
      have := hz.1.2 F x ((isIncidence_deletePair h).2 ⟨hx, h₁.1, h₁.2⟩)
      simp only [deletePair, deletePartner, if_neg h₂.1, if_neg h₂.2] at this
      simp [h₁', not_or.2 h₂, this]
  have hrest : (deletePair h).restrict (P.lift a b z) = z := by
    ext F x
    show (if _ then _ else _) = _
    split_ifs with hi
    · obtain ⟨hi', hxa, hxb⟩ := (isIncidence_deletePair h).1 hi
      simp [lift, hi', hxa, hxb]
    · exact (hz.1.1 F x hi).symm
  refine ⟨chain, ⟨boundary (K := K) (P.lift a b z) a, funext fun x => ?_⟩, agree, hrest⟩
  have hb : boundary (K := K) (P.lift a b z) b = boundary (K := K) (P.lift a b z) a := by
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, ← h.fst_eq]
    exact Finset.sum_congr rfl fun F _ => (agree F).symm
  have h2 := (restrict_spec h chain agree).2 x
  rw [hrest, congrFun (LinearMap.mem_ker.1 hz.2) x] at h2
  rcases eq_or_ne x a with rfl | hxa
  · simp [h.ne]
  rcases eq_or_ne x b with rfl | hxb
  · simp [hb, h.ne.symm]
  · rw [if_neg (by tauto)] at h2
    simp only [Pi.zero_apply] at h2
    simp [hxa, hxb, ← h2]

/-- Removing a removable pair of neighbours keeps the pattern acyclic. -/
theorem isAcyclic_deletePair (hK : K.IsPseudoManifold) (hP : P.IsAcyclic)
    (h : P.IsAdjacent a b) (hr : P.IsRemovable a b) : (deletePair h).IsAcyclic := by
  classical
  obtain ⟨s₀, hs₀, g, hg, hgs, hgb, hgd⟩ := hr
  have hs₀' := Finset.mem_filter.1 hs₀
  intro z hz
  obtain ⟨hlc, ⟨S, hS⟩, hld, hlr⟩ := lift_spec h hz
  have hc₁ : P.lift a b z + S • g ∈ P.cycles := by
    refine ⟨add_mem hlc (Submodule.smul_mem _ _ hg), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul, hS, hgb]
    ext x
    exact CharTwo.add_self_eq_zero (R := ZMod 2) _
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 (hP hc₁)
  have hd₁ : ∀ F, (P.lift a b z + S • g) F a = (P.lift a b z + S • g) F b := fun F => by
    simp [hld F, hgd F]
  have hea : a.1 ∈ K.edges := P.mem_edges a h.mem_left
  let d : Finset V → ZMod 2 := fun s =>
    if hs : ∃ F ∈ K.trianglesAt a.1, F ⊆ s then
      (f s : Finset V → Finset V × ℤ → ZMod 2) hs.choose a +
        (f s : Finset V → Finset V × ℤ → ZMod 2) hs.choose b
    else 0
  have hd : ∀ s ∈ K.tetsAt a.1, ∀ F ∈ K.trianglesAt a.1, F ⊆ s →
      (f s : Finset V → Finset V × ℤ → ZMod 2) F a +
        (f s : Finset V → Finset V × ℤ → ZMod 2) F b = d s := by
    intro s hs F hF hFs
    obtain ⟨hs, has⟩ := Finset.mem_filter.1 hs
    have hex : ∃ G ∈ K.trianglesAt a.1, G ⊆ s := ⟨F, hF, hFs⟩
    simp only [d, dif_pos hex]
    rw [cyclesIn_const hs (f s).2 h.mem_left has hF hFs hex.choose_spec.1 hex.choose_spec.2,
      cyclesIn_const hs (f s).2 h.mem_right (h.fst_eq ▸ has) (h.fst_eq ▸ hF) hFs
        (h.fst_eq ▸ hex.choose_spec.1) hex.choose_spec.2]
  have hstep : ∀ F ∈ K.trianglesAt a.1, ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F, d s = d t := by
    intro F hF s hs t ht
    obtain ⟨hFt, haF⟩ := Finset.mem_filter.1 hF
    have sub : K.tetsAt F ⊆ K.tetsAt a.1 := fun u hu =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).1, haF.trans (Finset.mem_filter.1 hu).2⟩
    rcases eq_or_ne s t with rfl | hne
    · rfl
    have hpair : K.tetsAt F = {s, t} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hs, ht])
      ((hK.card_tetsAt_le F hFt).trans (by rw [Finset.card_pair hne]))).symm
    have hsum : ∀ x, (P.lift a b z + S • g) F x =
        ∑ u ∈ K.tetsAt F, (f u : Finset V → Finset V × ℤ → ZMod 2) F x := by
      intro x
      rw [← hf]
      simp only [Finset.sum_apply]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun u hu hu' => ?_).symm
      exact (f u).2.2 F x fun hFu => hu' (Finset.mem_filter.2 ⟨hu, hFu⟩)
    have h0 := hd₁ F
    rw [hsum, hsum, hpair, Finset.sum_pair hne, Finset.sum_pair hne] at h0
    have e₁ := hd s (sub hs) F hF (Finset.mem_filter.1 hs).2
    have e₂ := hd t (sub ht) F hF (Finset.mem_filter.1 ht).2
    have : ∀ p q r u : ZMod 2, p + q = r + u → p + r = q + u := by decide
    rw [← e₁, ← e₂]
    exact this _ _ _ _ h0
  have hd0 : ∀ s ∈ K.tetsAt a.1, d s = 0 := by
    intro s hs
    rw [hK.star_connected _ hea d hstep s hs s₀ hs₀]
    obtain ⟨F, -, -, hF, hFs, -, -⟩ :=
      exists_two_trianglesAt hs₀'.1 hs₀'.2 (P.card_fst h.mem_left)
    rw [← hd s₀ hs₀ F hF hFs, cyclesIn_eq_of_isRemovable h.fst_eq h.mem_left h.mem_right
      hs₀'.1 hs₀'.2 hg hgs hgb (f s₀).2 hF hFs]
    exact CharTwo.add_self_eq_zero _
  have hfd : ∀ s ∈ K.tets, ∀ F, (f s : Finset V → Finset V × ℤ → ZMod 2) F a =
      (f s : Finset V → Finset V × ℤ → ZMod 2) F b := by
    intro s hs F
    by_cases hi : P.IsIncidence F a ∧ F ⊆ s
    · have hF : F ∈ K.trianglesAt a.1 := Finset.mem_filter.2 ⟨hi.1.1, hi.1.2.2⟩
      have has : s ∈ K.tetsAt a.1 := Finset.mem_filter.2 ⟨hs, hi.1.2.2.trans hi.2⟩
      exact CharTwo.add_eq_zero.1 ((hd s has F hF hi.2).trans (hd0 s has))
    · by_cases hFs : F ⊆ s
      · rw [(f s).2.1.1.1 F a fun hh => hi ⟨hh, hFs⟩,
          (f s).2.1.1.1 F b fun hh => hi ⟨⟨hh.1, h.mem_left, h.fst_eq.symm ▸ hh.2.2⟩, hFs⟩]
      · rw [(f s).2.2 F a hFs, (f s).2.2 F b hFs]
  have hres : ∀ c ∈ P.chains, (∀ F, c F a = c F b) →
      (∀ x, x ≠ a → x ≠ b → boundary (K := K) c x = 0) →
      (deletePair h).restrict c ∈ (deletePair h).cycles := fun c hc hd hb => by
    refine ⟨(restrict_spec h hc hd).1, LinearMap.mem_ker.2 (funext fun x => ?_)⟩
    rw [(restrict_spec h hc hd).2]
    split_ifs with hx
    · rfl
    · rw [not_or] at hx
      exact hb x hx.1 hx.2
  have supp : ∀ s, ∀ c : Finset V → Finset V × ℤ → ZMod 2, (∀ F x, ¬ F ⊆ s → c F x = 0) →
      ∀ F x, ¬ F ⊆ s → (deletePair h).restrict c F x = 0 := fun s c hc F x hF => by
    show (if _ then _ else _) = _
    simp [hc F x hF]
  have key : z = (deletePair h).restrict (P.lift a b z + S • g) +
      S • (deletePair h).restrict g := by
    rw [map_add, map_smul, hlr]
    ext F x
    simp [add_assoc, CharTwo.add_self_eq_zero]
  rw [key, ← hf, map_sum]
  refine add_mem (Submodule.sum_mem _ fun s hs => ?_) (Submodule.smul_mem _ _ ?_)
  · refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨?_, supp s _ (f s).2.2⟩)
    exact hres _ (f s).2.1.1 (hfd s hs) fun x _ _ => congrFun (LinearMap.mem_ker.1 (f s).2.1.2) x
  · refine Submodule.mem_iSup_of_mem s₀ (Submodule.mem_iSup_of_mem hs₀'.1 ⟨?_, supp s₀ g hgs⟩)
    exact hres g hg hgd fun x hxa hxb => by rw [hgb]; simp [hxa, hxb]

end Canon.TetraComplex.Pattern
