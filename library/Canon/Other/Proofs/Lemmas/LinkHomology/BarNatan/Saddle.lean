import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FullyFaithful
import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialSquared
import Canon.Other.Proofs.LinkHomology.BarNatan.Connecting

/-!
# The TQFT on the saddles of a cube of resolutions

The value of the TQFT on the cobordism of an edge of the cube of a planar diagram is the edge
coefficient of the Khovanov bracket, so the edges of the formal bracket square to zero.
-/

namespace Canon.BarNatan

open ComponentData Sum Cobordism LinkHomology

variable {S T : Smoothing 0} {Z : Type*} [Fintype Z] [DecidableEq Z]
  {f : Z → S.Circle} {g : Z → T.Circle} {π : S.Circle → T.Circle}

lemma componentValue_piece (k : Type*) [CommRing k] (A : Finset S.Circle) (B : Finset T.Circle)
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    componentValue k (labelWeight x y)
        (⟨A.disjSum (B.disjSum ∅), 2 - (A.disjSum (B.disjSum ∅) : Finset (Atom S T)).card, 0⟩ :
          ComponentData (Atom S T)) =
      if (∑ c ∈ A, if x c = .x then 1 else 0) + (∑ c ∈ B, if y c = .one then 1 else 0) = 1
        then 1 else 0 := by
  have hg : (⟨A.disjSum (B.disjSum ∅), 2 - (A.disjSum (B.disjSum ∅) : Finset (Atom S T)).card,
      0⟩ : ComponentData (Atom S T)).genus = 0 := genus_eq (by simp)
  rw [componentValue, hg]
  simp [Finset.sum_disjSum, labelWeight]

omit [DecidableEq Z] in
/-- The classes when the circles of the first smoothing lie within those of the second. -/
lemma cobordismCoeff_connecting_coarser (k : Type*) [CommRing k] {hf : Function.Surjective f}
    {hg : Function.Surjective g} (hπ : ∀ z, g z = π (f z)) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) :
    cobordismCoeff k (connecting f g hf hg) x y =
      ∏ c', if (∑ c ∈ Finset.univ.filter (fun c => π c = c'), if x c = .x then 1 else 0) +
        (if y c' = .one then 1 else 0) = 1 then 1 else 0 := by
  classical
  set r := Setoid.ker f ⊔ Setoid.ker g with hr
  have hle : r = Setoid.ker g := sup_eq_right.2 fun a b h => by
    show g a = g b
    rw [hπ, hπ, show f a = f b from h]
  let e : Quotient r → T.Circle := Quotient.lift g fun a b h => by
    have : r a b := h
    rwa [hle] at this
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn with | _ a => ?_
      induction b using Quotient.inductionOn with | _ b => ?_
      exact Quotient.sound (by show r a b; rw [hle]; exact h)
    · intro c
      obtain ⟨z, rfl⟩ := hg c
      exact ⟨Quotient.mk _ z, rfl⟩
  rw [cobordismCoeff, stateValue]
  simp only [connecting, Multiset.map_map, Finset.prod_map_val, Function.comp_apply]
  refine Fintype.prod_bijective e he _ _ fun c => ?_
  rw [classBoundary, componentValue_piece]
  induction c using Quotient.inductionOn with | _ z => ?_
  have h1 : (Finset.univ.filter fun w => Quotient.mk r w = Quotient.mk r z).image f =
      Finset.univ.filter fun c => π c = g z := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      have : r w z := Quotient.exact hw
      rw [hle] at this
      exact (hπ w).symm.trans this
    · obtain ⟨w, rfl⟩ := hf c
      exact ⟨w, Quotient.sound (by show r w z; rw [hle]; exact (hπ w).trans h), rfl⟩
  have h2 : (Finset.univ.filter fun w => Quotient.mk r w = Quotient.mk r z).image g = {g z} := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨z, rfl, h.symm⟩⟩
    rintro ⟨w, hw, rfl⟩
    have : r w z := Quotient.exact hw
    rwa [hle] at this
  erw [h1, h2]
  rw [Finset.sum_singleton]
  rfl

omit [DecidableEq Z] in
/-- The classes when the circles of the second smoothing lie within those of the first. -/
lemma cobordismCoeff_connecting_finer (k : Type*) [CommRing k] {hf : Function.Surjective f}
    {hg : Function.Surjective g} {π : T.Circle → S.Circle} (hπ : ∀ z, f z = π (g z))
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    cobordismCoeff k (connecting f g hf hg) x y =
      ∏ c, if (if x c = .x then 1 else 0) + (∑ c' ∈ Finset.univ.filter (fun c' => π c' = c),
        if y c' = .one then 1 else 0) = 1 then 1 else 0 := by
  classical
  set r := Setoid.ker f ⊔ Setoid.ker g with hr
  have hle : r = Setoid.ker f := sup_eq_left.2 fun a b h => by
    show f a = f b
    rw [hπ, hπ, show g a = g b from h]
  let e : Quotient r → S.Circle := Quotient.lift f fun a b h => by
    have : r a b := h
    rwa [hle] at this
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn with | _ a => ?_
      induction b using Quotient.inductionOn with | _ b => ?_
      exact Quotient.sound (by show r a b; rw [hle]; exact h)
    · intro c
      obtain ⟨z, rfl⟩ := hf c
      exact ⟨Quotient.mk _ z, rfl⟩
  rw [cobordismCoeff, stateValue]
  simp only [connecting, Multiset.map_map, Finset.prod_map_val, Function.comp_apply]
  refine Fintype.prod_bijective e he _ _ fun c => ?_
  rw [classBoundary, componentValue_piece]
  induction c using Quotient.inductionOn with | _ z => ?_
  have h2 : (Finset.univ.filter fun w => Quotient.mk r w = Quotient.mk r z).image g =
      Finset.univ.filter fun c => π c = f z := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      have : r w z := Quotient.exact hw
      rw [hle] at this
      exact (hπ w).symm.trans this
    · obtain ⟨w, rfl⟩ := hg c
      exact ⟨w, Quotient.sound (by show r w z; rw [hle]; exact (hπ w).trans h), rfl⟩
  have h1 : (Finset.univ.filter fun w => Quotient.mk r w = Quotient.mk r z).image f = {f z} := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨z, rfl, h.symm⟩⟩
    rintro ⟨w, hw, rfl⟩
    have : r w z := Quotient.exact hw
    rwa [hle] at this
  erw [h1, h2]
  rw [Finset.sum_singleton]
  rfl

omit [Fintype Z] [DecidableEq Z] in
lemma exists_factor_of_isMerge {p q : Z} (hm : IsMerge (Setoid.ker f) (Setoid.ker g) p q)
    (hf : Function.Surjective f) :
    ∃ π : S.Circle → T.Circle, (∀ z, g z = π (f z)) ∧ π (f p) = g p ∧
      Finset.univ.filter (fun c => π c = g p) = {f p, f q} ∧
      ∀ c', c' ≠ g p → ∀ c₁ c₂, π c₁ = c' → π c₂ = c' → c₁ = c₂ := by
  have hle : ∀ z, g z = g (Function.surjInv hf (f z)) := fun z => by
    have hg' : Setoid.ker g z (Function.surjInv hf (f z)) := by
      rw [hm.eq_joinPair]
      exact Or.inl (Function.surjInv_eq hf (f z)).symm
    exact hg'
  have hrel : ∀ a b, g a = g b ↔ f a = f b ∨ ((f a = f p ∨ f a = f q) ∧ (f b = f p ∨ f b = f q)) :=
    fun a b => by
      show Setoid.ker g a b ↔ _
      rw [hm.eq_joinPair]
      rfl
  refine ⟨fun c => g (Function.surjInv hf c), hle, (hle p).symm, ?_, ?_⟩
  · ext c
    obtain ⟨z, rfl⟩ := hf c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← hle, hrel]
    tauto
  · intro c' hc c₁ c₂ h₁ h₂
    obtain ⟨z₁, rfl⟩ := hf c₁
    obtain ⟨z₂, rfl⟩ := hf c₂
    dsimp only at h₁ h₂
    rw [← hle] at h₁ h₂
    rcases (hrel z₁ z₂).1 (h₁.trans h₂.symm) with h | ⟨h, -⟩
    · exact h
    · exact absurd (h₁.symm.trans ((hrel z₁ p).2 (.inr ⟨h, .inl rfl⟩))) hc

omit [DecidableEq Z] in
/-- A saddle that merges two circles is sent to the multiplication. -/
theorem cobordismCoeff_merge (k : Type*) [CommRing k] {hf : Function.Surjective f}
    {hg : Function.Surjective g} {p q : Z} (hm : IsMerge (Setoid.ker f) (Setoid.ker g) p q)
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel)
    [Decidable (∀ z, f z ≠ f p → f z ≠ f q → x (f z) = y (g z))] :
    cobordismCoeff k (connecting f g hf hg) x y =
      if ∀ z, f z ≠ f p → f z ≠ f q → x (f z) = y (g z)
        then frobeniusMul 0 0 (x (f p)) (x (f q)) (y (g p)) else 0 := by
  classical
  obtain ⟨π, hπ, hπp, hfib, huniq⟩ := exists_factor_of_isMerge hm hf
  have hne : f p ≠ f q := hm.not_rel
  have hl : ∀ a : KhovanovLabel, a = .one ∨ a = .x := fun a => by cases a <;> simp
  rw [cobordismCoeff_connecting_coarser k hπ,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (g p)), hfib, Finset.sum_pair hne]
  have hrest : ∀ c' ∈ Finset.univ.erase (g p),
      ((if (∑ c ∈ Finset.univ.filter (fun c => π c = c'), if x c = .x then 1 else 0) +
        (if y c' = .one then 1 else 0) = 1 then 1 else 0 : k)) =
        if ∀ c, π c = c' → x c = y c' then 1 else 0 := by
    intro c' hc'
    obtain ⟨z, rfl⟩ := hg c'
    have hne' := Finset.ne_of_mem_erase hc'
    have : Finset.univ.filter (fun c => π c = g z) = {f z} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq _ hne' _ _ h (hπ z).symm, fun h => h ▸ (hπ z).symm⟩
    have hiff : (∀ c, π c = g z → x c = y (g z)) ↔ x (f z) = y (g z) :=
      ⟨fun h => h _ (hπ z).symm, fun h c hc => huniq _ hne' _ _ hc (hπ z).symm ▸ h⟩
    rw [this, Finset.sum_singleton]
    simp only [hiff]
    rcases hl (x (f z)) with h | h <;> rcases hl (y (g z)) with h' | h' <;> simp [h, h']
  rw [Finset.prod_congr rfl hrest, Finset.prod_boole]
  have hcond : (∀ c' ∈ Finset.univ.erase (g p), ∀ c, π c = c' → x c = y c') ↔
      ∀ z, f z ≠ f p → f z ≠ f q → x (f z) = y (g z) := by
    constructor
    · intro h z h0 h2
      refine h (g z) (Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩) _ (hπ z).symm
      have : f z ∈ Finset.univ.filter (fun c => π c = g p) := by simp [← hπ z, e]
      simp [hfib, h0, h2] at this
    · intro h c' hc' c hc
      obtain ⟨z, rfl⟩ := hf c
      subst hc
      rw [← hπ]
      have hgz : g z ≠ g p := hπ z ▸ Finset.ne_of_mem_erase hc'
      refine h z (fun e => hgz ?_) (fun e => hgz ?_)
      · rw [hπ z, e, hπp]
      · have : f q ∈ Finset.univ.filter (fun c => π c = g p) := by simp [hfib]
        rw [hπ z, e]
        exact (Finset.mem_filter.1 this).2
  by_cases hc : ∀ z, f z ≠ f p → f z ≠ f q → x (f z) = y (g z)
  · rw [if_pos hc, if_pos (hcond.2 hc), mul_one]
    rcases hl (x (f p)) with h | h <;> rcases hl (x (f q)) with h' | h' <;>
      rcases hl (y (g p)) with h'' | h'' <;> simp [h, h', h'', frobeniusMul]
  · rw [if_neg hc, if_neg (mt hcond.1 hc), mul_zero]

omit [DecidableEq Z] in
/-- A saddle that splits a circle is sent to the comultiplication. -/
theorem cobordismCoeff_split (k : Type*) [CommRing k] {hf : Function.Surjective f}
    {hg : Function.Surjective g} {p q : Z} (hm : IsMerge (Setoid.ker g) (Setoid.ker f) p q)
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel)
    [Decidable (∀ z, f z ≠ f p → f z ≠ f q → x (f z) = y (g z))] :
    cobordismCoeff k (connecting f g hf hg) x y =
      if ∀ z, f z ≠ f p → f z ≠ f q → x (f z) = y (g z)
        then frobeniusComul 0 0 (x (f p)) (y (g p)) (y (g q)) else 0 := by
  classical
  obtain ⟨π, hπ, hπp, hfib, huniq⟩ := exists_factor_of_isMerge hm hg
  have hne : g p ≠ g q := hm.not_rel
  have hpq : f q = f p := by
    have : g q ∈ Finset.univ.filter (fun c => π c = f p) := by simp [hfib]
    rw [hπ q]
    exact (Finset.mem_filter.1 this).2
  have hl : ∀ a : KhovanovLabel, a = .one ∨ a = .x := fun a => by cases a <;> simp
  rw [cobordismCoeff_connecting_finer k hπ,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (f p)), hfib, Finset.sum_pair hne]
  have hrest : ∀ c ∈ Finset.univ.erase (f p),
      ((if (if x c = .x then 1 else 0) + (∑ c' ∈ Finset.univ.filter (fun c' => π c' = c),
        if y c' = .one then 1 else 0) = 1 then 1 else 0 : k)) =
        if ∀ c', π c' = c → x c = y c' then 1 else 0 := by
    intro c hc
    obtain ⟨z, rfl⟩ := hf c
    have hne' := Finset.ne_of_mem_erase hc
    have : Finset.univ.filter (fun c => π c = f z) = {g z} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq _ hne' _ _ h (hπ z).symm, fun h => h ▸ (hπ z).symm⟩
    have hiff : (∀ c', π c' = f z → x (f z) = y c') ↔ x (f z) = y (g z) :=
      ⟨fun h => h _ (hπ z).symm, fun h c hc => huniq _ hne' _ _ hc (hπ z).symm ▸ h⟩
    rw [this, Finset.sum_singleton]
    simp only [hiff]
    rcases hl (x (f z)) with h | h <;> rcases hl (y (g z)) with h' | h' <;> simp [h, h']
  rw [Finset.prod_congr rfl hrest, Finset.prod_boole]
  have hcond : (∀ c ∈ Finset.univ.erase (f p), ∀ c', π c' = c → x c = y c') ↔
      ∀ z, f z ≠ f p → f z ≠ f q → x (f z) = y (g z) := by
    constructor
    · exact fun h z h0 _ => h (f z) (Finset.mem_erase.2 ⟨h0, Finset.mem_univ _⟩) _ (hπ z).symm
    · intro h c hc c' hc'
      obtain ⟨z, rfl⟩ := hg c'
      rw [← hπ] at hc'
      subst hc'
      have hne' := Finset.ne_of_mem_erase hc
      exact h z hne' (hpq ▸ hne')
  by_cases hc : ∀ z, f z ≠ f p → f z ≠ f q → x (f z) = y (g z)
  · rw [if_pos hc, if_pos (hcond.2 hc), mul_one]
    rcases hl (x (f p)) with h | h <;> rcases hl (y (g p)) with h' | h' <;>
      rcases hl (y (g q)) with h'' | h'' <;> simp [h, h', h'', frobeniusComul]
  · rw [if_neg hc, if_neg (mt hcond.1 hc), mul_zero]

end Canon.BarNatan

namespace Canon.UnorientedDiagram

open BarNatan LinkHomology KhovanovGenerator

variable {D : UnorientedDiagram} {k : Type*} [CommRing k]

/-- The cobordism of an edge of the cube of a planar diagram is sent to the edge coefficient. -/
theorem IsPlanar.cobordismCoeff_stateCobordism (hD : D.IsPlanar) {a : Fin D.numCrossings}
    {B : Finset (Fin D.numCrossings)} (ha : a ∉ B) (x : D.Circle B → KhovanovLabel)
    (y : D.Circle (insert a B) → KhovanovLabel) :
    cobordismCoeff k (D.stateCobordism B (insert a B)) x y =
      edgeCoeff 0 0 a ⟨B, x⟩ ⟨insert a B, y⟩ := by
  classical
  have hagree : AgreeAwayFrom a (⟨B, x⟩ : KhovanovGenerator D) ⟨insert a B, y⟩ ↔
      ∀ z, D.circleOf B z ≠ D.circleOf B (.inl (a, 0)) →
        D.circleOf B z ≠ D.circleOf B (.inl (a, 2)) →
        x (D.circleOf B z) = y (D.circleOf (insert a B) z) := by
    constructor
    · rintro ⟨hx, hi⟩ (z | i) h0 h2
      · exact hx z h0 h2
      · exact hi i
    · intro H
      exact ⟨fun z h0 h2 => H (.inl z) h0 h2,
        fun i => H (.inr i) (by simp [circleOf, circleThrough]) (by simp [circleOf, circleThrough])⟩
  rcases hD.isSaddle ha with hm | hm
  · refine (cobordismCoeff_merge (S := D.stateSmoothing B) (T := D.stateSmoothing (insert a B)) k
      hm x y).trans ?_
    have h0 : D.circleThrough B (a, 0) ≠ D.circleThrough B (a, 2) := hm.not_rel
    simp only [edgeCoeff, hagree, if_pos h0]
    rfl
  · refine (cobordismCoeff_split (S := D.stateSmoothing B) (T := D.stateSmoothing (insert a B)) k
      hm x y).trans ?_
    have h0 : D.circleThrough B (a, 0) = D.circleThrough B (a, 2) := hm.rel
    have h1 : D.circleThrough (insert a B) (a, 0) ≠ D.circleThrough (insert a B) (a, 2) :=
      hm.not_rel
    simp only [edgeCoeff, hagree, if_neg (not_not.2 h0), if_pos h1]
    rfl

/-- The signs counting the members of a finite set below and above a point that is not in it
differ by `-1` to its cardinality. -/
theorem neg_one_pow_card_filter_lt {α : Type*} [LinearOrder α] {s : Finset α} {a : α}
    (ha : a ∉ s) : (-1 : k) ^ (s.filter fun b => b < a).card =
      (-1) ^ s.card * (-1) ^ (s.filter fun b => a < b).card := by
  have hs : (s.filter fun b => b < a).card + (s.filter fun b => a < b).card = s.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.2 fun x _ h₁ h₂ => (h₁.trans h₂).false), ← Finset.filter_or,
      Finset.filter_true_of_mem]
    exact fun x hx => lt_or_gt_of_ne fun e => ha (e ▸ hx)
  rw [← hs, pow_add, mul_assoc, ← pow_add _ (s.filter fun b => a < b).card, ← two_mul, pow_mul,
    neg_one_sq, one_pow, mul_one]

/-- An entry of the formal differential is sent to the block of the Khovanov differential, up to
the sign of the height: the two count the `1`-smoothed crossings on opposite sides. -/
theorem IsPlanar.dottedHomMap_formalDifferentialEntry (hD : D.IsPlanar)
    (B B' : Finset (Fin D.numCrossings)) (x : D.Circle B → KhovanovLabel)
    (y : D.Circle B' → KhovanovLabel) :
    dottedHomMap k _ _ (D.formalDifferentialEntry B B' k) (Pi.single x 1) y =
      (-1) ^ B.card * differentialCoeff 0 0 ⟨B, x⟩ ⟨B', y⟩ := by
  classical
  rw [formalDifferentialEntry, differentialCoeff, map_sum, LinearMap.sum_apply, Finset.sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · obtain ⟨ha, rfl⟩ := h
    rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, neg_one_pow_card_filter_lt ha,
      mul_assoc]
    congr 2
    rw [dottedHomMap_localClass]
    simp only [cobordismMap, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.of_apply]
    exact hD.cobordismCoeff_stateCobordism ha x y
  · simp

open CategoryTheory in
/-- The squares of the formal bracket of a planar diagram anticommute. -/
theorem IsPlanar.sum_formalDifferentialEntry_comp (hD : D.IsPlanar) {j : ℕ}
    (B B'' : Finset (Fin D.numCrossings)) (hB : B.card + 1 = j) :
    ∑ B' ∈ Finset.univ.filter (fun B' : Finset (Fin D.numCrossings) => B'.card = j),
      D.formalDifferentialEntry B B' k ≫ D.formalDifferentialEntry B' B'' k = 0 := by
  classical
  apply dottedHomMap_injective (k := k)
  refine (Pi.basisFun k _).ext fun x => funext fun y => ?_
  rw [Pi.basisFun_apply, map_sum, map_zero, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.zero_apply, Pi.zero_apply]
  have hpt : ∀ B' : Finset (Fin D.numCrossings),
      dottedHomMap k (D.stateSmoothing B) (D.stateSmoothing B'')
        (D.formalDifferentialEntry B B' k ≫ D.formalDifferentialEntry B' B'' k) (Pi.single x 1) y =
      ((-1) ^ B.card * (-1) ^ B'.card) * ∑ l, differentialCoeff 0 0 ⟨B, x⟩ ⟨B', l⟩ *
        differentialCoeff (R := k) 0 0 ⟨B', l⟩ ⟨B'', y⟩ := by
    intro B'
    show dottedHomMap k _ _ (localComp (D.formalDifferentialEntry B B' k)
      (D.formalDifferentialEntry B' B'' k)) _ _ = _
    rw [dottedHomMap_comp, LinearMap.comp_apply]
    conv_lhs => rw [← (Pi.basisFun k _).sum_repr
      (dottedHomMap k _ _ (D.formalDifferentialEntry B B' k) (Pi.single x 1))]
    rw [map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Pi.smul_apply, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul,
      hD.dottedHomMap_formalDifferentialEntry, hD.dottedHomMap_formalDifferentialEntry]
    ring
  simp only [hpt]
  rw [Finset.sum_congr rfl fun B' hB' => congrArg (· * _) (congrArg
    ((-1 : k) ^ B.card * (-1) ^ ·) (Finset.mem_filter.1 hB').2), ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  have hzero := congrFun (congr($(bracketDifferential_comp_self (0 : k) 0 hD)
    (Pi.single (⟨B, x⟩ : KhovanovGenerator D) 1))) ⟨B'', y⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, bracketDifferential,
    Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hzero
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.of_apply] at hzero
  rw [← (KhovanovGenerator.equivSigma D).symm.sum_comp, Fintype.sum_sigma] at hzero
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun B' _ => ?_) hzero
  split_ifs with h
  · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · symm
    refine Finset.sum_eq_zero fun l _ => ?_
    have : differentialCoeff (R := k) 0 0 ⟨B, x⟩ ⟨B', l⟩ = 0 := by
      refine Finset.sum_eq_zero fun a _ => if_neg ?_
      rintro ⟨ha, he⟩
      apply h
      have hc : B'.card = B.card + 1 := by
        rw [show B' = insert a B from he, Finset.card_insert_of_notMem ha]
      omega
    show _ * differentialCoeff 0 0 ⟨B, x⟩ ⟨B', l⟩ = 0
    rw [this, mul_zero]

end Canon.UnorientedDiagram
