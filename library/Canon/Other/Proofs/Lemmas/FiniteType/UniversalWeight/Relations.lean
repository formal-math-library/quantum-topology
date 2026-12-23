import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.LabelKey
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp

/-!
# The weighted class respects antisymmetry, Jacobi and the commutator relation

Exchanging two labels of a triple negates the class of the data, three triples that are related as
in the Jacobi identity add up to zero for each value of the shared label, and summing a commutator
over the label of the new vertex gives an STU relation: the fresh labels are exactly as many as
the falling factorials in the weights differ by.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram

variable {X : Skeleton} {C : Type*} {β : Type*}

/-- One element split off the multiset of a finite type. -/
theorem univ_val_eq_cons {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Finset.univ.val = i ::ₘ (Finset.univ.erase i).val := by
  rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val i)]

namespace JacobiDiagram

/-- A labelling moved along a permutation of the ends, with the data it leaves. -/
theorem HasLabelKey.of_rewire {D : JacobiDiagram X C} {ℓ : D.Ends → β} {K K' : LabelKey X C β}
    (h : D.HasLabelKey ℓ K) (g : Equiv.Perm D.Ends)
    (ht : K'.triples = Finset.univ.val.map (tripleAt (ℓ ∘ g.symm)))
    (hw : ∀ x, K'.words x = List.ofFn fun p => ℓ (g.symm (pointEnd x p)))
    (hl : K'.legs = Finset.univ.val.map fun j => (D.colour j, ℓ (g.symm (legEnd j)))) :
    (D.rewire g).HasLabelKey (fun a => ℓ (g.symm a)) K' :=
  ⟨h.eq_iff_rewire g, ht, hw, hl⟩

/-- Moving the ends at internal vertices only keeps a labelling, with its new triples. -/
theorem HasLabelKey.rewire {D : JacobiDiagram X C} {ℓ : D.Ends → β} {K : LabelKey X C β}
    (h : D.HasLabelKey ℓ K) (g : Equiv.Perm D.Ends) (hg : ∀ q, g (.inr q) = .inr q)
    {ts : Multiset (β × β × β)} (ht : ts = Finset.univ.val.map (tripleAt (ℓ ∘ g.symm))) :
    (D.rewire g).HasLabelKey (fun a => ℓ (g.symm a)) ⟨ts, K.words, K.legs⟩ := by
  have hg' : ∀ q, g.symm (.inr q) = .inr q := fun q => by
    rw [Equiv.symm_apply_eq, hg]
  refine h.of_rewire g ht (fun x => (h.words_eq x).trans ?_) (h.legs_eq.trans ?_)
  · exact congrArg List.ofFn (funext fun p => (congrArg ℓ (hg' (.inl ⟨x, p⟩))).symm)
  · refine Multiset.map_congr rfl fun j _ => ?_
    exact congrArg (Prod.mk _) (congrArg ℓ (hg' (.inr j))).symm

/-- A labelling of a pairing carried by a bijection onto the ends of a new diagram. -/
theorem HasLabelKey.ofBijection {v l : ℕ} {k : X.Component → ℕ} {colour : Fin l → C} {E : Type}
    [Fintype E] {m : E → E} (hm : Function.Involutive m) (hne : ∀ e, m e ≠ e)
    {f : E → End v k l} (hf : Function.Bijective f) (ℓ : E → β)
    (hℓ : ∀ a b, ℓ a = ℓ b ↔ a = b ∨ m a = b) (L : End v k l → β) (hL : ∀ e, L (f e) = ℓ e)
    {K : LabelKey X C β}
    (ht : K.triples = (Finset.univ : Finset (Fin v)).val.map fun w =>
      (L (vertexEnd w 0), L (vertexEnd w 1), L (vertexEnd w 2)))
    (hw : ∀ x, K.words x = List.ofFn fun p => L (pointEnd x p))
    (hl : K.legs = (Finset.univ : Finset (Fin l)).val.map fun j => (colour j, L (legEnd j))) :
    (JacobiDiagram.ofBijection colour m hm hne f hf).HasLabelKey L K := by
  refine ⟨fun a b => ?_, ht, hw, hl⟩
  obtain ⟨e, rfl⟩ := hf.2 a
  obtain ⟨e', rfl⟩ := hf.2 b
  show L (f e) = L (f e') ↔ f e = f e' ∨ f (m (Fintype.bijInv hf (f e))) = f e'
  rw [hL, hL, hℓ, hf.1.eq_iff, Fintype.leftInverse_bijInv hf, hf.1.eq_iff]

end JacobiDiagram

namespace LabelKey

variable {d : ℕ}

open scoped Classical in
/-- Validity depends on the labels and the number of vertices only. -/
theorem isValid_congr {K K' : LabelKey X C β} (hl : K.labels = K'.labels)
    (hs : K.size = K'.size) : K.IsValid d ↔ K'.IsValid d :=
  ⟨fun h => ⟨hs ▸ h.size_eq, hl ▸ h.count_eq⟩, fun h => ⟨hs ▸ h.size_eq, hl ▸ h.count_eq⟩⟩

variable {R : Type*} [CommRing R] [Algebra ℚ R] [Fintype β]
  (ts : Multiset (β × β × β)) (ws : X.Component → List β) (ls : Multiset (C × β))

/-- The data after exchanging two labels of one triple have the opposite class. -/
theorem keyClass_add_swap {p q : Fin 3} (hpq : p ≠ q) (t : Fin 3 → β) :
    keyClass R d ⟨(t 0, t 1, t 2) ::ₘ ts, ws, ls⟩ +
      keyClass R d ⟨((t ∘ Equiv.swap p q) 0, (t ∘ Equiv.swap p q) 1,
        (t ∘ Equiv.swap p q) 2) ::ₘ ts, ws, ls⟩ = 0 := by
  classical
  set K : LabelKey X C β := ⟨(t 0, t 1, t 2) ::ₘ ts, ws, ls⟩
  set K' : LabelKey X C β := ⟨((t ∘ Equiv.swap p q) 0, (t ∘ Equiv.swap p q) 1,
        (t ∘ Equiv.swap p q) 2) ::ₘ ts, ws, ls⟩
  have ht : ∀ f : Fin 3 → β, endLabels (f 0, f 1, f 2) = Finset.univ.val.map f := fun f => by
    rw [map_univ_eq_sum, Fin.sum_univ_three]
    simp [endLabels]
  have hl : K'.labels = K.labels := by
    simp only [K, K', labels, Multiset.map_cons, Multiset.sum_cons, ht]
    rw [← Multiset.map_map t (Equiv.swap p q), Multiset.map_univ_val_equiv]
  by_cases hK : K.IsValid d
  swap
  · rw [keyClass_of_not_isValid hK, keyClass_of_not_isValid
      (mt (isValid_congr hl (by simp [K, K', size])).1 hK), add_zero]
  obtain ⟨D, ℓ, h, -⟩ := hK.exists_realises
  obtain ⟨w, hw, hrest⟩ := exists_of_map_univ_eq_cons h.triples_eq.symm
  let g : Equiv.Perm D.Ends := Equiv.swap (vertexEnd w p) (vertexEnd w q)
  have hg : ∀ r, g (.inr r) = .inr r :=
    fun r => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hinj : Function.Injective fun i : Fin 3 => (vertexEnd w i : D.Ends) := fun i j e => by
    simpa using e
  have hwi : ∀ i, ℓ (vertexEnd w i) = t i := fun i => by
    simp only [tripleAt, Prod.mk.injEq] at hw
    fin_cases i
    exacts [hw.1, hw.2.1, hw.2.2]
  have hgw : ∀ i, ℓ (g.symm (vertexEnd w i)) = t (Equiv.swap p q i) := fun i => by
    rw [Equiv.symm_swap, hinj.swap_apply, hwi]
  have h' := h.rewire g hg (ts := ((t ∘ Equiv.swap p q) 0, (t ∘ Equiv.swap p q) 1,
      (t ∘ Equiv.swap p q) 2) ::ₘ ts) (by
    rw [univ_val_eq_cons w, Multiset.map_cons, ← hrest _ (univ_val_eq_cons w)]
    refine congrArg₂ _ (by simp [tripleAt, hgw]) (Multiset.map_congr rfl fun v hv => ?_)
    have hvw : v ≠ w := Finset.ne_of_mem_erase (s := Finset.univ) (Finset.mem_def.2 hv)
    have hfix : ∀ i, g.symm (vertexEnd v i) = vertexEnd v i := fun i =>
      Equiv.swap_apply_of_ne_of_ne (by simp [hvw]) (by simp [hvw])
    simp [tripleAt, hfix])
  rw [keyClass_of_realises hK h, keyClass_of_realises (K := K')
    ((isValid_congr hl (by simp [K, K', size])).2 hK) h', hl,
    JacobiSpace.cls_rewire_swap D w hpq, smul_neg, add_neg_cancel]

/-- The weighted class is antisymmetric in the first two labels of a triple. -/
theorem keyClass_add_swap_fst (a b c : β) :
    keyClass R d ⟨(a, b, c) ::ₘ ts, ws, ls⟩ + keyClass R d ⟨(b, a, c) ::ₘ ts, ws, ls⟩ = 0 :=
  keyClass_add_swap ts ws ls (p := 0) (q := 1) (by decide) ![a, b, c]

/-- The weighted class is antisymmetric in the last two labels of a triple. -/
theorem keyClass_add_swap_snd (a b c : β) :
    keyClass R d ⟨(a, b, c) ::ₘ ts, ws, ls⟩ + keyClass R d ⟨(a, c, b) ::ₘ ts, ws, ls⟩ = 0 :=
  keyClass_add_swap ts ws ls (p := 1) (q := 2) (by decide) ![a, b, c]

/-- For each shared label the three terms of the Jacobi identity add up to zero. -/
theorem keyClass_jacobi (a b c e x : β) :
    keyClass R d ⟨(a, b, x) ::ₘ (x, c, e) ::ₘ ts, ws, ls⟩ +
      keyClass R d ⟨(c, a, x) ::ₘ (x, b, e) ::ₘ ts, ws, ls⟩ +
      keyClass R d ⟨(b, c, x) ::ₘ (x, a, e) ::ₘ ts, ws, ls⟩ = 0 := by
  classical
  set K : LabelKey X C β := ⟨(a, b, x) ::ₘ (x, c, e) ::ₘ ts, ws, ls⟩
  set K₁ : LabelKey X C β := ⟨(c, a, x) ::ₘ (x, b, e) ::ₘ ts, ws, ls⟩
  set K₂ : LabelKey X C β := ⟨(b, c, x) ::ₘ (x, a, e) ::ₘ ts, ws, ls⟩
  have hs₁ : K₁.size = K.size := by simp [K, K₁, size]
  have hs₂ : K₂.size = K.size := by simp [K, K₂, size]
  have hl₁ : K₁.labels = K.labels := by
    simp only [K, K₁, labels, Multiset.map_cons, Multiset.sum_cons]
    simp only [endLabels, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  have hl₂ : K₂.labels = K.labels := by
    simp only [K, K₂, labels, Multiset.map_cons, Multiset.sum_cons]
    simp only [endLabels, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  by_cases hK : K.IsValid d
  swap
  · rw [keyClass_of_not_isValid hK, keyClass_of_not_isValid
      (mt (isValid_congr hl₁ hs₁).1 hK), keyClass_of_not_isValid
      (mt (isValid_congr hl₂ hs₂).1 hK), add_zero, add_zero]
  obtain ⟨D, ℓ, h, -⟩ := hK.exists_realises
  obtain ⟨u, hu, hrest⟩ := exists_of_map_univ_eq_cons h.triples_eq.symm
  have hu' := hrest _ (univ_val_eq_cons u)
  obtain ⟨w, hwm, hw⟩ := Multiset.mem_map.1 (hu'.symm ▸ Multiset.mem_cons_self (x, c, e) ts)
  have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_def.2 hwm)
  set s := ((Finset.univ.erase u).erase w).val
  have huniv : Finset.univ.val = u ::ₘ w ::ₘ s := by
    rw [univ_val_eq_cons u, ← Multiset.cons_erase hwm]
    exact congrArg (fun m => u ::ₘ w ::ₘ m) (Finset.erase_val _ _).symm
  have hs : s.map (tripleAt ℓ) = ts := by
    have := hrest _ huniv
    rwa [Multiset.map_cons, hw, Multiset.cons_inj_right] at this
  simp only [tripleAt, Prod.mk.injEq] at hu hw
  obtain ⟨hu0, hu1, hu2⟩ := hu
  obtain ⟨hw0, hw1, hw2⟩ := hw
  have he : D.mate (vertexEnd u 2) = vertexEnd w 0 :=
    ((h.eq_iff _ _).1 (hu2.trans hw0.symm)).resolve_left (by simp [hwu.symm])
  set g : Equiv.Perm D.Ends := D.ihxCycle u 2 w 0
  have hg : ∀ r, g (.inr r) = .inr r := fun r => by
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  have hfix : ∀ v i, v ∈ s → g.symm (vertexEnd v i) = vertexEnd v i := fun v i hv => by
    obtain ⟨hvw, hv'⟩ := Finset.mem_erase.1 (Finset.mem_def.2 hv)
    have hvu := Finset.ne_of_mem_erase hv'
    rw [Equiv.symm_apply_eq]
    simp [g, ihxCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hvu, hvw]
  have g0 : g (vertexEnd u 0) = vertexEnd u 1 := by
    simp [g, ihxCycle, Equiv.swap_apply_def, hwu.symm]
  have g1 : g (vertexEnd u 1) = vertexEnd w 1 := by
    simp [g, ihxCycle, Equiv.swap_apply_def, hwu]
  have g2 : g (vertexEnd w 1) = vertexEnd u 0 := by
    simp [g, ihxCycle]
  have g3 : g (vertexEnd u 2) = vertexEnd u 2 := by
    simp [g, ihxCycle, Equiv.swap_apply_def, hwu.symm]
  have g4 : g (vertexEnd w 0) = vertexEnd w 0 := by
    simp [g, ihxCycle, Equiv.swap_apply_def, hwu]
  have g5 : g (vertexEnd w 2) = vertexEnd w 2 := by
    simp [g, ihxCycle, Equiv.swap_apply_def, hwu]
  have s0 := g.symm_apply_eq.2 g2.symm
  have s1 := g.symm_apply_eq.2 g0.symm
  have s2 := g.symm_apply_eq.2 g1.symm
  have s3 := g.symm_apply_eq.2 g3.symm
  have s4 := g.symm_apply_eq.2 g4.symm
  have s5 := g.symm_apply_eq.2 g5.symm
  have h₁ := h.rewire g hg (ts := (c, a, x) ::ₘ (x, b, e) ::ₘ ts) (by
    rw [huniv, Multiset.map_cons, Multiset.map_cons, ← hs]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (Multiset.map_congr rfl fun v hv => ?_))
    · simp [tripleAt, s0, s1, s3, hw1, hu0, hu2]
    · simp [tripleAt, s4, s2, s5, hw0, hu1, hw2]
    · simp [tripleAt, hfix v _ hv])
  have hgg : ∀ r, (g * g) (.inr r) = .inr r := fun r => by rw [Equiv.Perm.mul_apply, hg, hg]
  have h₂ := h.rewire (g * g) hgg (ts := (b, c, x) ::ₘ (x, a, e) ::ₘ ts) (by
    have hm : ∀ z, (g * g).symm z = g.symm (g.symm z) := fun z => rfl
    rw [huniv, Multiset.map_cons, Multiset.map_cons, ← hs]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (Multiset.map_congr rfl fun v hv => ?_))
    · simp [tripleAt, hm, s0, s1, s2, s3, hw1, hu1, hu2]
    · simp [tripleAt, hm, s1, s2, s4, s5, hw0, hu0, hw2]
    · simp [tripleAt, hm, hfix v _ hv])
  rw [keyClass_of_realises hK h, keyClass_of_realises (K := K₁)
      ((isValid_congr hl₁ hs₁).2 hK) h₁, keyClass_of_realises (K := K₂)
      ((isValid_congr hl₂ hs₂).2 hK) h₂, hl₁, hl₂, ← smul_add, ← smul_add,
    JacobiSpace.cls_ihx D hwu.symm he, smul_zero]

open scoped Classical in
/-- Summed over the label of the new vertex, the data of a merged pair of neighbouring points give
the difference of the data with the two labels in either order. -/
theorem sum_keyClass_stu (hN : 3 * d < Fintype.card β) (x : X.Component) (l₁ l₂ : List β)
    (a b : β) :
    ∑ c : β, keyClass R d ⟨(c, b, a) ::ₘ ts, Function.update ws x (l₁ ++ [c] ++ l₂), ls⟩ =
      keyClass R d ⟨ts, Function.update ws x (l₁ ++ [a, b] ++ l₂), ls⟩ -
        keyClass R d ⟨ts, Function.update ws x (l₁ ++ [b, a] ++ l₂), ls⟩ := by
  set T : LabelKey X C β := ⟨ts, Function.update ws x (l₁ ++ [a, b] ++ l₂), ls⟩
  set U : LabelKey X C β := ⟨ts, Function.update ws x (l₁ ++ [b, a] ++ l₂), ls⟩
  let S : β → LabelKey X C β := fun c =>
    ⟨(c, b, a) ::ₘ ts, Function.update ws x (l₁ ++ [c] ++ l₂), ls⟩
  show ∑ c, keyClass R d (S c) = _
  have hsum : ∀ l : List β, (∑ y, (Function.update ws x l y : Multiset β)) =
      (l : Multiset β) + ∑ y ∈ Finset.univ \ {x}, (ws y : Multiset β) := fun l => by
    simp only [Function.apply_update (fun _ (r : List β) => (r : Multiset β))]
    exact Finset.sum_update_of_mem (Finset.mem_univ x) _ _
  have hsize : ∀ l : List β, (∑ y, (Function.update ws x l y).length) =
      l.length + ∑ y ∈ Finset.univ \ {x}, (ws y).length := fun l => by
    simp only [Function.apply_update (fun _ (r : List β) => r.length)]
    exact Finset.sum_update_of_mem (Finset.mem_univ x) _ _
  have hlS : ∀ c, (S c).labels = c ::ₘ c ::ₘ T.labels := fun c => by
    simp only [S, T, labels, hsum, Multiset.map_cons, Multiset.sum_cons]
    simp only [endLabels, Multiset.insert_eq_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
      Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
    abel
  have hlU : U.labels = T.labels := by
    simp only [U, T, labels, hsum, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_nil,
      ← Multiset.singleton_add]
    abel
  have hzS : ∀ c, (S c).size = T.size := fun c => by simp [S, T, size, hsize]; omega
  have hzU : U.size = T.size := by simp [U, T, size, hsize]
  have hvalid : ∀ c, (S c).IsValid d → T.IsValid d ∧ c ∉ T.labels := fun c h => by
    have hc : c ∉ T.labels := fun hc => by
      have := h.count_eq c (by simp [hlS])
      simp [hlS, Multiset.count_eq_zero, hc] at this
    refine ⟨⟨(hzS c).symm.trans h.size_eq, fun z hz => ?_⟩, hc⟩
    have := h.count_eq z (by simp [hlS, hz])
    rwa [hlS, Multiset.count_cons_of_ne (fun e => hc (by subst e; exact hz)),
      Multiset.count_cons_of_ne (fun e => hc (by subst e; exact hz))] at this
  by_cases hT : T.IsValid d
  swap
  · rw [keyClass_of_not_isValid hT, keyClass_of_not_isValid
      (mt (isValid_congr hlU hzU).1 hT), sub_zero]
    exact Finset.sum_eq_zero fun c _ => keyClass_of_not_isValid fun h => hT (hvalid c h).1
  obtain ⟨D, ℓ, h, -⟩ := hT.exists_realises
  have hwx : List.ofFn (fun p => ℓ (pointEnd x p)) = l₁ ++ [a, b] ++ l₂ := by
    rw [← h.words_eq x]
    simp [T]
  have hlen : D.numPoints x = l₁.length + (l₂.length + 2) := by
    simpa [add_assoc] using congrArg List.length hwx
  have hp : l₁.length + 1 < D.numPoints x := by omega
  have hpt : ∀ (j : ℕ) (hj : j < D.numPoints x),
      ℓ (pointEnd x ⟨j, hj⟩) = (l₁ ++ [a, b] ++ l₂)[j]'(by simp; omega) := fun j hj => by
    have := List.getElem_of_eq hwx (i := j) (by simpa using hj)
    simpa using this
  have hpa : ℓ (pointEnd x ⟨l₁.length, by omega⟩) = a := by rw [hpt]; simp
  have hpb : ℓ (pointEnd x ⟨l₁.length + 1, hp⟩) = b := by rw [hpt]; simp
  -- the exchanged pair
  set g : Equiv.Perm D.Ends := Equiv.swap (pointEnd x ⟨l₁.length, by omega⟩)
    (pointEnd x ⟨l₁.length + 1, hp⟩)
  have hg : ∀ z, z ≠ pointEnd x ⟨l₁.length, by omega⟩ → z ≠ pointEnd x ⟨l₁.length + 1, hp⟩ →
      g.symm z = z := fun z h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hU : (D.swapPoints x l₁.length hp).HasLabelKey (fun z => ℓ (g.symm z)) U := by
    refine h.of_rewire g (h.triples_eq.trans (Multiset.map_congr rfl fun w _ => ?_)) (fun y => ?_)
      (h.legs_eq.trans (Multiset.map_congr rfl fun j _ => ?_))
    · simp [tripleAt, hg]
    · rcases eq_or_ne y x with rfl | hy
      · refine List.ext_getElem (by simp [U, hlen]; omega) fun j h₁ h₂ => ?_
        simp only [U, Function.update_self, List.getElem_ofFn]
        rcases eq_or_ne j l₁.length with rfl | hja
        · rw [show g.symm (pointEnd y ⟨l₁.length, by omega⟩) = pointEnd y ⟨l₁.length + 1, hp⟩
            from Equiv.swap_apply_left _ _, hpb]
          simp
        rcases eq_or_ne j (l₁.length + 1) with rfl | hjb
        · rw [show g.symm (pointEnd y ⟨l₁.length + 1, hp⟩) = pointEnd y ⟨l₁.length, by omega⟩
            from Equiv.swap_apply_right _ _, hpa]
          simp
        · rw [hg _ (by simp [Fin.ext_iff, hja]) (by simp [Fin.ext_iff, hjb]),
            hpt j (by simpa using h₂)]
          simp only [List.getElem_append, List.length_append, List.length_cons, List.length_nil]
          grind
      · refine (show U.words y = T.words y by simp [U, T, hy]).trans ((h.words_eq y).trans ?_)
        refine congrArg List.ofFn (funext fun j => congrArg ℓ ?_)
        rw [hg] <;> simp [Sigma.ext_iff, hy]
    · simp [hg]
  -- the merged pair, for each fresh label
  have hS : ∀ c, c ∉ T.labels → ∃ ℓ', (D.mergePoints x l₁.length hp).HasLabelKey ℓ' (S c) := by
    intro c hc
    let k' : X.Component → ℕ := fun y => if y = x then D.numPoints y - 1 else D.numPoints y
    let F : D.Ends ⊕ Fin 2 → End (D.numVertices + 1) k' D.numLegs := D.mergeEnd x l₁.length hp
    have hF : Function.Bijective F := D.mergeEnd_bijective x l₁.length hp
    let L : End (D.numVertices + 1) k' D.numLegs → β :=
      fun z => Sum.elim ℓ (fun _ => c) (Fintype.bijInv hF z)
    have hL : ∀ z, L (F z) = Sum.elim ℓ (fun _ => c) z := fun z =>
      congrArg _ (Fintype.leftInverse_bijInv hF z)
    have hne : ∀ z, ℓ z ≠ c := fun z e => hc (by
      rw [h.labels_eq]; exact Multiset.mem_map.2 ⟨z, Finset.mem_univ_val z, e⟩)
    refine ⟨L, HasLabelKey.ofBijection _ _ hF _ (fun z z' => ?_) L hL ?_ (fun y => ?_) ?_⟩
    · rcases z with z | i <;> rcases z' with z' | i'
      · simp [h.eq_iff]
      · simp [hne z]
      · simp [(hne z').symm]
      · simpa using (show ∀ i i' : Fin 2, i = i' ∨ i.rev = i' by decide) i i'
    · have e0 : vertexEnd (Fin.last _) 0 = F (.inr 0) := rfl
      have e1 : vertexEnd (Fin.last _) 1 = F (.inl (pointEnd x ⟨l₁.length + 1, hp⟩)) := by
        simp [F, mergeEnd]
      have e2 : vertexEnd (Fin.last _) 2 = F (.inl (pointEnd x ⟨l₁.length, by omega⟩)) := by
        simp [F, mergeEnd]
      rw [Fin.univ_castSuccEmb, Finset.cons_val, Multiset.map_cons, Finset.map_val,
        Multiset.map_map]
      show (c, b, a) ::ₘ ts = _
      refine congrArg₂ _ ?_ (h.triples_eq.trans (Multiset.map_congr rfl fun w _ => ?_))
      · rw [e0, e1, e2, hL, hL, hL]
        simp [hpa, hpb]
      · have e : ∀ i, vertexEnd w.castSucc i = F (.inl (vertexEnd w i)) := fun i => rfl
        simp only [Function.comp_apply, Fin.coe_castSuccEmb, tripleAt]
        rw [e, e, e, hL, hL, hL]
        rfl
    · rcases eq_or_ne y x with rfl | hy
      · refine List.ext_getElem (by simp [S, k', hlen]; omega) fun j h₁ h₂ => ?_
        simp only [S, Function.update_self, List.getElem_ofFn]
        have hj : j < D.numPoints y - 1 := by simp [S] at h₁; omega
        rcases lt_trichotomy j l₁.length with hlt | rfl | hgt
        · rw [show (pointEnd y ⟨j, by simpa [k'] using hj⟩ : End _ k' _) =
              F (.inl (pointEnd y ⟨j, by omega⟩)) by
            simp [F, mergeEnd, hlt.ne, show j ≠ l₁.length + 1 by omega,
              show ¬l₁.length + 1 < j by omega], hL, Sum.elim_inl, hpt]
          simp only [List.getElem_append, List.length_append, List.length_cons, List.length_nil]
          grind
        · rw [show (pointEnd y ⟨l₁.length, by simpa [k'] using hj⟩ : End _ k' _) = F (.inr 1) by
            simp [F, mergeEnd], hL]
          simp
        · rw [show (pointEnd y ⟨j, by simpa [k'] using hj⟩ : End _ k' _) =
              F (.inl (pointEnd y ⟨j + 1, by omega⟩)) by
            simp [F, mergeEnd, show ¬(j + 1 = l₁.length) by omega, hgt.ne',
              show l₁.length + 1 < j + 1 by omega], hL, Sum.elim_inl, hpt]
          simp only [List.getElem_append, List.length_append, List.length_cons, List.length_nil]
          grind
      · refine (show (S c).words y = T.words y by simp [S, T, hy]).trans ((h.words_eq y).trans ?_)
        refine List.ext_getElem (by simp [k', hy]) fun j h₁ h₂ => ?_
        simp only [List.getElem_ofFn]
        rw [show (pointEnd y ⟨j, by simpa using h₂⟩ : End _ k' _) =
            F (.inl (pointEnd y ⟨j, by simpa using h₁⟩)) by simp [F, mergeEnd, hy], hL]
        rfl
    · refine h.legs_eq.trans (Multiset.map_congr rfl fun j _ => congrArg (Prod.mk _) ?_)
      rw [show (legEnd j : End _ k' _) = F (.inl (legEnd j)) from rfl, hL]
      rfl
  rw [keyClass_of_realises hT h, keyClass_of_realises ((isValid_congr hlU hzU).2 hT) hU, hlU,
    ← smul_sub, ← JacobiSpace.cls_stu,
    ← Finset.sum_subset (Finset.subset_univ T.labels.toFinsetᶜ) fun c _ hc =>
      keyClass_of_not_isValid fun h' => hc (by simpa using (hvalid c h').2)]
  have hterm : ∀ c ∈ T.labels.toFinsetᶜ, keyClass R d (S c) =
      algebraMap ℚ R (1 / (Nat.descFactorial (Fintype.card β) (T.labels.toFinset.card + 1) : ℚ)) •
        JacobiSpace.cls R (D.mergePoints x l₁.length hp) := by
    intro c hc
    have hc' : c ∉ T.labels := by simpa using hc
    obtain ⟨ℓ', h'⟩ := hS c hc'
    have hv : (S c).IsValid d := ⟨(hzS c).trans hT.size_eq, fun z hz => by
      rw [hlS] at hz ⊢
      by_cases hzc : z = c
      · subst hzc
        simp [Multiset.count_eq_zero.2 hc']
      · rw [Multiset.count_cons_of_ne hzc, Multiset.count_cons_of_ne hzc]
        exact hT.count_eq z (by simpa [hzc] using hz)⟩
    rw [keyClass_of_realises hv h', hlS, Multiset.toFinset_cons, Multiset.toFinset_cons,
      Finset.insert_idem, Finset.card_insert_of_notMem (by simpa using hc')]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_compl,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul]
  refine congrArg (fun q => algebraMap ℚ R q • _) ?_
  have hm : 2 * T.labels.toFinset.card ≤ 3 * (2 * d) := by
    have hc : T.labels.card = 2 * T.labels.toFinset.card := by
      rw [← Multiset.toFinset_sum_count_eq,
        Finset.sum_congr rfl fun z hz => hT.count_eq z (Multiset.mem_toFinset.1 hz),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h3 : ∀ ts' : Multiset (β × β × β),
        (ts'.map endLabels).sum.card = 3 * ts'.card := fun ts' => by
      induction ts' using Multiset.induction with
      | empty => simp
      | cons t r ih => simp [endLabels, ih]; ring
    have hle : T.labels.card ≤ 3 * T.size := by
      simp only [labels, size, Multiset.card_add, Multiset.card_map, h3, Multiset.card_sum,
        Multiset.coe_card]
      omega
    rw [← hc, ← hT.size_eq]
    exact hle
  set m := T.labels.toFinset.card
  have hlt : m < Fintype.card β := by omega
  have h0 : ((Fintype.card β).descFactorial m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hlt.le).ne'
  have h1 : ((Fintype.card β - m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  field_simp

end LabelKey

end Canon.FiniteType
