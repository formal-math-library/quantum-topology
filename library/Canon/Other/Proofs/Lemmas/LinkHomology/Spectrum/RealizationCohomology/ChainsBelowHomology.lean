import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.ChainsBelow

/-!
# The homology of the chains below an object of the enlarged cube

Sending an object to the fundamental chain below it, with the object in front, maps the cube
complex below an object to the complex of chains there and is an isomorphism on homology. The
cube complex contracts when a coordinate is added, so only the multiples of the fundamental chain
are not boundaries among the cycles.
-/

noncomputable section

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex
open scoped Classical

variable {n : ℕ}

/-- The degree in the cube complex: zero for the empty chain, one more than the weight otherwise. -/
def cubeDegree (o : Option (CubePlus n)) : ℕ := o.elim 0 (weight · + 1)

/-- An element of the basis of the cube complex below `top`, of degree `m`. -/
def InDegree (top : CubePlus n) (m : ℕ) (o : Option (CubePlus n)) : Prop :=
  (∀ a, o = some a → a < top) ∧ cubeDegree o = m

theorem cubeBoundary_mem (a : CubePlus n) :
    cubeBoundary (Finsupp.single (some a) 1) ∈ supportedOn (InDegree a (weight a)) := by
  obtain rfl | ⟨v, rfl⟩ := eq_star_or_vertex a
  · rw [cubeBoundary_star]
    exact single_mem_supportedOn ⟨fun a h => (Option.some_ne_none a h.symm).elim, rfl⟩ _
  rcases eq_or_ne (vertexState v).card 0 with h | h
  · rw [cubeBoundary_bot h]
    exact single_mem_supportedOn ⟨fun a h => (Option.some_ne_none a h.symm).elim, h.symm⟩ _
  rw [cubeBoundary_vertex h]
  refine sub_mem (sum_mem fun i hi => zsmul_mem (single_mem_supportedOn ?_ _) _) ?_
  · refine ⟨fun a ha => ?_, card_clearBit hi⟩
    cases ha
    exact CubePlus.vertex_lt_vertex.2 (clearBit_lt hi)
  · split_ifs with h1
    · refine single_mem_supportedOn ⟨fun a ha => ?_, h1.symm⟩ _
      cases ha
      refine lt_of_le_of_ne (.inr ⟨rfl, fun w hw => ?_⟩) fun e => nomatch e
      cases hw
      rintro rfl
      exact h (Finset.card_eq_zero.2 (vertexState_eq_empty_iff.2 rfl))
    · exact zero_mem _

theorem cubeBoundary_mem_below {top : CubePlus n} {m : ℕ} {x : Option (CubePlus n) →₀ ℤ}
    (hx : x ∈ supportedOn (InDegree top (m + 1))) :
    cubeBoundary x ∈ supportedOn (InDegree top m) := by
  refine map_mem_of_mem_supportedOn cubeBoundary (fun o ho => ?_) hx
  rcases o with - | a
  · exact absurd ho.2 (Nat.succ_ne_zero m).symm
  refine map_mem_of_mem_supportedOn (P := InDegree a (weight a)) (AddMonoidHom.id _)
    (fun z hz => single_mem_supportedOn ⟨fun b hb => (hz.1 b hb).trans (ho.1 a rfl),
      hz.2.trans (Nat.succ_injective ho.2)⟩ _) (cubeBoundary_mem a)

/-- The cube complex below an object. -/
abbrev belowComplex (top : CubePlus n) : ElementComplex where
  X m := supportedOn (InDegree top m)
  d i j := if h : j + 1 = i then (cubeBoundary.comp (AddSubgroup.subtype _)).codRestrict _
    (fun x => cubeBoundary_mem_below (top := top) (by subst h; exact x.2)) else 0
  shape _ _ h := dif_neg h
  d_d i j l x := by
    by_cases hij : j + 1 = i
    · by_cases hjl : l + 1 = j
      · rw [dif_pos hij, dif_pos hjl]
        exact Subtype.ext (cubeBoundary_cubeBoundary _)
      · rw [dif_neg hjl, AddMonoidHom.zero_apply]
    · rw [dif_neg hij, AddMonoidHom.zero_apply, map_zero]

theorem belowComplex_d (top : CubePlus n) (m : ℕ) (x : (belowComplex top).X (m + 1)) :
    ((belowComplex top).d (m + 1) m x).1 = cubeBoundary x.1 := by
  simp only [belowComplex, dif_pos]
  rfl

/-- The image of a basis element of the cube complex, given the fundamental chains of length
`p`. -/
def cubeToChainsValue (top : CubePlus n) (p : ℕ) (f : ∀ a : CubePlus n, Chain a p →₀ ℤ) :
    Option (CubePlus n) → (Chain top (p + 1) →₀ ℤ)
  | none => 0
  | some a => if h : a < top then prependHom h p (f a) else 0

/-- The fundamental chain below an object of weight `p`. -/
def fund : ∀ (p : ℕ) (a : CubePlus n), Chain a p →₀ ℤ
  | 0, a => Finsupp.single (Chain.empty a) 1
  | p + 1, a => ofValues (cubeToChainsValue a p (fund p)) (cubeBoundary (Finsupp.single (some a) 1))

/-- The map from the cube complex to the chains below an object. -/
def cubeToChains (top : CubePlus n) : ∀ m, (Option (CubePlus n) →₀ ℤ) →+ (Chain top m →₀ ℤ)
  | 0 => ofValues fun o => o.elim (Finsupp.single (Chain.empty top) 1) fun _ => 0
  | m + 1 => ofValues (cubeToChainsValue top m (fund m))

theorem cubeToChains_some {a top : CubePlus n} (h : a < top) (m : ℕ) :
    cubeToChains top (m + 1) (Finsupp.single (some a) 1) = prependHom h m (fund m a) := by
  rw [cubeToChains, ofValues_single, one_smul]
  exact dif_pos h

theorem cubeToChains_none (top : CubePlus n) :
    cubeToChains top 0 (Finsupp.single none 1) = Finsupp.single (Chain.empty top) 1 := by
  rw [cubeToChains, ofValues_single, one_smul]
  rfl

theorem cubeToChains_relax {a top : CubePlus n} (h : a < top) {m : ℕ}
    {x : Option (CubePlus n) →₀ ℤ} (hx : x ∈ supportedOn (InDegree a m)) :
    cubeToChains top m x = relaxHom h.le m (cubeToChains a m x) := by
  refine eq_of_mem_supportedOn (g := (relaxHom h.le m).comp (cubeToChains a m)) (fun o ho => ?_) hx
  rw [AddMonoidHom.comp_apply]
  rcases o with - | b
  · obtain rfl : 0 = m := ho.2
    rw [cubeToChains_none, cubeToChains_none, relaxHom_single]
    exact congrArg (Finsupp.single · 1) (Chain.eq_empty _).symm
  · obtain rfl : weight b + 1 = m := ho.2
    have hb := ho.1 b rfl
    rw [cubeToChains_some (hb.trans h), cubeToChains_some hb]
    induction fund (weight b) b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single c t =>
      simp only [prependHom_single, relaxHom_single]
      exact congrArg (Finsupp.single · t) (Subtype.ext rfl)

theorem weight_eq_zero_boundary {a : CubePlus n} (h : weight a = 0) :
    cubeBoundary (Finsupp.single (some a) 1) = Finsupp.single none 1 := by
  rcases a with - | v
  · exact cubeBoundary_star
  · exact cubeBoundary_bot h

theorem faceSum_cubeToChains : ∀ (m : ℕ) (top : CubePlus n) {x : Option (CubePlus n) →₀ ℤ},
    x ∈ supportedOn (InDegree top (m + 1)) →
      faceSum top m (cubeToChains top (m + 1) x) = cubeToChains top m (cubeBoundary x)
  | 0, top, x, hx => by
    refine eq_of_mem_supportedOn (f := (faceSum top 0).comp (cubeToChains top (0 + 1)))
      (g := (cubeToChains top 0).comp cubeBoundary) (fun o ho => ?_) hx
    rcases o with - | a
    · exact absurd ho.2 (Nat.zero_ne_one)
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, cubeToChains_some (ho.1 a rfl),
      faceSum_prependHom_zero, weight_eq_zero_boundary (Nat.succ_injective ho.2), cubeToChains_none,
      fund, relaxHom_single]
    exact congrArg (Finsupp.single · 1) (Chain.eq_empty _)
  | m + 1, top, x, hx => by
    refine eq_of_mem_supportedOn (f := (faceSum top (m + 1)).comp (cubeToChains top (m + 1 + 1)))
      (g := (cubeToChains top (m + 1)).comp cubeBoundary) (fun o ho => ?_) hx
    rcases o with - | a
    · exact absurd ho.2 (Nat.succ_ne_zero _).symm
    have hw : weight a = m + 1 := Nat.succ_injective ho.2
    have hmem := hw ▸ cubeBoundary_mem a
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, cubeToChains_some (ho.1 a rfl),
      faceSum_prependHom, cubeToChains_relax (ho.1 a rfl) hmem,
      show fund (m + 1) a = cubeToChains a (m + 1) (cubeBoundary (Finsupp.single (some a) 1))
        from rfl,
      faceSum_cubeToChains m a hmem, cubeBoundary_cubeBoundary, map_zero, map_zero, sub_zero]

theorem faceSum_fund {a : CubePlus n} {p : ℕ} (h : weight a = p + 1) :
    faceSum a p (fund (p + 1) a) = 0 := by
  rw [show fund (p + 1) a = cubeToChains a (p + 1) (cubeBoundary (Finsupp.single (some a) 1))
    from rfl, faceSum_cubeToChains p a (h ▸ cubeBoundary_mem a), cubeBoundary_cubeBoundary,
    map_zero]

/-- The comparison of the cube complex with the chains below an object. -/
def cubeToChainsMap (top : CubePlus n) : Hom (belowComplex top) (chainComplex top) where
  f m := (cubeToChains top m).comp (AddSubgroup.subtype _)
  comm i j x := by
    rcases eq_or_ne (j + 1) i with rfl | h
    · rw [show (chainComplex top).d (j + 1) j = faceSum top j from basedD_succ _ j]
      refine Eq.trans ?_ (faceSum_cubeToChains j top x.2).symm
      exact congrArg (cubeToChains top j) (belowComplex_d top j x)
    · rw [(belowComplex top).shape i j h, (chainComplex top).shape i j h]
      exact map_zero _

/-- The level of a chain: one more than the weight of its first element. -/
def chainLevel (top : CubePlus n) : ∀ m, Chain top m → ℕ
  | 0, _ => 0
  | _ + 1, c => weight (c.1 0) + 1

theorem chainLevel_erase_le {top : CubePlus n} {m : ℕ} (c : Chain top (m + 1))
    (i : Fin (m + 1)) : chainLevel top m (c.erase i) ≤ chainLevel top (m + 1) c := by
  rcases m with - | m
  · exact Nat.zero_le _
  · refine Nat.succ_le_succ ?_
    show weight (c.1 (i.succAbove 0)) ≤ _
    rcases eq_or_ne (i.succAbove 0) 0 with e | e
    · rw [e]
    · exact (weight_lt_of_lt (c.2.2 _ _ (Fin.pos_iff_ne_zero.2 e))).le

/-- The filtration by the weight of the first element. -/
def chainFiltration (top : CubePlus n) : Filtration (chainComplex top) :=
  levelFiltration (chainLevel top) fun m c => by
    rw [faceSum_single]
    exact sum_mem fun i _ => zsmul_mem (single_mem_supportedOn
      (P := fun c' => chainLevel top m c' < chainLevel top (m + 1) c + 1)
      (Nat.lt_succ_of_le (chainLevel_erase_le c i)) _) _

/-- The part of a combination of chains that has `a` in front. -/
def prependPart {a top : CubePlus n} (h : a < top) (m : ℕ) :
    (Chain top (m + 1) →₀ ℤ) →+ (Chain a m →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (Chain.prepend_injective h)

theorem prependPart_apply {a top : CubePlus n} (h : a < top) {m : ℕ}
    (x : Chain top (m + 1) →₀ ℤ) (c : Chain a m) :
    prependPart h m x c = x (Chain.prepend h c) :=
  rfl

theorem prependPart_prependHom {a top : CubePlus n} (h : a < top) {m : ℕ}
    (x : Chain a m →₀ ℤ) : prependPart h m (prependHom h m x) = x := Finsupp.ext fun c =>
  Finsupp.mapDomain_apply (Chain.prepend_injective h) x c

theorem prependHom_apply {a top : CubePlus n} (h : a < top) {m : ℕ}
    (x : Chain a m →₀ ℤ) (c : Chain top (m + 1)) :
    prependHom h m x c = if e : c.1 0 = a then
      x ⟨(c.tail).1, fun i => e ▸ c.tail.2.1 i, c.tail.2.2⟩ else 0 := by
  split_ifs with e
  · subst e
    refine (congrArg (prependHom h m x) c.prepend_tail).symm.trans ?_
    exact Finsupp.mapDomain_apply (Chain.prepend_injective h) x c.tail
  · refine Finsupp.mapDomain_of_notMem_range x c ?_
    rintro ⟨c', rfl⟩
    exact e rfl

/-- The objects of weight `p` below `top`. -/
abbrev Layer (top : CubePlus n) (p : ℕ) : Type := {a : CubePlus n // weight a = p ∧ a < top}

theorem sub_sum_prependPart_mem {top : CubePlus n} {p m : ℕ} {y : Chain top (m + 1) →₀ ℤ}
    (hy : y ∈ levelGroup (chainLevel top (m + 1)) (p + 2)) :
    y - ∑ a : Layer top p, prependHom a.2.2 m (prependPart a.2.2 m y) ∈
      levelGroup (chainLevel top (m + 1)) (p + 1) := by
  refine mem_levelGroup.2 fun c hc => ?_
  rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
  rcases eq_or_ne (weight (c.1 0)) p with e | e
  · rw [Finset.sum_eq_single ⟨c.1 0, e, c.2.1 0⟩ (fun b _ hb => ?_) (by simp)]
    · rw [prependHom_apply, dif_pos rfl, prependPart_apply]
      exact sub_eq_zero.2 (congrArg y c.prepend_tail.symm)
    · rw [prependHom_apply, dif_neg fun e' => hb (Subtype.ext e'.symm)]
  · rw [mem_levelGroup.1 hy c (show _ ≤ weight (c.1 0) + 1 by
        change p + 1 ≤ weight (c.1 0) + 1 at hc; omega),
      Finset.sum_eq_zero fun b _ => by
        rw [prependHom_apply, dif_neg fun e' : c.1 0 = b.1 => e (e' ▸ b.2.1)], sub_zero]

theorem prependPart_eq_zero {a top : CubePlus n} (h : a < top) {p m : ℕ} (ha : weight a = p)
    {x : Chain top (m + 1) →₀ ℤ} (hx : x ∈ levelGroup (chainLevel top (m + 1)) (p + 1)) :
    prependPart h m x = 0 := Finsupp.ext fun c => by
  rw [prependPart_apply, Finsupp.zero_apply]
  exact mem_levelGroup.1 hx _ (le_of_eq (congrArg (· + 1) ha.symm))

theorem prependHom_mem {a top : CubePlus n} (h : a < top) {p m : ℕ} (ha : weight a < p)
    (x : Chain a m →₀ ℤ) : prependHom h m x ∈ levelGroup (chainLevel top (m + 1)) (p + 1) :=
  mem_levelGroup.2 fun c hc => by
    rw [prependHom_apply, dif_neg]
    intro e
    change p + 1 ≤ weight (c.1 0) + 1 at hc
    rw [e] at hc
    omega

theorem relaxHom_mem {a top : CubePlus n} (h : a ≤ top) {p m : ℕ} (ha : weight a = p)
    (x : Chain a m →₀ ℤ) : relaxHom h m x ∈ levelGroup (chainLevel top m) (p + 1) := by
  refine map_mem_of_mem_supportedOn (P := fun _ => True) (relaxHom h m) (fun c _ => ?_)
    fun z hz => absurd trivial hz
  rw [relaxHom_single]
  refine single_mem_supportedOn ?_ _
  rcases m with - | m
  · exact p.succ_pos
  · exact Nat.succ_lt_succ ((weight_lt_of_lt (c.2.1 0)).trans_eq ha)

/-- The contraction of the cube complex on a basis element: setting the coordinate `j` to one. -/
def addBitValue (j : Fin n) : Option (CubePlus n) → (Option (CubePlus n) →₀ ℤ)
  | none => Finsupp.single (some CubePlus.star) 1
  | some none => 0
  | some (some u) => if j ∈ vertexState u then 0 else
      edgeSign (setBit u j) j • Finsupp.single (some (CubePlus.vertex (setBit u j))) 1

/-- The contraction of the cube complex that sets the coordinate `j` to one. -/
def addBit (j : Fin n) : (Option (CubePlus n) →₀ ℤ) →+ (Option (CubePlus n) →₀ ℤ) :=
  ofValues (addBitValue j)

theorem addBit_none (j : Fin n) : addBit j (Finsupp.single none 1) =
    Finsupp.single (some CubePlus.star) 1 := by
  rw [addBit, ofValues_single, one_smul]
  rfl

theorem addBit_star (j : Fin n) :
    addBit j (Finsupp.single (some (CubePlus.star (n := n))) 1) = 0 := by
  rw [addBit, ofValues_single, one_smul]
  rfl

theorem addBit_of_mem {j : Fin n} {u : CubeVertex n} (h : j ∈ vertexState u) :
    addBit j (Finsupp.single (some (CubePlus.vertex u)) 1) = 0 := by
  rw [addBit, ofValues_single, one_smul]
  exact if_pos h

theorem addBit_of_notMem {j : Fin n} {u : CubeVertex n} (h : j ∉ vertexState u) :
    addBit j (Finsupp.single (some (CubePlus.vertex u)) 1) =
      edgeSign (setBit u j) j • Finsupp.single (some (CubePlus.vertex (setBit u j))) 1 := by
  rw [addBit, ofValues_single, one_smul]
  exact if_neg h

theorem clearBit_setBit_self {u : CubeVertex n} {j : Fin n} (h : j ∉ vertexState u) :
    clearBit (setBit u j) j = u := vertexState_injective (by
  rw [vertexState_clearBit, vertexState_setBit, Finset.erase_insert h])

theorem setBit_clearBit_self {u : CubeVertex n} {j : Fin n} (h : j ∈ vertexState u) :
    setBit (clearBit u j) j = u := vertexState_injective (by
  rw [vertexState_setBit, vertexState_clearBit, Finset.insert_erase h])

theorem contraction_vertex (j : Fin n) (u : CubeVertex n) :
    cubeBoundary (addBit j (Finsupp.single (some (CubePlus.vertex u)) 1)) +
      addBit j (cubeBoundary (Finsupp.single (some (CubePlus.vertex u)) 1)) =
      Finsupp.single (some (CubePlus.vertex u)) 1 := by
  have hbd : (vertexState u).card ≠ 0 →
      addBit j (cubeBoundary (Finsupp.single (some (CubePlus.vertex u)) 1)) =
        ∑ i ∈ vertexState u,
          edgeSign u i • addBit j (Finsupp.single (some (CubePlus.vertex (clearBit u i))) 1) :=
    fun h => by
      rw [cubeBoundary_vertex h, map_sub, map_sum]
      simp only [map_zsmul]
      split_ifs <;> simp only [addBit_star, map_zero, sub_zero]
  by_cases hj : j ∈ vertexState u
  · rw [addBit_of_mem hj, map_zero, zero_add, hbd (Finset.card_ne_zero_of_mem hj),
      Finset.sum_eq_single j (fun i hi hij => ?_) (fun h => absurd hj h)]
    · rw [addBit_of_notMem (by simp [vertexState_clearBit]), setBit_clearBit_self hj, smul_smul,
        edgeSign_mul_self, one_smul]
    · rw [addBit_of_mem (by simp [vertexState_clearBit, hij.symm, hj]), smul_zero]
  rw [addBit_of_notMem hj, map_zsmul]
  set w := setBit u j with hw
  have hjw : j ∈ vertexState w := by simp [w, vertexState_setBit]
  have hwu : clearBit w j = u := clearBit_setBit_self hj
  have hcw : (vertexState w).card = (vertexState u).card + 1 := by
    rw [hw, vertexState_setBit, Finset.card_insert_of_notMem hj]
  rw [cubeBoundary_vertex (by omega),
    show vertexState w = insert j (vertexState u) from vertexState_setBit u j,
    Finset.sum_insert hj, hwu, zsmul_sub, zsmul_add, smul_smul, edgeSign_mul_self, one_smul,
    Finset.card_insert_of_notMem hj]
  rcases eq_or_ne (vertexState u).card 0 with h0 | h0
  · have hs : edgeSign w j = 1 := by
      simp [edgeSign, w, vertexState_setBit, Finset.card_eq_zero.1 h0, Finset.filter_singleton]
    rw [Finset.card_eq_zero.1 h0, Finset.sum_empty, cubeBoundary_bot h0, addBit_none, hs]
    simp
  rw [if_neg (by omega), hbd h0, smul_zero, sub_zero, add_assoc, Finset.smul_sum,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i hi => ?_, add_zero]
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have hiw : i ∈ vertexState w := by simp [w, vertexState_setBit, hi]
  have hcomm : setBit (clearBit u i) j = clearBit w i := Function.update_comm hij _ _ _
  rw [addBit_of_notMem (by simp [vertexState_clearBit, hj]), hcomm, smul_smul, smul_smul,
    ← add_smul]
  have hsq : edgeSign w i * edgeSign (clearBit w i) j = -(edgeSign w j * edgeSign u i) :=
    hwu ▸ edgeSign_square hiw hjw hij
  have hw1 := edgeSign_mul_self w j
  have hw2 := edgeSign_mul_self (clearBit w i) j
  have hu := edgeSign_mul_self u i
  rw [show edgeSign w j * edgeSign w i + edgeSign u i * edgeSign (clearBit w i) j = 0 by
    linear_combination (edgeSign w j * edgeSign (clearBit w i) j) * hsq -
      edgeSign w j * edgeSign w i * hw2 - edgeSign u i * edgeSign (clearBit w i) j * hw1,
    zero_smul]

theorem contraction (j : Fin n) (x : Option (CubePlus n) →₀ ℤ) :
    cubeBoundary (addBit j x) + addBit j (cubeBoundary x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
  | single o t =>
    rw [← Finsupp.smul_single_one o t, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← zsmul_add]
    congr 1
    rcases o with - | a
    · rw [addBit_none, cubeBoundary_none, map_zero, add_zero, cubeBoundary_star]
    obtain rfl | ⟨u, rfl⟩ := eq_star_or_vertex a
    · rw [addBit_star, map_zero, zero_add, cubeBoundary_star, addBit_none]
    · exact contraction_vertex j u

/-- A cycle of the cube complex below a vertex with the coordinate `j` set is a multiple of the
boundary of the vertex, in its degree, plus the boundary of an element below it. -/
theorem exists_eq_smul_add_boundary {v : CubeVertex n} {j : Fin n} (hj : j ∈ vertexState v)
    {m : ℕ} {x : Option (CubePlus n) →₀ ℤ}
    (hx : x ∈ supportedOn (InDegree (CubePlus.vertex v) m)) (hc : cubeBoundary x = 0) :
    ∃ (t : ℤ) (q : Option (CubePlus n) →₀ ℤ), (t ≠ 0 → m = (vertexState v).card) ∧
      q ∈ supportedOn (InDegree (CubePlus.vertex v) (m + 1)) ∧
      x = t • cubeBoundary (Finsupp.single (some (CubePlus.vertex v)) 1) + cubeBoundary q := by
  have hle : addBit j x ∈ supportedOn fun o : Option (CubePlus n) =>
      (∀ a, o = some a → a ≤ CubePlus.vertex v) ∧ cubeDegree o = m + 1 := by
    refine map_mem_of_mem_supportedOn (addBit j) (fun o ho => ?_) hx
    rcases o with - | a
    · obtain rfl : 0 = m := ho.2
      rw [addBit_none]
      refine single_mem_supportedOn ⟨fun a ha => ?_, rfl⟩ _
      cases ha
      refine .inr ⟨rfl, fun w hw hw0 => ?_⟩
      cases hw
      rw [vertexState_eq_empty_iff.2 hw0] at hj
      exact absurd hj (Finset.notMem_empty j)
    obtain rfl | ⟨u, rfl⟩ := eq_star_or_vertex a
    · rw [addBit_star]
      exact zero_mem _
    by_cases hju : j ∈ vertexState u
    · rw [addBit_of_mem hju]
      exact zero_mem _
    rw [addBit_of_notMem hju]
    refine zsmul_mem (single_mem_supportedOn ⟨fun a ha => ?_, ?_⟩ _) _
    · cases ha
      refine CubePlus.vertex_le_vertex.2 fun i => ?_
      rcases eq_or_ne i j with rfl | hij
      · simp [setBit, mem_vertexState.1 hj]
      · simpa [setBit, hij] using (CubePlus.vertex_lt_vertex.1 (ho.1 _ rfl)).le i
    · rw [← ho.2]
      show (vertexState (setBit u j)).card + 1 = _
      rw [vertexState_setBit, Finset.card_insert_of_notMem hju]
      rfl
  set o₀ : Option (CubePlus n) := some (CubePlus.vertex v) with ho₀
  refine ⟨addBit j x o₀, addBit j x - Finsupp.single o₀ (addBit j x o₀),
    fun ht => ?_, fun z hz => ?_, ?_⟩
  · have := (not_not.1 fun h => ht (hle o₀ h)).2
    exact (Nat.succ_injective this).symm
  · rw [Finsupp.sub_apply]
    rcases eq_or_ne z o₀ with rfl | h
    · simp
    · rw [Finsupp.single_eq_of_ne h, sub_zero]
      refine hle z fun hle' => hz ⟨fun a ha => (hle'.1 a ha).lt_of_ne fun e => h ?_, hle'.2⟩
      rw [ha, e]
  · conv_lhs => rw [← contraction j x, hc, map_zero, add_zero]
    rw [map_sub, ← map_zsmul, Finsupp.smul_single_one, add_sub_cancel]

/-- The homology below an object is generated, freely, by its fundamental chain. -/
structure HasFundamentalClass (top : CubePlus n) : Prop where
  surj : ∀ m (y : Chain top m →₀ ℤ), (chainComplex top).IsCycle y →
    ∃ t : ℤ, (t ≠ 0 → m = weight top) ∧ ∃ b, faceSum top m b = y - t • fund m top
  inj : ∀ t : ℤ, (∃ b, faceSum top (weight top) b = t • fund (weight top) top) → t = 0

/-- The layer of weight `p` of a boundary is minus the boundary of the layer. -/
theorem prependPart_faceSum {a top : CubePlus n} (h : a < top) {p m : ℕ} (ha : weight a = p)
    {y : Chain top (m + 1 + 1) →₀ ℤ}
    (hy : y ∈ levelGroup (chainLevel top (m + 1 + 1)) (p + 2)) :
    prependPart h m (faceSum top (m + 1) y) = -faceSum a m (prependPart h (m + 1) y) := by
  have hlow : ∀ z : Chain top (m + 1 + 1) →₀ ℤ,
      z ∈ levelGroup (chainLevel top (m + 1 + 1)) (p + 1) →
      prependPart h m (faceSum top (m + 1) z) = 0 := fun z hz =>
    prependPart_eq_zero h ha (map_mem_of_mem_supportedOn (faceSum top (m + 1))
      (H := levelGroup (chainLevel top (m + 1)) (p + 1))
      (fun c hc => by
        rw [faceSum_single]
        exact sum_mem fun i _ => zsmul_mem (single_mem_supportedOn
          (P := fun c' => chainLevel top (m + 1) c' < p + 1)
          ((chainLevel_erase_le c i).trans_lt hc) _) _) hz)
  conv_lhs => rw [← sub_add_cancel y (∑ b : Layer top p, prependHom b.2.2 (m + 1)
      (prependPart b.2.2 (m + 1) y)), map_add, map_add, hlow _ (sub_sum_prependPart_mem hy),
    zero_add, map_sum, map_sum]
  rw [Finset.sum_eq_single ⟨a, ha, h⟩ (fun b _ hb => ?_) (by simp)]
  · rw [faceSum_prependHom, map_sub, prependPart_eq_zero h ha (relaxHom_mem h.le ha _),
      prependPart_prependHom, zero_sub]
  · rw [faceSum_prependHom, map_sub, prependPart_eq_zero h ha (relaxHom_mem b.2.2.le b.2.1 _),
      zero_sub, neg_eq_zero]
    refine Finsupp.ext fun c => ?_
    rw [prependPart_apply, prependHom_apply, dif_neg, Finsupp.zero_apply]
    exact fun e => hb (Subtype.ext e.symm)

theorem prependPart_cubeToChains {a top : CubePlus n} (h : a < top) {p : ℕ}
    {x : Option (CubePlus n) →₀ ℤ} (hx : x ∈ supportedOn (InDegree top (p + 1))) :
    prependPart h p (cubeToChains top (p + 1) x) = x (some a) • fund p a := by
  refine eq_of_mem_supportedOn (f := (prependPart h p).comp (cubeToChains top (p + 1)))
    (g := (zmultiplesHom _ (fund p a)).comp (Finsupp.applyAddHom (some a))) (fun o ho => ?_) hx
  rcases o with - | b
  · exact absurd ho.2 (Nat.succ_ne_zero _).symm
  show prependPart h p (cubeToChains top (p + 1) (Finsupp.single (some b) 1)) =
    Finsupp.single (some b) (1 : ℤ) (some a) • fund p a
  rw [cubeToChains_some (ho.1 b rfl)]
  rcases eq_or_ne b a with rfl | hba
  · rw [prependPart_prependHom, Finsupp.single_eq_same, one_smul]
  · rw [Finsupp.single_eq_of_ne (fun e => hba (Option.some.inj e).symm), zero_smul]
    refine Finsupp.ext fun c => ?_
    rw [prependPart_apply, prependHom_apply, dif_neg, Finsupp.zero_apply]
    exact fun e => hba e.symm

/-- In a layer a cycle comes from the cube complex up to a boundary and lower terms. -/
theorem exists_sub_layer_mem {top : CubePlus n} (ih : ∀ a, a < top → HasFundamentalClass a)
    {p m : ℕ} {y : Chain top (m + 1) →₀ ℤ}
    (hy : y ∈ levelGroup (chainLevel top (m + 1)) (p + 2))
    (hdy : faceSum top m y ∈ levelGroup (chainLevel top m) (p + 1)) :
    ∃ x ∈ supportedOn (InDegree top (m + 1)), (p + 2 ≤ m + 1 → x = 0) ∧
      ∃ b ∈ levelGroup (chainLevel top (m + 1 + 1)) (p + 2),
        y - cubeToChains top (m + 1) x - faceSum top (m + 1) b ∈
          levelGroup (chainLevel top (m + 1)) (p + 1) := by
  have hcyc : ∀ a : Layer top p,
      (chainComplex a.1).IsCycle (prependPart a.2.2 m y) := by
    intro a
    rcases m with - | m
    · exact isCycle_degree_zero _
    refine isCycle_ofBasis_succ.2 ?_
    rw [← neg_eq_zero, ← prependPart_faceSum a.2.2 a.2.1 hy]
    exact prependPart_eq_zero a.2.2 a.2.1 hdy
  choose t ht b hb using fun a : Layer top p => (ih a.1 a.2.2).surj m _ (hcyc a)
  refine ⟨∑ a : Layer top p, Finsupp.single (some a.1) (t a), sum_mem fun a _ => ?_,
    fun h => Finset.sum_eq_zero fun a _ => ?_, -∑ a : Layer top p, prependHom a.2.2 (m + 1) (b a),
    neg_mem (sum_mem fun a _ => prependHom_mem a.2.2 (by have := a.2.1; omega) _), ?_⟩
  · rcases eq_or_ne (t a) 0 with h | h
    · rw [h, Finsupp.single_zero]
      exact zero_mem _
    · exact single_mem_supportedOn
        ⟨fun c hc => Option.some.inj hc ▸ a.2.2, congrArg (· + 1) (ht a h).symm⟩ _
  · rw [show t a = 0 from by_contra fun e => by have := ht a e; have := a.2.1; omega,
      Finsupp.single_zero]
  · have e : ∀ a : Layer top p, cubeToChains top (m + 1) (Finsupp.single (some a.1) (t a)) =
        prependHom a.2.2 m (t a • fund m a.1) := fun a => by
      rw [← Finsupp.smul_single_one, map_zsmul, cubeToChains_some a.2.2, map_zsmul]
    have hmem := add_mem (sub_sum_prependPart_mem hy) (sum_mem (t := Finset.univ)
      fun (a : Layer top p) _ => relaxHom_mem a.2.2.le a.2.1 (b a))
    convert hmem using 1
    simp only [map_sum, map_neg, e, faceSum_prependHom, hb, map_sub, Finset.sum_sub_distrib]
    abel

theorem isHomologyIso_cubeToChainsMap {top : CubePlus n}
    (ih : ∀ a, a < top → HasFundamentalClass a) : (cubeToChainsMap top).IsHomologyIso := by
  refine (cubeToChainsMap top).isHomologyIso_of_filtration (degreeFiltration _)
    (chainFiltration top) (fun r m s hs => ?_) (fun r m => ?_) fun r m => ?_
  · by_cases h : m < r
    · refine map_mem_of_mem_supportedOn (cubeToChains top m) (fun o ho => ?_) s.2
      rcases o with - | a
      · obtain rfl : 0 = m := ho.2
        rw [cubeToChains_none]
        exact single_mem_supportedOn (P := fun c => chainLevel top 0 c < r) h _
      · obtain rfl : weight a + 1 = m := ho.2
        rw [cubeToChains_some (ho.1 a rfl)]
        exact mem_levelGroup.2 fun c hc => mem_levelGroup.1
          (prependHom_mem (ho.1 a rfl) (Nat.lt_succ_self _) _) c (le_trans (by omega) hc)
    · simp only [degreeFiltration, if_neg h, AddSubgroup.mem_bot] at hs
      rw [hs, map_zero]
      exact zero_mem _
  · rcases m with - | m
    · intro (y : Chain top 0 →₀ ℤ) hy _
      rcases r with - | r
      · refine ⟨⟨Finsupp.single none (y (Chain.empty top)),
          single_mem_supportedOn ⟨fun a h => (Option.some_ne_none a h.symm).elim, rfl⟩ _⟩,
          ?_, 0, zero_mem _, ?_⟩
        · show _ ∈ if 0 < 0 + 1 then (⊤ : AddSubgroup ((belowComplex top).X 0)) else ⊥
          rw [if_pos Nat.one_pos]
          trivial
        · rw [map_zero, sub_zero]
          refine mem_levelGroup.2 fun c _ => ?_
          show y c - cubeToChains top 0 (Finsupp.single none (y (Chain.empty top))) c = 0
          rw [← Finsupp.smul_single_one none _, map_zsmul, cubeToChains_none, Chain.eq_empty c]
          simp
      · refine ⟨0, zero_mem _, 0, zero_mem _, ?_⟩
        rw [map_zero, map_zero, sub_zero, sub_zero]
        exact mem_levelGroup.2 fun c hc => absurd hc (Nat.not_succ_le_zero r)
    intro (y : Chain top (m + 1) →₀ ℤ) hy hdy
    rcases r with - | p
    · refine ⟨0, zero_mem _, 0, zero_mem _, ?_⟩
      rw [map_zero, map_zero, sub_zero, sub_zero]
      exact mem_levelGroup.2 fun c _ =>
        mem_levelGroup.1 hy c (Nat.succ_le_succ (Nat.zero_le _))
    obtain ⟨x, hx, hx0, b, hb, hmem⟩ :=
      exists_sub_layer_mem ih hy (ofBasis_d m y ▸ hdy m)
    refine ⟨⟨x, hx⟩, ?_, b, hb, ?_⟩
    · show _ ∈ if m + 1 < p + 1 + 1 then (⊤ : AddSubgroup ((belowComplex top).X (m + 1))) else ⊥
      split_ifs with h
      · trivial
      · exact AddSubgroup.mem_bot.2 (Subtype.ext (hx0 (not_lt.1 h)))
    · rw [show (chainComplex top).d (m + 1 + 1) (m + 1) = faceSum top (m + 1) from basedD_succ _ _]
      exact hmem
  · intro s hs b hb he
    by_cases hm : m < r
    · simp [degreeFiltration, hm]
    simp only [degreeFiltration, if_neg hm, AddSubgroup.mem_bot]
    by_cases hm' : m < r + 1
    swap
    · simp only [degreeFiltration, if_neg hm', AddSubgroup.mem_bot] at hs
      exact hs
    obtain rfl : m = r := by omega
    rw [show (chainComplex top).d (m + 1) m = faceSum top m from basedD_succ _ _] at he
    refine Subtype.ext (Finsupp.ext fun o => ?_)
    by_cases ho : InDegree top m o
    swap
    · exact s.2 o ho
    rcases m with - | p
    · rcases o with - | a
      · have h0 : (cubeToChains top 0 s.1 - faceSum top 0 b) (Chain.empty top) = 0 :=
          mem_levelGroup.1 he (Chain.empty top) (Nat.zero_le _)
        have hb0 : (b : Chain top 1 →₀ ℤ) = 0 := Finsupp.ext fun c =>
          mem_levelGroup.1 hb c (Nat.succ_le_succ (Nat.zero_le _))
        rw [hb0, map_zero, sub_zero,
          show s.1 = Finsupp.single none (s.1 none) from Finsupp.ext fun o => by
            rcases eq_or_ne o none with rfl | ho'
            · simp
            · rw [Finsupp.single_eq_of_ne ho', s.2 o]
              rintro ⟨-, h⟩
              obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 ho'
              exact Nat.succ_ne_zero _ h,
          ← Finsupp.smul_single_one none _, map_zsmul, cubeToChains_none] at h0
        simpa using h0
      · exact absurd ho.2 (Nat.succ_ne_zero _)
    rcases o with - | a
    · exact absurd ho.2 (Nat.succ_ne_zero _).symm
    have hw : weight a = p := Nat.succ_injective ho.2
    have hal := ho.1 a rfl
    have h : prependPart hal p (cubeToChains top (p + 1) s.1 - faceSum top (p + 1) b) = 0 :=
      prependPart_eq_zero hal hw he
    rw [map_sub, prependPart_cubeToChains hal s.2, prependPart_faceSum hal hw hb,
      sub_neg_eq_add] at h
    subst hw
    exact (ih a hal).inj _ ⟨_, by
      rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩

/-- Below every object the homology of the chains is generated by the fundamental chain. -/
theorem hasFundamentalClass : ∀ top : CubePlus n, HasFundamentalClass top := by
  intro top
  induction hp : weight top using Nat.strong_induction_on generalizing top with
  | _ w ih =>
    subst hp
    rcases eq_or_ne (weight top) 0 with h | h
    · refine ⟨fun m y _ => ?_, fun t ht => ?_⟩
      · rcases m with - | m
        · refine ⟨y (Chain.empty top), fun _ => h.symm, 0, ?_⟩
          rw [map_zero, fund, Finsupp.smul_single_one, eq_comm, sub_eq_zero]
          exact Finsupp.ext fun c => by simp [Chain.eq_empty c]
        · refine ⟨0, fun h' => absurd rfl h', 0, ?_⟩
          rw [map_zero, zero_smul, sub_zero]
          exact Finsupp.ext fun c => absurd c.length_le (by omega)
      · obtain ⟨b, hb⟩ := ht
        have hb0 : b = 0 := Finsupp.ext fun c => absurd c.length_le (by omega)
        rw [hb0, map_zero, h, fund, Finsupp.smul_single_one, eq_comm,
          Finsupp.single_eq_zero] at hb
        exact hb
    obtain rfl | ⟨v, rfl⟩ := eq_star_or_vertex top
    · exact absurd rfl h
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.1 h
    have hiso := isHomologyIso_cubeToChainsMap fun a ha => ih _ (weight_lt_of_lt ha) a rfl
    have hfund : cubeToChains (CubePlus.vertex v) (weight (CubePlus.vertex v))
        (cubeBoundary (Finsupp.single (some (CubePlus.vertex v)) 1)) =
        fund (weight (CubePlus.vertex v)) (CubePlus.vertex v) := by
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hp]
      rfl
    refine ⟨fun m y hy => ?_, fun t ht => ?_⟩
    · obtain ⟨s, hs, b, hb⟩ := hiso.surj y hy
      have hsc : cubeBoundary s.1 = 0 := by
        rcases m with - | m
        · refine AddSubgroup.mem_bot.1
            (map_mem_of_mem_supportedOn (H := ⊥) cubeBoundary (fun o ho => ?_) s.2)
          rcases o with - | a
          · rw [cubeBoundary_none]
            exact zero_mem _
          · exact absurd ho.2 (Nat.succ_ne_zero _)
        · rw [← belowComplex_d, hs m]
          rfl
      obtain ⟨t, q, ht, hq, hsq⟩ := exists_eq_smul_add_boundary hj s.2 hsc
      refine ⟨t, ht, b + cubeToChains _ (m + 1) q, ?_⟩
      rw [ofBasis_d] at hb
      rw [map_add, hb, faceSum_cubeToChains m _ hq]
      show y - cubeToChains _ m s.1 + _ = _
      rw [hsq, map_add, map_zsmul]
      rcases eq_or_ne t 0 with rfl | ht'
      · simp
      obtain rfl : m = weight (CubePlus.vertex v) := ht ht'
      rw [hfund]
      abel
    · obtain ⟨b, hb⟩ := ht
      have hmem := cubeBoundary_mem (CubePlus.vertex v)
      obtain ⟨q, hq⟩ := hiso.inj (t • ⟨_, hmem⟩ : (belowComplex _).X _) (fun i => Subtype.ext (by
          rcases eq_or_ne (i + 1) (weight (CubePlus.vertex v)) with hi | hi
          · simp only [belowComplex, dif_pos hi]
            show cubeBoundary (t • cubeBoundary _) = 0
            rw [map_zsmul, cubeBoundary_cubeBoundary, smul_zero]
          · rw [(belowComplex _).shape _ i hi]
            rfl))
        ⟨b, by
          rw [ofBasis_d, hb]
          show _ = cubeToChains _ _ (t • cubeBoundary _)
          rw [map_zsmul, hfund]⟩
      have hq0 : q.1 = 0 := Finsupp.ext fun o => q.2 o fun ho => by
        rcases o with - | a
        · exact absurd ho.2 (Nat.succ_ne_zero _).symm
        · exact absurd (weight_lt_of_lt (ho.1 a rfl)) (by have := Nat.succ_injective ho.2; omega)
      have h1 := congrArg Subtype.val hq
      rw [belowComplex_d, hq0, map_zero] at h1
      change 0 = t • cubeBoundary _ at h1
      rw [cubeBoundary_vertex h] at h1
      have := DFunLike.congr_fun h1 (some (CubePlus.vertex (clearBit v j)))
      rw [Finsupp.zero_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply,
        Finset.sum_eq_single j (fun i hi hij => ?_) (fun hn => absurd hj hn)] at this
      · have hstar : (if (vertexState v).card = 1 then
            Finsupp.single (some (CubePlus.star (n := n))) (1 : ℤ) else 0)
              (some (CubePlus.vertex (clearBit v j))) = 0 := by
          split_ifs
          · exact Finsupp.single_eq_of_ne fun e => nomatch Option.some.inj e
          · rfl
        rw [hstar, sub_zero, Finsupp.smul_apply, Finsupp.single_eq_same] at this
        have he := edgeSign_mul_self v j
        simp only [smul_eq_mul, mul_one] at this
        calc t = t * edgeSign v j * edgeSign v j := by rw [mul_assoc, he, mul_one]
          _ = 0 := by rw [← this, zero_mul]
      · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
        intro e
        have := congrArg vertexState (Option.some.inj (Option.some.inj e))
        rw [vertexState_clearBit, vertexState_clearBit] at this
        exact hij (Finset.erase_injOn _ (Finset.mem_coe.2 hj) (Finset.mem_coe.2 hi) this).symm

end Canon.LinkHomology.RealizationCohomology

end
