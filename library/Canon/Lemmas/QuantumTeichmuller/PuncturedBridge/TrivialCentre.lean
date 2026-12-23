/-
Irreducible representations at a lifted triangulation on which the punctures act trivially.
-/
import Canon.Lemmas.QuantumTorus.RootOfUnity.CentralData
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Centre
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Representations at a lifted triangulation with trivial puncture scalars

Let `T` be an ideal triangulation on the Farey set of a surface of type `(g, 0, p)`, let `κ ^ 2`
be a primitive `N`-th root of unity with `N` odd and `κ ^ N = 1`.  For a cusp `c` the weight of
its orbit gives to an edge the number of ends of a lift in the orbit of `c`.  A representation
has trivial puncture scalars when the monomials of all these weights and of the weight `1` act
as the identity.  Numbers `x` on the edges whose products along these weights are `1` are the
`N`-th powers of the generators in an irreducible representation with trivial puncture scalars,
and in only one up to isomorphism (Bonahon–Liu, Theorem 21 and Lemma 39).

## Main results

* `FareySet.IdealTriangulation.exists_irreducible_trivialCentre`: existence and dimension.
* `FareySet.IdealTriangulation.exists_linearEquiv_trivialCentre`: uniqueness.
-/

open Skein Skein.QuantumTorus Surface.IdealRealization
open Surface (CornerGlued IsOfType)
open scoped Classical

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {g₀ p₀ : ℕ}
  {k : Type*} [Field k] {κ : kˣ} {N : ℕ}

omit [DecidableEq ι] in
/-- The edge form on the inner edges is given by its values on pairs of basis weights. -/
theorem edgeFormInner_eq_sum (T : IdealTriangulation G p cusp ι)
    [Fintype {j : ι // T.IsInnerEdge j}] [DecidableEq {j : ι // T.IsInnerEdge j}]
    (a b : {j : ι // T.IsInnerEdge j} → ℤ) :
    T.edgeFormInner a b =
      ∑ i, ∑ j, T.edgeFormInner (Pi.single i 1) (Pi.single j 1) * (a i * b j) := by
  conv_lhs => rw [← Finset.univ_sum_single a, ← Finset.univ_sum_single b]
  simp only [map_sum, AddMonoidHom.finsetSum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : (Pi.single i (a i) : _ → ℤ) = a i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hj : (Pi.single j (b j) : _ → ℤ) = b j • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hi, hj]
  simp only [map_zsmul, AddMonoidHom.zsmul_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- The central exponents have finite index. -/
theorem finite_quotient_centralExponents_edgeFormInner (T : IdealTriangulation G p cusp ι)
    (hκN : (κ : k) ^ N = 1) (hN : 0 < N) :
    Finite (({j : ι // T.IsInnerEdge j} → ℤ) ⧸ centralExponents κ T.edgeFormInner) := by
  have : Fintype {j : ι // T.IsInnerEdge j} := Fintype.ofFinite _
  have hκN' : κ ^ N = 1 := Units.ext (by simpa using hκN)
  have : AddGroup.FG ({j : ι // T.IsInnerEdge j} → ℤ) :=
    Module.Finite.iff_addGroup_fg.1 inferInstance
  exact finite_quotient_centralExponents (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hκN'⟩)

variable {n : ℕ} {T : IdealTriangulation G p cusp ι}
  {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {vtx : C → Quot (CornerGlued T₀.side)}

omit [Fintype ι] [DecidableEq ι] in
/-- The weight of the orbit of a cusp is the weight of the vertex under it. -/
theorem orbit_ends_eq (hvv : ∀ v v', vtx v = vtx v' ↔ ∃ g : G, g • v = v') {K : ι → ℤ} (c : C)
    (hK : ∀ (a b : C) (e : ι), T.label s(a, b) = some e →
      K e = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0))
    (a b : C) (e : ι) (he : T.label s(a, b) = some e) :
    K e = (if vtx a = vtx c then 1 else 0) + (if vtx b = vtx c then 1 else 0) := by
  have h : ∀ d, vtx d = vtx c ↔ ∃ g : G, g • c = d := fun d => by rw [eq_comm, hvv]
  rw [hK a b e he]
  simp only [h]

omit [Fintype ι] [DecidableEq ι] in
/-- Every vertex has a weight: the number of ends over it of a lift of an edge. -/
theorem exists_vertexWeight (T : IdealTriangulation G p cusp ι)
    (hvv : ∀ v v', vtx v = vtx v' ↔ ∃ g : G, g • v = v') (w : Quot (CornerGlued T₀.side)) :
    ∃ K : ι → ℤ, ∀ (a b : C) (e : ι), T.label s(a, b) = some e →
      K e = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0) := by
  have hinv : ∀ (g : G) v, vtx (g • v) = vtx v := fun g v => ((hvv v _).2 ⟨g, rfl⟩).symm
  have hex : ∀ e : ι, ∃ y : ℤ, ∀ a b : C, T.label s(a, b) = some e →
      y = (if vtx a = w then 1 else 0) + (if vtx b = w then 1 else 0) := by
    intro e
    obtain ⟨s, hs⟩ := T.exists_label_eq e
    induction s using Sym2.ind with
    | _ a₀ b₀ =>
      refine ⟨(if vtx a₀ = w then 1 else 0) + (if vtx b₀ = w then 1 else 0), fun a b hab => ?_⟩
      obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hs hab
      · rw [← g1, ← g2, hinv, hinv]
      · rw [← g1, ← g2, hinv, hinv]
        exact add_comm _ _
  choose K hK using hex
  exact ⟨K, fun a b e => hK e a b⟩

variable [IsAlgClosed k]

/-- **Existence.** Numbers with product `1` along the weight `1` and along the weights of the
orbits of cusps are the shadow of an irreducible representation with trivial puncture scalars,
of dimension `N ^ (3 g + p - 3)`. -/
theorem exists_irreducible_trivialCentre (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g₀ 0 p₀) (hgp : 2 < 2 * g₀ + p₀)
    (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N) (hκN : (κ : k) ^ N = 1) (hN : Odd N) (x : ι → k)
    (hx0 : ∀ h, x h ≠ 0) (hprod : ∏ h, x h = 1)
    (horb : ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (e : ι), T.label s(a, b) = some e →
        K e = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
      ∏ h, x h ^ K h = 1) :
    ∃ (d : ℕ) (ρ : T.InnerChekhovFock k κ →ₐ[k] Module.End k (Fin d → k)),
      Nontrivial (Fin d → k) ∧ d = N ^ (3 * g₀ + p₀ - 3) ∧
      (∀ W : Submodule k (Fin d → k), (∀ a, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ (h : ι) (hh : T.IsInnerEdge h),
        ρ (InnerChekhovFock.gen κ T h hh) ^ N = x h • 1) ∧
      ρ (e κ T.edgeFormInner 1) = 1 ∧
      ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (e : ι), T.label s(a, b) = some e →
          K e = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
        ρ (e κ T.edgeFormInner fun j => K j.1) = 1 := by
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  obtain ⟨vtx, hvtx, hsurj, hvv⟩ := h.exists_vertexMap
  have : Fintype (Quot (CornerGlued T₀.side)) := Fintype.ofFinite _
  have hall := h.isInnerEdge
  choose K hK using T.exists_vertexWeight hvv
  have hKsum : ∀ e : ι, ∑ w, K w e = 2 :=
    Surface.sum_vertexWeight (K := K) (h.ends_eq hvtx hK) T₀.side_surjective
  obtain ⟨w₀⟩ : Nonempty (Quot (CornerGlued T₀.side)) := by
    obtain ⟨a, b, c, -⟩ := T.exists_three
    exact ⟨vtx a⟩
  have : Fintype {j : ι // T.IsInnerEdge j} := Fintype.ofFinite _
  let ω := T.edgeFormInner
  let W : Option {w // w ≠ w₀} → {j : ι // T.IsInnerEdge j} → ℤ :=
    fun o j => o.elim (1 : ℤ) fun w => K w.1 j.1
  have hC : ∀ a, a ∈ centralExponents κ ω ↔
      ∃ c : Option {w // w ≠ w₀} → ℤ, ∀ j, (N : ℤ) ∣ a j - ∑ o, c o * W o j :=
    h.mem_centralExponents_iff hvtx hK hκ hN
  have hind : ∀ c : Option {w // w ≠ w₀} → ℤ, (∀ j, (N : ℤ) ∣ ∑ o, c o * W o j) →
      ∀ o, (N : ℤ) ∣ c o := h.dvd_of_forall_dvd hvtx hK hN
  have hidx := h.index_centralExponents hvtx hK hS hgp hκ hN
  have hκ' : IsPrimitiveRoot (κ ^ 2) N := by
    rw [← Units.val_pow_eq_pow_val] at hκ
    exact IsPrimitiveRoot.coe_units_iff.1 hκ
  have hκN' : κ ^ N = 1 := Units.ext (by simpa using hκN)
  have := T.finite_quotient_centralExponents_edgeFormInner hκN hN.pos
  let : LinearOrder {j : ι // T.IsInnerEdge j} :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let σ : {j : ι // T.IsInnerEdge j} → {j : ι // T.IsInnerEdge j} → ℤ :=
    fun i j => ω (Pi.single i 1) (Pi.single j 1)
  let Q : ({j : ι // T.IsInnerEdge j} → ℤ) → ℤ :=
    fun a => ∑ i, ∑ j, if i < j then σ i j * (a i * a j) else 0
  have hskew : ∀ a b, ω b a = -ω a b := fun a b => T.edgeForm_antisymm _ _
  have hQ : ∀ a b, Even (Q (a + b) - Q a - Q b - ω a b) :=
    even_weylExponent_add σ (fun i j => hskew _ _) fun a b => T.edgeFormInner_eq_sum a b
  have hQN : ∀ i, Q (Pi.single i (N : ℤ)) = 0 := fun i =>
    Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => by
      split_ifs with hl
      · rcases eq_or_ne l i with rfl | hne
        · simp [hl.ne']
        · simp [hne]
      · rfl
  let x' : {j : ι // T.IsInnerEdge j} → kˣ := fun j => Units.mk0 (x j.1) (hx0 j.1)
  let ev : {j : ι // T.IsInnerEdge j} ≃ ι := Equiv.subtypeUnivEquiv hall
  have hsign : ∀ z : ℤ, κ ^ (-((N : ℤ) ^ 2 * z)) = 1 := fun z => by
    rw [show -((N : ℤ) ^ 2 * z) = (N : ℤ) * (-((N : ℤ) * z)) by ring, zpow_mul, zpow_natCast,
      hκN', one_zpow]
  obtain ⟨d, ρ, hd, hirr, hρx, hρy⟩ := exists_irreducible_of_centralData hκ' hN hskew hC hind Q
    hQ hQN x' (fun _ => 1) fun o => by
      rw [one_pow, hsign, one_mul]
      apply Units.ext
      rw [Units.coe_prod, Units.val_one]
      simp only [Units.val_zpow_eq_zpow_val, x', Units.val_mk0]
      cases o with
      | none =>
        simp only [W, Option.elim, zpow_one]
        rw [← hprod]
        exact (ev.prod_comp x).symm
      | some w =>
        obtain ⟨c, hc⟩ := hsurj w.1
        rw [← horb c (K w.1) fun a b e he => by
          rw [hK _ a b e he, ← hc]
          simp only [eq_comm (b := vtx c), hvv]]
        exact (ev.prod_comp fun i => x i ^ K w.1 i).symm
  have hrank : Module.finrank k (Fin d → k) = N ^ (3 * g₀ + p₀ - 3) :=
    finrank_eq_of_index_eq_sq ρ hirr hidx
  rw [Module.finrank_fin_fun] at hrank
  refine ⟨d, ρ, hd, hrank, hirr, fun i hi => ?_, ?_, fun c K' hK' => ?_⟩
  · rw [← map_pow]
    exact hρx ⟨i, hi⟩
  · exact (hρy none).trans (one_smul k _)
  · -- the weights that act trivially and pair to zero
    let D : AddSubgroup ({j : ι // T.IsInnerEdge j} → ℤ) :=
      { carrier := {a | ρ (e κ ω a) = 1 ∧ ∀ b, ω a b = 0}
        zero_mem' := ⟨by simp [e_zero], fun b => by simp⟩
        add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
          ⟨by rw [e_add κ ω, map_smul, map_mul, ha, hb, ha' b, neg_zero, zpow_zero, Units.val_one,
            one_smul, one_mul],
            fun l => by rw [map_add, AddMonoidHom.add_apply, ha', hb', add_zero]⟩
        neg_mem' := fun {a} ⟨ha, ha'⟩ =>
          ⟨by simpa using apply_e_neg_eq ρ (ha' a) one_ne_zero (c := (1 : k)) (by simpa using ha),
            fun l => by rw [map_neg, AddMonoidHom.neg_apply, ha', neg_zero]⟩ }
    have hker : ∀ w b, ω (fun j => K w j.1) b = 0 := fun w b => by
      change T.edgeFormInner (fun j => K w j.1) b = 0
      rw [edgeFormInner_apply, h.edgeForm_eq]
      have hext : T.innerExtend (fun j => K w j.1) = K w :=
        funext fun i => T.innerExtend_apply _ i (hall i)
      rw [hext]
      exact Surface.edgeForm_vertexWeight_eq_zero (K := K) (h.ends_eq hvtx hK) T₀.side_le_two
        h.not_isBoundarySide w _
    have hmem : ∀ w, w ≠ w₀ → (fun j : {j : ι // T.IsInnerEdge j} => K w j.1) ∈ D := fun w hw =>
      ⟨by simpa [W] using hρy (some ⟨w, hw⟩), hker w⟩
    have hone : (1 : {j : ι // T.IsInnerEdge j} → ℤ) ∈ D := by
      refine ⟨(hρy none).trans (one_smul k _), fun b => ?_⟩
      have h2 : (1 : {j : ι // T.IsInnerEdge j} → ℤ) + 1 = ∑ w, fun j => K w j.1 := by
        funext j
        simp [Finset.sum_apply, hKsum]
      have h3 := congrArg (fun a => ω a b) h2
      simp only [map_add, AddMonoidHom.add_apply, map_sum, AddMonoidHom.finsetSum_apply, hker,
        Finset.sum_const_zero] at h3
      omega
    have hw₀ : (fun j : {j : ι // T.IsInnerEdge j} => K w₀ j.1) ∈ D := by
      have : (fun j : {j : ι // T.IsInnerEdge j} => K w₀ j.1) =
          (1 : {j : ι // T.IsInnerEdge j} → ℤ) + 1 -
            ∑ w : {w // w ≠ w₀}, fun j => K w.1 j.1 := by
        funext j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Finset.sum_apply]
        have h4 := hKsum j.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀),
          Finset.sum_subtype (p := fun w => w ≠ w₀) _ (by simp)] at h4
        omega
      rw [this]
      exact D.sub_mem (D.add_mem hone hone) (D.sum_mem fun w _ => hmem w.1 w.2)
    have hK'' : K' = K (vtx c) := funext fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      induction s using Sym2.ind with
      | _ a b => rw [orbit_ends_eq hvv c hK' a b i hs, hK _ a b i hs]
    rw [hK'']
    by_cases hw : vtx c = w₀
    · rw [hw]
      exact hw₀.1
    · exact (hmem _ hw).1

/-- **Uniqueness.** Two irreducible representations with trivial puncture scalars and the same
shadow are isomorphic. -/
theorem exists_linearEquiv_trivialCentre (T : IdealTriangulation G p cusp ι)
    (hS : IsOfType S g₀ 0 p₀)
    (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N) (hκN : (κ : k) ^ N = 1) (hN : Odd N) (x : ι → k)
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    {V' : Type*} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V'] [Nontrivial V']
    (ρ : T.InnerChekhovFock k κ →ₐ[k] Module.End k V)
    (ρ' : T.InnerChekhovFock k κ →ₐ[k] Module.End k V')
    (hirr : ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr' : ∀ W : Submodule k V', (∀ a, ∀ v ∈ W, ρ' a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hx : ∀ (h : ι) (hh : T.IsInnerEdge h),
      ρ (InnerChekhovFock.gen κ T h hh) ^ N = x h • 1)
    (hx' : ∀ (h : ι) (hh : T.IsInnerEdge h),
      ρ' (InnerChekhovFock.gen κ T h hh) ^ N = x h • 1)
    (hH : ρ (e κ T.edgeFormInner 1) = 1) (hH' : ρ' (e κ T.edgeFormInner 1) = 1)
    (hP : ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (e : ι), T.label s(a, b) = some e →
        K e = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
      ρ (e κ T.edgeFormInner fun j => K j.1) = 1)
    (hP' : ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (e : ι), T.label s(a, b) = some e →
        K e = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
      ρ' (e κ T.edgeFormInner fun j => K j.1) = 1) :
    ∃ L : V ≃ₗ[k] V', ∀ a v, L (ρ a v) = ρ' a (L v) := by
  obtain ⟨n, T₀, π, h⟩ := T.exists_isPatternUnder hS
  obtain ⟨vtx, hvtx, hsurj, hvv⟩ := h.exists_vertexMap
  have : Fintype (Quot (CornerGlued T₀.side)) := Fintype.ofFinite _
  obtain ⟨w₀⟩ : Nonempty (Quot (CornerGlued T₀.side)) := by
    obtain ⟨a, b, c, -⟩ := T.exists_three
    exact ⟨vtx a⟩
  choose K hKv using T.exists_vertexWeight hvv
  choose cw hcw using hsurj
  have hK : ∀ w (a b : C) (e : ι), T.label s(a, b) = some e → K w e =
      (if ∃ g : G, g • cw w = a then 1 else 0) + (if ∃ g : G, g • cw w = b then 1 else 0) :=
    fun w a b e he => by simp only [hKv w a b e he, ← hvv, hcw, eq_comm (b := w)]
  have : Fintype {j : ι // T.IsInnerEdge j} := Fintype.ofFinite _
  have := T.finite_quotient_centralExponents_edgeFormInner hκN hN.pos
  refine exists_linearEquiv_of_centralData (ω := T.edgeFormInner)
    (fun a b => T.edgeForm_antisymm _ _)
    (h.mem_centralExponents_iff (w₀ := w₀) hvtx hKv hκ hN) ρ hirr ρ' hirr' (fun j => x j.1)
    (fun _ => 1) (fun j => ?_) (fun o => ?_) (fun j => ?_) (fun o => ?_)
  · rw [map_pow]
    exact hx j.1 j.2
  · rw [one_smul]
    cases o with
    | none => exact hH
    | some w => exact hP (cw w.1) (K w.1) (hK w.1)
  · rw [map_pow]
    exact hx' j.1 j.2
  · rw [one_smul]
    cases o with
    | none => exact hH'
    | some w => exact hP' (cw w.1) (K w.1) (hK w.1)

end IdealTriangulation

end FareySet
