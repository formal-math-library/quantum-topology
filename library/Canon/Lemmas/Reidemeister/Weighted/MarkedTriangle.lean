/-
The reductions of marked codes under triangle moves.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Reidemeister.PatternTriple
import Canon.Lemmas.Reidemeister.Weighted.MarkedRemoval
import Canon.Lemmas.Reidemeister.Weighted.SkipSwap

/-!
# Marked codes and triangle moves

The three strands of a triangle of a marked code are strands of the link, or the lowest one is
the auxiliary strand.  In the first case the reduction makes a triangle move.  In the second case
two meetings of the path with the link pass across a crossing of the link, and the weights of the
reduction change by a gauge at that crossing.

## Main results

* `Reidemeister.Markers.keptByTriangle`: marks and planarity of the rest are kept.
* `Reidemeister.Markers.joined_triangleFlip`: the reductions are joined.
-/

namespace Reidemeister

namespace GaussCode

/-- The exchange at a triangle fixes the passages of other crossings. -/
theorem triangleSwap_apply_of_ne {C : Type*} [DecidableEq C] {x y z : C} {q : C × Bool}
    (hx : q.1 ≠ x) (hy : q.1 ≠ y) (hz : q.1 ≠ z) : triangleSwap x y z q = q := by
  have h : ∀ (c : C) (b : Bool), q.1 ≠ c → q ≠ (c, b) := fun c b h e => h (congrArg Prod.fst e)
  simp [triangleSwap, Equiv.swap_apply_of_ne_of_ne, h, hx, hy, hz]

/-- Along the strands of a planar code a colouring of the coherent directions exists: it changes
from a passage to the next and between the two passages of a crossing. -/
theorem exists_coherent {n : ℕ} (G : GaussCode (Fin n)) [G.Planar] :
    ∃ s : Fin n × Bool → Bool, (∀ q, s (G.nxt q) = !s q) ∧ ∀ c b, s (c, !b) = !s (c, b) := by
  obtain ⟨χ, h1, h2⟩ := G.isPlanar_toPD.exists_checkerboard
  have hrot := fun d => G.toPD.checkerboard_rot h1 h2 d
  have hopp := fun d => G.toPD.checkerboard_opp h1 h2 d
  refine ⟨fun q => χ (G.outDart q), fun q => ?_, fun c b => ?_⟩
  · have e : G.outDart (G.nxt q) = G.toPD.opp (G.edge (G.outDart q)) := by
      rw [edge_outDart]
      exact Prod.ext rfl (outSlot_add_two _ _)
    show χ (G.outDart (G.nxt q)) = !χ (G.outDart q)
    rw [e, hopp]
    exact h2 _
  · have e : G.outDart (c, !b) = G.toPD.rot (G.outDart (c, b)) ∨
        G.outDart (c, b) = G.toPD.rot (G.outDart (c, !b)) := by
      simp only [outDart, Diagram.PD.rot, Prod.mk.injEq, true_and]
      cases G.sgn c <;> cases b <;> decide
    show χ (G.outDart (c, !b)) = !χ (G.outDart (c, b))
    rcases e with e | e
    · rw [e, hrot]
    · rw [e, hrot, Bool.not_not]

/-- The code after a triangle move has the triangle in the opposite directions. -/
theorem IsTriangle.flipped {C : Type*} [DecidableEq C] {G : GaussCode C} {x y z : C}
    {dT dM dB : Bool} (h : G.IsTriangle x y z dT dM dB) :
    (G.triangleFlip x y z).IsTriangle x y z (!dT) (!dM) (!dB) := by
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, hs1, hs2⟩ := h
  have hn : ∀ p, (G.triangleFlip x y z).nxt p =
      triangleSwap x y z (G.nxt (triangleSwap x y z p)) := fun _ => rfl
  refine ⟨hxy, hxz, hyz, ?_, ?_, ?_, ?_, ?_⟩
  · cases dT <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
      if_true] at hT ⊢ <;> simp [hn, triangleSwap_apply hxy hxz hyz, hxy.symm, hT]
  · cases dM <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
      if_true] at hM ⊢ <;> simp [hn, triangleSwap_apply hxy hxz hyz, hxz.symm, hyz.symm, hM]
  · cases dB <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
      if_true] at hB ⊢ <;>
      simp [hn, triangleSwap_apply hxy hxz hyz, hxy.symm, hyz.symm, hxz.symm, hB]
  · show (G.sgn x != G.sgn y) = _
    rw [hs1]
    cases dM <;> cases dB <;> rfl
  · show (G.sgn x != G.sgn z) = _
    rw [hs2]
    cases dT <;> cases dB <;> rfl

end GaussCode

namespace Markers

open GaussCode

variable {Λ : Type*} [DecidableEq Λ] {μ : Markers Λ} {n : ℕ} {G : GaussCode (Fin n)}
  {hG : G.Planar} {lab : Fin n × Bool → Λ} {hlab : ∀ q, lab (G.nxt q) = lab q}
  {x y z : Fin n} {dT dM dB : Bool} {hG' : (G.triangleFlip x y z).Planar}
  {hlab' : ∀ q, lab ((G.triangleFlip x y z).nxt q) = lab q}

omit [DecidableEq Λ] in
/-- In a triangle of a marked code the upper passages belong to the link, and so does the lower
passage at `x`; the bottom strand is of the link at both crossings or is the auxiliary strand. -/
theorem triangle_kinds (htri : G.IsTriangle x y z dT dM dB)
    (hX : μ.Marks ⟨n, G, hG, lab, hlab⟩) :
    (μ.IsLink (lab (x, true)) ∧ μ.IsLink (lab (x, false)) ∧ μ.IsLink (lab (y, true)) ∧
      μ.IsLink (lab (z, true))) ∧
      ((μ.IsLink (lab (y, false)) ∧ μ.IsLink (lab (z, false))) ∨
        (lab (y, false) = μ.U ∧ lab (z, false) = μ.U)) := by
  obtain ⟨hxy, hxz, hyz, -, -, -, -, -⟩ := id htri
  have e1 : lab (y, true) = lab (x, true) := by
    simpa [triangleSwap_apply hxy hxz hyz] using htri.label_triangleSwap hlab (x, true)
  have e2 : lab (z, true) = lab (x, false) := by
    simpa [triangleSwap_apply hxy hxz hyz] using htri.label_triangleSwap hlab (x, false)
  have e3 : lab (z, false) = lab (y, false) := by
    simpa [triangleSwap_apply hxy hxz hyz, hxy.symm] using
      htri.label_triangleSwap hlab (y, false)
  have hb : μ.IsLink (lab (x, false)) := by
    by_contra hb
    rcases hX.kind z with hk | hk | ⟨hk, -⟩
    · exact hb (e2 ▸ hk.1)
    · exact hb (e2 ▸ hk.1)
    · rcases hX.kind x with hk' | hk' | hk'
      · exact hb hk'.2
      · have h1 : lab (z, true) = μ.U := e2.trans hk'.2
        rcases hk with hk | hk
        · exact μ.ne.1 (h1.symm.trans hk)
        · exact μ.ne.2.1 (h1.symm.trans hk)
      · have h1 : lab (z, true) = μ.U := e2.trans hk'.2
        rcases hk with hk | hk
        · exact μ.ne.1 (h1.symm.trans hk)
        · exact μ.ne.2.1 (h1.symm.trans hk)
  have ha : μ.IsLink (lab (x, true)) := by
    rcases hX.kind x with hk | hk | hk
    · exact hk.1
    · exact hk.1
    · exact absurd hk.2 hb.1
  refine ⟨⟨ha, hb, e1 ▸ ha, e2 ▸ hb⟩, ?_⟩
  rcases hX.kind y with hk | hk | hk
  · exact Or.inl ⟨hk.2, e3 ▸ hk.2⟩
  · exact Or.inr ⟨hk.2, e3.trans hk.2⟩
  · exact Or.inr ⟨hk.2, e3.trans hk.2⟩

omit [DecidableEq Λ] in
/-- A triangle move keeps the marks. -/
theorem marks_triangleFlip (hX : μ.Marks ⟨n, G, hG, lab, hlab⟩) :
    μ.Marks ⟨n, G.triangleFlip x y z, hG', lab, hlab'⟩ :=
  ⟨hX.kind, hX.marker⟩

omit [DecidableEq Λ] in
/-- **The path after a triangle move** is the path with the passages exchanged. -/
theorem isHitPath_triangleFlip (htri : G.IsTriangle x y z dT dM dB)
    (hX : μ.Marks ⟨n, G, hG, lab, hlab⟩) {l : List (Fin n × Bool)}
    (hl : μ.IsHitPath ⟨n, G, hG, lab, hlab⟩ l) :
    μ.IsHitPath ⟨n, G.triangleFlip x y z, hG', lab, hlab'⟩ (l.map (triangleSwap x y z)) := by
  obtain ⟨a, b, ha, hb, hp, hbl, hlink⟩ := hl
  obtain ⟨⟨h1, -, h2, h3⟩, -⟩ := triangle_kinds htri hX
  obtain ⟨hxy, hxz, hyz, -, -, -, -, -⟩ := id htri
  have hfix : ∀ c : Fin n, ¬ μ.IsLink (lab (c, true)) →
      triangleSwap x y z (c, false) = (c, false) := fun c hc =>
    triangleSwap_apply_of_ne (fun e => hc ((show c = x from e) ▸ h1))
      (fun e => hc ((show c = y from e) ▸ h2)) (fun e => hc ((show c = z from e) ▸ h3))
  have fa := hfix a fun h => h.2.1 ha.1
  have fb := hfix b fun h => h.2.2 hb.1
  have hp' := hp.conj (triangleSwap x y z)
  rw [fa, fb] at hp'
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · have hn : (G.triangleFlip x y z).nxt =
        triangleSwap x y z * G.nxt * (triangleSwap x y z)⁻¹ := by
      rw [triangleFlip_eq_conj G hxy hxz hyz]
      rfl
    change IsPath (G.triangleFlip x y z).nxt _ _ _
    rw [hn]
    exact hp'
  · rw [← fb]
    exact fun hm => hbl ((List.mem_map_of_injective (triangleSwap x y z).injective).1 hm)
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    by_cases hc : r.1 = x ∨ r.1 = y ∨ r.1 = z
    · have : (triangleSwap x y z r).1 = x ∨ (triangleSwap x y z r).1 = y ∨
          (triangleSwap x y z r).1 = z := by
        rw [triangleSwap_apply hxy hxz hyz]
        split_ifs <;> simp [hc]
      rcases this with e | e | e <;> rw [e]
      · exact h1
      · exact h2
      · exact h3
    · simp only [not_or] at hc
      rw [triangleSwap_apply_of_ne hc.1 hc.2.1 hc.2.2]
      exact hlink r hr

/-- The weights after a triangle move, at the passages of the link: those of the path at the
exchanged lower passages. -/
theorem hitWeight_triangleFlip (l : List (Fin n × Bool)) (q : Fin n × Bool) :
    μ.hitWeight ⟨n, G.triangleFlip x y z, hG', lab, hlab'⟩ (l.map (triangleSwap x y z)) q =
      if μ.IsLink (lab (q.1, true))
      then (if q.2 then altSign l ((triangleSwap x y z).symm (q.1, false)) else 0, 0)
      else (0, 1) := by
  have e : altSign (l.map (triangleSwap x y z)) (q.1, false) =
      altSign l ((triangleSwap x y z).symm (q.1, false)) := by
    conv_lhs => rw [← (triangleSwap x y z).apply_symm_apply (q.1, false)]
    exact altSign_map (triangleSwap x y z).injective l _
  simp only [hitWeight, e]

/-- **A triangle of the link.**  The code left when the auxiliary components are forgotten has a
triangle, and after its flip it is the rest of the flipped code, with the weights exchanged. -/
theorem triangle_of_link (htri : G.IsTriangle x y z dT dM dB)
    (hX : μ.Marks ⟨n, G, hG, lab, hlab⟩)
    (hyz : μ.IsLink (lab (y, false)) ∧ μ.IsLink (lab (z, false))) {k : ℕ} {g : Fin k → Fin n}
    {G₀ : GaussCode (Fin k)} (hgi : Function.Injective g)
    (hgr : ∀ c, c ∈ μ.auxList ⟨n, G, hG, lab, hlab⟩ ↔ ∀ a, g a ≠ c)
    (hgn : ∀ q, (G.killList (μ.auxList ⟨n, G, hG, lab, hlab⟩)).nxt (g q.1, q.2) =
      (g (G₀.nxt q).1, (G₀.nxt q).2))
    (hgs : ∀ a, G.sgn (g a) = G₀.sgn a) :
    ∃ x' y' z' : Fin k, (g x' = x ∧ g y' = y ∧ g z' = z) ∧
      G₀.IsTriangle x' y' z' dT dM dB ∧
      (∀ q, ((G.triangleFlip x y z).killList (μ.auxList ⟨n, G, hG, lab, hlab⟩)).nxt (g q.1, q.2) =
        (g ((G₀.triangleFlip x' y' z').nxt q).1, ((G₀.triangleFlip x' y' z').nxt q).2)) ∧
      ∀ ω' ω : Fin n × Bool → ℤ × ℤ, (∀ q, ω' (triangleSwap x y z q) = ω q) →
        (G.triangleFlip x y z).killListLoopWeight ω' (μ.auxList ⟨n, G, hG, lab, hlab⟩) =
          G.killListLoopWeight ω (μ.auxList ⟨n, G, hG, lab, hlab⟩) ∧
        ∀ q, (G.triangleFlip x y z).killListWeight ω' (μ.auxList ⟨n, G, hG, lab, hlab⟩)
            (g q.1, q.2) =
          G.killListWeight ω (μ.auxList ⟨n, G, hG, lab, hlab⟩)
            (g (triangleSwap x' y' z' q).1, (triangleSwap x' y' z' q).2) := by
  set cs := μ.auxList ⟨n, G, hG, lab, hlab⟩ with hcs
  obtain ⟨⟨hxT, hxF, hyT, hzT⟩, -⟩ := triangle_kinds htri hX
  obtain ⟨hxy, hxz, hyz', hT, hM, hB, hs1, hs2⟩ := id htri
  have hnot : x ∉ cs ∧ y ∉ cs ∧ z ∉ cs := by
    exact ⟨fun h => μ.mem_auxList.1 h ⟨hxT, hxF⟩, fun h => μ.mem_auxList.1 h ⟨hyT, hyz.1⟩,
      fun h => μ.mem_auxList.1 h ⟨hzT, hyz.2⟩⟩
  have name : ∀ c, c ∉ cs → ∃ a, g a = c := fun c hc => by
    by_contra hno
    exact hc ((hgr c).2 fun a e => hno ⟨a, e⟩)
  obtain ⟨x', hx'⟩ := name x hnot.1
  obtain ⟨y', hy'⟩ := name y hnot.2.1
  obtain ⟨z', hz'⟩ := name z hnot.2.2
  have adj : ∀ {a b : Fin k × Bool}, G.nxt (g a.1, a.2) = (g b.1, b.2) → G₀.nxt a = b := by
    intro a b hab
    have ha : ((g a.1, a.2) : Fin n × Bool) ∉ passagesOf cs := fun hm =>
      (hgr _).1 (mem_passagesOf.1 hm) a.1 rfl
    have hb : G.nxt (g a.1, a.2) ∉ passagesOf cs := by
      rw [hab]
      exact fun hm => (hgr _).1 (mem_passagesOf.1 hm) b.1 rfl
    have h := hgn a
    rw [killList_nxt, skipList_apply_of_notMem _ ha hb, hab] at h
    exact Prod.ext (hgi (congrArg Prod.fst h).symm) (congrArg Prod.snd h :).symm
  have xy : x' ≠ y' := fun e => hxy (by rw [← hx', ← hy', e])
  have xz : x' ≠ z' := fun e => hxz (by rw [← hx', ← hz', e])
  have yz : y' ≠ z' := fun e => hyz' (by rw [← hy', ← hz', e])
  have htri₀ : G₀.IsTriangle x' y' z' dT dM dB := by
    refine ⟨xy, xz, yz, ?_, ?_, ?_, ?_, ?_⟩
    · cases dT <;> exact adj (by simpa [hx', hy'] using hT)
    · cases dM <;> exact adj (by simpa [hx', hz'] using hM)
    · cases dB <;> exact adj (by simpa [hy', hz'] using hB)
    · rw [← hgs, ← hgs, hx', hy']
      exact hs1
    · rw [← hgs, ← hgs, hx', hz']
      exact hs2
  -- the exchange commutes with the naming
  set τ := triangleSwap x y z with hτ
  set τ₀ := triangleSwap x' y' z' with hτ₀
  have hcomm : ∀ q : Fin k × Bool, τ (g q.1, q.2) = (g (τ₀ q).1, (τ₀ q).2) := by
    intro q
    have hgg : ∀ (c : Fin k) (b : Bool), ((g q.1, q.2) : Fin n × Bool) = (g c, b) ↔ q = (c, b) :=
      fun c b => by simp [Prod.ext_iff, hgi.eq_iff]
    rw [hτ, hτ₀, triangleSwap_apply hxy hxz hyz' (g q.1, q.2), triangleSwap_apply xy xz yz q]
    simp only [← hx', ← hy', ← hz', hgg]
    split_ifs <;> rfl
  -- the exchange fixes what is removed
  have hfix : (passagesOf cs).map τ = passagesOf cs := by
    conv_rhs => rw [← List.map_id (passagesOf cs)]
    refine List.map_congr_left fun q hq => ?_
    have hq' := mem_passagesOf.1 hq
    exact triangleSwap_apply_of_ne (fun e => hnot.1 (e ▸ hq')) (fun e => hnot.2.1 (e ▸ hq'))
      (fun e => hnot.2.2 (e ▸ hq'))
  have hσ : ∀ p, (G.triangleFlip x y z).nxt (τ p) = τ (G.nxt p) := by
    intro p
    change τ (G.nxt (τ (τ p))) = _
    rw [hτ, triangleSwap_triangleSwap hxy hxz hyz']
  have hinv₀ : ∀ q, τ₀ (τ₀ q) = q := triangleSwap_triangleSwap xy xz yz
  have hinv : ∀ q, τ (τ q) = q := triangleSwap_triangleSwap hxy hxz hyz'
  have hswap : ∀ q : Fin k × Bool, ((g q.1, q.2) : Fin n × Bool) = τ (g (τ₀ q).1, (τ₀ q).2) :=
    fun q => by rw [← hcomm, hinv]
  refine ⟨x', y', z', ⟨hx', hy', hz'⟩, htri₀, fun q => ?_, fun ω' ω hω => ?_⟩
  · obtain ⟨e1, -, -⟩ := skipListWeight_comp (σ₀ := G.nxt) (σ := (G.triangleFlip x y z).nxt)
      τ.injective hσ (fun _ => (0 : ℤ)) (passagesOf cs)
    rw [hfix] at e1
    rw [killList_nxt, hswap q, e1, ← killList_nxt, hgn, hcomm]
    rfl
  · obtain ⟨-, e2, e3⟩ := skipListWeight_comp (σ₀ := G.nxt) (σ := (G.triangleFlip x y z).nxt)
      τ.injective hσ ω' (passagesOf cs)
    rw [hfix, show (fun q => ω' (τ q)) = ω from funext hω] at e2 e3
    refine ⟨e3, fun q => ?_⟩
    rw [killListWeight, hswap q, e2]
    rfl

/-- **The auxiliary strand at the bottom of a triangle.**  The flipped code has the same rest;
weights of opposite values at the two upper passages that are removed move across the crossing
of the link. -/
theorem triangle_of_strand (htri : G.IsTriangle x y z dT dM dB)
    (hX : μ.Marks ⟨n, G, hG, lab, hlab⟩) (hy : lab (y, false) = μ.U) (hz : lab (z, false) = μ.U) :
    let P := passagesOf (μ.auxList ⟨n, G, hG, lab, hlab⟩)
    skipList (G.triangleFlip x y z).nxt P = skipList G.nxt P ∧
      ∀ (ω₀ : Fin n × Bool → ℤ × ℤ) (e : ℤ × ℤ),
        (∀ q : Fin n × Bool, q.1 = x ∨ q.1 = y ∨ q.1 = z → ω₀ q = 0) →
        skipListLoopWeight (G.triangleFlip x y z).nxt
            (fun p => (ω₀ p + if p = (y, true) then -e else 0) +
              if p = (z, true) then - -e else 0) P =
          skipListLoopWeight G.nxt
            (fun p => (ω₀ p + if p = (y, true) then e else 0) +
              if p = (z, true) then -e else 0) P ∧
        ∀ p, p ∉ P →
          skipListWeight (G.triangleFlip x y z).nxt
              (fun p => (ω₀ p + if p = (y, true) then -e else 0) +
                if p = (z, true) then - -e else 0) P p +
            ((if skipList G.nxt P p = (x, true) then e else 0) + (if p = (x, true) then e else 0)) =
          skipListWeight G.nxt
              (fun p => (ω₀ p + if p = (y, true) then e else 0) +
                if p = (z, true) then -e else 0) P p +
            ((if skipList G.nxt P p = (x, false) then e else 0) +
              (if p = (x, false) then e else 0)) := by
  intro P
  obtain ⟨⟨hxT, hxF, hyT, hzT⟩, -⟩ := triangle_kinds htri hX
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, -, -⟩ := id htri
  have hxc : x ∉ μ.auxList ⟨n, G, hG, lab, hlab⟩ := by
    rw [mem_auxList, not_not]
    exact ⟨hxT, hxF⟩
  have hyc : y ∈ μ.auxList ⟨n, G, hG, lab, hlab⟩ := μ.mem_auxList.2 fun h => h.2.1 hy
  have hzc : z ∈ μ.auxList ⟨n, G, hG, lab, hlab⟩ := μ.mem_auxList.2 fun h => h.2.1 hz
  have hnd : P.Nodup := nodup_passagesOf (μ.nodup_auxList _)
  have hmem : ∀ (c : Fin n) (b : Bool), c ∈ μ.auxList ⟨n, G, hG, lab, hlab⟩ →
      ((c, b) : Fin n × Bool) ∈ P := fun c b hc => mem_passagesOf.2 hc
  have hxP : ∀ b, ((x, b) : Fin n × Bool) ∉ P := fun b hm => hxc (mem_passagesOf.1 hm)
  -- the three exchanges, one after the other
  set A := Equiv.swap ((y, true) : Fin n × Bool) (x, true) with hA
  set B := Equiv.swap ((z, true) : Fin n × Bool) (x, false) with hBdef
  set C := Equiv.swap ((y, false) : Fin n × Bool) (z, false) with hC
  have hflip : (G.triangleFlip x y z).nxt = A * (B * (C * G.nxt * C) * B) * A := by
    rw [triangleFlip_eq_conj G hxy hxz hyz, conj_nxt, triangleSwap, mul_inv_rev, mul_inv_rev,
      Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_inv, hA, hBdef, hC,
      Equiv.swap_comm (y, true) (x, true), Equiv.swap_comm (z, true) (x, false)]
    simp only [mul_assoc]
  have cB : ∀ q : Fin n × Bool, q ≠ (z, true) → q ≠ (x, false) → B q = q := fun q h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have cC : ∀ q : Fin n × Bool, q ≠ (y, false) → q ≠ (z, false) → C q = q := fun q h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have hC3 : G.nxt (y, false) = (z, false) ∨ G.nxt (z, false) = (y, false) := by
    cases dB
    · exact Or.inl hB
    · exact Or.inr hB
  have hB3 : (C * G.nxt * C) (z, true) = (x, false) ∨ (C * G.nxt * C) (x, false) = (z, true) := by
    cases dM
    · refine Or.inr ?_
      simp [cC, hxy, hxz, show G.nxt (x, false) = (z, true) from hM]
    · refine Or.inl ?_
      simp [cC, hxy, hxz, show G.nxt (z, true) = (x, false) from hM]
  have hA3 : (B * (C * G.nxt * C) * B) (y, true) = (x, true) ∨
      (B * (C * G.nxt * C) * B) (x, true) = (y, true) := by
    cases dT
    · refine Or.inr ?_
      simp [cB, cC, hxz, hyz, show G.nxt (x, true) = (y, true) from hT]
    · refine Or.inl ?_
      simp [cB, cC, hxz, hyz, show G.nxt (y, true) = (x, true) from hT]
  obtain ⟨sA, wA⟩ := skipList_swap (A := ℤ × ℤ) _ hA3 (by simp [hxy]) (hmem y true hyc) hnd
  obtain ⟨sB, wB⟩ := skipList_swap (A := ℤ × ℤ) _ hB3 (by simp) (hmem z true hzc) hnd
  obtain ⟨sC, wC⟩ := skipList_swap (A := ℤ × ℤ) _ hC3 (by simp [hyz.symm]) (hmem y false hyc) hnd
  rw [← hflip] at sA wA
  have hnxt : skipList (G.triangleFlip x y z).nxt P = skipList G.nxt P := sA.trans (sB.trans sC)
  refine ⟨hnxt, fun ω₀ e hzero => ?_⟩
  have key : skipListWeight (G.triangleFlip x y z).nxt ω₀ P = skipListWeight G.nxt ω₀ P ∧
      skipListLoopWeight (G.triangleFlip x y z).nxt ω₀ P = skipListLoopWeight G.nxt ω₀ P := by
    obtain ⟨a1, a2⟩ := wA ω₀ (hzero _ (Or.inr (Or.inl rfl)))
    obtain ⟨b1, b2⟩ := wB ω₀ (hzero _ (Or.inr (Or.inr rfl)))
    obtain ⟨c1, c2⟩ := wC ω₀ (hzero _ (Or.inr (Or.inl rfl)))
    exact ⟨a1.trans (b1.trans c1), a2.trans (b2.trans c2)⟩
  -- the triangle after the move
  have hT' : if !dT then (G.triangleFlip x y z).nxt (y, true) = (x, true)
      else (G.triangleFlip x y z).nxt (x, true) = (y, true) := by
    cases dT
    · change triangleSwap x y z (G.nxt (triangleSwap x y z (y, true))) = (x, true)
      simp [triangleSwap_apply hxy hxz hyz, hxy.symm, show G.nxt (x, true) = (y, true) from hT]
    · change triangleSwap x y z (G.nxt (triangleSwap x y z (x, true))) = (y, true)
      simp [triangleSwap_apply hxy hxz hyz, show G.nxt (y, true) = (x, true) from hT]
  have hM' : if !dM then (G.triangleFlip x y z).nxt (z, true) = (x, false)
      else (G.triangleFlip x y z).nxt (x, false) = (z, true) := by
    cases dM
    · change triangleSwap x y z (G.nxt (triangleSwap x y z (z, true))) = (x, false)
      simp [triangleSwap_apply hxy hxz hyz, hxz.symm, hyz.symm,
        show G.nxt (x, false) = (z, true) from hM]
    · change triangleSwap x y z (G.nxt (triangleSwap x y z (x, false))) = (z, true)
      simp [triangleSwap_apply hxy hxz hyz, show G.nxt (z, true) = (x, false) from hM]
  obtain ⟨w, t⟩ := skipListWeight_two_sides G.nxt ω₀ e (a₁ := (x, true)) (r₁ := (y, true))
    (a₂ := (x, false)) (r₂ := (z, true)) (d₁ := dT) (d₂ := dM) hT hM (hxP _) (hxP _)
    (hmem y true hyc) (hmem z true hzc) hnd
  obtain ⟨w', t'⟩ := skipListWeight_two_sides (G.triangleFlip x y z).nxt ω₀ (-e) (a₁ := (x, true))
    (r₁ := (y, true)) (a₂ := (x, false)) (r₂ := (z, true)) (d₁ := !dT) (d₂ := !dM) hT' hM'
    (hxP _) (hxP _) (hmem y true hyc) (hmem z true hzc) hnd
  refine ⟨by rw [t', t, key.2], fun p hp => ?_⟩
  rw [w' p hp, w p hp, key.1, hnxt]
  cases dT <;> cases dM <;> simp <;> split_ifs <;> abel

/-- **Marks and planarity of the rest are kept by triangle moves.** -/
theorem keptByTriangle (μ : Markers Λ) :
    KeptByTriangle fun X => μ.Marks X ∧ μ.HasPlanarRest X := by
  rintro n G hG lab hlab x y z dT dM dB htri hG' hlab' ⟨hX, k, G₀, g, hG₀, hgi, hgr, hgn, hgs⟩
  refine ⟨marks_triangleFlip hX, ?_⟩
  rcases (triangle_kinds htri hX).2 with hk | ⟨hy, hz⟩
  · obtain ⟨x', y', z', -, ht, hn, -⟩ := triangle_of_link htri hX hk hgi hgr hgn hgs
    exact ⟨k, G₀.triangleFlip x' y' z', g, have := hG₀; ht.planar_triangleFlip, hgi, hgr, hn, hgs⟩
  · refine ⟨k, G₀, g, hG₀, hgi, hgr, fun q => ?_, hgs⟩
    have h := hgn q
    change ((G.triangleFlip x y z).killList (μ.auxList ⟨n, G, hG, lab, hlab⟩)).nxt _ = _
    rw [killList_nxt] at h ⊢
    rw [(triangle_of_strand htri hX hy hz).1]
    exact h

/-- A reduction of a marked code gives a reduction of the flipped one, joined to it by a move. -/
theorem exists_move_triangleFlip (htri : G.IsTriangle x y z dT dM dB)
    (hX : μ.Marks ⟨n, G, hG, lab, hlab⟩) {W : WeightedCode ℤ}
    (hW : μ.Reduced ⟨n, G, hG, lab, hlab⟩ W) :
    ∃ W', μ.Reduced ⟨n, G.triangleFlip x y z, hG', lab, hlab'⟩ W' ∧ WeightedMove W W' := by
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, -, -⟩ := id htri
  obtain ⟨⟨hxT, hxF, hyT, hzT⟩, hcase⟩ := triangle_kinds htri hX
  obtain ⟨k, G₀, hG₀, ω₀, L₀, hL₀⟩ := W
  obtain ⟨l, g, hl, hg⟩ := hW
  have hl' := isHitPath_triangleFlip (hG' := hG') (hlab' := hlab') htri hX hl
  set ω := μ.hitWeight ⟨n, G, hG, lab, hlab⟩ l with hω
  set ω' := μ.hitWeight ⟨n, G.triangleFlip x y z, hG', lab, hlab'⟩
    (l.map (triangleSwap x y z)) with hω'
  have hsymm : ∀ q, (triangleSwap x y z).symm q = triangleSwap x y z q := fun q => by
    rw [Equiv.symm_apply_eq, triangleSwap_triangleSwap hxy hxz hyz]
  have hval : ∀ q : Fin n × Bool, ω' q = if μ.IsLink (lab (q.1, true))
      then (if q.2 then altSign l (triangleSwap x y z (q.1, false)) else 0, 0) else (0, 1) :=
    fun q => by rw [hω', hitWeight_triangleFlip, hsymm]
  have hother : ∀ q : Fin n × Bool, q.1 ≠ x → q.1 ≠ y → q.1 ≠ z → ω' q = ω q := fun q a b c => by
    rw [hval, triangleSwap_apply_of_ne (q := (q.1, false)) a b c]
    rfl
  rcases hcase with hk | ⟨hy, hz⟩
  · -- a triangle of the link
    have hzero : ∀ c : Fin n, c = x ∨ c = y ∨ c = z → ∀ b, ω (c, b) = 0 ∧ ω' (c, b) = 0 := by
      intro c hc b
      have hlink : μ.IsLinkCrossing lab c := by
        rcases hc with rfl | rfl | rfl
        · exact ⟨hxT, hxF⟩
        · exact ⟨hyT, hk.1⟩
        · exact ⟨hzT, hk.2⟩
      refine ⟨hitWeight_eq_zero hX hl (q := (c, b)) hlink, ?_⟩
      refine hitWeight_eq_zero (marks_triangleFlip hX) hl' (q := (c, b)) hlink
    have hωτ : ∀ q, ω' (triangleSwap x y z q) = ω q := by
      intro q
      by_cases hc : q.1 = x ∨ q.1 = y ∨ q.1 = z
      · have : (triangleSwap x y z q).1 = x ∨ (triangleSwap x y z q).1 = y ∨
            (triangleSwap x y z q).1 = z := by
          rw [triangleSwap_apply hxy hxz hyz]
          split_ifs <;> simp [hc]
        exact (hzero _ this _).2.trans (hzero _ hc _).1.symm
      · simp only [not_or] at hc
        rw [triangleSwap_apply_of_ne hc.1 hc.2.1 hc.2.2, hother q hc.1 hc.2.1 hc.2.2]
    obtain ⟨x', y', z', ⟨hx', hy', hz'⟩, ht, hn, hwt⟩ :=
      triangle_of_link htri hX hk hg.injective hg.range hg.nxt hg.sgn
    obtain ⟨hloop, hw⟩ := hwt ω' ω hωτ
    have hG₀' : (G₀.triangleFlip x' y' z').Planar := have := hG₀; ht.planar_triangleFlip
    refine ⟨⟨k, G₀.triangleFlip x' y' z', hG₀', fun q => ω₀ (triangleSwap x' y' z' q), L₀, hL₀⟩,
      ⟨l.map (triangleSwap x y z), g, hl', hg.nodup, hg.injective, hg.range, hn, hg.sgn,
        fun q => (hw q).trans (hg.weight _), hg.loopWeight.trans ?_⟩,
      WeightedMove.triangle G₀ hG₀ ω₀ L₀ hL₀ x' y' z' dT dM dB ht ?_ hG₀'⟩
    · rw [← hloop]
      rfl
    · intro q hq
      have hq1 : q.1 = x' ∨ q.1 = y' ∨ q.1 = z' := by
        simp only [triangleStarts, List.mem_cons, List.not_mem_nil, or_false] at hq
        cases dT <;> cases dM <;> cases dB <;> rcases hq with rfl | rfl | rfl <;> simp
      have hq2 : (G₀.nxt q).1 = x' ∨ (G₀.nxt q).1 = y' ∨ (G₀.nxt q).1 = z' := by
        obtain ⟨-, -, -, h1, h2, h3, -, -⟩ := ht
        simp only [triangleStarts, List.mem_cons, List.not_mem_nil, or_false] at hq
        cases dT <;> cases dM <;> cases dB <;> rcases hq with rfl | rfl | rfl <;>
          simp only [Bool.false_eq_true, if_false, if_true] at h1 h2 h3 ⊢ <;>
          simp [h1, h2, h3]
      have hnx : G.nxt (g q.1, q.2) = (g (G₀.nxt q).1, (G₀.nxt q).2) := by
        obtain ⟨-, -, -, h1, h2, h3, -, -⟩ := ht
        simp only [triangleStarts, List.mem_cons, List.not_mem_nil, or_false] at hq
        cases dT <;> cases dM <;> cases dB <;> rcases hq with rfl | rfl | rfl <;>
          simp only [Bool.false_eq_true, if_false, if_true] at hT hM hB h1 h2 h3 ⊢ <;>
          simp only [h1, h2, h3, hx', hy', hz', hT, hM, hB]
      refine (reduct_nxt (X := ⟨n, G, hG, lab, hlab⟩) hg (a := q) (b := G₀.nxt q) hnx).2.trans
        (congrArg Prod.fst (hzero (g q.1) ?_ q.2).1)
      rcases hq1 with e | e | e <;> simp [e, hx', hy', hz']
  · -- the strand at the bottom
    obtain ⟨a, b, haV, hbW, hpath, hbl, hlinkl⟩ := id hl
    have hend : ∀ {c : Fin n} {m : Λ}, m = μ.V ∨ m = μ.W → lab (c, true) = m →
        c ≠ y ∧ c ≠ z := by
      intro c m hm hc
      constructor <;> rintro rfl
      · rcases hm with rfl | rfl
        · exact hyT.2.1 hc
        · exact hyT.2.2 hc
      · rcases hm with rfl | rfl
        · exact hzT.2.1 hc
        · exact hzT.2.2 hc
    set e₁ := altSign l ((y, false) : Fin n × Bool) with he₁
    have hsum : e₁ + altSign l ((z, false) : Fin n × Bool) = 0 := by
      obtain ⟨ha1, ha2⟩ := hend (Or.inl rfl) haV.1
      obtain ⟨hb1, hb2⟩ := hend (Or.inr rfl) hbW.1
      cases dB
      · have e0 : G.nxt (y, false) = (z, false) := hB
        have := hpath.altSign_add_apply hbl (p := (y, false)) (by simp [Ne.symm ha1])
          (by rw [e0]; simp [Ne.symm hb2])
        rwa [e0] at this
      · have e0 : G.nxt (z, false) = (y, false) := hB
        have := hpath.altSign_add_apply hbl (p := (z, false)) (by simp [Ne.symm ha2])
          (by rw [e0]; simp [Ne.symm hb1])
        rw [e0, add_comm] at this
        exact this
    set e : ℤ × ℤ := (e₁, 0) with he
    set ω₀' : Fin n × Bool → ℤ × ℤ := fun q => if q.1 = x ∨ q.1 = y ∨ q.1 = z then 0 else ω q
      with hω₀
    have hxzero : ∀ b, ω (x, b) = 0 := fun b =>
      hitWeight_eq_zero hX hl (q := (x, b)) ⟨hxT, hxF⟩
    have hxzero' : ∀ b, ω' (x, b) = 0 := fun b =>
      hitWeight_eq_zero (marks_triangleFlip hX) hl' (q := (x, b)) ⟨hxT, hxF⟩
    have hdec : ω = fun p => (ω₀' p + if p = (y, true) then e else 0) +
        if p = (z, true) then -e else 0 := by
      funext q
      obtain ⟨c, b⟩ := q
      have hneg : altSign l ((z, false) : Fin n × Bool) = -e₁ := eq_neg_of_add_eq_zero_right hsum
      by_cases hc : c = x
      · rw [hc]
        simp [hω₀, hxzero, hxy, hxz]
      by_cases hcy : c = y
      · rw [hcy]
        simp only [hω, hω₀, he, hitWeight, if_pos hyT]
        cases b <;> simp [hyz, he₁]
      by_cases hcz : c = z
      · rw [hcz]
        simp only [hω, hω₀, he, hitWeight, if_pos hzT]
        cases b <;> simp [hyz.symm, hneg]
      simp [hω₀, hc, hcy, hcz]
    have hdec' : ω' = fun p => (ω₀' p + if p = (y, true) then -e else 0) +
        if p = (z, true) then - -e else 0 := by
      funext q
      obtain ⟨c, b⟩ := q
      have hneg : altSign l ((z, false) : Fin n × Bool) = -e₁ := eq_neg_of_add_eq_zero_right hsum
      by_cases hc : c = x
      · rw [hc]
        simp [hω₀, hxzero', hxy, hxz]
      by_cases hcy : c = y
      · rw [hcy]
        rw [hval]
        simp only [hω₀, he, if_pos hyT]
        cases b <;>
          simp [triangleSwap_apply hxy hxz hyz, hyz, hxy.symm, hneg]
      by_cases hcz : c = z
      · rw [hcz]
        rw [hval]
        simp only [hω₀, he, if_pos hzT]
        cases b <;>
          simp [triangleSwap_apply hxy hxz hyz, hyz.symm, hxz.symm, he₁]
      rw [hother _ hc hcy hcz]
      simp [hω₀, hc, hcy, hcz]
    obtain ⟨hnxt, hweights⟩ := triangle_of_strand htri hX hy hz
    obtain ⟨hloop, hw⟩ := hweights ω₀' e fun q hq => by simp [hω₀, hq]
    rw [← hdec, ← hdec'] at hloop hw
    obtain ⟨x', hx'⟩ := hg.exists_name (c := x) (by rw [mem_auxList, not_not]; exact ⟨hxT, hxF⟩)
    have := hG₀
    obtain ⟨s, hs1, hs2⟩ := G₀.exists_coherent
    set m := if s (x', true) then e₁ else -e₁ with hm
    set φ : Fin k → ℤ := fun c => if c = x' then m else 0 with hφ
    refine ⟨⟨k, G₀, hG₀, fun q => ω₀ q +
        if s q then φ (G₀.nxt q).1 - φ q.1 else φ q.1 - φ (G₀.nxt q).1, L₀, hL₀⟩,
      ⟨l.map (triangleSwap x y z), g, hl', hg.nodup, hg.injective, hg.range, fun q => ?_, hg.sgn,
        fun q => ?_, hg.loopWeight.trans ?_⟩,
      WeightedMove.gauge G₀ hG₀ ω₀ L₀ hL₀ φ s hs1 hs2⟩
    · have h := hg.nxt q
      rw [killList_nxt] at h ⊢
      change skipList (G.triangleFlip x y z).nxt
        (passagesOf (μ.auxList ⟨n, G, hG, lab, hlab⟩)) _ = _
      rw [hnxt]
      exact h
    · have hp : ((g q.1, q.2) : Fin n × Bool) ∉ passagesOf
          (μ.auxList ⟨n, G, hG, lab, hlab⟩) := fun hm =>
        hg.name_notMem q.1 (mem_passagesOf.1 hm)
      have hn : skipList G.nxt (passagesOf (μ.auxList ⟨n, G, hG, lab, hlab⟩)) (g q.1, q.2) =
          (g (G₀.nxt q).1, (G₀.nxt q).2) := by
        have := hg.nxt q
        rwa [killList_nxt] at this
      have hgg : ∀ (c : Fin k × Bool) (b : Bool),
          ((g c.1, c.2) : Fin n × Bool) = (x, b) ↔ c = (x', b) := fun c b => by
        simp [← hx', Prod.ext_iff, hg.injective.eq_iff]
      have h := hw (g q.1, q.2) hp
      have hWq : skipListWeight G.nxt ω (passagesOf (μ.auxList ⟨n, G, hG, lab, hlab⟩))
          (g q.1, q.2) = (ω₀ q, 0) :=
        hg.weight q
      simp only [hn, hgg, hWq] at h
      change skipListWeight (G.triangleFlip x y z).nxt ω'
        (passagesOf (μ.auxList ⟨n, G, hG, lab, hlab⟩)) _ = _
      have hsigned : ∀ p : Fin k × Bool, (if s p then φ p.1 else -φ p.1) =
          (if p = (x', true) then e₁ else 0) - if p = (x', false) then e₁ else 0 := by
        rintro ⟨c, d⟩
        by_cases hc : c = x'
        · rw [hc]
          have hsx : s (x', false) = !s (x', true) := hs2 x' true
          cases d <;> cases hsv : s (x', true) <;> simp [hφ, hm, hsx, hsv]
        · simp [hφ, hc]
      have hn' := hsigned (G₀.nxt q)
      have hq' := hsigned q
      rw [hs1] at hn'
      rw [eq_sub_of_add_eq h]
      refine Prod.ext ?_ ?_
      · simp only [he, Prod.fst_sub, Prod.fst_add, apply_ite Prod.fst, Prod.fst_zero]
        cases hsq : s q <;> simp [hsq] at hn' hq' ⊢ <;> omega
      · simp [he, apply_ite Prod.snd]
    · change Multiset.replicate G.loops 0 + keptWeights (skipListLoopWeight G.nxt ω
          (passagesOf (μ.auxList ⟨n, G, hG, lab, hlab⟩))) =
        Multiset.replicate G.loops 0 + keptWeights (skipListLoopWeight (G.triangleFlip x y z).nxt ω'
          (passagesOf (μ.auxList ⟨n, G, hG, lab, hlab⟩)))
      rw [hloop]

/-- **A triangle move** joins the reductions. -/
theorem joined_triangleFlip (htri : G.IsTriangle x y z dT dM dB)
    (hX : μ.Marks ⟨n, G, hG, lab, hlab⟩) :
    μ.Joined ⟨n, G, hG, lab, hlab⟩ ⟨n, G.triangleFlip x y z, hG', lab, hlab'⟩ := by
  obtain ⟨hxy, hxz, hyz, -, -, -, -, -⟩ := id htri
  refine ⟨⟨fun ⟨l, hl⟩ => ⟨_, isHitPath_triangleFlip htri hX hl⟩, fun ⟨l, hl⟩ => ?_⟩,
    fun W W₁ hW hW₁ => ?_⟩
  · -- flipping twice gives the code back
    have h2 : (G.triangleFlip x y z).triangleFlip x y z = G := by
      have e := inv_mul_cancel (triangleSwap x y z)
      rw [triangleSwap_inv hxy hxz hyz] at e
      rw [triangleFlip_eq_conj _ hxy hxz hyz, triangleFlip_eq_conj _ hxy hxz hyz, conj_conj, e,
        conj_one]
    have back : ∀ (H : GaussCode (Fin n)) (hH : H.Planar) (hl' : ∀ q, lab (H.nxt q) = lab q) m,
        H = G → μ.IsHitPath ⟨n, H, hH, lab, hl'⟩ m → μ.IsHitPath ⟨n, G, hG, lab, hlab⟩ m := by
      rintro H hH hl' m rfl h
      exact h
    have hG'' : ((G.triangleFlip x y z).triangleFlip x y z).Planar := h2.symm ▸ hG
    have hlab'' : ∀ q, lab (((G.triangleFlip x y z).triangleFlip x y z).nxt q) = lab q :=
      h2.symm ▸ hlab
    have hpath := isHitPath_triangleFlip (hG' := hG'') (hlab' := hlab'') htri.flipped
      (marks_triangleFlip (hG := hG) (hlab := hlab) (hG' := hG') (hlab' := hlab') hX) hl
    exact ⟨_, back _ hG'' hlab'' _ h2 hpath⟩
  · obtain ⟨W', hW', hmove⟩ := exists_move_triangleFlip (hG' := hG') (hlab' := hlab') htri hX hW
    exact (Relation.EqvGen.rel _ _ ⟨hmove, ⟨_, hX, hW⟩, ⟨_, marks_triangleFlip hX, hW'⟩⟩).trans
      _ _ _ (hW'.reducedChain (marks_triangleFlip hX) hW₁)

end Markers

end Reidemeister
