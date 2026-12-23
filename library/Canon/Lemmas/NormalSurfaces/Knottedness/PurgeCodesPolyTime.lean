/-
The parts of a purge on codes, in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CodeTools
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeCodes

/-!
# Purging on codes in polynomial time

The maps of cuts, ungluings and platings on codes write only small numbers, so edges, groups of
ports and walks round edges are followed in polynomial time. With this the ports, their components
and the maps of a collapsed group are computed in polynomial time.

## Main results

* `CompressedPattern.exists_size_le_of_isReached`, `CompressedPattern.exists_size_le_plateCode`:
  the codes met are small.
* `CompressedPattern.polyTime_portEntries`, `CompressedPattern.polyTime_recordGroup`,
  `CompressedPattern.polyTime_innerRows`.
* `CompressedPattern.isPolyTime_nodeMaps`, `CompressedPattern.polyTime_nodeMate`.
-/

namespace NormalSurfaces.Knottedness

open OrbitCount Complexity Complexity.PCode

attribute [local instance] intCode

variable {γ α : Type} [PCode γ] [PCode α]

namespace CodeMaps

/-- The five maps are computed in polynomial time. -/
structure IsPolyTime (M : γ → CodeMaps α) : Prop where
  /-- The next dart at a tail. -/
  rot : PolyTime fun p : γ × α => (M p.1).rot p.2
  /-- The same edge from the other end. -/
  flip : PolyTime fun p : γ × α => (M p.1).flip p.2
  /-- The glued dart. -/
  glue : PolyTime fun p : γ × α => (M p.1).glue p.2
  /-- The code of the kind. -/
  kind : PolyTime fun p : γ × α => (M p.1).kind p.2
  /-- The mark. -/
  mark : PolyTime fun p : γ × α => (M p.1).mark p.2

namespace IsPolyTime

variable {M : γ → CodeMaps α} {u : γ → α} (hM : IsPolyTime M)
include hM

/-- The next dart along a rim is computed in polynomial time. -/
theorem next : PolyTime fun p : γ × α => (M p.1).next p.2 :=
  hM.rot.comp (PolyTime.fst'.prodMk hM.flip)

/-- The next dart along a rim of a computed one. -/
theorem next_apply (hu : PolyTime u) : PolyTime fun c => (M c).next (u c) :=
  hM.next.comp (polyTime_id.prodMk hu)

variable [DecidableEq α] (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
include heq

/-- Whether a region has four edges is decided in polynomial time. -/
theorem isQuad (hu : PolyTime u) : PolyTime fun c => (M c).isQuad (u c) := by
  unfold CodeMaps.isQuad
  exact heq.comp ((hM.next_apply (hM.next_apply (hM.next_apply (hM.next_apply hu)))).prodMk hu)

/-- The dart of the other lake at an edge is found in polynomial time, when edges are. -/
theorem mate {bound : γ → ℕ}
    (hedge : PolyTime fun p : γ × α => (M p.1).edgeList (bound p.1) p.2) :
    PolyTime fun p : γ × α => (M p.1).mate (bound p.1) p.2 :=
  ((PolyTime.filter
    (p := fun (p : γ × α) x => !decide (x = p.2) && !decide ((M p.1).kind x = 0))
    ((heq.comp (PolyTime.snd'.prodMk PolyTime.fst'.snd)).bnot.band
      ((PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp
        (hM.kind.comp (PolyTime.fst'.fst.prodMk PolyTime.snd'))).bnot) hedge).head?.getD
    PolyTime.snd').congr fun p => by rw [CodeMaps.mate, List.headD_eq_head?_getD]

/-- Plates of computed rows keep the maps polynomial. -/
theorem plated {rows : γ → List (Option α × ℕ × Bool)} (hrows : PolyTime rows) :
    IsPolyTime fun c => (M c).plated (rows c) := by
  have hsides : PolyTime fun p : γ × PlateCode α => (rows p.1).map Prod.fst :=
    (PolyTime.map (g := fun (_ : γ) (r : Option α × ℕ × Bool) => r.1) PolyTime.snd'.fst hrows).comp
      PolyTime.fst'
  have hsucc : PolyTime fun p : γ × PlateCode α => (rows p.1).map fun r => r.2.1 :=
    (PolyTime.map (g := fun (_ : γ) (r : Option α × ℕ × Bool) => r.2.1) PolyTime.snd'.snd.fst
      hrows).comp PolyTime.fst'
  have hlines : PolyTime fun p : γ × PlateCode α => (rows p.1).map fun r => r.2.2 :=
    (PolyTime.map (g := fun (_ : γ) (r : Option α × ℕ × Bool) => r.2.2) PolyTime.snd'.snd.snd
      hrows).comp PolyTime.fst'
  have hu : PolyTime fun p : γ × PlateCode α => p.2 := PolyTime.snd'
  have hp : PolyTime fun q : (γ × PlateCode α) × α => (q.1.1, q.2) :=
    PolyTime.fst'.fst.prodMk PolyTime.snd'
  exact ⟨PlateMaps.polyTime_rotCode (hM.next.comp hp) (hM.flip.comp hp) hsucc hu,
    PlateMaps.polyTime_flipCode (hM.flip.comp hp) hsucc hu,
    PlateMaps.polyTime_glueCode heq (hM.next.comp hp) (hM.glue.comp hp) hsides hu,
    PlateMaps.polyTime_kindCode (hM.kind.comp hp) hsides hu,
    PlateMaps.polyTime_markCode (hM.mark.comp hp) hsides hsucc hlines hu⟩

end IsPolyTime

end CodeMaps

namespace CompressedPattern

variable {m : γ → CompressedPattern} {S : γ → List CutCode} {a : γ → CutCode}

/-- Whether a code is listed is decided in polynomial time. -/
theorem polyTime_codeMem {L : γ → List CutCode} (hL : PolyTime L) (ha : PolyTime a) :
    PolyTime fun c => decide (a c ∈ L c) :=
  (polyTime_decideMem polyTime_cutCodeEq hL ha).congr fun _ => decide_eq_decide.2 Iff.rfl

/-- Whether a number is listed is decided in polynomial time. -/
theorem polyTime_natMem {L : γ → List ℕ} {k : γ → ℕ} (hL : PolyTime L) (hk : PolyTime k) :
    PolyTime fun c => decide (k c ∈ L c) :=
  (polyTime_decideMem (PolyTime.natEq PolyTime.fst' PolyTime.snd') hL hk).congr fun _ =>
    decide_eq_decide.2 Iff.rfl

/-- **The codes reached in a cut from given ones are small.** -/
theorem exists_size_le_of_isReached (hm : PolyTime m) (hS : PolyTime S) :
    ∃ q : Polynomial ℕ, ∀ c b, IsReached (m c).cutSuccs (S c) b → size b ≤ q.eval (size c) := by
  obtain ⟨q, hq⟩ := exists_size_le (((polyTime_writtenBound hm).add
    (polyTime_listSum (PolyTime.map (g := fun (_ : γ) (s : CutCode) => s.2.1 + s.2.2)
      (PolyTime.snd'.snd.fst.add PolyTime.snd'.snd.snd) hS))).add (polyTime_const 1))
  refine ⟨1 + 2 * q, fun c b hb => ?_⟩
  obtain ⟨h₁, h₂⟩ := (m c).isReached_cutSuccs_le
    (B := (m c).writtenBound + ((S c).map fun s => s.2.1 + s.2.2).sum) (Nat.le_add_right _ _)
    (fun s hs => (List.single_le_sum (fun _ _ => Nat.zero_le _) (s.2.1 + s.2.2)
      (List.mem_map_of_mem (f := fun s : CutCode => s.2.1 + s.2.2) hs)).trans
        (Nat.le_add_left _ _)) hb
  have e₁ := hq c b.2.1 (h₁.trans (Nat.le_succ _))
  have e₂ := hq c b.2.2 h₂
  have e₀ : size b.1 = 1 := rfl
  simp only [size_prod, e₀, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one]
  omega

/-- The next code along a rim of the cut is computed in polynomial time. -/
theorem polyTime_cutNextCode (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).cutMaps.next (a c) :=
  polyTime_rotCode hm (polyTime_flipCode hm ha)

/-- The four edges of a region of the cut are listed in polynomial time. -/
theorem polyTime_quad (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).cutMaps.quad (a c) :=
  have h₁ := polyTime_cutNextCode hm ha
  have h₂ := polyTime_cutNextCode hm h₁
  ha.cons (h₁.cons (h₂.cons ((polyTime_cutNextCode hm h₂).cons (polyTime_const []))))

/-- Whether a region of the cut has four edges is decided in polynomial time. -/
theorem polyTime_isQuad (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).cutMaps.isQuad (a c) := by
  unfold CodeMaps.isQuad
  have h₁ := polyTime_cutNextCode hm ha
  have h₂ := polyTime_cutNextCode hm h₁
  have h₄ := polyTime_cutNextCode hm (polyTime_cutNextCode hm h₂)
  refine (polyTime_cutCodeEq.comp (h₄.prodMk ha)).congr fun c => ?_
  dsimp only

/-- Membership in the core is decided in polynomial time. -/
theorem polyTime_inCore (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).inCore (a c) :=
  polyTime_codeMem (polyTime_coreCodes hm) ha

/-- The ports are listed in polynomial time. -/
theorem polyTime_portGaps (hm : PolyTime m) : PolyTime fun c => (m c).portGaps := by
  have hm' : PolyTime fun p : γ × CutCode => m p.1 := hm.comp PolyTime.fst'
  have hsort : PolyTime fun p : γ × CutCode => decide (p.2.1 = 0) :=
    polyTime_decide_sort 0 PolyTime.snd'
  have hkind : PolyTime fun p : γ × CutCode => decide ((m p.1).kindCode p.2 = 0) :=
    (PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp (polyTime_kindCode hm' PolyTime.snd')
  have hglue : PolyTime fun p : γ × CutCode => (m p.1).glueCode p.2 :=
    polyTime_glueCode hm' PolyTime.snd'
  have hcore : PolyTime fun p : γ × CutCode => (m p.1).inCore ((m p.1).glueCode p.2) :=
    polyTime_inCore hm' hglue
  have hfilter : PolyTime fun c => (m c).coreCodes.filter fun a =>
      decide (a.1 = 0) && decide ((m c).kindCode a = 0) && !(m c).inCore ((m c).glueCode a) :=
    PolyTime.filter ((hsort.band hkind).band hcore.bnot) (polyTime_coreCodes hm)
  exact (polyTime_dedup_of_eq polyTime_placeEq
    (PolyTime.map (g := fun c a => ((m c).glueCode a).2) hglue.snd hfilter)).congr fun c => by
      simp [portGaps]

/-- The port at a dart is found in polynomial time. -/
theorem polyTime_portAt (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).portAt (a c) :=
  (polyTime_idxOf polyTime_placeEq (polyTime_portGaps hm)
      (polyTime_cutNextCode hm ha).snd).congr fun c => by
    simp only [portAt, List.idxOf]
    congr 1
    funext x
    exact Bool.eq_iff_iff.2 (by simp)

/-- **The components of the bundle at the ports are found in polynomial time.** -/
theorem polyTime_portEntries (hm : PolyTime m) : PolyTime fun c => (m c).portEntries := by
  have hm' : PolyTime fun p : γ × (ℕ × ℤ) => m p.1 := hm.comp PolyTime.fst'
  have hP := polyTime_portGaps hm'
  have hv : PolyTime fun p : γ × (ℕ × ℤ) => p.2.2 := PolyTime.snd'.snd
  have hB := polyTime_portBase hP
  have hh := polyTime_unpackHigh hB hv
  have hM := (polyTime_gapTotal hm').add (polyTime_const 1)
  exact PolyTime.map
    (g := fun c (e : ℕ × ℤ) => (e.1, portMask (m c).portGaps e.2,
      (m c).portMarks (m c).portGaps e.2, (m c).portEuler (m c).portGaps e.2))
    (PolyTime.snd'.fst.prodMk ((polyTime_unpackLow hB hv).prodMk
      ((polyTime_unpackLow hM hh).prodMk (polyTime_unpackHigh hM hh))))
    (PolyTime.filter (p := fun (_ : γ) (e : ℕ × ℤ) => decide (0 < e.1))
      (PolyTime.natLT (polyTime_const 0) PolyTime.snd'.fst)
      (polyTime_portCensus hm (polyTime_bundleExclusion hm) (polyTime_portGaps hm)))

/-- The ports of a census entry are listed in polynomial time. -/
theorem polyTime_entryPorts {e : γ → ℕ × ℕ × ℕ × ℤ} (hm : PolyTime m) (he : PolyTime e) :
    PolyTime fun c => (m c).entryPorts (e c) := by
  have hP := (polyTime_portGaps hm).length
  refine (PolyTime.filter
    (p := fun c j => decide (j < (m c).portGaps.length) && (e c).2.1.testBit j)
    (polyTime_testBit (he.comp PolyTime.fst').snd.fst PolyTime.snd' (hP.comp PolyTime.fst'))
    (PolyTime.listRange hP)).congr fun c => ?_
  refine List.filter_congr fun j hj => ?_
  simp [List.mem_range.1 hj]

/-- **The ports joined to given ones are found in polynomial time.** -/
theorem polyTime_portGroup {seeds : γ → List ℕ} (hm : PolyTime m) (hseeds : PolyTime seeds) :
    PolyTime fun c => (m c).portGroup (seeds c) := by
  have hL := PolyTime.map (g := fun c e => (m c).entryPorts e)
    (polyTime_entryPorts (hm.comp PolyTime.fst') PolyTime.snd') (polyTime_portEntries hm)
  obtain ⟨q, hq⟩ := exists_size_le ((polyTime_listSum hseeds).add (polyTime_portGaps hm).natLength)
  refine polyTime_closeList (PolyTime.natEq PolyTime.fst' PolyTime.snd')
    ((PolyTime.flatMap (g := fun (_ : γ × ℕ) (l : List ℕ) => l) PolyTime.snd'
      (PolyTime.filter (p := fun (p : γ × ℕ) l => decide (p.2 ∈ l))
        (polyTime_natMem PolyTime.snd'
          PolyTime.fst'.snd) (hL.comp PolyTime.fst'))).congr fun p => List.flatMap_id')
    (((polyTime_portGaps hm).length.append (polyTime_const [()])).congr fun c =>
      List.replicate_succ'.symm) hseeds q fun c b hb => hq c b ?_
  obtain ⟨s, hs, hr⟩ := hb
  cases hr.cases_tail with
  | inl h =>
    exact h ▸ (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hs).trans (Nat.le_add_right _ _)
  | inr h =>
    obtain ⟨x, -, hx⟩ := h
    refine le_trans ?_ (Nat.le_add_left _ _)
    obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hl).1
    exact (List.mem_range.1 (List.mem_filter.1 hbl).1).le

/-- The ports of a group are found in polynomial time. -/
theorem polyTime_recordGroup {r : γ → PurgeRecord} (hm : PolyTime m) (hr : PolyTime r) :
    PolyTime fun c => (m c).recordGroup (r c) :=
  polyTime_portGroup hm (PolyTime.map (g := fun c a => (m c).portAt a)
    (polyTime_portAt (hm.comp PolyTime.fst') PolyTime.snd') hr.snd.fst)

/-- The rows of plates numbered on are those of one plate after the other. -/
theorem plateRows_eq {β : Type*} (start : ℕ) (l : List (List β × ℕ)) :
    plateRows start l = (List.range l.length).flatMap fun i =>
      capRows (start + ((l.take i).map fun r => r.1.length + r.2).sum)
        (l.getD i ([], 0)).1 (l.getD i ([], 0)).2 := by
  induction l generalizing start with
  | nil => rfl
  | cons r rs ih =>
    rw [plateRows, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp [Nat.add_assoc]

/-- The rows of one plate are written in polynomial time. -/
theorem polyTime_capRows {β : Type} [PCode β] {start : γ → ℕ} {r : γ → List β × Fin 3}
    (hstart : PolyTime start) (hr : PolyTime r) :
    PolyTime fun c => capRows (start c) (r c).1 ((r c).2 : ℕ) := by
  have hval := PolyTime.of_fin fun k : Fin 3 => (k : ℕ)
  have hr' : PolyTime fun p : γ × ℕ => r p.1 := hr.comp PolyTime.fst'
  have hi : PolyTime fun p : γ × ℕ => p.2 := PolyTime.snd'
  have hs' : PolyTime fun p : γ × ℕ => start p.1 := hstart.comp PolyTime.fst'
  have hlen := hr'.fst.natLength.add (hval.comp hr'.snd)
  have hrange : PolyTime fun c => List.range ((r c).1.length + ((r c).2 : ℕ)) :=
    PolyTime.listRange ((hr.fst.length.append
      ((PolyTime.of_fin fun k : Fin 3 => List.replicate k.val ()).comp hr.snd)).congr fun _ =>
        List.replicate_append_replicate)
  exact PolyTime.map
    (g := fun c i => ((r c).1[i]?, start c + (i + 1) % ((r c).1.length + ((r c).2 : ℕ)),
      decide (((r c).2 : ℕ) = 2) && decide (i = (r c).1.length)))
    ((polyTime_getElem? hr'.fst hi).prodMk
      ((hs'.add ((hi.add (polyTime_const 1)).natMod hlen)).prodMk
        ((PolyTime.natEq (hval.comp hr'.snd) (polyTime_const 2)).band
          (PolyTime.natEq hi hr'.fst.natLength)))) hrange

/-- The rows of listed plates are written in polynomial time. -/
theorem polyTime_plateRows {β : Type} [PCode β] {L : γ → List (List β × Fin 3)}
    (hL : PolyTime L) :
    PolyTime fun c => plateRows 0 ((L c).map fun r => (r.1, (r.2 : ℕ))) := by
  have hval := PolyTime.of_fin fun k : Fin 3 => (k : ℕ)
  have hr : PolyTime fun p : γ × ℕ => (L p.1).getD p.2 ([], 0) :=
    PolyTime.listGetD_nat (hL.comp PolyTime.fst') PolyTime.snd' (polyTime_const _)
  have hstart : PolyTime fun p : γ × ℕ =>
      (((L p.1).take p.2).map fun r => r.1.length + (r.2 : ℕ)).sum :=
    polyTime_listSum (PolyTime.map
      (g := fun (_ : γ × ℕ) (r : List β × Fin 3) => r.1.length + (r.2 : ℕ))
      (PolyTime.snd'.fst.natLength.add (hval.comp PolyTime.snd'.snd))
      (polyTime_takeNat (hL.comp PolyTime.fst') PolyTime.snd'))
  refine (PolyTime.flatMap
    (g := fun c i => capRows (((L c).take i).map fun r => r.1.length + (r.2 : ℕ)).sum
      ((L c).getD i ([], 0)).1 (((L c).getD i ([], 0)).2 : ℕ))
    (polyTime_capRows hstart hr) (PolyTime.listRange hL.length)).congr fun c => ?_
  rw [plateRows_eq, List.length_map]
  refine List.flatMap_congr fun i hi => ?_
  simp [List.getD_eq_getElem?_getD, ← List.map_take, Function.comp_def,
    List.getElem?_eq_getElem (List.mem_range.1 hi)]

/-- **The rows of the plates of groups are written in polynomial time.** -/
theorem polyTime_innerRows {inner : γ → List PurgeRecord} (hm : PolyTime m)
    (hinner : PolyTime inner) : PolyTime fun c => (m c).innerRows (inner c) := by
  have hout : PolyTime fun p : γ × PurgeRecord => p.2.2.1.map (m p.1).glueCode :=
    PolyTime.map (g := fun (p : γ × PurgeRecord) a => (m p.1).glueCode a)
      (polyTime_glueCode (hm.comp PolyTime.fst'.fst) PolyTime.snd') PolyTime.snd'.snd.fst
  refine (polyTime_plateRows (PolyTime.map
    (g := fun c (r : PurgeRecord) => (r.2.1.map (m c).glueCode, r.2.2))
    (hout.prodMk PolyTime.snd'.snd.snd) hinner)).congr fun c => ?_
  rw [innerRows, List.map_map]
  rfl

/-- The regions of a chain are listed in polynomial time. -/
theorem polyTime_chainCodes {out : γ → List CutCode} (hm : PolyTime m) (hout : PolyTime out) :
    PolyTime fun c => (m c).chainCodes (out c) :=
  PolyTime.flatMap (g := fun c a => (m c).cutMaps.quad a)
    (polyTime_quad (hm.comp PolyTime.fst') PolyTime.snd') hout

/-- Whether a dart is at a chain is decided in polynomial time. -/
theorem polyTime_inChain {out : γ → List CutCode} (hm : PolyTime m) (hout : PolyTime out)
    (ha : PolyTime a) : PolyTime fun c => (m c).inChain (out c) (a c) :=
  (PolyTime.of_finite fun x : Bool × Bool => x.1 || x.2).comp
    ((polyTime_codeMem (polyTime_chainCodes hm hout) ha).prodMk
      (polyTime_codeMem (polyTime_chainCodes hm hout)
        (polyTime_glueCode hm ha)))

/-- The bound for edges among plates is computed in unary. -/
theorem polyTime_edgeBound {rows : γ → List (Option CutCode × ℕ × Bool)} (hm : PolyTime m)
    (hrows : PolyTime rows) :
    PolyTime fun c => List.replicate ((m c).edgeBound (rows c)) () := by
  have hinner : PolyTime fun c => List.replicate (4 * (rows c).length + 2) () :=
    ((PolyTime.flatMap (g := fun (_ : γ) (_ : Option CutCode × ℕ × Bool) => List.replicate 4 ())
      (polyTime_const _) hrows).append (polyTime_const [(), ()])).congr fun c =>
        List.eq_replicate_iff.2 ⟨by simp [List.length_flatMap]; omega, fun _ _ => rfl⟩
  exact (PolyTime.flatMap (g := fun c (_ : Unit) => List.replicate (4 * (rows c).length + 2) ())
    (hinner.comp PolyTime.fst')
    ((polyTime_table hm).length.append (polyTime_const [()]))).congr fun c =>
      List.eq_replicate_iff.2
        ⟨by simp [List.length_flatMap, edgeBound, Nat.add_mul], fun _ _ => rfl⟩

/-- An entry of a list of numbers is at most their sum. -/
private theorem getD_zero_le_sum (L : List ℕ) (i : ℕ) : L.getD i 0 ≤ L.sum := by
  rcases lt_or_ge i L.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]
    exact Nat.zero_le _

/-- An entry read from a list of options is among its values. -/
private theorem mem_filterMap_id_of_getD {β : Type*} {L : List (Option β)} {i : ℕ} {b : β}
    (hb : L.getD i none = some b) : b ∈ L.filterMap id := by
  rcases lt_or_ge i L.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi] at hb
    exact List.mem_filterMap.2 ⟨_, List.getElem_mem hi, hb⟩
  · rw [List.getD_eq_default _ _ hi] at hb
    simp at hb

/-- **The codes met along edges among plates are small.** The gluing may stop at ungluings. -/
theorem exists_size_le_plateCode {rows : γ → List (Option CutCode × ℕ × Bool)}
    {glue : γ → CutCode → CutCode} {seeds : γ → List (PlateCode CutCode)} (hm : PolyTime m)
    (hrows : PolyTime rows) (hseeds : PolyTime seeds)
    (hglue : ∀ c a, glue c a = a ∨ glue c a = (m c).glueCode a) :
    ∃ q : Polynomial ℕ, ∀ c u,
      IsReached (fun v => [PlateMaps.flipCode ((rows c).map fun r => r.2.1) (m c).flipCode v,
        PlateMaps.glueCode (m c).cutMaps.next ((rows c).map Prod.fst) (glue c) v]) (seeds c) u →
      size u ≤ q.eval (size c) := by
  have hcorner : PolyTime fun c =>
      PlateMaps.cornerList (m c).cutMaps.next ((rows c).map Prod.fst) :=
    PlateMaps.polyTime_cornerList (next := fun c => (m c).cutMaps.next)
      (polyTime_cutNextCode (hm.comp PolyTime.fst') PolyTime.snd')
      (PolyTime.map (g := fun (_ : γ) (r : Option CutCode × ℕ × Bool) => r.1) PolyTime.snd'.fst
        hrows)
  let S : γ → List CutCode := fun c =>
    (seeds c).filterMap Prod.fst ++
      (PlateMaps.cornerList (m c).cutMaps.next ((rows c).map Prod.fst)).filterMap id
  obtain ⟨q₁, hq₁⟩ := exists_size_le_of_isReached (S := S) hm
    ((polyTime_filterMap (g := fun (_ : γ) (u : PlateCode CutCode) => u.1) PolyTime.snd'.fst
      hseeds).append
      (polyTime_filterMap (g := fun (_ : γ) (o : Option CutCode) => id o) PolyTime.snd' hcorner))
  obtain ⟨q₂, hq₂⟩ := exists_size_le
    ((((polyTime_listSum (PolyTime.map (g := fun (_ : γ) (u : PlateCode CutCode) => u.2.1)
      PolyTime.snd'.snd.fst hseeds)).add (polyTime_listSum (PolyTime.map
        (g := fun (_ : γ) (r : Option CutCode × ℕ × Bool) => r.2.1) PolyTime.snd'.snd.fst
          hrows))).add hrows.natLength).add hcorner.natLength)
  refine ⟨q₁ + q₂ + 2, fun c u hu => ?_⟩
  suffices H : (∀ a, u.1 = some a → IsReached (m c).cutSuccs (S c) a) ∧
      u.2.1 ≤ ((seeds c).map fun v => v.2.1).sum + ((rows c).map fun r => r.2.1).sum +
        (rows c).length +
          (PlateMaps.cornerList (m c).cutMaps.next ((rows c).map Prod.fst)).length by
    obtain ⟨o, i, k⟩ := u
    have e₂ := hq₂ c i H.2
    have e₀ : size k = 1 := rfl
    have e₁ : size o ≤ q₁.eval (size c) + 1 := by
      cases o with
      | none => exact Nat.zero_le _
      | some a =>
        refine le_trans (le_of_eq ?_) (Nat.add_le_add_right (hq₁ c a (H.1 a rfl)) 1)
        change (none :: (enc a).map some).length = _
        rw [List.length_cons, List.length_map]
        rfl
    simp only [size_prod, e₀, Polynomial.eval_add, Polynomial.eval_ofNat]
    omega
  obtain ⟨s, hs, hr⟩ := hu
  induction hr with
  | refl =>
    refine ⟨fun a ha => ⟨a, ?_, .refl⟩, ?_⟩
    · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨s, hs, ha⟩)
    · exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun v : PlateCode CutCode => v.2.1) hs)).trans (by omega)
  | @tail v w _ hw ih =>
    obtain ⟨o, i, k⟩ := v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hstep : ∀ a b, o = some a → b = (m c).flipCode a ∨ b = glue c a →
        IsReached (m c).cutSuccs (S c) b := fun a b ha hb => by
      obtain ⟨t, ht, hta⟩ := ih.1 a ha
      rcases hb with rfl | rfl
      · exact ⟨t, ht, hta.tail (by simp [cutSuccs])⟩
      · rcases hglue c a with e | e <;> rw [e]
        · exact ⟨t, ht, hta⟩
        · exact ⟨t, ht, hta.tail (by simp [cutSuccs])⟩
    rcases hw with rfl | rfl
    · cases o with
      | some a =>
        exact ⟨fun b hb => hstep a b rfl (Or.inl (Option.some.inj hb).symm), Nat.zero_le _⟩
      | none =>
        refine ⟨fun b hb => by simp [PlateMaps.flipCode] at hb, ?_⟩
        have h₁ := getD_zero_le_sum ((rows c).map fun r => r.2.1) i
        have h₂ : ((rows c).map fun r => r.2.1).idxOf i ≤ (rows c).length :=
          List.idxOf_le_length.trans (le_of_eq (List.length_map _))
        have h₃ := ih.2
        simp only [PlateMaps.flipCode, PlateMaps.predAt, Option.elim_none] at h₃ ⊢
        generalize ((rows c).map fun r => r.2.1).getD i 0 = x at h₁ ⊢
        cases decide (k = 1) <;> cases decide (k = 3) <;> simp <;> omega
    · cases o with
      | some a =>
        simp only [PlateMaps.glueCode, Option.elim_some]
        rw [Bool.cond_decide]
        split_ifs with hd
        · exact ⟨fun b hb => by simp at hb, by dsimp only; omega⟩
        · exact ⟨fun b hb => hstep a b rfl (Or.inr (Option.some.inj hb).symm), Nat.zero_le _⟩
      | none =>
        simp only [PlateMaps.glueCode, Option.elim_none]
        cases decide (k = 4) || decide (k = 5)
        · cases hb : (PlateMaps.cornerList (m c).cutMaps.next ((rows c).map Prod.fst)).getD
              (4 * i + k.val) none with
          | none =>
            simp only [cond_false, Option.elim_none]
            exact ih
          | some b =>
            simp only [cond_false, Option.elim_some]
            refine ⟨fun b' hb' => ⟨b', List.mem_append_right _ ?_, .refl⟩, Nat.zero_le _⟩
            cases hb'
            exact mem_filterMap_id_of_getD hb
        · simpa using ih

section NodeMaps

variable {inner : γ → List PurgeRecord} {out : γ → List CutCode}

/-- The maps of the cut are computed in polynomial time. -/
theorem isPolyTime_cutMaps (hm : PolyTime m) : CodeMaps.IsPolyTime fun c => (m c).cutMaps :=
  have hm' : PolyTime fun p : γ × CutCode => m p.1 := hm.comp PolyTime.fst'
  ⟨polyTime_rotCode hm' PolyTime.snd', polyTime_flipCode hm' PolyTime.snd',
    polyTime_glueCode hm' PolyTime.snd', polyTime_kindCode hm' PolyTime.snd',
    polyTime_markCode hm' PolyTime.snd'⟩

/-- The maps of the cut with a chain unglued are computed in polynomial time. -/
theorem isPolyTime_unglued (hm : PolyTime m) (hout : PolyTime out) :
    CodeMaps.IsPolyTime fun c =>
      (m c).cutMaps.unglued ((m c).inChain (out c)) ((m c).table.length + 1) := by
  have h := isPolyTime_cutMaps hm
  have hm' : PolyTime fun p : γ × CutCode => m p.1 := hm.comp PolyTime.fst'
  have hp : PolyTime fun q : (γ × CutCode) × CutCode => (q.1.1, q.2) :=
    PolyTime.fst'.fst.prodMk PolyTime.snd'
  have hin : PolyTime fun q : (γ × CutCode) × CutCode => (m q.1.1).inChain (out q.1.1) q.2 :=
    polyTime_inChain (hm.comp PolyTime.fst'.fst) (hout.comp PolyTime.fst'.fst) PolyTime.snd'
  have hu : PolyTime fun p : γ × CutCode => p.2 := PolyTime.snd'
  obtain ⟨q, hq⟩ := exists_size_le_of_isReached (S := fun p : γ × CutCode => [p.2]) hm'
    (hu.cons (polyTime_const []))
  refine ⟨h.rot, h.flip, UnglueMaps.polyTime_glueCode hin (h.glue.comp hp) hu,
    UnglueMaps.polyTime_kindCode hin (h.kind.comp hp) hu,
    UnglueMaps.polyTime_markCode polyTime_cutCodeEq hin (h.flip.comp hp) (h.glue.comp hp)
      (h.kind.comp hp) (h.mark.comp hp)
      ((polyTime_table hm').length.append (polyTime_const [()]) |>.congr fun p => by
        simp [← List.replicate_succ']) hu q fun p b hb => hq p b ?_⟩
  refine hb.of_steps fun a x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inr (by simp [cutSuccs, cutMaps])
  · cases hc : (m p.1).inChain (out p.1) a
    · exact Or.inr (by simp [UnglueMaps.glueCode, hc, cutSuccs, cutMaps])
    · exact Or.inl (by simp [UnglueMaps.glueCode, hc])

/-- **The maps of a group with its plates are computed in polynomial time.** -/
theorem isPolyTime_nodeMaps (hm : PolyTime m) (hinner : PolyTime inner) (hout : PolyTime out) :
    CodeMaps.IsPolyTime fun c => (m c).nodeMaps (inner c) (out c) :=
  (isPolyTime_unglued hm hout).plated polyTime_cutCodeEq (polyTime_innerRows hm hinner)

/-- **The edges of a group with its plates are followed in polynomial time.** -/
theorem polyTime_nodeEdgeList (hm : PolyTime m) (hinner : PolyTime inner) (hout : PolyTime out) :
    PolyTime fun p : γ × PlateCode CutCode => ((m p.1).nodeMaps (inner p.1) (out p.1)).edgeList
      ((m p.1).edgeBound ((m p.1).innerRows (inner p.1))) p.2 := by
  have hM := isPolyTime_nodeMaps hm hinner hout
  have hm' : PolyTime fun p : γ × PlateCode CutCode => m p.1 := hm.comp PolyTime.fst'
  have hrows := (polyTime_innerRows hm hinner).comp
    (PolyTime.fst' (α := γ) (β := PlateCode CutCode))
  have hseed : PolyTime fun p : γ × PlateCode CutCode => [p.2] :=
    PolyTime.snd'.cons (polyTime_const [])
  obtain ⟨q, hq⟩ := exists_size_le_plateCode (m := fun p : γ × PlateCode CutCode => m p.1)
    (glue := fun p => UnglueMaps.glueCode ((m p.1).inChain (out p.1)) (m p.1).glueCode)
    hm' hrows hseed fun p a => by
      cases hc : (m p.1).inChain (out p.1) a <;> simp [UnglueMaps.glueCode, hc]
  have hflip : PolyTime fun q : (γ × PlateCode CutCode) × PlateCode CutCode =>
      ((m q.1.1).nodeMaps (inner q.1.1) (out q.1.1)).flip q.2 :=
    hM.flip.comp (g := fun q : (γ × PlateCode CutCode) × PlateCode CutCode => (q.1.1, q.2))
      (PolyTime.fst'.fst.prodMk PolyTime.snd')
  have hglue : PolyTime fun q : (γ × PlateCode CutCode) × PlateCode CutCode =>
      ((m q.1.1).nodeMaps (inner q.1.1) (out q.1.1)).glue q.2 :=
    hM.glue.comp (g := fun q : (γ × PlateCode CutCode) × PlateCode CutCode => (q.1.1, q.2))
      (PolyTime.fst'.fst.prodMk PolyTime.snd')
  show PolyTime fun p : γ × PlateCode CutCode => closeList _ _ _
  have key := @polyTime_closeList (γ × PlateCode CutCode) (PlateCode CutCode) _ _ _
    (polyTime_plateCodeEq polyTime_cutCodeEq)
    (fun p x => [((m p.1).nodeMaps (inner p.1) (out p.1)).flip x,
      ((m p.1).nodeMaps (inner p.1) (out p.1)).glue x])
    (fun p => (m p.1).edgeBound ((m p.1).innerRows (inner p.1))) (fun p => [p.2])
    (hflip.cons (hglue.cons (polyTime_const [])))
    (polyTime_edgeBound hm' hrows) hseed q
  refine key fun p b hb => hq p b ?_
  simp only [nodeMaps, CodeMaps.plated, CodeMaps.unglued, cutMaps] at hb
  exact hb

/-- The other lake at an edge of a group with its plates is found in polynomial time. -/
theorem polyTime_nodeMate (hm : PolyTime m) (hinner : PolyTime inner) (hout : PolyTime out) :
    PolyTime fun p : γ × PlateCode CutCode => ((m p.1).nodeMaps (inner p.1) (out p.1)).mate
      ((m p.1).edgeBound ((m p.1).innerRows (inner p.1))) p.2 :=
  (isPolyTime_nodeMaps hm hinner hout).mate
    (bound := fun c => (m c).edgeBound ((m c).innerRows (inner c)))
    (polyTime_plateCodeEq polyTime_cutCodeEq) (polyTime_nodeEdgeList hm hinner hout)

end NodeMaps

end CompressedPattern

end NormalSurfaces.Knottedness
