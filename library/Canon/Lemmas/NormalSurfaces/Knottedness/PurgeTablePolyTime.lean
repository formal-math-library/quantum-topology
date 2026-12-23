/-
The purge of a compressed cut, in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CapTablePolyTime
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTable
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTestsPolyTime

/-!
# The purge in polynomial time

Each test of a purge reads the listed darts, the census of the bundle and the edges at plates. The
edges of the complex after the collapses and the ungluing meet small codes only, so the table of
what stays is written in polynomial time.

## Main results

* `CompressedPattern.isPolyTime_topMaps`, `CompressedPattern.hasSmallEdges_topMaps`.
* `CompressedPattern.polyTime_isPurgeData`, `CompressedPattern.polyTime_purgeTable`.
-/

namespace NormalSurfaces.Knottedness

open OrbitCount Complexity Complexity.PCode

attribute [local instance] intCode

variable {γ α : Type} [PCode γ] [PCode α]

namespace CodeMaps

/-- Ungluing regions keeps the maps polynomial, when edges meet small codes. -/
theorem IsPolyTime.unglued [DecidableEq α] {M : γ → CodeMaps α} (hM : IsPolyTime M)
    (hsmall : HasSmallEdges M) (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
    {inW : γ → α → Bool} {bound : γ → ℕ} (hin : PolyTime fun p : γ × α => inW p.1 p.2)
    (hbound : PolyTime fun c => List.replicate (bound c) ()) :
    IsPolyTime fun c => (M c).unglued (inW c) (bound c) := by
  have hp : PolyTime fun q : (γ × α) × α => (q.1.1, q.2) :=
    PolyTime.fst'.fst.prodMk PolyTime.snd'
  have hu : PolyTime fun p : γ × α => p.2 := PolyTime.snd'
  obtain ⟨q, hq⟩ := hsmall (k := fun p : γ × α => p.1) PolyTime.fst'
    (hu.cons (polyTime_const []))
  refine ⟨hM.rot, hM.flip, UnglueMaps.polyTime_glueCode (hin.comp hp) (hM.glue.comp hp) hu,
    UnglueMaps.polyTime_kindCode (hin.comp hp) (hM.kind.comp hp) hu,
    UnglueMaps.polyTime_markCode heq (hin.comp hp) (hM.flip.comp hp) (hM.glue.comp hp)
      (hM.kind.comp hp) (hM.mark.comp hp) (hbound.comp PolyTime.fst') hu q
      fun p b hb => hq p b ?_⟩
  refine hb.of_steps fun a x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inr List.mem_cons_self
  · cases hc : inW p.1 a
    · exact Or.inr (by simp [UnglueMaps.glueCode, hc])
    · exact Or.inl (by simp [UnglueMaps.glueCode, hc])

/-- Ungluing regions meets no new codes along edges. -/
theorem HasSmallEdges.unglued [DecidableEq α] {M : γ → CodeMaps α}
    (hsmall : HasSmallEdges M) (inW : γ → α → Bool) (bound : γ → ℕ) :
    HasSmallEdges fun c => (M c).unglued (inW c) (bound c) := by
  intro δ _ k S hk hS
  obtain ⟨q, hq⟩ := hsmall hk hS
  refine ⟨q, fun d u hu => hq d u (hu.of_steps fun a x hx => ?_)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact Or.inr List.mem_cons_self
  · cases hc : inW (k d) a
    · exact Or.inr (by simp [CodeMaps.unglued, UnglueMaps.glueCode, hc])
    · exact Or.inl (by simp [CodeMaps.unglued, UnglueMaps.glueCode, hc])

end CodeMaps

namespace CompressedPattern

variable {m : γ → CompressedPattern} {rs : γ → List PurgeRecord} {a : γ → CutCode}

/-- The codes met along the edges of the cut with plates are small. -/
theorem hasSmallEdges_plated {rows : γ → List (Option CutCode × ℕ × Bool)} (hm : PolyTime m)
    (hrows : PolyTime rows) : CodeMaps.HasSmallEdges fun c => (m c).cutMaps.plated (rows c) := by
  intro δ _ k S hk hS
  obtain ⟨q, hq⟩ := exists_size_le_plateCode (m := fun d => m (k d))
    (glue := fun d => (m (k d)).glueCode) (hm.comp hk) (hrows.comp hk) hS
    fun _ _ => Or.inr rfl
  refine ⟨q, fun d u hu => hq d u ?_⟩
  simp only [CodeMaps.plated, cutMaps] at hu
  exact hu

/-- Whether a group is inside another is decided in polynomial time. -/
theorem polyTime_isInnerRecord {r s : γ → PurgeRecord} (hm : PolyTime m) (hr : PolyTime r)
    (hs : PolyTime s) : PolyTime fun c => (m c).isInnerRecord (r c) (s c) :=
  hs.fst.isEmpty.band (polyTime_optionElim
    (g := fun c o => decide ((m c).glueCode o ∈ (r c).node))
    (polyTime_codeMem (hr.comp PolyTime.fst').fst
      (polyTime_glueCode (hm.comp PolyTime.fst') PolyTime.snd'))
    hs.snd.fst.head? (polyTime_const false))

/-- The groups inside a group are listed in polynomial time. -/
theorem polyTime_innerRecords {r : γ → PurgeRecord} (hm : PolyTime m) (hrs : PolyTime rs)
    (hr : PolyTime r) : PolyTime fun c => (m c).innerRecords (rs c) (r c) :=
  PolyTime.filter (p := fun c s => (m c).isInnerRecord (r c) s)
    (polyTime_isInnerRecord (hm.comp PolyTime.fst') (hr.comp PolyTime.fst') PolyTime.snd') hrs

/-- The groups inside no other are listed in polynomial time. -/
theorem polyTime_outerRecords (hm : PolyTime m) (hrs : PolyTime rs) :
    PolyTime fun c => (m c).outerRecords (rs c) :=
  PolyTime.filter (p := fun c s => (rs c).all fun r => !(m c).isInnerRecord r s)
    (PolyTime.all (p := fun (p : γ × PurgeRecord) r => !(m p.1).isInnerRecord r p.2)
      (polyTime_isInnerRecord (hm.comp PolyTime.fst'.fst) PolyTime.snd' PolyTime.fst'.snd).bnot
      (hrs.comp PolyTime.fst')) hrs

/-- The rows of the plates after all collapses are listed in polynomial time. -/
theorem polyTime_topRows (hm : PolyTime m) (hrs : PolyTime rs) :
    PolyTime fun c => (m c).topRows (rs c) :=
  polyTime_innerRows hm (polyTime_outerRecords hm hrs)

/-- The port of a dart at a port region is found in polynomial time. -/
theorem polyTime_portOf (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).portOf (a c) :=
  PolyTime.ite (polyTime_decide_sort 0 ha)
    ((polyTime_idxOf polyTime_placeEq (polyTime_portGaps hm) ha.snd).congr fun c => by
      unfold List.idxOf
      congr 1
      funext x
      exact Bool.eq_iff_iff.2 (by simp))
    (polyTime_portAt hm ha)

/-- Whether a port is outside the groups of the bundle is decided in polynomial time. -/
theorem polyTime_isKeptPort {j : γ → ℕ} (hm : PolyTime m) (hrs : PolyTime rs) (hj : PolyTime j) :
    PolyTime fun c => (m c).isKeptPort (rs c) (j c) :=
  PolyTime.all (p := fun c (s : PurgeRecord) => !s.isBundled || !decide (j c ∈ (m c).recordGroup s))
    (PolyTime.bor PolyTime.snd'.fst.isEmpty.bnot
      (polyTime_natMem (polyTime_recordGroup (hm.comp PolyTime.fst') PolyTime.snd')
        (hj.comp PolyTime.fst')).bnot) hrs

/-- Whether a dart is outside all groups is decided in polynomial time. -/
theorem polyTime_isKeptDart (hm : PolyTime m) (hrs : PolyTime rs) (ha : PolyTime a) :
    PolyTime fun c => (m c).isKeptDart (rs c) (a c) :=
  (PolyTime.bif (polyTime_inCore hm ha)
    (PolyTime.all (p := fun c s => !decide (a c ∈ s.node))
      (polyTime_codeMem PolyTime.snd'.fst (ha.comp PolyTime.fst')).bnot hrs)
    (polyTime_isKeptPort hm hrs (polyTime_portOf hm ha))).congr fun c => by
      simp [isKeptDart, Bool.cond_eq_ite]

/-- Whether the plates of all groups may be glued in is decided in polynomial time. -/
theorem polyTime_isTopPlating (hm : PolyTime m) (hrs : PolyTime rs) :
    PolyTime fun c => (m c).isTopPlating (rs c) := by
  have hM := isPolyTime_cutMaps hm
  have hrows : PolyTime fun c => (m c).topRows (rs c) := polyTime_topRows hm hrs
  have hcorners : PolyTime fun c => (m c).cutMaps.corners ((m c).topRows (rs c)) :=
    hM.corners hrows
  have hkept : PolyTime fun p : γ × CutCode => (m p.1).isKeptDart (rs p.1) p.2 :=
    polyTime_isKeptDart (hm.comp PolyTime.fst') (hrs.comp PolyTime.fst') PolyTime.snd'
  have hlist : PolyTime fun c => (m c).coreCodes.filter ((m c).isKeptDart (rs c)) :=
    PolyTime.filter (p := fun c a => (m c).isKeptDart (rs c) a) hkept (polyTime_coreCodes hm)
  have hgap : PolyTime fun p : γ × (ℕ × ℕ) => ((0 : Fin 3), p.2) :=
    (polyTime_const 0).prodMk PolyTime.snd'
  have hport : PolyTime fun p : γ × (ℕ × ℕ) => !(m p.1).isKeptDart (rs p.1) (0, p.2) ||
      (m p.1).isKeptDart (rs p.1) ((m p.1).glueCode (0, p.2)) ||
      decide (((0 : Fin 3), p.2) ∈ (m p.1).cutMaps.corners ((m p.1).topRows (rs p.1))) :=
    PolyTime.bor
      (PolyTime.bor
        (polyTime_isKeptDart (hm.comp PolyTime.fst') (hrs.comp PolyTime.fst') hgap).bnot
        (polyTime_isKeptDart (hm.comp PolyTime.fst') (hrs.comp PolyTime.fst')
          (polyTime_glueCode (hm.comp PolyTime.fst') hgap)))
      (polyTime_codeMem (hcorners.comp PolyTime.fst') hgap)
  have hplating := hM.isPlating (inKept := fun c => (m c).isKeptDart (rs c)) polyTime_cutCodeEq
    hrows hkept
  have hclosed := hM.isClosedOn (inKept := fun c => (m c).isKeptDart (rs c)) polyTime_cutCodeEq
    hlist hkept hcorners
  have hports := PolyTime.all (p := fun c g => !(m c).isKeptDart (rs c) (0, g) ||
      (m c).isKeptDart (rs c) ((m c).glueCode (0, g)) ||
      decide (((0 : Fin 3), g) ∈ (m c).cutMaps.corners ((m c).topRows (rs c))))
    hport (polyTime_portGaps hm)
  refine ((hplating.band hclosed).band hports).congr fun c => ?_
  simp only [isTopPlating]

/-- Whether a dart is in the product part is decided in polynomial time. -/
theorem polyTime_inProduct (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).inProduct (a c) :=
  (polyTime_inCore hm ha).bnot

/-- Whether a group is collapsed into darts outside all groups is decided in polynomial time. -/
theorem polyTime_isIntoKept {r : γ → PurgeRecord} (hm : PolyTime m) (hrs : PolyTime rs)
    (hr : PolyTime r) : PolyTime fun c => (m c).isIntoKept (rs c) (r c) :=
  polyTime_optionElim (g := fun c a => (m c).isKeptDart (rs c) a)
    (polyTime_isKeptDart (hm.comp PolyTime.fst') (hrs.comp PolyTime.fst') PolyTime.snd')
    (polyTime_optionMap (g := fun c a => (m c).glueCode a)
      (polyTime_glueCode (hm.comp PolyTime.fst') PolyTime.snd') hr.snd.fst.head?)
    (polyTime_const false)

/-- The sides of the plates glued into the product part are listed in polynomial time. -/
theorem polyTime_topSidesInto (hm : PolyTime m) (hrs : PolyTime rs) :
    PolyTime fun c => sidesInto ((m c).topRows (rs c)) (m c).inProduct :=
  polyTime_sidesInto (sel := fun c => (m c).inProduct) (polyTime_topRows hm hrs)
    (polyTime_inProduct (hm.comp PolyTime.fst') PolyTime.snd')

/-- Whether a dart after the collapses is in the product part is decided in polynomial time. -/
theorem polyTime_inTopProduct {u : γ → PlateCode CutCode} (hm : PolyTime m)
    (hrs : PolyTime rs) (hu : PolyTime u) :
    PolyTime fun c => (m c).inTopProduct (rs c) (u c) :=
  polyTime_optionElim (g := fun c a => (m c).inProduct a)
    (polyTime_inProduct (hm.comp PolyTime.fst') PolyTime.snd') hu.fst
    (polyTime_natMem (polyTime_topSidesInto hm hrs) hu.snd.fst)

/-- Whether a dart is in a region to be unglued is decided in polynomial time. -/
theorem polyTime_inCutOff (hm : PolyTime m) (hrs : PolyTime rs) :
    PolyTime fun p : γ × PlateCode CutCode => (m p.1).inCutOff (rs p.1) p.2 := by
  have hM : CodeMaps.IsPolyTime fun c => (m c).cutMaps.plated ((m c).topRows (rs c)) :=
    (isPolyTime_cutMaps hm).plated polyTime_cutCodeEq (polyTime_topRows hm hrs)
  have hin : ∀ {u : γ × PlateCode CutCode → PlateCode CutCode}, PolyTime u →
      PolyTime fun p => (m p.1).inTopProduct (rs p.1) (u p) := fun hu =>
    polyTime_inTopProduct (hm.comp PolyTime.fst')
      (hrs.comp PolyTime.fst') hu
  have hkind := (PolyTime.of_fin fun k : Fin 3 => decide (k = 0)).comp hM.kind
  have hsame := polyTime_boolBeq (hin PolyTime.snd') (hin hM.glue)
  exact hkind.band hsame.bnot

/-- **The maps after the collapses and the ungluing are computed in polynomial time.** -/
theorem isPolyTime_topMaps (hm : PolyTime m) (hrs : PolyTime rs) :
    CodeMaps.IsPolyTime fun c => (m c).topMaps (rs c) := by
  have hrows : PolyTime fun c => (m c).topRows (rs c) := polyTime_topRows hm hrs
  exact CodeMaps.IsPolyTime.unglued ((isPolyTime_cutMaps hm).plated polyTime_cutCodeEq hrows)
    (hasSmallEdges_plated hm hrows) (polyTime_plateCodeEq polyTime_cutCodeEq)
    (polyTime_inCutOff hm hrs) (polyTime_edgeBound hm hrows)

/-- **The codes met along edges after the collapses are small.** -/
theorem hasSmallEdges_topMaps (hm : PolyTime m) (hrs : PolyTime rs) :
    CodeMaps.HasSmallEdges fun c => (m c).topMaps (rs c) :=
  @CodeMaps.HasSmallEdges.unglued γ (PlateCode CutCode) _ _ _ _
    (hasSmallEdges_plated hm (polyTime_topRows hm hrs))
    (fun c => (m c).inCutOff (rs c)) (fun c => (m c).edgeBound ((m c).topRows (rs c)))

/-- Whether the parts of the bundle that are left may be dropped is decided in polynomial time. -/
theorem polyTime_areBundleRestsDroppable (hm : PolyTime m)
    (hrs : PolyTime rs) :
    PolyTime fun c => (m c).areBundleRestsDroppable (rs c) := by
  have hm₁ : PolyTime fun p : γ × ℕ => m p.1 := hm.comp PolyTime.fst'
  have hrs₁ : PolyTime fun p : γ × ℕ => rs p.1 := hrs.comp PolyTime.fst'
  have hsmall := @hasSmallEdges_topMaps (γ × ℕ) _ (fun p => m p.1) (fun p => rs p.1) hm₁ hrs₁
  have hgroup : PolyTime fun p : γ × ℕ => (m p.1).joinedGroup ((m p.1).topRows (rs p.1)) p.2 :=
    polyTime_joinedGroup hm₁ (polyTime_topRows hm₁ hrs₁) PolyTime.snd'
  have hdrop := polyTime_isDroppableGroup hm₁ (isPolyTime_topMaps hm₁ hrs₁) hsmall
    (polyTime_topRows hm₁ hrs₁) hgroup
  have hfirst := PolyTime.all (p := fun c j => !(m c).isKeptPort (rs c) j ||
      (m c).isDroppableGroup ((m c).topMaps (rs c)) ((m c).topRows (rs c))
        ((m c).joinedGroup ((m c).topRows (rs c)) j))
    (PolyTime.bor (polyTime_isKeptPort hm₁ hrs₁ PolyTime.snd').bnot hdrop)
    (PolyTime.listRange (polyTime_portGaps hm).length)
  have hentry : PolyTime fun p : γ × (ℕ × ℕ × ℕ × ℤ) => !decide (p.2.2.1 = 0) ||
      decide (p.2.2.2.2 ≤ 0) || (decide (p.2.2.2.2 = 1) && decide (8 ≤ p.2.2.2.1)) :=
    PolyTime.bor
      (PolyTime.bor (PolyTime.natEq PolyTime.snd'.snd.fst (polyTime_const 0)).bnot
        (polyTime_intLE PolyTime.snd'.snd.snd.snd (polyTime_const 0)))
      ((polyTime_intEq PolyTime.snd'.snd.snd.snd (polyTime_const 1)).band
        (PolyTime.natLE (polyTime_const 8) PolyTime.snd'.snd.snd.fst))
  exact hfirst.band (PolyTime.all (p := fun _ (e : ℕ × ℕ × ℕ × ℤ) => !decide (e.2.1 = 0) ||
    decide (e.2.2.2 ≤ 0) || (decide (e.2.2.2 = 1) && decide (8 ≤ e.2.2.1))) hentry
    (polyTime_portEntries hm))

/-- The darts that stay are listed in polynomial time. -/
theorem polyTime_restCodes (hm : PolyTime m) (hrs : PolyTime rs) :
    PolyTime fun c => (m c).restCodes (rs c) := by
  have hm' : PolyTime fun p : γ × CutCode => m p.1 := hm.comp PolyTime.fst'
  have hkeep : PolyTime fun c => (m c).coreCodes.filter fun a =>
      (m c).isKeptDart (rs c) a && !(m c).inProduct a :=
    PolyTime.filter (p := fun c a => (m c).isKeptDart (rs c) a && !(m c).inProduct a)
      ((polyTime_isKeptDart hm' (hrs.comp PolyTime.fst') PolyTime.snd').band
        (polyTime_inProduct hm' PolyTime.snd').bnot)
      (polyTime_coreCodes hm)
  have hold := PolyTime.map (g := fun (_ : γ) a => ((some a, 0, 0) : PlateCode CutCode))
    ((polyTime_optionSome PolyTime.snd').prodMk (polyTime_const (0, 0))) hkeep
  have hsides := PolyTime.filter
    (p := fun c i => !decide (i ∈ sidesInto ((m c).topRows (rs c)) (m c).inProduct))
    (polyTime_natMem ((polyTime_topSidesInto hm hrs).comp PolyTime.fst') PolyTime.snd').bnot
    (PolyTime.listRange (polyTime_topRows hm hrs).length)
  exact hold.append (polyTime_plateDartCodes hsides)

/-- The table of the darts that stay is written in polynomial time. -/
theorem polyTime_restTable (hm : PolyTime m) (hrs : PolyTime rs) :
    PolyTime fun c => (m c).restTable (rs c) :=
  have hM := isPolyTime_topMaps hm hrs
  DartTable.polyTime_ofCodes (polyTime_plateCodeEq polyTime_cutCodeEq)
    (polyTime_restCodes hm hrs) hM.rot hM.flip hM.glue hM.kind hM.mark

/-- Whether a group outside the bundle is a cap with the plates of those inside it is decided in
polynomial time. -/
theorem polyTime_isCapNode {r : γ → PurgeRecord} {inner : γ → List PurgeRecord} (hm : PolyTime m)
    (hinner : PolyTime inner) (hr : PolyTime r) :
    PolyTime fun c => (m c).isNode (inner c) (r c) &&
      ((m c).nodeTable (inner c) (r c)).isCap ((m c).nodeChain (inner c) (r c)) (r c).lakes :=
  (polyTime_isNode hm hinner hr).band (DartTable.polyTime_isCap
    (polyTime_nodeTable hm hinner hr) (polyTime_nodeChain hm hinner hr) hr.snd.snd)

/-- Whether a group may be collapsed is decided in polynomial time. -/
theorem polyTime_isLeafRecord {r : γ → PurgeRecord} (hm : PolyTime m) (hrs : PolyTime rs)
    (hr : PolyTime r) : PolyTime fun c => (m c).isLeafRecord (rs c) (r c) :=
  (PolyTime.bif hr.fst.isEmpty (polyTime_isBundledLeaf hm hr)
    (polyTime_isCapNode hm (polyTime_innerRecords hm hrs hr) hr)).congr
    fun c => by simp [isLeafRecord, PurgeRecord.isBundled, PurgeRecord.node, Bool.cond_eq_ite]

/-- Whether a group is collapsed into the bundle along horizontals is decided in polynomial
time. -/
theorem polyTime_isIntoBundle {r : γ → PurgeRecord} (hm : PolyTime m) (hr : PolyTime r) :
    PolyTime fun c => (m c).isIntoBundle (r c) :=
  hr.fst.isEmpty.bnot.band (PolyTime.all
    (p := fun c o => (m c).inProduct ((m c).glueCode o) &&
      decide (((m c).glueCode o).1 = 1))
    ((polyTime_inProduct (hm.comp PolyTime.fst')
      (polyTime_glueCode (hm.comp PolyTime.fst') PolyTime.snd')).band
      (polyTime_decide_sort 1 (polyTime_glueCode (hm.comp PolyTime.fst') PolyTime.snd')))
    hr.snd.fst)

/-- **Whether the groups make a list of collapses is decided in polynomial time.** -/
theorem polyTime_isCollapseList (hm : PolyTime m) (hrs : PolyTime rs) :
    PolyTime fun c => (m c).isCollapseList (rs c) := by
  have hnodes : PolyTime fun c => decide ((rs c).flatMap PurgeRecord.node).Nodup :=
    polyTime_decideNodup polyTime_cutCodeEq
      (PolyTime.flatMap (g := fun (_ : γ) (r : PurgeRecord) => r.node) PolyTime.snd'.fst hrs)
  have hports : PolyTime fun c =>
      decide (((rs c).filter PurgeRecord.isBundled).flatMap (m c).recordGroup).Nodup :=
    polyTime_decideNodup (PolyTime.natEq PolyTime.fst' PolyTime.snd')
      (PolyTime.flatMap (g := fun c r => (m c).recordGroup r)
        (polyTime_recordGroup (hm.comp PolyTime.fst') PolyTime.snd')
        (PolyTime.filter (p := fun (_ : γ) (r : PurgeRecord) => r.isBundled)
          PolyTime.snd'.fst.isEmpty hrs))
  have hreceivers : PolyTime fun p : γ × PurgeRecord =>
      p.2.out.all fun o => !(m p.1).inProduct ((m p.1).glueCode o) :=
    PolyTime.all (p := fun (p : γ × PurgeRecord) o => !(m p.1).inProduct ((m p.1).glueCode o))
      (polyTime_inProduct (hm.comp PolyTime.fst'.fst)
        (polyTime_glueCode (hm.comp PolyTime.fst'.fst) PolyTime.snd')).bnot PolyTime.snd'.snd.fst
  have hleaf : PolyTime fun c => (rs c).all ((m c).isLeafRecord (rs c)) :=
    PolyTime.all (p := fun c r => (m c).isLeafRecord (rs c) r)
      (polyTime_isLeafRecord (hm.comp PolyTime.fst') (hrs.comp PolyTime.fst') PolyTime.snd') hrs
  exact ((hnodes.band hports).band hleaf).band (PolyTime.all
    (p := fun c r => (m c).isIntoKept (rs c) r &&
      ((r.out.all fun o => !(m c).inProduct ((m c).glueCode o)) || (m c).isIntoBundle r))
    ((polyTime_isIntoKept (hm.comp PolyTime.fst') (hrs.comp PolyTime.fst') PolyTime.snd').band
      (PolyTime.bor hreceivers
        (polyTime_isIntoBundle (hm.comp PolyTime.fst') PolyTime.snd')))
    (polyTime_outerRecords hm hrs))

/-- **Whether data describe a purge is decided in polynomial time.** -/
theorem polyTime_isPurgeData {p : γ → PurgeData} (hm : PolyTime m) (hp : PolyTime p) :
    PolyTime fun c => (m c).isPurgeData (p c) := by
  have hM := isPolyTime_topMaps hm hp
  have hrest := polyTime_restCodes hm hp
  have hclosed : PolyTime fun c => ((m c).restCodes (p c)).all fun u =>
      decide (((m c).topMaps (p c)).glue u ∈ (m c).restCodes (p c)) :=
    PolyTime.all
      (p := fun c u => decide (((m c).topMaps (p c)).glue u ∈ (m c).restCodes (p c)))
      ((polyTime_decideMem (polyTime_plateCodeEq polyTime_cutCodeEq) (hrest.comp PolyTime.fst')
        hM.glue).congr fun _ => decide_eq_decide.2 Iff.rfl) hrest
  exact (((((polyTime_isCollapseList hm hp).band (polyTime_isTopPlating hm hp)).band
    (polyTime_areBundleRestsDroppable hm hp)).band
    (polyTime_decideNodup (polyTime_plateCodeEq polyTime_cutCodeEq) hrest)).band hclosed).band
    (DartTable.polyTime_isVertexCapped.comp (polyTime_restTable hm hp))

/-- **The purge takes polynomial time.** -/
theorem polyTime_purgeTable {p : γ → PurgeData} (hm : PolyTime m) (hp : PolyTime p) :
    PolyTime fun c => (m c).purgeTable (p c) :=
  (PolyTime.bif (polyTime_isPurgeData hm hp)
    (polyTime_optionSome (DartTable.polyTime_truncateBoundary (polyTime_restTable hm hp)))
    (polyTime_const none)).congr fun c => by simp [purgeTable, Bool.cond_eq_ite]

end CompressedPattern

end NormalSurfaces.Knottedness
