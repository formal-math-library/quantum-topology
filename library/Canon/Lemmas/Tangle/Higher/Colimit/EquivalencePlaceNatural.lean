import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceNatural
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceStabilised
import Canon.Lemmas.Tangle.Higher.Colimit.Place.Tang
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMovedTuple

/-!
# The placed family of tangles is natural

Placing a tuple of framed bordisms commutes with the maps of extended simplices and, as the
coordinate put in is `0` on every placed point, with putting in a coordinate.

## Main results

* `HigherTangle.Bridge.placeTang_spatial`: the pullback of the placed family.
* `HigherTangle.Bridge.placeTang_insertCoord`: the placed family with one more coordinate.
-/

open CategoryTheory Bundle ProjectionPath

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

variable {M k l l' r q : ℕ} {K : Fin (M + k) → SimplexCategory} {p : LevelTuple K l}

section Spatial

variable (f : Fin (l' + 1) → Fin (l + 1))

/-- The support of a pulled back graph. -/
theorem mem_support_map {G : Set (GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l)} {y : TotalInf k l'} :
    y ∈ GraphInf.support _ _ (GraphInf.map f ⁻¹' G) ↔
      TotalInf.map f y ∈ GraphInf.support _ _ G := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨z, hz, he⟩
    refine ⟨((y, z.1.2), z.2), ?_, rfl⟩
    exact (congrArg (· ∈ G) (show z = GraphInf.map f ((y, z.1.2), z.2) from
      Prod.ext (Prod.ext he rfl) rfl)).mp hz

/-- The centres over a point of a pulled back tuple. -/
theorem placeCentre_spatial (y : TotalInf k l') :
    placeCentre (p.spatial f : LevelTuple K l') y = placeCentre p (TotalInf.map f y) := by
  by_cases h : ∃ β, TotalInf.map f y ∈ GraphInf.support _ _ (p.1.2 β)
  · obtain ⟨β, hβ⟩ := h
    rw [placeCentre_eq hβ]
    exact placeCentre_eq ((mem_support_map f).2 hβ)
  · rw [placeCentre, dif_neg (fun ⟨β, hβ⟩ => h ⟨β, (mem_support_map f).1 hβ⟩), placeCentre,
      dif_neg h]

/-- The placed point of a point of a pulled back tuple. -/
theorem map_placePoint (y : TotalInf k l') :
    Total.map f (placePoint q (p.spatial f : LevelTuple K l') y) =
      placePoint q p (TotalInf.map f y) := by
  have e : placeHead q (p.spatial f : LevelTuple K l') y = placeHead q p (TotalInf.map f y) := by
    funext i
    rw [placeHead, placeHead, placeCentre_spatial]
    rfl
  rw [placePoint, placePoint, e]
  rfl

variable (hp : IsBoundedTuple r p) (hK : ∀ i : Fin M, q ≤ (i : ℕ) →
  (K (Fin.castAdd k i)).len = 1) (hqr : q + r ≤ M) (hkq : k ≤ q)

/-- **The pullback of the placed family is the placed family of the pullback.** -/
theorem placeTang_spatial :
    (placeTang hp hK hqr hkq).spatial f =
      placeTang (p := (p.spatial f : LevelTuple K l')) (hp.spatial f) hK hqr hkq := by
  have hI : (fun i => (placeIntervals p i).spatial f) =
      placeIntervals (p.spatial f : LevelTuple K l') := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [placeIntervals_castAdd, placeIntervals_castAdd]
      rfl
    | right j =>
      rw [placeIntervals_natAdd, placeIntervals_natAdd]
      rfl
  have hM : Total.map f ⁻¹' (placeTang hp hK hqr hkq).M =
      (placeTang (p := (p.spatial f : LevelTuple K l')) (hp.spatial f) hK hqr hkq).M := by
    rw [placeTang_M, placeTang_M]
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨z, ⟨β, hz⟩, he⟩
      let z' : TotalInf k l' := (z.1, z.2.1, y.2.2)
      have hzz : TotalInf.map f z' = z :=
        Prod.ext rfl (Prod.ext rfl (congrArg (fun u => u.2.2) he).symm)
      refine ⟨z', ⟨β, (mem_support_map f).2 (hzz.symm ▸ hz)⟩, ?_⟩
      have e : Total.map f (placePoint q (p.spatial f : LevelTuple K l') z') = Total.map f y := by
        rw [map_placePoint, hzz, he]
      exact Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg (fun u => u.2.1) e :) rfl)
    · rintro ⟨z, ⟨β, hz⟩, rfl⟩
      exact ⟨TotalInf.map f z, ⟨β, (mem_support_map f).1 hz⟩, (map_placePoint f z).symm⟩
  refine ext_complPath (PBordSimplex.ext hI hM) fun y hy s => ?_
  rw [complPath_spatial f (placeTang hp hK hqr hkq) y s]
  have hr := complPath_placeTang hp hK hqr hkq ⟨Total.map f y.1, y.2⟩
    (placeFrame hp hK hqr ⟨Total.map f y.1, y.2⟩)
    (fun β z hz e => placeFrame_apply hp hK hqr _ hz e) s
  refine hr.trans (Eq.symm ?_)
  refine complPath_placeTang (p := (p.spatial f : LevelTuple K l')) (hp.spatial f) hK hqr hkq
    ⟨y.1, hy⟩ _ (fun β z hz e => ?_) s
  exact placeFrame_apply hp hK hqr ⟨Total.map f y.1, y.2⟩ (z := GraphInf.map f z) hz
    ((map_placePoint f z.1.1).symm.trans (congrArg (Total.map f) e))

end Spatial

section Stabilised

variable {p' : LevelTuple ((insertIndex M k).obj K) l}

/-- An equality of indices only renames the entries and keeps the intervals. -/
theorem map_eqToHom_entries {X Y : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ} (h : X = Y)
    {L : SimplexCategoryᵒᵖ} (p : ((Functor.uncurry.obj (PBordFrGamma k k)).obj X).obj L) :
    (∀ β, (((Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom h)).app L p).1.2
        (Fin.cast (congrArg Prod.fst h) β) = p.1.2 β) ∧
      ∀ j, HEq ((((Functor.uncurry.obj (PBordFrGamma k k)).map (eqToHom h)).app L p).1.1 j)
        (p.1.1 j) := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact ⟨fun β => rfl, fun j => HEq.rfl⟩

/-- The frame of the last coordinates with one more coordinate. -/
theorem inclNew_comp_tailIncl :
    (inclNew 0 M k).toContinuousLinearMap.comp (tailIncl M k).toContinuousLinearMap =
      (tailIncl (M + 1) k).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun w => ?_
  ext a
  rcases a with a | a
  · exact a.elim0
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.coe_toContinuousLinearMap, inclNew_apply]
  rcases eq_newCoord_or_skipNew a with rfl | ⟨j, rfl⟩
  · rw [insertSlot_newCoord]
    exact (tailIncl_castAdd (M := M + 1) w (Fin.last M)).symm
  · rw [insertSlot_skipNew]
    induction j using Fin.addCases with
    | left i =>
      rw [skipNew_castAdd]
      exact (tailIncl_castAdd w i).trans (tailIncl_castAdd (M := M + 1) w i.castSucc).symm
    | right j =>
      rw [skipNew_natAdd]
      exact (coordIncl_apply_apply _ w j).trans (coordIncl_apply_apply (r := 0)
        ⟨Fin.natAdd (M + 1), Fin.natAdd_injective k (M + 1)⟩ w j).symm

/-- Standard intervals stay standard with the standard pair. -/
theorem insertAux_eq_standardIntervals (I : ∀ j, IntSimplex (K j).len l)
    (o : Option (Fin (M + k))) (ho : ∀ j, o = some j → I j = standardIntervals _ l) :
    insertAux K I o = standardIntervals _ l := by
  rcases o with - | j
  · rfl
  · exact ho j rfl

/-- The intervals of an old direction. -/
theorem insertAux_heq (I : ∀ j, IntSimplex (K j).len l) {o : Option (Fin (M + k))}
    {j : Fin (M + k)} (ho : o = some j) : HEq (insertAux K I o) (I j) := by
  subst ho
  rfl

variable (hp : IsBoundedTuple r p) (hp' : IsBoundedTuple (r + 1) p')
  (hK : ∀ i : Fin M, q ≤ (i : ℕ) → (K (Fin.castAdd k i)).len = 1) (hqr : q + r ≤ M) (hkq : k ≤ q)
  (hn : DeltaN.numCells ((headIndex M k).obj K) =
    DeltaN.numCells ((headIndex (M + 1) k).obj ((insertIndex M k).obj K)))
  (hG : ∀ β, p'.1.2 (Fin.cast hn β) = p.1.2 β) (hI : ∀ j, HEq (p'.1.1 j) (p.1.1 j))

include hI in
/-- The intervals of the placed family with one more direction. -/
theorem insertIntervals_placeIntervals :
    insertIntervals K (placeIntervals p) = placeIntervals p' := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [placeIntervals_castAdd]
    refine insertAux_eq_standardIntervals _ (insertSlot M k (Fin.castAdd k i)) fun j hj => ?_
    induction i using Fin.lastCases with
    | last => simp [insertSlot] at hj
    | cast i =>
      obtain rfl : Fin.castAdd k i = j := by simpa [insertSlot] using hj
      exact placeIntervals_castAdd p i
  | right j =>
    rw [placeIntervals_natAdd]
    refine eq_of_heq (((insertAux_heq (placeIntervals p) (j := Fin.natAdd M j)
      (by simp [insertSlot])).trans (heq_of_eq (placeIntervals_natAdd p j))).trans (hI j).symm)

include hp hG hqr in
/-- The placed points with one more coordinate. -/
theorem dropNew_placePoint {y : TotalInf k l}
    (hy : ∃ β, y ∈ GraphInf.support _ _ (p.1.2 β)) :
    dropNew (placePoint q p' y) = placePoint q p y ∧
      (placePoint q p' y).2.1 (newCoord M k) = 0 := by
  obtain ⟨β, hβ⟩ := hy
  have hβ' : y ∈ GraphInf.support _ _ (p'.1.2 (Fin.cast hn β)) := by rw [hG]; exact hβ
  have hc : ∀ i, i < q → placeCentre p' y i = placeCentre p y i := fun i hi => by
    have hiM : i < M := by omega
    rw [placeCentre_eq hβ', placeCentre_eq hβ]
    simp only [centreOf, dif_pos hiM, dif_pos (Nat.lt_succ_of_lt hiM)]
    exact congrArg (fun e : ℕ => 4 * (e : ℝ))
      (cellEquiv_symm_insertIndex K β _ (Fin.val_cast hn β).symm ⟨i, hiM⟩)
  have key : ∀ i : Fin (M + 1), placeHead q p' y i =
      mix q 1 (placeCentre p y) squash y.1 i := fun i => by
    rw [placeHead, mix_one, mix_one]
    by_cases hi : (i : ℕ) < q
    · simp [hi, hc _ hi]
    · simp [hi]
  refine ⟨Prod.ext rfl (Prod.ext (funext fun a => ?_) rfl), ?_⟩
  · induction a using Fin.addCases with
    | left j =>
      simp only [dropNew, skipNew_castAdd, placePoint, joinTotal, Fin.addCases_left]
      rw [key]
      rfl
    | right j => simp [dropNew, skipNew_natAdd, placePoint, joinTotal]
  · simp only [newCoord, placePoint, joinTotal, Fin.addCases_left]
    rw [key, mix_one]
    obtain ⟨x, hx, rfl⟩ := (image_placeUnion_M hp).superset (Set.mem_iUnion.2 ⟨β, hβ⟩)
    have h0 : ¬ ((Fin.last M : Fin (M + 1)) : ℕ) < q := by simp; omega
    simp only [if_neg h0]
    exact (congrArg squash (extendZero_of_le x.1 (by simp; omega))).trans (by simp [squash])

include hp hqr in
/-- The derivative of placing with one more coordinate. -/
theorem placeVec_succ {β : Fin (DeltaN.numCells ((headIndex M k).obj K))}
    {z : GraphInf (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l}
    (hz : z ∈ p.1.2 β) :
    inclNew 0 M k (placeVec M q z.1.1.1 z.1.2) = placeVec (M + 1) q z.1.1.1 z.1.2 := by
  have hz' : z ∈ (placeUnion hp).graphInf := by
    rw [placeUnion_graphInf hp]
    exact Set.mem_iUnion.2 ⟨β, hz⟩
  obtain ⟨v, rfl⟩ := hz'
  ext a
  rcases a with a | a
  · exact a.elim0
  rw [inclNew_apply]
  rcases eq_newCoord_or_skipNew a with rfl | ⟨j, rfl⟩
  · rw [insertSlot_newCoord]
    refine Eq.trans ?_ (euclid_addCases_castAdd _ _ (Fin.last M)).symm
    have h0 : ¬ ((Fin.last M : Fin (M + 1)) : ℕ) < q := by simp; omega
    simp only [Option.elim_none, if_neg h0]
    rw [extendZero_of_le v.1.2.1 (by simp; omega), mul_zero]
  · rw [insertSlot_skipNew]
    induction j using Fin.addCases with
    | left i =>
      rw [skipNew_castAdd]
      refine Eq.trans ?_ (euclid_addCases_castAdd _ _ i.castSucc).symm
      exact euclid_addCases_castAdd _ _ i
    | right j =>
      rw [skipNew_natAdd]
      exact (euclid_addCases_natAdd _ _ j).trans (euclid_addCases_natAdd _ _ j).symm

include hI hG in
/-- **The placed family commutes with putting a coordinate in.** -/
theorem placeTang_insertCoord :
    (placeTang hp hK hqr hkq).insertCoord =
      placeTang (p := p') hp' (len_insertIndex_of_le hK) (Nat.succ_le_succ hqr) hkq := by
  have hsupp : ⋃ β, GraphInf.support _ _ (p'.1.2 β) = ⋃ β, GraphInf.support _ _ (p.1.2 β) := by
    ext y
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨β, hβ⟩ => ⟨Fin.cast hn.symm β, by rwa [← hG, Fin.cast_cast, Fin.cast_eq_self]⟩,
      fun ⟨β, hβ⟩ => ⟨Fin.cast hn β, by rwa [hG]⟩⟩
  have hIv : insertIntervals K (placeTang hp hK hqr hkq).I =
      (placeTang (p := p') hp' (len_insertIndex_of_le hK) (Nat.succ_le_succ hqr) hkq).I := by
    rw [placeTang_I, placeTang_I, insertIntervals_placeIntervals hI]
  have hM : insertSet (placeTang hp hK hqr hkq).M =
      (placeTang (p := p') hp' (len_insertIndex_of_le hK) (Nat.succ_le_succ hqr) hkq).M := by
    rw [placeTang_M, placeTang_M, hsupp]
    ext y
    constructor
    · rintro ⟨⟨z, hz, he⟩, h0⟩
      obtain ⟨e1, e2⟩ := dropNew_placePoint (q := q) hp hqr hn hG (Set.mem_iUnion.1 hz)
      refine ⟨z, hz, ?_⟩
      rw [he] at e1
      refine Prod.ext (congrArg Prod.fst e1 :)
        (Prod.ext (funext fun i => ?_) (congrArg (fun u => u.2.2) e1 :))
      rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩
      · rw [e2, h0]
      · exact congrFun (congrArg (fun u => u.2.1) e1) j
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨e1, e2⟩ := dropNew_placePoint (q := q) hp hqr hn hG (Set.mem_iUnion.1 hz)
      exact ⟨⟨z, hz, e1.symm⟩, e2⟩
  refine ext_complPath (PBordSimplex.ext hIv hM) fun y hy s => ?_
  rw [congrFun ((placeTang hp hK hqr hkq).complPath_insertCoord y) s,
    complPath_placeTang hp hK hqr hkq ⟨dropNew y.1, y.2.1⟩
      (placeFrame hp hK hqr ⟨dropNew y.1, y.2.1⟩)
      (fun β z hz e => placeFrame_apply hp hK hqr _ hz e) s,
    complPath_placeTang (p := p') hp' (len_insertIndex_of_le hK) (Nat.succ_le_succ hqr) hkq
      ⟨y.1, hy⟩ ((inclNew 0 M k).toContinuousLinearMap.comp
        (placeFrame hp hK hqr ⟨dropNew y.1, y.2.1⟩)) ?_ s,
    ← proj_comp_isometry, ← comp_detour, inclNew_comp_tailIncl,
    ← auxIncl_succ hkq ((Nat.le_add_right q r).trans hqr)]
  intro β z hz e
  have hz' : z ∈ p.1.2 (Fin.cast hn.symm β) := by
    rwa [← hG, Fin.cast_cast, Fin.cast_eq_self]
  have e1 : placePoint q p z.1.1 = dropNew y.1 := by
    rw [← (dropNew_placePoint (q := q) hp hqr hn hG ⟨_, z, hz', rfl⟩).1, e]
  exact (congrArg (inclNew 0 M k) (placeFrame_apply hp hK hqr
    ⟨dropNew y.1, y.2.1⟩ hz' e1)).trans (placeVec_succ hp hqr hz')

end Stabilised

end HigherTangle.Bridge
