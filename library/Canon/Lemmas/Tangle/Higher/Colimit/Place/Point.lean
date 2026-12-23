import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceMoved
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMap
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMovedFrame

/-!
# The placed points of a tuple of bordisms

A tuple of framed bordisms in `ℝ^r × ℝ^k` indexed by the cells of the first `M` directions is
placed in `ℝ^M × ℝ^k`: the first `q` coordinates of a point are the centres of the standard gaps
of its cell and the next ones are its squashed coordinates.  When the directions from `q` on have
one gap and `q + r ≤ M` this is a family of bordisms cut in all directions.

## Main definitions and results

* `HigherTangle.Bridge.placePoint`, `HigherTangle.Bridge.placeVec`: the placing and its derivative.
* `HigherTangle.Bridge.placeBord`: the placed family of bordisms.
* `HigherTangle.Bridge.placeBord_M`: its points.
* `HigherTangle.Bridge.verticalPlane_placeBord`: its vertical planes.
-/

open Filter Topology Bundle
open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

variable {M k l r q : ℕ} {K : Fin (M + k) → SimplexCategory}

/-- The tuples of framed bordisms at a multi-index. -/
abbrev LevelTuple (K : Fin (M + k) → SimplexCategory) (l : ℕ) : Type :=
  StableStrTuple (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k
    (DeltaN.numCells ((headIndex M k).obj K)) (fun j => ((tailIndex M k).obj K j).len) l

/-- The standard intervals in the first directions and those of the tuple in the last. -/
noncomputable def placeIntervals (p : LevelTuple K l) : ∀ i, IntSimplex (K i).len l :=
  Fin.addCases (motive := fun i => IntSimplex (K i).len l) (fun _ => standardIntervals _ l)
    fun j => p.1.1 j

/-- The intervals of the first directions are standard. -/
theorem placeIntervals_castAdd (p : LevelTuple K l) (i : Fin M) :
    placeIntervals p (Fin.castAdd k i) = standardIntervals _ l :=
  Fin.addCases_left (motive := fun i => IntSimplex (K i).len l) i

/-- The intervals of the last directions are those of the tuple. -/
theorem placeIntervals_natAdd (p : LevelTuple K l) (j : Fin k) :
    placeIntervals p (Fin.natAdd M j) = p.1.1 j :=
  Fin.addCases_right (motive := fun i => IntSimplex (K i).len l) j

/-- The centres of the standard gaps of the entry over a point. -/
noncomputable def placeCentre (p : LevelTuple K l) (y : TotalInf k l) : ℕ → ℝ :=
  open Classical in
  if h : ∃ β, y ∈ GraphInf.support _ _ (p.1.2 β) then
    centreOf (K := fun i => (K i).len)
      ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm h.choose)
  else 0

/-- The centres over a point of an entry. -/
theorem placeCentre_eq {p : LevelTuple K l} {y : TotalInf k l}
    {β : Fin (DeltaN.numCells ((headIndex M k).obj K))}
    (hy : y ∈ GraphInf.support _ _ (p.1.2 β)) :
    placeCentre p y = centreOf (K := fun i => (K i).len)
      ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm β) := by
  have h : ∃ β, y ∈ GraphInf.support _ _ (p.1.2 β) := ⟨β, hy⟩
  have e : h.choose = β := by
    by_contra hne
    exact Set.disjoint_left.1 (p.2.2 hne) h.choose_spec hy
  rw [placeCentre, dif_pos h, e]

/-- The first coordinates of a placed point. -/
noncomputable def placeHead (q : ℕ) (p : LevelTuple K l) (y : TotalInf k l) : Fin M → ℝ :=
  fun i => mix q 1 (placeCentre p y) squash y.1 i

/-- The placed point. -/
noncomputable def placePoint (q : ℕ) (p : LevelTuple K l) (y : TotalInf k l) :
    Total 0 (M + k) l :=
  joinTotal (placeHead q p y, y.2)

/-- The derivative of placing at a point, on a vector. -/
noncomputable def placeVec (M q : ℕ) (y : ℕ → ℝ) (u : (ℕ → ℝ) × (Fin k → ℝ)) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  euclid 0 (M + k) (0, Fin.addCases
    (fun i : Fin M => if (i : ℕ) < q then 0
      else deriv squash (y ((i : ℕ) - q)) * u.1 ((i : ℕ) - q))
    u.2)

/-- The derivative of placing is the shift of the padded vector. -/
theorem shiftLin_padVec_eq_placeVec (x : Fin r → ℝ) (u : (Fin r → ℝ) × (Fin k → ℝ)) :
    shiftLin M k q 1 (fun j => deriv squash (extendZero r x j)) (padVec M r k u) =
      placeVec M q (extendZero r x) (extendZero r u.1, u.2) := by
  ext a
  rcases a with a | a
  · exact a.elim0
  induction a using Fin.addCases with
  | left i =>
    rw [shiftLin_padVec_castAdd, placeVec, euclid_addCases_castAdd]
    simp
  | right j =>
    rw [shiftLin_natAdd, padVec_natAdd]
    exact (euclid_addCases_natAdd _ u.2 j).symm

variable {p : LevelTuple K l} (hp : IsBoundedTuple r p)

include hp in
/-- The entries of a bounded tuple are disjoint in `ℝ^r`. -/
theorem exists_placeUnion :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) r k k
      (fun j => ((tailIndex M k).obj K j).len) l,
      τ.I = p.1.1 ∧ τ.graphInf = ⋃ β, p.1.2 β := by
  choose σ hI hG using hp
  obtain ⟨τ, hτI, hτ⟩ := StrSimplex.exists_iUnion_graphInf p.1.1 σ hI fun β γ hne => by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have hs : ∀ δ, x ∈ (σ δ).M → x.toInf ∈ GraphInf.support _ _ (p.1.2 δ) := fun δ h => by
      rw [← hG δ, GraphInf.support, (σ δ).image_graphInf]
      exact ⟨x, h, rfl⟩
    exact Set.disjoint_left.1 (p.2.2 hne) (hs β hx) (hs γ hx')
  exact ⟨τ, hτI, hτ.trans (Set.iUnion_congr hG)⟩

/-- One structured simplex with all entries of a bounded tuple. -/
noncomputable def placeUnion : StrSimplex (EuclideanSpace ℝ (Fin k))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) r k k
    (fun j => ((tailIndex M k).obj K j).len) l :=
  (exists_placeUnion hp).choose

/-- The intervals of the union. -/
theorem placeUnion_I : (placeUnion hp).I = p.1.1 :=
  (exists_placeUnion hp).choose_spec.1

/-- The graph of the union. -/
theorem placeUnion_graphInf : (placeUnion hp).graphInf = ⋃ β, p.1.2 β :=
  (exists_placeUnion hp).choose_spec.2

/-- The points of the union lie over the entries. -/
theorem image_placeUnion_M :
    Total.toInf '' (placeUnion hp).M = ⋃ β, GraphInf.support _ _ (p.1.2 β) := by
  rw [← StrSimplex.image_graphInf, placeUnion_graphInf, Set.image_iUnion]
  rfl

/-- A point of the union lies over an entry. -/
theorem exists_entry {x : Total r k l} (hx : x ∈ (placeUnion hp).M) :
    ∃ β, x.toInf ∈ GraphInf.support _ _ (p.1.2 β) :=
  Set.mem_iUnion.1 ((image_placeUnion_M hp).subset ⟨x, hx, rfl⟩)

/-- Near a point of the union there is only its entry. -/
theorem eventually_placeCentre_eq {x : Total r k l} (hx : x ∈ (placeUnion hp).M) :
    ∀ᶠ z in 𝓝[(placeUnion hp).M] x, placeCentre p z.toInf = placeCentre p x.toInf := by
  choose σ hI hG using id hp
  have hs : ∀ β (z : Total r k l), z ∈ (σ β).M ↔ z.toInf ∈ GraphInf.support _ _ (p.1.2 β) := by
    intro β z
    rw [← hG β, GraphInf.support, (σ β).image_graphInf]
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨z', h, e⟩ => Total.toInf_injective e ▸ h⟩
  have hd : Pairwise (Function.onFun Disjoint fun β => (σ β).M) := fun β γ hne =>
    Set.disjoint_left.2 fun z hz hz' =>
      Set.disjoint_left.1 (p.2.2 hne) ((hs β z).1 hz) ((hs γ z).1 hz')
  obtain ⟨β, hβ⟩ := exists_entry hp hx
  have hnot := PBordSimplex.notMem_closure_iUnion_ne p.1.1 (fun γ => (σ γ).toPBordSimplex) hI hd β x
    ((hs β x).2 hβ)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hnot)] with z hz hzc
  obtain ⟨γ, hγ⟩ := exists_entry hp hz
  by_cases hγβ : γ = β
  · subst hγβ
    rw [placeCentre_eq hγ, placeCentre_eq hβ]
  · exact absurd (subset_closure (Set.mem_iUnion.2 ⟨⟨γ, hγβ⟩, (hs γ z).2 hγ⟩)) hzc

/-- **The local form of placing.** -/
theorem exists_placeHead_local (hqr : q + r ≤ M) {x : Total r k l} (hx : x ∈ (placeUnion hp).M) :
    ∃ G : Ambient r k l → Fin M → ℝ, ContDiff ℝ ∞ G ∧
      (∀ u, fderiv ℝ G x.toAmbient (u, 0, 0) = 0 → u = 0) ∧
      (∀ᶠ z in 𝓝[(placeUnion hp).M] x, placeHead q p z.toInf = G z.toAmbient) ∧
      ∀ (u : Fin r → ℝ) (v : Fin k → ℝ) (i : Fin M), fderiv ℝ G x.toAmbient (u, v, 0) i =
        shiftLin M k q 1 (fun j => deriv squash (extendZero r x.1 j)) (padVec M r k (u, v))
          (Sum.inr (Fin.castAdd k i)) := by
  set w := placeCentre p x.toInf
  have hτ : ContDiff ℝ ∞ fun _ : Fin (l + 1) → ℝ => (1 : ℝ) := contDiff_const
  have hν : ∀ i, ContDiff ℝ ∞ fun _ : Fin (l + 1) → ℝ => w i := fun i => contDiff_const
  refine ⟨fun e => mixFin q 1 w squash r M e.1,
    contDiff_mixFin (τ := fun _ => 1) (ν := fun _ => w) hτ hν contDiff_squash, fun u hu =>
      mixFin_fderiv_eq_zero (τ := fun _ => 1) (ν := fun _ => w) hqr hτ hν contDiff_squash
        deriv_squash_pos x.toAmbient ⟨zero_le_one, le_rfl⟩ u hu,
    ?_, fun u v i => ?_⟩
  · filter_upwards [eventually_placeCentre_eq hp hx] with z hz
    funext i
    rw [placeHead, hz]
    rfl
  · refine (mixFin_fderiv_apply (τ := fun _ => 1) (ν := fun _ => w) hτ hν contDiff_squash
      x.toAmbient u v i).trans ?_
    rw [shiftLin_padVec_castAdd]
    rfl

/-- Placing is injective on the union. -/
theorem injOn_placeHead (hqr : q + r ≤ M) :
    Set.InjOn (fun x : Total r k l => ((placeHead q p x.toInf, x.2) : Total M k l))
      (placeUnion hp).M := by
  intro x _ x' _ he
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  exact Prod.ext (eq_of_mixFin_eq hqr ⟨zero_le_one, le_rfl⟩ strictMono_squash (by simp [squash])
    (w := placeCentre p x.toInf) (w' := placeCentre p x'.toInf) h1) h2

/-- The placed union is a family over the boxes of the last directions. -/
theorem isFamily_placeHead (hqr : q + r ≤ M) :
    IsFamily k (fun j => placeIntervals p (Fin.natAdd M j))
      ((fun x : Total r k l => ((placeHead q p x.toInf, x.2) : Total M k l)) ''
        (placeUnion hp).M) := by
  have hf := (placeUnion hp).toPBordSimplex.isFamily.image (fun x => placeHead q p x.toInf)
    (fun x hx => by
      obtain ⟨G, h1, h2, h3, -⟩ := exists_placeHead_local hp hqr hx
      exact ⟨G, h1, h2, h3⟩)
    (injOn_placeHead hp hqr)
  have hJ : (fun j => placeIntervals p (Fin.natAdd M j)) = (placeUnion hp).I :=
    (funext (placeIntervals_natAdd p)).trans (placeUnion_I hp).symm
  rw [hJ]
  exact hf

variable (hK : ∀ i : Fin M, q ≤ (i : ℕ) → (K (Fin.castAdd k i)).len = 1)

include hK in
/-- The placed points lie in the standard gaps of their cells. -/
theorem inGap_placeHead {y : TotalInf k l} {β : Fin (DeltaN.numCells ((headIndex M k).obj K))}
    (hy : y ∈ GraphInf.support _ _ (p.1.2 β)) (i : Fin M) :
    (placeIntervals p (Fin.castAdd k i)).InGap
      ((DeltaN.cellEquiv ((headIndex M k).obj K)).symm β i) y.2.2 (placeHead q p y i) := by
  set c : ∀ i : Fin M, Fin (K (Fin.castAdd k i)).len :=
    (DeltaN.cellEquiv ((headIndex M k).obj K)).symm β with hc
  have hz : 4 * ((c i : ℕ) : ℝ) - 1 < placeHead q p y i ∧
      placeHead q p y i < 4 * ((c i : ℕ) : ℝ) + 1 := by
    rw [placeHead, placeCentre_eq hy, mix_one]
    by_cases hi : (i : ℕ) < q
    · simp only [hi, if_true, centreOf, dif_pos i.2, Fin.eta]
      rw [← hc]
      constructor <;> linarith
    · have h0 : (c i : ℕ) = 0 := by
        have := hK i (not_lt.1 hi)
        omega
      obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1
        (squash_sq_lt_one (y.1 ((i : ℕ) - q))))
      simp only [hi, if_false, h0, Nat.cast_zero, mul_zero]
      constructor <;> linarith
  rw [placeIntervals_castAdd]
  change 4 * (((c i).castSucc : ℕ) : ℝ) - 1 < placeHead q p y i ∧
    placeHead q p y i < 4 * (((c i).succ : ℕ) : ℝ) - 3
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith [hz.1, hz.2]

variable (hqr : q + r ≤ M)

include hK hp hqr in
/-- **The placed family of bordisms.** -/
noncomputable def placeBord : PBordSimplex 0 k (M + k) (fun i => (K i).len) l :=
  IsFamily.toTangBord (placeIntervals p) (isFamily_placeHead hp hqr) (by
    rintro _ ⟨x, hx, rfl⟩ i
    obtain ⟨β, hβ⟩ := exists_entry hp hx
    exact ⟨_, inGap_placeHead hK hβ i⟩)

/-- The points of the placed family over the union. -/
theorem placeBord_M_eq_image :
    (placeBord hp hK hqr).M = (fun x : Total r k l => placePoint q p x.toInf) ''
      (placeUnion hp).M := by
  change joinTotal '' _ = _
  rw [Set.image_image]
  rfl

/-- **The points of the placed family** are the placed points of the entries. -/
theorem placeBord_M :
    (placeBord hp hK hqr).M = placePoint q p '' ⋃ β, GraphInf.support _ _ (p.1.2 β) := by
  rw [placeBord_M_eq_image, ← image_placeUnion_M hp, Set.image_image]

include hp hqr in
/-- Placing is injective on the points of the union. -/
theorem injOn_placePoint :
    Set.InjOn (fun x : Total r k l => placePoint q p x.toInf) (placeUnion hp).M := by
  intro x hx x' hx' he
  have e := congrArg headTotal he
  simp only [placePoint, headTotal_joinTotal] at e
  exact injOn_placeHead hp hqr hx hx' e

/-- **The vertical planes of the placed family** are the images of those of the union. -/
theorem verticalPlane_placeBord {x : Total r k l} (hx : x ∈ (placeUnion hp).M) :
    verticalPlane (placeBord hp hK hqr).M (placePoint q p x.toInf) =
      (verticalSpace (placeUnion hp).M x).map
        ((shiftLin M k q 1 fun j => deriv squash (extendZero r x.1 j)).comp
          (padVec M r k)).toLinearMap := by
  set τ := placeUnion hp
  obtain ⟨G, hG, hGinj, heq, hGd⟩ := exists_placeHead_local hp hqr hx
  have hloc : ∀ z ∈ τ.M, ∃ G : Ambient r k l → Fin M → ℝ, ContDiff ℝ ∞ G ∧
      (∀ u, fderiv ℝ G z.toAmbient (u, 0, 0) = 0 → u = 0) ∧
      ∀ᶠ y in 𝓝[τ.M] z, placeHead q p y.toInf = G y.toAmbient := fun z hz => by
    obtain ⟨G, h1, h2, h3, -⟩ := exists_placeHead_local hp hqr hz
    exact ⟨G, h1, h2, h3⟩
  have himg := τ.toPBordSimplex.isFamily.image (fun x => placeHead q p x.toInf) hloc
    (injOn_placeHead hp hqr)
  have hmem : ((placeHead q p x.toInf, x.2) : Total M k l) ∈
      (fun y : Total r k l => ((placeHead q p y.toInf, y.2) : Total M k l)) '' τ.M := ⟨x, hx, rfl⟩
  obtain ⟨-, c, F, -, hF, -⟩ := himg.submersion _ hmem
  have hset : (placeBord hp hK hqr).M = joinTotal ''
      ((fun y : Total r k l => ((placeHead q p y.toInf, y.2) : Total M k l)) '' τ.M) := rfl
  ext w
  rw [Submodule.mem_map, mem_verticalPlane_iff, hset,
    show placePoint q p x.toInf = joinTotal ((placeHead q p x.toInf, x.2) : Total M k l) from rfl,
    mem_verticalSpace_joinTotal _ hmem hF,
    τ.toPBordSimplex.isFamily.verticalSpace_image (fun x => placeHead q p x.toInf) hloc
      (injOn_placeHead hp hqr) hx hG hGinj heq]
  constructor
  · rintro ⟨v, hv, h3, h4⟩
    refine ⟨v, hv, ?_⟩
    ext a
    rcases a with a | a
    · exact a.elim0
    induction a using Fin.addCases with
    | left i => exact (hGd v.1 v.2 i).symm.trans (congrFun h3 i)
    | right j =>
      exact ((shiftLin_natAdd _ j).trans (padVec_natAdd _ j)).trans (congrFun h4 j)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, hv, funext fun i => hGd v.1 v.2 i, funext fun j => ?_⟩
    exact ((shiftLin_natAdd (padVec M r k v) j).trans (padVec_natAdd _ j)).symm

end HigherTangle.Bridge
