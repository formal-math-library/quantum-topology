import Canon.Lemmas.Supplements.CobordismAction.FlatPicture

/-!
# Tuples of flat bordisms with straight pictures

Disjoint open parts of `ℝ³` with common times, positions and functions of the coordinates form a
tuple of framed bordisms with pictures.  The structure maps of these tuples, the selection of
intervals, the restriction of parameters and the unions, are given by the same operations on the
data.

## Main definitions

* `Supplements.FlatTuple`: the data.
* `Supplements.FlatTuple.toTuple`: the tuple of bordisms with pictures.

## Main results

* `Supplements.FlatTuple.toTuple_reindex`, `Supplements.FlatTuple.toTuple_spatial`,
  `Supplements.FlatTuple.toTuple_gamma`: the structure maps.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {J : Cell} {m m' l l' r : ℕ} {k k' : Fin 3 → ℕ}

/-- The parameters of a point moved along an operator. -/
def moveParam (f : Fin (l' + 1) →o Fin (l + 1)) (q : SpacePoint l') : SpacePoint l :=
  (q.1, ExtSimplex.map f q.2)

/-- Moving the parameters is continuous. -/
theorem continuous_moveParam (f : Fin (l' + 1) →o Fin (l + 1)) : Continuous (moveParam f) :=
  continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)

/-- A map with parameters moved along an operator. -/
def pullParam {A B : Type*} (f : Fin (l' + 1) →o Fin (l + 1)) (F : A × (Fin (l + 1) → ℝ) → B)
    (q : A × (Fin (l' + 1) → ℝ)) : B :=
  F (q.1, ExtSimplex.pushforward f q.2)

/-- The parameters enter a smooth map linearly. -/
theorem contDiff_pullParam {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Fin (l' + 1) →o Fin (l + 1))
    {F : A × (Fin (l + 1) → ℝ) → B} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (pullParam f F) :=
  hF.comp (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd))

/-- The derivative of a map with moved parameters in a direction without parameters. -/
theorem fderiv_pullParam {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Fin (l' + 1) →o Fin (l + 1))
    {F : A × (Fin (l + 1) → ℝ) → B} (hF : ContDiff ℝ ∞ F) (q : A × (Fin (l' + 1) → ℝ)) (v : A) :
    fderiv ℝ (pullParam f F) q (v, 0) = fderiv ℝ F (q.1, ExtSimplex.pushforward f q.2) (v, 0) := by
  let b : A × (Fin (l' + 1) → ℝ) →L[ℝ] A × (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.id ℝ A).prodMap (ExtSimplex.pushforward f)
  have h : HasFDerivAt (fun q => F (b q)) _ q :=
    ((hF.differentiable (by simp)) (b q)).hasFDerivAt.comp q b.hasFDerivAt
  refine (DFunLike.congr_fun h.fderiv (v, 0)).trans ?_
  exact congrArg (fderiv ℝ F _) (Prod.ext rfl (ExtSimplex.pushforward f).map_zero)

/-- The derivatives of functions of one coordinate with moved parameters. -/
theorem coordinateSlope_pullParam (f : Fin (l' + 1) →o Fin (l + 1))
    {φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ} (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q : SpacePoint l') :
    coordinateSlope (fun i => pullParam f (φ i)) (q.1, q.2.1) =
      coordinateSlope φ ((moveParam f q).1, (moveParam f q).2.1) :=
  funext fun i => fderiv_pullParam f (hφ i) _ _

/-- The image of a point under functions with moved parameters. -/
theorem coordinateTarget_pullParam (f : Fin (l' + 1) →o Fin (l + 1))
    {θ : Fin (l + 1) →o Fin (J.dim + 1)} {φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ}
    (q : SpacePoint l') : coordinateTarget (J := J) (θ.comp f) (fun i => pullParam f (φ i)) q =
      coordinateTarget θ φ (moveParam f q) :=
  Prod.ext rfl (ExtSimplex.map_comp f θ q.2)

section Pull

variable {I : ∀ i : Fin 3, IntSimplex (k i) l} {τ : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ}
  {D U : Set (SpacePoint l)} {p : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ}
  {g : Ambient r 3 l → Fin 3 → ℝ} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
  {φ : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- Times with moved parameters. -/
theorem IsTimeMap.spatial (h : IsTimeMap I τ D) (f : Fin (l' + 1) →o Fin (l + 1)) :
    IsTimeMap (fun i => (I i).spatial f) (pullParam f τ) (moveParam f ⁻¹' D) where
  smooth := contDiff_pullParam f h.smooth
  isOpen := h.isOpen.preimage (continuous_moveParam f)
  isClosed q hq hbox := h.isClosed _ (map_mem_closure (continuous_moveParam f) hq fun _ h => h) hbox
  bounded := h.bounded.subset (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨moveParam f q, hq, rfl⟩)
  cut i j q hq h₁ h₂ w := by
    obtain ⟨v, hv⟩ := h.cut i j (moveParam f q) hq h₁ h₂ w
    refine ⟨v, fun j' hj => ?_⟩
    rw [fderiv_pullParam f h.smooth]
    exact hv j' hj

/-- Positions with moved parameters. -/
theorem IsPositionMap.spatial (h : IsPositionMap I τ D p g) (f : Fin (l' + 1) →o Fin (l + 1)) :
    IsPositionMap (fun i => (I i).spatial f) (pullParam f τ) (moveParam f ⁻¹' D) (pullParam f p)
      (fun e => g (Ambient.map r 3 f e)) where
  le := h.le
  smooth := contDiff_pullParam f h.smooth
  bounded := h.bounded.subset (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨moveParam f q, hq, rfl⟩)
  smooth_read := h.smooth_read.comp (Ambient.map r 3 f).contDiff
  read q hq := h.read (moveParam f q) hq

/-- Pictures with moved parameters. -/
theorem IsStraightPicture.spatial (h : IsStraightPicture J θ I τ D φ U) (hτ : ContDiff ℝ ∞ τ)
    (f : Fin (l' + 1) →o Fin (l + 1)) : IsStraightPicture J (θ.comp f) (fun i => (I i).spatial f)
      (pullParam f τ) (moveParam f ⁻¹' D) (fun i => pullParam f (φ i)) (moveParam f ⁻¹' U) := by
  refine ⟨fun i => contDiff_pullParam f (h.smooth i),
    h.isOpen.preimage (continuous_moveParam f), fun q hq => ?_, fun q hq i hi => ?_,
    fun q hq => ?_, fun q hq h₀ => ?_, fun q hq => h.avoids (moveParam f q) hq,
    fun q hq j h₁ h₂ => ?_, fun q hq hU => ?_⟩
  · rw [coordinateTarget_pullParam]
    exact h.mapsTo (moveParam f q) hq
  · rw [coordinateSlope_pullParam f h.smooth]
    exact h.slope_pos (moveParam f q) hq i hi
  · rw [coordinateSlope_pullParam f h.smooth]
    exact h.slope_nonneg (moveParam f q) hq
  · rw [coordinateTarget_pullParam]
    rw [coordinateSlope_pullParam f h.smooth] at h₀
    exact h.rest (moveParam f q) hq h₀
  · rw [coordinateTarget_pullParam, coordinateSlope_pullParam f h.smooth]
    simp only [fderiv_pullParam f hτ]
    exact h.cut (moveParam f q) hq j h₁ h₂
  · rw [coordinateTarget_pullParam]
    exact h.collapse (moveParam f q) ⟨hq.1, map_mem_closure (continuous_moveParam f) hq.2
      fun _ h => h⟩ hU

end Pull

/-- Disjoint open parts of `ℝ³` with common times, positions and functions of the coordinates which
give a straight picture to the cell `J`. -/
structure FlatTuple (J : Cell) (m : ℕ) (k : Fin 3 → ℕ) (l r : ℕ) where
  /-- The operator on the parameters. -/
  op : Fin (l + 1) →o Fin (J.dim + 1)
  /-- The intervals. -/
  I : ∀ i : Fin 3, IntSimplex (k i) l
  /-- The times of the points. -/
  time : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin 3 → ℝ
  /-- The positions of the points. -/
  place : (Fin 3 → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ
  /-- The points as read from positions and times. -/
  read : Ambient r 3 l → Fin 3 → ℝ
  /-- The functions of the coordinates. -/
  coord : Fin 3 → ℝ × (Fin (l + 1) → ℝ) → ℝ
  /-- The points on strands. -/
  tube : Set (SpacePoint l)
  /-- The parts of `ℝ³`. -/
  part : Fin m → Set (SpacePoint l)
  /-- The parts are open. -/
  isOpen_part : ∀ β, IsOpen (part β)
  /-- The parts are disjoint. -/
  disjoint : Pairwise (Function.onFun Disjoint part)
  /-- The times are independent at the cuts. -/
  isTimeMap : IsTimeMap I time (⋃ β, part β)
  /-- The points are read from their positions and times. -/
  isPositionMap : IsPositionMap I time (⋃ β, part β) place read
  /-- The functions give a picture. -/
  isStraightPicture : IsStraightPicture J op I time (⋃ β, part β) coord tube

namespace FlatTuple

variable (X : FlatTuple J m k l r)

/-- Some of the parts have times. -/
theorem isTimeMap_biUnion (S : Set (Fin m)) : IsTimeMap X.I X.time (⋃ β ∈ S, X.part β) := by
  refine X.isTimeMap.mono (Set.iUnion₂_subset_iUnion _ _)
    (isOpen_biUnion fun β _ => X.isOpen_part β) fun q hq => ?_
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hq.2
  obtain ⟨q', hq', hS⟩ := mem_closure_iff.1 hq.1 _ (X.isOpen_part γ) hγ
  obtain ⟨β, hβ, hq''⟩ := Set.mem_iUnion₂.1 hS
  obtain rfl : β = γ := by
    by_contra h
    exact Set.disjoint_left.1 (X.disjoint h) hq'' hq'
  exact Set.mem_biUnion hβ hγ

/-- One of the parts has times. -/
theorem isTimeMap_part (β : Fin m) : IsTimeMap X.I X.time (X.part β) := by
  simpa using X.isTimeMap_biUnion {β}

/-- The points of one part are read from their positions and times. -/
theorem isPositionMap_part (β : Fin m) : IsPositionMap X.I X.time (X.part β) X.place X.read :=
  X.isPositionMap.mono (timeDomain_mono (Set.subset_iUnion _ _))

/-- The framed bordism of one part. -/
def bordism (β : Fin m) : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l :=
  StrSimplex.flat (X.isTimeMap_part β) (X.isPositionMap_part β)

/-- The points of the bordism of one part are the places of its points. -/
theorem mem_support {β : Fin m} {x : TotalInf 3 l}
    (hx : x ∈ FramedGraph.support (X.bordism β).graphInf) :
    ∃ q ∈ timeDomain X.I X.time (X.part β), flatPlace X.time X.place q = x := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [bordism, StrSimplex.graphInf_flat] at hw
  obtain ⟨q, hq, v, rfl⟩ := hw
  exact ⟨q, hq, rfl⟩

/-- The tuple of framed bordisms with pictures. -/
def toTuple : PictureTuple J m k l :=
  ⟨(X.op, ⟨(X.I, fun β => (X.bordism β).graphInf), ⟨r, fun β => ⟨X.bordism β, rfl, rfl⟩⟩,
      fun β γ hβγ => Set.disjoint_left.2 fun x hx hx' => by
        obtain ⟨q, hq, rfl⟩ := X.mem_support hx
        obtain ⟨q', hq', hqq⟩ := X.mem_support hx'
        have h := injOn_flatPlace X.isPositionMap ⟨Set.mem_iUnion_of_mem γ hq'.1, hq'.2⟩
          ⟨Set.mem_iUnion_of_mem β hq.1, hq.2⟩ hqq
        exact Set.disjoint_left.1 (X.disjoint hβγ) hq.1 (h ▸ hq'.1)⟩,
      fun β => straightPicture X.I X.time (X.part β) X.place X.coord X.tube),
    fun β => (X.isStraightPicture.mono (fun _ => OrderHom.id) (Set.subset_iUnion _ β)).isPicture
      (X.isTimeMap_part β) (X.isPositionMap_part β)⟩

/-- The data over a smaller box with selected intervals. -/
def reindex (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) : FlatTuple J m k' l r :=
  have h : ∀ D, timeDomain (fun i => (X.I i).reindex (e i)) X.time D ⊆ timeDomain X.I X.time D :=
    fun _ _ hq => ⟨hq.1, boxFamily_reindex_subset X.I e hq.2⟩
  { X with
    I := fun i => (X.I i).reindex (e i)
    isTimeMap := ⟨X.isTimeMap.smooth, X.isTimeMap.isOpen, fun q hq hbox =>
      X.isTimeMap.isClosed q hq (boxFamily_reindex_subset X.I e hbox),
      X.isTimeMap.bounded.subset (Set.image_mono (h _)),
      fun i j q hq => X.isTimeMap.cut i (e i j) q (h _ hq)⟩
    isPositionMap := X.isPositionMap.mono (h _)
    isStraightPicture := X.isStraightPicture.mono e subset_rfl }

/-- Selecting intervals of the data selects those of the bordisms. -/
theorem toTuple_reindex (e : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    (X.reindex e).toTuple = X.toTuple.reindex e := by
  refine PictureTuple.ext rfl (Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_)))
    (funext fun β => Set.ext fun z => ?_)
  · change z ∈ ((X.reindex e).bordism β).graphInf ↔ z ∈ (X.bordism β).graphInf ∧
      z.1.1.2 ∈ boxFamily fun i => (X.I i).reindex (e i)
    rw [bordism, bordism, StrSimplex.graphInf_flat, StrSimplex.graphInf_flat]
    constructor
    · rintro ⟨q, hq, v, rfl⟩
      exact ⟨⟨q, ⟨hq.1, boxFamily_reindex_subset X.I e hq.2⟩, v, rfl⟩, hq.2⟩
    · rintro ⟨⟨q, hq, v, rfl⟩, hbox⟩
      exact ⟨q, ⟨hq.1, hbox⟩, v, rfl⟩
  · constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, ⟨⟨hq.1.1, boxFamily_reindex_subset X.I e hq.1.2⟩, hq.2⟩, rfl⟩, hq.1.2⟩
    · rintro ⟨⟨q, hq, rfl⟩, hbox⟩
      exact ⟨q, ⟨⟨hq.1.1, hbox⟩, hq.2⟩, rfl⟩

/-- The data with parameters restricted along an operator. -/
def spatial (f : Fin (l' + 1) →o Fin (l + 1)) : FlatTuple J m k l' r where
  op := X.op.comp f
  I i := (X.I i).spatial f
  time := pullParam f X.time
  place := pullParam f X.place
  read e := X.read (Ambient.map r 3 f e)
  coord i := pullParam f (X.coord i)
  tube := moveParam f ⁻¹' X.tube
  part β := moveParam f ⁻¹' X.part β
  isOpen_part β := (X.isOpen_part β).preimage (continuous_moveParam f)
  disjoint _ _ h := (X.disjoint h).preimage _
  isTimeMap := by
    rw [← Set.preimage_iUnion]
    exact IsTimeMap.spatial X.isTimeMap f
  isPositionMap := by
    rw [← Set.preimage_iUnion]
    exact IsPositionMap.spatial X.isPositionMap f
  isStraightPicture := by
    rw [← Set.preimage_iUnion]
    exact IsStraightPicture.spatial X.isStraightPicture X.isTimeMap.smooth f

/-- Restricting the parameters of the data restricts those of the bordisms. -/
theorem toTuple_spatial (f : Fin (l' + 1) →o Fin (l + 1)) :
    (X.spatial f).toTuple = X.toTuple.spatial f := by
  refine PictureTuple.ext rfl (Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_)))
    (funext fun β => Set.ext fun z => ?_)
  · change z ∈ ((X.spatial f).bordism β).graphInf ↔ GraphInf.map f z ∈ (X.bordism β).graphInf
    rw [bordism, bordism, StrSimplex.graphInf_flat, StrSimplex.graphInf_flat]
    have key : ∀ (q : SpacePoint l') v,
        GraphInf.map f (flatPoint (pullParam f X.time) (pullParam f X.place) q v) =
          flatPoint X.time X.place (moveParam f q) v := fun q v => by
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
      · exact congrArg (extendZero r) (fderiv_pullParam f X.isPositionMap.smooth _ v)
      · exact fderiv_pullParam f X.isTimeMap.smooth _ v
    constructor
    · rintro ⟨q, hq, v, rfl⟩
      exact ⟨moveParam f q, hq, v, key q v⟩
    · rintro ⟨⟨u, s⟩, hq, v, hz⟩
      obtain rfl : ExtSimplex.map f z.1.1.2.2 = s := congrArg (fun z => z.1.1.2.2) hz
      have hz' := hz.trans (key (u, z.1.1.2.2) v).symm
      exact ⟨(u, z.1.1.2.2), hq, v, Prod.ext (Prod.ext (Prod.ext (congrArg (fun z => z.1.1.1) hz')
        (Prod.ext (congrArg (fun z => z.1.1.2.1) hz') rfl)) (congrArg (fun z => z.1.2) hz'))
          (congrArg (fun z => z.2) hz')⟩
  · change z ∈ straightPicture _ _ _ _ _ _ ↔ (TotalInf.map f z.1, z.2) ∈ straightPicture _ _ _ _ _ _
    have key : ∀ q : SpacePoint l', (TotalInf.map f (straightPoint (pullParam f X.time)
        (pullParam f X.place) (fun i => pullParam f (X.coord i)) q).1, (straightPoint
          (pullParam f X.time) (pullParam f X.place) (fun i => pullParam f (X.coord i)) q).2) =
        straightPoint X.time X.place X.coord (moveParam f q) := fun q =>
      Prod.ext rfl (Prod.ext rfl (congrArg (fun a => matrixLine (Matrix.diagonal a))
        (coordinateSlope_pullParam f X.isStraightPicture.smooth q)))
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨moveParam f q, hq, (key q).symm⟩
    · rintro ⟨⟨u, s⟩, hq, hz⟩
      obtain rfl : s = ExtSimplex.map f z.1.2.2 := congrArg (fun z => z.1.2.2) hz
      have hz' := (key (u, z.1.2.2)).trans hz
      exact ⟨(u, z.1.2.2), hq, Prod.ext (Prod.ext (congrArg (fun z => z.1.1) hz')
        (Prod.ext (congrArg (fun z => z.1.2.1) hz') rfl)) (congrArg (fun z => z.2) hz')⟩

/-- The parts over the fibres of a map are those that do not go to the base point. -/
theorem iUnion_gamma (f : Fin (m + 1) → Fin (m' + 1)) :
    ⋃ j : Fin m', ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), X.part β =
      ⋃ β ∈ {β : Fin m | f β.succ ≠ 0}, X.part β := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, β, hβ, hq⟩
    exact ⟨β, hβ ▸ j.succ_ne_zero, hq⟩
  · rintro ⟨β, hβ, hq⟩
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hβ
    exact ⟨j, β, hj.symm, hq⟩

/-- The unions of the parts over the fibres of a map. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) : FlatTuple J m' k l r :=
  { X with
    part := fun j => ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), X.part β
    isOpen_part := fun j => isOpen_iUnion fun β => isOpen_iUnion fun _ => X.isOpen_part β
    disjoint := fun j j' hj => by
      simp only [Function.onFun, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      exact fun β hβ β' hβ' => X.disjoint fun h => hj (Fin.succ_injective _ (by
        rw [← hβ, ← hβ', h]))
    isTimeMap := X.iUnion_gamma f ▸ X.isTimeMap_biUnion _
    isPositionMap := X.iUnion_gamma f ▸
      X.isPositionMap.mono (timeDomain_mono (Set.iUnion₂_subset_iUnion _ _))
    isStraightPicture := X.iUnion_gamma f ▸
      X.isStraightPicture.mono (fun _ => OrderHom.id) (Set.iUnion₂_subset_iUnion _ _) }

/-- Uniting parts of the data unites the bordisms. -/
theorem toTuple_gamma (f : Fin (m + 1) → Fin (m' + 1)) :
    (X.gamma f).toTuple = X.toTuple.gamma f := by
  refine PictureTuple.ext rfl (Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun z => ?_)))
    (funext fun j => Set.ext fun z => ?_)
  · change z ∈ ((X.gamma f).bordism j).graphInf ↔
      z ∈ ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), (X.bordism β).graphInf
    simp only [bordism, StrSimplex.graphInf_flat, Set.mem_iUnion]
    constructor
    · rintro ⟨q, ⟨hq, hbox⟩, v, rfl⟩
      obtain ⟨β, hβ, hq⟩ := Set.mem_iUnion₂.1 hq
      exact ⟨β, hβ, q, ⟨hq, hbox⟩, v, rfl⟩
    · rintro ⟨β, hβ, q, ⟨hq, hbox⟩, v, rfl⟩
      exact ⟨q, ⟨Set.mem_iUnion₂.2 ⟨β, hβ, hq⟩, hbox⟩, v, rfl⟩
  · change z ∈ straightPicture _ _ _ _ _ _ ↔ z ∈ ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ),
      straightPicture X.I X.time (X.part β) X.place X.coord X.tube
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, ⟨⟨hq, hbox⟩, hU⟩, rfl⟩
      obtain ⟨β, hβ, hq⟩ := Set.mem_iUnion₂.1 hq
      exact ⟨β, hβ, q, ⟨⟨hq, hbox⟩, hU⟩, rfl⟩
    · rintro ⟨β, hβ, q, ⟨⟨hq, hbox⟩, hU⟩, rfl⟩
      exact ⟨q, ⟨⟨Set.mem_iUnion₂.2 ⟨β, hβ, hq⟩, hbox⟩, hU⟩, rfl⟩

end FlatTuple

end Supplements
