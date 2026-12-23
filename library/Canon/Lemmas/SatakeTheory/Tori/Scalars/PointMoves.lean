import Canon.Lemmas.LanglandsTheory.ModuleLabels.Triples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SupportTransfer

/-!
# Spectral points moved to other tuples

A spectral point is a tuple with a map to a prestack on the points of the curve that count at it.
If only such points count at a second tuple over the same algebra, the map restricts to it.  The
result is determined by its tuple, so that moves compose and are natural.

## Main definitions and results

* `SatakeTheory.IsMove`: a family of spectral points is moved from another one.
* `SatakeTheory.exists_isMove`, `SatakeTheory.IsMove.unique`, `SatakeTheory.IsMove.comp`,
  `SatakeTheory.IsMove.trans`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction
open LanglandsTheory.SpectralFibration (Triples tripleAlgebras supportPoints tupleChains CountsAt
  exists_triples_of_countsAt tripleEnd_hom)
open LanglandsTheory.ModuleLabels (startOperations hom_ext_of_const)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K M : SSet.{u + 1}} {q q' q'' : K ⟶ (heckeTuples X).left}

/-- A map of triples that keeps the points, the arrows of algebras and the points of the curve and
forgets the change of operation. -/
structure IsTransfer (G : Triples q' ⟶ Triples q) : Prop where
  /-- The points stay. -/
  point : G ≫ triplePoint q _ = triplePoint q' _
  /-- The operations become constant. -/
  operations : toHomotopy (G ≫ tripleArrow q _) ≫ (heckeTuples X).hom ≫ fst _ _ =
    startOperations q (triplePoint q' _)
  /-- The arrows of algebras stay. -/
  algebras : toHomotopy (G ≫ tripleArrow q _) ≫ (heckeTuples X).hom ≫ snd _ _ = tripleAlgebras q'
  /-- The points of the curve stay. -/
  ends : G ≫ tripleEnd q _ ≫ supportPoints X = tripleEnd q' _ ≫ supportPoints X

namespace IsTransfer

/-- There is at most one such map. -/
theorem unique {G G' : Triples q' ⟶ Triples q} (h : IsTransfer G) (h' : IsTransfer G') : G = G' :=
  hom_ext_of_const (h.point.trans h'.point.symm) (h.operations.trans (by rw [h.point]))
    (h'.operations.trans (by rw [h'.point])) (h.algebras.trans h'.algebras.symm)
    (h.ends.trans h'.ends.symm)

/-- The algebras at the ends of the arrows stay. -/
theorem end_algebras {G : Triples q' ⟶ Triples q} (h : IsTransfer G) :
    G ≫ tripleEnd q _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X =
      tripleEnd q' _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X := by
  have := h.algebras
  rw [← Category.assoc (tripleEnd q _), tripleEnd_hom, ← Category.assoc (tripleEnd q' _),
    tripleEnd_hom]
  simp only [heckeTuples.toAlgebras, Category.assoc]
  rw [← ι₁_comp_assoc, ← Category.assoc (G ▷ Δ[1]), ← toHomotopy_comp, h.algebras]

/-- Such maps compose. -/
theorem comp {G : Triples q'' ⟶ Triples q'} {H : Triples q' ⟶ Triples q} (h : IsTransfer G)
    (h' : IsTransfer H) : IsTransfer (G ≫ H) := by
  have e : toHomotopy ((G ≫ H) ≫ tripleArrow q _) =
      G ▷ Δ[1] ≫ toHomotopy (H ≫ tripleArrow q _) := by
    rw [Category.assoc, toHomotopy_comp]
  refine ⟨by rw [Category.assoc, h'.point, h.point], ?_, ?_, ?_⟩
  · rw [e, Category.assoc, h'.operations, startOperations, whiskerRight_fst_assoc, startOperations,
      ← Category.assoc G, ← Category.assoc G, h.point]
  · rw [e, Category.assoc, h'.algebras, tripleAlgebras, ← Category.assoc, ← toHomotopy_comp,
      h.algebras]
  · rw [Category.assoc, h'.ends, h.ends]

/-- The map of triples over a restricted family of tuples. -/
theorem exists_restrict {G : Triples q' ⟶ Triples q} (h : IsTransfer G) (c : M ⟶ K) :
    ∃ G' : Triples (c ≫ q') ⟶ Triples (c ≫ q), IsTransfer G' ∧
      G' ≫ arrowTriplesMap c rfl (heckeSupport X).hom =
        arrowTriplesMap c rfl (heckeSupport X).hom ≫ G := by
  let N := (heckeSupport X).hom
  let R := arrowTriplesMap (q := q') c rfl N ≫ G
  have hR : R ≫ triplePoint q N = triplePoint (c ≫ q') N ≫ c := by
    rw [Category.assoc, h.point, arrowTriplesMap_point]
  let G' : Triples (c ≫ q') ⟶ Triples (c ≫ q) := triplesLift (c ≫ q) N (triplePoint (c ≫ q') N)
    (R ≫ tripleArrow q N) (R ≫ tripleEnd q N)
    (by rw [← Category.assoc, ← hR, Category.assoc R, triplePoint_comp, Category.assoc R])
    (by rw [Category.assoc R, tripleArrow_comp, Category.assoc R])
  have hp : G' ≫ triplePoint (c ≫ q) N = triplePoint (c ≫ q') N := triplesLift_point _ _ _ _ _ _ _
  have ha : G' ≫ tripleArrow (c ≫ q) N = R ≫ tripleArrow q N := triplesLift_arrow _ _ _ _ _ _ _
  have he : G' ≫ tripleEnd (c ≫ q) N = R ≫ tripleEnd q N := triplesLift_end _ _ _ _ _ _ _
  have hR' : toHomotopy (R ≫ tripleArrow q N) =
      arrowTriplesMap c rfl N ▷ Δ[1] ≫ toHomotopy (G ≫ tripleArrow q N) := by
    rw [Category.assoc, toHomotopy_comp]
  refine ⟨G', ⟨hp, ?_, ?_, ?_⟩, triples_ext ?_ ?_ ?_⟩
  · rw [ha, hR', Category.assoc, h.operations, startOperations, whiskerRight_fst_assoc,
      startOperations]
    have := arrowTriplesMap_point c (q := q') rfl N
    simp only [Category.assoc]
    rw [reassoc_of% this]
  · rw [ha, hR', Category.assoc, h.algebras, tripleAlgebras, ← Category.assoc, ← toHomotopy_comp,
      arrowTriplesMap_arrow]
  · rw [← Category.assoc, he, Category.assoc, Category.assoc, h.ends, ← Category.assoc,
      arrowTriplesMap_end]
  · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc, hp, hR]
  · rw [Category.assoc, arrowTriplesMap_arrow, ha]
  · rw [Category.assoc, arrowTriplesMap_end, he]

end IsTransfer

/-- The map of a family of spectral points on the triples over its tuples. -/
def pointValue (w : K ⟶ (localSystemPoints X W).left) (h : w ≫ (localSystemPoints X W).hom = q) :
    Triples q ⟶ W.points :=
  mappingFibration.adjunctMap (T := Over.mk q) (N := heckeSupport X)
    (W := (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) (Over.homMk w h) ≫ pullback.fst _ _

/-- It lies over the algebras. -/
theorem pointValue_proj (w : K ⟶ (localSystemPoints X W).left)
    (h : w ≫ (localSystemPoints X W).hom = q) :
    pointValue w h ≫ W.proj =
      tripleEnd q _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X := by
  rw [pointValue, Category.assoc]
  refine (congrArg (_ ≫ ·) pullback.condition).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (mappingFibration.adjunctMap_hom _)).trans (Category.assoc _ _ _)

/-- Families of spectral points with the same tuples and maps are equal. -/
theorem points_ext {w w' : K ⟶ (localSystemPoints X W).left}
    (h : w ≫ (localSystemPoints X W).hom = q) (h' : w' ≫ (localSystemPoints X W).hom = q)
    (e : pointValue w h = pointValue w' h') : w = w' := by
  have : (Over.homMk w h : Over.mk q ⟶ localSystemPoints X W) = Over.homMk w' h' :=
    mappingFibration.hom_ext_adjunctMap (pullback.hom_ext e
      ((mappingFibration.adjunctMap_hom _).trans (mappingFibration.adjunctMap_hom _).symm))
  exact congrArg CommaMorphism.left this

/-- A family of spectral points with given tuples and maps. -/
theorem exists_point (q : K ⟶ (heckeTuples X).left) (e : Triples q ⟶ W.points)
    (he : e ≫ W.proj = tripleEnd q _ ≫ (heckeSupport X).hom ≫ heckeTuples.toAlgebras X) :
    ∃ (w : K ⟶ (localSystemPoints X W).left) (h : w ≫ (localSystemPoints X W).hom = q),
      pointValue w h = e := by
  let g : (arrowsOut (heckeSupport X)).obj (Over.mk q) ⟶
      (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj :=
    Over.homMk (pullback.lift e (tripleEnd q _ ≫ (heckeSupport X).hom)
      (he.trans (Category.assoc _ _ _).symm)) (pullback.lift_snd _ _ _)
  refine ⟨(mappingFibration.ofAdjunct g).left, Over.w (mappingFibration.ofAdjunct g), ?_⟩
  exact (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_ofAdjunct g)).trans
    (pullback.lift_fst _ _ _)

/-- The map of a restricted family. -/
theorem pointValue_comp (c : M ⟶ K) (w : K ⟶ (localSystemPoints X W).left)
    (h : w ≫ (localSystemPoints X W).hom = q) :
    pointValue (q := c ≫ q) (c ≫ w) (by rw [Category.assoc, h]) =
      arrowTriplesMap c rfl (heckeSupport X).hom ≫ pointValue w h := by
  refine (congrArg (· ≫ pullback.fst _ _) (mappingFibration.adjunctMap_comp
    (Over.homMk c rfl : Over.mk (c ≫ q) ⟶ Over.mk q) (Over.homMk w h))).trans ?_
  exact Category.assoc _ _ _

/-- A family of spectral points is moved from another one: its maps are those of the other one,
where the change of operation is forgotten. -/
def IsMove (w w' : K ⟶ (localSystemPoints X W).left) : Prop :=
  ∃ G : Triples (w' ≫ (localSystemPoints X W).hom) ⟶ Triples (w ≫ (localSystemPoints X W).hom),
    IsTransfer G ∧ pointValue w' rfl = G ≫ pointValue w rfl

namespace IsMove

variable {w w' w'' : K ⟶ (localSystemPoints X W).left}

/-- The maps of a moved family. -/
theorem exists_transfer (h : IsMove w w') (hq : w' ≫ (localSystemPoints X W).hom = q) :
    ∃ G : Triples q ⟶ Triples (w ≫ (localSystemPoints X W).hom),
      IsTransfer G ∧ pointValue w' hq = G ≫ pointValue w rfl := by
  subst hq
  exact h

/-- **A move is determined by the new tuples.** -/
theorem unique (h : IsMove w w') (h' : IsMove w w'')
    (e : w' ≫ (localSystemPoints X W).hom = w'' ≫ (localSystemPoints X W).hom) : w' = w'' := by
  obtain ⟨G, hG, hw⟩ := h.exists_transfer e
  obtain ⟨G', hG', hw'⟩ := h'
  exact points_ext e rfl (hw.trans ((congrArg (· ≫ pointValue w rfl) (hG.unique hG')).trans
    hw'.symm))

/-- **Moves compose.** -/
theorem trans (h : IsMove w w') (h' : IsMove w' w'') : IsMove w w'' := by
  obtain ⟨G, hG, hw⟩ := h
  obtain ⟨G', hG', hw'⟩ := h'
  exact ⟨G' ≫ G, hG'.comp hG, by rw [hw', hw, Category.assoc]⟩

/-- **Moves are natural.** -/
theorem comp (h : IsMove w w') (c : M ⟶ K) : IsMove (c ≫ w) (c ≫ w') := by
  obtain ⟨G, hG, hw⟩ := h
  obtain ⟨G', hG', e⟩ := hG.exists_restrict c
  refine ⟨G', hG', ?_⟩
  refine (pointValue_comp c w' rfl).trans ((congrArg (_ ≫ ·) hw).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (G' ≫ ·) (pointValue_comp c w rfl).symm)

end IsMove

/-- **Points move to tuples at which no further points count.** -/
theorem exists_isMove (w : K ⟶ (localSystemPoints X W).left) (q : K ⟶ (heckeTuples X).left)
    (halg : w ≫ localSystemPoints.toAlgebras X W = q ≫ heckeTuples.toAlgebras X)
    (hcount : ∀ v : K _⦋0⦌, CountsAt (nerveEquiv ((q ≫ tupleChains X).app _ v))
      (nerveEquiv (((w ≫ (localSystemPoints X W).hom) ≫ tupleChains X).app _ v))) :
    ∃ w', w' ≫ (localSystemPoints X W).hom = q ∧ IsMove w w' := by
  obtain ⟨G, h₁, h₂, h₃⟩ := exists_triples_of_countsAt q (w ≫ (localSystemPoints X W).hom) (𝟙 K)
    (by rw [Category.id_comp, Category.assoc]; exact halg)
    (fun v => by rw [Category.id_comp]; exact hcount v)
  have hG : IsTransfer G := by
    refine ⟨h₁.trans (Category.comp_id _), ?_, ?_, h₃⟩
    · rw [← Category.assoc, h₂, lift_fst, Category.id_comp]
    · rw [← Category.assoc, h₂, lift_snd]
  obtain ⟨w', rfl, hw'⟩ := exists_point q (G ≫ pointValue w rfl)
    (by rw [Category.assoc, pointValue_proj, hG.end_algebras])
  exact ⟨w', rfl, G, hG, hw'⟩

end SatakeTheory
