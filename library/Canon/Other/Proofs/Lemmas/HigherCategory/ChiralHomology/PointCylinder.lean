import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointManifold
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SmallGrid
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Underlying

/-!
# Small grids of discs inside their boxes over the point

Among discs and open subsets of the manifold of the point, small grids of discs map naturally and
strictly into their boxes: a disc of radius `r` around `c` goes onto the round disc of radius
`r / 2` around `(1 + c) / 2`, inscribed in its box. Both functors lie over the tuples of edges.

## Main definitions

* `Canon.SmallGrid.discs`, `Canon.SmallGrid.boxes`: the two functors.
* `Canon.SmallGrid.discsToBoxes`: the natural transformation between them.
-/

open CategoryTheory Opposite Simplicial Set

namespace Canon

open Bordism

/-- The manifold of the point. -/
noncomputable abbrev pointManifold (n : ℕ) :
    FramedSubmanifold n
      ((Fin (PBordFr.point n).family.isBordismFamily_total.ambientDim → ℝ) × (Fin n → ℝ)) :=
  (PBordFr.point n).family.isBordismFamily_total.thickenedManifold (PBordFr.point n).str

/-- Grids of discs among discs and open subsets. -/
noncomputable def DiscsAndOpens.ofGrids {n : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : FramedSubmanifold n E) :
    CoherentInclusion (DiscsAndOpens M) (GridDiscs n) where
  obj X := DiscsAndOpens.of (.inl ((GridDiscs.toLittleDiscs n).obj X).index)
  map f L := DiscsAndOpensHom.discs ((GridDiscs.toLittleDiscs n).map f L)
  map_restrict _ _ _ _ := rfl
  map_id X L := congrArg DiscsAndOpensHom.discs ((GridDiscs.toLittleDiscs n).map_id X L)
  map_comp f g L := congrArg DiscsAndOpensHom.discs ((GridDiscs.toLittleDiscs n).map_comp f g L)

namespace SmallGrid

variable {n : ℕ}

/-- Small grids as families of discs over the point. -/
noncomputable def discs (n : ℕ) :
    SmallGrid n ⥤ ForgetEnrichment SSet.{0} (DiscsAndOpens (pointManifold n)) :=
  toGrid n ⋙ (DiscsAndOpens.ofGrids (pointManifold n)).toUnderlying

/-- Small grids as pieces of the point over their boxes. -/
noncomputable def boxes (n : ℕ) :
    SmallGrid n ⥤ ForgetEnrichment SSet.{0} (DiscsAndOpens (pointManifold n)) :=
  toCutBoxes n ⋙ CutBoxes.pieces (pointManifold n) (MultiSimplex.zero n)
    (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0) ⋙
      (DiscsAndOpens.ofOpens (pointManifold n)).toUnderlying

/-- A disc of a small grid as an embedded disc in the unit disc. -/
noncomputable def place (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) (l : ℕ) :
    RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l where
  map := 𝟙 _
  centre _ := ContinuousMap.const _ (X.toGridDiscs.centre β)
  radius _ := ContinuousMap.const _ (if n = 0 then 1 else X.toGridDiscs.radius)
  radius_pos _ _ := by
    by_cases h : n = 0 <;> simp [h, X.toGridDiscs.radius_pos]
  inside _ _ _ := by
    by_cases h : n = 0
    · subst h
      simp [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ 0]
    · simpa [h, GridDiscs.centre] using
        X.toGridDiscs.inside (finPiFinEquiv.symm β)
  separated a b _ h _ _ := absurd (Subsingleton.elim (α := Fin 1) a b) h
  centre_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_dim_zero h _ := by simp [h]

theorem isActive_place (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) (l : ℕ) :
    (X.place β l).IsActive :=
  fun _ ↦ Option.some_ne_none _

/-- The disc of a small grid at a tuple of edges, inscribed in its box. -/
noncomputable def boxedDisc (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) (l : ℕ) :
    FramedEmbeddingFamily (pointManifold n) 1 l :=
  (pointDisc (PBordFr.point n).family.isBordismFamily_total l).precomp
    (X := SegalGamma.mk 1) (Y := SegalGamma.mk 1) (X.place β l) (X.isActive_place β l)

theorem boxedDisc_mem_box (X : SmallGrid n) (β : Fin (∏ i, (X.index i).len)) {l : ℕ} (x : Disc n)
    (s : TopologicalSimplex l) :
    ((X.boxedDisc β l).toFun (0 : Fin 1) x s).1.2 ∈ X.toBoxes.box β := by
  intro i
  rcases eq_or_ne n 0 with rfl | hn
  · exact i.elim0
  have hx := (PiLp.norm_apply_le (p := 2) x.1 i).trans_lt (mem_ball_zero_iff.1 x.2)
  rw [Real.norm_eq_abs, abs_lt] at hx
  have hr : (0 : ℝ) < (n + 1) * X.side := X.radius_pos
  show _ < (1 + (X.coord i (finPiFinEquiv.symm β i) +
    (if n = 0 then (1 : ℝ) else (n + 1) * X.side) * x.1 i)) / 2 ∧ _
  rw [if_neg hn]
  constructor
  · show (1 + X.coord i (finPiFinEquiv.symm β i) - (n + 1) * X.side) / 2 < _
    nlinarith [hx.1]
  · show (1 + (X.coord i (finPiFinEquiv.symm β i) +
      (if n = 0 then (1 : ℝ) else (n + 1) * X.side) * x.1 i)) / 2 <
      (1 + X.coord i (finPiFinEquiv.symm β i) + (n + 1) * X.side) / 2
    rw [if_neg hn]
    nlinarith [hx.2]

/-- The discs of a small grid inside the pieces of the point over its boxes. -/
noncomputable def discsInBoxes (X : SmallGrid n) (l : ℕ) :
    DiscsInOpens (pointManifold n) (SegalGamma.mk (∏ i, (X.index i).len))
      ((CutBoxes.pieces (pointManifold n) (MultiSimplex.zero n)
        (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0)).obj X.toBoxes) l where
  map := 𝟙 _
  disc β _ := X.boxedDisc β l
  inside β _ γ h x s := by
    obtain rfl : β = γ := Option.some.inj h
    exact boxedDisc_mem_box X β x s
  disjoint β β' _ _ hne h _ _ _ := absurd (Option.some.inj h) hne

theorem single_family_comp_place {X Y : SmallGrid n} (f : X ⟶ Y) (l : ℕ)
    {β : Fin (∏ i, (X.index i).len)} {γ : Fin (∏ i, (Y.index i).len)}
    (h : (SegalGamma.ofSimplicesHom f.1).toFun β = some γ) :
    ((GridDiscs.family ((toGrid n).map f) l).single β).comp (Y.place γ l) = X.place β l := by
  have h' : (SegalGamma.ofSimplicesHom ((toGrid n).map f).1).toFun β = some γ := h
  refine RectilinearFamily.ext rfl (funext fun _ ↦ ContinuousMap.ext fun s ↦ ?_)
    (funext fun _ ↦ ContinuousMap.ext fun s ↦ ?_)
  · rcases eq_or_ne n 0 with rfl | hn
    · exact Subsingleton.elim _ _
    simp [RectilinearFamily.comp, RectilinearFamily.compCentre, RectilinearFamily.single, place,
      GridDiscs.family, h', hn, CategoryStruct.id]
    show Y.toGridDiscs.centre γ + Y.toGridDiscs.radius •
      (Y.toGridDiscs.radius⁻¹ • (X.toGridDiscs.centre β - Y.toGridDiscs.centre γ)) =
        X.toGridDiscs.centre β
    rw [smul_smul, mul_inv_cancel₀ Y.toGridDiscs.radius_pos.ne', one_smul, add_sub_cancel]
  · simp [RectilinearFamily.comp, RectilinearFamily.compRadius, RectilinearFamily.single, place,
      GridDiscs.family, h', CategoryStruct.id]
    by_cases hn : n = 0
    · simp [hn]; rfl
    · simp [hn]
      show Y.toGridDiscs.radius * (X.toGridDiscs.radius / Y.toGridDiscs.radius) = _
      field_simp [Y.toGridDiscs.radius_pos.ne']

/-- The discs inside the boxes are carried to each other by maps of small grids. -/
theorem discsInBoxes_naturality {X Y : SmallGrid n} (f : X ⟶ Y) (l : ℕ) :
    (Y.discsInBoxes l).precomp (GridDiscs.family ((toGrid n).map f) l) =
      (X.discsInBoxes l).postcomp ((CutBoxes.pieces (pointManifold n) (MultiSimplex.zero n)
        (unitGrid (fun i ↦ (MultiSimplex.zero n i).len) 0)).map ((toCutBoxes n).map f)) := by
  refine DiscsInOpens.ext ((Category.comp_id _).trans (Category.id_comp _).symm) fun β h₁ h₂ ↦ ?_
  have hsome : ((SegalGamma.ofSimplicesHom f.1).toFun β).isSome :=
    DiscsInOpens.isSome_of_comp_ne_none (g := 𝟙 _) h₁
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.1 hsome
  show ((Y.boxedDisc _ l).precomp _ _) = X.boxedDisc β l
  refine (FramedEmbeddingFamily.precomp_precomp (X := SegalGamma.mk 1) (Y := SegalGamma.mk 1)
    (Z := SegalGamma.mk 1) _ _ _ _ _).trans ?_
  have key : ∀ {p q : RectilinearFamily n (SegalGamma.mk 1) (SegalGamma.mk 1) l}
      (hp : p.IsActive) (hq : q.IsActive), p = q →
      FramedEmbeddingFamily.precomp (X := SegalGamma.mk 1) (Y := SegalGamma.mk 1)
        (pointDisc (PBordFr.point n).family.isBordismFamily_total l) p hp =
      FramedEmbeddingFamily.precomp (X := SegalGamma.mk 1) (Y := SegalGamma.mk 1)
        (pointDisc (PBordFr.point n).family.isBordismFamily_total l) q hq := by
    rintro p _ _ _ rfl
    rfl
  refine key _ _ ?_
  have hget : ((SegalGamma.ofSimplicesHom f.1).toFun β).get hsome = γ := by simp [hγ]
  exact (congrArg (fun γ ↦ ((GridDiscs.family ((toGrid n).map f) l).single β).comp (Y.place γ l))
    hget).trans (single_family_comp_place f l hγ)

/-- Small grids of discs mapped into their boxes, naturally. -/
noncomputable def discsToBoxes (n : ℕ) : discs n ⟶ boxes n where
  app X := ForgetEnrichment.homOf SSet.{0}
    { app := fun L ↦ ↾fun _ ↦ DiscsAndOpensHom.embedding (X.discsInBoxes L.unop.len)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  naturality X Y f := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    congrArg DiscsAndOpensHom.embedding (discsInBoxes_naturality f L.unop.len))

/-- The natural transformation into the boxes lies over identities. -/
theorem uncurry_discsToBoxes_underlying (n : ℕ) :
    Functor.uncurry.obj (ComposableArrows.mk₁ (discsToBoxes n)) ⋙
        (DiscsAndOpens.toGamma (pointManifold n)).underlying =
      CategoryTheory.Prod.snd (Fin 2) (SmallGrid n) ⋙ toBase n ⋙ SegalGamma.ofSimplices n := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, c⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, c⟩ ⟨j, c'⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => exact heq_of_eq (Category.id_comp _)
    | 0, 1 => exact heq_of_eq (Category.id_comp _)
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq (Category.id_comp _)

end SmallGrid

end Canon
