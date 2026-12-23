import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BallDiscsDeformation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeHomotopy

/-!
# Rectilinear embeddings of discs into discs, up to homotopy all framed embeddings

For any condition on the underlying map of pointed sets, the inclusion of the space of rectilinear
embeddings of discs into discs in the space of framed embeddings is a weak equivalence.

## Main results

* `Canon.BallDiscs.isWeakEquivalence_ofRectilinearMap`
-/

open CategoryTheory Set Metric Simplicial Opposite
open scoped unitInterval

namespace Canon.BallDiscs

variable {n l l' : ℕ} {X Y : SegalGamma}

theorem ext {d d' : Family n X Y l} (hm : d.map = d'.map)
    (hf : ∀ i h h' (x : Disc n) s, ((d.disc i h).toFun (0 : Fin 1) x s : EuclideanSpace ℝ (Fin n)) =
      (d'.disc i h').toFun (0 : Fin 1) x s)
    (hh : ∀ i h h' (x : Disc n) s t, (d.disc i h).homotopy ((((0 : Fin 1), x), s), t) =
      (d'.disc i h').homotopy ((((0 : Fin 1), x), s), t)) : d = d' :=
  DiscsInOpens.ext hm fun i h h' ↦ FramedEmbeddingFamily.ext
    (funext fun k ↦ funext fun x ↦ funext fun s ↦ Subtype.ext (by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hf i h h' x s))
    (ContinuousMap.ext fun ⟨⟨⟨k, x⟩, s⟩, t⟩ ↦ by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hh i h h' x s t)

theorem centre_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (i : Fin X.card) : centre (d.comap u) i = (centre d i).comp u :=
  congrFun (congrArg RectilinearFamily.centre (toRectilinear_comap d u)) i

theorem smallRadius_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (i : Fin X.card) : smallRadius (d.comap u) i = (smallRadius d i).comp u :=
  congrFun (congrArg RectilinearFamily.radius (toRectilinear_comap d u)) i

theorem smallPoint_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (i : Fin X.card) (x : Disc n) (s : TopologicalSimplex l') :
    smallPoint (d.comap u) i x s = smallPoint d i x (u s) :=
  Subtype.ext (by show smallRadius (d.comap u) i s • x.1 = _; rw [smallRadius_comap]; rfl)

theorem smallHomotopy_comap (d : Family n X Y l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l') (t : I) :
    smallHomotopy (d.comap u) i h ((((0 : Fin 1), x), s), t) =
      smallHomotopy d i h ((((0 : Fin 1), x), u s), t) := by
  show smallRadius (d.comap u) i s ^ (t : ℝ) •
      (d.disc i h).homotopy ((((0 : Fin 1), smallPoint (d.comap u) i x s), u s), t) = _
  rw [smallRadius_comap, smallPoint_comap]
  rfl

theorem smallMap_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) :
    smallMap (d.comap u) i h = fun q ↦ smallMap d i h (q.1, u q.2) :=
  funext fun q ↦ by
    by_cases hq : q.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · simp only [smallMap, discExtend, dif_pos hq]
      rw [smallPoint_comap]
      rfl
    · simp only [smallMap, discExtend, dif_neg hq]

theorem scalingTo_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (τ : C(TopologicalSimplex l, I)) :
    scalingTo (d.comap u) (τ.comp u) = (scalingTo d τ).comap u := by
  refine RectilinearFamily.ext rfl rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
  show 1 - (τ (u s) : ℝ) * (1 - smallRadius (d.comap u) i s) = _
  rw [smallRadius_comap]
  rfl

theorem scaled_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (τ : C(TopologicalSimplex l, I)) : scaled (d.comap u) (τ.comp u) = (scaled d τ).comap u :=
  (congrArg ((d.comap u).precomp) (scalingTo_comap d u τ)).trans
    (DiscsInOpens.ext rfl fun _ _ _ ↦ rfl)

theorem linearised_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (τ : C(TopologicalSimplex l, I)) :
    linearised (d.comap u) (τ.comp u) = (linearised d τ).comap u := by
  refine ext rfl (fun i h h' x s ↦ ?_) fun i h h' x s t ↦ ?_ <;>
    change d.map.toFun i ≠ none at h h'
  · show centre (d.comap u) i s +
        Bordism.linearisation (smallMap (d.comap u) i h) (x.1, σ (τ (u s)), s) =
      centre d i (u s) + Bordism.linearisation (smallMap d i h') (x.1, σ (τ (u s)), u s)
    rw [centre_comap, smallMap_comap]
    rfl
  · exact smallHomotopy_comap d u i h _ s t

theorem map_linearised (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) :
    (linearised d τ).map = d.map :=
  rfl

theorem map_straightened (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) :
    (straightened d τ).map = d.map :=
  rfl

theorem toFun_linearised (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) :
    (((linearised d τ).disc i h).toFun (0 : Fin 1) x s : EuclideanSpace ℝ (Fin n)) =
      centre d i s + Bordism.linearisation (smallMap d i h) (x.1, σ (τ s), s) :=
  rfl

theorem homotopy_linearised (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) (t : I) :
    ((linearised d τ).disc i h).homotopy ((((0 : Fin 1), x), s), t) =
      smallHomotopy d i h ((((0 : Fin 1),
        ⟨(σ (τ s) : ℝ) • x.1, Bordism.smul_mem_unitBall x.2 _⟩), s), t) :=
  rfl

theorem toFun_straightened (d : Family n X Y l) (τ : C(TopologicalSimplex l, I)) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) :
    (((straightened d τ).disc i h).toFun (0 : Fin 1) x s : EuclideanSpace ℝ (Fin n)) =
      centre d i s + straightMap d τ i h s x.1 :=
  rfl

theorem homotopy_straightened (d : Family n X Y l) (τ : C(TopologicalSimplex l, I))
    (i : Fin X.card) (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) (t : I) :
    ((straightened d τ).disc i h).homotopy ((((0 : Fin 1), x), s), t) =
      smallRadius d i s ^ (t : ℝ) • (d.disc i h).homotopy
        ((((0 : Fin 1), ⟨0, mem_ball_self one_pos⟩), s), σ (τ s) * t) :=
  rfl

theorem straightMap_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (τ : C(TopologicalSimplex l, I)) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (s : TopologicalSimplex l') :
    straightMap (d.comap u) (τ.comp u) i h s = straightMap d τ i h (u s) := by
  show Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
      (smallRadius (d.comap u) i s • (d.disc i h).homotopy
        ((((0 : Fin 1), ⟨0, mem_ball_self one_pos⟩), u s), σ (τ (u s)))) = _
  rw [smallRadius_comap]
  rfl

theorem straightened_comap (d : Family n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (τ : C(TopologicalSimplex l, I)) :
    straightened (d.comap u) (τ.comp u) = (straightened d τ).comap u := by
  refine ext rfl (fun i h h' x s ↦ ?_) fun i h h' x s t ↦ ?_ <;>
    change d.map.toFun i ≠ none at h h'
  · exact (toFun_straightened (d.comap u) (τ.comp u) i h x s).trans ((congrArg₂ (· + ·)
      (congrArg (fun g : C(_, _) ↦ g s) (centre_comap d u i))
      (congrArg (· x.1) (straightMap_comap d u τ i h s))).trans
        (toFun_straightened d τ i h' x (u s)).symm)
  · refine (homotopy_straightened (d.comap u) (τ.comp u) i h x s t).trans (Eq.trans ?_
      (homotopy_straightened d τ i h' x (u s) t).symm)
    rw [smallRadius_comap]
    rfl

theorem smallMap_zero (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (s : TopologicalSimplex l) : smallMap d i h (0, s) = centre d i s := by
  rw [centre_apply d i h, smallMap]
  refine (discExtend_coe _ ⟨0, mem_ball_self one_pos⟩ s).trans ?_
  exact congrArg (fun p ↦ ((d.disc i h).toFun (0 : Fin 1) p s).1) (Subtype.ext (smul_zero _))

theorem linearised_zero (d : Family n X Y l) :
    linearised d (ContinuousMap.const _ 0) = scaled d (ContinuousMap.const _ 1) := by
  refine ext (map_scaled d _).symm (fun i h h' x s ↦ ?_) fun i h h' x s t ↦ ?_ <;>
    change d.map.toFun i ≠ none at h
  · rw [(scaled_one_disc d i h' h x s).1]
    show centre d i s + Bordism.linearisation (smallMap d i h) (x.1, σ 0, s) = _
    rw [unitInterval.symm_zero, Bordism.linearisation_one, smallMap_zero, add_sub_cancel]
    exact discExtend_coe _ x s
  · rw [(scaled_one_disc d i h' h x s).2 t]
    show smallHomotopy d i h ((((0 : Fin 1), ⟨(σ (0 : I) : ℝ) • x.1, _⟩), s), t) = _
    simp

theorem smallPoint_zero (d : Family n X Y l) (i : Fin X.card) (x : Disc n) (hx : x.1 = 0)
    (s : TopologicalSimplex l) : smallPoint d i x s = ⟨0, mem_ball_self one_pos⟩ :=
  Subtype.ext (show smallRadius d i s • x.1 = 0 by rw [hx, smul_zero])

theorem smallHomotopy_apply (d : Family n X Y l) (i : Fin X.card) (h : d.map.toFun i ≠ none)
    (x : Disc n) (s : TopologicalSimplex l) (t : I) :
    smallHomotopy d i h ((((0 : Fin 1), x), s), t) = smallRadius d i s ^ (t : ℝ) •
      (d.disc i h).homotopy ((((0 : Fin 1), smallPoint d i x s), s), t) :=
  rfl

theorem linearisation_smallMap_zero (d : Family n X Y l) (i : Fin X.card)
    (h : d.map.toFun i ≠ none) (x : Disc n) (s : TopologicalSimplex l) :
    Bordism.linearisation (smallMap d i h) (x.1, 0, s) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (smallRadius d i s • (d.disc i h).homotopy
        ((((0 : Fin 1), ⟨0, mem_ball_self one_pos⟩), s), 1)) x.1 := by
  rw [Bordism.linearisation_zero,
    show ((0 : EuclideanSpace ℝ (Fin n)), s) =
      ((⟨0, mem_ball_self one_pos⟩ : Disc n).1, s) from rfl, fibreDeriv_smallMap,
    smallHomotopy_apply, smallPoint_zero d i _ rfl]
  simp

theorem straightened_zero (d : Family n X Y l) :
    straightened d (ContinuousMap.const _ 0) = linearised d (ContinuousMap.const _ 1) := by
  refine ext ((map_straightened d _).trans (map_linearised d _).symm) (fun i h h' x s ↦
      ?_) fun i h h' x s t ↦ ?_ <;>
    change d.map.toFun i ≠ none at h h'
  · rw [toFun_straightened d _ i h x s, toFun_linearised d _ i h' x s, ContinuousMap.const_apply,
      unitInterval.symm_one, linearisation_smallMap_zero]
    simp [straightMap]
  · rw [homotopy_straightened d _ i h x s t, homotopy_linearised d _ i h' x s t,
      smallHomotopy_apply, smallPoint_zero d i _ (by simp)]
    simp

theorem straightened_one (d : Family n X Y l) :
    straightened d (ContinuousMap.const _ 1) = ofRectilinear (toRectilinear d) := by
  refine ext ((map_straightened d _).trans (map_ofRectilinear (toRectilinear d)).symm)
      (fun i h h' x s ↦ ?_)
    fun i h h' x s t ↦ ?_ <;> change d.map.toFun i ≠ none at h
  · rw [toFun_straightened d _ i h x s, toFun_ofRectilinear (toRectilinear d) i h' x s]
    simp [straightMap, toRectilinear, FramedEmbeddingFamily.homotopy_zero]
  · rw [homotopy_straightened d _ i h x s t, homotopy_ofRectilinear (toRectilinear d) i h' x s t]
    simp [toRectilinear, FramedEmbeddingFamily.homotopy_zero]

theorem centre_ofRectilinear (f : RectilinearFamily n X Y l) :
    (toRectilinear (ofRectilinear f)).centre = f.centre := by
  refine funext fun i ↦ ContinuousMap.ext fun s ↦ ?_
  show centre (ofRectilinear f) i s = f.centre i s
  by_cases h : f.map.toFun i = none
  · rw [centre_of_none _ _ (by rwa [map_ofRectilinear]), f.centre_of_none i h]
  · rw [centre_apply _ i (by rwa [map_ofRectilinear]), toFun_ofRectilinear, smul_zero, add_zero]

/-- The radii of a rectilinear family moved for the time `τ` to the small ones of the framed
embeddings it gives. -/
noncomputable def shrunk (f : RectilinearFamily n X Y l) (τ : C(TopologicalSimplex l, I)) :
    RectilinearFamily n X Y l :=
  radiiMoved f (toRectilinear (ofRectilinear f)) (map_ofRectilinear f) (centre_ofRectilinear f) τ

theorem shrunk_comap (f : RectilinearFamily n X Y l)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) (τ : C(TopologicalSimplex l, I)) :
    shrunk (f.comap u) (τ.comp u) = (shrunk f τ).comap u := by
  refine RectilinearFamily.ext rfl rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
  show (1 - (τ (u s) : ℝ)) * f.radius i (u s) +
      (τ (u s) : ℝ) * (toRectilinear (ofRectilinear (f.comap u))).radius i s = _
  rw [ofRectilinear_comap, toRectilinear_comap]
  rfl

theorem shrunk_zero (f : RectilinearFamily n X Y l) : shrunk f (ContinuousMap.const _ 0) = f := by
  refine RectilinearFamily.ext rfl rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
  simp [shrunk, radiiMoved]

theorem shrunk_one (f : RectilinearFamily n X Y l) :
    shrunk f (ContinuousMap.const _ 1) = toRectilinear (ofRectilinear f) := by
  refine RectilinearFamily.ext (map_ofRectilinear f).symm (centre_ofRectilinear f).symm
    (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
  simp [shrunk, radiiMoved]

variable (n X Y) (P : (X ⟶ Y) → Prop)

/-- The space of framed embeddings of the discs of `X` into those of `Y` over maps of pointed
sets with property `P`. -/
noncomputable def familySpace : SSet.{0} where
  obj L := {d : Family n X Y L.unop.len // P d.map}
  map u := ↾fun d ↦ ⟨d.1.comap (TopologicalSimplex.map u.unop), d.2⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext (by
    change DiscsInOpens.comap _ _ = _
    rw [unop_id, TopologicalSimplex.map_id]
    rfl)
  map_comp u v := ConcreteCategory.hom_ext _ _ fun d ↦ Subtype.ext (by
    change DiscsInOpens.comap _ _ = DiscsInOpens.comap (DiscsInOpens.comap _ _) _
    rw [unop_comp, TopologicalSimplex.map_comp]
    rfl)

/-- The space of rectilinear embeddings of the discs of `X` into those of `Y` over maps of pointed
sets with property `P`. -/
noncomputable def rectilinearSpace : SSet.{0} where
  obj L := {f : RectilinearFamily n X Y L.unop.len // P f.map}
  map u := ↾fun f ↦ ⟨f.1.comap (TopologicalSimplex.map u.unop), f.2⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext (by
    change RectilinearFamily.comap _ _ = _
    rw [unop_id, TopologicalSimplex.map_id]
    rfl)
  map_comp u v := ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext (by
    change RectilinearFamily.comap _ _ = RectilinearFamily.comap (RectilinearFamily.comap _ _) _
    rw [unop_comp, TopologicalSimplex.map_comp]
    rfl)

/-- Rectilinear embeddings are framed embeddings. -/
noncomputable def ofRectilinearMap : rectilinearSpace n X Y P ⟶ familySpace n X Y P where
  app L := ↾fun f ↦ ⟨ofRectilinear f.1, by rw [map_ofRectilinear]; exact f.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (ofRectilinear_comap _ _)

/-- Centres with small radii. -/
noncomputable def toRectilinearMap : familySpace n X Y P ⟶ rectilinearSpace n X Y P where
  app L := ↾fun d ↦ ⟨toRectilinear d.1, d.2⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (toRectilinear_comap _ _)

/-- Rectilinear embeddings of discs into discs are, up to homotopy, all framed embeddings. -/
theorem isWeakEquivalence_ofRectilinearMap :
    IsWeakEquivalence (ofRectilinearMap n X Y P) := by
  refine IsWeakEquivalence.of_isHomotopic (g := toRectilinearMap n X Y P) (IsHomotopic.symm ?_)
    (IsHomotopic.symm ?_)
  · exact isHomotopic_of_time (fun L f τ ↦ ⟨shrunk f.1 τ, f.2⟩)
      (fun _ f τ ↦ Subtype.ext (shrunk_comap f.1 _ τ))
      (fun _ f ↦ Subtype.ext (shrunk_zero f.1)) fun _ f ↦ Subtype.ext (shrunk_one f.1)
  · let A := familySpace n X Y P
    let op₁ : ∀ L : SimplexCategoryᵒᵖ, A.obj L → C(TopologicalSimplex L.unop.len, I) → A.obj L :=
      fun L d τ ↦ ⟨scaled d.1 τ, by rw [map_scaled]; exact d.2⟩
    let op₂ : ∀ L : SimplexCategoryᵒᵖ, A.obj L → C(TopologicalSimplex L.unop.len, I) → A.obj L :=
      fun L d τ ↦ ⟨linearised d.1 τ, d.2⟩
    let op₃ : ∀ L : SimplexCategoryᵒᵖ, A.obj L → C(TopologicalSimplex L.unop.len, I) → A.obj L :=
      fun L d τ ↦ ⟨straightened d.1 τ, d.2⟩
    refine IsHomotopic.trans
      (v := timeMap op₁ (fun _ d τ ↦ Subtype.ext (scaled_comap d.1 _ τ)) 1) ?_ ?_
    · exact isHomotopic_of_time op₁ (fun _ d τ ↦ Subtype.ext (scaled_comap d.1 _ τ))
        (fun _ d ↦ Subtype.ext (scaled_zero d.1)) fun _ _ ↦ rfl
    refine IsHomotopic.trans
      (v := timeMap op₂ (fun _ d τ ↦ Subtype.ext (linearised_comap d.1 _ τ)) 1) ?_ ?_
    · exact isHomotopic_of_time op₂ (fun _ d τ ↦ Subtype.ext (linearised_comap d.1 _ τ))
        (fun _ d ↦ Subtype.ext (linearised_zero d.1)) fun _ _ ↦ rfl
    exact isHomotopic_of_time op₃ (fun _ d τ ↦ Subtype.ext (straightened_comap d.1 _ τ))
      (fun _ d ↦ Subtype.ext (straightened_zero d.1))
      fun _ d ↦ Subtype.ext (straightened_one d.1)

end Canon.BallDiscs
