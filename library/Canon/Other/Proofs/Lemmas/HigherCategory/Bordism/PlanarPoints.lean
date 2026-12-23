import Canon.Other.Proofs.HigherCategory.SegalSpace.Delooping
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointGraph

/-!
# Planar shapes acting on framed points

A finite set of points of `ℝ^∞` with a frame of the times at each gives a map from planar grids
with no further bands to the delooping of framed bordisms: a profile `q` goes to the points times
the graph of `q` over the first coordinate, labelled by the gaps of the first grid. So the shapes
of units and counits of an adjunction become evaluations and coevaluations.

## Main definitions

* `Canon.Bordism.FramedPoints`: finitely many points with frames of the times.
* `Canon.Bordism.FramedPoints.planarMap`: the map from planar grids.
-/

open CategoryTheory Set Opposite

namespace Canon.Bordism

variable {r : ℕ}

/-- The covered gap of a point outside all the intervals between two. -/
theorem exists_gap {a l : ℕ} (I : IntervalFamily a l) {s : TopologicalSimplex l} {x : ℝ}
    {i₀ i₁ : Fin (a + 1)} (hx : x ∈ Ioo (I.hi i₀ s) (I.lo i₁ s))
    (hI : ∀ i, x ∉ Icc (I.lo i s) (I.hi i s)) :
    ∃ γ : Fin a, (i₀ : ℕ) ≤ γ ∧ (γ : ℕ) < i₁ ∧
      x ∈ Ioo (I.hi γ.castSucc s) (I.lo γ.succ s) := by
  classical
  let S := (Finset.univ.filter fun i : Fin (a + 1) ↦ I.hi i s < x)
  have hS : S.Nonempty := ⟨i₀, by simp [S, hx.1]⟩
  let p := S.max' hS
  have hp : I.hi p s < x := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hmax : ∀ i, I.hi i s < x → i ≤ p := fun i hi ↦ S.le_max' i (by simp [S, hi])
  have hpi : p < i₁ := by
    refine not_le.1 fun h ↦ ?_
    linarith [hx.2, I.monotone_hi s h, I.lo_lt_hi i₁ s]
  have hpa : (p : ℕ) < a := (Fin.lt_def.1 hpi).trans_le (Nat.lt_succ_iff.1 i₁.2)
  refine ⟨⟨p, hpa⟩, Fin.le_def.1 (hmax i₀ hx.1), Fin.lt_def.1 hpi, hp,
    not_le.1 fun h ↦ ?_⟩
  by_cases hh : x ≤ I.hi (Fin.succ ⟨p, hpa⟩) s
  · exact hI _ ⟨h, hh⟩
  · have := Fin.le_def.1 (hmax _ (not_le.1 hh))
    simp at this

/-- Finitely many points of `ℝ^∞` with a frame of `ℝ^(r + 1)`, the times, at each. -/
structure FramedPoints (r : ℕ) where
  /-- The points. -/
  points : Finset (ℕ → ℝ)
  eventually_zero : ∀ x ∈ points, ∃ N, ∀ j, N ≤ j → x j = 0
  /-- The frames. -/
  frame : (ℕ → ℝ) → Fin (r + 1) → Fin (r + 1) → ℝ
  linearIndependent : ∀ x ∈ points, LinearIndependent ℝ (frame x)

namespace FramedPoints

variable {k k' : Fin (r + 2) → ℕ} {A B : SimplexCategory}

/-- The framed bordism of a planar grid: its first time read along the graph, towards increasing
first coordinate for positive `c`. -/
noncomputable def planarFamily (X : FramedPoints r) {c : ℝ} (hc : c ≠ 0)
    (P : PlanarGrid 0 r k A.len) :
    StructuredFamily (framingStructure (r + 1)) (k 0) (fun i ↦ k i.succ) A :=
  ⟨pointGraphFamily (J := fun i ↦ P.grid i.succ) X.points X.eventually_zero
      (P.profile fun _ h ↦ absurd h (Nat.not_lt_zero _)),
    pointGraphFraming X.points X.eventually_zero _ X.frame X.linearIndependent c hc⟩

/-- The bordism of a restricted planar grid is the restricted bordism, relabelled by the gaps. -/
theorem planarFamily_reindex (X : FramedPoints r) {c : ℝ} (hc : c ≠ 0)
    (P : PlanarGrid 0 r k B.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : A ⟶ B) :
    X.planarFamily hc (P.reindex g f) =
      (X.planarFamily hc P).reindex (fun β ↦
        (SegalGamma.ofSimplexHom (a := SimplexCategory.mk (k' 0)) (b := SimplexCategory.mk (k 0))
          (SimplexCategory.Hom.mk (g 0))).toFun β) (fun i ↦ g i.succ) f := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext rfl (funext fun γ' ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ rfl
  let Q := P.profile fun _ h ↦ absurd h (Nat.not_lt_zero _)
  set s := TopologicalSimplex.map f p.2
  constructor
  · rintro ⟨hbox, hx, hq, hF⟩
    have hbox' : timeParam (p.1, s) ∈ IntervalGrid.box (fun i ↦ P.grid i.succ) :=
      IntervalGrid.mapsTo_box_reindex (fun i ↦ P.grid i.succ) (fun i ↦ g i.succ) f
        (x := timeParam p) hbox
    obtain ⟨γ, h₀, h₁, hγ⟩ := exists_gap (P.grid (planarFst 0 r)) (i₀ := g 0 γ'.castSucc)
      (i₁ := g 0 γ'.succ) hx (Q.notMem_Icc (J := fun i ↦ P.grid i.succ) (hbox' 0) hq)
    exact ⟨hbox, γ, (SegalGamma.ofSimplexHom_eq_some_iff _ _ _).2 ⟨h₀, h₁⟩, hbox', hγ, hq, hF⟩
  · rintro ⟨hbox, γ, hγ, -, hx, hq, hF⟩
    obtain ⟨h₀, h₁⟩ := (SegalGamma.ofSimplexHom_eq_some_iff _ _ _).1 hγ
    refine ⟨hbox, ⟨?_, ?_⟩, hq, hF⟩
    · exact (((P.grid (planarFst 0 r)).monotone_hi s) (show g 0 γ'.castSucc ≤
        γ.castSucc from h₀)).trans_lt
        hx.1
    · exact hx.2.trans_le
        (((P.grid (planarFst 0 r)).monotone_lo s) (show γ.succ ≤ g 0 γ'.succ from h₁))

/-- The map from planar grids to the delooping of framed bordisms. -/
noncomputable def planarMap (X : FramedPoints r) {c : ℝ} (hc : c ≠ 0) :
    planarGrids 0 r ⟶ GammaSpace.deloop (PBordFr (r + 1)) where
  app v :=
    { app := fun L ↦ ↾fun P ↦ X.planarFamily hc P
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun P ↦ by
        refine (X.planarFamily_reindex hc P (fun _ ↦ OrderHom.id) f.unop).trans ?_
        refine congrArg (fun φ ↦ (X.planarFamily hc P).reindex φ (fun _ ↦ OrderHom.id) f.unop)
          (funext fun β ↦ ?_)
        exact (SegalGamma.ofSimplexHom_eq_some_iff _ _ _).2 ⟨le_rfl, Nat.lt_succ_self _⟩ }
  naturality v v' u := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦ ?_
    exact X.planarFamily_reindex hc P (fun i ↦ (u.unop i).toOrderHom) (𝟙 _)

end FramedPoints

end Canon.Bordism
