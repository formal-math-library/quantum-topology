/-
The holonomy of a local system along a tight closed curve, face by face.
-/
import Canon.Lemmas.FockGoncharov.Atlas.EdgeSystem
import Canon.Lemmas.QuantumTrace.SLn.Classical.CrossingWords
import Canon.Lemmas.QuantumTrace.SLn.Tighten.GenericRepresentative

/-!
# The holonomy along a tight curve

A local system has one transport through each face between the midpoints of two sides.  Its holonomy
along a closed curve homotopic to a tight one is, up to conjugation, the product of these transports
over the itinerary, in any frames at the sides.

## Main results

* `PathTransport.ofFunctor`: the path transport of a local system.
* `Surface.IdealTriangulation.IsTightLoop.isConj_prod`: the holonomy along a tight curve.
-/

open Set CategoryTheory
open FockGoncharov (classTransport classTransport_trans classTransport_refl)

noncomputable section

/-- The path transport of a local system: the inverse transports, which multiply in the order of the
paths. -/
def PathTransport.ofFunctor {S G : Type*} [TopologicalSpace S] [Group G]
    (ρ : FundamentalGroupoid S ⥤ SingleObj G) : PathTransport S G where
  toFun γ := (classTransport ρ (.mk γ))⁻¹
  map_trans γ γ' := by
    rw [Path.Homotopic.Quotient.mk_trans, classTransport_trans, mul_inv_rev]
  map_homotopic h := congrArg (fun φ => (classTransport ρ φ)⁻¹) (Path.Homotopic.Quotient.eq.2 h)

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {G : Type*} [Group G] {ρ : FundamentalGroupoid S ⥤ SingleObj G} {η : F → idealTriangle → G}

/-- The transport along a route, in terms of the transports to the centres of the faces. -/
theorem IsRoute.classTransport_eq
    (hρ : ∀ f x y, classTransport ρ (lam.faceClass f x y) = (η f y)⁻¹ * η f x) {x y : S}
    {L : List (F × Fin 3 × Fin 3)} {φ : Path.Homotopic.Quotient x y} (h : lam.IsRoute x y L φ) :
    (classTransport ρ φ)⁻¹ = (L.map fun r =>
      (η r.1 (triangleMid r.2.1))⁻¹ * η r.1 (triangleMid r.2.2)).prod := by
  induction h with
  | nil => simp [classTransport_refl]
  | cons f a b hl h ih =>
    have h1 : classTransport ρ (lam.segClass f a b) =
        (η f (triangleMid b))⁻¹ * η f (triangleMid a) := hρ _ _ _
    rw [classTransport_trans, mul_inv_rev, ih, List.map_cons, List.prod_cons, h1, mul_inv_rev,
      inv_inv]

/-- **The holonomy along a tight curve**: if the value `W` of each step is the transport through the
face, read in frames `N` at the entered sides, then the product of the values over the itinerary of
a tight curve is conjugate to the inverse of the transport round every curve homotopic to it. -/
theorem IsTightLoop.isConj_prod
    (hρ : ∀ f x y, classTransport ρ (lam.faceClass f x y) = (η f y)⁻¹ * η f x)
    {W : F × Fin 3 × Bool → G} {N : F × Fin 3 → G}
    (hW : ∀ f a left q, lam.IsMate (f, exitSide a left) q → W (f, a, left) =
      N (f, a) * ((η f (triangleMid a))⁻¹ * η f (triangleMid (exitSide a left))) * (N q)⁻¹)
    {α β : C(AddCircle (1 : ℝ), S)} (hαβ : α.Homotopic β) {l : List (F × Fin 3 × Bool)}
    (hβ : lam.IsTightLoop β l) (p : Path (α 0) (α 0))
    (hp : ∀ t : unitInterval, p t = α ((t : ℝ) : AddCircle (1 : ℝ))) :
    IsConj (classTransport ρ (.mk p))⁻¹ (l.map W).prod := by
  let τ := PathTransport.ofFunctor ρ
  have : NeZero l.length := ⟨fun h0 => hβ.1 (List.length_eq_zero_iff.1 h0)⟩
  obtain ⟨t, y, hlift, -, -⟩ := hβ.exists_isLiftedLoop
  obtain ⟨c, φ, p', hφ, hp', hpc⟩ := hlift.exists_route
  -- the steps of the curve
  let x : ℕ → F × Fin 3 × Bool := fun j => l[cycleIdx l.length j]
  let q : ℕ → F × Fin 3 := fun j => ((x j).1, (x j).2.1)
  let V : ℕ → G := fun j => (η (x j).1 (triangleMid (x j).2.1))⁻¹ *
    η (x j).1 (triangleMid (exitSide (x j).2.1 (x j).2.2))
  have hprod : ∀ k, ((List.range k).map fun j => W (x j)).prod =
      N (q 0) * ((List.range k).map V).prod * (N (q k))⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : W (x k) = N (q k) * V k * (N (q (k + 1)))⁻¹ := hW _ _ _ _ (hlift.mate k)
      rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
        List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton, ih, h1]
      group
  have hlist : l.map W = (List.range l.length).map fun j => W (x j) := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < l.length := by simpa using h1
    simp [x, cycleIdx_natCast hj]
  have hq0 : q l.length = q 0 := Prod.ext hlift.f_m hlift.a_m
  have hV : ((List.range l.length).map V).prod = (classTransport ρ φ)⁻¹ := by
    rw [hφ.classTransport_eq hρ, steps, List.map_map]
    rfl
  -- the holonomy of the curve
  have h1 : τ.toFun p = τ.alongCurve (α.continuous.comp (AddCircle.continuous_mk' 1)) 0 1 :=
    τ.toFun_congr _ _ fun s =>
      (hp s).trans (congrArg (fun z : ℝ => α z) (by simp [AffineMap.lineMap_apply]))
  have h2 : τ.toFun p' = τ.alongCurve hlift.continuous (t 0) (t 0 + 1) :=
    τ.toFun_congr _ _ fun s =>
      (hp' s).trans (congrArg (fun z : ℝ => β z) (by simp [AffineMap.lineMap_apply, add_comm]))
  have h3 : τ.toFun p' = (classTransport ρ c)⁻¹ * (classTransport ρ φ)⁻¹ *
      classTransport ρ c := by
    have h4 := classTransport_trans ρ c c.symm
    rw [Path.Homotopic.Quotient.trans_symm, classTransport_refl, eq_comm,
      mul_eq_one_iff_eq_inv] at h4
    show (classTransport ρ (.mk p'))⁻¹ = _
    rw [hpc, classTransport_trans, classTransport_trans, h4]
    group
  have h5 := τ.isConj_alongCurve_add_one hlift.continuous hlift.periodic 0 (t 0)
  rw [zero_add, ← h2, h3] at h5
  refine (h1 ▸ τ.isConj_alongCurve_of_loopHomotopic _ hlift.continuous
    (AddCircle.loopHomotopic_of_homotopic hαβ) : IsConj (τ.toFun p) _).trans (h5.trans ?_)
  rw [hlist, hprod, hq0, hV]
  exact isConj_iff.2 ⟨N (q 0) * classTransport ρ c, by group⟩

end Surface.IdealTriangulation
