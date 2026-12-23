/-
Gauge equivalence of group valued cocycles.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Canon.Lemmas.TopologicalFour.LTwoSignature.Twisted.Chains

/-!
# Gauge equivalence of cocycles

Changing the trivialisation over every point by a group element changes a cocycle `a` to
`e ↦ (u e₀)⁻¹ * a e * u e₁`.  A cocycle takes the same value on homotopic paths; so pulling it
back along homotopic maps gives gauge equivalent cocycles, and on a path connected space two
cocycles with the same values on the loops at one point are gauge equivalent.

## Main definitions

* `TopologicalFour.Twisted.gauge u a`: the changed cocycle.

## Main results

* `TopologicalFour.Twisted.IsCocycle.exists_gauge_of_homotopy`: homotopic maps.
* `TopologicalFour.Twisted.IsCocycle.exists_gauge_of_loops_eq`: cocycles with equal values on
  loops.
* `TopologicalFour.Twisted.exists_cocycle_of_hom`: every homomorphism of the fundamental group
  comes from a cocycle.
-/

open CategoryTheory Simplicial Opposite SingularSimplex SingularCochain AlgebraicTopology

universe u

noncomputable section

namespace TopologicalFour.Twisted

variable {X : Type u} [TopologicalSpace X] {G : Type*} [Group G] {a b : Simplex X 1 → G}

/-- The cocycle `a` after changing the trivialisation over each point `y` by `u y`. -/
def gauge (u : X → G) (a : Simplex X 1 → G) : Simplex X 1 → G := fun e =>
  (u (toMap e (stdSimplex.vertex 0)))⁻¹ * a e * u (toMap e (stdSimplex.vertex 1))

/-- The vertices of a face are vertices. -/
theorem toMap_δ_vertex {n : ℕ} (σ : Simplex X (n + 1)) (k : Fin (n + 2)) (i : Fin (n + 1)) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).δ k σ) (stdSimplex.vertex i) =
      toMap σ (stdSimplex.vertex (k.succAbove i)) := by
  conv_lhs => rw [← ofMap_toMap σ, δ_ofMap, toMap_ofMap]
  exact congrArg (toMap σ) (stdSimplex.map_vertex _ _)

/-- Changing the trivialisations keeps the cocycle condition. -/
theorem IsCocycle.gauge (ha : IsCocycle a) (u : X → G) : IsCocycle (Twisted.gauge u a) := by
  intro τ
  simp only [Twisted.gauge, toMap_δ_vertex]
  rw [show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
    show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
    show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl, ← ha τ]
  group

/-- Pulling a cocycle back along a map gives a cocycle. -/
theorem IsCocycle.comp_singularSimplexMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {a : Simplex X 1 → G} (ha : IsCocycle a) (f : C(Y, X)) :
    IsCocycle (a ∘ singularSimplexMap 1 f) := fun τ => by
  simp only [Function.comp_apply, ← δ_singularSimplexMap]
  exact ha _

section Paths

variable (ha : IsCocycle a)
include ha

/-- A cocycle multiplies along the segments of a triangle read through a map. -/
theorem IsCocycle.seg_mul {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, X)) (P Q R : E) :
    a (seg g P Q) * a (seg g Q R) = a (seg g P R) := by
  have h := ha (tri g P Q R)
  rwa [δ_zero_tri, δ_one_tri, δ_two_tri] at h

/-- A cocycle is trivial on constant paths. -/
theorem IsCocycle.ofPath_refl (x : X) : a (ofPath (Path.refl x)) = 1 := by
  rw [← seg_eq_ofPath (Path.refl x).extend (0 : ℝ) 0 (Path.refl x) (fun t => by simp)]
  exact mul_eq_left.1 (ha.seg_mul _ (0 : ℝ) 0 0)

/-- A cocycle multiplies along concatenated paths. -/
theorem IsCocycle.ofPath_trans {x y z : X} (γ₁ : Path x y) (γ₂ : Path y z) :
    a (ofPath (γ₁.trans γ₂)) = a (ofPath γ₁) * a (ofPath γ₂) := by
  have h := ha.seg_mul (γ₁.trans γ₂).extend (0 : ℝ) (1 / 2) 1
  rw [seg_eq_ofPath (γ₁.trans γ₂).extend (0 : ℝ) (1 / 2) γ₁,
    seg_eq_ofPath (γ₁.trans γ₂).extend (1 / 2 : ℝ) 1 γ₂] at h
  · exact h.symm
  · intro t
    have ht := t.2
    rw [Path.extend_trans_of_half_le _ _ (by simp only [smul_eq_mul]; nlinarith [ht.1, ht.2]),
      ← Path.extend_apply γ₂ ht]
    congr 1
    simp only [smul_eq_mul]
    ring
  · intro t
    have ht := t.2
    rw [Path.extend_trans_of_le_half _ _ (by simp only [smul_eq_mul]; nlinarith [ht.1, ht.2]),
      ← Path.extend_apply γ₁ ht]
    congr 1
    simp only [smul_eq_mul]
    ring

/-- A cocycle takes the same value on homotopic paths. -/
theorem IsCocycle.ofPath_eq_of_homotopic {x y : X} {γ γ' : Path x y} (h : γ.Homotopic γ') :
    a (ofPath γ) = a (ofPath γ') := by
  obtain ⟨F⟩ := h
  let H : C(ℝ × ℝ, X) := F.toContinuousMap.comp (clampI.prodMap clampI)
  have hH : ∀ p : ℝ × ℝ, H p = F (clampI p.1, clampI p.2) := fun p => rfl
  have h1 : seg H (0, 0) (0, 1) = ofPath γ := seg_eq_ofPath H _ _ γ fun t => by
    rw [show (1 - (t : ℝ)) • ((0 : ℝ), (0 : ℝ)) + (t : ℝ) • ((0 : ℝ), (1 : ℝ)) = (0, (t : ℝ)) by
      ext <;> simp, hH, clampI_zero, clampI_coe]
    exact F.apply_zero t
  have h2 : seg H (1, 0) (1, 1) = ofPath γ' := seg_eq_ofPath H _ _ γ' fun t => by
    rw [show (1 - (t : ℝ)) • ((1 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (1 : ℝ)) = (1, (t : ℝ)) by
      ext <;> simp, hH, clampI_one, clampI_coe]
    exact F.apply_one t
  have h3 : seg H (0, 0) (1, 0) = ofPath (Path.refl x) :=
    seg_eq_ofPath H _ _ (Path.refl x) fun t => by
      rw [show (1 - (t : ℝ)) • ((0 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (0 : ℝ)) = ((t : ℝ), 0) by
        ext <;> simp, hH, clampI_zero, clampI_coe]
      exact F.source t
  have h4 : seg H (0, 1) (1, 1) = ofPath (Path.refl y) :=
    seg_eq_ofPath H _ _ (Path.refl y) fun t => by
      rw [show (1 - (t : ℝ)) • ((0 : ℝ), (1 : ℝ)) + (t : ℝ) • ((1 : ℝ), (1 : ℝ)) = ((t : ℝ), 1) by
        ext <;> simp, hH, clampI_one, clampI_coe]
      exact F.target t
  have e1 := ha.seg_mul H (0, 0) (0, 1) (1, 1)
  have e2 := ha.seg_mul H (0, 0) (1, 0) (1, 1)
  rw [h1, h4, ha.ofPath_refl, mul_one] at e1
  rw [h3, h2, ha.ofPath_refl, one_mul] at e2
  rw [e1, e2]

/-- A cocycle inverts on reversed paths. -/
theorem IsCocycle.ofPath_symm {x y : X} (γ : Path x y) :
    a (ofPath γ.symm) = (a (ofPath γ))⁻¹ := by
  have h := ha.ofPath_trans γ γ.symm
  rw [ha.ofPath_eq_of_homotopic ⟨(Path.Homotopy.reflTransSymm γ).symm⟩, ha.ofPath_refl] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The pullbacks of a cocycle along homotopic maps are gauge equivalent: over a point the
change is the value on its track. -/
theorem IsCocycle.exists_gauge_of_homotopy {Y : Type*} [TopologicalSpace Y] {f g : C(Y, X)}
    (H : f.Homotopy g) :
    ∃ u : Y → G, ∀ e : C(stdSimplex ℝ (Fin 2), Y),
      a (ofMap (g.comp e)) =
        (u (e (stdSimplex.vertex 0)))⁻¹ * a (ofMap (f.comp e)) *
          u (e (stdSimplex.vertex 1)) := by
  refine ⟨fun y => a (ofPath (H.evalAt y)), fun e => ?_⟩
  let ε := edgePath (ofMap e)
  let F : C(ℝ × ℝ, X) := H.toContinuousMap.comp
    (clampI.prodMap (ε.toContinuousMap.comp clampI))
  have hε0 : ε 0 = e (stdSimplex.vertex 0) := by rw [ε.source, toMap_ofMap]
  have hε1 : ε 1 = e (stdSimplex.vertex 1) := by rw [ε.target, toMap_ofMap]
  have hF : ∀ p : ℝ × ℝ, F p = H (clampI p.1, ε (clampI p.2)) := fun p => rfl
  have h1 : seg F (0, 0) (0, 1) = ofMap (f.comp e) := by
    conv_rhs => rw [show e = toMap (ofPath ε) by rw [ofPath_edgePath, toMap_ofMap]]
    refine ext_toMap fun s => ?_
    rw [seg, affineSimplex, toMap_ofMap, toMap_ofMap]
    show F (SingularSimplex.affine _ s) = f (toMap (ofPath ε) s)
    rw [toMap_ofPath, affine_pair, show (1 - s 1) • ((0 : ℝ), (0 : ℝ)) + s 1 • ((0 : ℝ), (1 : ℝ)) =
      (0, s 1) by ext <;> simp, hF, clampI_zero, H.apply_zero]
    exact congrArg (f ∘ ε) (clampI_coe ⟨s 1, coord_one_mem s⟩)
  have h2 : seg F (1, 0) (1, 1) = ofMap (g.comp e) := by
    conv_rhs => rw [show e = toMap (ofPath ε) by rw [ofPath_edgePath, toMap_ofMap]]
    refine ext_toMap fun s => ?_
    rw [seg, affineSimplex, toMap_ofMap, toMap_ofMap]
    show F (SingularSimplex.affine _ s) = g (toMap (ofPath ε) s)
    rw [toMap_ofPath, affine_pair, show (1 - s 1) • ((1 : ℝ), (0 : ℝ)) + s 1 • ((1 : ℝ), (1 : ℝ)) =
      (1, s 1) by ext <;> simp, hF, clampI_one, H.apply_one]
    exact congrArg (g ∘ ε) (clampI_coe ⟨s 1, coord_one_mem s⟩)
  have h3 : seg F (0, 0) (1, 0) = ofPath (H.evalAt (e (stdSimplex.vertex 0))) :=
    seg_eq_ofPath F _ _ _ fun t => by
      rw [show (1 - (t : ℝ)) • ((0 : ℝ), (0 : ℝ)) + (t : ℝ) • ((1 : ℝ), (0 : ℝ)) = ((t : ℝ), 0) by
        ext <;> simp, hF, clampI_zero, clampI_coe, hε0]
      rfl
  have h4 : seg F (0, 1) (1, 1) = ofPath (H.evalAt (e (stdSimplex.vertex 1))) :=
    seg_eq_ofPath F _ _ _ fun t => by
      rw [show (1 - (t : ℝ)) • ((0 : ℝ), (1 : ℝ)) + (t : ℝ) • ((1 : ℝ), (1 : ℝ)) = ((t : ℝ), 1) by
        ext <;> simp, hF, clampI_one, clampI_coe, hε1]
      rfl
  have e1 := ha.seg_mul F (0, 0) (0, 1) (1, 1)
  have e2 := ha.seg_mul F (0, 0) (1, 0) (1, 1)
  rw [h1, h4] at e1
  rw [h3, h2] at e2
  rw [mul_assoc, e1, ← e2, inv_mul_cancel_left]

end Paths

/-- On a path connected space, cocycles with the same values on the loops at one point are gauge
equivalent. -/
theorem IsCocycle.exists_gauge_of_loops_eq [PathConnectedSpace X] (ha : IsCocycle a)
    (hb : IsCocycle b) (x : X) (h : ∀ γ : Path x x, a (ofPath γ) = b (ofPath γ)) :
    ∃ u : X → G, Twisted.gauge u a = b := by
  let p := fun y : X => PathConnectedSpace.somePath x y
  refine ⟨fun y => (a (ofPath (p y)))⁻¹ * b (ofPath (p y)), funext fun e => ?_⟩
  have hl := h (((p _).trans (edgePath e)).trans (p _).symm)
  simp only [ha.ofPath_trans, ha.ofPath_symm, hb.ofPath_trans, hb.ofPath_symm, ofPath_edgePath]
    at hl
  show ((a _)⁻¹ * b _)⁻¹ * a e * ((a _)⁻¹ * b _) = b e
  calc _ = (b (ofPath (p (toMap e (stdSimplex.vertex 0)))))⁻¹ *
        (a (ofPath (p (toMap e (stdSimplex.vertex 0)))) * a e *
          (a (ofPath (p (toMap e (stdSimplex.vertex 1)))))⁻¹) *
        b (ofPath (p (toMap e (stdSimplex.vertex 1)))) := by group
    _ = _ := by rw [hl]; group

/-- A homomorphism of the fundamental group of a path connected space comes from a cocycle,
whose value on a loop is the inverse of the value of the homomorphism. -/
theorem exists_cocycle_of_hom [PathConnectedSpace X] (x : X)
    (f : FundamentalGroup X x →* G) :
    ∃ a : Simplex X 1 → G, IsCocycle a ∧
      ∀ γ : Path x x, a (ofPath γ) = (f (FundamentalGroup.fromPath ⟦γ⟧))⁻¹ := by
  let p := fun y : X => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  let val : ∀ {y z : X}, Path.Homotopic.Quotient y z → G := fun {y z} q =>
    (f (FundamentalGroup.fromPath (((p y).trans q).trans (p z).symm)))⁻¹
  have hmul : ∀ {y z w : X} (q : Path.Homotopic.Quotient y z)
      (q' : Path.Homotopic.Quotient z w), val (q.trans q') = val q * val q' := by
    intro y z w q q'
    simp only [val, ← mul_inv_rev, ← map_mul]
    refine congrArg (fun c => (f c)⁻¹) ?_
    rw [FundamentalGroup.mul_def]
    refine congrArg FundamentalGroup.fromPath ?_
    change _ = Path.Homotopic.Quotient.trans _ _
    simp only [Path.Homotopic.Quotient.trans_assoc]
    congr 2
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hcongr : ∀ {y z y' z' : X} (γ : Path y z) (γ' : Path y' z'), y = y' → z = z' →
      (∀ t, γ t = γ' t) → val (.mk γ) = val (.mk γ') := by
    intro y z y' z' γ γ' hy hz h
    subst hy hz
    rw [show γ = γ' from Path.ext (funext h)]
  let P := FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x))
  let a : Simplex X 1 → G := fun e => f P * val (.mk (edgePath e)) * (f P)⁻¹
  have hofPath : ∀ {y z : X} (γ : Path y z), val (.mk (edgePath (ofPath γ))) = val (.mk γ) := by
    intro y z γ
    refine hcongr _ _ ?_ ?_ fun t => ?_
    · rw [toMap_ofPath]
      simp
    · rw [toMap_ofPath]
      simp
    · change toMap (ofPath γ) (stdSimplexHomeomorphUnitInterval.symm t) = γ t
      rw [toMap_ofPath]
      congr 1
  refine ⟨a, fun τ => ?_, fun γ => ?_⟩
  · simp only [a, δ_eq_ofPath_map_stdEdge τ 2 0 1 (by funext i; fin_cases i <;> rfl),
      δ_eq_ofPath_map_stdEdge τ 0 1 2 (by funext i; fin_cases i <;> rfl),
      δ_eq_ofPath_map_stdEdge τ 1 0 2 (by funext i; fin_cases i <;> rfl), hofPath]
    rw [Path.Homotopic.Quotient.eq.mpr (stdEdge_homotopic.map (toMap τ)), Path.map_trans,
      Path.Homotopic.Quotient.mk_trans, hmul]
    group
  · simp only [a, hofPath]
    have hloop : FundamentalGroup.fromPath
        (((p x).trans (Path.Homotopic.Quotient.mk γ)).trans (p x).symm) =
        P⁻¹ * (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) * P) := rfl
    simp only [val, hloop, map_mul, map_inv]
    group
    rfl

end TopologicalFour.Twisted
