import Canon.Lemmas.CobordismProgram.StrictLifts.Deformation
import Canon.Published5.GaussManifold
import Mathlib.Topology.Homotopy.Equiv

/-!
# Structured manifolds deform to lifts of their Gauss maps

Let `θ : X → BO(d)` have the homotopy lifting property. A structure of a closed submanifold of `ℝ^n`
in the bundle `θ^*γ_d` sends the tangent space at each point isomorphically to the plane of a point
of `X`. These two planes are joined by a path, along which the point of `X` is lifted. At the end of
the path there is a lift of the Gauss map.

## Main definitions

* `Published5.gaussLifts θ n`: the manifolds with a lift of their Gauss map.

## Main results

* `Published5.exists_deform`: the deformation.
* `Published5.eq_gaussManifold`: through the identity of `BO(d)` there is one lift.
-/

open Bundle CobordismProgram CobordismProgram.StrictLifts CobordismProgram.Theta HigherBord
open FurtherTheorems.TangentialFibration Set TopCat Topology
open scoped unitInterval ContinuousMap

noncomputable section

namespace Published5

/-- The inclusion of a subset is a homotopy equivalence when the space deforms into the subset with
a weight that may vanish on the subset, where the deformation then stays in it. -/
theorem exists_homotopyEquiv_of_deformation {Z : Type*} [TopologicalSpace Z] {S : Set Z}
    (g : C({p : Z × I // p.2 ≠ 0 ∨ p.1 ∈ S} × I, Z)) (h0 : ∀ p, g (p, 0) = p.1.1)
    (h1 : ∀ p, g (p, 1) ∈ S) (h2 : ∀ p t, p.1.2 = 0 → p.1.1 ∈ S → g (p, t) ∈ S) :
    ∃ e : S ≃ₕ Z, ∀ x, e.toFun x = x := by
  let i : C(S, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(Z, S) := ⟨fun x => ⟨g (⟨(x, 1), .inl one_ne_zero⟩, 1), h1 _⟩, by fun_prop⟩
  let k : C(S, S) := ⟨fun x => ⟨g (⟨(x, 0), .inr x.2⟩, 1), h1 _⟩, by fun_prop⟩
  have H1 : (r.comp i).Homotopic k :=
    ⟨⟨⟨fun q => ⟨g (⟨(q.2, σ q.1), .inr q.2.2⟩, 1), h1 _⟩, by fun_prop⟩, fun x => by simp [r, i],
      fun x => by simp [k]⟩⟩
  have H2 : k.Homotopic (.id S) :=
    ⟨⟨⟨fun q => ⟨g (⟨(q.2, 0), .inr q.2.2⟩, σ q.1), h2 _ _ rfl q.2.2⟩, by fun_prop⟩,
      fun x => by simp [k], fun x => Subtype.ext (by simp [h0])⟩⟩
  have H3 : (i.comp r).Homotopic (.id Z) :=
    ⟨⟨⟨fun q => g (⟨(q.2, 1), .inl one_ne_zero⟩, σ q.1), by fun_prop⟩, fun x => by simp [r, i],
      fun x => by simp [h0]⟩⟩
  exact ⟨⟨i, r, H1.trans H2, H3⟩, fun _ => rfl⟩

variable {n d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}
  {P : Type*} [TopologicalSpace P]
  {f : P → ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
    (EuclideanSpace ℝ (Fin n))}

/-- The points of the manifolds of a family. -/
abbrev FamilyPoints (f : P → ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
    (EuclideanSpace ℝ (Fin n))) : Type _ :=
  {y : P × EuclideanSpace ℝ (Fin n) // y.2 ∈ (f y.1).manifold.1}

/-- The tangent vectors of the manifolds of a family. -/
abbrev FamilyVectors (f : P → ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
    (EuclideanSpace ℝ (Fin n))) : Type _ :=
  {q : P × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) //
    q.2 ∈ tangentVectors (f q.1).manifold.1}

/-- The tangent planes of a family. -/
def familyPlane (hf : Continuous f) : C(FamilyPoints f, infiniteGrassmannian d) :=
  ⟨fun y => tangentPlane (f y.1.1).manifold ⟨y.1.2, y.2⟩,
    continuous_tangentPlane (ManifoldSpace.continuous_forget.comp hf)⟩

attribute [local instance] finiteSequenceTopology

/-- The structures of a continuous family of manifolds, as linear isomorphisms from the tangent
planes to the planes of points of `X`. -/
theorem exists_planeEquiv (hf : Continuous f) :
    ∃ (b : C(FamilyPoints f, X))
      (L : ∀ y : FamilyPoints f, (familyPlane hf y).1 ≃ₗ[ℝ] (θ (b y)).1),
      (∀ (y : FamilyPoints f) v (hv : v ∈ tangentSpace (f y.1.1).manifold.1 y.1.2),
        ((f y.1.1).toFun ⟨(y.1.2, v), y.2, hv⟩).1 = b y ∧
          ((f y.1.1).toFun ⟨(y.1.2, v), y.2, hv⟩).2.vec =
            L y ⟨finiteCoordinates n v, Submodule.mem_map_of_mem hv⟩) ∧
      ∀ m k, Continuous fun y => (L y ⟨projColumn (familyPlane hf y) m,
        (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) k := by
  choose b L hL using fun y : FamilyPoints f => (f y.1.1).exists_linearEquiv ⟨y.1.2, y.2⟩
  let T (y : FamilyPoints f) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    tangentSpace (f y.1.1).manifold.1 y.1.2
  have hT (v) : Continuous fun y => (T y).starProjection v :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp
      (continuous_tangentProjection (ManifoldSpace.continuous_forget.comp hf))
  let φ (v) (y : FamilyPoints f) : FamilyVectors f :=
    ⟨(y.1.1, y.1.2, (T y).starProjection v), y.2, (T y).starProjection_apply_mem v⟩
  have hφ (v) : Continuous (φ v) :=
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).prodMk (hT v))) _
  have hsec (v) : Continuous fun y : FamilyPoints f => (f y.1.1).toFun ⟨(φ v y).1.2, (φ v y).2⟩ :=
    (ManifoldSpace.continuous_iff.1 hf).2.comp (hφ v)
  have hb : Continuous b := ((continuous_fst.comp continuous_induced_dom).comp (hsec 0)).congr
    fun y => congrArg TotalSpace.proj (hL y ⟨_, (T y).starProjection_apply_mem 0⟩)
  let e (y : FamilyPoints f) :=
    Submodule.equivMapOfInjective _ (finiteCoordinates_injective n) (T y)
  let L' (y : FamilyPoints f) : (familyPlane hf y).1 ≃ₗ[ℝ] (θ (b y)).1 := (e y).symm.trans (L y)
  have hL' (y : FamilyPoints f) v (hv : v ∈ T y) :
      ((f y.1.1).toFun ⟨(y.1.2, v), y.2, hv⟩).2.vec =
        L' y ⟨finiteCoordinates n v, Submodule.mem_map_of_mem hv⟩ := by
    rw [hL y ⟨v, hv⟩]
    exact congrArg (fun w => TangentialFibre.vec (L y w)) ((e y).symm_apply_apply ⟨v, hv⟩).symm
  refine ⟨⟨b, hb⟩, L', fun y v hv => ⟨congrArg TotalSpace.proj (hL y ⟨v, hv⟩), hL' y v hv⟩,
    fun m k => ?_⟩
  have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
  have hn := fun n =>
    IsModuleTopology.continuous_of_linearMap (Finsupp.lapply n : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)
  refine continuous_map_of_span (F := familyPlane hf)
    (u := fun v y => finiteCoordinates n ((T y).starProjection v))
    (fun v k => (hn k).comp ((LinearMap.continuous_of_finiteDimensional _).comp (hT v)))
    (fun y => span_tangentProjection (f y.1.1).manifold ⟨y.1.2, y.2⟩)
    (fun v y => Submodule.mem_map_of_mem ((T y).starProjection_apply_mem v))
    (fun y => Finsupp.lapply k ∘ₗ (θ (b y)).1.subtype ∘ₗ (L' y).toLinearMap) ?_
    (fun k => (continuous_projColumn m k).comp (familyPlane hf).continuous)
    fun y => (projColumn_spec _ m).1
  intro v
  exact ((continuous_apply k).comp (continuous_snd.comp ((continuous_induced_dom
    (f := TangentialFibre.incl)).comp (hsec v)))).congr fun y =>
      congrArg (fun w : ℕ →₀ ℝ => w k) (hL' y _ ((T y).starProjection_apply_mem v))

/-- The manifolds with a lift of their Gauss map through `θ`: those with a structure in the bundle
`θ^*γ_d` that sends each tangent vector to itself. -/
def gaussLifts (θ : C(X, infiniteGrassmannian d)) (n : ℕ) : Set (ManifoldSpace
    (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (EuclideanSpace ℝ (Fin n))) :=
  {N | ∀ q, (N.toFun q).2.vec = finiteCoordinates n q.1.2}

/-- **Structures deform to lifts of the Gauss map.** The deformation of a continuous family depends
on a weight, which may vanish on the lifts; then these stay lifts. -/
theorem exists_deform (Λ : PathLifting θ) (hf : Continuous f) {c : P → I} (hc : Continuous c)
    (h : ∀ p, c p ≠ 0 ∨ f p ∈ gaussLifts θ n) :
    ∃ g : C(P × I, ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
      (EuclideanSpace ℝ (Fin n))), (∀ p t, (g (p, t)).manifold = (f p).manifold) ∧
        (∀ p, g (p, 0) = f p) ∧ (∀ p, g (p, 1) ∈ gaussLifts θ n) ∧
          ∀ p t, c p = 0 → f p ∈ gaussLifts θ n → g (p, t) ∈ gaussLifts θ n := by
  obtain ⟨b, L, hL, hLc⟩ := exists_planeEquiv hf
  obtain ⟨Q, m, hm, -⟩ := exists_blend (Y := FamilyPoints f × I) (W := fun y => familyPlane hf y.1)
    (V := fun y => θ (b y.1)) (by fun_prop) (by fun_prop) (fun y => L y.1)
    (fun m n => (hLc m n).comp continuous_fst) (t := fun y => 1 - y.2)
    (s := fun y => c y.1.1.1 * (y.2 * (1 - y.2))) (by fun_prop) (by fun_prop) fun y =>
      (ne_or_eq _ _).imp_right fun h₀ => ⟨h₀, by
        rcases mul_eq_zero.1 h₀ with h₁ | h₁
        · refine .inr (.inr ?_)
          rintro ⟨_, v, hv, rfl⟩
          exact (hL y.1 v hv).2.symm.trans ((h _).resolve_left (fun h' => h' (Subtype.ext h₁)) _)
        · rcases mul_eq_zero.1 h₁ with h₂ | h₂
          · exact .inr (.inl (by rw [h₂, sub_zero]))
          · exact .inl h₂⟩
  have h₀ (x : FamilyPoints f) : Q.curry x 0 = θ (b x) :=
    eq_of_coe_eq (m (x, 0)) (L x) fun w => (hm (x, 0) w).trans (by simp [blend])
  let γ (x : FamilyPoints f) : {y : X × C(I, infiniteGrassmannian d) // y.2 0 = θ y.1} :=
    ⟨(b x, Q.curry x), h₀ x⟩
  have hγ : Continuous γ := (b.continuous.prodMk Q.curry.continuous).subtype_mk _
  let e (x : FamilyPoints f) := Submodule.equivMapOfInjective _ (finiteCoordinates_injective n)
    (tangentSpace (f x.1.1).manifold.1 x.1.2)
  let m' (x : FamilyPoints f) (t : I) :
      tangentSpace (f x.1.1).manifold.1 x.1.2 ≃ₗ[ℝ] (θ (Λ.lift (γ x, t))).1 :=
    (e x).trans ((m (x, t)).trans (.ofEq _ _ (congrArg Subtype.val (Λ.comp_lift (γ x) t).symm)))
  let F (q : FamilyVectors fun p : P × I => f p.1) :
      TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
    ⟨Λ.lift (γ ⟨(q.1.1.1, q.1.2.1), q.2.1⟩, q.1.1.2),
      m' ⟨(q.1.1.1, q.1.2.1), q.2.1⟩ q.1.1.2 ⟨q.1.2.2, q.2.2⟩⟩
  have hF' (q) : (F q).2.vec = blend (1 - q.1.1.2) (c q.1.1.1 * (q.1.1.2 * (1 - q.1.1.2)))
      (finiteCoordinates n q.1.2.2) ((f q.1.1.1).toFun ⟨q.1.2, q.2⟩).2.vec := by
    rw [(hL ⟨(q.1.1.1, q.1.2.1), q.2.1⟩ q.1.2.2 q.2.2).2]
    exact hm (⟨(q.1.1.1, q.1.2.1), q.2.1⟩, q.1.1.2) _
  have hF : Continuous F := by
    have hfc := (continuous_induced_dom (f := TangentialFibre.incl)).comp
      (ManifoldSpace.continuous_iff.1 (hf.comp (continuous_fst (Y := I)))).2
    have hq : Continuous fun q : FamilyVectors fun p : P × I => f p.1 =>
        (⟨(q.1.1.1, q.1.2.1), q.2.1⟩ : FamilyPoints f) :=
      Continuous.subtype_mk (by fun_prop) _
    have hw : Continuous fun q : FamilyVectors fun p : P × I => f p.1 =>
        finiteCoordinates n q.1.2.2 :=
      have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
      (LinearMap.continuous_of_finiteDimensional _).comp (by fun_prop)
    have hv := continuous_of_mem (θ.continuous.comp (continuous_fst.comp hfc))
      (fun k => (continuous_apply k).comp (continuous_snd.comp hfc))
        fun q => TangentialFibre.vec_mem _
    refine continuous_induced_rng.2 ((Λ.lift.continuous.comp ((hγ.comp hq).prodMk
      (by fun_prop))).prodMk (continuous_pi fun k => ?_))
    refine ((IsModuleTopology.continuous_of_linearMap (Finsupp.lapply k : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)).comp
      (continuous_blend (t := fun q : FamilyVectors fun p : P × I => f p.1 => 1 - q.1.1.2)
        (s := fun q => c q.1.1.1 * (q.1.1.2 * (1 - q.1.1.2))) (by fun_prop) (by fun_prop)
          hw hv)).congr fun q => ?_
    exact congrArg (fun w : ℕ →₀ ℝ => w k) (hF' q).symm
  let G (p : P × I) : ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
      (EuclideanSpace ℝ (Fin n)) :=
    ⟨(f p.1).manifold, fun q => F ⟨(p, q.1), q.2⟩,
      hF.comp (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _),
      fun x => ⟨_, m' ⟨(p.1, x), x.2⟩ p.2, fun _ => rfl⟩⟩
  have hG (p : P × I) (q) : ((G p).toFun q).2.vec =
      blend (1 - p.2) (c p.1 * (p.2 * (1 - p.2))) (finiteCoordinates n q.1.2)
        ((f p.1).toFun ⟨q.1, q.2⟩).2.vec := hF' ⟨(p, q.1), q.2⟩
  have hf' : Continuous fun p : P × I => (f p.1).forget :=
    ManifoldSpace.continuous_forget.comp (hf.comp continuous_fst)
  refine ⟨⟨G, ManifoldSpace.continuous_iff.2 ⟨hf', hF⟩⟩, fun p t => rfl, fun p => ?_, fun p q => ?_,
    fun p t hp h q => ?_⟩
  · change G (p, 0) = f p
    refine ManifoldSpace.ext rfl fun q hq _ => ext_total ?_ ?_
    · exact (Λ.lift_zero (γ ⟨(p, q.1), hq.1⟩)).trans (hL ⟨(p, q.1), hq.1⟩ q.2 hq.2).1.symm
    · refine (hG (p, 0) ⟨q, hq⟩).trans ?_
      simp [blend]
  · refine (hG (p, 1) q).trans ?_
    simp [blend]
  · refine (hG (p, t) q).trans ?_
    have hq : ((f p).toFun ⟨q.1, q.2⟩).2.vec = finiteCoordinates n q.1.2 := h ⟨q.1, q.2⟩
    simp [blend, hp, hq, ← add_smul]

/-- A structure that sends each tangent vector to itself lies over a lift of the Gauss map. -/
theorem apply_proj_eq_tangentPlane {N : ManifoldSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)
    d (EuclideanSpace ℝ (Fin n))} (hN : N ∈ gaussLifts θ n) (q : tangentVectors N.manifold.1) :
    θ (N.toFun q).1 = tangentPlane N.manifold ⟨q.1.1, q.2.1⟩ := by
  obtain ⟨b, L, hL⟩ := N.exists_linearEquiv ⟨q.1.1, q.2.1⟩
  let e := Submodule.equivMapOfInjective _ (finiteCoordinates_injective n)
    (tangentSpace N.manifold.1 q.1.1)
  have hv (v) : (L v).vec = finiteCoordinates n v := by
    have h := hN ⟨(q.1.1, v), q.2.1, v.2⟩
    rw [hL] at h
    exact h
  rw [show (N.toFun q).1 = b from congrArg TotalSpace.proj (hL ⟨q.1.2, q.2.2⟩)]
  exact eq_of_coe_eq (W := tangentPlane N.manifold ⟨q.1.1, q.2.1⟩) (e.symm.trans L) (.refl ℝ _)
    fun w => (hv _).trans (congrArg Subtype.val (e.apply_symm_apply w))

/-- Through the identity of `BO(d)` the only lift of the Gauss map is the Gauss map. -/
theorem eq_gaussManifold {N : ManifoldSpace (EuclideanSpace ℝ (Fin d))
    (TangentialFibre (.id (infiniteGrassmannian d))) d (EuclideanSpace ℝ (Fin n))}
    (hN : N ∈ gaussLifts (.id (infiniteGrassmannian d)) n) : N = gaussManifold N.manifold :=
  ManifoldSpace.ext rfl fun q hq _ => ext_total (apply_proj_eq_tangentPlane hN ⟨q, hq⟩) (hN ⟨q, hq⟩)

end Published5
