import Canon.Lemmas.FoundationalLemmas.FixedPoints.Component
import Canon.Lemmas.OrthogonalSpectrum.StableEquivalence.SphereCube
import Canon.Lemmas.Topology.CubeLifts
import Canon.Lemmas.Topology.WeakHomotopyEquivHomeomorph

/-!
# Loops on a map that is bijective on homotopy groups at the base point

A based map `A → B` that is bijective on all homotopy groups at the base point gives a weak homotopy
equivalence `ΩA → ΩB`, at all base points.

## Main results

* `OrthogonalSpectrum.isWeakHomotopyEquiv_loopsPostcomp`
* `OrthogonalSpectrum.isWeakHomotopyEquiv_loopsPostcomp_of_bijective`
-/

open OnePoint Topology DeltaGeneratedQuillen FoundationalLemmas.FixedPoints
open scoped unitInterval

noncomputable section

namespace OrthogonalSpectrum

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- The map on loops given by composition with `f`. -/
def loopsPostcomp (f : C(A, B)) {a : A} {b : B} (h : f a = b) :
    C(SphereLoopSpace 1 a, SphereLoopSpace 1 b) :=
  ⟨fun φ => ⟨f.comp φ.1, (congrArg f φ.2).trans h⟩,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

/-- Fillers against the boundaries of cubes pass to loops. -/
theorem hasCubeLifts_loopsPostcomp {p : C(A, B)} (hp : HasCubeLifts p) {a : A} {b : B}
    (h : p a = b) : HasCubeLifts (loopsPostcomp p h) := by
  intro n φ F hF
  let c : C(I, OnePoint (Fin 1 → ℝ)) := (sphereCube 0).1.comp ⟨fun t _ => t, by fun_prop⟩
  have hc (t : I) (ht : t = 0 ∨ t = 1) : c t = ∞ := (sphereCube 0).2 _ ⟨0, ht⟩
  obtain ⟨G, h₀, h₁, hG, hpG⟩ := hp.exists_lift_homotopy n (.const _ a) (.const _ a)
    ⟨fun q => (φ q.2).1 (c q.1), by fun_prop⟩
    (fun s => (congrArg (φ s).1 (hc 0 (.inl rfl))).trans (φ s).2)
    (fun s => (congrArg (φ s).1 (hc 1 (.inr rfl))).trans (φ s).2)
    ⟨fun q => (F q.2).1 (c q.1), by fun_prop⟩
    (fun s => (congrArg (F s).1 (hc 0 (.inl rfl))).trans ((F s).2.trans h.symm))
    (fun s => (congrArg (F s).1 (hc 1 (.inr rfl))).trans ((F s).2.trans h.symm))
    (fun t s => congrArg (fun ψ => ψ.1 (c t)) (hF s))
  have hG' (s : Fin n → I) (u : Fin 1 → I) (hu : u ∈ Cube.boundary (Fin 1)) : G (u 0, s) = a := by
    obtain ⟨i, hi⟩ := hu
    obtain rfl := Subsingleton.elim i 0
    rcases hi with hi | hi <;> rw [hi]
    exacts [h₀ s, h₁ s]
  obtain ⟨Γ, hΓ⟩ := (isCollapse_sphereCube 0).exists_eq_comp (x := a) (Z := Fin n → I)
    ⟨fun z => G (z.2 0, z.1), by fun_prop⟩ hG'
  have hu (u : Fin 1 → I) : sphereCube 0 u = c (u 0) :=
    congrArg (sphereCube 0) (funext fun i => congrArg u (Subsingleton.elim i 0))
  have hΓ₀ (s : Fin n → I) : Γ.curry s ∞ = a := by
    rw [← hc 0 (.inl rfl)]
    exact (hΓ s fun _ => 0).trans (h₀ s)
  let L : C(Fin n → I, SphereLoopSpace 1 a) :=
    ⟨fun s => ⟨Γ.curry s, hΓ₀ s⟩, Γ.curry.continuous.subtype_mk _⟩
  refine ⟨L, fun s => Subtype.ext (ContinuousMap.ext fun v => ?_),
    ContinuousMap.ext fun s => Subtype.ext (ContinuousMap.ext fun v => ?_)⟩ <;>
  obtain ⟨u, rfl⟩ := (isCollapse_sphereCube 0).surjective v
  · exact (hΓ s u).trans ((hG (u 0) s).trans (congrArg (φ s).1 (hu u).symm))
  · exact (congrArg p (hΓ s u)).trans ((DFunLike.congr_fun hpG (u 0, s)).trans
      (congrArg (F s).1 (hu u).symm))

/-- A weak homotopy equivalence gives one on the loop spaces. -/
theorem isWeakHomotopyEquiv_loopsPostcomp {f : C(A, B)} (hf : f.IsWeakHomotopyEquiv) {a : A} {b : B}
    (h : f a = b) : (loopsPostcomp f h).IsWeakHomotopyEquiv := by
  subst h
  let i : C(A, EndPaths f) := ⟨fun a => ⟨(a, .const I (f a)), rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp f.continuous)).subtype_mk _⟩
  let r : C(EndPaths f, A) := ⟨fun p => p.1.1, by fun_prop⟩
  let Φ : C((EndPaths f × I) × I, B) := ⟨fun q => q.1.1.1.2 (max q.2 q.1.2), by fun_prop⟩
  let D : C(EndPaths f × I, EndPaths f) := ⟨fun q => ⟨(q.1.1.1, Φ.curry q),
    (congrArg q.1.1.2 (max_eq_left unitInterval.le_one')).trans q.1.2⟩, by fun_prop⟩
  let Ψ : C((SphereLoopSpace 1 (i a) × I) × OnePoint (Fin 1 → ℝ), EndPaths f) :=
    ⟨fun q => D (q.1.1.1 q.2, q.1.2), by fun_prop⟩
  let D' : C(SphereLoopSpace 1 (i a) × I, SphereLoopSpace 1 (i a)) :=
    ⟨fun q => ⟨Ψ.curry q, congrArg (fun x => D (x, q.2)) q.1.2⟩, Ψ.curry.continuous.subtype_mk _⟩
  have hi : IsPiBijective (loopsPostcomp i (a := a) rfl) :=
    bijective_of_deformation _ (loopsPostcomp r rfl) (fun _ => rfl) D'
      (fun φ => Subtype.ext (ContinuousMap.ext fun v => Subtype.ext (Prod.ext rfl
        (ContinuousMap.ext fun t => congrArg (φ.1 v).1.2 (max_eq_left unitInterval.nonneg')))))
      (fun φ => Subtype.ext (ContinuousMap.ext fun v => Subtype.ext (Prod.ext rfl
        (ContinuousMap.ext fun t => (congrArg (φ.1 v).1.2 (max_eq_right unitInterval.le_one')).trans
          (φ.1 v).2))))
      fun _ _ => rfl
  exact isPiBijective_comp hi
    (isPiBijective_of_hasCubeLifts (hasCubeLifts_loopsPostcomp (hasCubeLifts_endPathsStart hf) rfl))

instance : PathConnectedSpace (OnePoint (Fin 1 → ℝ)) := by
  have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
  exact (isCollapse_sphereCube 0).surjective.pathConnectedSpace (sphereCube 0).1.continuous

theorem mem_pathComponent_of_loop {a : A} (φ : SphereLoopSpace 1 a) (v : OnePoint (Fin 1 → ℝ)) :
    φ.1 v ∈ pathComponent a :=
  range_subset_pathComponent φ.1 (z₀ := ∞) (by rw [φ.2]; exact mem_pathComponent_self a) v

/-- The loops of a path component are the loops of the space. -/
def componentLoops (a : A) : SphereLoopSpace 1 (⟨a, mem_pathComponent_self a⟩ : pathComponent a) ≃ₜ
    SphereLoopSpace 1 a where
  toFun := loopsPostcomp (componentIncl a) rfl
  invFun φ := ⟨⟨fun v => ⟨φ.1 v, mem_pathComponent_of_loop φ v⟩, φ.1.continuous.subtype_mk _⟩,
    Subtype.ext φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (loopsPostcomp (componentIncl a) rfl).continuous
  continuous_invFun := (ContinuousMap.continuous_of_continuous_uncurry _
    (((continuous_subtype_val.comp continuous_fst).eval continuous_snd).subtype_mk _)).subtype_mk _

/-- A map that is bijective on all homotopy groups at a point gives a weak homotopy equivalence of
the loop spaces at this point. -/
theorem isWeakHomotopyEquiv_loopsPostcomp_of_bijective (f : C(A, B)) {a : A} {b : B} (h : f a = b)
    (hf : ∀ d, Function.Bijective (piMap f h d)) : (loopsPostcomp f h).IsWeakHomotopyEquiv := by
  subst h
  have h₀ := isWeakHomotopyEquiv_loopsPostcomp
    (isWeakHomotopyEquiv_componentMap f a fun m => hf m) (a := ⟨a, mem_pathComponent_self a⟩) rfl
  exact isPiBijective_comp (isPiBijective_comp (componentLoops a).symm.isWeakHomotopyEquiv h₀)
    (componentLoops (f a)).isWeakHomotopyEquiv

end OrthogonalSpectrum
