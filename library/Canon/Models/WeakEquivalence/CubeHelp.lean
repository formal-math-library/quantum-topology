import Canon.Models.WeakEquivalence.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

open scoped unitInterval Topology Topology.Homotopy

namespace WeakEquivalence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Curry

variable {n : ℕ} {y₀ : Y}

/-- `(t, s) ↦ (t, s₁, …, sₙ)` is continuous. -/
theorem continuous_cons :
    Continuous fun p : I × (Fin n → I) => (Fin.cons p.1 p.2 : Fin (n + 1) → I) :=
  continuous_pi fun j => Fin.cases (by simp only [Fin.cons_zero]; exact continuous_fst)
    (fun k => by simp only [Fin.cons_succ]; exact (continuous_apply k).comp continuous_snd) j

/-- Forgetting the first coordinate of a point of `I × Iⁿ` is continuous. -/
theorem continuous_tail : Continuous fun y : Fin (n + 1) → I => (Fin.tail y : Fin n → I) :=
  continuous_pi fun _ => continuous_apply _

/-- `(t, s)` lies in the boundary of `I × Iⁿ` if `s` lies in the boundary of `Iⁿ`. -/
theorem cons_mem_boundary_of_mem {s : Fin n → I} (hs : s ∈ Cube.boundary (Fin n)) (t : I) :
    (Fin.cons t s : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) := by
  obtain ⟨j, hj⟩ := hs
  exact ⟨j.succ, by simpa using hj⟩

/-- `(t, s)` lies in the boundary of `I × Iⁿ` if `t` is `0` or `1`. -/
theorem cons_mem_boundary_of_eq {t : I} (ht : t = 0 ∨ t = 1) (s : Fin n → I) :
    (Fin.cons t s : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) :=
  ⟨0, by simpa using ht⟩

/-- A point of the boundary of `I × Iⁿ` has first coordinate `0` or `1`, or its other coordinates
lie in the boundary of `Iⁿ`. -/
theorem mem_boundary_succ {y : Fin (n + 1) → I} (hy : y ∈ Cube.boundary (Fin (n + 1))) :
    (y 0 = 0 ∨ y 0 = 1) ∨ Fin.tail y ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, hi⟩ := hy
  induction i using Fin.cases with
  | zero => exact Or.inl hi
  | succ j => exact Or.inr ⟨j, hi⟩

/-- A path in `Ωⁿ(Y, y₀)` as a map `I × Iⁿ → Y`. -/
def pathToCube {a b : Ω^ (Fin n) Y y₀} (γ : Path a b) : C(Fin (n + 1) → I, Y) where
  toFun y := γ (y 0) (Fin.tail y)
  continuous_toFun := (γ.continuous.comp (continuous_apply 0)).eval continuous_tail

/-- The map `I × Iⁿ → Y` of a path `γ` takes `(t, s)` to `γ t s`. -/
theorem pathToCube_cons {a b : Ω^ (Fin n) Y y₀} (γ : Path a b) (t : I) (s : Fin n → I) :
    pathToCube γ (Fin.cons t s) = γ t s := by
  change γ ((Fin.cons t s : Fin (n + 1) → I) 0) (Fin.tail (Fin.cons t s : Fin (n + 1) → I)) = _
  rw [Fin.cons_zero, Fin.tail_cons]

/-- A map `I × Iⁿ → Y` that is `y₀` on the sides, as a path in `Ωⁿ(Y, y₀)`. -/
def cubeToPath (u : C(Fin (n + 1) → I, Y))
    (hside : ∀ (t : I) (s : Fin n → I), s ∈ Cube.boundary (Fin n) → u (Fin.cons t s) = y₀)
    {a b : Ω^ (Fin n) Y y₀} (h0 : ∀ s, u (Fin.cons 0 s) = a s) (h1 : ∀ s, u (Fin.cons 1 s) = b s) :
    Path a b where
  toFun t := ⟨⟨fun s => u (Fin.cons t s),
    u.continuous.comp (continuous_cons.comp (continuous_const.prodMk continuous_id))⟩,
    fun s hs => hside t s hs⟩
  continuous_toFun := Continuous.subtype_mk
    (u.comp ⟨_, continuous_cons⟩ : C(I × (Fin n → I), Y)).curry.continuous _
  source' := GenLoop.ext _ _ h0
  target' := GenLoop.ext _ _ h1

/-- The map `I × Iⁿ → Y` of the path of `u` is `u`. -/
theorem pathToCube_cubeToPath (u : C(Fin (n + 1) → I, Y))
    (hside : ∀ (t : I) (s : Fin n → I), s ∈ Cube.boundary (Fin n) → u (Fin.cons t s) = y₀)
    {a b : Ω^ (Fin n) Y y₀} (h0 : ∀ s, u (Fin.cons 0 s) = a s) (h1 : ∀ s, u (Fin.cons 1 s) = b s) :
    pathToCube (cubeToPath u hside h0 h1) = u :=
  ContinuousMap.ext fun y => congrArg u (Fin.cons_self_tail y)

/-- Homotopic paths in `Ωⁿ(Y, y₀)` give maps `I × Iⁿ → Y` homotopic relative to the boundary. -/
theorem homotopicRel_pathToCube {a b : Ω^ (Fin n) Y y₀} {γ γ' : Path a b} (h : γ.Homotopic γ') :
    (pathToCube γ).HomotopicRel (pathToCube γ') (Cube.boundary (Fin (n + 1))) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun p => H (p.1, p.2 0) (Fin.tail p.2)
    continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
      ((continuous_apply 0).comp continuous_snd))).eval (continuous_tail.comp continuous_snd)
    map_zero_left := fun y => by
      change H (0, y 0) (Fin.tail y) = γ (y 0) (Fin.tail y)
      rw [H.apply_zero]
      rfl
    map_one_left := fun y => by
      change H (1, y 0) (Fin.tail y) = γ' (y 0) (Fin.tail y)
      rw [H.apply_one]
      rfl
    prop' := fun t y hy => ?_ }⟩
  change H (t, y 0) (Fin.tail y) = γ (y 0) (Fin.tail y)
  rcases mem_boundary_succ hy with h0 | hs
  · have e : H (t, y 0) = γ (y 0) := H.eq_fst t (by
      rcases h0 with h0 | h0 <;> simp [h0])
    rw [e]
  · rw [GenLoop.boundary _ _ hs, GenLoop.boundary _ _ hs]

/-- Two paths in `Ωⁿ(Y, y₀)` whose maps `I × Iⁿ → Y` are homotopic relative to the boundary are
homotopic paths. -/
theorem homotopic_of_homotopicRel_pathToCube {a b : Ω^ (Fin n) Y y₀} {γ γ' : Path a b}
    (h : (pathToCube γ).HomotopicRel (pathToCube γ') (Cube.boundary (Fin (n + 1)))) :
    γ.Homotopic γ' := by
  obtain ⟨H⟩ := h
  have hc : Continuous fun p : (I × I) × (Fin n → I) => H (p.1.1, Fin.cons p.1.2 p.2) :=
    H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  refine ⟨{
    toFun := fun q => ⟨⟨fun s => H (q.1, Fin.cons q.2 s),
      hc.comp (continuous_const.prodMk continuous_id)⟩, fun s hs => by
        change H (q.1, Fin.cons q.2 s) = y₀
        rw [H.eq_fst q.1 (cons_mem_boundary_of_mem hs q.2), pathToCube_cons,
          GenLoop.boundary _ _ hs]⟩
    continuous_toFun := Continuous.subtype_mk
      (ContinuousMap.continuous_of_continuous_uncurry _ hc) _
    map_zero_left := fun t => GenLoop.ext _ _ fun s => by
      change H (0, Fin.cons t s) = γ t s
      rw [H.apply_zero, pathToCube_cons]
    map_one_left := fun t => GenLoop.ext _ _ fun s => by
      change H (1, Fin.cons t s) = γ' t s
      rw [H.apply_one, pathToCube_cons]
    prop' := fun τ t ht => GenLoop.ext _ _ fun s => by
      change H (τ, Fin.cons t s) = γ t s
      rw [H.eq_fst τ (cons_mem_boundary_of_eq (by simpa using ht) s), pathToCube_cons] }⟩

/-- The end points of a path in `Ωⁿ(Y, y₀)` are homotopic loops. -/
theorem homotopic_of_path {a b : Ω^ (Fin n) Y y₀} (γ : Path a b) : GenLoop.Homotopic a b :=
  ⟨{ toFun := fun p => γ p.1 p.2
     continuous_toFun := (γ.continuous.comp continuous_fst).eval continuous_snd
     map_zero_left := fun s => by
       change γ 0 s = a s
       rw [γ.source]
     map_one_left := fun s => by
       change γ 1 s = b s
       rw [γ.target]
     prop' := fun t s hs => by
       change γ t s = a s
       rw [GenLoop.boundary _ _ hs, GenLoop.boundary _ _ hs] }⟩

/-- Homotopic loops are joined by a path in `Ωⁿ(Y, y₀)`. -/
theorem nonempty_path_of_homotopic {a b : Ω^ (Fin n) Y y₀} (h : GenLoop.Homotopic a b) :
    Nonempty (Path a b) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toFun := fun t => ⟨⟨fun s => H (t, s), H.continuous.comp
      (continuous_const.prodMk continuous_id)⟩, fun s hs => by
        change H (t, s) = y₀
        rw [H.eq_fst t hs]
        exact a.2 s hs⟩
    continuous_toFun := Continuous.subtype_mk H.toContinuousMap.curry.continuous _
    source' := GenLoop.ext _ _ fun s => H.apply_zero s
    target' := GenLoop.ext _ _ fun s => H.apply_one s }⟩

end Curry

section Main

variable (f : C(X, Y))

/-- The map `Ω^N(X, x₀) → Ω^N(Y, f x₀)` induced by `f`. -/
def loopMap (N : Type*) (x₀ : X) (p : Ω^ N X x₀) : Ω^ N Y (f x₀) :=
  ⟨f.comp p.1, fun t ht => congrArg f (p.2 t ht)⟩

/-- `Ω^N(X, x₀) → Ω^N(Y, f x₀)` is continuous. -/
theorem continuous_loopMap (N : Type*) (x₀ : X) : Continuous (loopMap f N x₀) :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val) _

/-- The map `I × Iⁿ → Y` of the image of a path `γ` under `f` is `f` after the map of `γ`. -/
theorem pathToCube_map {n : ℕ} {x₀ : X} {a b : Ω^ (Fin n) X x₀} (γ : Path a b) :
    pathToCube (γ.map (continuous_loopMap f (Fin n) x₀)) = f.comp (pathToCube γ) := rfl

/-- A weak homotopy equivalence has the lifting property `CubeHelp f n` for cubes, for every `n`. -/
theorem cubeHelp (hf : f.IsWeakHomotopyEquiv) (n : ℕ) : CubeHelp f n := by
  intro x₀ v u hv hu htop
  let F := loopMap f (Fin n) x₀
  have hF : Continuous F := continuous_loopMap f (Fin n) x₀
  let V : Ω^ (Fin n) X x₀ := ⟨v, hv⟩
  let c : Ω^ (Fin n) X x₀ := GenLoop.const
  have hside : ∀ (t : I) (s : Fin n → I), s ∈ Cube.boundary (Fin n) → u (Fin.cons t s) = f x₀ := by
    rintro t s ⟨j, hj⟩
    exact hu _ (Or.inr ⟨j, by simpa using hj⟩)
  let γu : Path (F c) (F V) := cubeToPath u hside (fun s => hu _ (Or.inl (by simp))) htop
  have h2 : GenLoop.Homotopic c V := Quotient.exact ((hf.2 n x₀).1
    (Quotient.sound (homotopic_of_path γu) :
      (⟦F c⟧ : π_ n Y (f x₀)) = ⟦F V⟧))
  obtain ⟨β₀⟩ := nonempty_path_of_homotopic h2
  let ℓ : Path (F c) (F c) := γu.trans (β₀.map hF).symm
  let d : Ω^ (Fin (n + 1)) Y (f x₀) := ⟨pathToCube ℓ, fun y hy => by
    change ℓ (y 0) (Fin.tail y) = f x₀
    rcases mem_boundary_succ hy with h0 | hs
    · rcases h0 with h0 | h0
      · rw [h0, ℓ.source]
        rfl
      · rw [h0, ℓ.target]
        rfl
    · exact GenLoop.boundary _ _ hs⟩
  obtain ⟨e', he'⟩ := (hf.2 (n + 1) x₀).2 ⟦d⟧
  obtain ⟨e, rfl⟩ := Quotient.exists_rep e'
  have he : GenLoop.Homotopic (loopMap f (Fin (n + 1)) x₀ e) d := Quotient.exact he'
  let ε : Path c c := cubeToPath e.1
    (fun t s hs => e.2 _ (cons_mem_boundary_of_mem hs t))
    (fun s => e.2 _ (cons_mem_boundary_of_eq (Or.inl rfl) s))
    (fun s => e.2 _ (cons_mem_boundary_of_eq (Or.inr rfl) s))
  have hεu : pathToCube ε = e.1 := pathToCube_cubeToPath _ _ _ _
  have hε : (ε.map hF).Homotopic ℓ := homotopic_of_homotopicRel_pathToCube (by
    rw [pathToCube_map, hεu]
    exact he)
  let β : Path c V := ε.trans β₀
  have hβ : (β.map hF).Homotopic γu := by
    have e1 : β.map hF = (ε.map hF).trans (β₀.map hF) := Path.map_trans _ _ _
    rw [e1]
    refine (Path.Homotopic.hcomp hε (Path.Homotopic.refl _)).trans ?_
    refine Path.Homotopic.trans ⟨Path.Homotopy.transAssoc γu (β₀.map hF).symm (β₀.map hF)⟩ ?_
    refine Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.refl γu)
      ⟨(Path.Homotopy.reflSymmTrans (β₀.map hF)).symm⟩) ?_
    exact ⟨Path.Homotopy.transRefl γu⟩
  refine ⟨pathToCube β, fun y hy => ?_, fun s => ?_, ?_⟩
  · change β (y 0) (Fin.tail y) = x₀
    rcases hy with h0 | ⟨j, hj⟩
    · rw [h0, β.source]
      rfl
    · exact GenLoop.boundary _ _ ⟨j, hj⟩
  · rw [pathToCube_cons, β.target]
    rfl
  · have hγu : pathToCube γu = u := pathToCube_cubeToPath _ _ _ _
    have h := homotopicRel_pathToCube hβ
    rw [pathToCube_map, hγu] at h
    exact h

end Main

end WeakEquivalence
