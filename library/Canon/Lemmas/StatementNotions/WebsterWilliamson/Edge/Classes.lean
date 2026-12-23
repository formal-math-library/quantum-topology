import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.EigenspaceHomology

/-!
# The classes of the Koszul cycles of a closed braid

At every vertex of the cube of a closed braid let a tower of long exact sequences be given whose
layers are the Koszul chains of that vertex. The generalised eigenspaces of the operator on the
groups of the first object of the tower are then the homology of the Koszul complex, and the maps
between the towers of two vertices induce the maps of the crossings.

## Main results

* `StatementNotions.WebsterWilliamson.LayeredTower.exists_cyclesToEigenspace`: the classes of the
  cycles of a layer.
* `StatementNotions.WebsterWilliamson.Edge.exists_classes`: the classes of the Koszul cycles.
-/

namespace StatementNotions.WebsterWilliamson

universe u v

namespace LayeredTower

variable {k : Type u} [Field k] {T T' : LayeredTower.{u, v} k}

/-- A morphism of towers of long exact sequences. -/
structure Hom (T T' : LayeredTower.{u, v} k) where
  /-- The maps of the groups of the tower. -/
  N : ∀ j a, T.N j a →ₗ[k] T'.N j a
  /-- The maps of the groups of the layers. -/
  P : ∀ j a, T.P j a →ₗ[k] T'.P j a
  proj : ∀ j a x, N j a (T.proj j a x) = T'.proj j a (P j a x)
  bound : ∀ j a a' h x, N (j + 1) a' (T.bound j a a' h x) = T'.bound j a a' h (N j a x)
  op : ∀ j a x, N j a (T.op j a x) = T'.op j a (N j a x)

variable {a : ℕ → ℤ} (ha : ∀ j, a j + 1 = a (j + 1)) (j : ℕ)

/-- The iterated boundary maps are natural. -/
theorem Hom.iter (φ : T.Hom T') (x : T.N 0 (a 0)) :
    T'.iter a ha j (φ.N 0 (a 0) x) = φ.N j (a j) (T.iter a ha j x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact (congrArg (T'.bound j _ _ (ha j)) ih).trans (φ.bound j _ _ (ha j) _).symm

variable (T)

/-- The iterated boundary maps are injective on the generalised eigenspace of their degree. -/
theorem eq_of_iter_eq {α : k} (hα : T.μ (a j) = α) {x y : (T.op 0 (a 0)).maxGenEigenspace α}
    (h : T.iter a ha j x = T.iter a ha j y) : x = y := by
  subst hα
  refine sub_eq_zero.1 (Subtype.ext (T.eq_zero_of_iter_eq_zero a ha (x - y).2 le_rfl ?_))
  exact (map_sub _ _ _).trans (sub_eq_zero.2 h)

/-- The classes of the cycles of a layer, in the generalised eigenspace of its degree in the groups
of the first object of the tower. -/
theorem exists_cyclesToEigenspace {α : k} (hα : T.μ (a j) = α) :
    ∃ z : T.cycles a j →ₗ[k] (T.op 0 (a 0)).maxGenEigenspace α,
      Function.Surjective z ∧ (∀ x, T.iter a ha j (z x) = T.proj j (a j) x) ∧
        ∀ x, z x = 0 ↔ x.1 ∈ LinearMap.range (T.d j (a j)) := by
  let i := T.iter a ha j ∘ₗ ((T.op 0 (a 0)).maxGenEigenspace α).subtype
  have hi : Function.Injective i := fun x y => T.eq_of_iter_eq ha j hα
  subst hα
  have hr (x : T.cycles a j) : T.proj j (a j) x ∈ LinearMap.range i := by
    obtain ⟨y, hy, h⟩ := T.exists_eigenvector_of_mem_cycles a ha x.2
    exact ⟨⟨y, Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 hy)⟩, h⟩
  let z := (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ
    (T.proj j (a j) ∘ₗ (T.cycles a j).subtype).codRestrict (LinearMap.range i) hr
  have hz (x : T.cycles a j) : T.iter a ha j (z x) = T.proj j (a j) x :=
    congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply ⟨_, hr x⟩)
  refine ⟨z, fun y => ?_, hz, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := T.exists_proj_eq_iter a ha y.2
    refine ⟨⟨x, (T.mem_cycles_iff a ha j x).2 ⟨y.1, hx.symm⟩⟩, hi ?_⟩
    exact (hz _).trans hx
  · rw [T.mem_range_d_iff, ← hz, ← hi.eq_iff, map_zero]
    rfl

end LayeredTower

namespace Edge

/-- The chains of degree zero are cycles. -/
theorem diff_eq_zero_of_mem_chains {K : Type} [CommRing K] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {T : Finset (Fin w.length)} {s : ℤ} {f : Finset (Index w) → Poly K w}
    (hf : f ∈ chains K w T 0 s) : diff K w T f = 0 := by
  funext B
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := Submodule.mem_pi.1 hf (insert i B) (Set.mem_univ _)
  rw [if_neg (Finset.card_ne_zero_of_mem (Finset.mem_insert_self i B)), Submodule.mem_bot] at h
  rw [h, map_zero, smul_zero]

variable {K : Type} [Field K] {n : ℕ} {w : List (Fin (n - 1) × Bool)} {μ : ℤ → K}
  {L : Finset (Fin w.length) → LayeredTower.{0, v} K}

/-- **The classes of the Koszul cycles.** For a tower at every vertex whose layers are the Koszul
chains, the generalised eigenspaces of the groups of degree `t` are the homology of the Koszul
complex, and the maps of the towers are those of the crossings. -/
theorem exists_classes (hμ : ∀ T, (L T).μ = μ)
    (e : ∀ T j s, (L T).P j s ≃ₗ[K] chains K w T j s)
    (he : ∀ T j s x, (e T j s ((L T).d j s x)).1 = diff K w T (e T (j + 1) s x))
    (φ : ∀ T, ∀ a ∈ T, (L (T.erase a)).Hom (L T))
    (hφ : ∀ T a ha j s x, (e T j s ((φ T a ha).P j s x)).1 = cross K a (e (T.erase a) j s x))
    (t : ℤ) (p : ℕ) :
    ∃ z : ∀ T, cycles K w T p (t + p) →ₗ[K] ((L T).op 0 t).maxGenEigenspace (μ (t + p)),
      (∀ T, Function.Surjective (z T)) ∧
      (∀ T x, z T x = 0 ↔ x.1 ∈ boundaries K w T p (t + p)) ∧
      ∀ T a ha (x : cycles K w (T.erase a) p (t + p)) (y : cycles K w T p (t + p)),
        y.1 = cross K a x.1 → (φ T a ha).N 0 t (z (T.erase a) x) = z T y := by
  obtain ⟨a, ha, rfl, hp⟩ : ∃ a : ℕ → ℤ, (∀ j, a j + 1 = a (j + 1)) ∧ a 0 = t ∧ t + p = a p :=
    ⟨fun i => t + i, fun i => by push_cast; ring, by simp, rfl⟩
  rw [hp]
  have hcyc (T) (x : (L T).P p (a p)) :
      x ∈ (L T).cycles a p ↔ (e T p (a p) x).1 ∈ cycles K w T p (a p) := by
    refine Iff.trans ?_ (and_iff_right (e T p (a p) x).2).symm
    cases p with
    | zero => exact iff_of_true trivial (diff_eq_zero_of_mem_chains (e T 0 _ x).2)
    | succ i =>
      refine Iff.trans ?_ (Eq.congr_left (he T i (a (i + 1)) x))
      exact (e T i _).map_eq_zero_iff.symm.trans Subtype.ext_iff
  choose z hz hiter hz' using fun T => (L T).exists_cyclesToEigenspace ha p (congrFun (hμ T) (a p))
  let ψ (T) : cycles K w T p (a p) →ₗ[K] (L T).cycles a p :=
    ((e T p (a p)).symm.toLinearMap ∘ₗ Submodule.inclusion inf_le_left).codRestrict _ fun x =>
      (hcyc T _).2 (((e T p (a p)).apply_symm_apply ⟨x.1, x.2.1⟩).symm ▸ x.2)
  have hψ (T) (x : cycles K w T p (a p)) : (e T p (a p) (ψ T x).1).1 = x.1 :=
    congrArg Subtype.val ((e T p (a p)).apply_symm_apply ⟨x.1, x.2.1⟩)
  refine ⟨fun T => z T ∘ₗ ψ T, fun T => (hz T).comp fun y => ?_, fun T x => ?_,
    fun T b hb x y h => ?_⟩
  · exact ⟨⟨_, (hcyc T y).1 y.2⟩, Subtype.ext ((e T p (a p)).injective (Subtype.ext (hψ T _)))⟩
  · refine (hz' T (ψ T x)).trans (LinearMap.mem_range.trans (Iff.trans ?_ Submodule.mem_map.symm))
    constructor
    · rintro ⟨u, hu⟩
      have h1 := he T p (a p) u
      rw [hu, hψ] at h1
      exact ⟨(e T (p + 1) (a p) u).1, (e T (p + 1) (a p) u).2, h1.symm⟩
    · rintro ⟨v, hv, h⟩
      refine ⟨(e T (p + 1) (a p)).symm ⟨v, hv⟩, (e T p (a p)).injective (Subtype.ext ?_)⟩
      rw [he, LinearEquiv.apply_symm_apply, hψ, h]
  · have h1 := map_mem_maxGenEigenspace _ ((φ T b hb).op 0 (a 0)) (z (T.erase b) (ψ _ x)).2
    refine congrArg Subtype.val ((L T).eq_of_iter_eq ha p (congrFun (hμ T) (a p)) (x := ⟨_, h1⟩) ?_)
    refine ((φ T b hb).iter ha p _).trans ((congrArg _ (hiter _ _)).trans ?_)
    refine ((φ T b hb).proj p (a p) _).trans (Eq.trans (congrArg _ ?_) (hiter T _).symm)
    refine (e T p (a p)).injective (Subtype.ext ?_)
    rw [hφ, hψ, hψ, h]

end Edge

end StatementNotions.WebsterWilliamson
