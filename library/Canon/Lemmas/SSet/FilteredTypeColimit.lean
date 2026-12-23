import Canon.Lemmas.SSet.CommaNerveCat
import Mathlib.CategoryTheory.Types.Basic

/-!
# Colimits of types over simplicial sets in which finite diagrams are null homotopic

Let `K` be a simplicial set with a small set of vertices in which every finite diagram is null
homotopic, as in a filtered quasi-category, and let `α` be a universal compatible family on a
diagram `p` of types indexed by `K`.  Then every element of the colimit comes from some `p k`,
and two elements of the `p k` with one image have one image along edges to a common vertex.  So
every map from a finite type to the colimit factors through some `p k`, and two factorisations
through one `p k` become equal along an edge out of `k`.

## Main results

* `SSet.FilteredTypeColimit.exists_factor`, `SSet.FilteredTypeColimit.exists_edge_eq`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  InfinityCat

namespace SSet.FilteredTypeColimit

variable {K : SSet.{u + 1}} [Small.{u} (K _⦋0⦌)]
  (hK : ∀ (S : SSet.{u + 1}) [S.Finite] (s : S ⟶ K),
    ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
  (p : K ⟶ nerve (Type u))

/-- The image of an element along an edge. -/
noncomputable abbrev push {k l : K _⦋0⦌} (e : Edge k l) (y : nerveEquiv (p.app _ k)) :
    nerveEquiv (p.app _ l) :=
  nerve.homEquiv (e.map p) y

include hK in
omit [Small.{u} (K _⦋0⦌)] in
/-- Two elements have one image at a common vertex if they are related by the edges. -/
theorem exists_push_eq {s t : Σ k : K _⦋0⦌, nerveEquiv (p.app _ k)}
    (h : Relation.EqvGen (fun s t => ∃ e : Edge s.1 t.1, push p e s.2 = t.2) s t) :
    ∃ (m : K _⦋0⦌) (e : Edge s.1 m) (e' : Edge t.1 m), push p e s.2 = push p e' t.2 := by
  induction h with
  | rel s t h =>
    obtain ⟨e, he⟩ := h
    refine ⟨t.1, e, Edge.id t.1, he.trans ?_⟩
    exact ((congrArg (fun f => f t.2) ((congrArg nerve.homEquiv (Edge.map_id t.1 p)).trans
      (nerve.homEquiv_id _))).trans rfl).symm
  | refl s => exact ⟨s.1, Edge.id s.1, Edge.id s.1, rfl⟩
  | symm s t _ ih =>
    obtain ⟨m, e, e', h⟩ := ih
    exact ⟨m, e', e, h.symm⟩
  | trans r s t _ _ ih₁ ih₂ =>
    obtain ⟨m, e₁, e₂, h₁⟩ := ih₁
    obtain ⟨m', e₃, e₄, h₂⟩ := ih₂
    let E : Fin 4 → K _⦋1⦌ := ![e₁.edge, e₂.edge, e₃.edge, e₄.edge]
    let R : K.Subcomplex := ⨆ i : Fin 4, Subcomplex.range (yonedaEquiv.symm (E i))
    have : SSet.Finite (R : SSet.{u + 1}) := (finite_iSup_iff _).2 fun _ => inferInstance
    obtain ⟨v, H, h₀, h₁'⟩ := hK R R.ι
    have hmem : ∀ i, E i ∈ R.obj (op ⦋1⦌) := fun i =>
      le_iSup (fun i => Subcomplex.range (yonedaEquiv.symm (E i))) i _
        ⟨stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv_symm_app_id _⟩
    have hv : ∀ {k l : K _⦋0⦌} (e : Edge k l), e.edge ∈ R.obj (op ⦋1⦌) →
        k ∈ R.obj (op ⦋0⦌) ∧ l ∈ R.obj (op ⦋0⦌) := fun {k l} e he => by
      have h₀ : K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge ∈ R.obj (op ⦋0⦌) := R.map _ he
      have h₁ : K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge ∈ R.obj (op ⦋0⦌) := R.map _ he
      rw [show K.map (SimplexCategory.δ (0 : Fin 2)).op e.edge = l from e.tgt_eq] at h₀
      rw [show K.map (SimplexCategory.δ (1 : Fin 2)).op e.edge = k from e.src_eq] at h₁
      exact ⟨h₁, h₀⟩
    let ζ (k : K _⦋0⦌) (hk : k ∈ R.obj (op ⦋0⦌)) : Edge k v :=
      CommaNerveCat.toVertex H h₀ h₁' ⟨k, hk⟩
    have key : ∀ {k l : K _⦋0⦌} (e : Edge k l) (he : e.edge ∈ R.obj (op ⦋1⦌)) (y),
        push p (ζ l (hv e he).2) (push p e y) = push p (ζ k (hv e he).1) y := fun e he y =>
      ConcreteCategory.congr_hom (CommaNerveCat.comp_toVertex.{u, u + 1} p H h₀ h₁'
        (r := ⟨_, (hv e he).1⟩) (r' := ⟨_, (hv e he).2⟩)
        (Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))) y
    refine ⟨v, ζ r.1 (hv e₁ (hmem 0)).1, ζ t.1 (hv e₄ (hmem 3)).1, ?_⟩
    rw [← key e₁ (hmem 0), ← key e₄ (hmem 3), h₁, key e₂ (hmem 1), ← h₂, key e₃ (hmem 2)]

variable {a : Type u} (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
  (hu : ∀ (b : Type u) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
    (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
      ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k)

include hu in
omit [Small.{u} (K _⦋0⦌)] in
/-- Every element of the colimit comes from some vertex. -/
theorem exists_eq (z : a) : ∃ k y, α k y = z := by
  by_contra hz
  obtain ⟨f, -, hf⟩ := hu (ULift.{u} Prop) (fun k => ↾fun _ => ULift.up True)
    fun e => ConcreteCategory.hom_ext _ _ fun _ => rfl
  let f₁ : a ⟶ ULift.{u} Prop := ↾fun _ => ULift.up True
  let f₂ : a ⟶ ULift.{u} Prop := ↾fun w => ULift.up (∃ k y, α k y = w)
  have h1 := hf f₁ fun k => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have h2 : f₂ = f := hf f₂ fun k => by
    ext y
    exact iff_of_true ⟨k, y, rfl⟩ trivial
  have h := ConcreteCategory.congr_hom (h2.trans h1.symm) z
  exact hz (of_eq_true (congrArg ULift.down h))

include hu in
/-- Two elements with one image in the colimit are related by the edges. -/
theorem eqvGen_of_eq {s t : Σ k : K _⦋0⦌, nerveEquiv (p.app _ k)}
    (h : α s.1 s.2 = α t.1 t.2) :
    Relation.EqvGen (fun s t => ∃ e : Edge s.1 t.1, push p e s.2 = t.2) s t := by
  let r := fun s t : Σ k : K _⦋0⦌, nerveEquiv (p.app _ k) => ∃ e : Edge s.1 t.1, push p e s.2 = t.2
  have : Small.{u} (Quot r) := small_of_surjective Quot.mk_surjective
  obtain ⟨f, hf, -⟩ := hu (Shrink.{u} (Quot r))
    (fun k => ↾fun y => equivShrink _ (Quot.mk r ⟨k, y⟩))
    fun {k k'} e => ConcreteCategory.hom_ext _ _ fun y =>
      congrArg (equivShrink _) (Quot.sound ⟨e, rfl⟩).symm
  have hs := ConcreteCategory.congr_hom (hf s.1) s.2
  have ht := ConcreteCategory.congr_hom (hf t.1) t.2
  exact Quot.eqvGen_exact ((equivShrink (Quot r)).injective
    (hs.symm.trans ((congrArg (fun z => f z) h).trans ht)))

include hK hu in
omit [Small.{u} (K _⦋0⦌)] in
/-- A map from a finite type to the colimit factors through the value at some vertex. -/
theorem exists_factor {A : Type u} [Finite A]
    (hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k)
    (f : A ⟶ a) : ∃ (k : K _⦋0⦌) (g : A ⟶ nerveEquiv (p.app _ k)), g ≫ α k = f := by
  choose k y hy using fun z => exists_eq p α hu (f z)
  let R : K.Subcomplex := ⨆ z : A, Subcomplex.range (const (k z) : Δ[0] ⟶ K)
  have : SSet.Finite (R : SSet.{u + 1}) := (finite_iSup_iff _).2 fun _ => inferInstance
  obtain ⟨v, H, h₀, h₁⟩ := hK R R.ι
  have hmem : ∀ z, k z ∈ R.obj (op ⦋0⦌) := fun z =>
    le_iSup (fun z => Subcomplex.range (const (k z) : Δ[0] ⟶ K)) z _
      ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
  refine ⟨v, ↾fun z => push p (CommaNerveCat.toVertex H h₀ h₁ ⟨k z, hmem z⟩) (y z),
    ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  exact (ConcreteCategory.congr_hom (hα (CommaNerveCat.toVertex H h₀ h₁ ⟨k z, hmem z⟩))
    (y z)).trans (hy z)

include hK hu in
/-- Two maps from a finite type to the value at a vertex with one composite to the colimit
become equal along an edge out of the vertex. -/
theorem exists_edge_eq {A : Type u} [Finite A] (k : K _⦋0⦌)
    (g g' : A ⟶ nerveEquiv (p.app _ k)) (h : g ≫ α k = g' ≫ α k) :
    ∃ (k' : K _⦋0⦌) (e : Edge k k'),
      g ≫ nerve.homEquiv (e.map p) = g' ≫ nerve.homEquiv (e.map p) := by
  choose m e e' he using fun z : A => exists_push_eq hK p (eqvGen_of_eq p α hu
    (s := ⟨k, g z⟩) (t := ⟨k, g' z⟩) (ConcreteCategory.congr_hom h z))
  let R : K.Subcomplex := ⨆ o : Option (A × Bool), o.elim
    (Subcomplex.range (const k : Δ[0] ⟶ K))
    fun z => Subcomplex.range (yonedaEquiv.symm (cond z.2 (e z.1).edge (e' z.1).edge))
  have : SSet.Finite (R : SSet.{u + 1}) := (finite_iSup_iff _).2 (by
    rintro (_ | z) <;> dsimp only [Option.elim] <;> infer_instance)
  obtain ⟨v, H, h₀, h₁⟩ := hK R R.ι
  have hk : k ∈ R.obj (op ⦋0⦌) :=
    le_iSup (fun o : Option (A × Bool) => o.elim (Subcomplex.range (const k : Δ[0] ⟶ K))
      fun z => Subcomplex.range (yonedaEquiv.symm (cond z.2 (e z.1).edge (e' z.1).edge))) none _
      ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
  have hmem : ∀ z : A × Bool, cond z.2 (e z.1).edge (e' z.1).edge ∈ R.obj (op ⦋1⦌) := fun z =>
    le_iSup (fun o : Option (A × Bool) => o.elim (Subcomplex.range (const k : Δ[0] ⟶ K))
      fun z => Subcomplex.range (yonedaEquiv.symm (cond z.2 (e z.1).edge (e' z.1).edge))) (some z) _
      ⟨stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv_symm_app_id _⟩
  refine ⟨v, CommaNerveCat.toVertex H h₀ h₁ ⟨k, hk⟩, ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  have hm : m z ∈ R.obj (op ⦋0⦌) := by
    have h' : K.map (SimplexCategory.δ (0 : Fin 2)).op (e z).edge ∈ R.obj (op ⦋0⦌) :=
      R.map _ (hmem (z, true))
    rwa [show K.map (SimplexCategory.δ (0 : Fin 2)).op (e z).edge = m z from (e z).tgt_eq] at h'
  have key : ∀ (c : Edge k (m z)) (hc : c.edge ∈ R.obj (op ⦋1⦌)) (y),
      push p (CommaNerveCat.toVertex H h₀ h₁ ⟨k, hk⟩) y =
        push p (CommaNerveCat.toVertex H h₀ h₁ ⟨m z, hm⟩) (push p c y) := fun c hc y =>
    (ConcreteCategory.congr_hom (CommaNerveCat.comp_toVertex.{u, u + 1} p H h₀ h₁
      (r := ⟨k, hk⟩) (r' := ⟨m z, hm⟩)
      (Edge.mk ⟨c.edge, hc⟩ (Subtype.ext c.src_eq) (Subtype.ext c.tgt_eq))) y).symm
  exact (key (e z) (hmem (z, true)) (g z)).trans ((congrArg _ (he z)).trans
    (key (e' z) (hmem (z, false)) (g' z)).symm)

end SSet.FilteredTypeColimit
