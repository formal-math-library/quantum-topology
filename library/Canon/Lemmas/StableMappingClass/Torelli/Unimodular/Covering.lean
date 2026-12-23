/-
A connected graph covering the unimodular graph with closed small triangles is injective.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Potential
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.RankTwo
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation

/-!
# Coverings of the unimodular graph

Let a connected graph `X` map to a lattice so that an edge at the image of a vertex lifts to
exactly one edge there, and so that paths over two sides of a small triangle close up.  The fibres
and the liftings of edges form a transport of permutations of one fibre; its potential labels the
vertices compatibly with the edges, so the map is injective.

## Main results

* `StableMappingClass.Unimodular.HasPotentials.injective_of_covering`
-/

namespace StableMappingClass.Unimodular

universe u

/-- Every transport with values in a group is the coboundary of a function. -/
def HasPotentials {V : Type*} [AddCommGroup V] (ω : LinearMap.BilinForm ℤ V) : Prop :=
  ∀ (G : Type u) [Group G] (τ : V → V → G), IsTransport ω τ →
    ∃ f : V → G, ∀ x y, Adj ω x y → τ x y = (f x)⁻¹ * f y

variable {V : Type*} [AddCommGroup V] {ω : LinearMap.BilinForm ℤ V}

/-- A lattice with two orthogonal hyperbolic planes has potentials. -/
theorem hasPotentials_of_planePair (h : IsLattice ω) {a₁ b₁ a₂ b₂ : V}
    (hpl : IsPlanePair ω a₁ b₁ a₂ b₂) : HasPotentials.{u} ω :=
  fun _ _ _ hτ => hτ.exists_potential_of_planePair h hpl

/-- A hyperbolic plane has potentials. -/
theorem hasPotentials_of_plane (h : IsLattice ω) {a b : V} (hpl : IsPlane ω a b) :
    HasPotentials.{u} ω :=
  fun _ _ _ hτ => hτ.exists_potential_of_plane h hpl

/-- **Coverings are injective.**  If every edge at the image of a vertex has exactly one lift
there and two lifted sides of a small triangle close up, a connected graph maps injectively. -/
theorem HasPotentials.injective_of_covering (hω : HasPotentials.{u} ω) (h : IsLattice ω)
    {X : Type u} (p : X → V) (R : X → X → Prop) (symm : ∀ x y, R x y → R y x)
    (edge : ∀ x y, R x y → Adj ω (p x) (p y))
    (lift : ∀ x w, Adj ω (p x) w → ∃! y, R x y ∧ p y = w)
    (close : ∀ x y z, R x y → R y z → IsSmallTriangle ω (p x) (p y) (p z) → R x z)
    (connected : ∀ x y, Relation.ReflTransGen R x y) : Function.Injective p := by
  classical
  intro x₀ x₁ hx
  let F := { x : X // p x = p x₀ }
  have closed : ∀ {v w}, Adj ω v w → v ∈ Set.range p → w ∈ Set.range p := by
    rintro v w hvw ⟨x, rfl⟩
    obtain ⟨y, hy, -⟩ := lift x w hvw
    exact ⟨y, hy.2⟩
  -- the lift of an edge between two fibres
  have atPt : ∀ {v w : V}, Adj ω w v → ∀ x : { x : X // p x = w }, Adj ω (p x.1) v :=
    fun hwv x => x.2.symm ▸ hwv
  let down : ∀ {v w : V}, Adj ω w v → { x : X // p x = w } → { x : X // p x = v } :=
    fun {v w} hwv x => ⟨(lift x.1 v (atPt hwv x)).exists.choose,
      (lift x.1 v (atPt hwv x)).exists.choose_spec.2⟩
  have down_R : ∀ {v w : V} (hwv : Adj ω w v) (x : { x : X // p x = w }),
      R x.1 (down hwv x).1 := fun {v w} hwv x =>
    (lift x.1 v (atPt hwv x)).exists.choose_spec.1
  have down_unique : ∀ {v w : V} (hwv : Adj ω w v) (x : { x : X // p x = w })
      (y : { x : X // p x = v }), R x.1 y.1 → y = down hwv x := fun {v w} hwv x y hxy =>
    Subtype.ext ((lift x.1 v (atPt hwv x)).unique ⟨hxy, y.2⟩
      ⟨down_R hwv x, (down hwv x).2⟩)
  let edgeEquiv : ∀ {v w : V}, Adj ω w v → { x : X // p x = w } ≃ { x : X // p x = v } :=
    fun {v w} hwv =>
      { toFun := down hwv
        invFun := down (h.adj_symm hwv)
        left_inv := fun x =>
          (down_unique (h.adj_symm hwv) (down hwv x) x (symm _ _ (down_R hwv x))).symm
        right_inv := fun y =>
          (down_unique hwv (down (h.adj_symm hwv) y) y
            (symm _ _ (down_R (h.adj_symm hwv) y))).symm }
  have fibre : ∀ x, Relation.ReflTransGen R x₀ x → Nonempty (F ≃ { y : X // p y = p x }) := by
    intro x hxx
    induction hxx with
    | refl => exact ⟨Equiv.refl _⟩
    | tail _ hyz ih => exact ih.map fun e => e.trans (edgeEquiv (edge _ _ hyz))
  have fibre' : ∀ v : Set.range p, Nonempty (F ≃ { y : X // p y = v }) := fun v => by
    obtain ⟨x, hx⟩ := v.2
    rw [← hx]
    exact fibre x (connected x₀ x)
  let φ := fun v => Classical.choice (fibre' v)
  let τ : V → V → Equiv.Perm F := fun v w =>
    if hvw : v ∈ Set.range p ∧ w ∈ Set.range p ∧ Adj ω w v then
      ((φ ⟨w, hvw.2.1⟩).trans (edgeEquiv hvw.2.2)).trans (φ ⟨v, hvw.1⟩).symm
    else 1
  have hτ : IsTransport ω τ := by
    refine ⟨fun v w hvw => ?_, fun v w z htri => ?_⟩
    · by_cases hv : v ∈ Set.range p
      · have hw := closed hvw hv
        refine Equiv.ext fun t => ?_
        simp only [τ, dif_pos (⟨hw, hv, hvw⟩ : _ ∧ _ ∧ _),
          dif_pos (⟨hv, hw, h.adj_symm hvw⟩ : _ ∧ _ ∧ _)]
        rfl
      · have hw : w ∉ Set.range p := fun hw => hv (closed (h.adj_symm hvw) hw)
        simp only [τ]
        rw [dif_neg fun a => hw a.1, dif_neg fun a => hv a.1, inv_one]
    · obtain ⟨hvw, hwz, hvz, -⟩ := id htri
      by_cases hv : v ∈ Set.range p
      · have hw := closed hvw hv
        have hz := closed hwz hw
        refine Equiv.ext fun t => ?_
        simp only [τ, dif_pos (⟨hv, hw, h.adj_symm hvw⟩ : _ ∧ _ ∧ _),
          dif_pos (⟨hw, hz, h.adj_symm hwz⟩ : _ ∧ _ ∧ _),
          dif_pos (⟨hv, hz, h.adj_symm hvz⟩ : _ ∧ _ ∧ _),
          Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
        congr 1
        refine down_unique (h.adj_symm hvz) _ _ (symm _ _ ?_)
        refine close _ _ _ (symm _ _ (down_R (h.adj_symm hvw) _))
          (symm _ _ (down_R (h.adj_symm hwz) _)) ?_
        show IsSmallTriangle ω (p (down (h.adj_symm hvw) _).1) (p (down (h.adj_symm hwz) _).1) (p _)
        rw [(down (h.adj_symm hvw) _).2, (down (h.adj_symm hwz) _).2, ((φ ⟨z, hz⟩) t).2]
        exact htri
      · have hw : w ∉ Set.range p := fun hw => hv (closed (h.adj_symm hvw) hw)
        simp only [τ]
        rw [dif_neg fun a => hv a.1, dif_neg fun a => hw a.1, dif_neg fun a => hv a.1, one_mul]
  obtain ⟨f, hf⟩ := hω (Equiv.Perm F) τ hτ
  let lab : X → F := fun x => f (p x) ((φ ⟨p x, Set.mem_range_self x⟩).symm ⟨x, rfl⟩)
  have lab_edge : ∀ x y, R x y → lab x = lab y := by
    intro x y hxy
    have e := edge x y hxy
    have he := hf (p x) (p y) e
    simp only [τ, dif_pos (⟨Set.mem_range_self x, Set.mem_range_self y, h.adj_symm e⟩ :
      p x ∈ Set.range p ∧ p y ∈ Set.range p ∧ Adj ω (p y) (p x))] at he
    have := congrArg (fun σ : Equiv.Perm F =>
      f (p x) (σ ((φ ⟨p y, Set.mem_range_self y⟩).symm ⟨y, rfl⟩))) he
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [show edgeEquiv (h.adj_symm e) ⟨y, rfl⟩ = ⟨x, rfl⟩ from
      (down_unique (h.adj_symm e) ⟨y, rfl⟩ ⟨x, rfl⟩ (symm _ _ hxy)).symm] at this
    exact this
  have lab_const : ∀ z, Relation.ReflTransGen R x₀ z → lab x₀ = lab z := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hyz ih => exact ih.trans (lab_edge _ _ hyz)
  have hlab := lab_const x₁ (connected x₀ x₁)
  have eqv : ∀ (v : Set.range p) (y : X) (hy : p y = v),
      lab y = f v ((φ v).symm ⟨y, hy⟩) := by
    rintro ⟨v, hv⟩ y (hy : p y = v)
    subst hy
    rfl
  rw [eqv ⟨p x₀, Set.mem_range_self x₀⟩ x₀ rfl,
    eqv ⟨p x₀, Set.mem_range_self x₀⟩ x₁ hx.symm] at hlab
  exact congrArg Subtype.val ((φ _).symm.injective ((f _).injective hlab))

end StableMappingClass.Unimodular
