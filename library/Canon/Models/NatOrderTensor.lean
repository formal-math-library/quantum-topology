import Canon.Models.NatGammaTensor
import Canon.QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Canon.Lemmas.SSet.NerveCocartesianLift

/-!
# The ordered natural numbers under addition as a symmetric monoidal ∞-category

The natural numbers with their order and with addition form a symmetric monoidal category that is
not discrete. Its category of operators has the finite families of natural numbers as objects; a
morphism from `(a₁, …, aₘ)` to `(b₁, …, bₙ)` is a pointed map `f : ⟨m⟩ → ⟨n⟩` such that the sum of
the `aᵢ` with `f i = j` is at most `bⱼ`, for every `j`. The nerve of this category, over the nerve
of the finite pointed sets, is a symmetric monoidal ∞-category
(`NatOrderTensor.isSymmetricMonoidal_leProj`), and one of its edges is coCartesian exactly when all
these inequalities are equalities (`NatOrderTensor.isCocartesianEdge_leEdge_iff`). So it has edges
that are not coCartesian, unlike the discrete model `NatGammaTensor.natProj`.
-/

open CategoryTheory SSet Simplicial Opposite

namespace NatOrderTensor

open NatGammaTensor (push push_id push_comp)

open QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra.NerveTools

open QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra
  (innerFibrations_down_comp isDiscreteRelativeLimit_down_comp)

/-- The sums of a family of natural numbers over the fibres of a pointed map grow with the
family. -/
theorem push_mono {X Y : FinPointed} (f : X ⟶ Y) {a a' : Fin X → ℕ} (h : a ≤ a') :
    push f a ≤ push f a' := fun j =>
  Finset.sum_le_sum fun i _ => by
    split_ifs
    · exact h i
    · exact le_rfl

/-- The sum over the fibre of the projection `ρʲ : ⟨n⟩ → ⟨1⟩` is the `j`-th member. -/
theorem push_proj_apply {n : ℕ} (j : Fin n) (a : Fin n → ℕ) (k : Fin 1) :
    push (FinPointed.proj n j) a k = a j := by
  change ∑ l : Fin n, (if (if l = j then some (0 : Fin 1) else none) = some k then a l else 0) =
    a j
  simp [Subsingleton.elim (0 : Fin 1) k]

/-- A finite family of natural numbers, an object of the category of operators of the ordered
natural numbers under addition. -/
structure Family where
  /-- The number of members. -/
  card : FinPointed
  /-- The members. -/
  val : Fin card → ℕ

/-- A morphism of families is a pointed map of the index sets such that the sum of the members
over each fibre is at most the member of the target family. -/
instance : Category Family where
  Hom x y := {f : x.card ⟶ y.card // push f x.val ≤ y.val}
  id _ := ⟨𝟙 _, (push_id _ _).le⟩
  comp f g := ⟨f.1 ≫ g.1, (push_comp f.1 g.1 _).le.trans ((push_mono g.1 f.2).trans g.2)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor to the finite pointed sets that keeps the index sets. -/
abbrev forget : Family ⥤ FinPointed where
  obj x := x.card
  map f := f.1

/-- The nerve of the category of families. -/
abbrev leTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve Family)

/-- The map from the nerve of the category of families to the nerve of the finite pointed
sets. -/
abbrev leProj : leTotal ⟶ finPointedNerve.{0} := uliftFunctor.{0}.map (nerveMap forget)

/-- The vertex of a family. -/
abbrev leVertex (x : Family) : leTotal _⦋0⦌ := ULift.up (ComposableArrows.mk₀ x)

/-- The edge of a morphism of families. -/
abbrev leEdge {x y : Family} (f : x ⟶ y) : leTotal _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

/-- The family with the one member `a`. -/
def single (a : ℕ) : Family := ⟨FinPointed.of 1, fun _ => a⟩

/-- The empty family. -/
def empty : Family := ⟨FinPointed.of 0, Fin.elim0⟩

/-- The morphism from the empty family to the family with one member `a`, over the active map
`⟨0⟩ → ⟨1⟩`: the empty sum is at most `a`. -/
def fromEmpty (a : ℕ) : empty ⟶ single a :=
  ⟨FinPointed.fold 0, fun _ => (Fin.sum_univ_zero _).le.trans (Nat.zero_le a)⟩

/-- The edge of a morphism of families lies over the edge of its pointed map. -/
theorem leProj_leEdge {x y : Family} (f : x ⟶ y) :
    leProj.app _ (leEdge f) = ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (nerveMap_app_mk₁ forget f)

/-- An edge of the nerve of families is coCartesian over the nerve of the finite pointed sets
exactly when the target family consists of the sums of the source family over the fibres. -/
theorem isCocartesianEdge_leEdge_iff {x y : Family} (f : x ⟶ y) :
    IsCocartesianEdge leProj (leEdge f) ↔ y.val = push f.1 x.val := by
  constructor
  · intro hc
    obtain ⟨h, -, hh⟩ := exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap forget f hc
      (z := ⟨y.card, push f.1 x.val⟩) ⟨f.1, le_rfl⟩ (𝟙 _) (Category.comp_id _)
    have h1 : push h.1 y.val ≤ push f.1 x.val := h.2
    have h2 : h.1 = 𝟙 _ := hh
    rw [h2, push_id] at h1
    exact le_antisymm h1 f.2
  · intro hy
    refine isCocartesianEdge_uliftFunctor_nerveMap forget f fun z g w hw => ?_
    have hw' : f.1 ≫ w = g.1 := hw
    refine ⟨⟨w, ?_⟩, ⟨rfl, Subtype.ext hw'⟩, fun h hh => Subtype.ext hh.1⟩
    rw [hy, ← push_comp, hw']
    exact g.2

/-- An edge of the nerve of families over the edge of a pointed map `g : ⟨m⟩ → ⟨n⟩` is the edge
of a morphism over `g` from a family with `m` members to a family with `n` members. -/
theorem exists_leEdge_eq {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n) (e : leTotal _⦋1⦌)
    (he : leProj.app _ e = finStarEdge g) :
    ∃ (a : Fin m → ℕ) (b : Fin n → ℕ)
      (f : (⟨FinPointed.of m, a⟩ : Family) ⟶ ⟨FinPointed.of n, b⟩), f.1 = g ∧ e = leEdge f := by
  obtain ⟨e⟩ := e
  obtain ⟨⟨X, a⟩, ⟨Y, b⟩, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have he' := (leProj_leEdge φ).symm.trans he
  have hX : X = FinPointed.of m :=
    congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 0 : ℕ)) he'
  have hY : Y = FinPointed.of n :=
    congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 1 : ℕ)) he'
  subst hX hY
  exact ⟨a, b, φ, arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom)
    he'), rfl⟩

/-- A family with one member is the family of the sum of its members. -/
theorem eq_single (x : Family) (h : x.card = FinPointed.of 1) : x = single (∑ i, x.val i) := by
  obtain ⟨X, a⟩ := x
  change X = (1 : ℕ) at h
  subst h
  exact congrArg (Family.mk _) (funext fun i => by
    fin_cases i
    exact (Fin.sum_univ_one (a : Fin 1 → ℕ)).symm)

/-- The map to the nerve of the finite pointed sets is the map of nerves of the forgetful
functor, read through the lifts of universe. -/
theorem leProj_eq : leProj = down (nerve Family) ≫ (nerveMap forget ≫ up (nerve FinPointed)) := by
  ext k x
  rfl

/-- Every edge of the nerve of the finite pointed sets that starts at the image of a vertex has
a coCartesian lift that starts at this vertex: the target family consists of the sums over the
fibres. -/
theorem exists_isCocartesianEdge_leProj (x : leTotal _⦋0⦌) (g : finPointedNerve.{0} _⦋1⦌)
    (hg : finPointedNerve.{0}.δ 1 g = leProj.app _ x) :
    ∃ f : leTotal _⦋1⦌, leTotal.δ 1 f = x ∧ leProj.app _ f = g ∧ IsCocartesianEdge leProj f := by
  obtain ⟨x⟩ := x
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨g⟩ := g
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
  have hb : b = a.card := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hg
  subst hb
  exact ⟨leEdge (⟨φ, le_rfl⟩ : a ⟶ ⟨c, push φ a.val⟩), ULift.ext _ _ (ComposableArrows.ext₀ rfl),
    leProj_leEdge _, (isCocartesianEdge_leEdge_iff _).2 rfl⟩

/-- Morphisms from a family to its members over the projections `ρⁱ`, the targets being the
members themselves, form a relative product cone over the finite pointed sets. -/
theorem isRelProd_forget {n : ℕ} (v : Fin n → ℕ) {w : Fin n → Fin 1 → ℕ}
    (f : ∀ i, (⟨FinPointed.of n, v⟩ : Family) ⟶ ⟨FinPointed.of 1, w i⟩)
    (hf : ∀ i, (f i).1 = FinPointed.proj n i) (hw : ∀ i, w i = push (f i).1 v) :
    IsRelProd forget f := by
  intro y β g hg
  have hv : push β y.val ≤ v := by
    intro (j : Fin n)
    have e1 : push (g j).1 y.val ≤ w j := (g j).2
    have hgj : (g j).1 = β ≫ FinPointed.proj n j := by rw [← hf j]; exact hg j
    rw [hgj, push_comp (Y := FinPointed.of n)] at e1
    have e2 := e1 0
    rw [hw j, hf j, push_proj_apply, push_proj_apply] at e2
    exact e2
  exact ⟨⟨β, hv⟩, ⟨rfl, fun i => Subtype.ext (hg i).symm⟩, fun h hh => Subtype.ext hh.1⟩

/-- The coCartesian lifts of the projections `ρⁱ` that start at a vertex over `⟨n⟩` form a limit
cone relative to the nerve of the finite pointed sets. -/
theorem isDiscreteRelativeLimit_leProj (n : ℕ) (x : leTotal _⦋0⦌) (e : Fin n → leTotal _⦋1⦌)
    (hx : leProj.app _ x = finStarVertex n)
    (he : ∀ i, leTotal.δ 1 (e i) = x ∧ leProj.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
      IsCocartesianEdge leProj (e i)) :
    IsDiscreteRelativeLimit leProj x e := by
  obtain ⟨x⟩ := x
  obtain ⟨⟨X, v⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hX : X = n := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => (z.down.obj 0 : ℕ)) hx
  subst hX
  have key : ∀ i, ∃ (w : Fin 1 → ℕ) (f : (⟨FinPointed.of X, v⟩ : Family) ⟶ ⟨FinPointed.of 1, w⟩),
      f.1 = FinPointed.proj X i ∧ w = push f.1 v ∧ e i = leEdge f := by
    intro i
    obtain ⟨h1, h2, h3⟩ := he i
    obtain ⟨a, b, f, hf, hef⟩ := exists_leEdge_eq _ _ h2
    rw [hef] at h1 h3
    have ha : (⟨FinPointed.of X, a⟩ : Family) = ⟨FinPointed.of X, v⟩ :=
      congrArg (fun z : leTotal _⦋0⦌ => z.down.obj 0) h1
    obtain rfl : a = v := eq_of_heq (Family.mk.inj ha).2
    exact ⟨b, f, hf, (isCocartesianEdge_leEdge_iff f).1 h3, hef⟩
  choose w f hf hw he' using key
  obtain rfl : e = fun i => leEdge (f i) := funext he'
  rw [leProj_eq]
  exact isDiscreteRelativeLimit_down_comp
    (isDiscreteRelativeLimit_nerve forget f (isRelProd_forget v f hf hw))

/-- The morphism from a family to its `i`-th member over the projection `ρⁱ`. -/
def toMember {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (⟨FinPointed.of n, a⟩ : Family) ⟶ single (a i) :=
  ⟨FinPointed.proj n i, fun k => (push_proj_apply i a k).le⟩

/-- Vertices `c₁, …, cₙ` over `⟨1⟩` are the targets of coCartesian lifts of the projections `ρⁱ`
that start at one vertex over `⟨n⟩`. -/
theorem exists_isCocartesianEdge_proj (n : ℕ) (c : Fin n → leTotal _⦋0⦌)
    (hc : ∀ i, leProj.app _ (c i) = finStarVertex 1) :
    ∃ (x : leTotal _⦋0⦌) (e : Fin n → leTotal _⦋1⦌), leProj.app _ x = finStarVertex n ∧
      ∀ i, leTotal.δ 1 (e i) = x ∧ leTotal.δ 0 (e i) = c i ∧
        leProj.app _ (e i) = finStarEdge (FinPointed.proj n i) ∧
          IsCocartesianEdge leProj (e i) := by
  let a : Fin n → ℕ := fun i => ∑ k, ((c i).down.obj 0).val k
  refine ⟨leVertex ⟨FinPointed.of n, a⟩, fun i => leEdge (toMember a i), rfl, fun i =>
    ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl), ?_, leProj_leEdge (toMember a i),
      (isCocartesianEdge_leEdge_iff _).2 (funext fun k => (push_proj_apply i a k).symm)⟩⟩
  have h1 : (c i).down.obj 0 = single (a i) :=
    eq_single _ (congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i))
  exact ULift.ext _ _ (ComposableArrows.ext₀ h1.symm)

/-- The nerve of the category of operators of the ordered natural numbers under addition is a
symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_leProj : IsSymmetricMonoidalInfinityCategory leProj := by
  have hi : innerFibrations leProj := by
    rw [leProj_eq]
    exact innerFibrations_down_comp (innerFibrations_nerveMap _)
  exact ⟨⟨hi, exists_isCocartesianEdge_leProj⟩, hi,
    fun x g _ hx => exists_isCocartesianEdge_leProj x g hx, isDiscreteRelativeLimit_leProj,
    exists_isCocartesianEdge_proj⟩

end NatOrderTensor
