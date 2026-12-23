import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The coherent nerve of a category enriched in Kan complexes is a quasicategory

An inner horn in the coherent nerve gives the values on all path spaces except the one between
the two extreme vertices, and there on an open box in the cube of paths: the chains of paths
avoiding some vertex other than the missing one and the chains through some inner vertex. The
open box is a retract of a union of products with an end of the interval, so its inclusion extends
maps into Kan complexes.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra

universe v u w

namespace CategoryTheory.SimplicialNerve.HornFilling

open SimplicialThickening

/-- A vertex of the thickened simplex. -/
abbrev pt {n : ℕ} (x : Fin (n + 1)) : SimplicialThickening (ULift.{v} (Fin (n + 1))) := ⟨⟨x⟩⟩

variable {n : ℕ} {x y z : Fin (n + 1)} {L L' : SimplexCategoryᵒᵖ}

/-- A chain of paths between two vertices. -/
abbrev Chain (x y : Fin (n + 1)) (L : SimplexCategoryᵒᵖ) : Type v :=
  (nerve (pt.{v} x ⟶ pt.{v} y)).obj L

theorem le_of_mem (p : Chain.{v} x y L) {k} {a : ULift.{v} (Fin (n + 1))} (h : a ∈ (p.obj k).I) :
    x ≤ a.down ∧ a.down ≤ y :=
  ⟨ULift.down_le.2 ((p.obj k).left_le a h), ULift.down_le.2 ((p.obj k).le_right a h)⟩

theorem le_of_chain (p : Chain.{v} x y L) : x ≤ y :=
  (le_of_mem p (p.obj 0).right).1

theorem chain_mono (p : Chain.{v} x y L) {k l : Fin (L.unop.len + 1)} (h : k ≤ l) :
    (p.obj k).I ⊆ (p.obj l).I :=
  (p.map (homOfLE h)).1.1.1

/-- The inclusions of paths are unique. -/
theorem hom_subsingleton {a b : SimplicialThickening (ULift.{v} (Fin (n + 1)))} (P Q : a ⟶ b) :
    Subsingleton (P ⟶ Q) :=
  ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ ↦ rfl⟩

/-- Chains of paths are determined by their sets of vertices. -/
theorem chain_ext {p q : Chain.{v} x y L} (h : ∀ k, (p.obj k).I = (q.obj k).I) : p = q := by
  have ho : ∀ k, p.obj k = q.obj k := fun k ↦ Path.ext (h k)
  refine CategoryTheory.Functor.hext ho fun k l _ ↦ ?_
  have := hom_subsingleton (p.obj k) (p.obj l)
  exact Subsingleton.helim (congrArg₂ (· ⟶ ·) (ho k) (ho l)) _ _

/-- The chain of an increasing family of paths. -/
def mkChain (f : Fin (L.unop.len + 1) → (pt.{v} x ⟶ pt.{v} y))
    (h : ∀ k l, k ≤ l → (f k).I ⊆ (f l).I) : Chain.{v} x y L where
  obj := f
  map g := ⟨⟨⟨h _ _ g.le⟩⟩⟩
  map_id _ := (hom_subsingleton _ _).elim _ _
  map_comp _ _ := (hom_subsingleton _ _).elim _ _

@[simp] theorem mkChain_obj (f : Fin (L.unop.len + 1) → (pt.{v} x ⟶ pt.{v} y))
    (h : ∀ k l, k ≤ l → (f k).I ⊆ (f l).I) (k : Fin (L.unop.len + 1)) :
    (mkChain f h).obj k = f k :=
  rfl

/-- The composite of two chains of paths. -/
abbrev concat (p : Chain.{v} x y L) (q : Chain.{v} y z L) : Chain.{v} x z L :=
  p.prod' q ⋙ compFunctor (pt x) (pt y) (pt z)

/-- A chain avoids a vertex if none of its paths passes through it. -/
def Avoids (j : Fin (n + 1)) (p : Chain.{v} x y L) : Prop :=
  ∀ k, (⟨j⟩ : ULift.{v} (Fin (n + 1))) ∉ (p.obj k).I

/-- A chain passes through a vertex if all its paths do. -/
def Contains (j : Fin (n + 1)) (p : Chain.{v} x y L) : Prop :=
  ∀ k, (⟨j⟩ : ULift.{v} (Fin (n + 1))) ∈ (p.obj k).I

theorem Avoids.map {j : Fin (n + 1)} {p : Chain.{v} x y L} (h : Avoids j p) (u : L ⟶ L') :
    Avoids j ((nerve _).map u p) := fun _ ↦ h _

theorem Contains.map {j : Fin (n + 1)} {p : Chain.{v} x y L} (h : Contains j p) (u : L ⟶ L') :
    Contains j ((nerve _).map u p) := fun _ ↦ h _

/-- The vertices of the paths of a chain lie in a set. -/
def Within (S : Finset (Fin (n + 1))) (p : Chain.{v} x y L) : Prop :=
  ∀ k, ∀ a ∈ (p.obj k).I, a.down ∈ S

theorem Within.left {S : Finset (Fin (n + 1))} {p : Chain.{v} x y L} (h : Within S p) : x ∈ S :=
  h 0 _ (p.obj 0).left

theorem Within.right {S : Finset (Fin (n + 1))} {p : Chain.{v} x y L} (h : Within S p) : y ∈ S :=
  h 0 _ (p.obj 0).right

/-- The part of a chain between two of its common vertices. -/
def segment (p : Chain.{v} x y L) (a b : Fin (n + 1)) (hab : a ≤ b) (ha : Contains a p)
    (hb : Contains b p) : Chain.{v} a b L :=
  mkChain (fun k ↦
    { I := {v | v ∈ (p.obj k).I ∧ a ≤ v.down ∧ v.down ≤ b}
      left := ⟨ha k, le_rfl, hab⟩
      right := ⟨hb k, hab, le_rfl⟩
      left_le := fun _ h ↦ ULift.down_le.1 h.2.1
      le_right := fun _ h ↦ ULift.down_le.1 h.2.2 })
    fun _ _ h _ hv ↦ ⟨chain_mono p h hv.1, hv.2⟩

theorem contains_left (p : Chain.{v} x y L) : Contains x p := fun k ↦ (p.obj k).left

theorem contains_right (p : Chain.{v} x y L) : Contains y p := fun k ↦ (p.obj k).right

/-- A part split at a common vertex. -/
theorem segment_split (p : Chain.{v} x y L) {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : Contains a p) (hb : Contains b p) (hc : Contains c p) :
    segment p a c (hab.trans hbc) ha hc =
      concat (segment p a b hab ha hb) (segment p b c hbc hb hc) := by
  refine chain_ext fun k ↦ Set.ext fun v ↦ ⟨fun h ↦ ?_, ?_⟩
  · rcases le_total v.down b with hv | hv
    · exact Or.inl ⟨h.1, h.2.1, hv⟩
    · exact Or.inr ⟨h.1, hv, h.2.2⟩
  · rintro (h | h)
    exacts [⟨h.1, h.2.1, h.2.2.trans hbc⟩, ⟨h.1, hab.trans h.2.1, h.2.2⟩]

theorem segment_all (p : Chain.{v} x y L) :
    segment p x y (le_of_chain p) (contains_left p) (contains_right p) = p :=
  chain_ext fun _ ↦ Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_of_mem p h⟩⟩

theorem segment_concat_left (p : Chain.{v} x y L) (q : Chain.{v} y z L) (hx) (hy) :
    segment (concat p q) x y (le_of_chain p) hx hy = p := by
  refine chain_ext fun k ↦ Set.ext fun v ↦ ⟨?_, fun h ↦ ⟨Or.inl h, le_of_mem p h⟩⟩
  rintro ⟨h | h, -, hv⟩
  · exact h
  · obtain rfl : v = ⟨y⟩ := ULift.ext _ _ (le_antisymm hv (le_of_mem q h).1)
    exact (p.obj k).right

theorem segment_concat_right (p : Chain.{v} x y L) (q : Chain.{v} y z L) (hy) (hz) :
    segment (concat p q) y z (le_of_chain q) hy hz = q := by
  refine chain_ext fun k ↦ Set.ext fun v ↦ ⟨?_, fun h ↦ ⟨Or.inr h, le_of_mem q h⟩⟩
  rintro ⟨h | h, hv, -⟩
  · obtain rfl : v = ⟨y⟩ := ULift.ext _ _ (le_antisymm (le_of_mem p h).2 hv)
    exact (q.obj k).left
  · exact h

/-- A chain at one vertex is constant. -/
theorem chain_self_eq (p : Chain.{v} x x L) :
    p = (CategoryTheory.Functor.const _).obj (𝟙 (pt.{v} x)) :=
  chain_ext fun k ↦ Set.ext fun v ↦
    ⟨fun h ↦ ULift.ext _ _ (le_antisymm (le_of_mem p h).2 (le_of_mem p h).1),
      fun h ↦ by
        obtain rfl : v = ⟨x⟩ := h
        exact (p.obj k).left⟩

/-- The monotone retraction of a simplex onto a non-empty set of its vertices. -/
def retraction (S : Finset (Fin (n + 1))) (hS : S.Nonempty) : ⦋n⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun k ↦ (insert (S.min' hS) (S.filter (· ≤ k))).max' (Finset.insert_nonempty _ _)
      monotone' := fun _ _ h ↦ Finset.max'_subset _ (Finset.insert_subset_insert _
        fun _ ha ↦ Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.trans h⟩) }

theorem retraction_mem (S : Finset (Fin (n + 1))) (hS : S.Nonempty) (k : Fin (n + 1)) :
    (retraction S hS).toOrderHom k ∈ S := by
  have h : (retraction S hS).toOrderHom k ∈ insert (S.min' hS) (S.filter (· ≤ k)) :=
    (insert (S.min' hS) (S.filter (· ≤ k))).max'_mem (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.1 h with h | h
  · exact h ▸ S.min'_mem hS
  · exact (Finset.mem_filter.1 h).1

theorem retraction_apply_of_mem {S : Finset (Fin (n + 1))} {k : Fin (n + 1)} (hk : k ∈ S) :
    (retraction S ⟨k, hk⟩).toOrderHom k = k := by
  have h : ∀ (T : Finset (Fin (n + 1))) (hT : T.Nonempty), k ∈ T → (∀ a ∈ T, a ≤ k) →
      T.max' hT = k := fun T hT hk hle ↦ le_antisymm (T.max'_le hT _ hle) (T.le_max' k hk)
  refine h _ (Finset.insert_nonempty _ _)
    (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hk, le_rfl⟩)) fun a ha ↦ ?_
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact S.min'_le _ hk
  · exact (Finset.mem_filter.1 ha).2

theorem comp_retraction {m : SimplexCategory} {S : Finset (Fin (n + 1))} (hS : S.Nonempty)
    (t : m ⟶ ⦋n⦌) (h : ∀ k, t.toOrderHom k ∈ S) : t ≫ retraction S hS = t :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ retraction_apply_of_mem (h k)))

/-- A set of vertices lies in the horn at `i`. -/
def IsSmall (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) : Prop := ∃ j, j ≠ i ∧ j ∉ S

theorem IsSmall.mono {i : Fin (n + 1)} {S T : Finset (Fin (n + 1))} (h : IsSmall i T)
    (hST : S ⊆ T) : IsSmall i S :=
  let ⟨j, hj, hjT⟩ := h
  ⟨j, hj, fun hjS ↦ hjT (hST hjS)⟩

/-- A chain lies in one of the faces of the horn at `i`. -/
def IsSmallChain (i : Fin (n + 1)) (p : Chain.{v} x y L) : Prop := ∃ j, j ≠ i ∧ Avoids j p

theorem IsSmallChain.map {i : Fin (n + 1)} {p : Chain.{v} x y L} (h : IsSmallChain i p)
    (u : L ⟶ L') : IsSmallChain i ((nerve _).map u p) :=
  let ⟨j, hj, hp⟩ := h
  ⟨j, hj, hp.map u⟩

theorem isSmallChain_of_ne_zero {i : Fin (n + 1)} (h₀ : 0 < i) (p : Chain.{v} x y L)
    (hx : x ≠ 0) : IsSmallChain i p :=
  ⟨0, h₀.ne, fun _ hk ↦ hx (Fin.le_zero_iff.1 (le_of_mem p hk).1)⟩

theorem isSmallChain_of_ne_last {i : Fin (n + 1)} (h₁ : i < Fin.last n) (p : Chain.{v} x y L)
    (hy : y ≠ Fin.last n) : IsSmallChain i p :=
  ⟨Fin.last n, h₁.ne', fun _ hk ↦ hy (Fin.last_le_iff.1 (le_of_mem p hk).2)⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composites of equal maps between equal objects are equal. -/
theorem eComp_heq {a a' b b' c c' : C} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : (a ⟶[SSet.{v}] b).obj L} {f' : (a' ⟶[SSet.{v}] b').obj L}
    {g : (b ⟶[SSet.{v}] c).obj L} {g' : (b' ⟶[SSet.{v}] c').obj L} (hf : f ≍ f') (hg : g ≍ g') :
    (eComp SSet.{v} a b c).app L (f, g) ≍ (eComp SSet.{v} a' b' c').app L (f', g') := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

/-- Composites of three maps do not depend on the bracketing. -/
theorem eComp_assoc {a b c d : C} (f : (a ⟶[SSet.{v}] b).obj L) (g : (b ⟶[SSet.{v}] c).obj L)
    (h : (c ⟶[SSet.{v}] d).obj L) :
    (eComp SSet.{v} a c d).app L ((eComp SSet.{v} a b c).app L (f, g), h) =
      (eComp SSet.{v} a b d).app L (f, (eComp SSet.{v} b c d).app L (g, h)) :=
  congrArg (fun m ↦ m.app L (f, g, h)) (e_assoc SSet.{v} a b c d)

/-- A family of functions compatible with the structure maps is natural. -/
theorem naturality_ofHom {F G : SSet.{v}} (f : ∀ L, F.obj L → G.obj L)
    (hf : ∀ L L' (u : L ⟶ L') (p : F.obj L), f L' (F.map u p) = G.map u (f L p)) (L L')
    (u : L ⟶ L') :
    F.map u ≫ ↾(f L') = ↾(f L) ≫ G.map u :=
  ConcreteCategory.hom_ext _ _ (hf L L' u)

/-- Pullbacks of equal maps between equal objects are equal. -/
theorem map_heq {a a' b b' : C} (ha : a = a') (hb : b = b') (u : L ⟶ L')
    {f : (a ⟶[SSet.{v}] b).obj L} {f' : (a' ⟶[SSet.{v}] b').obj L} (hf : f ≍ f') :
    (a ⟶[SSet.{v}] b).map u f ≍ (a' ⟶[SSet.{v}] b').map u f' := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rfl

/-- Identities of equal objects are equal. -/
theorem eId_heq {a a' : C} (h : a = a') :
    (eId SSet.{v} a).app L PUnit.unit ≍ (eId SSet.{v} a').app L PUnit.unit := by
  subst h
  rfl

theorem app_heq_of_eq {σ τ : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C} (h : σ = τ) (p : Chain.{v} x y L) :
    (σ.map (pt x) (pt y)).app L p ≍ (τ.map (pt x) (pt y)).app L p := by
  subst h
  rfl

/-- A simplex of the coherent nerve takes one value on two chains with equal vertices. -/
theorem app_heq_of_chain (σ : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) {x' y' : Fin (n + 1)} (hx : x = x')
    (hy : y = y') {p : Chain.{v} x y L} {q : Chain.{v} x' y' L}
    (h : ∀ k, (p.obj k).I = (q.obj k).I) :
    (σ.map (pt x) (pt y)).app L p ≍ (σ.map (pt x') (pt y')).app L q := by
  subst hx hy
  rw [chain_ext h]

variable {i : Fin (n + 1)} (σ₀ : (Λ[n, i] : SSet.{max u v}) ⟶ SimplicialNerve C)

/-- The simplex of the horn which retracts the simplex onto a small set of vertices. -/
def retractionSimplex {S : Finset (Fin (n + 1))} (hS : S.Nonempty) (h : IsSmall i S) :
    (Λ[n, i] : SSet.{w}).obj (op ⦋n⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (retraction S hS), fun hu ↦ by
    obtain ⟨j, hji, hjS⟩ := h
    rcases Set.eq_univ_iff_forall.1 hu j with ⟨k, hk⟩ | hj
    · exact hjS (hk ▸ retraction_mem S hS k)
    · exact hji hj⟩

/-- The value of the horn on a small set of vertices. -/
def face {S : Finset (Fin (n + 1))} (hS : S.Nonempty) (h : IsSmall i S) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C :=
  σ₀.app (op ⦋n⦌) (retractionSimplex.{max u v} hS h)

/-- The horn is the restriction of its values on small sets of vertices. -/
theorem app_eq_map_face {m : SimplexCategory} {S : Finset (Fin (n + 1))} (hS : S.Nonempty)
    (h : IsSmall i S) (t : m ⟶ ⦋n⦌) (ht : ∀ k, t.toOrderHom k ∈ S) (hmem) :
    σ₀.app (op m) ⟨SSet.stdSimplex.objEquiv.symm t, hmem⟩ =
      (SimplicialNerve C).map t.op (face σ₀ hS h) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply σ₀ t.op (retractionSimplex.{max u v} hS h))
  exact congrArg (σ₀.app (op m)) (Subtype.ext
    (congrArg SSet.stdSimplex.objEquiv.symm (comp_retraction hS t ht).symm))

theorem face_eq_map {S T : Finset (Fin (n + 1))} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : IsSmall i S) (h' : IsSmall i T) (hST : S ⊆ T) :
    face σ₀ hS h = (SimplicialNerve C).map (retraction S hS).op (face σ₀ hT h') :=
  app_eq_map_face σ₀ hT h' _ (fun k ↦ hST (retraction_mem S hS k)) _

/-- The values of a chain in two nested small sets of vertices agree. -/
theorem face_map_heq {S T : Finset (Fin (n + 1))} (h : IsSmall i S) (h' : IsSmall i T)
    (hST : S ⊆ T) {p : Chain.{v} x y L} (hp : Within S p) :
    ((face σ₀ ⟨x, hp.left⟩ h).map (pt x) (pt y)).app L p ≍
      ((face σ₀ ⟨x, hST hp.left⟩ h').map (pt x) (pt y)).app L p := by
  refine (app_heq_of_eq (face_eq_map σ₀ ⟨x, hp.left⟩ ⟨x, hST hp.left⟩ h h' hST) p).trans ?_
  refine app_heq_of_chain _ (retraction_apply_of_mem hp.left) (retraction_apply_of_mem hp.right)
    fun k ↦ Set.ext fun a ↦ ⟨?_, fun ha ↦ ⟨a, ha, ULift.ext _ _
      (retraction_apply_of_mem (hp k a ha))⟩⟩
  rintro ⟨b, hb, rfl⟩
  exact (congrArg (· ∈ (p.obj k).I)
    (ULift.ext _ _ (retraction_apply_of_mem (hp k b hb)) :
      (retraction S ⟨x, hp.left⟩).toOrderHom.uliftMap b = b)).mpr hb

variable (h₀ : 0 < i) (h₁ : i < Fin.last n)

include h₀ h₁

theorem isSmall_singleton (a : Fin (n + 1)) : IsSmall i {a} := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨Fin.last n, h₁.ne', fun h ↦ absurd (Finset.mem_singleton.1 h) (h₀.trans h₁).ne'⟩
  · exact ⟨0, h₀.ne, fun h ↦ ha (Finset.mem_singleton.1 h).symm⟩

/-- The object at a vertex. -/
def vertexObj (a : Fin (n + 1)) : C :=
  (face σ₀ (Finset.singleton_nonempty a) (isSmall_singleton h₀ h₁ a)).obj (pt a)

theorem face_obj {S : Finset (Fin (n + 1))} (hS : S.Nonempty) (h : IsSmall i S)
    {a : Fin (n + 1)} (ha : a ∈ S) : (face σ₀ hS h).obj (pt a) = vertexObj σ₀ h₀ h₁ a := by
  unfold vertexObj
  rw [face_eq_map σ₀ (Finset.singleton_nonempty a) hS (isSmall_singleton h₀ h₁ a) h
    (Finset.singleton_subset_iff.2 ha)]
  exact congrArg (fun b ↦ (face σ₀ hS h).obj (pt b))
    (retraction_apply_of_mem (Finset.mem_singleton_self a)).symm

omit h₀ h₁ in
theorem within_erase {j : Fin (n + 1)} {p : Chain.{v} x y L} (h : Avoids j p) :
    Within (Finset.univ.erase j) p :=
  fun k a ha ↦ Finset.mem_erase.2 ⟨fun e ↦ h k (by subst e; exact ha), Finset.mem_univ _⟩

/-- The value of the horn on a small chain. -/
noncomputable def smallValue (p : Chain.{v} x y L) (h : IsSmallChain i p) :
    (vertexObj σ₀ h₀ h₁ x ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ y).obj L :=
  have hs : IsSmall i (Finset.univ.erase h.choose) :=
    ⟨h.choose, h.choose_spec.1, Finset.notMem_erase _ _⟩
  have hw := within_erase h.choose_spec.2
  cast (by rw [face_obj σ₀ h₀ h₁ ⟨x, hw.left⟩ hs hw.left,
      face_obj σ₀ h₀ h₁ ⟨x, hw.left⟩ hs hw.right])
    (((face σ₀ ⟨x, hw.left⟩ hs).map (pt x) (pt y)).app L p)

theorem smallValue_heq {S : Finset (Fin (n + 1))} (hS : IsSmall i S) {p : Chain.{v} x y L}
    (h : IsSmallChain i p) (hp : Within S p) :
    smallValue σ₀ h₀ h₁ p h ≍ ((face σ₀ ⟨x, hp.left⟩ hS).map (pt x) (pt y)).app L p := by
  have hw := within_erase h.choose_spec.2
  have hs : IsSmall i (Finset.univ.erase h.choose) :=
    ⟨h.choose, h.choose_spec.1, Finset.notMem_erase _ _⟩
  have hi : Within (Finset.univ.erase h.choose ∩ S) p := fun k a ha ↦
    Finset.mem_inter.2 ⟨hw k a ha, hp k a ha⟩
  have hs' := hs.mono (S := Finset.univ.erase h.choose ∩ S) Finset.inter_subset_left
  exact (cast_heq _ _).trans ((face_map_heq σ₀ hs' hs Finset.inter_subset_left hi).symm.trans
    (face_map_heq σ₀ hs' hS Finset.inter_subset_right hi))

theorem smallValue_map (p : Chain.{v} x y L) (h : IsSmallChain i p) (u : L ⟶ L') :
    smallValue σ₀ h₀ h₁ ((nerve _).map u p) (h.map u) =
      (vertexObj σ₀ h₀ h₁ x ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ y).map u
        (smallValue σ₀ h₀ h₁ p h) := by
  obtain ⟨j, hj, hp⟩ := id h
  have hs : IsSmall i (Finset.univ.erase j) := ⟨j, hj, Finset.notMem_erase _ _⟩
  have hw := within_erase hp
  refine eq_of_heq ((smallValue_heq σ₀ h₀ h₁ hs (h.map u) (within_erase (hp.map u))).trans ?_)
  refine (heq_of_eq (NatTrans.naturality_apply
    ((face σ₀ ⟨x, hw.left⟩ hs).map (pt x) (pt y)) u p)).trans ?_
  exact map_heq (face_obj σ₀ h₀ h₁ ⟨x, hw.left⟩ hs hw.left)
    (face_obj σ₀ h₀ h₁ ⟨x, hw.left⟩ hs hw.right) u (smallValue_heq σ₀ h₀ h₁ hs h hw).symm

omit h₀ h₁ in
theorem IsSmallChain.left {p : Chain.{v} x y L} {q : Chain.{v} y z L}
    (h : IsSmallChain i (concat p q)) : IsSmallChain i p :=
  let ⟨j, hj, hp⟩ := h
  ⟨j, hj, fun k hk ↦ hp k (Or.inl hk)⟩

omit h₀ h₁ in
theorem IsSmallChain.right {p : Chain.{v} x y L} {q : Chain.{v} y z L}
    (h : IsSmallChain i (concat p q)) : IsSmallChain i q :=
  let ⟨j, hj, hp⟩ := h
  ⟨j, hj, fun k hk ↦ hp k (Or.inr hk)⟩

theorem smallValue_concat (p : Chain.{v} x y L) (q : Chain.{v} y z L)
    (h : IsSmallChain i (concat p q)) :
    smallValue σ₀ h₀ h₁ (concat p q) h = (eComp SSet.{v} _ _ _).app L
      (smallValue σ₀ h₀ h₁ p h.left, smallValue σ₀ h₀ h₁ q h.right) := by
  obtain ⟨j, hj, hpq⟩ := id h
  have hs : IsSmall i (Finset.univ.erase j) := ⟨j, hj, Finset.notMem_erase _ _⟩
  have hp := within_erase (fun k hk ↦ hpq k (Or.inl hk) : Avoids j p)
  have hq := within_erase (fun k hk ↦ hpq k (Or.inr hk) : Avoids j q)
  refine eq_of_heq ((smallValue_heq σ₀ h₀ h₁ hs h (within_erase hpq)).trans ?_)
  refine (heq_of_eq (congrArg (fun g ↦ g.app L (p, q))
    ((face σ₀ ⟨x, hp.left⟩ hs).map_comp (pt x) (pt y) (pt z)))).trans ?_
  exact eComp_heq (face_obj σ₀ h₀ h₁ ⟨x, hp.left⟩ hs hp.left)
    (face_obj σ₀ h₀ h₁ ⟨x, hp.left⟩ hs hp.right) (face_obj σ₀ h₀ h₁ ⟨y, hq.left⟩ hs hq.right)
    (smallValue_heq σ₀ h₀ h₁ hs h.left hp).symm (smallValue_heq σ₀ h₀ h₁ hs h.right hq).symm

theorem smallValue_self (p : Chain.{v} x x L) (h : IsSmallChain i p) :
    smallValue σ₀ h₀ h₁ p h = (eId SSet.{v} (vertexObj σ₀ h₀ h₁ x)).app L PUnit.unit := by
  obtain ⟨j, hj, hp⟩ := id h
  have hs : IsSmall i (Finset.univ.erase j) := ⟨j, hj, Finset.notMem_erase _ _⟩
  have hw := within_erase hp
  refine eq_of_heq ((smallValue_heq σ₀ h₀ h₁ hs h hw).trans ?_)
  refine (app_heq_of_chain _ rfl rfl fun k ↦
    congrArg (fun q : Chain.{v} x x L ↦ (q.obj k).I) (chain_self_eq p)).trans ?_
  exact (heq_of_eq (congrArg (fun g ↦ g.app L PUnit.unit)
    ((face σ₀ ⟨x, hw.left⟩ hs).map_id (pt x)))).trans
    (eId_heq (face_obj σ₀ h₀ h₁ ⟨x, hw.left⟩ hs hw.left))

/-- The composite of the values on the two parts at an inner vertex common to all paths. -/
noncomputable def splitValue (p : Chain.{v} 0 (Fin.last n) L) (j : Fin (n + 1)) (hj₀ : j ≠ 0)
    (hj₁ : j ≠ Fin.last n) (hj : Contains j p) :
    (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)).obj L :=
  (eComp SSet.{v} _ _ _).app L
    (smallValue σ₀ h₀ h₁ (segment p 0 j (Fin.zero_le j) (contains_left p) hj)
      (isSmallChain_of_ne_last h₁ _ hj₁),
    smallValue σ₀ h₀ h₁ (segment p j (Fin.last n) (Fin.le_last j) hj (contains_right p))
      (isSmallChain_of_ne_zero h₀ _ hj₀))

theorem splitValue_eq_of_le (p : Chain.{v} 0 (Fin.last n) L) {j j' : Fin (n + 1)} (hle : j ≤ j')
    (hj₀ : j ≠ 0) (hj₁ : j ≠ Fin.last n) (hj : Contains j p) (hj₀' : j' ≠ 0)
    (hj₁' : j' ≠ Fin.last n) (hj' : Contains j' p) :
    splitValue σ₀ h₀ h₁ p j hj₀ hj₁ hj = splitValue σ₀ h₀ h₁ p j' hj₀' hj₁' hj' := by
  have e₀ := segment_split p (Fin.zero_le j) hle (contains_left p) hj hj'
  have e₁ := segment_split p hle (Fin.le_last j') hj hj' (contains_right p)
  simp only [splitValue, e₀, e₁]
  rw [smallValue_concat σ₀ h₀ h₁, smallValue_concat σ₀ h₀ h₁]
  exact (eComp_assoc _ _ _).symm

theorem splitValue_congr (p : Chain.{v} 0 (Fin.last n) L) {j j' : Fin (n + 1)} (hj₀ : j ≠ 0)
    (hj₁ : j ≠ Fin.last n) (hj : Contains j p) (hj₀' : j' ≠ 0) (hj₁' : j' ≠ Fin.last n)
    (hj' : Contains j' p) :
    splitValue σ₀ h₀ h₁ p j hj₀ hj₁ hj = splitValue σ₀ h₀ h₁ p j' hj₀' hj₁' hj' := by
  rcases le_total j j' with h | h
  · exact splitValue_eq_of_le σ₀ h₀ h₁ p h hj₀ hj₁ hj hj₀' hj₁' hj'
  · exact (splitValue_eq_of_le σ₀ h₀ h₁ p h hj₀' hj₁' hj' hj₀ hj₁ hj).symm

theorem splitValue_map (p : Chain.{v} 0 (Fin.last n) L) (j : Fin (n + 1)) (hj₀ : j ≠ 0)
    (hj₁ : j ≠ Fin.last n) (hj : Contains j p) (u : L ⟶ L') :
    splitValue σ₀ h₀ h₁ ((nerve _).map u p) j hj₀ hj₁ (hj.map u) =
      (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)).map u
        (splitValue σ₀ h₀ h₁ p j hj₀ hj₁ hj) := by
  have e₀ : segment ((nerve _).map u p) 0 j (Fin.zero_le j) (contains_left _) (hj.map u) =
      (nerve _).map u (segment p 0 j (Fin.zero_le j) (contains_left p) hj) :=
    chain_ext fun _ ↦ rfl
  have e₁ : segment ((nerve _).map u p) j (Fin.last n) (Fin.le_last j) (hj.map u)
      (contains_right _) =
      (nerve _).map u (segment p j (Fin.last n) (Fin.le_last j) hj (contains_right p)) :=
    chain_ext fun _ ↦ rfl
  simp only [splitValue, e₀, e₁]
  rw [smallValue_map σ₀ h₀ h₁ _ (isSmallChain_of_ne_last h₁ _ hj₁) u,
    smallValue_map σ₀ h₀ h₁ _ (isSmallChain_of_ne_zero h₀ _ hj₀) u]
  exact NatTrans.naturality_apply (eComp SSet.{v} (vertexObj σ₀ h₀ h₁ 0) (vertexObj σ₀ h₀ h₁ j)
      (vertexObj σ₀ h₀ h₁ (Fin.last n))) u
    ((smallValue σ₀ h₀ h₁ (segment p 0 j (Fin.zero_le j) (contains_left p) hj)
        (isSmallChain_of_ne_last h₁ _ hj₁),
      smallValue σ₀ h₀ h₁ (segment p j (Fin.last n) (Fin.le_last j) hj (contains_right p))
        (isSmallChain_of_ne_zero h₀ _ hj₀)) :
      (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ j).obj L ×
        (vertexObj σ₀ h₀ h₁ j ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)).obj L)

theorem smallValue_eq_splitValue (p : Chain.{v} 0 (Fin.last n) L) (h : IsSmallChain i p)
    (j : Fin (n + 1)) (hj₀ : j ≠ 0) (hj₁ : j ≠ Fin.last n) (hj : Contains j p) :
    smallValue σ₀ h₀ h₁ p h = splitValue σ₀ h₀ h₁ p j hj₀ hj₁ hj := by
  have e := (segment_all p).symm.trans
    (segment_split p (Fin.zero_le j) (Fin.le_last j) (contains_left p) hj (contains_right p))
  obtain ⟨a, ha, hp⟩ := id h
  rw [splitValue, ← smallValue_concat σ₀ h₀ h₁ _ _ ⟨a, ha, e ▸ hp⟩]
  congr 1

omit σ₀ h₀ h₁ in
/-- The open box in the cube of paths between the extreme vertices: the chains in a face of the
horn and those through an inner vertex. -/
def box (i : Fin (n + 1)) :
    (nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n))).Subcomplex where
  obj L := {p | IsSmallChain i p ∨
    ∃ j, (j ≠ 0 ∧ j ≠ Fin.last n) ∧ Contains j (L := L) p}
  map u _ h := h.imp (fun h ↦ h.map u) fun ⟨j, hj, hp⟩ ↦ ⟨j, hj, hp.map u⟩

open Classical in
/-- The value of the horn on the open box. -/
noncomputable def boxValue {L : SimplexCategoryᵒᵖ} (p : (box.{v} i : SSet.{v}).obj L) :
    (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)).obj L :=
  if h : IsSmallChain i p.1 then smallValue σ₀ h₀ h₁ p.1 h
  else
    have h' := p.2.resolve_left h
    splitValue σ₀ h₀ h₁ p.1 h'.choose h'.choose_spec.1.1 h'.choose_spec.1.2 h'.choose_spec.2

theorem boxValue_of_small (p : (box.{v} i : SSet.{v}).obj L) (h : IsSmallChain i p.1) :
    boxValue σ₀ h₀ h₁ p = smallValue σ₀ h₀ h₁ p.1 h :=
  dif_pos h

theorem boxValue_of_contains (p : (box.{v} i : SSet.{v}).obj L) (j : Fin (n + 1)) (hj₀ : j ≠ 0)
    (hj₁ : j ≠ Fin.last n) (hj : Contains j p.1) :
    boxValue σ₀ h₀ h₁ p = splitValue σ₀ h₀ h₁ p.1 j hj₀ hj₁ hj := by
  unfold boxValue
  split_ifs with h
  · exact smallValue_eq_splitValue σ₀ h₀ h₁ p.1 h j hj₀ hj₁ hj
  · exact splitValue_congr σ₀ h₀ h₁ p.1 _ _ _ hj₀ hj₁ hj

/-- The map on the open box which the horn gives. -/
noncomputable def boxMap :
    (box.{v} i : SSet.{v}) ⟶
      (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)) where
  app _ := ↾fun p ↦ boxValue σ₀ h₀ h₁ p
  naturality L L' u := ConcreteCategory.hom_ext _ _ fun p ↦ by
    change boxValue σ₀ h₀ h₁ ((box.{v} i : SSet.{v}).map u p) =
      (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)).map u
        (boxValue σ₀ h₀ h₁ p)
    rcases p.2 with h | ⟨j, ⟨hj₀, hj₁⟩, hj⟩
    · rw [boxValue_of_small σ₀ h₀ h₁ p h]
      exact (boxValue_of_small σ₀ h₀ h₁ _ (h.map u)).trans (smallValue_map σ₀ h₀ h₁ p.1 h u)
    · rw [boxValue_of_contains σ₀ h₀ h₁ p j hj₀ hj₁ hj]
      exact (boxValue_of_contains σ₀ h₀ h₁ _ j hj₀ hj₁ (hj.map u)).trans
        (splitValue_map σ₀ h₀ h₁ p.1 j hj₀ hj₁ hj u)

omit σ₀ in
/-- The path with the vertex `i` put in or left out. -/
def setVertex (P : pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n)) (b : Prop) :
    pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n) where
  I := {v | (v ∈ P.I ∧ v.down ≠ i) ∨ (v.down = i ∧ b)}
  left := Or.inl ⟨P.left, h₀.ne⟩
  right := Or.inl ⟨P.right, h₁.ne'⟩
  left_le v _ := ULift.down_le.1 (Fin.zero_le v.down)
  le_right v _ := ULift.down_le.1 (Fin.le_last v.down)

open Classical in
omit σ₀ in
/-- The cube as the product of itself with the interval of the coordinate of `i`. -/
noncomputable def toProd : nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n)) ⟶
    nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n)) ⊗ (Δ[1] : SSet.{v}) where
  app L := ↾fun p ↦
    (mkChain (L := L) (fun k ↦ setVertex h₀ h₁ (p.obj k) False) (fun _ _ h _ hv ↦
        hv.imp (fun hv ↦ ⟨chain_mono p h hv.1, hv.2⟩) id),
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun k ↦ if (⟨i⟩ : ULift.{v} (Fin (n + 1))) ∈ (p.obj k).I then 1 else 0, fun k l h ↦ by
          dsimp only
          split_ifs with hk hl
          · exact le_rfl
          · exact absurd (chain_mono p h hk) hl
          · exact Fin.zero_le _
          · exact le_rfl⟩))
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
    exact Prod.ext (chain_ext fun _ ↦ rfl) rfl

omit σ₀ in
/-- The retraction back to the cube. -/
noncomputable def ofProd : nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n)) ⊗
    (Δ[1] : SSet.{v}) ⟶ nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n)) where
  app L := ↾fun (x : Chain.{v} (0 : Fin (n + 1)) (Fin.last n) L × (Δ[1] : SSet.{v}).obj L) ↦
    mkChain (L := L) (fun k ↦ setVertex h₀ h₁ (x.1.obj k) (SSet.stdSimplex.asOrderHom x.2 k = 1))
    fun _ _ h _ hv ↦ hv.imp (fun hv ↦ ⟨chain_mono x.1 h hv.1, hv.2⟩) fun hv ↦
      ⟨hv.1, le_antisymm (Fin.le_last _) (hv.2.ge.trans
        ((SSet.stdSimplex.asOrderHom x.2).monotone h))⟩
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun _ ↦ ?_
    exact chain_ext fun _ ↦ rfl

omit σ₀ in
theorem ofProd_toProd {L : SimplexCategoryᵒᵖ} (p : Chain.{v} 0 (Fin.last n) L) :
    (ofProd h₀ h₁).app L ((toProd h₀ h₁).app L p) = p := by
  classical
  refine chain_ext fun k ↦ Set.ext fun v ↦ ?_
  change (((v ∈ (p.obj k).I ∧ v.down ≠ i) ∨ (v.down = i ∧ False)) ∧ v.down ≠ i) ∨
    (v.down = i ∧
      (if (⟨i⟩ : ULift.{v} (Fin (n + 1))) ∈ (p.obj k).I then (1 : Fin 2) else 0) = 1) ↔ _
  rcases eq_or_ne v.down i with hv | hv
  · obtain rfl : v = ⟨i⟩ := ULift.ext _ _ hv
    split_ifs with h <;> simp [h]
  · simp [hv]

omit σ₀ in
/-- The cubes with a face on the boundary or an end on the face through `i`. -/
def boundary (i : Fin (n + 1)) :
    (nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n))).Subcomplex where
  obj L := {p | ∃ j, j ≠ i ∧
    (Avoids j (L := L) p ∨ ((j ≠ 0 ∧ j ≠ Fin.last n) ∧ Contains j (L := L) p))}
  map u _ := fun ⟨j, hj, hp⟩ ↦ ⟨j, hj, hp.imp (fun h ↦ h.map u) (fun h ↦ ⟨h.1, h.2.map u⟩)⟩

omit σ₀ h₀ h₁ in
theorem mem_horn_one_iff {L : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{v}).obj L) :
    x ∈ (Λ[1, 1] : (Δ[1] : SSet.{v}).Subcomplex).obj L ↔
      ∀ k, SSet.stdSimplex.asOrderHom x k = 1 := by
  rw [SSet.mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  constructor
  · rintro ⟨a, ha⟩ k
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at ha
    have := ha.1 k
    omega
  · intro h
    refine ⟨0, ?_⟩
    rintro (⟨k, hk⟩ | hk)
    · exact absurd ((h k).symm.trans hk) (by decide)
    · exact absurd hk (by decide)

open SSet.modelCategoryQuillen in
/-- The open box is filled. -/
theorem exists_extension
    [SSet.KanComplex (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n))] :
    ∃ ψ : nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n)) ⟶
        (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)),
      (box.{v} i).ι ≫ ψ = boxMap σ₀ h₀ h₁ := by
  classical
  let U := (boundary.{v} i).unionProd (Λ[1, 1] : (Δ[1] : SSet.{v}).Subcomplex)
  let r : (U : SSet.{v}) ⟶ (box.{v} i : SSet.{v}) :=
    SSet.Subcomplex.lift (U.ι ≫ ofProd h₀ h₁) (by
      rintro L - ⟨⟨⟨q, t⟩, hqt⟩, rfl⟩
      rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hqt with ht | ⟨j, hj, hp | ⟨hp', hp⟩⟩
      · exact Or.inr ⟨i, ⟨h₀.ne', h₁.ne⟩, fun k ↦ Or.inr ⟨rfl, (mem_horn_one_iff t).1 ht k⟩⟩
      · refine Or.inl ⟨j, hj, fun k hk ↦ ?_⟩
        rcases hk with hk | hk
        exacts [hp k hk.1, hj hk.1]
      · exact Or.inr ⟨j, hp', fun k ↦ Or.inl ⟨hp k, hj⟩⟩)
  have hA : ∀ L (p : (box.{v} i : SSet.{v}).obj L), (toProd h₀ h₁).app L p.1 ∈ U.obj L := by
    intro L ⟨p, hp⟩
    refine (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases hp with ⟨j, hj, hp⟩ | ⟨j, hj', hp⟩
    · refine Or.inr ⟨j, hj, Or.inl fun k hk ↦ ?_⟩
      rcases hk with hk | hk
      exacts [hp k hk.1, hk.2]
    · rcases eq_or_ne j i with rfl | hj
      · exact Or.inl ((mem_horn_one_iff _).2 fun k ↦ if_pos (hp k))
      · exact Or.inr ⟨j, hj, Or.inr ⟨hj', fun k ↦ Or.inl ⟨hp k, hj⟩⟩⟩
  have := SSet.anodyneExtensions_unionProd_ι (boundary.{v} i)
    (Λ[1, 1] : (Δ[1] : SSet.{v}).Subcomplex) (SSet.anodyneExtensions.horn_ι 1) _
    (HomotopicalAlgebra.mem_fibrations (Limits.terminal.from
      (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n))))
  have sq : CommSq (r ≫ boxMap σ₀ h₀ h₁) U.ι
      (Limits.terminal.from (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)))
      (Limits.terminal.from _) := ⟨by simp⟩
  refine ⟨toProd h₀ h₁ ≫ sq.lift, NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _
    fun p ↦ ?_)⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left L) ⟨_, hA L p⟩).trans ?_
  exact congrArg (fun q ↦ (boxMap σ₀ h₀ h₁).app L q) (Subtype.ext (ofProd_toProd h₀ h₁ p.1))

/-- The values of the horn on the chains between two vertices which are not both extreme. -/
noncomputable def smallMap (x y : Fin (n + 1)) (h : x ≠ 0 ∨ y ≠ Fin.last n) :
    nerve (pt.{v} x ⟶ pt.{v} y) ⟶ (vertexObj σ₀ h₀ h₁ x ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ y) where
  app _ := ↾fun p ↦ smallValue σ₀ h₀ h₁ p
    (h.elim (isSmallChain_of_ne_zero h₀ p) (isSmallChain_of_ne_last h₁ p))
  naturality L L' u := naturality_ofHom
    (fun _ (p : Chain.{v} x y _) ↦ smallValue σ₀ h₀ h₁ p
      (h.elim (isSmallChain_of_ne_zero h₀ p) (isSmallChain_of_ne_last h₁ p)))
    (fun _ _ u p ↦ smallValue_map σ₀ h₀ h₁ p
      (h.elim (isSmallChain_of_ne_zero h₀ p) (isSmallChain_of_ne_last h₁ p)) u) L L' u

variable {σ₀}
variable (ψ : nerve (pt.{v} (0 : Fin (n + 1)) ⟶ pt.{v} (Fin.last n)) ⟶
  (vertexObj σ₀ h₀ h₁ 0 ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ (Fin.last n)))

/-- The maps of path spaces of the filler. -/
noncomputable def fillMap (x y : Fin (n + 1)) :
    nerve (pt.{v} x ⟶ pt.{v} y) ⟶ (vertexObj σ₀ h₀ h₁ x ⟶[SSet.{v}] vertexObj σ₀ h₀ h₁ y) :=
  if h : x = 0 ∧ y = Fin.last n then by
    obtain ⟨rfl, rfl⟩ := h
    exact ψ
  else smallMap σ₀ h₀ h₁ x y (not_and_or.1 h)

theorem fillMap_extreme : fillMap h₀ h₁ ψ 0 (Fin.last n) = ψ := by
  rw [fillMap, dif_pos ⟨rfl, rfl⟩]

variable (hψ : (box.{v} i).ι ≫ ψ = boxMap σ₀ h₀ h₁)

include hψ

theorem fillMap_of_small (p : Chain.{v} x y L) (h : IsSmallChain i p) :
    (fillMap h₀ h₁ ψ x y).app L p = smallValue σ₀ h₀ h₁ p h := by
  by_cases hxy : x = 0 ∧ y = Fin.last n
  · obtain ⟨rfl, rfl⟩ := hxy
    rw [fillMap_extreme]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ L) ⟨p, Or.inl h⟩).trans
      (boxValue_of_small σ₀ h₀ h₁ ⟨p, Or.inl h⟩ h)
  · rw [fillMap, dif_neg hxy]
    rfl

theorem fillMap_concat (p : Chain.{v} x y L) (q : Chain.{v} y z L) :
    (fillMap h₀ h₁ ψ x z).app L (concat p q) = (eComp SSet.{v} _ _ _).app L
      ((fillMap h₀ h₁ ψ x y).app L p, (fillMap h₀ h₁ ψ y z).app L q) := by
  by_cases hxz : x = 0 ∧ z = Fin.last n
  swap
  · have h : IsSmallChain i (concat p q) := (not_and_or.1 hxz).elim
      (isSmallChain_of_ne_zero h₀ _) (isSmallChain_of_ne_last h₁ _)
    rw [fillMap_of_small h₀ h₁ ψ hψ _ h, fillMap_of_small h₀ h₁ ψ hψ _ h.left,
      fillMap_of_small h₀ h₁ ψ hψ _ h.right, smallValue_concat σ₀ h₀ h₁]
  obtain ⟨rfl, rfl⟩ := hxz
  rcases eq_or_ne y 0 with rfl | hy₀
  · have hp := isSmallChain_of_ne_last h₁ p (h₀.trans h₁).ne
    rw [fillMap_of_small h₀ h₁ ψ hψ p hp, smallValue_self σ₀ h₀ h₁ p hp,
      show concat p q = q from chain_ext fun k ↦ Set.union_eq_right.2 fun v hv ↦ by
        obtain rfl : v = ⟨0⟩ := ULift.ext _ _ (Fin.le_zero_iff.1 (le_of_mem p hv).2)
        exact (q.obj k).left]
    exact (congrArg (fun g ↦ g.app L ((fillMap h₀ h₁ ψ 0 (Fin.last n)).app L q))
      (e_id_comp SSet.{v} _ _)).symm
  rcases eq_or_ne y (Fin.last n) with rfl | hy₁
  · have hq := isSmallChain_of_ne_zero h₀ q (h₀.trans h₁).ne'
    rw [fillMap_of_small h₀ h₁ ψ hψ q hq, smallValue_self σ₀ h₀ h₁ q hq,
      show concat p q = p from chain_ext fun k ↦ Set.union_eq_left.2 fun v hv ↦ by
        obtain rfl : v = ⟨Fin.last n⟩ := ULift.ext _ _ (Fin.last_le_iff.1 (le_of_mem q hv).1)
        exact (p.obj k).right]
    exact (congrArg (fun g ↦ g.app L ((fillMap h₀ h₁ ψ 0 (Fin.last n)).app L p))
      (e_comp_id SSet.{v} _ _)).symm
  have hc : Contains y (concat p q) := fun k ↦ Or.inl (p.obj k).right
  have hp := isSmallChain_of_ne_last h₁ p hy₁
  have hq := isSmallChain_of_ne_zero h₀ q hy₀
  rw [fillMap_extreme, fillMap_of_small h₀ h₁ ψ hψ p hp, fillMap_of_small h₀ h₁ ψ hψ q hq]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hψ L)
    ⟨concat p q, Or.inr ⟨y, ⟨hy₀, hy₁⟩, hc⟩⟩).trans
    ((boxValue_of_contains σ₀ h₀ h₁ _ y hy₀ hy₁ hc).trans ?_)
  dsimp only [splitValue]
  simp only [segment_concat_left, segment_concat_right]

/-- The filler of the horn. -/
noncomputable def filler :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C where
  obj a := vertexObj σ₀ h₀ h₁ a.as.down
  map a b := fillMap h₀ h₁ ψ a.as.down b.as.down
  map_id a := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun u ↦ by
    obtain ⟨⟨a⟩⟩ := a
    have h : IsSmallChain i ((CategoryTheory.Functor.const (Fin (L.unop.len + 1))).obj
        (𝟙 (pt.{v} a)) : Chain.{v} a a L) := by
      rcases eq_or_ne a 0 with rfl | ha
      exacts [isSmallChain_of_ne_last h₁ _ (h₀.trans h₁).ne, isSmallChain_of_ne_zero h₀ _ ha]
    exact (fillMap_of_small h₀ h₁ ψ hψ _ h).trans (smallValue_self σ₀ h₀ h₁ _ h))
  map_comp a b c := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    obtain ⟨⟨c⟩⟩ := c
    exact fillMap_concat h₀ h₁ ψ hψ p.1 p.2)

end CategoryTheory.SimplicialNerve.HornFilling

namespace CategoryTheory.SimplicialNerve

open SimplicialThickening HornFilling

/-- Simplices of the coherent nerve with equal objects and equal values are equal. -/
theorem ext_heq {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]
    {F G : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (hobj : ∀ a, F.obj a = G.obj a)
    (h : ∀ a b L p, (F.map a b).app L p ≍ (G.map a b).app L p) : F = G := by
  obtain ⟨o, m, h₁, h₂⟩ := F
  obtain ⟨o', m', h₁', h₂'⟩ := G
  obtain rfl : o = o' := funext hobj
  obtain rfl : m = m' := funext fun a ↦ funext fun b ↦ NatTrans.ext (funext fun L ↦
    ConcreteCategory.hom_ext _ _ fun p ↦ eq_of_heq (h a b L p))
  rfl

/-- The coherent nerve of a category enriched in Kan complexes is a quasicategory. -/
theorem quasicategory {C : Type u} [Category.{v} C] [SimplicialCategory C]
    [∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{v}] Y)] : SSet.Quasicategory (SimplicialNerve C) := by
  refine SSet.quasicategory_of_filler _ fun {n i} σ₀ h₀ h₁ ↦ ?_
  obtain ⟨ψ, hψ⟩ := exists_extension σ₀ h₀ h₁
  refine ⟨filler h₀ h₁ ψ hψ, fun j hj ↦ ?_⟩
  have hs : IsSmall i (Finset.univ.erase j) := ⟨j, hj, Finset.notMem_erase _ _⟩
  have hne : (Finset.univ.erase j).Nonempty := ⟨i, Finset.mem_erase.2 ⟨hj.symm, Finset.mem_univ _⟩⟩
  have ht : ∀ k, (SimplexCategory.δ j).toOrderHom k ∈ Finset.univ.erase j := fun k ↦
    Finset.mem_erase.2 ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩
  refine Eq.trans ?_ (app_eq_map_face σ₀ hne hs (SimplexCategory.δ j) ht _).symm
  refine ext_heq (fun a ↦ (face_obj σ₀ h₀ h₁ hne hs (ht _)).symm) fun a b L p ↦ ?_
  let q : Chain.{v} ((SimplexCategory.δ j).toOrderHom a.as.down)
      ((SimplexCategory.δ j).toOrderHom b.as.down) L :=
    p ⋙ functorMap (SimplexCategory.δ j).toOrderHom.uliftMap a b
  have hq : Avoids j q := fun k ↦ by
    rintro ⟨c, -, hc⟩
    exact Fin.succAbove_ne j c.down (congrArg ULift.down hc)
  exact (heq_of_eq (fillMap_of_small h₀ h₁ ψ hψ q ⟨j, hj, hq⟩)).trans
    (smallValue_heq σ₀ h₀ h₁ hs ⟨j, hj, hq⟩ (within_erase hq))

end CategoryTheory.SimplicialNerve
