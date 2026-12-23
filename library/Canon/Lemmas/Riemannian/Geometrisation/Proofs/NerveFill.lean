/-
Thin covers kill the third homology of an aspherical space.
-/
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DoubleCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallChains
import Mathlib.Topology.Covering.Quotient

/-!
# Covers of small multiplicity with trivial images

Let `π : X → M` be a regular covering with group `G`, with `X` path connected and with all cycles of
positive degree bounding, and let `M` have a finite open cover without four common points each
member of which lifts to `X`.  Then every cycle of degree three of `M` bounds: the identity of `X`
is equivariantly chain homotopic on small simplices to a map through the ordered nerve of the
lifted cover, whose simplices of degree three are degenerate.

In the collapsed case of geometrisation the members are the small neighbourhoods, and this excludes
that all of them are trivial in the fundamental group.

## Main results

* `Geometrisation.exists_boundary_eq_of_thin_cover`: every 3-cycle of `M` bounds.
-/

noncomputable section

open Set Function Canon

namespace Geometrisation

/-- The data of a thin cover whose members lift to an acyclic regular covering. -/
structure ThinLift (M X G ι : Type) [TopologicalSpace M] [TopologicalSpace X] [Group G]
    [MulAction G X] [LinearOrder ι] where
  /-- The covering map. -/
  π : C(X, M)
  isQuotientCoveringMap : IsQuotientCoveringMap π G
  acyclic : ∀ (n : ℕ) (z : singularChains X (n + 1)), singularBoundary X n z = 0 →
    ∃ w, singularBoundary X (n + 1) w = z
  /-- The members of the cover. -/
  U : ι → Set M
  isOpen_U : ∀ a, IsOpen (U a)
  exists_mem : ∀ x, ∃ a, x ∈ U a
  /-- The lift of a member. -/
  sec : ∀ a, C(U a, X)
  π_sec : ∀ a (x : U a), π (sec a x) = x
  four : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅

namespace ThinLift

variable {M X G ι : Type} [TopologicalSpace M] [TopologicalSpace X] [Group G] [MulAction G X]
  [LinearOrder ι] (D : ThinLift M X G ι)

theorem π_smul (g : G) (y : X) : D.π (g • y) = D.π y := D.isQuotientCoveringMap.map_smul g

include D in
theorem continuous_translate (g : G) : Continuous fun y : X => g • y :=
  D.isQuotientCoveringMap.continuous_const_smul g

/-- The translation by an element of the group. -/
def act (g : G) : C(X, X) := ⟨fun y => g • y, D.continuous_translate g⟩

theorem π_comp_act (g : G) : D.π.comp (D.act g) = D.π := ContinuousMap.ext fun y => D.π_smul g y

theorem act_mul (g h : G) : D.act (g * h) = (D.act g).comp (D.act h) :=
  ContinuousMap.ext fun y => mul_smul g h y

variable {n : ℕ}

theorem pushChain_act_mul (g h : G) (c : singularChains X n) :
    pushChain (D.act (g * h)) n c = pushChain (D.act g) n (pushChain (D.act h) n c) := by
  rw [D.act_mul, pushChain_comp]

theorem pushChain_π_act (g : G) (c : singularChains X n) :
    pushChain D.π n (pushChain (D.act g) n c) = pushChain D.π n c := by
  rw [← pushChain_comp, D.π_comp_act]

/-- The translate of a simplex. -/
def move (g : G) (σ : SingularSimplex X n) : SingularSimplex X n := (D.act g).comp σ

theorem pushChain_act_toChain (g : G) (σ : SingularSimplex X n) :
    pushChain (D.act g) n σ.toChain = (D.move g σ).toChain :=
  pushChain_toChain _ _

theorem π_comp_move (g : G) (σ : SingularSimplex X n) :
    D.π.comp (D.move g σ) = D.π.comp σ :=
  ContinuousMap.ext fun t => D.π_smul g (σ t)

theorem move_move (g h : G) (σ : SingularSimplex X n) :
    D.move g (D.move h σ) = D.move (g * h) σ :=
  ContinuousMap.ext fun t => (mul_smul g h (σ t)).symm

/-- Two simplices over one simplex differ by exactly one element of the group. -/
theorem existsUnique_move {σ τ : SingularSimplex X n} (h : D.π.comp σ = D.π.comp τ) :
    ∃! g : G, σ = D.move g τ := by
  let v : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex 0
  obtain ⟨g, hg⟩ := D.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (DFunLike.congr_fun h v)
  have := D.isQuotientCoveringMap.isCancelSMul
  refine ⟨g, ContinuousMap.ext (congrFun ?_), fun g' hg' =>
    IsCancelSMul.right_cancel g' g (τ v) ((DFunLike.congr_fun hg' v).symm.trans hg.symm)⟩
  refine D.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq σ.continuous
    (D.move g τ).continuous ?_ v hg.symm
  funext t
  exact (DFunLike.congr_fun h t).trans (D.π_smul g (τ t)).symm

/-- A simplex is small when its image lies in a member of the cover. -/
def IsSmallX (σ : SingularSimplex X n) : Prop := ∃ a, range (D.π.comp σ) ⊆ D.U a

theorem isSmallX_zero (v : SingularSimplex X 0) : D.IsSmallX v := by
  obtain ⟨a, ha⟩ := D.exists_mem (D.π (v (stdSimplex.vertex 0)))
  refine ⟨a, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t (stdSimplex.vertex 0)]
  exact ha

theorem range_face_subset (σ : SingularSimplex X (n + 1)) (i : Fin (n + 2)) :
    range (D.π.comp (σ.face i)) ⊆ range (D.π.comp σ) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_, rfl⟩

theorem IsSmallX.face {σ : SingularSimplex X (n + 1)} (h : D.IsSmallX σ) (i : Fin (n + 2)) :
    D.IsSmallX (σ.face i) :=
  h.imp fun _ ha => (D.range_face_subset σ i).trans ha

theorem IsSmallX.move {σ : SingularSimplex X n} (h : D.IsSmallX σ) (g : G) :
    D.IsSmallX (D.move g σ) := by
  rwa [IsSmallX, D.π_comp_move]

/-- The lift into a member of the cover of a simplex in it. -/
def inMember (σ : SingularSimplex X n) (a : ι) (h : range (D.π.comp σ) ⊆ D.U a) :
    SingularSimplex X n :=
  (D.sec a).comp ⟨fun t => ⟨D.π (σ t), h ⟨t, rfl⟩⟩,
    (D.π.continuous.comp σ.continuous).subtype_mk _⟩

theorem π_comp_inMember (σ : SingularSimplex X n) (a : ι) (h : range (D.π.comp σ) ⊆ D.U a) :
    D.π.comp (D.inMember σ a h) = D.π.comp σ :=
  ContinuousMap.ext fun _ => D.π_sec a _

/-- The element of the group that carries a lifted member onto the sheet of a simplex. -/
def sheet (σ : SingularSimplex X n) (a : ι) : G :=
  open Classical in
  if h : range (D.π.comp σ) ⊆ D.U a then
    (D.existsUnique_move (D.π_comp_inMember σ a h).symm).choose else 1

theorem eq_move_sheet {σ : SingularSimplex X n} {a : ι} (h : range (D.π.comp σ) ⊆ D.U a) :
    σ = D.move (D.sheet σ a) (D.inMember σ a h) := by
  rw [sheet, dif_pos h]
  exact (D.existsUnique_move (D.π_comp_inMember σ a h).symm).choose_spec.1

theorem sheet_eq {σ : SingularSimplex X n} {a : ι} (h : range (D.π.comp σ) ⊆ D.U a) {g : G}
    (hg : σ = D.move g (D.inMember σ a h)) : D.sheet σ a = g :=
  (D.existsUnique_move (D.π_comp_inMember σ a h).symm).unique (D.eq_move_sheet h) hg

theorem sheet_move (σ : SingularSimplex X n) {a : ι} (h : range (D.π.comp σ) ⊆ D.U a) (g : G) :
    D.sheet (D.move g σ) a = g * D.sheet σ a := by
  have h' : range (D.π.comp (D.move g σ)) ⊆ D.U a := by rwa [D.π_comp_move]
  refine D.sheet_eq h' ?_
  conv_lhs => rw [D.eq_move_sheet h, D.move_move]
  congr 1
  exact ContinuousMap.ext fun t => congrArg (D.sec a) (Subtype.ext (D.π_smul g (σ t)).symm)

theorem sheet_face (σ : SingularSimplex X (n + 1)) {a : ι} (h : range (D.π.comp σ) ⊆ D.U a)
    (i : Fin (n + 2)) : D.sheet (σ.face i) a = D.sheet σ a := by
  refine D.sheet_eq ((D.range_face_subset σ i).trans h) ?_
  conv_lhs => rw [D.eq_move_sheet h]
  rfl

theorem exists_rep (ρ : SingularSimplex M n) : ∃ l : SingularSimplex X n, D.π.comp l = ρ := by
  obtain ⟨y, hy⟩ := D.isQuotientCoveringMap.surjective (ρ (stdSimplex.vertex 0))
  obtain ⟨l, ⟨-, hl⟩, -⟩ :=
    D.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts ρ _ y hy
  exact ⟨l, ContinuousMap.ext (congrFun hl)⟩

/-- A chosen lift of a simplex of the base. -/
def rep (ρ : SingularSimplex M n) : SingularSimplex X n := (D.exists_rep ρ).choose

theorem π_comp_rep (ρ : SingularSimplex M n) : D.π.comp (D.rep ρ) = ρ :=
  (D.exists_rep ρ).choose_spec

/-- The element carrying the chosen lift to a simplex. -/
def shift (σ : SingularSimplex X n) : G :=
  (D.existsUnique_move (τ := D.rep (D.π.comp σ)) (D.π_comp_rep _).symm).choose

theorem eq_move_shift (σ : SingularSimplex X n) :
    σ = D.move (D.shift σ) (D.rep (D.π.comp σ)) :=
  (D.existsUnique_move (τ := D.rep (D.π.comp σ)) (D.π_comp_rep _).symm).choose_spec.1

theorem shift_move (σ : SingularSimplex X n) (g : G) : D.shift (D.move g σ) = g * D.shift σ := by
  refine (D.existsUnique_move (D.π_comp_rep _).symm).unique (D.eq_move_shift _) ?_
  conv_lhs => rw [D.eq_move_shift σ, D.move_move]
  rw [D.π_comp_move]

/-- The equivariant extension of a function of the simplices of the base. -/
def extend {m : ℕ} (k : SingularSimplex M n → singularChains X m) :
    singularChains X n →+ singularChains X m :=
  evalChain fun σ => pushChain (D.act (D.shift σ)) m (k (D.π.comp σ))

theorem extend_move {m : ℕ} (k : SingularSimplex M n → singularChains X m) (g : G)
    (c : singularChains X n) :
    D.extend k (pushChain (D.act g) n c) = pushChain (D.act g) m (D.extend k c) :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (D.extend k).comp (pushChain (D.act g) n))
    (g := (pushChain (D.act g) m).comp (D.extend k)) fun σ => by
      simp only [AddMonoidHom.comp_apply, extend, D.pushChain_act_toChain, evalChain_toChain,
        D.shift_move, D.π_comp_move, D.pushChain_act_mul]) c

theorem pushChain_π_extend {m : ℕ} (k : SingularSimplex M n → singularChains X m)
    (c : singularChains X n) :
    pushChain D.π m (D.extend k c) =
      evalChain (fun ρ => pushChain D.π m (k ρ)) (pushChain D.π n c) :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (pushChain D.π m).comp (D.extend k))
    (g := (evalChain fun ρ => pushChain D.π m (k ρ)).comp (pushChain D.π n)) fun σ => by
      simp only [AddMonoidHom.comp_apply, extend, pushChain_toChain, evalChain_toChain,
        D.pushChain_π_act]) c

variable [Fintype ι] [Inhabited ι]

open scoped Classical in
/-- The least member containing the image of a simplex. -/
def member (σ : SingularSimplex X n) : ι :=
  if h : (Finset.univ.filter fun a => range (D.π.comp σ) ⊆ D.U a).Nonempty then
    (Finset.univ.filter fun a => range (D.π.comp σ) ⊆ D.U a).min' h
  else default

theorem member_spec {σ : SingularSimplex X n} {a : ι} (h : range (D.π.comp σ) ⊆ D.U a) :
    range (D.π.comp σ) ⊆ D.U (D.member σ) ∧ D.member σ ≤ a := by
  classical
  have ha : a ∈ Finset.univ.filter fun a => range (D.π.comp σ) ⊆ D.U a := by simpa using h
  rw [member, dif_pos ⟨a, ha⟩]
  have h' := Finset.min'_mem _ (⟨a, ha⟩ : (Finset.univ.filter _).Nonempty)
  exact ⟨(Finset.mem_filter.1 h').2, Finset.min'_le _ _ ha⟩

/-- The vertex of the nerve of the lifted cover that belongs to a simplex. -/
def label (σ : SingularSimplex X n) : G × ι := (D.sheet σ (D.member σ), D.member σ)

theorem label_move {σ : SingularSimplex X n} (hσ : D.IsSmallX σ) (g : G) :
    D.label (D.move g σ) = (g * (D.label σ).1, (D.label σ).2) := by
  obtain ⟨a, ha⟩ := hσ
  have hm : D.member (D.move g σ) = D.member σ := by rw [member, member, D.π_comp_move]
  simp only [label, hm, D.sheet_move σ (D.member_spec ha).1 g]

/-- Labels decrease along faces, and an equal member means an equal label. -/
theorem label_face {σ : SingularSimplex X (n + 1)} (hσ : D.IsSmallX σ) (i : Fin (n + 2)) :
    D.label (σ.face i) = D.label σ ∨ (D.label (σ.face i)).2 < (D.label σ).2 := by
  obtain ⟨a, ha⟩ := hσ
  have hm := (D.member_spec ha).1
  rcases (D.member_spec ((D.range_face_subset σ i).trans hm)).2.eq_or_lt with h | h
  · refine Or.inl ?_
    simp only [label, h, D.sheet_face σ hm]
  · exact Or.inr h

theorem label_mem {σ : SingularSimplex X n} (hσ : D.IsSmallX σ) :
    range (D.π.comp σ) ⊆ D.U (D.label σ).2 :=
  (D.member_spec hσ.choose_spec).1

variable [PathConnectedSpace X]

open scoped Classical in
/-- A chain with a given boundary, if there is one. -/
def fill (z : singularChains X n) : singularChains X (n + 1) :=
  if h : ∃ w, singularBoundary X n w = z then h.choose else 0

theorem boundary_fill_zero {z : singularChains X 0} (h : chainAugmentation X z = 0) :
    singularBoundary X 0 (fill z) = z := by
  have := exists_boundary_eq_of_chainAugmentation_eq_zero h
  rw [fill, dif_pos this]
  exact this.choose_spec

omit [Fintype ι] [Inhabited ι] [PathConnectedSpace X] in
include D in
theorem boundary_fill {z : singularChains X (n + 1)} (h : singularBoundary X n z = 0) :
    singularBoundary X (n + 1) (fill z) = z := by
  rw [fill, dif_pos (D.acyclic n z h)]
  exact (D.acyclic n z h).choose_spec

omit [Fintype ι] [Inhabited ι] in
/-- The point of a vertex of the nerve. -/
def point (α : G × ι) : singularChains X 0 :=
  pushChain (D.act α.1) 0 (SingularSimplex.toChain
    (ContinuousMap.const _ (PathConnectedSpace.nonempty (X := X)).some : SingularSimplex X 0))

omit [Fintype ι] [Inhabited ι] in
theorem point_smul (g : G) (α : G × ι) :
    D.point (g * α.1, α.2) = pushChain (D.act g) 0 (D.point α) :=
  D.pushChain_act_mul g α.1 _

omit [Fintype ι] [Inhabited ι] in
theorem augmentation_point (α : G × ι) : chainAugmentation X (D.point α) = 1 := by
  rw [point, chainAugmentation_pushChain, chainAugmentation_toChain]

open scoped Classical in
/-- The chain of an edge of the nerve. -/
def edge (α β : G × ι) : singularChains X 1 :=
  if α = β then 0 else
    pushChain (D.act α.1) 1 (fill (D.point (α.1⁻¹ * β.1, β.2) - D.point (1, α.2)))

omit [Fintype ι] [Inhabited ι] in
theorem boundary_edge (α β : G × ι) :
    singularBoundary X 0 (D.edge α β) = D.point β - D.point α := by
  unfold edge
  split_ifs with h
  · rw [h, map_zero, sub_self]
  · rw [← pushChain_singularBoundary, boundary_fill_zero
      (by rw [map_sub, augmentation_point, augmentation_point, sub_self]), map_sub,
      ← D.point_smul, ← D.point_smul]
    simp

omit [Fintype ι] [Inhabited ι] in
theorem edge_self (α : G × ι) : D.edge α α = 0 := if_pos rfl

omit [Fintype ι] [Inhabited ι] in
theorem edge_smul (g : G) (α β : G × ι) :
    D.edge (g * α.1, α.2) (g * β.1, β.2) = pushChain (D.act g) 1 (D.edge α β) := by
  unfold edge
  by_cases h : α = β
  · rw [if_pos (by rw [h]), if_pos h, map_zero]
  · rw [if_neg (fun e => h (by simpa [Prod.ext_iff] using e)), if_neg h, D.pushChain_act_mul]
    simp [mul_assoc]

open scoped Classical in
/-- The chain of a triangle of the nerve. -/
def triangle (α β γ : G × ι) : singularChains X 2 :=
  if α = β ∨ β = γ then 0 else
    pushChain (D.act α.1) 2 (fill (D.edge (α.1⁻¹ * β.1, β.2) (α.1⁻¹ * γ.1, γ.2) -
      D.edge (1, α.2) (α.1⁻¹ * γ.1, γ.2) + D.edge (1, α.2) (α.1⁻¹ * β.1, β.2)))

omit [Fintype ι] [Inhabited ι] in
theorem boundary_triangle (α β γ : G × ι) :
    singularBoundary X 1 (D.triangle α β γ) = D.edge β γ - D.edge α γ + D.edge α β := by
  unfold triangle
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [edge_self, map_zero, sub_self, add_zero]
    · rw [edge_self, map_zero]; abel
  · rw [← pushChain_singularBoundary, D.boundary_fill
      (by simp only [map_add, map_sub, boundary_edge]; abel), map_add, map_sub, ← D.edge_smul,
      ← D.edge_smul, ← D.edge_smul]
    simp

omit [Fintype ι] [Inhabited ι] in
theorem triangle_smul (g : G) (α β γ : G × ι) :
    D.triangle (g * α.1, α.2) (g * β.1, β.2) (g * γ.1, γ.2) =
      pushChain (D.act g) 2 (D.triangle α β γ) := by
  unfold triangle
  have e : ∀ α β : G × ι, ((g * α.1, α.2) = ((g * β.1, β.2) : G × ι)) ↔ α = β := fun α β => by
    simp [Prod.ext_iff]
  by_cases h : α = β ∨ β = γ
  · rw [if_pos (by rwa [e, e]), if_pos h, map_zero]
  · rw [if_neg (by rwa [e, e]), if_neg h, D.pushChain_act_mul]
    simp [mul_assoc]

/-- The image of a point in the nerve. -/
def toNerve₀ : singularChains X 0 →+ singularChains X 0 := evalChain fun v => D.point (D.label v)

/-- The cone of a vertex of the nerve over a chain of points. -/
def cone₁ (α : G × ι) : singularChains X 0 →+ singularChains X 1 :=
  evalChain fun v => D.edge α (D.label v)

/-- The cone of an edge of the nerve over a chain of points. -/
def cone₂ (α β : G × ι) : singularChains X 0 →+ singularChains X 2 :=
  evalChain fun v => D.triangle α β (D.label v)

/-- The image of an edge in the nerve. -/
def toNerve₁ : singularChains X 1 →+ singularChains X 1 :=
  evalChain fun e => D.cone₁ (D.label e) (singularBoundary X 0 e.toChain)

/-- The cone of a vertex of the nerve over a chain of edges. -/
def coneEdge (α : G × ι) : singularChains X 1 →+ singularChains X 2 :=
  evalChain fun e => D.cone₂ α (D.label e) (singularBoundary X 0 e.toChain)

/-- The image of a triangle in the nerve. -/
def toNerve₂ : singularChains X 2 →+ singularChains X 2 :=
  evalChain fun τ => D.coneEdge (D.label τ) (singularBoundary X 1 τ.toChain)

theorem boundary_cone₁ (α : G × ι) (c : singularChains X 0) :
    singularBoundary X 0 (D.cone₁ α c) = D.toNerve₀ c - chainAugmentation X c • D.point α :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary X 0).comp (D.cone₁ α))
    (g := D.toNerve₀ - (zmultiplesHom _ (D.point α)).comp (chainAugmentation X))
    fun v => by simp [cone₁, toNerve₀, boundary_edge]) c

theorem boundary_toNerve₁ (c : singularChains X 1) :
    singularBoundary X 0 (D.toNerve₁ c) = D.toNerve₀ (singularBoundary X 0 c) :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (singularBoundary X 0).comp D.toNerve₁)
    (g := D.toNerve₀.comp (singularBoundary X 0)) fun e => by
      simp only [AddMonoidHom.comp_apply, toNerve₁, evalChain_toChain]
      rw [D.boundary_cone₁, chainAugmentation_boundary, zero_smul, sub_zero]) c

theorem boundary_cone₂ (α β : G × ι) (c : singularChains X 0) :
    singularBoundary X 1 (D.cone₂ α β c) =
      D.cone₁ β c - D.cone₁ α c + chainAugmentation X c • D.edge α β :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary X 1).comp (D.cone₂ α β))
    (g := D.cone₁ β - D.cone₁ α + (zmultiplesHom _ (D.edge α β)).comp (chainAugmentation X))
    fun v => by simp [cone₂, cone₁, boundary_triangle]) c

theorem boundary_coneEdge (α : G × ι) (c : singularChains X 1) :
    singularBoundary X 1 (D.coneEdge α c) =
      D.toNerve₁ c - D.cone₁ α (singularBoundary X 0 c) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary X 1).comp (D.coneEdge α))
    (g := D.toNerve₁ - (D.cone₁ α).comp (singularBoundary X 0)) fun e => by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, coneEdge, toNerve₁,
        evalChain_toChain]
      rw [D.boundary_cone₂, chainAugmentation_boundary, zero_smul, add_zero]) c

theorem boundary_toNerve₂ (c : singularChains X 2) :
    singularBoundary X 1 (D.toNerve₂ c) = D.toNerve₁ (singularBoundary X 1 c) :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (singularBoundary X 1).comp D.toNerve₂)
    (g := D.toNerve₁.comp (singularBoundary X 1)) fun τ => by
      simp only [AddMonoidHom.comp_apply, toNerve₂, evalChain_toChain]
      rw [D.boundary_coneEdge, singularBoundary_boundary, map_zero, sub_zero]) c

/-- The tetrahedra of the nerve are degenerate. -/
theorem toNerve₂_boundary {σ : SingularSimplex X 3} (hσ : D.IsSmallX σ) :
    D.toNerve₂ (singularBoundary X 2 σ.toChain) = 0 := by
  set α := D.label σ with hα
  suffices h : ∀ i, D.toNerve₂ (σ.face i).toChain =
      D.coneEdge α (singularBoundary X 1 (σ.face i).toChain) by
    have h0 := congrArg (D.coneEdge α) (singularBoundary_boundary σ.toChain)
    rw [map_zero, singularBoundary_toChain, map_sum, map_sum] at h0
    rw [singularBoundary_toChain, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
    rw [map_zsmul, map_zsmul, map_zsmul, h i]
  intro i
  simp only [toNerve₂, evalChain_toChain]
  set τ := σ.face i with hτdef
  have hτ : D.IsSmallX τ := hσ.face D i
  set β := D.label τ with hβ
  rcases D.label_face hσ i with e | hβα
  · rw [hβ, hτdef, e]
  rw [← hτdef, ← hβ, ← hα] at hβα
  -- on each edge the two cones differ by the boundary terms of a triangle of the nerve
  have key : ∀ j : Fin 3, D.coneEdge β (τ.face j).toChain - D.coneEdge α (τ.face j).toChain =
      -(D.cone₂ α β (singularBoundary X 0 (τ.face j).toChain)) := by
    intro j
    set e := τ.face j with he_def
    have he : D.IsSmallX e := hτ.face D j
    set γ := D.label e with hγ
    have hterm : ∀ k : Fin 2, D.triangle β γ (D.label (e.face k)) -
        D.triangle α γ (D.label (e.face k)) + D.triangle α β (D.label (e.face k)) -
          D.triangle α β γ = 0 := by
      intro k
      set δ := D.label (e.face k) with hδ
      obtain hγβ | hγβ : γ = β ∨ γ.2 < β.2 := D.label_face hτ j
      · rw [hγβ]
        simp [triangle]
      obtain hδγ | hδγ : δ = γ ∨ δ.2 < γ.2 := D.label_face he k
      · rw [hδγ]
        simp [triangle]
      exfalso
      let y := D.π ((e.face k) (stdSimplex.vertex 0))
      have h1 : y ∈ D.U δ.2 := D.label_mem (he.face D k) ⟨_, rfl⟩
      have h2 : y ∈ D.U γ.2 := D.label_mem he (D.range_face_subset e k ⟨_, rfl⟩)
      have h3 : y ∈ D.U β.2 := D.label_mem hτ
        (D.range_face_subset τ j (D.range_face_subset e k ⟨_, rfl⟩))
      have h4 : y ∈ D.U α.2 := D.label_mem hσ
        (D.range_face_subset σ i (D.range_face_subset τ j (D.range_face_subset e k ⟨_, rfl⟩)))
      exact (D.four _ _ _ _ hβα hγβ hδγ).subset ⟨⟨⟨h4, h3⟩, h2⟩, h1⟩
    rw [eq_neg_iff_add_eq_zero]
    simp only [coneEdge, evalChain_toChain, ← hγ, cone₂, singularBoundary_toChain, map_sum,
      map_zsmul]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero,
      pow_one, zero_add, add_zero, one_smul, Fin.succ_zero_eq_one]
    have h0 := hterm 0
    have h1 := hterm 1
    have := congrArg₂ (· - ·) h0 h1
    simp only [sub_zero] at this
    rw [← this]
    abel
  have h0 := congrArg (D.cone₂ α β) (singularBoundary_boundary τ.toChain)
  rw [map_zero, singularBoundary_toChain, map_sum, map_sum] at h0
  rw [← sub_eq_zero, singularBoundary_toChain, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans ((Finset.sum_neg_distrib _).trans
    (by rw [h0, neg_zero]))
  simp only [map_zsmul]
  exact (zsmul_sub _ _ _).symm.trans ((congrArg _ (key j)).trans (zsmul_neg _ _))

theorem toNerve₀_move (g : G) (c : singularChains X 0) :
    D.toNerve₀ (pushChain (D.act g) 0 c) = pushChain (D.act g) 0 (D.toNerve₀ c) :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := D.toNerve₀.comp (pushChain (D.act g) 0))
    (g := (pushChain (D.act g) 0).comp D.toNerve₀) fun v => by
      simp only [AddMonoidHom.comp_apply, toNerve₀, D.pushChain_act_toChain, evalChain_toChain,
        D.label_move (D.isSmallX_zero v), D.point_smul]) c

theorem cone₁_move (g : G) (α : G × ι) (c : singularChains X 0) :
    D.cone₁ (g * α.1, α.2) (pushChain (D.act g) 0 c) = pushChain (D.act g) 1 (D.cone₁ α c) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (D.cone₁ (g * α.1, α.2)).comp (pushChain (D.act g) 0))
    (g := (pushChain (D.act g) 1).comp (D.cone₁ α)) fun v => by
      simp only [AddMonoidHom.comp_apply, cone₁, D.pushChain_act_toChain, evalChain_toChain,
        D.label_move (D.isSmallX_zero v), D.edge_smul]) c

theorem cone₂_move (g : G) (α β : G × ι) (c : singularChains X 0) :
    D.cone₂ (g * α.1, α.2) (g * β.1, β.2) (pushChain (D.act g) 0 c) =
      pushChain (D.act g) 2 (D.cone₂ α β c) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (D.cone₂ (g * α.1, α.2) (g * β.1, β.2)).comp (pushChain (D.act g) 0))
    (g := (pushChain (D.act g) 2).comp (D.cone₂ α β)) fun v => by
      simp only [AddMonoidHom.comp_apply, cone₂, D.pushChain_act_toChain, evalChain_toChain,
        D.label_move (D.isSmallX_zero v), D.triangle_smul]) c

omit [Fintype ι] [Inhabited ι] [PathConnectedSpace X] in
theorem boundary_move_toChain (g : G) (σ : SingularSimplex X (n + 1)) :
    singularBoundary X n (D.move g σ).toChain =
      pushChain (D.act g) n (singularBoundary X n σ.toChain) := by
  rw [← D.pushChain_act_toChain, pushChain_singularBoundary]

theorem toNerve₁_move {e : SingularSimplex X 1} (he : D.IsSmallX e) (g : G) :
    D.toNerve₁ (D.move g e).toChain = pushChain (D.act g) 1 (D.toNerve₁ e.toChain) := by
  simp only [toNerve₁, evalChain_toChain, D.label_move he, D.boundary_move_toChain, D.cone₁_move]

theorem coneEdge_move {e : SingularSimplex X 1} (he : D.IsSmallX e) (g : G) (α : G × ι) :
    D.coneEdge (g * α.1, α.2) (D.move g e).toChain =
      pushChain (D.act g) 2 (D.coneEdge α e.toChain) := by
  simp only [coneEdge, evalChain_toChain, D.label_move he, D.boundary_move_toChain, D.cone₂_move]

theorem toNerve₂_move {τ : SingularSimplex X 2} (hτ : D.IsSmallX τ) (g : G) :
    D.toNerve₂ (D.move g τ).toChain = pushChain (D.act g) 2 (D.toNerve₂ τ.toChain) := by
  simp only [toNerve₂, evalChain_toChain, D.label_move hτ, singularBoundary_toChain, map_sum,
    map_zsmul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  exact D.coneEdge_move (hτ.face D j) g _

/-- The chain homotopy on points. -/
def homotopy₀ : singularChains X 0 →+ singularChains X 1 :=
  D.extend fun ρ => fill ((D.rep ρ).toChain - D.toNerve₀ (D.rep ρ).toChain)

theorem boundary_homotopy₀ (c : singularChains X 0) :
    singularBoundary X 0 (D.homotopy₀ c) = c - D.toNerve₀ c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (singularBoundary X 0).comp D.homotopy₀)
    (g := AddMonoidHom.id _ - D.toNerve₀) fun v => by
      simp only [AddMonoidHom.comp_apply, homotopy₀, extend, evalChain_toChain,
        AddMonoidHom.sub_apply, AddMonoidHom.id_apply, ← pushChain_singularBoundary]
      rw [boundary_fill_zero (by
        simp [toNerve₀, augmentation_point]), map_sub, ← D.toNerve₀_move, D.pushChain_act_toChain,
        ← D.eq_move_shift]) c

/-- The chain homotopy on edges. -/
def homotopy₁ : singularChains X 1 →+ singularChains X 2 :=
  D.extend fun ρ => fill ((D.rep ρ).toChain - D.toNerve₁ (D.rep ρ).toChain -
    D.homotopy₀ (singularBoundary X 0 (D.rep ρ).toChain))

theorem boundary_homotopy₁ {c : singularChains X 1} (hc : c ∈ chainsOf D.IsSmallX) :
    singularBoundary X 1 (D.homotopy₁ c) =
      c - D.toNerve₁ c - D.homotopy₀ (singularBoundary X 0 c) := by
  refine chainsOf_le (H := ((singularBoundary X 1).comp D.homotopy₁).eqLocus
    (AddMonoidHom.id _ - D.toNerve₁ - D.homotopy₀.comp (singularBoundary X 0))) (fun e he => ?_) hc
  have he' : D.IsSmallX (D.rep (D.π.comp e)) := by rwa [IsSmallX, D.π_comp_rep]
  show singularBoundary X 1 (D.homotopy₁ e.toChain) =
    e.toChain - D.toNerve₁ e.toChain - D.homotopy₀ (singularBoundary X 0 e.toChain)
  simp only [homotopy₁, extend, evalChain_toChain, ← pushChain_singularBoundary]
  rw [D.boundary_fill (by
    rw [map_sub, map_sub, D.boundary_toNerve₁, D.boundary_homotopy₀, sub_self])]
  conv_rhs => rw [D.eq_move_shift e]
  rw [D.toNerve₁_move he', D.boundary_move_toChain, ← D.pushChain_act_toChain, map_sub, map_sub]
  congr 1
  exact (D.extend_move _ _ _).symm

/-- The value of the chain homotopy on the chosen lift of a triangle. -/
def fill₂ (ρ : SingularSimplex M 2) : singularChains X 3 :=
  fill ((D.rep ρ).toChain - D.toNerve₂ (D.rep ρ).toChain -
    D.homotopy₁ (singularBoundary X 1 (D.rep ρ).toChain))

omit [Fintype ι] [Inhabited ι] [PathConnectedSpace X] in
theorem boundary_mem_small {σ : SingularSimplex X (n + 1)} (hσ : D.IsSmallX σ) :
    singularBoundary X n σ.toChain ∈ chainsOf D.IsSmallX := by
  rw [singularBoundary_toChain]
  exact sum_mem fun i _ => zsmul_mem (toChain_mem_chainsOf (hσ.face D i)) _

theorem boundary_homotopy₂ {c : singularChains X 2} (hc : c ∈ chainsOf D.IsSmallX) :
    singularBoundary X 2 (D.extend D.fill₂ c) =
      c - D.toNerve₂ c - D.homotopy₁ (singularBoundary X 1 c) := by
  refine chainsOf_le (H := ((singularBoundary X 2).comp (D.extend D.fill₂)).eqLocus
    (AddMonoidHom.id _ - D.toNerve₂ - D.homotopy₁.comp (singularBoundary X 1))) (fun τ hτ => ?_) hc
  have hτ' : D.IsSmallX (D.rep (D.π.comp τ)) := by rwa [IsSmallX, D.π_comp_rep]
  show singularBoundary X 2 (D.extend D.fill₂ τ.toChain) =
    τ.toChain - D.toNerve₂ τ.toChain - D.homotopy₁ (singularBoundary X 1 τ.toChain)
  simp only [fill₂, extend, evalChain_toChain, ← pushChain_singularBoundary]
  rw [D.boundary_fill (by
    rw [map_sub, map_sub, D.boundary_toNerve₂, D.boundary_homotopy₁ (D.boundary_mem_small hτ'),
      singularBoundary_boundary, map_zero, sub_zero, sub_self])]
  conv_rhs => rw [D.eq_move_shift τ]
  rw [D.toNerve₂_move hτ', D.boundary_move_toChain, ← D.pushChain_act_toChain, map_sub, map_sub]
  congr 1
  exact (D.extend_move _ _ _).symm

/-- Every small cycle of degree three of the base bounds. -/
theorem exists_boundary_eq_of_small {z : singularChains M 3} (hz : z ∈ smallChains D.U 3)
    (hz₀ : singularBoundary M 2 z = 0) : ∃ w, singularBoundary M 3 w = z := by
  let W : singularChains M 3 →+ singularChains M 4 := evalChain fun ρ => pushChain D.π 4
    (fill ((D.rep ρ).toChain - D.extend D.fill₂ (singularBoundary X 2 (D.rep ρ).toChain)))
  let K : singularChains M 2 →+ singularChains M 3 :=
    evalChain fun ρ => pushChain D.π 3 (D.fill₂ ρ)
  have key : singularBoundary M 3 (W z) = z - K (singularBoundary M 2 z) := by
    refine chainsOf_le (H := ((singularBoundary M 3).comp W).eqLocus
      (AddMonoidHom.id _ - K.comp (singularBoundary M 2))) (fun ρ hρ => ?_) hz
    have hρ' : D.IsSmallX (D.rep ρ) := by rwa [IsSmallX, D.π_comp_rep]
    show singularBoundary M 3 (W ρ.toChain) = ρ.toChain - K (singularBoundary M 2 ρ.toChain)
    simp only [W, evalChain_toChain, ← pushChain_singularBoundary]
    rw [D.boundary_fill (by
      rw [map_sub, D.boundary_homotopy₂ (D.boundary_mem_small hρ'), D.toNerve₂_boundary hρ',
        singularBoundary_boundary, map_zero, sub_zero, sub_zero, sub_self]), map_sub,
      D.pushChain_π_extend, pushChain_singularBoundary]
    simp only [pushChain_toChain, D.π_comp_rep, K]
  exact ⟨W z, by rw [key, hz₀, map_zero, sub_zero]⟩

end ThinLift

/-- **Thin covers with trivial images.**  If a space has a finite open cover without four common
points whose members lift to a regular covering that is path connected and acyclic in positive
degrees, then each of its cycles of degree three bounds. -/
theorem exists_boundary_eq_of_thin_cover {M X G ι : Type} [TopologicalSpace M] [TopologicalSpace X]
    [Group G] [MulAction G X] [LinearOrder ι] [Fintype ι] [Inhabited ι] [PathConnectedSpace X]
    (D : ThinLift M X G ι) {z : singularChains M 3} (hz : singularBoundary M 2 z = 0) :
    ∃ w, singularBoundary M 3 w = z := by
  obtain ⟨w, hw⟩ := exists_smallChains_homologous D.isOpen_U D.exists_mem hz
  obtain ⟨v, hv⟩ := D.exists_boundary_eq_of_small hw
    (by rw [map_sub, hz, singularBoundary_boundary, sub_zero])
  exact ⟨v + w, by rw [map_add, hv, sub_add_cancel]⟩

end Geometrisation
