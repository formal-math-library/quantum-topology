/-
The theory of orientations of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Laws
import Canon.Lemmas.StatementNotions.OpenModuli.OrientationTheory
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.SmoothIso

/-!
# The theory of orientations of families of surfaces

The generators of the determinant lines of surfaces can be carried along isomorphisms and glued, and
they satisfy the laws of composites, unions and strips.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.orientationTheory`
-/

open ChainFactorization Set Topology Function DetCohomology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {n : ℕ} {α α' β β' γ : OpenClosedBoundary L}

theorem IsSmoothIso.isPairIso {X Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ) : IsPairIso φ :=
  ⟨h.isEmbeddingFamily, h.surjective, fun b x => exists_congr fun k => exists_congr fun z => by
    rw [← h.outgoing, (h.injective b).eq_iff]⟩

theorem IsIso.isPairIso {X Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsIso X Y φ) : IsPairIso φ :=
  h.isSmoothIso.isPairIso

theorem IsComposite.isPieces {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsComposite X Y Z i j) : IsPieces i j :=
  ⟨_, _, h.isPairGluing, fun _ => rfl, fun _ => rfl⟩

theorem IsUnion.isPieces {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsUnion X Y Z i j) : IsPieces j i :=
  ⟨_, _, h.isPairGluing, fun _ => rfl, fun _ => rfl⟩

/-- The cohomology of strips relative to their outgoing collars vanishes. -/
theorem IsStrip.isQuis_zeroApprox {e : BoundaryIso α β} {X : SurfaceFamily α β n}
    (h : IsStrip e X) : (zeroApprox (relCoboundary X.outgoingPart)).IsQuis := by
  have hX : ∀ q, q ∈ X.outgoingPart := fun q => by
    obtain ⟨k, z, hz⟩ := h.2 q.1 q.2
    exact ⟨e.intervals k, z, (h.1 k q.1 z).trans hz⟩
  refine isQuis_zeroApprox_iff.2 ⟨fun f g _ => Subtype.ext (funext fun q => ?_), fun c =>
    ⟨0, Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)⟩⟩
  · rw [f.2 q (hX q), g.2 q (hX q)]
  · exact (c.2.eq_zero p fun t => hX _).symm

/-- The standard orientation of strips. -/
def IsStrip.one {e : BoundaryIso α β} {X : SurfaceFamily α β n} (h : IsStrip e X) : X.Orientation :=
  (Orientation.exists_isOne h.isQuis_zeroApprox).choose

theorem IsStrip.isOne_one {e : BoundaryIso α β} {X : SurfaceFamily α β n} (h : IsStrip e X) :
    Orientation.IsOne h.one :=
  (Orientation.exists_isOne h.isQuis_zeroApprox).choose_spec

/-- Gluing strips to the outgoing boundaries does not change a surface. -/
theorem IsComposite.isPairIso_left {e : BoundaryIso β γ} {X : SurfaceFamily α β n}
    {Y : SurfaceFamily β γ n} {Z : SurfaceFamily α γ n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsComposite X Y Z i j) (hY : IsStrip e Y) : IsPairIso i := by
  have hz : ∀ k b z, Z.outgoing (e.intervals k) b z = i b (X.outgoing k b z) := fun k b z => by
    rw [h.outgoing, hY.1, h.glue]
  refine ⟨h.left.isEmbeddingFamily, fun b z => ?_, fun b x => ⟨?_, ?_⟩⟩
  · rcases h.mem_range b z with hz | ⟨y, rfl⟩
    · exact hz
    · obtain ⟨k, w, rfl⟩ := hY.2 b y
      exact ⟨_, h.glue k b w⟩
  · rintro ⟨k, z, rfl⟩
    exact ⟨_, z, hz k b z⟩
  · rintro ⟨k, z, hx⟩
    obtain ⟨k, rfl⟩ := e.intervals.surjective k
    exact ⟨k, z, h.left.injective b ((hz k b z).symm.trans hx)⟩

/-- Gluing strips to the incoming boundaries does not change a surface. -/
theorem IsComposite.isPairIso_right {e : BoundaryIso α β} {X : SurfaceFamily α β n}
    {Y : SurfaceFamily β γ n} {Z : SurfaceFamily α γ n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsComposite X Y Z i j) (hX : IsStrip e X) : IsPairIso j := by
  refine ⟨h.right.isEmbeddingFamily, fun b z => ?_, fun b y => exists_congr fun k =>
    exists_congr fun z => by rw [h.outgoing, (h.right.injective b).eq_iff]⟩
  rcases h.mem_range b z with ⟨x, rfl⟩ | hz
  · obtain ⟨k, w, rfl⟩ := hX.2 b x
    exact ⟨_, (h.glue (e.intervals k) b w).symm.trans (congrArg (i b) (hX.1 k b w))⟩
  · exact hz

/-- The empty surface does not change a union. -/
theorem IsUnion.isPairIso_right {e : BoundaryIso α α'} {X : SurfaceFamily α α' n}
    {Y : SurfaceFamily β β' n} {Z : SurfaceFamily (α.union β) (α'.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsUnion X Y Z i j) (hX : IsStrip e X) (hα : α.numOpen = 0) : IsPairIso j := by
  have hX' : ∀ b : ExtendedSimplex n, IsEmpty X.carrier := fun b =>
    ⟨fun x => (finCongr hα (hX.2 b x).choose).elim0⟩
  refine ⟨h.right.isEmbeddingFamily, fun b z => ?_, fun b y => ⟨?_, ?_⟩⟩
  · exact (h.mem_range b z).resolve_left fun ⟨x, _⟩ => (hX' b).elim x
  · rintro ⟨k, z, rfl⟩
    exact ⟨_, z, h.outgoing_right k b z⟩
  · rintro ⟨k, z, hz⟩
    obtain ⟨l, -, hl⟩ := h.outgoing_eq_right_iff.1 hz
    exact ⟨l, z, hl⟩

theorem carries_trans {α₁ β₁ α₂ β₂ α₃ β₃ : OpenClosedBoundary L} {X : SurfaceFamily α₁ β₁ n}
    {Y : SurfaceFamily α₂ β₂ n} {Z : SurfaceFamily α₃ β₃ n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} {ψ : ExtendedSimplex n → Y.carrier → Z.carrier}
    {a : X.Orientation} {b : Y.Orientation} {c : Z.Orientation} (h : Carries φ a b)
    (h' : Carries ψ b c) : Carries (fun b => ψ b ∘ φ b) a c := by
  obtain ⟨f, hf, hf', e, rfl⟩ := h
  obtain ⟨g, hg, hg', e', rfl⟩ := h'
  refine ⟨g.comp f, hg.comp hf, hg'.comp hf', fun q => ?_, (Orientation.map_map hg' hf' c).symm⟩
  rw [ContinuousMap.comp_apply, e, e']
  rfl

theorem IsPairIso.exists_carries {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsPairIso φ) (a : X.Orientation) :
    ∃ b : Y.Orientation, Carries φ a b :=
  (exists_map_relRestrict (isOpenEmbedding_totalMap h.isEmbeddingFamily) h.surjective_totalMap
    (fun q => h.mem_iff q.1 q.2) a).imp fun _ => h.carries_iff.2

theorem Carries.neg {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} {a : X.Orientation} {b : Y.Orientation}
    (h : Carries φ a b) : Carries φ (-a) (-b) := by
  obtain ⟨f, hf, hf', e, rfl⟩ := h
  exact ⟨f, hf, hf', e, Orientation.map_neg hf' b⟩

/-- The inverse of an isomorphism carries orientations back. -/
theorem IsPairIso.carries_symm {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} {ψ : ExtendedSimplex n → Y.carrier → X.carrier}
    {a : X.Orientation} {b : Y.Orientation} (hψ : IsPairIso ψ)
    (h : ∀ b x, ψ b (φ b x) = x) (hab : Carries φ a b) : Carries ψ b a := by
  obtain ⟨a', ha'⟩ := hψ.exists_carries b
  have := carries_trans hab ha'
  rw [show (fun b => ψ b ∘ φ b) = fun _ x => x from funext fun b => funext (h b)] at this
  obtain ⟨f, hf, hf', e, rfl⟩ := this
  rwa [Orientation.map_eq_self hf' (relRestrict_eq_id e hf)]

theorem carries_comap_comp {l m : ℕ} (η : Fin (m + 1) → Fin (n + 1)) (θ : Fin (l + 1) → Fin (m + 1))
    {X : SurfaceFamily α β n} (a : X.Orientation) :
    Carries (X := X.comap (η ∘ θ)) (Y := (X.comap η).comap θ) (fun _ x => x)
      (comapOrientation (η ∘ θ) a) (comapOrientation θ (comapOrientation η a)) := by
  have h := (X.isIso_comap_comp η θ).isPairIso
  rw [h.carries_iff, comapOrientation, comapOrientation, comapOrientation, Orientation.map_map,
    Orientation.map_map]
  have e := relRestrict_congr (f := ((X.comapMap η).comp ((X.comap η).comapMap θ)).comp
    (totalMap h.isEmbeddingFamily)) (g := X.comapMap (η ∘ θ))
    (fun q => Prod.ext (simplexMap_comp η θ q.1).symm rfl)
    (((X.mapsTo_comapMap η).comp ((X.comap η).mapsTo_comapMap θ)).comp h.mapsTo)
    (X.mapsTo_comapMap (η ∘ θ))
  exact Orientation.map_congr _ _ e a

section Unions

variable {α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ α₅ β₅ α₆ β₆ α₇ β₇ α₈ β₈ : OpenClosedBoundary L}
  {X : SurfaceFamily α₁ β₁ n} {Y : SurfaceFamily α₂ β₂ n} {Z : SurfaceFamily α₃ β₃ n}
  {U : SurfaceFamily α₄ β₄ n} {V : SurfaceFamily α₅ β₅ n} {W : SurfaceFamily α₆ β₆ n}
  {Q : SurfaceFamily α₇ β₇ n} {T : SurfaceFamily α₈ β₈ n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
  {k : ExtendedSimplex n → Z.carrier → V.carrier} {l : ExtendedSimplex n → U.carrier → V.carrier}
  {r : ExtendedSimplex n → Y.carrier → W.carrier} {s : ExtendedSimplex n → U.carrier → W.carrier}
  {f : ExtendedSimplex n → X.carrier → Q.carrier} {g : ExtendedSimplex n → W.carrier → Q.carrier}
  {p : ExtendedSimplex n → V.carrier → T.carrier} {m : ExtendedSimplex n → Q.carrier → T.carrier}
  {x : X.Orientation} {y : Y.Orientation} {z : Z.Orientation} {u : U.Orientation}
  {v : V.Orientation} {w : W.Orientation} {q : Q.Orientation} {t : T.Orientation}

/-- The two ways to glue three pieces, in surfaces that are identified with a third one. -/
theorem carries_of_assoc (hz : Glues j i y x z) (hv : Glues l k u z v) (hw : Glues s r u y w)
    (hq : Glues g f w x q) (hp : IsPairIso p) (ht : Carries p v t) (hm : IsPairIso m)
    (e₁ : ∀ b x, m b (f b x) = p b (k b (i b x)))
    (e₂ : ∀ b y, m b (g b (r b y)) = p b (k b (j b y)))
    (e₃ : ∀ b u, m b (g b (s b u)) = p b (l b u)) : Carries m q t := by
  obtain ⟨t', ht'⟩ := hm.exists_carries q
  have h₁ := hv.comp hp ht
  rw [show (fun b => p b ∘ l b) = fun b => (fun b => m b ∘ g b) b ∘ s b from
    funext fun b => funext fun u => (e₃ b u).symm] at h₁
  have h₂ := hq.comp hm ht'
  rwa [(hw.assoc_symm hz h₁ h₂.isPieces (fun b y => (e₂ b y).symm) fun b x => (e₁ b x).symm).unique
    h₂]

/-- The two orders of the summands of a disjoint union, in surfaces that are identified with a third
one. -/
theorem carries_of_swap {g : ExtendedSimplex n → X.carrier → Q.carrier}
    {f : ExtendedSimplex n → Y.carrier → Q.carrier} {p : ExtendedSimplex n → Z.carrier → T.carrier}
    (hz : Glues j i y x z) (hq : Glues g f x y q) (hp : IsPairIso p) (ht : Carries p z t)
    (hm : IsPairIso m) (e₁ : ∀ b y, m b (f b y) = p b (j b y))
    (e₂ : ∀ b x, m b (g b x) = p b (i b x)) :
    Carries m q (if Even (X.degree * Y.degree) then t else -t) := by
  obtain ⟨t', ht'⟩ := hm.exists_carries q
  have h₁ := hq.comp hm ht'
  rw [show (fun b => m b ∘ g b) = fun b => p b ∘ i b from funext fun b => funext (e₂ b),
    show (fun b => m b ∘ f b) = fun b => p b ∘ j b from funext fun b => funext (e₁ b)] at h₁
  rw [mul_comm]
  rwa [((hz.comp hp ht).swap h₁.isPieces).unique h₁]

end Unions

/-- The orientations of families of surfaces. -/
def orientationTheory (L : Type u) : OrientationTheory L where
  Or X := X.Orientation
  degree X := X.degree
  neg a := -a
  comap θ _ a := comapOrientation θ a
  Carries φ a b := Carries φ a b
  Glues i j a b c := Glues i j a b c
  one h := h.one
  neg_neg a := Orientation.neg_neg a
  comap_neg _ _ a := Orientation.map_neg _ a
  exists_carries h := h.isPairIso.exists_carries
  carries_refl := carries_id
  eq_of_carries {_ _ _ X _ _} h := (IsIso.refl X).isPairIso.eq_of_carries (carries_id _) h
  carries_trans _ _ := carries_trans
  carries_symm _ h := h.isPairIso.carries_symm
  carries_neg := Carries.neg
  carries_comap θ _ _ _ _ _ h := h.isPairIso.carries_comap θ
  comap_id := carries_comap_id
  comap_comp := carries_comap_comp
  degree_isIso h := h.isPairIso.degree_eq
  degree_comap := degree_comap
  glues_neg_left := Glues.neg_left
  glues_neg_right := Glues.neg_right
  glues_comap θ _ _ _ _ _ _ _ _ h h' := h'.comap θ (h.comap θ).isPieces
  exists_glues h := h.isPieces.exists_glues
  carries_of_glues _ _ _ _ hχ e e' h h' hφ hψ := h.carries h' hφ hψ hχ.isPairIso e e'
  degree_isComposite h a b := (h.isPieces.degree_eq a b).trans (add_comm _ _)
  assoc _ _ _ h hp hq hv ht hw := hv.assoc ht hw h.isPieces hp hq
  glues_comap_union θ _ _ _ _ _ _ _ _ h h' := h'.comap θ (h.comap θ).isPieces
  exists_glues_union h a b := h.isPieces.exists_glues b a
  carries_of_glues_union _ _ _ _ hχ e e' h h' hφ hψ := h.carries h' hψ hφ hχ.isPairIso e' e
  degree_isUnion h a b := (h.isPieces.degree_eq b a).trans (add_comm _ _)
  interchange _ _ _ _ _ h e₁ e₂ e₃ e₄ hz hz' ht hv hw :=
    hz.interchange hz' ht hv hw h.isPieces e₁ e₂ e₃ e₄
  carries_one hX hY _ h := h.isPairIso.carries_of_isOne hX.isOne_one hY.isOne_one
  comap_one θ _ _ hX := (hX.isOne_one.map _).unique (hX.comap θ).isOne_one
  degree_isStrip h := degree_eq_of_res ⟨_, h.isQuis_zeroApprox⟩
  glues_one_right hS _ h a := (h.isPieces.glues_one_right_iff hS.isOne_one
    (h.isPairIso_left hS)).2 (carries_id a)
  glues_one_left hS _ h a := (h.isPieces.glues_one_left_iff hS.isOne_one
    (h.isPairIso_right hS)).2 (carries_id a)
  glues_one_one hS hT hZ _ _ h :=
    h.isPieces.glues_one_one hS.isOne_one hT.isOne_one hZ.isOne_one
  glues_one_one_union hS hT hZ _ _ h :=
    h.isPieces.glues_one_one hT.isOne_one hS.isOne_one hZ.isOne_one
  union_assoc _ _ hA hT _ _ hB hT' e₁ e₂ e₃ hz hv ht hw hq :=
    (hT'.isPieces.glues_one_left_iff hB.isOne_one (hT'.isPairIso_right hB)).2
      (carries_of_assoc hz hv hw hq (hT.isPairIso_left hA)
        ((hT.isPieces.glues_one_right_iff hA.isOne_one (hT.isPairIso_left hA)).1 ht)
        (hT'.isPairIso_right hB) e₁ e₂ e₃)
  union_swap _ hA hT _ hB hT' e₁ e₂ hz ht hq :=
    (hT'.isPieces.glues_one_left_iff hB.isOne_one (hT'.isPairIso_right hB)).2
      (carries_of_swap hz hq (hT.isPairIso_left hA)
        ((hT.isPieces.glues_one_right_iff hA.isOne_one (hT.isPairIso_left hA)).1 ht)
        (hT'.isPairIso_right hB) e₁ e₂)
  union_empty hO h hA hT hB hT' hz ht :=
    (hT'.isPieces.glues_one_left_iff hB.isOne_one (hT'.isPairIso_right hB)).2 (carries_trans
      ((h.isPieces.glues_one_right_iff hO.isOne_one (h.isPairIso_right hO rfl)).1 hz)
      ((hT.isPieces.glues_one_right_iff hA.isOne_one (hT.isPairIso_left hA)).1 ht))

end StatementNotions.OpenModuli.SurfaceFamily
