/-
Pullback of families of surfaces along maps of extended simplices.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceEmbeddings

/-!
# Pullback of families of surfaces

A map of vertices of simplices pulls families of surfaces back, with everything that they are
related by.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.comap`

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsIso.comap`
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.comap`
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.comap`
* `StatementNotions.OpenModuli.SurfaceFamily.IsStrip.comap`
-/

open ChainFactorization Set Filter Topology Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The extended simplex of dimension `0` is a point. -/
instance : Subsingleton (ExtendedSimplex 0) :=
  ⟨fun a b => Subtype.ext (funext fun i => by
    have ha := a.2
    have hb := b.2
    rw [Fin.sum_univ_one] at ha hb
    rw [Fin.fin_one_eq_zero i, ha, hb])⟩

theorem simplexMap_id {n : ℕ} (b : ExtendedSimplex n) : ExtendedSimplex.map id b = b :=
  Subtype.ext (LinearMap.congr_fun (FunOnFinite.linearMap_id ℝ ℝ (Fin (n + 1))) b.1)

theorem simplexMap_comp {l m n : ℕ} (η : Fin (m + 1) → Fin (n + 1)) (θ : Fin (l + 1) → Fin (m + 1))
    (b : ExtendedSimplex l) :
    ExtendedSimplex.map (η ∘ θ) b = ExtendedSimplex.map η (ExtendedSimplex.map θ b) :=
  Subtype.ext (LinearMap.congr_fun (FunOnFinite.linearMap_comp ℝ ℝ θ η) b.1)

namespace SurfaceFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {l m n : ℕ}

/-- The family pulled back along a map of extended simplices. -/
@[simps carrier J incoming outgoing label]
def comap (θ : Fin (m + 1) → Fin (n + 1)) (X : SurfaceFamily α β n) : SurfaceFamily α β m where
  numClosed_in := X.numClosed_in
  numClosed_out := X.numClosed_out
  carrier := X.carrier
  J b := X.J (ExtendedSimplex.map θ b)
  isComplexFamily := X.isComplexFamily.comap θ
  incoming i b := X.incoming i (ExtendedSimplex.map θ b)
  isCollar_incoming i := (X.isCollar_incoming i).comap θ
  tendsto_incoming i _ := X.tendsto_incoming i _
  incoming_ne i i' h _ := X.incoming_ne i i' h _
  outgoing j b := X.outgoing j (ExtendedSimplex.map θ b)
  isCollar_outgoing j := (X.isCollar_outgoing j).comap θ
  tendsto_outgoing j _ := X.tendsto_outgoing j _
  outgoing_ne j j' h _ := X.outgoing_ne j j' h _
  radius_le_radius i j _ := X.radius_le_radius i j _
  isCompact_core _ := X.isCompact_core _
  nonempty_freeBoundary := X.nonempty_freeBoundary
  label := X.label
  isLocallyConstant_label := X.isLocallyConstant_label
  label_incoming i _ := X.label_incoming i _
  label_outgoing j _ := X.label_outgoing j _

variable (θ : Fin (m + 1) → Fin (n + 1))

theorem IsSmoothEmbedding.comap {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothEmbedding X Y φ) :
    IsSmoothEmbedding (X.comap θ) (Y.comap θ) fun b => φ (ExtendedSimplex.map θ b) :=
  ⟨h.isEmbeddingFamily.comap θ, fun _ => h.oriented _, fun _ => h.label _⟩

theorem IsEmbedding.comap {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsEmbedding X Y φ) :
    IsEmbedding (X.comap θ) (Y.comap θ) fun b => φ (ExtendedSimplex.map θ b) :=
  ⟨h.isSmoothEmbedding.comap θ, fun _ => h.holomorphic _⟩

theorem IsIso.comap {X Y : SurfaceFamily α β n} {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    (h : IsIso X Y φ) : IsIso (X.comap θ) (Y.comap θ) fun b => φ (ExtendedSimplex.map θ b) where
  isSmoothEmbedding := h.isSmoothEmbedding.comap θ
  surjective _ := h.surjective _
  holomorphic _ := h.holomorphic _
  incoming i _ := h.incoming i _
  outgoing j _ := h.outgoing j _

theorem IsComposite.comap {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsComposite X Y Z i j) :
    IsComposite (X.comap θ) (Y.comap θ) (Z.comap θ) (fun b => i (ExtendedSimplex.map θ b))
      fun b => j (ExtendedSimplex.map θ b) where
  left := h.left.comap θ
  right := h.right.comap θ
  mem_range _ := h.mem_range _
  eq_iff _ := h.eq_iff _
  incoming k _ := h.incoming k _
  outgoing k _ := h.outgoing k _

theorem IsUnion.comap {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : IsUnion X Y Z i j) :
    IsUnion (X.comap θ) (Y.comap θ) (Z.comap θ) (fun b => i (ExtendedSimplex.map θ b))
      fun b => j (ExtendedSimplex.map θ b) :=
  ⟨h.1.comap θ, h.2.1.comap θ, fun _ => h.2.2.1 _, fun _ => h.2.2.2.1 _, fun _ => h.2.2.2.2.1 _,
    fun _ => h.2.2.2.2.2 _⟩

theorem IsStrip.comap {e : BoundaryIso α β} {X : SurfaceFamily α β n} (h : IsStrip e X) :
    IsStrip e (X.comap θ) := ⟨fun k _ => h.1 k _, fun _ => h.2 _⟩

/-- Equal families are isomorphic. -/
theorem isIso_of_eq {X Y : SurfaceFamily α β n} (h : X = Y) :
    IsIso X Y fun _ => cast (congrArg carrier h) := by
  subst h
  exact .refl X

theorem comap_id (X : SurfaceFamily α β n) : X.comap id = X := by
  simp only [comap, simplexMap_id]

theorem comap_comp (η : Fin (m + 1) → Fin (n + 1)) (θ : Fin (l + 1) → Fin (m + 1))
    (X : SurfaceFamily α β n) : X.comap (η ∘ θ) = (X.comap η).comap θ := by
  simp only [comap, simplexMap_comp]

/-- The pullback along the identity is the same family. -/
theorem isIso_comap_id (X : SurfaceFamily α β n) : IsIso (X.comap id) X fun _ x => x :=
  isIso_of_eq X.comap_id

/-- Pullbacks in two steps. -/
theorem isIso_comap_comp (η : Fin (m + 1) → Fin (n + 1)) (θ : Fin (l + 1) → Fin (m + 1))
    (X : SurfaceFamily α β n) : IsIso (X.comap (η ∘ θ)) ((X.comap η).comap θ) fun _ x => x :=
  isIso_of_eq (X.comap_comp η θ)

end SurfaceFamily

end StatementNotions.OpenModuli

end
